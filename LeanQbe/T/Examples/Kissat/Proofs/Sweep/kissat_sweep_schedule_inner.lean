/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Sweep.kissat_sweep_schedule_inner
public import LeanQbe.T.Examples.Kissat.Src.Sweep
public import LeanQbe.T.Examples.Kissat.Proofs.Sweep.Basic
public import LeanQbe.T.Examples.Kissat.Proofs.Sweep.PartHelpers
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Array
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetLemmas

/-!
# WP Soundness Proof for `kissat_sweep_schedule_inner`
(`Proofs.Sweep.kissat_sweep_schedule_inner`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.Kissat.Proofs.Sweep

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Sweep
open LeanQbe.T.Examples.Kissat.Src.Sweep

private abbrev siHeap (hp : BitVec 64) (h : FullHdr) (fl trc gu : List (BitVec 32))
    (R : Mem 64 → Prop) : Mem 64 → Prop :=
  Eq (h.At hp) ⋆
  array (t := i32) h.flags fl ⋆
  array (t := i32) h.tarjan_reach trc ⋆
  array (t := i32) h.glue_used gu ⋆
  R

private theorem siHeap_eq_arrSet {hp : BitVec 64} {h : FullHdr} {vs : ArrVals}
    {trc gu : List (BitVec 32)} {R : Mem 64 → Prop} :
    siHeap hp h vs.flags trc gu R =
      (Eq (h.At hp) ⋆ ArrSet h sweepScheduleArrs
        ((vs.set .tarjan_reach trc).set .glue_used gu) ⋆ R) := by
  dsimp only [siHeap]
  unfold sweepScheduleArrs ArrSet
  simp only [List.map_cons, List.map_nil, ArrSet.sepL, arrset_simp, sep_emp, sep_assoc]

private theorem swp_not_mem_of_next_ff_ne_last {cv : Nat} {gu trc : List (BitVec 32)}
    {nodes : List Nat} {v : BitVec 32} (hcv : cv < 2 ^ 31)
    (hs : SweepSchedList cv gu trc nodes)
    (hnext : trc[cv + v.toNat]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32)
    (hlast : gu[swpGuLast]?.getD 0xFFFFFFFF#32 ≠ v) :
    v.toNat ∉ nodes := fun hmem => by
  obtain ⟨k, hk, hnk⟩ := List.getElem_of_mem hmem
  have hslot := hs.2.2.2.2.2 k hk
  rw [hnk] at hslot
  have hge : ¬ (k + 1 < nodes.length) := fun hlt => by
    have h2 := hslot.2; simp only [hlt, ↓reduceDIte] at h2
    have hlt_cv : nodes[k + 1]'hlt < cv := hs.2.1 _ (List.getElem_mem hlt)
    have hmod := congrArg BitVec.toNat (h2.symm.trans hnext)
    simp only [BitVec.toNat_ofNat] at hmod; omega
  have hgl : nodes.getLast? = some v.toNat := by
    have haux : ∀ (xs : List Nat) (h : 0 < xs.length),
        xs.getLast? = some (xs[xs.length - 1]'(by omega)) := by
      intro xs; induction xs with
      | nil => intro h; simp at h
      | cons a as ih =>
        cases as with
        | nil => intro _; rfl
        | cons b bs => intro _; exact ih (by simp)
    rw [haux nodes (by omega)]
    congr 1; rw [← hnk]; congr 1; omega
  have hl_eq : gu[swpGuLast]?.getD 0xFFFFFFFF#32 = v := by
    rw [hs.2.2.2.1, hgl]; simp
  exact hlast hl_eq

/-- FrameCalc WP soundness proof for `kissat_sweep_schedule_inner`. -/
public theorem kissat_sweep_schedule_inner_wp (Γ : Env) :
    ∀ args m Q X, sweepScheduleInnerSpec args m Q X →
      Func.wp Γ kissat_sweep_schedule_inner_body args m Q X := by
  rintro ⟨hp, v, ⟨⟩⟩ m Q X ⟨h, vs, R, hb, hlens, ⟨nodes, hs⟩, hm, hQ⟩
  have hfl_len : vs.flags.length = h.max_vars.toNat := hlens .flags (by decide)
  have htrc_len : vs.tarjan_reach.length = 2 * h.max_vars.toNat :=
    hlens .tarjan_reach (by decide)
  have hgu_len : vs.glue_used.length = 64 := hlens .glue_used (by decide)
  have hcv_le : h.cur_vars.toNat ≤ h.max_vars.toNat := hb.dense.cur_vars_le
  have hmv_lt : h.max_vars.toNat < 2 * dimacsBound := hb.dense.max_vars_lt
  have hcv_lt31 : h.cur_vars.toNat < 2 ^ 31 := by unfold dimacsBound at hmv_lt; omega
  have hm0 : siHeap hp h vs.flags vs.tarjan_reach vs.glue_used R m := by
    have heq := siHeap_eq_arrSet (hp := hp) (h := h) (vs := vs)
      (trc := vs.tarjan_reach) (gu := vs.glue_used) (R := R)
    have hvs : (vs.set .tarjan_reach vs.tarjan_reach).set .glue_used vs.glue_used = vs := by
      cases vs; rfl
    rw [hvs] at heq; exact heq ▸ hm
  dsimp only [siHeap] at hm0
  clear hm
  unfold Func.wp kissat_sweep_schedule_inner_body
  sym =>
    fsteps_nogrp
    · ftactic =>
        exact hQ vs.tarjan_reach vs.glue_used m htrc_len hgu_len (fun _ _ _ _ => rfl)
          ⟨nodes, hs⟩ (siHeap_eq_arrSet (vs := vs) ▸ hm0)
    · ftactic =>
        exact hQ vs.tarjan_reach vs.glue_used m htrc_len hgu_len (fun _ _ _ _ => rfl)
          ⟨nodes, hs⟩ (siHeap_eq_arrSet (vs := vs) ▸ hm0)
    · ftactic =>
        refine wp_join_state (fun _ : Unit => ()) (fun _ mj => Q () mj)
          (fun _ _ mj hmj => by rw [Blocks.get_here]; exact hmj)
          (fun J0 hJ0 => by
            sym =>
              fsteps_nogrp
              · ftactic =>
                  have hv_lt : v.toNat < h.cur_vars.toNat := by
                    have : (BitVec.zeroExtend 64 v).toNat < h.cur_vars.toNat := by grind
                    simp only [BitVec.toNat_setWidth] at this; omega
                  let next := vs.tarjan_reach[h.cur_vars.toNat + v.toNat]'(by omega)
                  have hnext_get : next =
                      vs.tarjan_reach[h.cur_vars.toNat + v.toNat]?.getD 0xFFFFFFFF#32 := by
                    dsimp only [next]; rw [List.getElem?_eq_getElem (by omega)]; rfl
                  have hnext_ne : next ≠ 0xFFFFFFFF#32 := by dsimp only [next]; grind
                  have hnext_ne' :
                      vs.tarjan_reach[h.cur_vars.toNat + v.toNat]?.getD 0xFFFFFFFF#32 ≠
                        0xFFFFFFFF#32 := hnext_get ▸ hnext_ne
                  obtain ⟨hnext_lt, hprev_dom, _, hs_u, _⟩ :=
                    sweepSchedList_unlink_nonLast hcv_lt31 hgu_len (by omega) hs hv_lt hnext_ne'
                  let prev := vs.tarjan_reach[v.toNat]'(by omega)
                  have hprev_get : prev = vs.tarjan_reach[v.toNat]?.getD 0xFFFFFFFF#32 := by
                    dsimp only [prev]; rw [List.getElem?_eq_getElem (by omega)]; rfl
                  have hnext_lt' :
                      (vs.tarjan_reach[h.cur_vars.toNat + v.toNat]'(by omega)).toNat <
                        h.cur_vars.toNat := by
                    change next.toNat < h.cur_vars.toNat; rw [hnext_get]; exact hnext_lt
                  let trc1 := vs.tarjan_reach.set next.toNat prev
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      refine wp_join_state (fun _ : List (BitVec 32) × List (BitVec 32) => ())
                        (fun st mj =>
                          st.1 = (if prev = 0xFFFFFFFF#32 then trc1
                                  else trc1.set (h.cur_vars.toNat + prev.toNat) next) ∧
                          st.2 = (if prev = 0xFFFFFFFF#32 then vs.glue_used.set swpGuFirst next
                                  else vs.glue_used) ∧
                          (Eq (h.At hp) ⋆ array (t := i32) h.flags vs.flags ⋆
                            array (t := i32) h.tarjan_reach st.1 ⋆
                            array (t := i32) h.glue_used st.2 ⋆ R) mj)
                        (fun _ ⟨trc2, gu1⟩ mj ⟨htrc2, hgu1, hmj⟩ => by
                          rw [Blocks.get_here]
                          dsimp only at htrc2 hgu1 hmj
                          have htrc2_len : trc2.length = 2 * h.max_vars.toNat := by
                            rw [htrc2]; split <;> simp [trc1, htrc_len]
                          have hgu1_len : gu1.length = 64 := by
                            rw [hgu1]; split <;> simp [hgu_len]
                          let last := gu1[swpGuLast]'(by unfold swpGuLast; omega)
                          have hlast_get : last = gu1[swpGuLast]?.getD 0xFFFFFFFF#32 := by
                            dsimp only [last]
                            rw [List.getElem?_eq_getElem (by unfold swpGuLast; omega)]; rfl
                          have hgu1_eq : gu1 =
                              (if vs.tarjan_reach[v.toNat]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32
                               then vs.glue_used.set swpGuFirst
                                 (vs.tarjan_reach[h.cur_vars.toNat + v.toNat]?.getD 0xFFFFFFFF#32)
                               else vs.glue_used) := by
                            rw [hgu1, ← hprev_get, ← hnext_get]
                          have hlast_lt := sweepSchedList_last_lt hcv_lt31 (hgu1_eq ▸ hs_u)
                          sym =>
                            fsteps_nogrp
                            ftactic =>
                              refine wp_join_state
                                (fun _ : List (BitVec 32) × List (BitVec 32) => ())
                                (fun st mj2 =>
                                  st.1 = (if last = 0xFFFFFFFF#32 then trc2
                                          else trc2.set (h.cur_vars.toNat + last.toNat) v) ∧
                                  st.2 = (if last = 0xFFFFFFFF#32 then gu1.set swpGuFirst v
                                          else gu1) ∧
                                  (Eq (h.At hp) ⋆ array (t := i32) h.flags vs.flags ⋆
                                    array (t := i32) h.tarjan_reach st.1 ⋆
                                    array (t := i32) h.glue_used st.2 ⋆ R) mj2)
                                (fun _ ⟨trc3, gu2⟩ mj2 ⟨htrc3, hgu2, hmj2⟩ => by
                                  rw [Blocks.get_here]
                                  dsimp only at htrc3 hgu2 hmj2
                                  have htrc3_len : trc3.length = 2 * h.max_vars.toNat := by
                                    rw [htrc3]; split <;> simp [htrc2_len]
                                  have hgu2_len : gu2.length = 64 := by
                                    rw [hgu2]; split <;> simp [hgu1_len]
                                  sym =>
                                    fsteps
                                    ftactic =>
                                      let trc4 := (trc3.set v.toNat last).set
                                        (h.cur_vars.toNat + v.toNat) 0xFFFFFFFF#32
                                      let gu3 := gu2.set swpGuLast v
                                      have hmv := sweepSchedList_move_to_end hcv_lt31 hgu_len
                                        (by omega) hs hv_lt hnext_ne'
                                      have hgu_other : ∀ i < 64, i ≠ swpGuFirst → i ≠ swpGuLast →
                                          gu3[i]? = vs.glue_used[i]? := fun i hi h1 h2 => by
                                        dsimp only [gu3]
                                        rw [List.getElem?_set_ne (Ne.symm h2), hgu2]
                                        have hgu1_o : gu1[i]? = vs.glue_used[i]? := by
                                          rw [hgu1]; split
                                          · rw [List.getElem?_set_ne (Ne.symm h1)]
                                          · rfl
                                        split
                                        · rw [List.getElem?_set_ne (Ne.symm h1)]; exact hgu1_o
                                        · exact hgu1_o
                                      obtain ⟨trc', gu', hm_end, htrc', hgu'⟩ :
                                          ∃ trc' gu',
                                            (Eq (h.At hp) ⋆ array (t := i32) h.flags vs.flags ⋆
                                              array (t := i32) h.tarjan_reach trc' ⋆
                                              array (t := i32) h.glue_used gu' ⋆ R) _ ∧
                                            trc' = trc4 ∧ gu' = gu3 :=
                                        ⟨_, _, sep_cast (by assumption) (by ac_rfl),
                                          by dsimp only [trc4, last, swpGuLast]; grind,
                                          by dsimp only [gu3, swpGuLast]; grind⟩
                                      rw [htrc', hgu'] at hm_end
                                      refine hJ0 () _ (hQ trc4 gu3 _
                                        (by dsimp only [trc4]; simp [htrc3_len])
                                        (by dsimp only [gu3]; simp [hgu2_len]) hgu_other
                                        ⟨nodes.erase v.toNat ++ [v.toNat], ?_⟩
                                        (siHeap_eq_arrSet (vs := vs) ▸ hm_end))
                                      dsimp only [trc4, gu3]
                                      rw [htrc3, hgu2, htrc2, hgu1, hlast_get, hgu1_eq]
                                      dsimp only [trc1]
                                      rw [hprev_get, hnext_get]
                                      exact hmv)
                                (fun J2 hJ2 => by
                                  sym =>
                                    fsteps
                                    · ftactic =>
                                        have hlf : last = 0xFFFFFFFF#32 := by
                                          dsimp only [last, swpGuLast]; grind
                                        refine hJ2 (trc2, _) _
                                          ⟨by simp [hlf], ?_, sep_cast (by assumption) (by ac_rfl)⟩
                                        simp only [hlf, ↓reduceIte]
                                        dsimp only [swpGuFirst]; grind
                                    · ftactic =>
                                        have hlne : last ≠ 0xFFFFFFFF#32 := by
                                          dsimp only [last, swpGuLast]; grind
                                        have hlast_cv :
                                            (gu1[7]'(by omega)).toNat < h.cur_vars.toNat := by
                                          rcases hlast_lt with ⟨hff, _⟩ | ⟨_, a, _, ha, hla⟩
                                          · exact absurd (hlast_get.trans hff) hlne
                                          · change last.toNat < h.cur_vars.toNat
                                            rw [hlast_get, hla, BitVec.toNat_ofNat,
                                              Nat.mod_eq_of_lt (by omega)]; exact ha
                                        sym =>
                                          fsteps
                                          ftactic =>
                                            refine hJ2 (_, gu1) _
                                              ⟨?_, by simp [hlne],
                                                sep_cast (by assumption) (by ac_rfl)⟩
                                            simp only [hlne, ↓reduceIte]
                                            dsimp only [last, swpGuLast]; grind))
                        (fun J1 hJ1 => by
                          sym =>
                            fsteps
                            · ftactic =>
                                have hpf : prev = 0xFFFFFFFF#32 := by dsimp only [prev]; grind
                                refine hJ1 (_, _) _ ⟨?_, ?_, sep_cast (by assumption) (by ac_rfl)⟩
                                · simp only [hpf, ↓reduceIte]; dsimp only [trc1, next, prev]; grind
                                · simp only [hpf, ↓reduceIte]
                                  dsimp only [next, swpGuFirst]; grind
                            · ftactic =>
                                have hpne : prev ≠ 0xFFFFFFFF#32 := by dsimp only [prev]; grind
                                have hp_lt :
                                    (vs.tarjan_reach[v.toNat]'(by omega)).toNat <
                                      h.cur_vars.toNat := by
                                  rcases hprev_dom with hff | hlt
                                  · exact absurd (hprev_get.trans hff) hpne
                                  · change prev.toNat < h.cur_vars.toNat
                                    rw [hprev_get]; exact hlt
                                sym =>
                                  fsteps
                                  ftactic =>
                                    refine hJ1 (_, vs.glue_used) _
                                      ⟨?_, by simp [hpne], sep_cast (by assumption) (by ac_rfl)⟩
                                    simp only [hpne, ↓reduceIte]
                                    dsimp only [trc1, next, prev]; grind)
              · ftactic =>
                  have hv_lt : v.toNat < h.cur_vars.toNat := by
                    have : (BitVec.zeroExtend 64 v).toNat < h.cur_vars.toNat := by grind
                    simp only [BitVec.toNat_setWidth] at this; omega
                  let next := vs.tarjan_reach[h.cur_vars.toNat + v.toNat]'(by omega)
                  have hnext_get : next =
                      vs.tarjan_reach[h.cur_vars.toNat + v.toNat]?.getD 0xFFFFFFFF#32 := by
                    dsimp only [next]; rw [List.getElem?_eq_getElem (by omega)]; rfl
                  have hnext_ff : next = 0xFFFFFFFF#32 := by dsimp only [next]; grind
                  let last := vs.glue_used[swpGuLast]'(by unfold swpGuLast; omega)
                  have hlast_get : last = vs.glue_used[swpGuLast]?.getD 0xFFFFFFFF#32 := by
                    dsimp only [last]
                    rw [List.getElem?_eq_getElem (by unfold swpGuLast; omega)]; rfl
                  refine wp_join_state (fun _ : Unit => ()) (fun _ mj => Q () mj)
                    (fun _ _ mj hmj => by rw [Blocks.get_here]; exact hJ0 () _ hmj)
                    (fun J1 hJ1 => by
                      sym =>
                        fsteps_nogrp
                        · ftactic =>
                            have hlne_v : last ≠ v := by dsimp only [last, swpGuLast]; grind
                            have hnm : v.toNat ∉ nodes :=
                              swp_not_mem_of_next_ff_ne_last hcv_lt31 hs
                                (hnext_get.symm.trans hnext_ff) (hlast_get ▸ hlne_v)
                            have hlast_lt := sweepSchedList_last_lt hcv_lt31 hs
                            refine wp_join_state (fun _ : List (BitVec 32) × List (BitVec 32) => ())
                              (fun st mj =>
                                st.1 = (if last = 0xFFFFFFFF#32 then vs.tarjan_reach
                                        else vs.tarjan_reach.set
                                          (h.cur_vars.toNat + last.toNat) v) ∧
                                st.2 = (if last = 0xFFFFFFFF#32 then vs.glue_used.set swpGuFirst v
                                        else vs.glue_used) ∧
                                (Eq (h.At hp) ⋆ array (t := i32) h.flags vs.flags ⋆
                                  array (t := i32) h.tarjan_reach st.1 ⋆
                                  array (t := i32) h.glue_used st.2 ⋆ R) mj)
                              (fun _ ⟨trc1, gu1⟩ mj ⟨htrc1, hgu1, hmj⟩ => by
                                rw [Blocks.get_here]
                                dsimp only at htrc1 hgu1 hmj
                                have htrc1_len : trc1.length = 2 * h.max_vars.toNat := by
                                  rw [htrc1]; split <;> simp [htrc_len]
                                have hgu1_len : gu1.length = 64 := by
                                  rw [hgu1]; split <;> simp [hgu_len]
                                sym =>
                                  fsteps
                                  ftactic =>
                                    let trc2 := (trc1.set v.toNat last).set
                                      (h.cur_vars.toNat + v.toNat) 0xFFFFFFFF#32
                                    let gu2 := gu1.set swpGuLast v
                                    have happ := sweepSchedList_append_new hcv_lt31 hgu_len
                                      (by omega) hs hv_lt hnm
                                    have hgu_other : ∀ i < 64, i ≠ swpGuFirst → i ≠ swpGuLast →
                                        gu2[i]? = vs.glue_used[i]? := fun i hi h1 h2 => by
                                      dsimp only [gu2]
                                      rw [List.getElem?_set_ne (Ne.symm h2), hgu1]
                                      split
                                      · rw [List.getElem?_set_ne (Ne.symm h1)]
                                      · rfl
                                    obtain ⟨trc', gu', hm_end, htrc', hgu'⟩ :
                                        ∃ trc' gu',
                                          (Eq (h.At hp) ⋆ array (t := i32) h.flags vs.flags ⋆
                                            array (t := i32) h.tarjan_reach trc' ⋆
                                            array (t := i32) h.glue_used gu' ⋆ R) _ ∧
                                          trc' = trc2 ∧ gu' = gu2 :=
                                      ⟨_, _, sep_cast (by assumption) (by ac_rfl),
                                        by dsimp only [trc2, last, swpGuLast]; grind,
                                        by dsimp only [gu2, swpGuLast]; grind⟩
                                    rw [htrc', hgu'] at hm_end
                                    refine hJ1 () _ (hQ trc2 gu2 _
                                      (by dsimp only [trc2]; simp [htrc1_len])
                                      (by dsimp only [gu2]; simp [hgu1_len]) hgu_other
                                      ⟨nodes ++ [v.toNat], ?_⟩
                                      (siHeap_eq_arrSet (vs := vs) ▸ hm_end))
                                    dsimp only [trc2, gu2]
                                    rw [htrc1, hgu1, hlast_get]
                                    exact happ)
                              (fun J hJ => by
                                sym =>
                                  fsteps
                                  · ftactic =>
                                      have hlf : last = 0xFFFFFFFF#32 := by
                                        dsimp only [last, swpGuLast]; grind
                                      refine hJ (vs.tarjan_reach, _) _
                                        ⟨by simp [hlf], ?_, sep_cast (by assumption) (by ac_rfl)⟩
                                      simp only [hlf, ↓reduceIte]; dsimp only [swpGuFirst]; grind
                                  · ftactic =>
                                      have hlne : last ≠ 0xFFFFFFFF#32 := by
                                        dsimp only [last, swpGuLast]; grind
                                      have hlast_cv :
                                          (vs.glue_used[7]'(by omega)).toNat <
                                            h.cur_vars.toNat := by
                                        rcases hlast_lt with ⟨hff, _⟩ | ⟨_, a, _, ha, hla⟩
                                        · exact absurd (hlast_get.trans hff) hlne
                                        · change last.toNat < h.cur_vars.toNat
                                          rw [hlast_get, hla, BitVec.toNat_ofNat,
                                            Nat.mod_eq_of_lt (by omega)]; exact ha
                                      sym =>
                                        fsteps
                                        ftactic =>
                                          refine hJ (_, vs.glue_used) _
                                            ⟨?_, by simp [hlne],
                                              sep_cast (by assumption) (by ac_rfl)⟩
                                          simp only [hlne, ↓reduceIte]
                                          dsimp only [last, swpGuLast]; grind)
                        · ftactic =>
                            exact hJ1 () _ (hQ vs.tarjan_reach vs.glue_used m htrc_len hgu_len
                              (fun _ _ _ _ => rfl) ⟨nodes, hs⟩
                              (siHeap_eq_arrSet (vs := vs) ▸ hm0))))

end LeanQbe.T.Examples.Kissat.Proofs.Sweep
