/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Sweep.kissat_sweep_next_scheduled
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
# WP Soundness Proof for `kissat_sweep_next_scheduled`
(`Proofs.Sweep.kissat_sweep_next_scheduled`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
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

private abbrev nsHeap (hp : BitVec 64) (h : FullHdr) (fl trc gu : List (BitVec 32))
    (R : Mem 64 → Prop) : Mem 64 → Prop :=
  Eq (h.At hp) ⋆
  array (t := i32) h.flags fl ⋆
  array (t := i32) h.tarjan_reach trc ⋆
  array (t := i32) h.glue_used gu ⋆
  R

private theorem nsHeap_eq_arrSet {hp : BitVec 64} {h : FullHdr} {vs : ArrVals}
    {trc gu : List (BitVec 32)} {R : Mem 64 → Prop} :
    nsHeap hp h vs.flags trc gu R =
      (Eq (h.At hp) ⋆ ArrSet h sweepScheduleArrs
        ((vs.set .tarjan_reach trc).set .glue_used gu) ⋆ R) := by
  dsimp only [nsHeap]
  unfold sweepScheduleArrs ArrSet
  simp only [List.map_cons, List.map_nil, ArrSet.sepL, arrset_simp, sep_emp, sep_assoc]

/-- FrameCalc WP soundness proof for `kissat_sweep_next_scheduled`. -/
public theorem kissat_sweep_next_scheduled_wp (Γ : Env) :
    ∀ args m Q X, sweepNextScheduledSpec args m Q X →
      Func.wp Γ kissat_sweep_next_scheduled_body args m Q X := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨h, vs, nodes, R, hb, hlens, hs, hm, hQ⟩
  have htrc_len : vs.tarjan_reach.length = 2 * h.max_vars.toNat :=
    hlens .tarjan_reach (by decide)
  have hgu_len : vs.glue_used.length = 64 := hlens .glue_used (by decide)
  have hcv_le : h.cur_vars.toNat ≤ h.max_vars.toNat := hb.dense.cur_vars_le
  have hmv_lt : h.max_vars.toNat < 2 * dimacsBound := hb.dense.max_vars_lt
  have hcv_lt31 : h.cur_vars.toNat < 2 ^ 31 := by unfold dimacsBound at hmv_lt; omega
  have hm0 : nsHeap hp h vs.flags vs.tarjan_reach vs.glue_used R m := by
    have heq := nsHeap_eq_arrSet (hp := hp) (h := h) (vs := vs)
      (trc := vs.tarjan_reach) (gu := vs.glue_used) (R := R)
    have hvs : (vs.set .tarjan_reach vs.tarjan_reach).set .glue_used vs.glue_used = vs := by
      cases vs; rfl
    rw [hvs] at heq; exact heq ▸ hm
  dsimp only [nsHeap] at hm0
  clear hm
  let res := vs.glue_used[swpGuLast]'(by unfold swpGuLast; omega)
  have hres_get : res = vs.glue_used[swpGuLast]?.getD 0xFFFFFFFF#32 := by
    dsimp only [res]; rw [List.getElem?_eq_getElem (by unfold swpGuLast; omega)]; rfl
  have hlast_case := sweepSchedList_last_lt hcv_lt31 hs
  unfold Func.wp kissat_sweep_next_scheduled_body
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hres_ff : res = 0xFFFFFFFF#32 := by dsimp only [res, swpGuLast]; grind
        have hnil : nodes = [] := by
          rcases hlast_case with ⟨_, hn⟩ | ⟨_, v, _, hv, hlv⟩
          · exact hn
          · have : res ≠ 0xFFFFFFFF#32 := fun heq => by
              have hmod := congrArg BitVec.toNat (hres_get.symm.trans heq |>.symm.trans hlv)
              simp only [BitVec.toNat_ofNat] at hmod; omega
            exact absurd hres_ff this
        have hret := nsHeap_eq_arrSet (hp := hp) (h := h) (vs := vs)
          (trc := vs.tarjan_reach) (gu := vs.glue_used) (R := R)
        exact hQ 0xFFFFFFFF#32 vs.tarjan_reach vs.glue_used m htrc_len hgu_len
          (fun _ _ _ _ => rfl) (Or.inl ⟨rfl, hnil, hnil ▸ hs⟩) (hret ▸ hm0)
    · ftactic =>
        have hres_ne : res ≠ 0xFFFFFFFF#32 := by dsimp only [res, swpGuLast]; grind
        obtain ⟨init, v, happ, hv_lt, hlv⟩ :
            ∃ init v, nodes = init ++ [v] ∧ v < h.cur_vars.toNat ∧
              vs.glue_used[swpGuLast]?.getD 0xFFFFFFFF#32 = BitVec.ofNat 32 v := by
          rcases hlast_case with ⟨hff, _⟩ | hgood
          · exact absurd (hres_get.trans hff) hres_ne
          · exact hgood
        have hres_nat : res.toNat = v := by
          rw [hres_get, hlv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        have hres_lt : res.toNat < h.cur_vars.toNat := by omega
        have hres_lt' : (vs.glue_used[7]'(by omega)).toNat < h.cur_vars.toNat := hres_lt
        have hs_app : SweepSchedList h.cur_vars.toNat vs.glue_used vs.tarjan_reach
            (init ++ [res.toNat]) := by
          rw [hres_nat]; exact happ ▸ hs
        let prev := vs.tarjan_reach[res.toNat]'(by omega)
        have hprev_get : prev = vs.tarjan_reach[res.toNat]?.getD 0xFFFFFFFF#32 := by
          dsimp only [prev]; rw [List.getElem?_eq_getElem (by omega)]; rfl
        have hprev_lt : prev ≠ 0xFFFFFFFF#32 → prev.toNat < h.cur_vars.toNat := by
          intro hpne
          have hslot := hs_app.2.2.2.2.2 init.length (by simp)
          have hel : (init ++ [res.toNat])[init.length]'(by simp) = res.toNat := by simp
          rw [hel] at hslot
          have h1 := hslot.1
          by_cases h0 : 0 < init.length
          · simp only [h0, ↓reduceDIte] at h1
            have hel' : (init ++ [res.toNat])[init.length - 1]'(by simp; omega) =
                init[init.length - 1]'(by omega) := List.getElem_append_left (by omega)
            rw [hel'] at h1
            have hlt_cv : init[init.length - 1]'(by omega) < h.cur_vars.toNat :=
              hs_app.2.1 _ (List.mem_append_left _ (List.getElem_mem (by omega)))
            rw [hprev_get, h1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hlt_cv
          · simp only [h0, ↓reduceDIte] at h1
            exact absurd (hprev_get.trans h1) hpne
        let trc1 := vs.tarjan_reach.set res.toNat 0xFFFFFFFF#32
        sym =>
          fsteps_nogrp
          ftactic =>
            refine wp_join_state (fun _ : List (BitVec 32) × List (BitVec 32) => ())
              (fun st mj =>
                st.1 = (if prev = 0xFFFFFFFF#32 then trc1
                        else trc1.set (h.cur_vars.toNat + prev.toNat) 0xFFFFFFFF#32) ∧
                st.2 = (if prev = 0xFFFFFFFF#32 then vs.glue_used.set swpGuFirst 0xFFFFFFFF#32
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
                sym =>
                  fsteps
                  ftactic =>
                    let gu2 := gu1.set swpGuLast prev
                    have hpop := sweepSchedList_popLast hcv_lt31 hgu_len (by omega) hres_lt hs_app
                    have htrc2_eq : trc2 =
                        (if vs.tarjan_reach[res.toNat]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32
                         then vs.tarjan_reach.set res.toNat 0xFFFFFFFF#32
                         else (vs.tarjan_reach.set res.toNat 0xFFFFFFFF#32).set
                           (h.cur_vars.toNat +
                             (vs.tarjan_reach[res.toNat]?.getD 0xFFFFFFFF#32).toNat)
                           0xFFFFFFFF#32) := by
                      rw [htrc2, ← hprev_get]
                    have hgu2_eq : gu2 =
                        (if vs.tarjan_reach[res.toNat]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32
                         then vs.glue_used.set swpGuFirst 0xFFFFFFFF#32
                         else vs.glue_used).set swpGuLast
                          (vs.tarjan_reach[res.toNat]?.getD 0xFFFFFFFF#32) := by
                      dsimp only [gu2]; rw [hgu1, ← hprev_get]
                    have hgu_other : ∀ i < 64, i ≠ swpGuFirst → i ≠ swpGuLast →
                        gu2[i]? = vs.glue_used[i]? := fun i hi h1 h2 => by
                      dsimp only [gu2]
                      rw [List.getElem?_set_ne (Ne.symm h2), hgu1]
                      split
                      · rw [List.getElem?_set_ne (Ne.symm h1)]
                      · rfl
                    obtain ⟨gu', hm_end, hgu'⟩ :
                        ∃ gu',
                          (Eq (h.At hp) ⋆ array (t := i32) h.flags vs.flags ⋆
                            array (t := i32) h.tarjan_reach trc2 ⋆
                            array (t := i32) h.glue_used gu' ⋆ R) _ ∧
                          gu' = gu2 :=
                      ⟨_, sep_cast (by assumption) (by ac_rfl),
                        by dsimp only [gu2, prev, res, swpGuLast]; grind⟩
                    rw [hgu'] at hm_end
                    exact hQ res trc2 gu2 _ htrc2_len (by dsimp only [gu2]; simp [hgu1_len])
                      hgu_other
                      (Or.inr ⟨hres_lt, init, by rw [hres_nat]; exact happ,
                        by rw [htrc2_eq, hgu2_eq]; exact hpop⟩)
                      (nsHeap_eq_arrSet (vs := vs) ▸ hm_end))
              (fun J hJ => by
                sym =>
                  fsteps
                  · ftactic =>
                      have hpf : prev = 0xFFFFFFFF#32 := by
                        dsimp only [prev, res, swpGuLast]; grind
                      refine hJ (_, _) _ ⟨?_, ?_, sep_cast (by assumption) (by ac_rfl)⟩
                      · simp only [hpf, ↓reduceIte]; dsimp only [trc1, res, swpGuLast]; grind
                      · simp only [hpf, ↓reduceIte]; dsimp only [swpGuFirst]; grind
                  · ftactic =>
                      have hpne : prev ≠ 0xFFFFFFFF#32 := by
                        dsimp only [prev, res, swpGuLast]; grind
                      have hplt :
                          (vs.tarjan_reach[(vs.glue_used[7]'(by omega)).toNat]'(by omega)).toNat
                            < h.cur_vars.toNat := hprev_lt hpne
                      sym =>
                        fsteps
                        ftactic =>
                          refine hJ (_, vs.glue_used) _
                            ⟨?_, by simp [hpne], sep_cast (by assumption) (by ac_rfl)⟩
                          simp only [hpne, ↓reduceIte]
                          dsimp only [trc1, prev, res, swpGuLast]; grind)

end LeanQbe.T.Examples.Kissat.Proofs.Sweep
