/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Sweep.kissat_sweep_schedule_outer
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
# WP Soundness Proof for `kissat_sweep_schedule_outer`
(`Proofs.Sweep.kissat_sweep_schedule_outer`)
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

private abbrev schedHeap (hp : BitVec 64) (h : FullHdr) (fl trc gu : List (BitVec 32))
    (R : Mem 64 → Prop) : Mem 64 → Prop :=
  Eq (h.At hp) ⋆
  array (t := i32) h.flags fl ⋆
  array (t := i32) h.tarjan_reach trc ⋆
  array (t := i32) h.glue_used gu ⋆
  R

private theorem schedHeap_eq_arrSet {hp : BitVec 64} {h : FullHdr} {vs : ArrVals}
    {trc gu : List (BitVec 32)} {R : Mem 64 → Prop} :
    schedHeap hp h vs.flags trc gu R =
      (Eq (h.At hp) ⋆ ArrSet h sweepScheduleArrs
        ((vs.set .tarjan_reach trc).set .glue_used gu) ⋆ R) := by
  dsimp only [schedHeap]
  unfold sweepScheduleArrs ArrSet
  simp only [List.map_cons, List.map_nil, ArrSet.sepL, arrset_simp, sep_emp, sep_assoc]

/-- FrameCalc WP soundness proof for `kissat_sweep_schedule_outer`. -/
public theorem kissat_sweep_schedule_outer_wp (Γ : Env) :
    ∀ args m Q X, sweepScheduleOuterSpec args m Q X →
      Func.wp Γ kissat_sweep_schedule_outer_body args m Q X := by
  rintro ⟨hp, v, ⟨⟩⟩ m Q X ⟨h, vs, nodes, R, hb, hlens, hs, hnm, hm, hQ⟩
  have htrc_len : vs.tarjan_reach.length = 2 * h.max_vars.toNat :=
    hlens .tarjan_reach (by decide)
  have hgu_len : vs.glue_used.length = 64 := hlens .glue_used (by decide)
  have hcv_le : h.cur_vars.toNat ≤ h.max_vars.toNat := hb.dense.cur_vars_le
  have hmv_lt : h.max_vars.toNat < 2 * dimacsBound := hb.dense.max_vars_lt
  have hcv_lt31 : h.cur_vars.toNat < 2 ^ 31 := by unfold dimacsBound at hmv_lt; omega
  have hm0 : schedHeap hp h vs.flags vs.tarjan_reach vs.glue_used R m := by
    have heq := schedHeap_eq_arrSet (hp := hp) (h := h) (vs := vs)
      (trc := vs.tarjan_reach) (gu := vs.glue_used) (R := R)
    have hvs : (vs.set .tarjan_reach vs.tarjan_reach).set .glue_used vs.glue_used = vs := by
      cases vs; rfl
    rw [hvs] at heq; exact heq ▸ hm
  dsimp only [schedHeap] at hm0
  clear hm
  unfold Func.wp kissat_sweep_schedule_outer_body
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hge : ¬ (v.toNat < h.cur_vars.toNat) := by
          have : (BitVec.zeroExtend 64 v).toNat ≥ h.cur_vars.toNat := by grind
          simp only [BitVec.toNat_setWidth] at this; omega
        have hret := schedHeap_eq_arrSet (hp := hp) (h := h) (vs := vs)
          (trc := vs.tarjan_reach) (gu := vs.glue_used) (R := R)
        exact hQ vs.tarjan_reach vs.glue_used m htrc_len hgu_len (fun _ _ _ _ => rfl)
          (by simp [hge, hs]) (hret ▸ hm0)
    · ftactic =>
        have hv_lt : v.toNat < h.cur_vars.toNat := by
          have : (BitVec.zeroExtend 64 v).toNat < h.cur_vars.toNat := by grind
          simp only [BitVec.toNat_setWidth] at this; omega
        have hfirst_lt := sweepSchedList_first_lt hcv_lt31 hs
        let first := vs.glue_used[swpGuFirst]'(by unfold swpGuFirst; omega)
        have hfirst_get : first = vs.glue_used[swpGuFirst]?.getD 0xFFFFFFFF#32 := by
          dsimp only [first]; rw [List.getElem?_eq_getElem (by unfold swpGuFirst; omega)]; rfl
        have hsw_next_addr : ∀ idx : BitVec 32, idx.toNat < h.cur_vars.toNat →
            h.tarjan_reach + h.cur_vars * 4#64 + BitVec.zeroExtend 64 idx * 4#64 =
              h.tarjan_reach + BitVec.ofNat 64 (h.cur_vars.toNat + idx.toNat) * 4#64 := by
          intro idx hidx; bv_omega
        refine wp_join_state (fun _ : List (BitVec 32) × List (BitVec 32) => ())
          (fun st mj =>
            st.1 = (if first = 0xFFFFFFFF#32 then vs.tarjan_reach
                    else vs.tarjan_reach.set first.toNat v) ∧
            st.2 = (if first = 0xFFFFFFFF#32 then vs.glue_used.set swpGuLast v
                    else vs.glue_used) ∧
            (Eq (h.At hp) ⋆ array (t := i32) h.flags vs.flags ⋆
              array (t := i32) h.tarjan_reach st.1 ⋆
              array (t := i32) h.glue_used st.2 ⋆ R) mj)
          (fun _ ⟨trc1, gu1⟩ mj ⟨htrc1, hgu1, hmj⟩ => by
            rw [Blocks.get_here]; dsimp only
            dsimp only at htrc1 hgu1 hmj
            have htrc1_len : trc1.length = 2 * h.max_vars.toNat := by
              rw [htrc1]; split <;> simp [htrc_len]
            have hgu1_len : gu1.length = 64 := by
              rw [hgu1]; split <;> simp [hgu_len]
            sym =>
              fsteps
              ftactic =>
                let trc2 :=
                  (trc1.set v.toNat 0xFFFFFFFF#32).set (h.cur_vars.toNat + v.toNat) first
                let gu2 := gu1.set swpGuFirst v
                have hsched := sweepSchedList_prepend hcv_lt31 hgu_len (by omega) hs hv_lt
                  (hnm hv_lt)
                have htrc2_eq : trc2 =
                    ((if vs.glue_used[swpGuFirst]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32
                      then vs.tarjan_reach
                      else vs.tarjan_reach.set
                        (vs.glue_used[swpGuFirst]?.getD 0xFFFFFFFF#32).toNat v).set
                      v.toNat 0xFFFFFFFF#32).set (h.cur_vars.toNat + v.toNat)
                      (vs.glue_used[swpGuFirst]?.getD 0xFFFFFFFF#32) := by
                  dsimp only [trc2]; rw [htrc1, hfirst_get]
                have hgu2_eq : gu2 =
                    (if vs.glue_used[swpGuFirst]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32
                     then vs.glue_used.set swpGuLast v else vs.glue_used).set swpGuFirst v := by
                  dsimp only [gu2]; rw [hgu1, hfirst_get]
                have hgu_other : ∀ i < 64, i ≠ swpGuFirst → i ≠ swpGuLast →
                    gu2[i]? = vs.glue_used[i]? := fun i hi h1 h2 => by
                  dsimp only [gu2]
                  rw [List.getElem?_set_ne (Ne.symm h1), hgu1]
                  split
                  · rw [List.getElem?_set_ne (Ne.symm h2)]
                  · rfl
                obtain ⟨trc', gu', hm_end, htrc', hgu'⟩ :
                    ∃ trc' gu',
                      (Eq (h.At hp) ⋆ array (t := i32) h.flags vs.flags ⋆
                        array (t := i32) h.tarjan_reach trc' ⋆
                        array (t := i32) h.glue_used gu' ⋆ R) _ ∧
                      trc' = trc2 ∧ gu' = gu2 :=
                  ⟨_, _, sep_cast (by assumption) (by ac_rfl),
                    by dsimp only [trc2, first, swpGuFirst]; grind,
                    by dsimp only [gu2, swpGuFirst]; grind⟩
                rw [htrc', hgu'] at hm_end
                exact hQ trc2 gu2 _ (by dsimp only [trc2]; simp [htrc1_len])
                  (by dsimp only [gu2]; simp [hgu1_len]) hgu_other
                  (by simp only [hv_lt, ↓reduceIte, htrc2_eq, hgu2_eq]; exact hsched)
                  (schedHeap_eq_arrSet (vs := vs) ▸ hm_end))
          (fun J hJ => by
            sym =>
              fsteps
              · ftactic =>
                  have heq : first = 0xFFFFFFFF#32 := by dsimp only [first, swpGuFirst]; grind
                  refine hJ (vs.tarjan_reach, _) _
                    ⟨by simp [heq], ?_, sep_cast (by assumption) (by ac_rfl)⟩
                  simp only [heq, ↓reduceIte]; dsimp only [swpGuLast]; grind
              · ftactic =>
                  have hne : first ≠ 0xFFFFFFFF#32 := by dsimp only [first, swpGuFirst]; grind
                  have hfirst_val : (vs.glue_used[6]'(by omega)).toNat < h.cur_vars.toNat := by
                    rcases hfirst_lt with ⟨hff, _⟩ | ⟨a, _, _, ha, hfa⟩
                    · exact absurd (hfirst_get.trans hff) hne
                    · change first.toNat < h.cur_vars.toNat
                      rw [hfirst_get, hfa, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
                      exact ha
                  sym =>
                    fsteps
                    ftactic =>
                      refine hJ (_, vs.glue_used) _
                        ⟨?_, by simp [hne], sep_cast (by assumption) (by ac_rfl)⟩
                      simp only [hne, ↓reduceIte]; dsimp only [first, swpGuFirst]; grind)

end LeanQbe.T.Examples.Kissat.Proofs.Sweep
