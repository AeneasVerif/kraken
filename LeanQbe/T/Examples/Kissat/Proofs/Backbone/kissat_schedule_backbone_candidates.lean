/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Backbone.kissat_schedule_backbone_candidates
public import LeanQbe.T.Examples.Kissat.Src.Backbone
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Backbone.Basic
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb

/-!
# WP Soundness Proof for `kissat_schedule_backbone_candidates`
(`Proofs.Backbone.kissat_schedule_backbone_candidates`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.Kissat.Proofs.Backbone

open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Backbone
open LeanQbe.T.Examples.Kissat.Src.Backbone

private theorem bb_sched_add1 {x : BitVec 64} (hx : x.toNat + 1 < 2 ^ 64) :
    (x + 1#64).toNat = x.toNat + 1 := by
  rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.mod_eq_of_lt hx]

private theorem bb_sched_shl1_div1 (v : BitVec 64) (hv : v.toNat < 2 ^ 63) :
    (v <<< 1#64).toNat / 1 = 2 * v.toNat := by
  rw [Nat.div_one]; exact bv64_shl1_nat (by omega)

private theorem bb_sched_idx4 (x : BitVec 64) (hx : 4 * x.toNat < 2 ^ 64) :
    x.toNat * (4 % 2 ^ 64) % 2 ^ 64 / 4 = x.toNat := by
  change x.toNat * 4 % 2 ^ 64 / 4 = x.toNat
  rw [Nat.mul_comm, Nat.mod_eq_of_lt hx]
  exact Nat.mul_div_right _ (by decide : 0 < 4)

private theorem bb_sched_shl_tr (v : BitVec 64) {cv : Nat} (hv : v.toNat < cv)
    (hcv : cv < 2 ^ 29) : ((v <<< 1#64).truncate 32).toNat < 2 * cv := by
  change ((v <<< (1 : Nat)).setWidth 32).toNat < 2 * cv
  rw [BitVec.toNat_setWidth, bv64_shl1_nat (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

private theorem bb_sched_shl1_tr (v : BitVec 64) {cv : Nat} (hv : v.toNat < cv)
    (hcv : cv < 2 ^ 29) : (((v <<< 1#64) ||| 1#64).truncate 32).toNat < 2 * cv := by
  change (((v <<< (1 : Nat)) ||| 1#64).setWidth 32).toNat < 2 * cv
  rw [bv64_shl1_or1_setWidth32 (by omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  omega

private theorem bb_sched_ws_set_lt (ws : List (BitVec 32)) (cn : BitVec 64) (val : BitVec 32)
    {bound : Nat} (hlt : ∀ i < cn.toNat, (ws[i]?.getD 0#32).toNat < bound)
    (hcn_w : cn.toNat < ws.length) (hval : val.toNat < bound)
    (hidx : cn.toNat * (4 % 2 ^ 64) % 2 ^ 64 / 4 = cn.toNat)
    (hcn1 : (cn + 1#64).toNat = cn.toNat + 1) :
    ∀ i < (cn + 1#64).toNat,
      ((ws.set (cn.toNat * (4 % 2 ^ 64) % 2 ^ 64 / 4) val)[i]?.getD 0#32).toNat < bound := by
  intro i hi
  rw [hcn1] at hi
  rw [hidx]
  by_cases hie : i = cn.toNat
  · subst hie; rw [List.getElem?_set_self hcn_w, Option.getD_some]; exact hval
  · rw [List.getElem?_set_ne (Ne.symm hie)]; exact hlt i (by omega)

private theorem bb_sched_val0 (vals : List (BitVec 8)) (v : BitVec 64)
    (hshl : (v <<< 1#64).toNat / 1 = 2 * v.toNat) (hlen : 2 * v.toNat < vals.length)
    (h : BitVec.signExtend 32 (vals[(v <<< 1#64).toNat / 1]'(by rw [hshl]; omega)) =
      BitVec.ofNat 32 0) : vals[2 * v.toNat]?.getD 0#8 = 0#8 := by
  simp only [hshl] at h
  rw [List.getElem?_eq_getElem hlen, Option.getD_some]
  exact (bv8_sext32_eq0 _).mp h

private theorem bb_sched_val_nz (vals : List (BitVec 8)) (v : BitVec 64)
    (hshl : (v <<< 1#64).toNat / 1 = 2 * v.toNat) (hlen : 2 * v.toNat < vals.length)
    (h : BitVec.signExtend 32 (vals[(v <<< 1#64).toNat / 1]'(by rw [hshl]; omega)) ≠
      BitVec.ofNat 32 0) : vals[2 * v.toNat]?.getD 0#8 ≠ 0#8 := by
  simp only [hshl] at h
  intro h0
  rw [List.getElem?_eq_getElem hlen, Option.getD_some] at h0
  exact h ((bv8_sext32_eq0 _).mpr h0)

private theorem bb_sched_fl_and_eq (fl : List (BitVec 32)) (v : BitVec 64) (mask : BitVec 32)
    (hidx : v.toNat * (4 % 2 ^ 64) % 2 ^ 64 / 4 = v.toNat) (hlen : v.toNat < fl.length)
    (h : (fl[v.toNat * (4 % 2 ^ 64) % 2 ^ 64 / 4]'(by rw [hidx]; omega) &&& mask) = 0#32) :
    (fl[v.toNat]?.getD 0#32 &&& mask) = 0#32 := by
  simp only [hidx] at h
  rwa [List.getElem?_eq_getElem hlen, Option.getD_some]

private theorem bb_sched_fl_and_ne (fl : List (BitVec 32)) (v : BitVec 64) (mask : BitVec 32)
    (hidx : v.toNat * (4 % 2 ^ 64) % 2 ^ 64 / 4 = v.toNat) (hlen : v.toNat < fl.length)
    (h : (fl[v.toNat * (4 % 2 ^ 64) % 2 ^ 64 / 4]'(by rw [hidx]; omega) &&& mask) ≠ 0#32) :
    (fl[v.toNat]?.getD 0#32 &&& mask) ≠ 0#32 := by
  simp only [hidx] at h
  rwa [List.getElem?_eq_getElem hlen, Option.getD_some]

/-- FrameCalc WP soundness proof for `kissat_schedule_backbone_candidates`. -/
public theorem kissat_schedule_backbone_candidates_wp (Γ : Env) :
    ∀ a m Q X, scheduleBackboneCandidatesSpec a m Q X →
      Func.wp Γ kissat_schedule_backbone_candidates_body a m Q X := by
  rintro ⟨hp, ⟨⟩⟩ m0 Q X ⟨h, fl, vals, ws1, R, hok, hm0, hQ⟩
  have hcv_lt : h.cur_vars.toNat < 2 ^ 29 := hok.cur_vars_lt
  have hfl_len : h.cur_vars.toNat ≤ fl.length := hok.fl_len
  have hvals_len : 2 * h.cur_vars.toNat ≤ vals.length := hok.vals_len
  have hws1_len : 2 * h.cur_vars.toNat ≤ ws1.length := hok.ws1_len
  let St1 := BitVec 64 × BitVec 64 × BitVec 64 × List (BitVec 32)
  let Inv1 : St1 → Mem 64 → Prop := fun (cn, nr, v, ws1') m1 =>
    ws1'.length = ws1.length ∧ v.toNat ≤ h.cur_vars.toNat ∧
    cn.toNat = bbSumTo (bbPrio fl vals) v.toNat ∧
    nr.toNat = bbSumTo (bbUnprio fl vals) v.toNat ∧
    (∀ i < cn.toNat, (ws1'[i]?.getD 0#32).toNat < 2 * h.cur_vars.toNat) ∧
    (Eq (h.At hp) ⋆ array (t := i32) h.flags fl ⋆ array (t := i8) h.values vals ⋆
      array (t := i32) h.work_stk1 ws1' ⋆ R) m1
  unfold Func.wp kissat_schedule_backbone_candidates_body
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_while_state (α := St1) (fun st => (st.1, st.2.1, st.2.2.1, ()))
        (fun st => h.cur_vars.toNat - st.2.2.1.toNat) Inv1 ?_ ?_
      · intro _ hL1
        sym =>
          fsteps_nogrp
          ftactic =>
            exact hL1 (0#64, 0#64, 0#64, ws1) m0
              ⟨rfl, Nat.zero_le _, rfl, rfl, (fun _ hi => by cases hi), hm0⟩
      · rintro _ ⟨cn, nr, v, ws1'⟩ m1 ⟨hws_l, hv_le, hcn, hnr, hlt, hm1⟩ hL1
        rw [Blocks.get_here]
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hv_lt : v.toNat < h.cur_vars.toNat := by assumption
              have hv_idx : v.toNat * (4 % 2 ^ 64) % 2 ^ 64 / 4 = v.toNat :=
                bb_sched_idx4 v (by omega)
              have hv_shl : (v <<< 1#64).toNat / 1 = 2 * v.toNat :=
                bb_sched_shl1_div1 v (by omega)
              have hv_shl_tr := bb_sched_shl_tr v hv_lt hcv_lt
              have hv_shl1_tr := bb_sched_shl1_tr v hv_lt hcv_lt
              have hsum_v1 := bbSumTo_prio_unprio_le fl vals (v.toNat + 1)
              have hsum_v0 := bbSumTo_prio_unprio_le fl vals v.toNat
              let J1Ty := BitVec 64 × BitVec 64 × List (BitVec 32)
              let J1Inv : J1Ty → Mem 64 → Prop := fun (cn', nr', ws') m' =>
                ws'.length = ws1.length ∧
                cn'.toNat = bbSumTo (bbPrio fl vals) (v.toNat + 1) ∧
                nr'.toNat = bbSumTo (bbUnprio fl vals) (v.toNat + 1) ∧
                (∀ i < cn'.toNat, (ws'[i]?.getD 0#32).toNat < 2 * h.cur_vars.toNat) ∧
                (Eq (h.At hp) ⋆ array (t := i32) h.flags fl ⋆ array (t := i8) h.values vals ⋆
                  array (t := i32) h.work_stk1 ws' ⋆ R) m'
              refine wp_join_state (α := J1Ty) (fun st => (st.1, st.2.1, ())) J1Inv ?_ ?_
              · rintro _ ⟨cn', nr', ws'⟩ m' ⟨hws', hcn', hnr', hlt', hm'⟩
                rw [Blocks.get_here]
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    have hv1 : (v + 1#64).toNat = v.toNat + 1 := bb_sched_add1 (by omega)
                    exact hL1 (cn', nr', v + 1#64, ws') m' (by dsimp only; rw [hv1]; omega)
                      ⟨hws', by rw [hv1]; omega,
                        by rw [hv1]; exact hcn',
                        by rw [hv1]; exact hnr',
                        hlt', hm'⟩
              · intro _ hJ1
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      have hfl_nz := bb_sched_fl_and_ne fl v flActive hv_idx (by omega)
                        (by assumption)
                      have hval_get := bb_sched_val0 vals v hv_shl (by omega) (by assumption)
                      let J1mInv : J1Ty → Mem 64 → Prop := fun (cnm, nrm, wsm) mm =>
                        wsm.length = ws1.length ∧
                        cnm.toNat = bbSumTo (bbPrio fl vals) v.toNat +
                          (if (fl[v.toNat]?.getD 0#32 &&& flBone0) ≠ 0#32 then 1 else 0) ∧
                        nrm.toNat = bbSumTo (bbUnprio fl vals) v.toNat +
                          (if (fl[v.toNat]?.getD 0#32 &&& flBone0) = 0#32 then 1 else 0) ∧
                        (∀ i < cnm.toNat, (wsm[i]?.getD 0#32).toNat < 2 * h.cur_vars.toNat) ∧
                        (Eq (h.At hp) ⋆ array (t := i32) h.flags fl ⋆
                          array (t := i8) h.values vals ⋆ array (t := i32) h.work_stk1 wsm ⋆ R) mm
                      refine wp_join_state (α := J1Ty) (fun st => (st.1, st.2.1, ()))
                        J1mInv ?_ ?_
                      · rintro _ ⟨cnm, nrm, wsm⟩ mm ⟨hwsm, hcnm, hnrm, hltm, hmm⟩
                        rw [Blocks.get_here]
                        sym =>
                          fsteps_nogrp
                          ftactic =>
                            refine wp_join_state (α := J1Ty)
                              (fun st => (st.1, st.2.1, ())) J1Inv ?_ ?_
                            · rintro _ ⟨cne, nre, wse⟩ me hcne
                              rw [Blocks.get_here]; exact hJ1 (cne, nre, wse) me hcne
                            · intro _ hJ1e
                              have hprio_step : bbSumTo (bbPrio fl vals) (v.toNat + 1) =
                                  bbSumTo (bbPrio fl vals) v.toNat +
                                    ((if (fl[v.toNat]?.getD 0#32 &&& flBone0) ≠ 0#32 then 1 else 0)
                                     +
                                     (if (fl[v.toNat]?.getD 0#32 &&& flBone1) ≠ 0#32 then 1 else 0))
                                    := by
                                dsimp only [bbSumTo, bbPrio]
                                simp only [hfl_nz, hval_get, ↓reduceIte, ne_eq,
                                  not_false_eq_true, and_self]
                              have hunprio_step : bbSumTo (bbUnprio fl vals) (v.toNat + 1) =
                                  bbSumTo (bbUnprio fl vals) v.toNat +
                                    ((if (fl[v.toNat]?.getD 0#32 &&& flBone0) = 0#32 then 1 else 0)
                                     +
                                     (if (fl[v.toNat]?.getD 0#32 &&& flBone1) = 0#32 then 1 else 0))
                                    := by
                                dsimp only [bbSumTo, bbUnprio]
                                simp only [hfl_nz, hval_get, ↓reduceIte, ne_eq,
                                  not_false_eq_true, and_self]
                              have hcnm_le : cnm.toNat + nrm.toNat ≤ 2 * v.toNat + 1 := by
                                by_cases hb0 : (fl[v.toNat]?.getD 0#32 &&& flBone0) = 0#32 <;>
                                  simp [hb0] at hcnm hnrm <;> omega
                              have hcnm_lt : cnm.toNat < 2 * h.cur_vars.toNat := by omega
                              have hnrm_lt : nrm.toNat < 2 * h.cur_vars.toNat := by omega
                              have hcnm_idx := bb_sched_idx4 cnm (by omega)
                              sym =>
                                fsteps_nogrp
                                · ftactic =>
                                    have hb1 := bb_sched_fl_and_ne fl v flBone1 hv_idx (by omega)
                                      (by assumption)
                                    have hcnm_w : cnm.toNat < wsm.length := by omega
                                    sym =>
                                      fsteps_nogrp
                                      ftactic =>
                                        have hcnm1 : (cnm + 1#64).toNat = cnm.toNat + 1 :=
                                          bb_sched_add1 (by omega)
                                        refine hJ1e (cnm + 1#64, nrm,
                                          wsm.set (cnm.toNat * (4 % 2 ^ 64) % 2 ^ 64 / 4)
                                            (((v <<< BitVec.signExtend 64 1#32) ||| 1#64).truncate
                                              32)) _
                                          ⟨by simp [hwsm],
                                           by rw [hprio_step, hcnm1, hcnm]; simp [hb1]; omega,
                                           by rw [hunprio_step, hnrm]; simp [hb1],
                                           bb_sched_ws_set_lt wsm cnm _ hltm hcnm_w
                                             (by simpa using hv_shl1_tr) hcnm_idx hcnm1,
                                           by framecalc⟩
                                · ftactic =>
                                    have hb1 := bb_sched_fl_and_eq fl v flBone1 hv_idx (by omega)
                                      (by assumption)
                                    exact hJ1e (cnm, nrm + 1#64, wsm) mm
                                      ⟨hwsm, by rw [hprio_step, hcnm]; simp [hb1],
                                       by rw [hunprio_step, bb_sched_add1 (by omega), hnrm]
                                          simp [hb1]; omega,
                                       hltm, hmm⟩
                      · intro _ hJ1m
                        have hcn_lt : cn.toNat < 2 * h.cur_vars.toNat := by omega
                        have hnr_lt : nr.toNat < 2 * h.cur_vars.toNat := by omega
                        have hcn_idx := bb_sched_idx4 cn (by omega)
                        sym =>
                          fsteps_nogrp
                          · ftactic =>
                              have hb0 := bb_sched_fl_and_ne fl v flBone0 hv_idx (by omega)
                                (by assumption)
                              have hcn_w : cn.toNat < ws1'.length := by omega
                              sym =>
                                fsteps_nogrp
                                ftactic =>
                                  have hcn1 : (cn + 1#64).toNat = cn.toNat + 1 :=
                                    bb_sched_add1 (by omega)
                                  refine hJ1m (cn + 1#64, nr,
                                    ws1'.set (cn.toNat * (4 % 2 ^ 64) % 2 ^ 64 / 4)
                                      ((v <<< BitVec.signExtend 64 1#32).truncate 32)) _
                                    ⟨by simp [hws_l],
                                     by rw [hcn1, hcn]; simp [hb0],
                                     by rw [hnr]; simp [hb0],
                                     bb_sched_ws_set_lt ws1' cn _ hlt hcn_w
                                       (by simpa using hv_shl_tr) hcn_idx hcn1,
                                     by framecalc⟩
                          · ftactic =>
                              have hb0 := bb_sched_fl_and_eq fl v flBone0 hv_idx (by omega)
                                (by assumption)
                              exact hJ1m (cn, nr + 1#64, ws1') m1
                                ⟨hws_l, by rw [hcn]; simp [hb0],
                                 by rw [bb_sched_add1 (by omega), hnr]
                                    simp [hb0],
                                 hlt, hm1⟩
                  · ftactic =>
                      have hval_nz := bb_sched_val_nz vals v hv_shl (by omega) (by assumption)
                      exact hJ1 (cn, nr, ws1') m1
                        ⟨hws_l, by dsimp only [bbSumTo, bbPrio]; simp [hval_nz, hcn],
                         by dsimp only [bbSumTo, bbUnprio]; simp [hval_nz, hnr], hlt, hm1⟩
                  · ftactic =>
                      have hfl_z := bb_sched_fl_and_eq fl v flActive hv_idx (by omega)
                        (by assumption)
                      exact hJ1 (cn, nr, ws1') m1
                        ⟨hws_l, by dsimp only [bbSumTo, bbPrio]; simp [hfl_z, hcn],
                         by dsimp only [bbSumTo, bbUnprio]; simp [hfl_z, hnr], hlt, hm1⟩
          · ftactic =>
              have hv_eq : v.toNat = h.cur_vars.toNat := by
                have h1 : ¬ v.toNat < h.cur_vars.toNat := by assumption
                omega
              rw [hv_eq] at hcn hnr
              have hle_sum := bbSumTo_prio_unprio_le fl vals h.cur_vars.toNat
              let JOutTy := BitVec 64 × BitVec 64 × List (BitVec 32)
              let JOutInv : JOutTy → Mem 64 → Prop := fun (cn_out, _, ws_out) m_out =>
                cn_out.toNat ≤ 2 * h.cur_vars.toNat ∧ ws_out.length = ws1.length ∧
                (∀ i < cn_out.toNat, (ws_out[i]?.getD 0#32).toNat < 2 * h.cur_vars.toNat) ∧
                (Eq (h.At hp) ⋆ array (t := i32) h.flags fl ⋆ array (t := i8) h.values vals ⋆
                  array (t := i32) h.work_stk1 ws_out ⋆ R) m_out
              refine wp_join_state (α := JOutTy) (fun st => (st.1, st.2.1, ())) JOutInv ?_ ?_
              · rintro _ ⟨cn_out, v_out, ws_out⟩ m_out ⟨hcn_out, hws_out, hlt_out, hm_out⟩
                rw [Blocks.get_here]
                sym =>
                  fsteps_nogrp
                  ftactic => exact hQ cn_out ws_out m_out hcn_out hws_out hlt_out hm_out
              · intro _ hJOut
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      let St2 := BitVec 64 × BitVec 64 × List (BitVec 32)
                      let Inv2 : St2 → Mem 64 → Prop := fun (cn2, v2, ws2) m2 =>
                        ws2.length = ws1.length ∧ v2.toNat ≤ h.cur_vars.toNat ∧
                        cn2.toNat = cn.toNat + bbSumTo (bbUnprio fl vals) v2.toNat ∧
                        (∀ i < cn2.toNat, (ws2[i]?.getD 0#32).toNat < 2 * h.cur_vars.toNat) ∧
                        (Eq (h.At hp) ⋆ array (t := i32) h.flags fl ⋆
                          array (t := i8) h.values vals ⋆ array (t := i32) h.work_stk1 ws2 ⋆ R) m2
                      refine wp_while_state (α := St2) (fun st => (st.1, st.2.1, ()))
                        (fun st => h.cur_vars.toNat - st.2.1.toNat) Inv2 ?_ ?_
                      · intro _ hL2
                        sym =>
                          fsteps_nogrp
                          ftactic =>
                            exact hL2 (cn, 0#64, ws1') m1
                              ⟨hws_l, Nat.zero_le _, by change cn.toNat = cn.toNat + 0; omega,
                               hlt, hm1⟩
                      · rintro _ ⟨cn2, v2, ws2⟩ m2 ⟨hws2_l, hv2_le, hcn2, hlt2, hm2⟩ hL2
                        rw [Blocks.get_here]
                        sym =>
                          fsteps_nogrp
                          · ftactic =>
                              have hv2_lt : v2.toNat < h.cur_vars.toNat := by assumption
                              have hv2_idx := bb_sched_idx4 v2 (by omega)
                              have hv2_shl := bb_sched_shl1_div1 v2 (by omega)
                              have hv2_shl_tr := bb_sched_shl_tr v2 hv2_lt hcv_lt
                              have hv2_shl1_tr := bb_sched_shl1_tr v2 hv2_lt hcv_lt
                              have hsum_v2 := bbSumTo_mono (bbUnprio fl vals)
                                (by omega : v2.toNat + 1 ≤ h.cur_vars.toNat)
                              have hsum_v2_0 := bbSumTo_mono (bbUnprio fl vals)
                                (by omega : v2.toNat ≤ h.cur_vars.toNat)
                              let J2Ty := BitVec 64 × List (BitVec 32)
                              let J2Inv : J2Ty → Mem 64 → Prop := fun (cn3, ws3) m3 =>
                                ws3.length = ws1.length ∧
                                cn3.toNat = cn.toNat + bbSumTo (bbUnprio fl vals) (v2.toNat + 1) ∧
                                (∀ i < cn3.toNat,
                                  (ws3[i]?.getD 0#32).toNat < 2 * h.cur_vars.toNat) ∧
                                (Eq (h.At hp) ⋆ array (t := i32) h.flags fl ⋆
                                  array (t := i8) h.values vals ⋆
                                  array (t := i32) h.work_stk1 ws3 ⋆ R) m3
                              refine wp_join_state (α := J2Ty) (fun st => (st.1, ())) J2Inv ?_ ?_
                              · rintro _ ⟨cn3, ws3⟩ m3 ⟨hws3_l, hcn3, hlt3, hm3⟩
                                rw [Blocks.get_here]
                                sym =>
                                  fsteps_nogrp
                                  ftactic =>
                                    have hv2_1 : (v2 + 1#64).toNat = v2.toNat + 1 :=
                                      bb_sched_add1 (by omega)
                                    exact hL2 (cn3, v2 + 1#64, ws3) m3
                                      (by dsimp only; rw [hv2_1]; omega)
                                      ⟨hws3_l, by rw [hv2_1]; omega,
                                       by rw [hv2_1]; exact hcn3,
                                       hlt3, hm3⟩
                              · intro _ hJ2
                                sym =>
                                  fsteps_nogrp
                                  · ftactic =>
                                      have hfl2_nz := bb_sched_fl_and_ne fl v2 flActive hv2_idx
                                        (by omega) (by assumption)
                                      have hval2_get := bb_sched_val0 vals v2 hv2_shl (by omega)
                                        (by assumption)
                                      let J2mInv : J2Ty → Mem 64 → Prop := fun (cnm, wsm) mm =>
                                        wsm.length = ws1.length ∧
                                        cnm.toNat = cn.toNat + bbSumTo (bbUnprio fl vals) v2.toNat +
                                          (if (fl[v2.toNat]?.getD 0#32 &&& flBone0) = 0#32
                                           then 1 else 0) ∧
                                        (∀ i < cnm.toNat,
                                          (wsm[i]?.getD 0#32).toNat < 2 * h.cur_vars.toNat) ∧
                                        (Eq (h.At hp) ⋆ array (t := i32) h.flags fl ⋆
                                          array (t := i8) h.values vals ⋆
                                          array (t := i32) h.work_stk1 wsm ⋆ R) mm
                                      refine wp_join_state (α := J2Ty) (fun st => (st.1, ()))
                                        J2mInv ?_ ?_
                                      · rintro _ ⟨cnm, wsm⟩ mm ⟨hwsm, hcnm, hltm, hmm⟩
                                        rw [Blocks.get_here]
                                        sym =>
                                          fsteps_nogrp
                                          ftactic =>
                                            refine wp_join_state (α := J2Ty) (fun st => (st.1, ()))
                                              J2Inv ?_ ?_
                                            · rintro _ ⟨cne, wse⟩ me hcne
                                              rw [Blocks.get_here]; exact hJ2 (cne, wse) me hcne
                                            · intro _ hJ2e
                                              have hunprio_step :
                                                  bbSumTo (bbUnprio fl vals) (v2.toNat + 1) =
                                                  bbSumTo (bbUnprio fl vals) v2.toNat +
                                                    ((if (fl[v2.toNat]?.getD 0#32 &&& flBone0) =
                                                          0#32 then 1 else 0) +
                                                     (if (fl[v2.toNat]?.getD 0#32 &&& flBone1) =
                                                          0#32 then 1 else 0)) := by
                                                dsimp only [bbSumTo, bbUnprio]
                                                simp only [hfl2_nz, hval2_get, ↓reduceIte, ne_eq,
                                                  not_false_eq_true, and_self]
                                              have hcnm_le : cnm.toNat ≤ 2 * h.cur_vars.toNat := by
                                                have := bbUnprio fl vals v2.toNat
                                                rw [hcnm]; omega
                                              have hcnm_idx := bb_sched_idx4 cnm (by omega)
                                              sym =>
                                                fsteps_nogrp
                                                · ftactic =>
                                                    have hb1 := bb_sched_fl_and_eq fl v2 flBone1
                                                      hv2_idx (by omega) (by assumption)
                                                    have hcnm_w : cnm.toNat < wsm.length := by
                                                      have hstep := hunprio_step
                                                      simp [hb1] at hstep
                                                      omega
                                                    sym =>
                                                      fsteps_nogrp
                                                      ftactic =>
                                                        have hcnm1 :
                                                            (cnm + 1#64).toNat = cnm.toNat + 1 :=
                                                          bb_sched_add1 (by omega)
                                                        refine hJ2e (cnm + 1#64,
                                                          wsm.set (cnm.toNat * (4 % 2 ^ 64) %
                                                            2 ^ 64 / 4)
                                                            (((v2 <<< BitVec.signExtend 64 1#32)
                                                              ||| 1#64).truncate 32)) _
                                                          ⟨by simp [hwsm],
                                                           by rw [hunprio_step, hcnm1, hcnm]
                                                              simp [hb1]; omega,
                                                           bb_sched_ws_set_lt wsm cnm _ hltm hcnm_w
                                                             (by simpa using hv2_shl1_tr) hcnm_idx
                                                             hcnm1,
                                                           by framecalc⟩
                                                · ftactic =>
                                                    have hb1 := bb_sched_fl_and_ne fl v2 flBone1
                                                      hv2_idx (by omega) (by assumption)
                                                    exact hJ2e (cnm, wsm) mm
                                                      ⟨hwsm,
                                                       by rw [hunprio_step, hcnm]
                                                          simp [hb1]; omega,
                                                       hltm, hmm⟩
                                      · intro _ hJ2m
                                        have hcn2_lt : cn2.toNat ≤ 2 * h.cur_vars.toNat := by omega
                                        have hcn2_idx := bb_sched_idx4 cn2 (by omega)
                                        sym =>
                                          fsteps_nogrp
                                          · ftactic =>
                                              have hb0 := bb_sched_fl_and_eq fl v2 flBone0 hv2_idx
                                                (by omega) (by assumption)
                                              have hcn2_w : cn2.toNat < ws2.length := by
                                                have hu :
                                                    (if (fl[v2.toNat]?.getD 0#32 &&& flBone0) =
                                                        0#32 then 1 else 0) +
                                                    (if (fl[v2.toNat]?.getD 0#32 &&& flBone1) =
                                                        0#32 then 1 else 0) ≥ 1 := by simp [hb0]
                                                have hu2 : bbUnprio fl vals v2.toNat ≥ 1 := by
                                                  dsimp only [bbUnprio]
                                                  simp [hfl2_nz, hval2_get, hb0]
                                                have : bbSumTo (bbUnprio fl vals) (v2.toNat + 1) =
                                                    bbSumTo (bbUnprio fl vals) v2.toNat +
                                                      bbUnprio fl vals v2.toNat := rfl
                                                omega
                                              sym =>
                                                fsteps_nogrp
                                                ftactic =>
                                                  have hcn2_1 :
                                                      (cn2 + 1#64).toNat = cn2.toNat + 1 :=
                                                    bb_sched_add1 (by omega)
                                                  refine hJ2m (cn2 + 1#64,
                                                    ws2.set (cn2.toNat * (4 % 2 ^ 64) % 2 ^ 64 / 4)
                                                      ((v2 <<< BitVec.signExtend 64 1#32).truncate
                                                        32)) _
                                                    ⟨by simp [hws2_l],
                                                     by rw [hcn2_1, hcn2]; simp [hb0],
                                                     bb_sched_ws_set_lt ws2 cn2 _ hlt2 hcn2_w
                                                       (by simpa using hv2_shl_tr) hcn2_idx hcn2_1,
                                                     by framecalc⟩
                                          · ftactic =>
                                              have hb0 := bb_sched_fl_and_ne fl v2 flBone0 hv2_idx
                                                (by omega) (by assumption)
                                              exact hJ2m (cn2, ws2) m2
                                                ⟨hws2_l, by rw [hcn2]; simp [hb0], hlt2, hm2⟩
                                  · ftactic =>
                                      have hval2_nz := bb_sched_val_nz vals v2 hv2_shl (by omega)
                                        (by assumption)
                                      exact hJ2 (cn2, ws2) m2
                                        ⟨hws2_l,
                                         by dsimp only [bbSumTo, bbUnprio]; simp [hval2_nz, hcn2],
                                         hlt2, hm2⟩
                                  · ftactic =>
                                      have hfl2_z := bb_sched_fl_and_eq fl v2 flActive hv2_idx
                                        (by omega) (by assumption)
                                      exact hJ2 (cn2, ws2) m2
                                        ⟨hws2_l,
                                         by dsimp only [bbSumTo, bbUnprio]; simp [hfl2_z, hcn2],
                                         hlt2, hm2⟩
                          · ftactic =>
                              have hv2_eq : v2.toNat = h.cur_vars.toNat := by
                                have h1 : ¬ v2.toNat < h.cur_vars.toNat := by assumption
                                omega
                              rw [hv2_eq] at hcn2
                              exact hJOut (cn2, v2, ws2) m2 ⟨by omega, hws2_l, hlt2, hm2⟩
                  · ftactic => exact hJOut (cn, v, ws1') m1 ⟨by omega, hws_l, hlt, hm1⟩

end LeanQbe.T.Examples.Kissat.Proofs.Backbone
