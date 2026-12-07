/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Src.Bump
public import LeanQbe.T.Examples.Kissat.Spec.Bump.kissat_reassign_queue_stamps
public import LeanQbe.T.Examples.Kissat.Spec.Bump.kissat_move_to_front
public import LeanQbe.T.Examples.Kissat.Proofs.Bump.Basic
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Array
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Examples.Kissat.Proofs.Common.BitVec

/-!
# FrameCalc WP Proof of `kissat_move_to_front` (`Proofs.Bump.kissat_move_to_front`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Bump

open LeanQbe.T
open LeanQbe.T.FC hiding bv32_setWidth64_toNat
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Src.Bump
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Bump
open LeanQbe.T.Examples.Kissat.Proofs.Common

private def MtfMem (hp : BitVec 64) (h : FullHdr) (qf ql qcs qsi qss : BitVec 64)
    (qp qn qs : List (BitVec 32)) (vals : List (BitVec 8)) (R : Mem 64 → Prop)
    (m : Mem 64) : Prop :=
  (Eq ((queueHdrSet h qf ql qcs qsi qss).At hp) ⋆ array (t := i32) h.q_prev qp ⋆
    array (t := i32) h.q_next qn ⋆ array (t := i32) h.q_stamp qs ⋆
    array (t := i8) h.values vals ⋆ R) m

private def MtfPostState (hp : BitVec 64) (h : FullHdr) (qp qn qs : List (BitVec 32))
    (vals : List (BitVec 8)) (R : Mem 64 → Prop) (m' : Mem 64) : Prop :=
  ∃ qp' qn' qs' qf' ql' qcs' qsi' qss',
    qp'.length = qp.length ∧ qn'.length = qn.length ∧ qs'.length = qs.length ∧
    MtfMem hp h qf' ql' qcs' qsi' qss' qp' qn' qs' vals R m'

private theorem queueHdrSet_self (h : FullHdr) :
    queueHdrSet h h.q_first h.q_last h.q_cur_stamp h.q_search_idx h.q_search_stamp = h := by
  cases h; rfl

private theorem mtfPostState_self {hp : BitVec 64} {h : FullHdr} {qp qn qs : List (BitVec 32)}
    {vals : List (BitVec 8)} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Eq (h.At hp) ⋆ array (t := i32) h.q_prev qp ⋆ array (t := i32) h.q_next qn ⋆
      array (t := i32) h.q_stamp qs ⋆ array (t := i8) h.values vals ⋆ R) m) :
    MtfPostState hp h qp qn qs vals R m :=
  ⟨qp, qn, qs, h.q_first, h.q_last, h.q_cur_stamp, h.q_search_idx, h.q_search_stamp,
    rfl, rfl, rfl, by dsimp only [MtfMem]; rw [queueHdrSet_self]; exact hm⟩

/-- Framed WP soundness proof for `kissat_move_to_front`. -/
public theorem kissat_move_to_front_wp_framed (Γ : Env)
    (P : BitVec 64 → FullHdr → List (BitVec 32) → List (BitVec 32) → List (BitVec 32) →
      List (BitVec 8) → (Mem 64 → Prop) → Prop)
    (P_ren : BitVec 64 → FullHdr → List (BitVec 32) → List (BitVec 32) → (Mem 64 → Prop) → Prop)
    (hP_ren : ∀ {hp0 : BitVec 64} {h : FullHdr} {qp qn qs qp4 qn4 qs4 : List (BitVec 32)}
      {vals : List (BitVec 8)} {R : Mem 64 → Prop} (qf4 ql4 qcs4 qsi4 qss4 : BitVec 64),
      P hp0 h qp qn qs vals R →
      qp4.length = qp.length → qn4.length = qn.length → qs4.length = qs.length →
      P_ren hp0 (queueHdrSet h qf4 ql4 qcs4 qsi4 qss4) qn4 qs4
        (array (t := i32) h.q_prev qp4 ⋆ array (t := i8) h.values vals ⋆ R))
    (hRen : Γ.Has "kissat_reassign_queue_stamps" (ReassignQueueStampsSpecWith P_ren)) :
    ∀ a m Q X, MoveToFrontSpecWith P a m Q X →
      Func.wp Γ kissat_move_to_front_body a m Q X := by
  rintro ⟨hp, v, ⟨⟩⟩ m Q X ⟨h, qp, qn, qs, vals, R, hok, hP, hm, hQ⟩
  have hcv_qp := hok.cur_vars_le_qp
  have hcv_qn := hok.cur_vars_le_qn
  have hcv_qs := hok.cur_vars_le_qs
  have hcv_vals := hok.cur_vars2_le_vals
  have hqp_lt := hok.qp_lt
  have hqn_lt := hok.qn_lt
  have hqs_lt := hok.qs_lt
  have hvals_lt := hok.vals_lt
  have hv_z : (v.setWidth 64).toNat = v.toNat := bv32_setWidth64_toNat v
  unfold Func.wp kissat_move_to_front_body
  sym =>
    fsteps_nogrp
    · ftactic =>
        exact hQ qp qn qs h.q_first h.q_last h.q_cur_stamp h.q_search_idx h.q_search_stamp m
          rfl rfl rfl (by rw [queueHdrSet_self]; exact hm)
    · ftactic =>
        exact hQ qp qn qs h.q_first h.q_last h.q_cur_stamp h.q_search_idx h.q_search_stamp m
          rfl rfl rfl (by rw [queueHdrSet_self]; exact hm)
    · ftactic =>
        have hv_lt : v.toNat < h.cur_vars.toNat := by bv_omega
        have hv2_lt : ((v.setWidth 64) <<< (1 : Nat)).toNat < vals.length := by
          rw [LeanQbe.T.bv64_shl1_toNat (by omega), hv_z]; omega
        have hv_qp : v.toNat < qp.length := by omega
        have hv_qn : v.toNat < qn.length := by omega
        have hv_qs : v.toNat < qs.length := by omega
        sym =>
          fsteps_nogrp
          ftactic =>
            refine wp_join_group (ts := []) (fun _ m1 => MtfPostState hp h qp qn qs vals R m1) ?_ ?_
            · intro _ _ m1 ⟨qp1, qn1, qs1, qf1, ql1, qcs1, qsi1, qss1,
                  hqp1, hqn1, hqs1, hm1⟩
              rw [Blocks.get_here]
              dsimp only [MtfMem] at hm1
              let h1 := queueHdrSet h qf1 ql1 qcs1 qsi1 qss1
              have hv_qp1 : (v.setWidth 64).toNat < qp1.length := by rw [hv_z, hqp1]; omega
              have hv_qn1 : (v.setWidth 64).toNat < qn1.length := by rw [hv_z, hqn1]; omega
              sym =>
                fsteps_nogrp
                ftactic =>
                  let pv := qp1[v.toNat]'(by rw [hqp1]; omega)
                  let nv := qn1[v.toNat]'(by rw [hqn1]; omega)
                  refine wp_join_group (ts := [])
                    (fun _ m2 => MtfPostState hp h qp qn qs vals R m2) ?_ ?_
                  · intro _ _ m2 ⟨qp2, qn2, qs2, qf2, ql2, qcs2, qsi2, qss2,
                        hqp2, hqn2, hqs2, hm2⟩
                    rw [Blocks.get_here]
                    dsimp only [MtfMem] at hm2
                    let h2 := queueHdrSet h qf2 ql2 qcs2 qsi2 qss2
                    sym =>
                      fsteps_nogrp
                      ftactic =>
                        refine wp_join_group (ts := [])
                          (fun _ m3 => MtfPostState hp h qp qn qs vals R m3) ?_ ?_
                        · intro _ _ m3 ⟨qp3, qn3, qs3, qf3, ql3, qcs3, qsi3, qss3,
                              hqp3, hqn3, hqs3, hm3⟩
                          rw [Blocks.get_here]
                          dsimp only [MtfMem] at hm3
                          let h3 := queueHdrSet h qf3 ql3 qcs3 qsi3 qss3
                          have hv_qp3 : (v.setWidth 64).toNat < qp3.length := by
                            rw [hv_z, hqp3]; omega
                          sym =>
                            fsteps_nogrp
                            ftactic =>
                              refine wp_join_group (ts := [])
                                (fun _ m4 => MtfPostState hp h qp qn qs vals R m4) ?_ ?_
                              · intro _ _ m4 ⟨qp4, qn4, qs4, qf4, ql4, qcs4, qsi4, qss4,
                                    hqp4, hqn4, hqs4, hm4⟩
                                rw [Blocks.get_here]
                                dsimp only [MtfMem] at hm4
                                let h4 := queueHdrSet h qf4 ql4 qcs4 qsi4 qss4
                                sym =>
                                  fsteps_nogrp
                                  ftactic =>
                                    refine wp_join_group (ts := [])
                                      (fun _ m5 => MtfPostState hp h qp qn qs vals R m5) ?_ ?_
                                    · intro _ _ m5 ⟨qp5, qn5, qs5, qf5, ql5, qcs5, qsi5,
                                          qss5, hqp5, hqn5, hqs5, hm5⟩
                                      rw [Blocks.get_here]
                                      dsimp only [MtfMem] at hm5
                                      let h5 := queueHdrSet h qf5 ql5 qcs5 qsi5 qss5
                                      sym =>
                                        fsteps_nogrp
                                        ftactic =>
                                          refine wp_join_group (ts := [])
                                            (fun _ m6 =>
                                              MtfPostState hp h qp qn qs vals R m6) ?_ ?_
                                          · intro _ _ m6 ⟨qp6, qn6, qs6, qf6, ql6,
                                                qcs6, qsi6, qss6,
                                                hqp6, hqn6, hqs6, hm6⟩
                                            rw [Blocks.get_here]
                                            dsimp only [MtfMem] at hm6
                                            sym =>
                                              fsteps_nogrp
                                              ftactic =>
                                                exact hQ qp6 qn6 qs6 qf6 ql6 qcs6 qsi6
                                                  qss6 m6 hqp6 hqn6 hqs6 hm6
                                          · intro _ hJ6
                                            sym =>
                                              fsteps_nogrp
                                              · ftactic =>
                                                  have hv_qs5 :
                                                      (v.setWidth 64).toNat <
                                                        qs5.length := by
                                                    rw [hv_z, hqs5]; omega
                                                  sym =>
                                                    fsteps_nogrp
                                                    ftactic =>
                                                      refine ⟨qp5, qn5, qs5, qf5, ql5,
                                                        qcs5, v.setWidth 64,
                                                        (qs5[v.toNat]'(by
                                                          rw [hqs5]; omega)).setWidth
                                                          64,
                                                        hqp5, hqn5, hqs5, ?_⟩
                                                      dsimp only [MtfMem]
                                                      rw [show queueHdrSet h qf5 ql5
                                                          qcs5 (v.setWidth 64)
                                                          ((qs5[v.toNat]'(by
                                                            rw [hqs5]; omega)).setWidth
                                                            64) =
                                                        FullHdr.set_q_search_stamp
                                                          (h5.set_q_search_idx (v.setWidth 64))
                                                          ((qs5[v.toNat]'(by
                                                            rw [hqs5]; omega)).setWidth
                                                            64)
                                                        from by cases h; rfl]
                                                      framecalc
                                              · ftactic =>
                                                  exact ⟨qp5, qn5, qs5, qf5, ql5, qcs5,
                                                    qsi5, qss5, hqp5, hqn5, hqs5, hm5⟩
                                    · intro _ hJst
                                      sym =>
                                        fsteps_nogrp
                                        · ftactic =>
                                            have h4_qn : h4.q_next = h.q_next := rfl
                                            have h4_qs : h4.q_stamp = h.q_stamp := rfl
                                            c0_hcall hRen
                                            refine ⟨h4, qn4, qs4,
                                              array (t := i32) h.q_prev qp4 ⋆
                                                array (t := i8) h.values vals ⋆ R,
                                              ⟨by rw [← hqn4] at hcv_qn; exact hcv_qn,
                                               by rw [← hqs4] at hcv_qs; exact hcv_qs,
                                               by omega, by omega⟩,
                                              hP_ren qf4 ql4 qcs4 qsi4 qss4 hP hqp4 hqn4 hqs4,
                                              by rw [h4_qn, h4_qs]; framecalc,
                                              fun qcs' qss' qs5 m5 hqs5' hm5' => ?_⟩
                                            sym =>
                                              fsteps_nogrp
                                              ftactic =>
                                                rw [h4_qn, h4_qs] at hm5'
                                                refine ⟨qp4, qn4, qs5, qf4, ql4, qcs',
                                                  qsi4, qss', hqp4, hqn4,
                                                  by rw [hqs5', hqs4], ?_⟩
                                                dsimp only [MtfMem]
                                                rw [show queueHdrSet h qf4 ql4 qcs' qsi4 qss' =
                                                  FullHdr.set_q_search_stamp
                                                    (h4.set_q_cur_stamp qcs') qss'
                                                  from by cases h; rfl]
                                                framecalc
                                        · ftactic =>
                                            have hv_qs4 :
                                                (v.setWidth 64).toNat < qs4.length := by
                                              rw [hv_z, hqs4]; omega
                                            sym =>
                                              fsteps_nogrp
                                              ftactic =>
                                                refine ⟨qp4, qn4,
                                                  qs4.set v.toNat
                                                    ((qcs4 + 1#64).setWidth 32),
                                                  qf4, ql4, qcs4 + 1#64, qsi4, qss4,
                                                  hqp4, hqn4, by simp [hqs4], ?_⟩
                                                dsimp only [MtfMem]
                                                rw [show queueHdrSet h qf4 ql4
                                                    (qcs4 + 1#64) qsi4 qss4 =
                                                  h4.set_q_cur_stamp (qcs4 + 1#64)
                                                  from by cases h; rfl]
                                                framecalc
                              · intro _ hJold
                                let ql3w := ql3.setWidth 32
                                let qp4 := qp3.set v.toNat ql3w
                                have hqp4 : qp4.length = qp.length := by simp [qp4, hqp3]
                                sym =>
                                  fsteps_nogrp
                                  · ftactic =>
                                      refine ⟨qp4, qn3, qs3, v.setWidth 64, v.setWidth 64,
                                        qcs3, qsi3, qss3, hqp4, hqn3, hqs3, ?_⟩
                                      dsimp only [MtfMem]
                                      rw [show queueHdrSet h (v.setWidth 64)
                                          (v.setWidth 64) qcs3 qsi3 qss3 =
                                        ((h3.set_q_last (v.setWidth 64)).set_q_first
                                          (v.setWidth 64))
                                        from by cases h; rfl]
                                      framecalc
                                  · ftactic =>
                                      have hol_lt : ql3w.toNat < h.cur_vars.toNat := by
                                        have h1 : ql3w.setWidth 64 < h.cur_vars := by
                                          dsimp only [ql3w]; bv_omega
                                        rw [← bv32_setWidth64_toNat ql3w]
                                        exact BitVec.lt_def.mp h1
                                      have hol_qn : (ql3w.setWidth 64).toNat <
                                          qn3.length := by
                                        rw [bv32_setWidth64_toNat, hqn3]; omega
                                      sym =>
                                        fsteps_nogrp
                                        ftactic =>
                                          refine ⟨qp4, qn3.set (ql3w.setWidth 64).toNat v,
                                            qs3, qf3, v.setWidth 64, qcs3, qsi3, qss3,
                                            hqp4, by simp [hqn3], hqs3, ?_⟩
                                          dsimp only [MtfMem]
                                          rw [show queueHdrSet h qf3 (v.setWidth 64) qcs3
                                              qsi3 qss3 =
                                            h3.set_q_last (v.setWidth 64)
                                            from by cases h; rfl]
                                          framecalc
                        · intro _ hJnv
                          sym =>
                            fsteps_nogrp
                            · ftactic =>
                                refine ⟨qp2, qn2, qs2, qf2, pv.setWidth 64, qcs2, qsi2,
                                  qss2, hqp2, hqn2, hqs2, ?_⟩
                                dsimp only [MtfMem]
                                rw [show queueHdrSet h qf2 (pv.setWidth 64) qcs2 qsi2 qss2 =
                                  h2.set_q_last (pv.setWidth 64) from by cases h; rfl]
                                framecalc
                            · ftactic =>
                                have hnv_lt : nv.toNat < h.cur_vars.toNat := by
                                  have h1 : nv.setWidth 64 < h.cur_vars := by
                                    dsimp only [nv]; bv_omega
                                  rw [← bv32_setWidth64_toNat nv]
                                  exact BitVec.lt_def.mp h1
                                have hnv_qp : (nv.setWidth 64).toNat < qp2.length := by
                                  rw [bv32_setWidth64_toNat, hqp2]; omega
                                sym =>
                                  fsteps_nogrp
                                  ftactic =>
                                    refine ⟨qp2.set (nv.setWidth 64).toNat pv, qn2, qs2,
                                      qf2, ql2, qcs2, qsi2, qss2,
                                      by simp [hqp2], hqn2, hqs2, ?_⟩
                                    dsimp only [MtfMem]; framecalc
                  · intro _ hJpv
                    let qp1a := qp1.set v.toNat 0xFFFFFFFF#32
                    let qn1a := qn1.set v.toNat 0xFFFFFFFF#32
                    have hqp1a : qp1a.length = qp.length := by simp [qp1a, hqp1]
                    have hqn1a : qn1a.length = qn.length := by simp [qn1a, hqn1]
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                          refine ⟨qp1a, qn1a, qs1, nv.setWidth 64, ql1, qcs1, qsi1, qss1,
                            hqp1a, hqn1a, hqs1, ?_⟩
                          dsimp only [MtfMem]
                          rw [show queueHdrSet h (nv.setWidth 64) ql1 qcs1 qsi1 qss1 =
                            h1.set_q_first (nv.setWidth 64) from by cases h; rfl]
                          framecalc
                      · ftactic =>
                          have hpv_lt : pv.toNat < h.cur_vars.toNat := by
                            have h64 : pv.toNat < 2 ^ 64 := Nat.lt_trans pv.isLt (by decide)
                            have h1 :
                                ¬ h.cur_vars.toNat ≤
                                    (qp1[v.toNat]'(by rw [hqp1]; omega)).toNat % 2 ^ 64 :=
                              hc
                            dsimp only [pv] at h64 ⊢
                            rw [Nat.mod_eq_of_lt h64] at h1
                            omega
                          have hpv_qn : (pv.setWidth 64).toNat < qn1a.length := by
                            rw [bv32_setWidth64_toNat, hqn1a]; omega
                          refine ⟨qp1a, qn1a.set (pv.setWidth 64).toNat nv, qs1,
                            qf1, ql1, qcs1, qsi1, qss1,
                            hqp1a, by simp [hqn1a], hqs1, ?_⟩
                          dsimp only [MtfMem]; framecalc
            · intro _ hJ0
              sym =>
                fsteps_nogrp
                · ftactic =>
                    have hv_qp0 : (v.setWidth 64).toNat < qp.length := by rw [hv_z]; omega
                    sym =>
                      fsteps_nogrp
                      ftactic =>
                        refine wp_join_group (ts := [])
                          (fun _ m0 => MtfPostState hp h qp qn qs vals R m0) ?_ ?_
                        · intro _ _ m0 hm0
                          rw [Blocks.get_here]
                          sym =>
                            fsteps_nogrp
                            ftactic => exact hm0
                        · intro _ hJ0b
                          sym =>
                            fsteps_nogrp
                            · ftactic =>
                                have hpv_lt : (qp[v.toNat]'hv_qp).toNat < h.cur_vars.toNat := by
                                  rw [← bv32_setWidth64_toNat (qp[v.toNat]'hv_qp)]; bv_omega
                                have hpv_qs :
                                    ((qp[v.toNat]'hv_qp).setWidth 64).toNat < qs.length := by
                                  rw [bv32_setWidth64_toNat]; omega
                                sym =>
                                  fsteps_nogrp
                                  ftactic =>
                                    let pv0 := (qp[v.toNat]'hv_qp).setWidth 64
                                    let s0 := (qs[pv0.toNat]'hpv_qs).setWidth 64
                                    refine ⟨qp, qn, qs, h.q_first, h.q_last, h.q_cur_stamp,
                                      pv0, s0, rfl, rfl, rfl, ?_⟩
                                    dsimp only [MtfMem]
                                    rw [show queueHdrSet h h.q_first h.q_last h.q_cur_stamp pv0 s0 =
                                      ((h.set_q_search_idx pv0).set_q_search_stamp s0)
                                      from by cases h; rfl]
                                    framecalc
                            · ftactic =>
                                sym =>
                                  fsteps_nogrp
                                  ftactic =>
                                    refine wp_join_group (ts := [])
                                      (fun _ m0 => MtfPostState hp h qp qn qs vals R m0) ?_ ?_
                                    · intro _ _ m0 hm0
                                      rw [Blocks.get_here]
                                      sym =>
                                        fsteps_nogrp
                                        ftactic => exact hm0
                                    · intro _ hJ0c
                                      sym =>
                                        fsteps_nogrp
                                        · ftactic =>
                                            have hnv_lt :
                                                (qn[v.toNat]'hv_qn).toNat < h.cur_vars.toNat := by
                                              rw [← bv32_setWidth64_toNat (qn[v.toNat]'hv_qn)]
                                              bv_omega
                                            have hnv_qs :
                                                ((qn[v.toNat]'hv_qn).setWidth 64).toNat <
                                                  qs.length := by
                                              rw [bv32_setWidth64_toNat]; omega
                                            sym =>
                                              fsteps_nogrp
                                              ftactic =>
                                                let nv0 := (qn[v.toNat]'hv_qn).setWidth 64
                                                let s0 := (qs[nv0.toNat]'hnv_qs).setWidth 64
                                                refine ⟨qp, qn, qs, h.q_first, h.q_last,
                                                  h.q_cur_stamp, nv0, s0, rfl, rfl, rfl, ?_⟩
                                                dsimp only [MtfMem]
                                                rw [show queueHdrSet h h.q_first h.q_last
                                                    h.q_cur_stamp nv0 s0 =
                                                  ((h.set_q_search_idx nv0).set_q_search_stamp s0)
                                                  from by cases h; rfl]
                                                framecalc
                                        · ftactic => exact mtfPostState_self hm
                · ftactic => exact mtfPostState_self hm
                · ftactic => exact mtfPostState_self hm

/-- WP soundness proof for `kissat_move_to_front` against `moveToFrontSpec`. -/
public theorem kissat_move_to_front_wp (Γ : Env)
    (hRen : Γ.Has "kissat_reassign_queue_stamps" reassignQueueStampsSpec) :
    ∀ a m Q X, moveToFrontSpec a m Q X →
      Func.wp Γ kissat_move_to_front_body a m Q X := by
  rintro ⟨hp, v, ⟨⟩⟩ m Q X ⟨h, qp, qn, qs, vals, R, hok, hm, hQ⟩
  exact kissat_move_to_front_wp_framed Γ (fun _ _ _ _ _ _ _ => True)
    (fun _ _ _ _ _ => True) (fun _ _ _ _ _ _ _ _ _ => trivial)
    (by
      rintro ⟨hp', ⟨⟩⟩ m0 Q0 X0 ⟨h0, qn0, qs0, R0, hok0, _, hm0, hQ0⟩
      exact hRen (hp', ()) m0 Q0 X0 ⟨h0, qn0, qs0, R0, hok0, hm0, hQ0⟩)
    (hp, v, ()) m Q X ⟨h, qp, qn, qs, vals, R, hok, trivial, hm, hQ⟩

end LeanQbe.T.Examples.Kissat.Proofs.Bump
