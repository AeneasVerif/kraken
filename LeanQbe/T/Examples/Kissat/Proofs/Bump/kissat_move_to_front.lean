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
import LeanQbe.T.Logic.FrameCalcExt.SubExpr
import LeanQbe.T.Examples.Kissat.Proofs.Common.BitVec

/-!
# FrameCalc WP Proof of `kissat_move_to_front` (`Proofs.Bump.kissat_move_to_front`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.Kissat.Proofs.Bump

open LeanQbe.T
open LeanQbe.T.FC hiding bv32_setWidth64_toNat
open LeanQbe.T.FC.Ext
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.FC.Ext
open LeanQbe.T.Examples.Kissat.Src.Bump
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Bump
open LeanQbe.T.Examples.Kissat.Proofs.Common

private c0_subexpr! mtf_unlink_sub from kissat_move_to_front_body at
  [to_jnz, jnzF, to_jnz, jnzF, to_group, body 0]

private theorem queueHdrSet_self (h : FullHdr) :
    queueHdrSet h h.q_first h.q_last h.q_cur_stamp h.q_search_idx h.q_search_stamp = h := by
  cases h; rfl

private theorem queueHdrSet_set_search (h : FullHdr) (qf ql qcs qsi qss qsi' qss' : BitVec 64) :
    ((queueHdrSet h qf ql qcs qsi qss).set_q_search_idx qsi').set_q_search_stamp qss' =
      queueHdrSet h qf ql qcs qsi' qss' := by
  cases h; rfl

private theorem queueHdrSet_set_first (h : FullHdr) (qf ql qcs qsi qss qf' : BitVec 64) :
    (queueHdrSet h qf ql qcs qsi qss).set_q_first qf' = queueHdrSet h qf' ql qcs qsi qss := by
  cases h; rfl

private theorem queueHdrSet_set_last (h : FullHdr) (qf ql qcs qsi qss ql' : BitVec 64) :
    (queueHdrSet h qf ql qcs qsi qss).set_q_last ql' = queueHdrSet h qf ql' qcs qsi qss := by
  cases h; rfl

private theorem queueHdrSet_set_last_first (h : FullHdr) (qf ql qcs qsi qss qf' ql' : BitVec 64) :
    ((queueHdrSet h qf ql qcs qsi qss).set_q_last ql').set_q_first qf' =
      queueHdrSet h qf' ql' qcs qsi qss := by
  cases h; rfl

private theorem queueHdrSet_set_cur_stamp (h : FullHdr) (qf ql qcs qsi qss qcs' : BitVec 64) :
    (queueHdrSet h qf ql qcs qsi qss).set_q_cur_stamp qcs' =
      queueHdrSet h qf ql qcs' qsi qss := by
  cases h; rfl

private theorem queueHdrSet_set_cur_search (h : FullHdr)
    (qf ql qcs qsi qss qcs' qss' : BitVec 64) :
    ((queueHdrSet h qf ql qcs qsi qss).set_q_cur_stamp qcs').set_q_search_stamp qss' =
      queueHdrSet h qf ql qcs' qsi qss' := by
  cases h; rfl

private theorem mtf_unlink_sub_wp {Γ : Env}
    {P : BitVec 64 → FullHdr → List (BitVec 32) → List (BitVec 32) → List (BitVec 32) →
      List (BitVec 8) → (Mem 64 → Prop) → Prop}
    {P_ren : BitVec 64 → FullHdr → List (BitVec 32) → List (BitVec 32) → (Mem 64 → Prop) → Prop}
    (hP_ren : ∀ {hp0 : BitVec 64} {h : FullHdr} {qp qn qs qp4 qn4 qs4 : List (BitVec 32)}
      {vals : List (BitVec 8)} {R : Mem 64 → Prop} (qf4 ql4 qcs4 qsi4 qss4 : BitVec 64),
      P hp0 h qp qn qs vals R →
      qp4.length = qp.length → qn4.length = qn.length → qs4.length = qs.length →
      P_ren hp0 (queueHdrSet h qf4 ql4 qcs4 qsi4 qss4) qn4 qs4
        (array (t := i32) h.q_prev qp4 ⋆ array (t := i8) h.values vals ⋆ R))
    (hRen : Γ.Has "kissat_reassign_queue_stamps" (ReassignQueueStampsSpecWith P_ren))
    {hp : BitVec 64} {v : BitVec 32} {h : FullHdr}
    {qp qn qs : List (BitVec 32)} {vals : List (BitVec 8)} {R : Mem 64 → Prop}
    {qsi1 qss1 : BitVec 64} {m1 : Mem 64} {Q : Post []} {X : XPost}
    (hP : P hp h qp qn qs vals R)
    (hcv_qp : h.cur_vars.toNat ≤ qp.length) (hcv_qn : h.cur_vars.toNat ≤ qn.length)
    (hcv_qs : h.cur_vars.toNat ≤ qs.length)
    (hqn_lt : qn.length < 2 ^ 62) (hqs_lt : qs.length < 2 ^ 62)
    (hv_qp : v.toNat < qp.length) (hv_qn : v.toNat < qn.length) (hv_qs : v.toNat < qs.length)
    (hv2_lt : ((v.setWidth 64) <<< (1 : Nat)).toNat < vals.length)
    (hm1 : (Eq ((queueHdrSet h h.q_first h.q_last h.q_cur_stamp qsi1 qss1).At hp) ⋆
      array (t := i32) h.q_prev qp ⋆ array (t := i32) h.q_next qn ⋆
      array (t := i32) h.q_stamp qs ⋆ array (t := i8) h.values vals ⋆ R) m1)
    (hQ : ∀ (qp' qn' qs' : List (BitVec 32)) (qf' ql' qcs' qsi' qss' : BitVec 64) (m' : Mem 64),
      qp'.length = qp.length → qn'.length = qn.length → qs'.length = qs.length →
      (Eq ((queueHdrSet h qf' ql' qcs' qsi' qss').At hp) ⋆
        array (t := i32) h.q_prev qp' ⋆ array (t := i32) h.q_next qn' ⋆
        array (t := i32) h.q_stamp qs' ⋆ array (t := i8) h.values vals ⋆ R) m' →
      Q () m') :
    wp Γ Q X (mtf_unlink_sub hp v h.cur_vars h.q_prev h.q_next h.q_stamp h.values) m1 := by
  sym =>
    fsteps_nogrp
    ftactic =>
      let pv := qp[v.toNat]'hv_qp
      let nv := qn[v.toNat]'hv_qn
      let qp1a := qp.set v.toNat 0xFFFFFFFF#32
      let qn1a := qn.set v.toNat 0xFFFFFFFF#32
      have hqp1a : qp1a.length = qp.length := List.length_set
      have hqn1a : qn1a.length = qn.length := List.length_set
      refine wp_join_group (ts := []) (fun _ m2 =>
        ∃ (qf2 : BitVec 64) (qn2 : List (BitVec 32)),
          qn2.length = qn.length ∧
          (Eq ((queueHdrSet h qf2 h.q_last h.q_cur_stamp qsi1 qss1).At hp) ⋆
            array (t := i32) h.q_prev qp1a ⋆ array (t := i32) h.q_next qn2 ⋆
            array (t := i32) h.q_stamp qs ⋆ array (t := i8) h.values vals ⋆ R) m2) ?_ ?_
      · intro _ _ m2 hj2
        clear hm1
        apply Exists.elim hj2; clear hj2; intro qf2 hj2
        apply Exists.elim hj2; clear hj2; intro qn2 hj2
        have hqn2 := hj2.1; have hm2 := hj2.2; clear hj2
        rw [Blocks.get_here]
        sym =>
          fsteps_nogrp
          ftactic =>
            refine wp_join_group (ts := []) (fun _ m3 =>
              ∃ (ql3 : BitVec 64) (qp3 : List (BitVec 32)),
                qp3.length = qp.length ∧
                (Eq ((queueHdrSet h qf2 ql3 h.q_cur_stamp qsi1 qss1).At hp) ⋆
                  array (t := i32) h.q_prev qp3 ⋆ array (t := i32) h.q_next qn2 ⋆
                  array (t := i32) h.q_stamp qs ⋆ array (t := i8) h.values vals ⋆ R) m3) ?_ ?_
            · intro _ _ m3 hj3
              clear hm2 qp1a hqp1a qn1a hqn1a pv nv
              apply Exists.elim hj3; clear hj3; intro ql3 hj3
              apply Exists.elim hj3; clear hj3; intro qp3 hj3
              have hqp3 := hj3.1; have hm3 := hj3.2; clear hj3
              rw [Blocks.get_here]
              have hv_qp3 : v.toNat < qp3.length := by rw [hqp3]; exact hv_qp
              sym =>
                fsteps_nogrp
                ftactic =>
                  let ql3w := ql3.setWidth 32
                  let qp4 := qp3.set v.toNat ql3w
                  have hqp4 : qp4.length = qp.length := by
                    dsimp only [qp4]; rw [List.length_set]; exact hqp3
                  refine wp_join_group (ts := []) (fun _ m4 =>
                    ∃ (qf4 : BitVec 64) (qn4 : List (BitVec 32)),
                      qn4.length = qn.length ∧
                      (Eq ((queueHdrSet h qf4 (v.setWidth 64) h.q_cur_stamp qsi1 qss1).At hp) ⋆
                        array (t := i32) h.q_prev qp4 ⋆ array (t := i32) h.q_next qn4 ⋆
                        array (t := i32) h.q_stamp qs ⋆
                        array (t := i8) h.values vals ⋆ R) m4) ?_ ?_
                  · intro _ _ m4 hj4
                    clear hm3 hqp3 hv_qp3 hqn2
                    apply Exists.elim hj4; clear hj4; intro qf4 hj4
                    apply Exists.elim hj4; clear hj4; intro qn4 hj4
                    have hqn4 := hj4.1; have hm4 := hj4.2; clear hj4
                    rw [Blocks.get_here]
                    let h4 := queueHdrSet h qf4 (v.setWidth 64) h.q_cur_stamp qsi1 qss1
                    sym =>
                      fsteps_nogrp
                      ftactic =>
                        refine wp_join_group (ts := []) (fun _ m5 =>
                          ∃ (qcs5 qss5 : BitVec 64) (qs5 : List (BitVec 32)),
                            qs5.length = qs.length ∧
                            (Eq ((queueHdrSet h qf4 (v.setWidth 64) qcs5 qsi1 qss5).At hp) ⋆
                              array (t := i32) h.q_prev qp4 ⋆ array (t := i32) h.q_next qn4 ⋆
                              array (t := i32) h.q_stamp qs5 ⋆
                              array (t := i8) h.values vals ⋆ R) m5) ?_ ?_
                        · intro _ _ m5 hj5
                          clear hm4 h4 hP hP_ren hRen
                          apply Exists.elim hj5; clear hj5; intro qcs5 hj5
                          apply Exists.elim hj5; clear hj5; intro qss5 hj5
                          apply Exists.elim hj5; clear hj5; intro qs5 hj5
                          have hqs5 := hj5.1; have hm5 := hj5.2; clear hj5
                          rw [Blocks.get_here]
                          sym =>
                            fsteps_nogrp
                            ftactic =>
                              refine wp_join_group (ts := []) (fun _ m6 => Q () m6) ?_ ?_
                              · intro _ _ m6 hQ6
                                rw [Blocks.get_here]
                                sym => fsteps; ftactic => exact hQ6
                              · intro _ hJ6
                                sym =>
                                  fsteps_nogrp
                                  · ftactic =>
                                      have hv_qs5 : v.toNat < qs5.length := by
                                        rw [hqs5]; exact hv_qs
                                      sym => fsteps; ftactic =>
                                        refine hQ qp4 qn4 qs5 qf4 (v.setWidth 64) qcs5
                                          (v.setWidth 64)
                                          ((qs5[v.toNat]'hv_qs5).setWidth 64) _
                                          hqp4 hqn4 hqs5 ?_
                                        rw [← queueHdrSet_set_search h qf4 (v.setWidth 64)
                                          qcs5 qsi1 qss5]
                                        framecalc
                                  · ftactic =>
                                      exact hQ qp4 qn4 qs5 qf4 (v.setWidth 64) qcs5 qsi1 qss5 _
                                        hqp4 hqn4 hqs5 hm5
                        · intro _ hJst
                          clear hQ
                          sym =>
                            fsteps_nogrp
                            · ftactic =>
                                have h4_qn : h4.q_next = h.q_next := rfl
                                have h4_qs : h4.q_stamp = h.q_stamp := rfl
                                c0_hcall hRen
                                refine ⟨h4, qn4, qs,
                                  array (t := i32) h.q_prev qp4 ⋆
                                    array (t := i8) h.values vals ⋆ R,
                                  ⟨by rw [hqn4]; exact hcv_qn, hcv_qs,
                                   by wnf_omega, by wnf_omega⟩,
                                  hP_ren qf4 (v.setWidth 64) h.q_cur_stamp qsi1 qss1 hP
                                    hqp4 hqn4 rfl,
                                  by rw [h4_qn, h4_qs]; framecalc,
                                  fun qcs' qss' qs5 m5 hqs5' hm5' => ?_⟩
                                sym => fsteps; ftactic =>
                                  rw [h4_qn, h4_qs] at hm5'
                                  refine ⟨qcs', qss', qs5, hqs5', ?_⟩
                                  rw [← queueHdrSet_set_cur_search h qf4 (v.setWidth 64)
                                    h.q_cur_stamp qsi1 qss1]
                                  framecalc
                            · ftactic =>
                                sym => fsteps; ftactic =>
                                  refine ⟨h.q_cur_stamp + 1#64, qss1,
                                    qs.set v.toNat ((h.q_cur_stamp + 1#64).setWidth 32),
                                    List.length_set, ?_⟩
                                  rw [← queueHdrSet_set_cur_stamp h qf4 (v.setWidth 64)
                                    h.q_cur_stamp qsi1 qss1]
                                  framecalc
                  · intro _ hJold
                    clear hQ hP hP_ren hRen
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                          refine ⟨v.setWidth 64, qn2, hqn2, ?_⟩
                          rw [← queueHdrSet_set_last_first h qf2 ql3 h.q_cur_stamp qsi1 qss1]
                          framecalc
                      · ftactic =>
                          have hol_qn : ql3w.toNat < qn2.length := by
                            have : ql3w.toNat < h.cur_vars.toNat := by
                              dsimp only [ql3w]; wnf_omega
                            rw [hqn2]; wnf_omega
                          sym => fsteps; ftactic =>
                            refine ⟨qf2, qn2.set ql3w.toNat v,
                              by rw [List.length_set]; exact hqn2, ?_⟩
                            rw [← queueHdrSet_set_last h qf2 ql3 h.q_cur_stamp qsi1 qss1]
                            framecalc
            · intro _ hJnv
              clear hQ hP hP_ren hRen
              sym =>
                fsteps_nogrp
                · ftactic =>
                    refine ⟨pv.setWidth 64, qp1a, hqp1a, ?_⟩
                    rw [← queueHdrSet_set_last h qf2 h.q_last h.q_cur_stamp qsi1 qss1]
                    framecalc
                · ftactic =>
                    have hnv_qp : nv.toNat < qp1a.length := by
                      have : nv.toNat < h.cur_vars.toNat := by dsimp only [nv]; wnf_omega
                      rw [hqp1a]; wnf_omega
                    sym => fsteps; ftactic =>
                      exact ⟨h.q_last, qp1a.set nv.toNat pv,
                        by rw [List.length_set]; exact hqp1a, by framecalc⟩
      · intro _ hJpv
        clear hQ hP hP_ren hRen
        sym =>
          fsteps_nogrp
          · ftactic =>
              refine ⟨nv.setWidth 64, qn1a, hqn1a, ?_⟩
              rw [← queueHdrSet_set_first h h.q_first h.q_last h.q_cur_stamp qsi1 qss1]
              framecalc
          · ftactic =>
              have hpv_qn : pv.toNat < qn1a.length := by
                have : pv.toNat < h.cur_vars.toNat := by dsimp only [pv]; wnf_omega
                rw [hqn1a]; wnf_omega
              exact ⟨h.q_first, qn1a.set pv.toNat nv,
                by rw [List.length_set]; exact hqn1a, by framecalc⟩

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
  intro a m Q X h0
  rcases a with ⟨hp, v, ⟨⟩⟩
  apply Exists.elim h0; clear h0; intro h h0
  apply Exists.elim h0; clear h0; intro qp h0
  apply Exists.elim h0; clear h0; intro qn h0
  apply Exists.elim h0; clear h0; intro qs h0
  apply Exists.elim h0; clear h0; intro vals h0
  apply Exists.elim h0; clear h0; intro R h0
  have hok := h0.1; have hP := h0.2.1; have hm := h0.2.2.1; have hQ := h0.2.2.2; clear h0
  have hcv_qp := hok.cur_vars_le_qp; have hcv_qn := hok.cur_vars_le_qn
  have hcv_qs := hok.cur_vars_le_qs; have hcv_vals := hok.cur_vars2_le_vals
  have hqp_lt := hok.qp_lt; have hqn_lt := hok.qn_lt
  have hqs_lt := hok.qs_lt; have hvals_lt := hok.vals_lt; clear hok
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
        have hv_lt : v.toNat < h.cur_vars.toNat := by wnf_omega
        have hv2_lt : ((v.setWidth 64) <<< (1 : Nat)).toNat < vals.length := by
          rw [LeanQbe.T.bv64_shl1_toNat (by wnf_omega), hv_z]; wnf_omega
        have hv_qp : v.toNat < qp.length := by wnf_omega
        have hv_qn : v.toNat < qn.length := by wnf_omega
        have hv_qs : v.toNat < qs.length := by wnf_omega
        refine wp_join_group (ts := []) (fun _ m1 =>
          ∃ qsi1 qss1 : BitVec 64,
            (Eq ((queueHdrSet h h.q_first h.q_last h.q_cur_stamp qsi1 qss1).At hp) ⋆
              array (t := i32) h.q_prev qp ⋆ array (t := i32) h.q_next qn ⋆
              array (t := i32) h.q_stamp qs ⋆ array (t := i8) h.values vals ⋆ R) m1) ?_ ?_
        · intro _ _ m1 hm1
          clear hm
          apply Exists.elim hm1; clear hm1; intro qsi1 hm1
          apply Exists.elim hm1; clear hm1; intro qss1 hm1
          rw [Blocks.get_here]
          fsplit_wp (mtf_unlink_sub_wp (P := P) (P_ren := P_ren) hP_ren hRen hP hcv_qp hcv_qn
            hcv_qs hqn_lt hqs_lt hv_qp hv_qn hv_qs hv2_lt hm1 hQ)
        · intro _ hJ0
          clear hQ hP hP_ren hRen
          sym =>
            fsteps_nogrp
            · ftactic =>
                refine wp_join_group (ts := []) (fun _ m0 =>
                  ∃ qsi1 qss1 : BitVec 64,
                    (Eq ((queueHdrSet h h.q_first h.q_last h.q_cur_stamp qsi1 qss1).At hp) ⋆
                      array (t := i32) h.q_prev qp ⋆ array (t := i32) h.q_next qn ⋆
                      array (t := i32) h.q_stamp qs ⋆
                      array (t := i8) h.values vals ⋆ R) m0) ?_ ?_
                · intro _ _ m0 hm0
                  rw [Blocks.get_here]
                  sym => fsteps; ftactic => exact hm0
                · intro _ hJ0b
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                        have hpv_qs : (qp[v.toNat]'hv_qp).toNat < qs.length := by
                          have : (qp[v.toNat]'hv_qp).toNat < h.cur_vars.toNat := by wnf_omega
                          wnf_omega
                        sym => fsteps; ftactic =>
                          let pv0 := (qp[v.toNat]'hv_qp).setWidth 64
                          let s0 := (qs[(qp[v.toNat]'hv_qp).toNat]'hpv_qs).setWidth 64
                          refine ⟨pv0, s0, ?_⟩
                          rw [← queueHdrSet_self h, ← queueHdrSet_set_search h h.q_first
                            h.q_last h.q_cur_stamp h.q_search_idx h.q_search_stamp,
                            queueHdrSet_self h]
                          framecalc
                    · ftactic =>
                        refine wp_join_group (ts := []) (fun _ m0 =>
                          ∃ qsi1 qss1 : BitVec 64,
                            (Eq ((queueHdrSet h h.q_first h.q_last h.q_cur_stamp qsi1 qss1).At
                                hp) ⋆
                              array (t := i32) h.q_prev qp ⋆ array (t := i32) h.q_next qn ⋆
                              array (t := i32) h.q_stamp qs ⋆
                              array (t := i8) h.values vals ⋆ R) m0) ?_ ?_
                        · intro _ _ m0 hm0
                          rw [Blocks.get_here]
                          sym => fsteps; ftactic => exact hm0
                        · intro _ hJ0c
                          sym =>
                            fsteps_nogrp
                            · ftactic =>
                                have hnv_qs : (qn[v.toNat]'hv_qn).toNat < qs.length := by
                                  have : (qn[v.toNat]'hv_qn).toNat < h.cur_vars.toNat := by
                                    wnf_omega
                                  wnf_omega
                                sym => fsteps; ftactic =>
                                  let nv0 := (qn[v.toNat]'hv_qn).setWidth 64
                                  let s0 := (qs[(qn[v.toNat]'hv_qn).toNat]'hnv_qs).setWidth 64
                                  refine ⟨nv0, s0, ?_⟩
                                  rw [← queueHdrSet_self h, ← queueHdrSet_set_search h h.q_first
                                    h.q_last h.q_cur_stamp h.q_search_idx h.q_search_stamp,
                                    queueHdrSet_self h]
                                  framecalc
                            · ftactic =>
                                exact ⟨h.q_search_idx, h.q_search_stamp,
                                  by rw [queueHdrSet_self]; exact hm⟩
            · ftactic =>
                exact ⟨h.q_search_idx, h.q_search_stamp, by rw [queueHdrSet_self]; exact hm⟩
            · ftactic =>
                exact ⟨h.q_search_idx, h.q_search_stamp, by rw [queueHdrSet_self]; exact hm⟩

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
