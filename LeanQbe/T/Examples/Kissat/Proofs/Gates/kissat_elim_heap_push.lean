/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Gates.kissat_elim_heap_push
public import LeanQbe.T.Examples.Kissat.Spec.Gates.kissat_eliminate_variable_score
public import LeanQbe.T.Examples.Kissat.Spec.Gates.kissat_elim_heap_up
public import LeanQbe.T.Examples.Kissat.Spec.Gates.kissat_elim_heap_down
public import LeanQbe.T.Examples.Kissat.Src.Gates
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Gates.BasicM8
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb

/-!
# FrameCalc WP Soundness Proof for `kissat_elim_heap_push`
(`Proofs.Gates.kissat_elim_heap_push`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.Kissat.Proofs.Gates

open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Gates
open LeanQbe.T.Examples.Kissat.Src.Gates

/-- Canonical FrameCalc WP proof for `kissat_elim_heap_push`. -/
public theorem kissat_elim_heap_push_wp (Γ : Env)
    (hScore : Γ.Has "kissat_eliminate_variable_score" eliminateVariableScoreSpec)
    (hUp : Γ.Has "kissat_elim_heap_up" elimHeapUpSpec)
    (hDown : Γ.Has "kissat_elim_heap_down" elimHeapDownSpec) :
    ∀ a m Q X, elimHeapPushSpec a m Q X →
      Func.wp Γ kissat_elim_heap_push_body a m Q X := by
  rintro ⟨hp, hlen, v, ⟨⟩⟩ m0 Q X ⟨h, wvec, wstk, qs, ws1, sc, ss, ws2, R, hb, hocc, hlay, hm0, hQ⟩
  have hsc := hb.score
  have hhp := hb.heap
  have hmx := hhp.max_vars_lt
  unfold dimacsBound at hmx
  have hcv := hhp.cur_vars_le
  have hws1 := hhp.ws1_len
  have hss := hhp.ss_len
  unfold Func.wp kissat_elim_heap_push_body
  sym =>
    fsteps_nogrp
    · ftactic => exact hQ hlen ws1 ss m0 hws1 hss (fun hle => hle) hm0
    · ftactic => exact hQ hlen ws1 ss m0 hws1 hss (fun hle => hle) hm0
    · ftactic =>
        refine wp_call_of_spec _ _ (hScore _ _ _ X ?_)
        dsimp only [eliminateVariableScoreSpec, vals, Arg.val]
        refine ⟨h, wvec, wstk, qs, sc, ws2,
          array (t := i32) h.work_stk1 ws1 ⋆ array64 h.sim_sig ss ⋆ R,
          hsc, hocc, hlay, by framecalc, fun nk => ?_⟩
        have hv_lt : v.toNat < h.cur_vars.toNat := by grind
        have hlen_le : hlen.toNat ≤ h.cur_vars.toNat := by grind
        have hmv_v : h.max_vars.toNat + v.toNat < ws1.length := by omega
        have hv_ss : v.toNat < ss.length := by omega
        let HeapState : Mem 64 → Prop := fun m1 =>
          ∃ (ws1' : List (BitVec 32)) (ss' : List (BitVec 64)),
            ws1'.length = 2 * h.max_vars.toNat ∧ ss'.length = h.max_vars.toNat ∧
            (Eq (h.At hp) ⋆ array (t := i32) h.watch_vec wvec ⋆
              array (t := i32) h.watch_stk wstk ⋆ array (t := i32) h.q_stamp qs ⋆
              array64 h.score sc ⋆ array (t := i32) h.work_stk1 ws1' ⋆
              array64 h.sim_sig ss' ⋆ bveOccFrame h ws2 ⋆ R) m1
        sym =>
          fsteps_nogrp
          ftactic =>
            refine wp_join0 (fun m1 => m1 = m0) ?_ ?_
            · rintro _ m1 hm1; subst m1
              rw [Blocks.get_here]
              sym =>
                fsteps_nogrp
                · ftactic => exact hQ hlen ws1 ss _ hws1 hss (fun _ => hlen_le) hm0
                · ftactic =>
                    have hlen_lt_cv : hlen.toNat < h.cur_vars.toNat := by grind
                    have hnlen_eq : (hlen + 1#64).toNat = hlen.toNat + 1 := by grind
                    have hlen_ws : hlen.toNat < ws1.length := by omega
                    have hmv_v' : h.max_vars.toNat + v.toNat <
                        (ws1.set hlen.toNat v).length := by
                      rw [List.length_set]; exact hmv_v
                    sym =>
                      fsteps_nogrp
                      ftactic =>
                        rename_i ws1b _ hws1b _ _ ss1 _ hss1 _
                        refine wp_call_of_spec _ _ (hUp _ _ _ X ?_)
                        dsimp only [elimHeapUpSpec, vals, Arg.val]
                        refine ⟨h, ws1b, ss1,
                          array (t := i32) h.watch_vec wvec ⋆
                            array (t := i32) h.watch_stk wstk ⋆
                            array (t := i32) h.q_stamp qs ⋆ array64 h.score sc ⋆
                            bveOccFrame h ws2 ⋆ R,
                          ⟨hhp.max_vars_lt, hcv, by omega, by omega⟩, by framecalc,
                          fun ws1' m2 hws1' hm2 => ?_⟩
                        rw [wp_ret]
                        exact hQ (hlen + 1#64) ws1' ss1 m2 hws1' (by omega)
                          (fun _ => by omega) (by framecalc)
            · intro J hJ
              sym =>
                fsteps_nogrp
                · ftactic =>
                    rename_i ss1 _ hss1 hm1'
                    have hss1_len : ss1.length = h.max_vars.toNat := by omega
                    refine wp_join0 HeapState ?_ ?_
                    · rintro _ m1 ⟨ws1', ss', hws1', hss', hm1⟩
                      rw [Blocks.get_here]
                      rw [wp_ret]
                      exact hQ hlen ws1' ss' m1 hws1' hss' (fun _ => hlen_le) hm1
                    · intro J1 hJ1
                      sym =>
                        fsteps_nogrp
                        · ftactic =>
                            refine wp_call_of_spec _ _ (hUp _ _ _ X ?_)
                            dsimp only [elimHeapUpSpec, vals, Arg.val]
                            refine ⟨h, ws1, ss1,
                              array (t := i32) h.watch_vec wvec ⋆
                                array (t := i32) h.watch_stk wstk ⋆
                                array (t := i32) h.q_stamp qs ⋆ array64 h.score sc ⋆
                                bveOccFrame h ws2 ⋆ R,
                              ⟨hhp.max_vars_lt, hcv, hws1, hss1_len⟩, by framecalc,
                              fun ws1' m2 hws1' hm2 => ?_⟩
                            rw [wp_jump]
                            exact hJ1 m2 ⟨ws1', ss1, hws1', hss1_len, by framecalc⟩
                        · ftactic =>
                            refine wp_join0 HeapState (fun _ m2 hm2 => by
                              rw [Blocks.get_here, wp_jump]; exact hJ1 m2 hm2) ?_
                            intro J2 hJ2
                            sym =>
                              fsteps_nogrp
                              · ftactic =>
                                  refine wp_call_of_spec _ _ (hDown _ _ _ X ?_)
                                  dsimp only [elimHeapDownSpec, vals, Arg.val]
                                  refine ⟨h, ws1, ss1,
                                    array (t := i32) h.watch_vec wvec ⋆
                                      array (t := i32) h.watch_stk wstk ⋆
                                      array (t := i32) h.q_stamp qs ⋆
                                      array64 h.score sc ⋆ bveOccFrame h ws2 ⋆ R,
                                    ⟨hhp.max_vars_lt, hcv, hws1, hss1_len⟩, by framecalc,
                                    fun ws1' m2 hws1' hm2 => ?_⟩
                                  rw [wp_jump]
                                  exact hJ2 m2 ⟨ws1', ss1, hws1', hss1_len, by framecalc⟩
                              · ftactic =>
                                  exact ⟨ws1, ss1, hws1, hss1_len, by framecalc⟩
                · ftactic => rfl
                · ftactic => rfl

end LeanQbe.T.Examples.Kissat.Proofs.Gates
