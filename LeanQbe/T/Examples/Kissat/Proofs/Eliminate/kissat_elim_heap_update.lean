/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Eliminate.kissat_elim_heap_update
public import LeanQbe.T.Examples.Kissat.Spec.Gates.kissat_eliminate_variable_score
public import LeanQbe.T.Examples.Kissat.Spec.Gates.kissat_elim_heap_up
public import LeanQbe.T.Examples.Kissat.Spec.Gates.kissat_elim_heap_down
public import LeanQbe.T.Examples.Kissat.Src.Eliminate
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb

/-!
# WP Soundness Proof for `kissat_elim_heap_update`
(`Proofs.Eliminate.kissat_elim_heap_update`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.normIdx true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.Kissat.Proofs.Eliminate

open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Gates
open LeanQbe.T.Examples.Kissat.Spec.Eliminate
open LeanQbe.T.Examples.Kissat.Src.Eliminate

/-- Canonical FrameCalc WP soundness proof for `kissat_elim_heap_update`. -/
public theorem kissat_elim_heap_update_wp (Γ : Env)
    (hScore : Γ.Has "kissat_eliminate_variable_score" eliminateVariableScoreSpec)
    (hUp : Γ.Has "kissat_elim_heap_up" elimHeapUpSpec)
    (hDown : Γ.Has "kissat_elim_heap_down" elimHeapDownSpec) :
    ∀ a m Q X, elimHeapUpdateSpec a m Q X →
      Func.wp Γ kissat_elim_heap_update_body a m Q X := by
  rintro ⟨hp, hlen, v, ⟨⟩⟩ m Q X ⟨h, wvec, wstk, qs, ws1, ws2, sc, ss, R, hok, hws2, hlay, hm, hQ⟩
  have hmx := hok.heap.max_vars_lt
  unfold dimacsBound at hmx
  have hcv := hok.heap.cur_vars_le
  have hws1_len := hok.heap.ws1_len
  have hss_len := hok.heap.ss_len
  unfold Func.wp kissat_elim_heap_update_body
  sym =>
    fsteps_nogrp
    · ftactic => exact hQ ws1 ss m hws1_len hss_len hm
    · ftactic => exact hQ ws1 ss m hws1_len hss_len hm
    · ftactic => exact hQ ws1 ss m hws1_len hss_len hm
    · ftactic =>
        have hv32 : v.toNat < 2 ^ 32 := v.isLt
        have hv_lt : v.toNat < h.cur_vars.toNat := by omega
        have hv_ss : (v.setWidth 64).toNat < ss.length := by
          rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega), hss_len]
          omega
        have _hss_bd : ss.length < 2 ^ 29 := by omega
        sym =>
          fsteps_nogrp
          ftactic =>
            refine wp_call_of_spec _ _ (hScore _ _ _ X ?_)
            dsimp only [eliminateVariableScoreSpec, vals, Arg.val]
            refine ⟨h, wvec, wstk, qs, sc, some ws2,
              array (t := i32) h.work_stk1 ws1 ⋆ array64 h.sim_sig ss ⋆ R,
              hok.score, hws2, hlay, by dsimp only [bveOccFrame]; framecalc using hm, fun nk => ?_⟩
            sym =>
              fsteps_nogrp
              ftactic =>
                rename_i m1 ss1 hss1_eq hss1_len hm1
                refine wp_join_group (ts := []) (fun _ mJ => Q () mJ)
                  (fun _ _ mJ hJ => by rw [Blocks.get_here, wp_ret]; exact hJ) (fun _ hJ => ?_)
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      refine wp_call_of_spec _ _ (hUp _ _ _ X ?_)
                      dsimp only [elimHeapUpSpec, vals, Arg.val]
                      refine ⟨h, ws1, ss1,
                        array (t := i32) h.watch_vec wvec ⋆
                          array (t := i32) h.watch_stk wstk ⋆
                          array (t := i32) h.q_stamp qs ⋆ array64 h.score sc ⋆
                          array (t := i32) h.work_stk2 ws2 ⋆ R,
                        ⟨hok.heap.max_vars_lt, hok.heap.cur_vars_le, hws1_len,
                          by rw [hss1_len, hss_len]⟩,
                        by framecalc using hm1,
                        fun ws1' m2 hws1' hm2 => ?_⟩
                      exact hJ () m2 (hQ ws1' ss1 m2 hws1' (by rw [hss1_len, hss_len])
                        (by framecalc using hm2))
                  · ftactic =>
                      refine wp_join_group (ts := []) (fun _ mJ => Q () mJ)
                        (fun _ _ mJ hJ2 => by rw [Blocks.get_here]; exact hJ () mJ hJ2)
                        (fun _ hJ2 => ?_)
                      sym =>
                        fsteps_nogrp
                        · ftactic =>
                            refine wp_call_of_spec _ _ (hDown _ _ _ X ?_)
                            dsimp only [elimHeapDownSpec, vals, Arg.val]
                            refine ⟨h, ws1, ss1,
                              array (t := i32) h.watch_vec wvec ⋆
                                array (t := i32) h.watch_stk wstk ⋆
                                array (t := i32) h.q_stamp qs ⋆ array64 h.score sc ⋆
                                array (t := i32) h.work_stk2 ws2 ⋆ R,
                              ⟨hok.heap.max_vars_lt, hok.heap.cur_vars_le, hws1_len,
                                by rw [hss1_len, hss_len]⟩,
                              by framecalc using hm1,
                              fun ws1' m2 hws1' hm2 => ?_⟩
                            exact hJ2 () m2 (hQ ws1' ss1 m2 hws1' (by rw [hss1_len, hss_len])
                              (by framecalc using hm2))
                        · ftactic =>
                            exact hQ ws1 ss1 m1 hws1_len (by rw [hss1_len, hss_len])
                              (by framecalc using hm1)

end LeanQbe.T.Examples.Kissat.Proofs.Eliminate
