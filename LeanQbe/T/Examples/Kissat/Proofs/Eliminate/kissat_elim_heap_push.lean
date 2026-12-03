/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proofs.Eliminate.Deps
public import LeanQbe.T.Examples.Kissat.Src.Eliminate
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.MemLemmas

/-!
# WP Soundness Proof for `kissat_elim_heap_push`
(`Proofs.Eliminate.kissat_elim_heap_push`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.Kissat.Proofs.Eliminate

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Eliminate
open LeanQbe.T.Examples.Kissat.Src.Eliminate

private theorem heapPush_sep_score {P0 P1 P2 P3 P4 P5 P6 P7 P8 : Mem 64 → Prop} {m : Mem 64} :
    (P0 ⋆ P1 ⋆ P2 ⋆ P3 ⋆ P4 ⋆ P5 ⋆ P6 ⋆ P7 ⋆ P8) m →
    (P0 ⋆ P1 ⋆ P2 ⋆ P3 ⋆ P4 ⋆ P7 ⋆ (P5 ⋆ P6 ⋆ P8)) m := by
  have heq : (P0 ⋆ P1 ⋆ P2 ⋆ P3 ⋆ P4 ⋆ P5 ⋆ P6 ⋆ P7 ⋆ P8) =
      (P0 ⋆ P1 ⋆ P2 ⋆ P3 ⋆ P4 ⋆ P7 ⋆ (P5 ⋆ P6 ⋆ P8)) := by ac_rfl
  rw [heq]; exact id

/-- Framed FrameCalc WP soundness proof for `kissat_elim_heap_push`. -/
public theorem kissat_elim_heap_push_wp_framed (Γ : Env)
    (F : ElimExtraFrame) (hF : ElimFrameOk F)
    (hScore : Γ.Has "kissat_eliminate_variable_score" (eliminateVariableScoreSpecWith F))
    (hUp : Γ.Has "kissat_elim_heap_up" elimHeapUpSpec)
    (hDown : Γ.Has "kissat_elim_heap_down" elimHeapDownSpec) :
    ∀ a m Q X, elimHeapPushSpecWith F a m Q X →
      Func.wp Γ kissat_elim_heap_push_body a m Q X := by
  let _ := hF
  rintro ⟨hp, hlen, v, ⟨⟩⟩ m Q X ⟨h, wvec, wstk, qs, ws1, sc, ss, R, hok, hlay, hm, hQ⟩
  have hmx : h.max_vars.toNat < 2 * dimacsBound := hok.heap.max_vars_lt
  unfold dimacsBound at hmx
  have hcv : h.cur_vars.toNat ≤ h.max_vars.toNat := hok.heap.cur_vars_le
  have hws1_len : ws1.length = 2 * h.max_vars.toNat := hok.heap.ws1_len
  have hss_len : ss.length = h.max_vars.toNat := hok.heap.ss_len
  let PushRest : Mem 64 → Prop :=
    array (t := i32) h.watch_vec wvec ⋆ array (t := i32) h.watch_stk wstk ⋆
    array (t := i32) h.q_stamp qs ⋆ array64 h.score sc ⋆ F hp h ⋆ R
  unfold Func.wp kissat_elim_heap_push_body
  sym =>
    fsteps_nogrp
    · ftactic => exact hQ hlen ws1 ss m hws1_len hss_len id hm
    · ftactic => exact hQ hlen ws1 ss m hws1_len hss_len id hm
    · ftactic =>
        have hv_lt : v.toNat < h.cur_vars.toNat := by
          have h1 : ¬h.cur_vars.toNat ≤ v.toNat % 2 ^ 64 := by assumption
          have := v.isLt; omega
        have hhl_le : hlen.toNat ≤ h.cur_vars.toNat := by
          have h1 : ¬h.cur_vars.toNat < hlen.toNat := by assumption
          omega
        refine wp_call_of_spec _ _ (hScore _ m _ X ?_)
        dsimp only [eliminateVariableScoreSpecWith, vals, Arg.val]
        refine ⟨h, wvec, wstk, qs, sc,
          array (t := i32) h.work_stk1 ws1 ⋆ array64 h.sim_sig ss ⋆ R,
          hok.score, hlay, heapPush_sep_score hm, fun nk => ?_⟩
        sym =>
          fsteps_nogrp
          · ftactic =>
              rename_i pk _ hpk _
              let Post : Mem 64 → Prop := fun m' =>
                ∃ ws1' : List (BitVec 32), ws1'.length = 2 * h.max_vars.toNat ∧
                  (Eq (h.At hp) ⋆ array (t := i32) h.work_stk1 ws1' ⋆
                    array64 h.sim_sig pk ⋆ PushRest) m'
              refine wp_join0 Post ?_ ?_
              · intro _ m1 ⟨ws1', hlen', hm1⟩
                rw [Blocks.get_here]; rw [wp_ret]
                exact hQ hlen ws1' pk m1 hlen' (by omega) id
                  (by dsimp only [PushRest] at hm1; framecalc)
              · intro _ hJ1
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      refine wp_call_of_spec _ _ (hUp _ _ _ X ?_)
                      dsimp only [elimHeapUpSpec, vals, Arg.val]
                      refine ⟨h, ws1, pk, PushRest,
                        ⟨hok.heap.max_vars_lt, hok.heap.cur_vars_le, hws1_len, by omega⟩,
                        by dsimp only [PushRest]; framecalc,
                        fun ws1' m1 hlen' hm1 => ?_⟩
                      rw [wp_jump]; exact hJ1 m1 ⟨ws1', hlen', hm1⟩
                  · ftactic =>
                      refine wp_join0 Post
                        (fun _ m1 hm1 => by rw [Blocks.get_here]; exact hJ1 m1 hm1) ?_
                      intro _ hJ2
                      sym =>
                        fsteps_nogrp
                        · ftactic =>
                            refine wp_call_of_spec _ _ (hDown _ _ _ X ?_)
                            dsimp only [elimHeapDownSpec, vals, Arg.val]
                            refine ⟨h, ws1, pk, PushRest,
                              ⟨hok.heap.max_vars_lt, hok.heap.cur_vars_le, hws1_len, by omega⟩,
                              by dsimp only [PushRest]; framecalc,
                              fun ws1' m1 hlen' hm1 => ?_⟩
                            rw [wp_jump]; exact hJ2 m1 ⟨ws1', hlen', hm1⟩
                        · ftactic => exact ⟨ws1, hws1_len, by dsimp only [PushRest]; framecalc⟩
          · ftactic =>
              rename_i pk _ hpk _ _
              exact hQ hlen ws1 pk _ hws1_len (by omega) id (by framecalc)
          · ftactic =>
              rename_i pk_ss _ hpk_ss _ _ _ _ _ hpk_ws0 _ _ pk_ws1 _ hpk_ws1 _
              have hhl_lt : hlen.toNat < h.cur_vars.toNat := by
                have h1 : ¬h.cur_vars.toNat ≤ hlen.toNat := by assumption
                omega
              have hnlen_n : (hlen + 1).toNat = hlen.toNat + 1 := by
                have h1 : (1 : BitVec 64).toNat = 1 := rfl
                rw [BitVec.toNat_add, h1]; omega
              refine wp_call_of_spec _ _ (hUp _ _ _ X ?_)
              dsimp only [elimHeapUpSpec, vals, Arg.val]
              refine ⟨h, pk_ws1, pk_ss, PushRest,
                ⟨hok.heap.max_vars_lt, hok.heap.cur_vars_le, by omega, by omega⟩,
                by dsimp only [PushRest]; framecalc,
                fun ws1' m1 hlen' hm1 => ?_⟩
              rw [wp_ret]
              exact hQ (hlen + 1) ws1' pk_ss m1 hlen' (by omega)
                (fun _ => by rw [hnlen_n]; omega) (by dsimp only [PushRest] at hm1; framecalc)

/-- Canonical FrameCalc WP soundness proof for `kissat_elim_heap_push`. -/
public theorem kissat_elim_heap_push_wp (Γ : Env)
    (hScore : Γ.Has "kissat_eliminate_variable_score" eliminateVariableScoreSpec)
    (hUp : Γ.Has "kissat_elim_heap_up" elimHeapUpSpec)
    (hDown : Γ.Has "kissat_elim_heap_down" elimHeapDownSpec) :
    ∀ a m Q X, elimHeapPushSpec a m Q X →
      Func.wp Γ kissat_elim_heap_push_body a m Q X := by
  rintro ⟨hp, hlen, v, ⟨⟩⟩ m Q X ⟨h, wvec, wstk, qs, ws1, sc, ss, R, hok, hlay, hm, hQ⟩
  exact kissat_elim_heap_push_wp_framed Γ elimEmpFrame elimEmpFrame_ok
    (eliminateVariableScoreSpecWith_emp_of_spec hScore) hUp hDown (hp, hlen, v, ()) m Q X
    ⟨h, wvec, wstk, qs, ws1, sc, ss, R, hok, hlay,
      by simpa only [elimEmpFrame, sep_emp] using hm,
      fun hlen' ws1' ss' m' l1 l2 hbd hm' =>
        hQ hlen' ws1' ss' m' l1 l2 hbd (by simpa only [elimEmpFrame, sep_emp] using hm')⟩

end LeanQbe.T.Examples.Kissat.Proofs.Eliminate
