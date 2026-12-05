/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Eliminate.kissat_elim_heap_pop
public import LeanQbe.T.Examples.Kissat.Spec.Gates.kissat_elim_heap_down
public import LeanQbe.T.Examples.Kissat.Src.Eliminate
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb

/-!
# WP Soundness Proof for `kissat_elim_heap_pop`
(`Proofs.Eliminate.kissat_elim_heap_pop`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.Kissat.Proofs.Eliminate

open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Gates
open LeanQbe.T.Examples.Kissat.Spec.Eliminate
open LeanQbe.T.Examples.Kissat.Src.Eliminate

/-- Canonical FrameCalc WP soundness proof for `kissat_elim_heap_pop`. -/
public theorem kissat_elim_heap_pop_wp (Γ : Env)
    (hDown : Γ.Has "kissat_elim_heap_down" elimHeapDownSpec) :
    ∀ a m Q X, elimHeapPopSpec a m Q X →
      Func.wp Γ kissat_elim_heap_pop_body a m Q X := by
  rintro ⟨hp, hlen, ⟨⟩⟩ m Q X ⟨h, ws1, ss, R, hok, hm, hQ⟩
  have hmx : h.max_vars.toNat < 2 * dimacsBound := hok.max_vars_lt
  unfold dimacsBound at hmx
  have hcv : h.cur_vars.toNat ≤ h.max_vars.toNat := hok.cur_vars_le
  have hws1_len : ws1.length = 2 * h.max_vars.toNat := hok.ws1_len
  have hss_len : ss.length = h.max_vars.toNat := hok.ss_len
  let HeapState : Mem 64 → Prop := fun m' =>
    ∃ ws1' : List (BitVec 32), ws1'.length = 2 * h.max_vars.toNat ∧
      (Eq (h.At hp) ⋆ array (t := i32) h.work_stk1 ws1' ⋆ array64 h.sim_sig ss ⋆ R) m'
  unfold Func.wp kissat_elim_heap_pop_body
  sym =>
    fsteps_nogrp
    · ftactic => exact hQ 0xFFFFFFFF#32 ws1 m hws1_len hm
    · ftactic => exact hQ 0xFFFFFFFF#32 ws1 m hws1_len hm
    · ftactic =>
        have hhl_pos : 0 < hlen.toNat := by
          have h1 : hlen ≠ 0#64 := by assumption
          have h2 : hlen.toNat ≠ 0 := fun hz => h1 (BitVec.eq_of_toNat_eq hz)
          omega
        have hhl_le : hlen.toNat ≤ h.cur_vars.toNat := by
          have h1 : ¬h.cur_vars.toNat < hlen.toNat := by assumption
          omega
        have hnlen_n : (hlen - 1).toNat = hlen.toNat - 1 := by
          have h1 : (1 : BitVec 64).toNat = 1 := rfl
          have := hlen.isLt
          rw [BitVec.toNat_sub, h1]; omega
        sym =>
          fsteps_nogrp
          ftactic =>
            refine wp_join0 HeapState ?_ ?_
            · intro _ m1 ⟨ws1a, hlen_a, hm1⟩
              rw [Blocks.get_here]
              sym =>
                fsteps_nogrp
                ftactic =>
                  refine wp_join0 HeapState ?_ ?_
                  · intro _ m2 ⟨ws1b, hlen_b, hm2⟩
                    rw [Blocks.get_here]
                    refine wp_join_state (α := BitVec 32) (fun r => (r, ()))
                      (fun _ m3 => m3 = m2) ?_ ?_
                    · rintro _ r m3 hm3; subst m3
                      rw [Blocks.get_here]; rw [wp_ret]
                      exact hQ r ws1b m2 hlen_b hm2
                    · intro _ _
                      sym =>
                        fsteps_nogrp
                        · ftactic => rfl
                        · ftactic => rfl
                  · intro _ hJ2
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                          refine wp_join0 HeapState
                            (fun _ m2 hm2 => by rw [Blocks.get_here]; exact hJ2 m2 hm2) ?_
                          intro _ hJ3
                          sym =>
                            fsteps_nogrp
                            · ftactic =>
                                rename_i pk _ hpk _
                                refine wp_call_of_spec _ _ (hDown _ _ _ X ?_)
                                dsimp only [elimHeapDownSpec, vals, Arg.val]
                                refine ⟨h, pk, ss, R,
                                  ⟨hok.max_vars_lt, hok.cur_vars_le, by omega, hok.ss_len⟩,
                                  by framecalc,
                                  fun ws1c mc hlen_c hmc => ?_⟩
                                rw [wp_jump]; exact hJ3 mc ⟨ws1c, hlen_c, hmc⟩
                            · ftactic =>
                                rename_i pk _ hpk _ _
                                exact ⟨pk, by omega, by framecalc⟩
                      · ftactic => exact ⟨ws1a, hlen_a, hm1⟩
            · intro _ _
              sym =>
                fsteps_nogrp
                · ftactic =>
                    rename_i pk _ hpk _
                    exact ⟨pk, by omega, by framecalc⟩
                · ftactic => exact ⟨ws1, hws1_len, hm⟩

end LeanQbe.T.Examples.Kissat.Proofs.Eliminate
