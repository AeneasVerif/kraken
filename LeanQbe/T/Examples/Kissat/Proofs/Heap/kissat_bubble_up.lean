/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Heap.kissat_bubble_up
public import LeanQbe.T.Examples.Kissat.Src.Heap
import LeanQbe.T.Examples.Kissat.Proofs.Heap.Basic
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.C0HeadStep
import LeanQbe.T.Logic.ControlComb

/-!
# WP Soundness Proof for `kissat_bubble_up` (`Proofs.Heap.kissat_bubble_up`)
-/

set_option autoImplicit false
set_option framecalc.check false

namespace LeanQbe.T.Examples.Kissat.Proofs.Heap

open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Heap
open LeanQbe.T.Examples.Kissat.Src.Heap

/-- Soundness proof for `kissat_bubble_up` against `bubbleUpSpec`. -/
public theorem kissat_bubble_up_wp (Γ : Env) :
    ∀ xs m Q X, bubbleUpSpec xs m Q X → Func.wp Γ kissat_bubble_up_body xs m Q X := by
  rintro ⟨p, v, ⟨⟩⟩ m Q X ⟨h, hp, ps, sc, R, hok, hm, hQ⟩
  obtain ⟨hcv_lt, hhp_len, hps_len, hsc_len⟩ := hok
  dsimp only [HeapMem] at hm
  sym =>
    fsteps_nogrp
    · ftactic => exact hQ hp ps m rfl rfl hm
    · ftactic => exact hQ hp ps m rfl rfl hm
    · ftactic => exact hQ hp ps m rfl rfl hm
    · ftactic => exact hQ hp ps m rfl rfl hm
    · ftactic =>
        have hv_lt : v.toNat < h.cur_vars.toNat := by
          have h1 : ¬h.cur_vars.toNat ≤ v.toNat % 2 ^ 64 := by assumption
          have := v.isLt; omega
        have hp0_lt : ps[v.toNat].toNat < h.heap_len.toNat := by
          have h1 : ¬h.heap_len.toNat ≤ ps[v.toNat].toNat % 2 ^ 64 := by assumption
          have := ps[v.toNat].isLt; omega
        have hhl_le : h.heap_len.toNat ≤ h.cur_vars.toNat := by
          have h1 : ¬h.cur_vars.toNat < h.heap_len.toNat := by assumption
          omega
        let Inv : (BitVec 32 × List (BitVec 32) × List (BitVec 32)) → Mem 64 → Prop :=
          fun (i, hp', ps') m' =>
            i.toNat < h.heap_len.toNat ∧ hp'.length = hp.length ∧ ps'.length = ps.length ∧
            (HeapMem p h hp' ps' sc ⋆ R) m'
        refine wp_while_break_state
          (fun st => (st.1, ())) Inv
          (fun st => (st.1, ())) (fun st => st.1.toNat) Inv
          ?_ ?_ ?_
        · rintro B ⟨i, hp', ps'⟩ m' ⟨hi_lt, hhp', hps', hm'⟩
          dsimp only
          rw [Blocks.get_here]
          dsimp only
          sym =>
            fsteps
            ftactic =>
              exact hQ (hp'.set i.toNat v) (ps'.set v.toNat i) _
                (by rw [List.length_set, hhp']) (by rw [List.length_set, hps']) (by framecalc)
        · rintro B L ⟨i, hp', ps'⟩ m' hB hL ⟨hi_lt, hhp', hps', hm'⟩
          dsimp only
          rw [Blocks.get_here]
          dsimp only
          dsimp only [HeapMem] at hm'
          sym =>
            fsteps_nogrp
            · ftactic => exact hB ⟨i, hp', ps'⟩ m' ⟨hi_lt, hhp', hps', hm'⟩
            · ftactic => exact hB ⟨i, hp', ps'⟩ m' ⟨hi_lt, hhp', hps', hm'⟩
            · ftactic =>
                have hi_pos : 0 < i.toNat := by assumption
                have hpp_lt : ((i - 1#32) >>> 1).toNat < i.toNat := u32_sub1_lshr1_lt hi_pos
                exact hL ((i - 1#32) >>> 1,
                  hp'.set i.toNat (hp'[((i - 1#32) >>> 1).toNat]'(by omega)),
                  ps'.set (hp'[((i - 1#32) >>> 1).toNat]'(by omega)).toNat i) _ hpp_lt
                  ⟨by omega, by rw [List.length_set, hhp'], by rw [List.length_set, hps'],
                    by framecalc⟩
            · ftactic => exact hB ⟨i, hp', ps'⟩ m' ⟨hi_lt, hhp', hps', hm'⟩
        · intro B L _ hL
          exact hL ⟨ps[v.toNat], hp, ps⟩ m ⟨hp0_lt, rfl, rfl, hm⟩

end LeanQbe.T.Examples.Kissat.Proofs.Heap
