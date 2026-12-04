/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Heap.kissat_bubble_down
public import LeanQbe.T.Examples.Kissat.Src.Heap
import LeanQbe.T.Examples.Kissat.Proofs.Heap.Basic
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.ControlComb

/-!
# WP Soundness Proof for `kissat_bubble_down` (`Proofs.Heap.kissat_bubble_down`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Heap

open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Heap
open LeanQbe.T.Examples.Kissat.Src.Heap

/-- Soundness proof for `kissat_bubble_down` against `bubbleDownSpec`. -/
public theorem kissat_bubble_down_wp (Γ : Env) :
    ∀ xs m Q X, bubbleDownSpec xs m Q X → Func.wp Γ kissat_bubble_down_body xs m Q X := by
  rintro ⟨p, v, ⟨⟩⟩ m Q X ⟨h, hp, ps, sc, R, hok, hm, hQ⟩
  obtain ⟨hcv_lt, hhp_len, hps_len, hsc_len⟩ := hok
  sym =>
    fsteps_nogrp
    · ftactic => exact hQ hp ps m rfl rfl hm
    · ftactic => exact hQ hp ps m rfl rfl hm
    · ftactic => exact hQ hp ps m rfl rfl hm
    · ftactic => exact hQ hp ps m rfl rfl hm
    · ftactic =>
        have hv_lt : v.toNat < h.cur_vars.toNat := by grind (instances := 0)
        have hp0_lt : ps[v.toNat].toNat < h.heap_len.toNat := by grind (instances := 0)
        have hhl_le : h.heap_len.toNat ≤ h.cur_vars.toNat := by grind (instances := 0)
        let Inv : (BitVec 32 × List (BitVec 32) × List (BitVec 32)) → Mem 64 → Prop :=
          fun (i, hp', ps') m' =>
            i.toNat < h.heap_len.toNat ∧ hp'.length = hp.length ∧ ps'.length = ps.length ∧
            (HeapMem p h hp' ps' sc ⋆ R) m'
        refine wp_while_break_state
          (fun st => (st.1, ())) Inv
          (fun st => (st.1, ())) (fun st => h.heap_len.toNat - st.1.toNat) Inv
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
          sym =>
            fsteps_nogrp
            · ftactic => exact hB ⟨i, hp', ps'⟩ m' ⟨hi_lt, hhp', hps', hm'⟩
            · ftactic => exact hB ⟨i, hp', ps'⟩ m' ⟨hi_lt, hhp', hps', hm'⟩
            · ftactic =>
                let Inv2 : (BitVec 64 × BitVec 32 × BitVec 64) → Mem 64 → Prop :=
                  fun (cp', cv', csc') m2 =>
                    i.toNat < cp'.toNat ∧ cp'.toNat < h.heap_len.toNat ∧
                    cv'.toNat < h.cur_vars.toNat ∧ m2 = m'
                refine wp_join_state (ts := [i64, i32, i64])
                  (fun (cp', cv', csc') => (cp', cv', csc', ())) Inv2 ?_ ?_
                · rintro J ⟨cp', cv', csc'⟩ m2 ⟨hgt, hlt, hcv_lt', hm2⟩
                  subst hm2
                  dsimp only
                  rw [Blocks.get_here]
                  dsimp only
                  have hcp32 : (cp'.setWidth 32).toNat = cp'.toNat :=
                    bv64_setWidth32_toNat_of_lt (by omega)
                  sym =>
                    fsteps_nogrp
                    · ftactic => exact hB ⟨i, hp', ps'⟩ m2 ⟨hi_lt, hhp', hps', hm'⟩
                    · ftactic =>
                        exact hL (cp'.setWidth 32, hp'.set i.toNat cv', ps'.set cv'.toNat i) _
                          (Nat.sub_lt_sub_left hi_lt (hcp32 ▸ hgt))
                          ⟨by omega, by rw [List.length_set, hhp'],
                            by rw [List.length_set, hps'], by framecalc⟩
                · intro J hJ
                  have hcp_gt :
                      i.toNat < (BitVec.setWidth 64 i <<< (1 : Nat) +
                        (1 : BitVec 64)).toNat := by grind (instances := 0)
                  have hsp_gt :
                      i.toNat < (BitVec.setWidth 64 i <<< (1 : Nat) + (1 : BitVec 64) +
                        (1 : BitVec 64)).toNat := by grind (instances := 0)
                  have hcp_lt :
                      (BitVec.setWidth 64 i <<< (1 : Nat) + (1 : BitVec 64)).toNat <
                        h.heap_len.toNat := by grind (instances := 0)
                  have hcv_lt0 :
                      (hp'[((BitVec.setWidth 64 i <<< 1 + 1#64) * 4#64).toNat / 4]'(by
                        grind (instances := 0))).toNat < h.cur_vars.toNat := by
                    grind (instances := 0)
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                        refine wp_join_state (ts := [i64, i32, i64])
                          (fun (cp', cv', csc') => (cp', cv', csc', ())) Inv2
                          (fun _ st m2 hst => by rw [Blocks.get_here]; exact hJ st m2 hst) ?_
                        intro J1 hJ1
                        sym =>
                          fsteps_nogrp
                          · ftactic =>
                              refine wp_join_state (ts := [i64, i32, i64])
                                (fun (cp', cv', csc') => (cp', cv', csc', ())) Inv2
                                (fun _ st m2 hst => by rw [Blocks.get_here]; exact hJ1 st m2 hst) ?_
                              intro J2 hJ2
                              sym =>
                                fsteps_nogrp
                                · ftactic =>
                                    have hsp_lt :
                                        (BitVec.setWidth 64 i <<< (1 : Nat) + (1 : BitVec 64) +
                                          (1 : BitVec 64)).toNat < h.heap_len.toNat := by
                                      grind (instances := 0)
                                    refine hJ2 (_, _, _) m' ⟨hsp_gt, hsp_lt, ?_, rfl⟩
                                    grind (instances := 0)
                                · ftactic =>
                                    exact hJ2 (_, _, _) m' ⟨hcp_gt, hcp_lt, hcv_lt0, rfl⟩
                          · ftactic =>
                              exact hJ1 (_, _, _) m' ⟨hcp_gt, hcp_lt, hcv_lt0, rfl⟩
                    · ftactic => exact hJ (_, _, _) m' ⟨hcp_gt, hcp_lt, hcv_lt0, rfl⟩
        · intro B L _ hL
          exact hL ⟨ps[v.toNat], hp, ps⟩ m ⟨hp0_lt, rfl, rfl, hm⟩

end LeanQbe.T.Examples.Kissat.Proofs.Heap
