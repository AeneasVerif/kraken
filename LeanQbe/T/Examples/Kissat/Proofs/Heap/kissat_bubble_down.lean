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
import LeanQbe.T.Logic.C0HeadStep
import LeanQbe.T.Logic.ControlComb

/-!
# WP Soundness Proof for `kissat_bubble_down` (`Proofs.Heap.kissat_bubble_down`)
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

/-- Soundness proof for `kissat_bubble_down` against `bubbleDownSpec`. -/
public theorem kissat_bubble_down_wp (Γ : Env) :
    ∀ xs m Q X, bubbleDownSpec xs m Q X → Func.wp Γ kissat_bubble_down_body xs m Q X := by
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
          (fun st => (st.1, ())) (fun st => h.heap_len.toNat - st.1.toNat) Inv
          ?_ ?_ ?_
        · rintro B ⟨i, hp', ps'⟩ m' ⟨hi_lt, hhp', hps', hm'⟩
          dsimp only
          rw [Blocks.get_here]
          dsimp only
          dsimp only [HeapMem] at hm'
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
          have hcp_eq := bv64_shl1_add1_toNat i
          have hsp_eq := bv64_shl1_add2_toNat i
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
                  have hi32 := i.isLt
                  have hcp_bv :
                      (BitVec.setWidth 64 i <<< (1 : Nat) + (1 : BitVec 64)).toNat =
                        2 * i.toNat + 1 := by
                    simp [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth,
                      Nat.shiftLeft_eq]; omega
                  have hsp_bv :
                      (BitVec.setWidth 64 i <<< (1 : Nat) + (1 : BitVec 64) +
                        (1 : BitVec 64)).toNat = 2 * i.toNat + 2 := by
                    simp [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth,
                      Nat.shiftLeft_eq]; omega
                  have hcp_gt :
                      i.toNat < (BitVec.setWidth 64 i <<< (1 : Nat) +
                        (1 : BitVec 64)).toNat := by rw [hcp_bv]; omega
                  have hsp_gt :
                      i.toNat < (BitVec.setWidth 64 i <<< (1 : Nat) + (1 : BitVec 64) +
                        (1 : BitVec 64)).toNat := by rw [hsp_bv]; omega
                  have hcp_lt :
                      (BitVec.setWidth 64 i <<< (1 : Nat) + (1 : BitVec 64)).toNat <
                        h.heap_len.toNat := by
                    have h1 : ¬h.heap_len.toNat ≤
                        ((BitVec.setWidth 64 i <<< (1 : Nat)).toNat +
                          BitVec.toNat (1 : BitVec 64)) % 2 ^ 64 := by assumption
                    simp [BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, Nat.shiftLeft_eq] at h1
                    rw [hcp_bv]; omega
                  have hidx1 :
                      ((BitVec.setWidth 64 i <<< (1 : Nat)).toNat + 1) % 2 ^ 64 * (4 % 2 ^ 64) %
                        2 ^ 64 / 4 =
                      2 * i.toNat + 1 := by
                    simp [BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, Nat.shiftLeft_eq]; omega
                  have hidx1_eq :
                      ((BitVec.setWidth 64 i <<< (1 : Nat) + 1#64) * 4#64).toNat / 4 =
                        2 * i.toNat + 1 := by
                    rw [BitVec.toNat_mul, hcp_eq]; simp; omega
                  have hcv_lt0 :
                      (hp'[((BitVec.setWidth 64 i <<< 1 + 1#64) * 4#64).toNat / 4]'(by
                        rw [hhp', hidx1_eq]; rw [hcp_bv] at hcp_lt; omega)).toNat <
                        h.cur_vars.toNat := by
                    have h1 : ¬h.cur_vars.toNat ≤
                        hp'[((BitVec.setWidth 64 i <<< 1).toNat + 1) % 2 ^ 64 * (4 % 2 ^ 64) %
                          2 ^ 64 / 4].toNat % 2 ^ 64 := by assumption
                    simp only [hidx1] at h1
                    simp only [hidx1_eq]
                    have := (hp'[2 * i.toNat + 1]'(by
                      rw [hhp']; rw [hcp_bv] at hcp_lt; omega)).isLt
                    omega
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
                                      have h1 :
                                          ((BitVec.setWidth 64 i <<< (1 : Nat)).toNat +
                                            BitVec.toNat (1 : BitVec 64) +
                                            BitVec.toNat (1 : BitVec 64)) % 2 ^ 64 <
                                          h.heap_len.toNat := by assumption
                                      simp [BitVec.toNat_shiftLeft, BitVec.toNat_setWidth,
                                        Nat.shiftLeft_eq] at h1
                                      rw [hsp_bv]; omega
                                    refine hJ2 (_, _, _) m' ⟨hsp_gt, hsp_lt, ?_, rfl⟩
                                    have hidx2 :
                                        ((BitVec.setWidth 64 i <<< (1 : Nat)).toNat + 1 + 1) %
                                          2 ^ 64 * (4 % 2 ^ 64) % 2 ^ 64 / 4 =
                                        2 * i.toNat + 2 := by
                                      simp [BitVec.toNat_shiftLeft, BitVec.toNat_setWidth,
                                        Nat.shiftLeft_eq]; omega
                                    have hidx2_eq :
                                        ((BitVec.setWidth 64 i <<< (1 : Nat) + 1#64 + 1#64) *
                                          4#64).toNat / 4 = 2 * i.toNat + 2 := by
                                      rw [BitVec.toNat_mul, hsp_eq]; simp; omega
                                    have h1 :
                                        hp'[((BitVec.setWidth 64 i <<< 1).toNat + 1 + 1) %
                                          2 ^ 64 * (4 % 2 ^ 64) % 2 ^ 64 / 4].toNat % 2 ^ 64 <
                                        h.cur_vars.toNat := by assumption
                                    simp only [hidx2] at h1
                                    simp only [hidx2_eq]
                                    have := (hp'[2 * i.toNat + 2]'(by
                                      rw [hhp']; rw [hsp_bv] at hsp_lt; omega)).isLt
                                    omega
                                · ftactic =>
                                    exact hJ2 (_, _, _) m' ⟨hcp_gt, hcp_lt, hcv_lt0, rfl⟩
                          · ftactic =>
                              exact hJ1 (_, _, _) m' ⟨hcp_gt, hcp_lt, hcv_lt0, rfl⟩
                    · ftactic => exact hJ (_, _, _) m' ⟨hcp_gt, hcp_lt, hcv_lt0, rfl⟩
        · intro B L _ hL
          exact hL ⟨ps[v.toNat], hp, ps⟩ m ⟨hp0_lt, rfl, rfl, hm⟩

end LeanQbe.T.Examples.Kissat.Proofs.Heap
