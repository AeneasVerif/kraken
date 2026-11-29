/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Heap.kissat_pop_heap
public import LeanQbe.T.Examples.Kissat.Spec.Heap.kissat_bubble_down
public import LeanQbe.T.Examples.Kissat.Src.Heap
import LeanQbe.T.Examples.Kissat.Proofs.Heap.Basic
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.C0HeadStep
import LeanQbe.T.Logic.ControlComb

/-!
# WP Soundness Proof for `kissat_pop_heap` (`Proofs.Heap.kissat_pop_heap`)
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

/-- Soundness proof for `kissat_pop_heap` against `popHeapSpec`. -/
public theorem kissat_pop_heap_wp (Γ : Env)
    (hDown : Γ.Has "kissat_bubble_down" bubbleDownSpec) :
    ∀ xs m Q X, popHeapSpec xs m Q X → Func.wp Γ kissat_pop_heap_body xs m Q X := by
  rintro ⟨p, ⟨⟩⟩ m Q X ⟨h, hp, ps, sc, R, hok, hm, hQ⟩
  obtain ⟨hcv_lt, hhp_len, hps_len, hsc_len⟩ := hok
  dsimp only [HeapMem] at hm
  have hself := fullHdr_set_heap_len_self h
  sym =>
    fsteps_nogrp
    · ftactic =>
        exact hQ 0xFFFFFFFF#64 h.heap_len hp ps m (.inl rfl)
          (fun ⟨hpos, _⟩ => by
            have hz : h.heap_len = 0#64 := by assumption
            simp [hz] at hpos)
          rfl rfl (by rw [hself]; exact hm)
    · ftactic =>
        exact hQ 0xFFFFFFFF#64 h.heap_len hp ps m (.inl rfl)
          (fun ⟨_, hle⟩ => by
            have hgt : h.cur_vars.toNat < h.heap_len.toNat := by assumption
            omega)
          rfl rfl (by rw [hself]; exact hm)
    · ftactic =>
        have hhl_pos : 0 < h.heap_len.toNat := by
          have hne : h.heap_len ≠ 0#64 := by assumption
          bv_omega
        have hhl_le : h.heap_len.toNat ≤ h.cur_vars.toNat := by
          have hngt : ¬h.cur_vars.toNat < h.heap_len.toNat := by assumption
          omega
        have hnlen : (h.heap_len - 1#64).toNat = h.heap_len.toNat - 1 := by bv_omega
        let nlen := h.heap_len - 1#64
        let h1 := h.set_heap_len nlen
        have hh1 : h1.heap = h.heap ∧ h1.pos = h.pos ∧ h1.score = h.score ∧
            h1.cur_vars = h.cur_vars := ⟨rfl, rfl, rfl, rfl⟩
        let top := hp[0]'(by omega)
        let last := hp[nlen.toNat]'(by dsimp only [nlen]; rw [hnlen]; omega)
        let Inv1 : (List (BitVec 32) × List (BitVec 32)) → Mem 64 → Prop :=
          fun (hp1, ps1) m1 =>
            hp1.length = hp.length ∧ ps1.length = ps.length ∧
            (Eq (h1.At p) ⋆ array (t := i32) h.heap hp1 ⋆
              array (t := i32) h.pos ps1 ⋆ array64 h.score sc ⋆ R) m1
        sym =>
          fsteps_nogrp
          ftactic =>
            refine wp_join_state0 (α := List (BitVec 32) × List (BitVec 32)) Inv1 ?_ ?_
            · rintro J1 ⟨hp1, ps1⟩ m1 ⟨hhp1, hps1, hm1⟩
              rw [Blocks.get_here]
              dsimp only
              refine wp_join_state0 (α := List (BitVec 32) × List (BitVec 32)) Inv1 ?_ ?_
              · rintro J2 ⟨hp2, ps2⟩ m2 ⟨hhp2, hps2, hm2⟩
                rw [Blocks.get_here]
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      refine hQ 0xFFFFFFFF#64 nlen hp2 ps2 m2 (.inl rfl) (fun _ => rfl)
                        hhp2 hps2 ?_
                      rw [show (h.set_heap_len nlen).heap = h.heap from hh1.1,
                          show (h.set_heap_len nlen).pos = h.pos from hh1.2.1,
                          show (h.set_heap_len nlen).score = h.score from hh1.2.2.1]
                      exact hm2
                  · ftactic =>
                      have htop_lt : top.toNat < h.cur_vars.toNat := by
                        have h1' : ¬h.cur_vars.toNat ≤ top.toNat % 2 ^ 64 := by assumption
                        have := top.isLt; omega
                      refine hQ (top.setWidth 64) nlen hp2 ps2 m2
                        (.inr (by bv_omega)) (fun _ => rfl) hhp2 hps2 ?_
                      rw [show (h.set_heap_len nlen).heap = h.heap from hh1.1,
                          show (h.set_heap_len nlen).pos = h.pos from hh1.2.1,
                          show (h.set_heap_len nlen).score = h.score from hh1.2.2.1]
                      exact hm2
              · intro J2 hJ2
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      c0_hcall hDown
                      refine ⟨h1, hp1.set 0 last, ps1.set last.toNat 0#32, sc, R,
                        heapOk_upd (heapOk_set_heap_len _ ⟨hcv_lt, hhp_len, hps_len, hsc_len⟩)
                          (by simp [hhp1]) (by simp [hps1]),
                        ?_, ?_⟩
                      · dsimp only [HeapMem]
                        rw [hh1.1, hh1.2.1, hh1.2.2.1]
                        framecalc
                      · intro hp2 ps2 m2 hhp2 hps2 hm2
                        dsimp only [HeapMem] at hm2
                        rw [hh1.1, hh1.2.1, hh1.2.2.1] at hm2
                        exact hJ2 (hp2, ps2) m2 ⟨by simp [hhp1, hhp2], by simp [hps1, hps2], hm2⟩
                  · ftactic => exact hJ2 (hp1, ps1) m1 ⟨hhp1, hps1, hm1⟩
                  · ftactic => exact hJ2 (hp1, ps1) m1 ⟨hhp1, hps1, hm1⟩
            · intro J1 hJ1
              sym =>
                fsteps_nogrp
                · ftactic =>
                    exact hJ1 (hp, ps.set top.toNat 0xFFFFFFFF#32) _
                      ⟨rfl, by simp, by framecalc⟩
                · ftactic =>
                    exact hJ1 (hp, ps) _ ⟨rfl, rfl, by framecalc⟩

end LeanQbe.T.Examples.Kissat.Proofs.Heap
