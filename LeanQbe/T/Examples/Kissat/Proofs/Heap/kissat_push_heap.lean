/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Heap.kissat_push_heap
public import LeanQbe.T.Examples.Kissat.Spec.Heap.kissat_bubble_up
public import LeanQbe.T.Examples.Kissat.Src.Heap
import LeanQbe.T.Examples.Kissat.Proofs.Heap.Basic
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.C0HeadStep
import LeanQbe.T.Logic.ControlComb

/-!
# WP Soundness Proof for `kissat_push_heap` (`Proofs.Heap.kissat_push_heap`)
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

/-- Soundness proof for `kissat_push_heap` against `pushHeapSpec`. -/
public theorem kissat_push_heap_wp (Γ : Env)
    (hUp : Γ.Has "kissat_bubble_up" bubbleUpSpec) :
    ∀ xs m Q X, pushHeapSpec xs m Q X → Func.wp Γ kissat_push_heap_body xs m Q X := by
  rintro ⟨p, v, ⟨⟩⟩ m Q X ⟨h, hp, ps, sc, R, hok, hm, hQ⟩
  obtain ⟨hcv_lt, hhp_len, hps_len, hsc_len⟩ := hok
  dsimp only [HeapMem] at hm
  have hself := fullHdr_set_heap_len_self h
  sym =>
    fsteps_nogrp
    · ftactic =>
        exact hQ h.heap_len hp ps m rfl rfl (by rw [hself]; exact hm)
    · ftactic =>
        exact hQ h.heap_len hp ps m rfl rfl (by rw [hself]; exact hm)
    · ftactic =>
        exact hQ h.heap_len hp ps m rfl rfl (by rw [hself]; exact hm)
    · ftactic =>
        have hhl_lt : h.heap_len.toNat < h.cur_vars.toNat := by
          have h1 : ¬h.cur_vars.toNat ≤ h.heap_len.toNat := by assumption
          omega
        have hidx32 : (h.heap_len.setWidth 32).toNat = h.heap_len.toNat :=
          bv64_setWidth32_toNat_of_lt (by omega)
        sym =>
          fsteps
          ftactic =>
            c0_hcall hUp
            refine ⟨h.set_heap_len (h.heap_len + 1#64),
              hp.set h.heap_len.toNat v, ps.set v.toNat (h.heap_len.setWidth 32), sc, R,
              heapOk_upd (heapOk_set_heap_len _ ⟨hcv_lt, hhp_len, hps_len, hsc_len⟩)
                (by simp) (by simp),
              ?_, ?_⟩
            · dsimp only [HeapMem]
              framecalc
            · intro hp' ps' m' hhp' hps' hm'
              exact hQ (h.heap_len + 1#64) hp' ps' m' (by simp [hhp']) (by simp [hps']) hm'

end LeanQbe.T.Examples.Kissat.Proofs.Heap
