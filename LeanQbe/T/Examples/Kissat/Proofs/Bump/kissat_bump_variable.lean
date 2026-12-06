/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Src.Bump
public import LeanQbe.T.Examples.Kissat.Spec.Float64.f64u_add
public import LeanQbe.T.Examples.Kissat.Spec.Heap.kissat_bubble_up
public import LeanQbe.T.Examples.Kissat.Spec.Bump.kissat_rescale_scores
public import LeanQbe.T.Examples.Kissat.Spec.Bump.kissat_bump_variable
public import LeanQbe.T.Examples.Kissat.Proofs.Bump.Basic
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Array
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Examples.Kissat.Proofs.Common.BitVec

/-!
# FrameCalc WP Proof of `kissat_bump_variable` (`Proofs.Bump.kissat_bump_variable`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Bump

open LeanQbe.T
open LeanQbe.T.FC hiding bv32_setWidth64_toNat
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Src.Bump
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Float64
open LeanQbe.T.Examples.Kissat.Spec.Heap
open LeanQbe.T.Examples.Kissat.Spec.Bump
open LeanQbe.T.Examples.Kissat.Proofs.Common

/-- Framed WP soundness proof for `kissat_bump_variable`. -/
public theorem kissat_bump_variable_wp_framed (Γ : Env)
    (P : BitVec 64 → FullHdr → List (BitVec 32) → List (BitVec 32) → List (BitVec 64) →
      (Mem 64 → Prop) → Prop)
    (P_res : BitVec 64 → FullHdr → List (BitVec 64) → (Mem 64 → Prop) → Prop)
    (hP_res : ∀ {hp0 : BitVec 64} {h : FullHdr} {hpArr psArr hp2 ps2 : List (BitVec 32)}
      {sc sc1 : List (BitVec 64)} {R : Mem 64 → Prop},
      P hp0 h hpArr psArr sc R → hp2.length = hpArr.length → ps2.length = psArr.length →
      sc1.length = sc.length →
      P_res hp0 h sc1 (array (t := i32) h.heap hp2 ⋆ array (t := i32) h.pos ps2 ⋆ R))
    (hAdd : Γ.Has "f64u_add" f64uAddSpec)
    (hHeapUp : Γ.Has "kissat_bubble_up" bubbleUpSpec)
    (hRescale : Γ.Has "kissat_rescale_scores" (BumpScoreCallSpecWith P_res)) :
    ∀ a m Q X, BumpVariableSpecWith P a m Q X →
      Func.wp Γ kissat_bump_variable_body a m Q X := by
  rintro ⟨hp, v, ⟨⟩⟩ m Q X ⟨h, hpArr, psArr, sc, R, hok, hP, hm, hQ⟩
  have hcv_lt := hok.cur_vars_lt
  have hhp_len := hok.hp_len
  have hps_len := hok.ps_len
  have hsc_len := hok.sc_len
  have hsc_lt := hok.sc_lt
  have hv_z : (v.setWidth 64).toNat = v.toNat := bv32_setWidth64_toNat v
  unfold Func.wp kissat_bump_variable_body
  sym =>
    fsteps_nogrp
    · ftactic =>
        exact hQ h.scinc hpArr psArr sc m rfl rfl rfl (by
          have hid : h.set_scinc h.scinc = h := by cases h; rfl
          rw [hid]; exact hm)
    · ftactic =>
        have hv_lt : v.toNat < h.cur_vars.toNat := by
          have h1 : ¬ h.cur_vars ≤ v.setWidth 64 := by bv_omega
          have := BitVec.not_le.mp h1
          rw [← hv_z]; exact BitVec.lt_def.mp this
        have hv_sc : (v.setWidth 64).toNat < sc.length := by rw [hv_z]; omega
        sym =>
          fsteps_nogrp
          ftactic =>
            c0_hcall hAdd
            dsimp only [f64uAddSpec]
            intro nsc
            let sc1 := sc.set v.toNat nsc
            have hsc1_len : sc1.length = sc.length := by simp [sc1]
            sym =>
              fsteps_nogrp
              ftactic =>
                refine wp_join_group
                  (fun _ m2 => ∃ hp2 ps2, hp2.length = hpArr.length ∧ ps2.length = psArr.length ∧
                    (Eq (h.At hp) ⋆ array (t := i32) h.heap hp2 ⋆
                      array (t := i32) h.pos ps2 ⋆ array64 h.score sc1 ⋆ R) m2)
                  (fun _ _ m2 ⟨hp2, ps2, hhp2, hps2, hm2⟩ => by
                    sym =>
                      fsteps_nogrp
                      ftactic =>
                        refine wp_join_group
                          (fun _ m3 => ∃ scinc3 sc3, sc3.length = sc.length ∧
                            (Eq ((h.set_scinc scinc3).At hp) ⋆ array (t := i32) h.heap hp2 ⋆
                              array (t := i32) h.pos ps2 ⋆ array64 h.score sc3 ⋆ R) m3)
                          (fun _ _ m3 ⟨scinc3, sc3, hsc3, hm3⟩ => by
                            sym =>
                              fsteps_nogrp
                              ftactic => exact hQ scinc3 hp2 ps2 sc3 m3 hhp2 hps2 hsc3 hm3)
                          (fun J2 hJ2 => by
                            sym =>
                              fsteps_nogrp
                              · ftactic =>
                                  c0_hcall hRescale
                                  refine ⟨h, sc1,
                                    array (t := i32) h.heap hp2 ⋆ array (t := i32) h.pos ps2 ⋆ R,
                                    ⟨by omega, by omega⟩,
                                    hP_res hP hhp2 hps2 hsc1_len,
                                    by framecalc,
                                    fun scinc' sc' m' hlen' hm' => ?_⟩
                                  sym =>
                                    fsteps_nogrp
                                    ftactic =>
                                      refine ⟨scinc', sc', by omega, ?_⟩
                                      framecalc
                              · ftactic =>
                                  exact ⟨h.scinc, sc1, hsc1_len, by
                                    have hid : h.set_scinc h.scinc = h := by cases h; rfl
                                    rw [hid]; exact hm2⟩))
                  (fun J1 hJ1 => by
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                          c0_hcall hHeapUp
                          refine ⟨h, hpArr, psArr, sc1, R,
                            ⟨hcv_lt, hhp_len, hps_len, by omega⟩, ?_,
                            fun hp2 ps2 m2 hhp2 hps2 hm2 => by
                              sym =>
                                fsteps_nogrp
                                ftactic => exact ⟨hp2, ps2, hhp2, hps2, hm2⟩⟩
                          unfold HeapMem; dsimp only [sc1]; rw [← hv_z]; framecalc
                      · ftactic =>
                          exact ⟨hpArr, psArr, rfl, rfl, by
                            dsimp only [sc1]; rw [← hv_z]; framecalc⟩)

/-- WP soundness proof for `kissat_bump_variable` against `bumpVariableSpec`. -/
public theorem kissat_bump_variable_wp (Γ : Env)
    (hAdd : Γ.Has "f64u_add" f64uAddSpec)
    (hHeapUp : Γ.Has "kissat_bubble_up" bubbleUpSpec)
    (hRescale : Γ.Has "kissat_rescale_scores" rescaleScoresSpec) :
    ∀ a m Q X, bumpVariableSpec a m Q X →
      Func.wp Γ kissat_bump_variable_body a m Q X := by
  rintro ⟨hp, v, ⟨⟩⟩ m Q X ⟨h, hpArr, psArr, sc, R, hok, hm, hQ⟩
  exact kissat_bump_variable_wp_framed Γ (fun _ _ _ _ _ _ => True) (fun _ _ _ _ => True)
    (fun _ _ _ _ => trivial) hAdd hHeapUp
    (by
      rintro ⟨hp', ⟨⟩⟩ m0 Q0 X0 ⟨h0, sc0, R0, hok0, _, hm0, hQ0⟩
      exact hRescale (hp', ()) m0 Q0 X0 ⟨h0, sc0, R0, hok0, hm0, hQ0⟩)
    (hp, v, ()) m Q X ⟨h, hpArr, psArr, sc, R, hok, trivial, hm, hQ⟩

end LeanQbe.T.Examples.Kissat.Proofs.Bump
