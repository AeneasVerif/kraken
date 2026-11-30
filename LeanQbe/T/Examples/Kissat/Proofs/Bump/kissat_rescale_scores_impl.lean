/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Src.Bump
public import LeanQbe.T.Examples.Kissat.Spec.Float64.f64u_div
public import LeanQbe.T.Examples.Kissat.Spec.Float64.f64u_mul
public import LeanQbe.T.Examples.Kissat.Spec.Bump.kissat_rescale_scores_impl
public import LeanQbe.T.Examples.Kissat.Proofs.Bump.Basic
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Array
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb

/-!
# FrameCalc WP Proof of `kissat_rescale_scores_impl`
(`Proofs.Bump.kissat_rescale_scores_impl`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Bump

open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Src.Bump
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Float64
open LeanQbe.T.Examples.Kissat.Spec.Bump

/-- WP soundness proof for `kissat_rescale_scores_impl` against `rescaleScoresImplSpec`. -/
public theorem kissat_rescale_scores_impl_wp (Γ : Env)
    (hMul : Γ.Has "f64u_mul" f64uMulSpec)
    (hDiv : Γ.Has "f64u_div" f64uDivSpec) :
    ∀ a m Q X, rescaleScoresImplSpec a m Q X →
      Func.wp Γ kissat_rescale_scores_impl_body a m Q X := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨h, sc, R, hok, hm, hQ⟩
  have hcv_le := hok.cur_vars_le
  have hsc_lt := hok.sc_lt
  unfold Func.wp kissat_rescale_scores_impl_body
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_loop_inv
        (fun (_mx, mi, ()) m1 => m = m1 ∧ mi.toNat ≤ h.cur_vars.toNat)
        (fun (_mx, mi, ()) _ => h.cur_vars.toNat - mi.toNat)
        (fun J1 hJ1 => by
          sym =>
            fsteps_nogrp
            ftactic => exact ⟨rfl, Nat.zero_le _⟩)
        (fun J1 (mx, mi, ()) m1 ⟨hm1, hmi_le⟩ ih1 => ?_)
      rcases hm1 with rfl
      rw [Blocks.get_here]; dsimp only
      sym =>
        fsteps_nogrp
        · ftactic =>
            have hmi_lt : mi.toNat < h.cur_vars.toNat := by
              have h1 : mi < h.cur_vars := by assumption
              exact BitVec.lt_def.mp h1
            have hmip1 : (mi + 1#64).toNat = mi.toNat + 1 := by
              have := h.cur_vars.isLt; bv_omega
            have hmi_sc : mi.toNat < sc.length := by omega
            sym =>
              fsteps_nogrp
              ftactic =>
                refine wp_join_group (ts := [i64]) (fun (_mx', ()) m2 => m = m2)
                  (fun _ ⟨mx', ⟨⟩⟩ m2 hm2 => by
                    rcases hm2 with rfl
                    sym =>
                      fsteps_nogrp
                      · ftactic => bv_omega
                      · ftactic => exact ⟨rfl, by bv_omega⟩)
                  (fun J2 hJ2 => by
                    sym =>
                      fsteps_nogrp
                      · ftactic => rfl
                      · ftactic => rfl)
        · ftactic =>
            refine wp_join_group (fun (_resc, ()) m2 => m = m2)
              (fun _ ⟨resc, ⟨⟩⟩ m2 hm2 => by
                rcases hm2 with rfl
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    c0_hcall hDiv
                    dsimp only [f64uDivSpec]
                    intro factor
                    sym =>
                      fsteps_nogrp
                      ftactic =>
                        refine wp_loop_inv
                          (fun (vi, ()) m3 => ∃ sc3 : List (BitVec 64),
                            sc3.length = sc.length ∧ vi.toNat ≤ h.cur_vars.toNat ∧
                            (Eq (h.At hp) ⋆ array64 h.score sc3 ⋆ R) m3)
                          (fun (vi, ()) _ => h.cur_vars.toNat - vi.toNat)
                          (fun J3 hJ3 => by
                            sym =>
                              fsteps_nogrp
                              ftactic => exact ⟨sc, rfl, Nat.zero_le _, hm⟩)
                          (fun J3 (vi, ()) m3 ⟨sc3, hsc3, hvi_le, hm3⟩ ih3 => ?_)
                        rw [Blocks.get_here]; dsimp only
                        sym =>
                          fsteps_nogrp
                          · ftactic =>
                              have hvi_lt : vi.toNat < h.cur_vars.toNat := by
                                have h1 : vi < h.cur_vars := by assumption
                                exact BitVec.lt_def.mp h1
                              have hvip1 : (vi + 1#64).toNat = vi.toNat + 1 := by
                                have := h.cur_vars.isLt; bv_omega
                              have hvi_sc3 : vi.toNat < sc3.length := by omega
                              sym =>
                                fsteps_nogrp
                                ftactic =>
                                  c0_hcall hMul
                                  dsimp only [f64uMulSpec]
                                  intro nsc
                                  sym =>
                                    fsteps_nogrp
                                    · ftactic => bv_omega
                                    · ftactic =>
                                        refine ⟨sc3.set vi.toNat nsc, by simp [hsc3], by bv_omega,
                                          ?_⟩
                                        framecalc
                          · ftactic =>
                              c0_hcall hMul
                              dsimp only [f64uMulSpec]
                              intro ninc
                              sym =>
                                fsteps_nogrp
                                ftactic => exact hQ ninc sc3 _ hsc3 (by framecalc))
              (fun J2 hJ2 => by
                sym =>
                  fsteps_nogrp
                  · ftactic => rfl
                  · ftactic => rfl)

end LeanQbe.T.Examples.Kissat.Proofs.Bump
