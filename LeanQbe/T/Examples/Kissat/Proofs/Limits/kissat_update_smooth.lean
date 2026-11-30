/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Src.Limits
public import LeanQbe.T.Examples.Kissat.Spec.Limits.kissat_update_smooth
public import LeanQbe.T.Examples.Kissat.Spec.Float64.f64u_from_u64
public import LeanQbe.T.Examples.Kissat.Spec.Float64.f64u_sub
public import LeanQbe.T.Examples.Kissat.Spec.Float64.f64u_mul
public import LeanQbe.T.Examples.Kissat.Spec.Float64.f64u_add
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb

/-!
# FrameCalc WP Proof of `kissat_update_smooth` (`Proofs.Limits.kissat_update_smooth`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Limits

open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Src.Limits
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Float64
open LeanQbe.T.Examples.Kissat.Spec.Limits

public theorem kissat_update_smooth_wp (Γ : Env)
    (hFromU64 : Γ.Has "f64u_from_u64" f64uFromU64Spec)
    (hSub : Γ.Has "f64u_sub" f64uSubSpec)
    (hMul : Γ.Has "f64u_mul" f64uMulSpec)
    (hAdd : Γ.Has "f64u_add" f64uAddSpec) :
    ∀ a m Q X, updateSmoothSpec a m Q X →
      Func.wp Γ kissat_update_smooth_body a m Q X := by
  intro (hp, glue, ()) m Q X ⟨h, R, hm, hQ⟩
  unfold Func.wp kissat_update_smooth_body
  sym =>
    fsteps_nogrp
    · ftactic => (
        have hst : h.stable ≠ 0#64 := by assumption
        split at hQ
        · exact hQ
        · exfalso; contradiction)
    · ftactic => (
        have hst : h.stable = 0#64 := by assumption
        split at hQ
        · exfalso; contradiction
        · c0_hcall hFromU64
          intro y
          sym =>
            fsteps_nogrp
            ftactic => (
              refine wp_join_group (ts := [i64]) (fun _ ml => ml = m) ?_ ?_
              · rintro _ ⟨fb1, ⟨⟩⟩ _ rfl
                rw [Blocks.get_here]; dsimp only
                sym =>
                  fsteps_nogrp
                  ftactic => (
                    let P2 : Tup Val [] → Mem 64 → Prop := fun _ m2 =>
                      ∃ fe1, (Eq (((h.set_ema_fast_biased fb1).set_ema_fast_exp
                        fe1).At hp) ⋆ R) m2
                    refine wp_join_group (ts := []) P2 ?_ ?_
                    · rintro _ ⟨⟩ m2 ⟨fe1, hm2⟩
                      rw [Blocks.get_here]
                      sym =>
                        fsteps_nogrp
                        ftactic => (
                          refine wp_join_group (ts := [i64])
                            (fun _ ml => ml = m2) ?_ ?_
                          · rintro _ ⟨sb1, ⟨⟩⟩ _ rfl
                            rw [Blocks.get_here]
                            sym =>
                              fsteps_nogrp
                              ftactic => (
                                let h3 := ((h.set_ema_fast_biased fb1).set_ema_fast_exp
                                  fe1).set_ema_slow_biased sb1
                                let P4 : Tup Val [] → Mem 64 → Prop := fun _ m4 =>
                                  ∃ se1, (Eq ((h3.set_ema_slow_exp se1).At hp) ⋆ R) m4
                                refine wp_join_group (ts := []) P4 ?_ ?_
                                · rintro _ ⟨⟩ m4 ⟨se1, hm4⟩
                                  rw [Blocks.get_here]
                                  sym =>
                                    fsteps_nogrp
                                    ftactic => exact hQ fb1 fe1 sb1 se1 m4 hm4
                                · intro _ hJ4
                                  sym =>
                                    fsteps_nogrp
                                    · ftactic => (
                                        c0_hcall hMul; intro nse
                                        refine wp_join_group (ts := [i64])
                                          (fun _ ml => (Eq (h3.At hp) ⋆ R) ml) ?_ ?_
                                        · rintro _ ⟨se1, ⟨⟩⟩ _ _
                                          rw [Blocks.get_here]; dsimp only
                                          sym =>
                                            fsteps_nogrp
                                            ftactic => exact ⟨se1, by assumption⟩
                                        · intro _ hJ4i
                                          sym =>
                                            fsteps_nogrp
                                            all_goals ftactic => assumption)
                                    · ftactic => exact ⟨_, by assumption⟩)
                          · intro _ hJ3
                            sym =>
                              fsteps_nogrp
                              · ftactic => (
                                  c0_hcall hSub; intro _
                                  sym => fsteps_nogrp; ftactic => (
                                    c0_hcall hMul; intro _
                                    sym => fsteps_nogrp; ftactic => (
                                      c0_hcall hAdd; intro _
                                      sym => fsteps_nogrp; ftactic => rfl)))
                              · ftactic => (
                                  c0_hcall hSub; intro _
                                  sym => fsteps_nogrp; ftactic => (
                                    c0_hcall hMul; intro _
                                    sym => fsteps_nogrp; ftactic => (
                                      c0_hcall hSub; intro _
                                      sym => fsteps_nogrp; ftactic => rfl))))
                    · intro _ hJ2
                      sym =>
                        fsteps_nogrp
                        · ftactic => (
                            c0_hcall hMul; intro nfe
                            refine wp_join_group (ts := [i64])
                              (fun _ ml => (Eq ((h.set_ema_fast_biased fb1).At hp) ⋆ R) ml) ?_ ?_
                            · rintro _ ⟨fe1, ⟨⟩⟩ ml hm_fe
                              rw [Blocks.get_here]; dsimp only
                              sym =>
                                fsteps_nogrp
                                ftactic => exact ⟨fe1, by assumption⟩
                            · intro _ hJ2i
                              sym =>
                                fsteps_nogrp
                                all_goals ftactic => assumption)
                        · ftactic => exact ⟨_, by assumption⟩)
              · intro _ hJ1
                sym =>
                  fsteps_nogrp
                  · ftactic => (
                      c0_hcall hSub; intro _
                      sym => fsteps_nogrp; ftactic => (
                        c0_hcall hMul; intro _
                        sym => fsteps_nogrp; ftactic => (
                          c0_hcall hAdd; intro _
                          sym => fsteps_nogrp; ftactic => rfl)))
                  · ftactic => (
                      c0_hcall hSub; intro _
                      sym => fsteps_nogrp; ftactic => (
                        c0_hcall hMul; intro _
                        sym => fsteps_nogrp; ftactic => (
                          c0_hcall hSub; intro _
                          sym => fsteps_nogrp; ftactic => rfl)))))

end LeanQbe.T.Examples.Kissat.Proofs.Limits
