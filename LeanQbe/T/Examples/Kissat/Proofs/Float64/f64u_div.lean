/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Float64.f64u_div
public import LeanQbe.T.Examples.Kissat.Spec.Float64.f64u_msb64
public import LeanQbe.T.Examples.Kissat.Spec.Float64.f64u_round_pack
public import LeanQbe.T.Examples.Kissat.Src.Float64
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Float64.Basic
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.C0HeadStep

/-!
# WP Soundness Proof for `f64u_div` (`Proofs.Float64.f64u_div`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Float64

open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Spec.Float64
open LeanQbe.T.Examples.Kissat.Src.Float64

local macro "f64_step" : grind =>
  `(grind| (
    fsteps_nogrp
    all_goals try fcall
    all_goals try ftactic =>
      refine wp_pure_group (fun _ _ => ?_) (fun _ _ => ?_) <;> try rw [Blocks.get_here]))

public theorem f64u_div_wp (Γ : Env)
    (hMsb : Γ.Has "f64u_msb64" f64uMsb64Spec)
    (hPack : Γ.Has "f64u_round_pack" f64uRoundPackSpec) :
    ∀ a m Q X, f64uDivSpec a m Q X → Func.wp Γ f64u_div_body a m Q X := by
  rintro ⟨a, b, ⟨⟩⟩ m Q X hQ
  unfold Func.wp f64u_div_body
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_pure_group (fun _ _ => ?_) (fun _ _ => ?_)
      · rw [Blocks.get_here]
        sym =>
          fsteps_nogrp
          ftactic =>
            refine wp_pure_group (fun _ _ => ?_) (fun _ _ => ?_)
            · rw [Blocks.get_here]
              sym =>
                fsteps_nogrp
                ftactic =>
                  refine wp_pure_group (fun _ _ => ?_) (fun _ _ => ?_)
                  · rw [Blocks.get_here]
                    sym =>
                      fsteps_nogrp
                      ftactic =>
                        refine wp_pure_group (fun _ _ => ?_) (fun _ _ => ?_)
                        · rw [Blocks.get_here]
                          sym =>
                            fsteps_nogrp
                            ftactic =>
                              refine wp_pure_group (fun _ _ => ?_) (fun _ _ => ?_)
                              · rw [Blocks.get_here]
                                sym =>
                                  fsteps_nogrp
                                  ftactic =>
                                    refine wp_pure_group (fun _ _ => ?_) (fun _ _ => ?_)
                                    · rw [Blocks.get_here]
                                      sym =>
                                        fsteps_nogrp
                                        ftactic =>
                                          refine wp_pure_group (fun _ _ => ?_) (fun _ _ => ?_)
                                          · rw [Blocks.get_here]
                                            sym =>
                                              fsteps_nogrp
                                              ftactic =>
                                                refine wp_loop_inv (ts := [i64, i64, i64])
                                                  (fun _ m1 => m1 = m)
                                                  (fun (_, _, i, ()) _ => 56 - i.toNat) ?_ ?_
                                                · intro _ hLoop
                                                  sym =>
                                                    fsteps_nogrp
                                                    ftactic => rfl
                                                · rintro _ ⟨q, r, i, ⟨⟩⟩ m1 rfl hLoop
                                                  rw [Blocks.get_here]; dsimp only
                                                  sym =>
                                                    fsteps_nogrp
                                                    · ftactic =>
                                                        have hlt : i.toNat < 56 := by assumption
                                                        refine wp_pure_group
                                                          (fun _ _ => ?_) (fun _ _ => ?_)
                                                        · rw [Blocks.get_here]
                                                          sym =>
                                                            fsteps_nogrp
                                                            · ftactic => bv_omega
                                                            · ftactic => rfl
                                                        · sym => fsteps_nogrp
                                                    · ftactic =>
                                                        sym =>
                                                          f64_step
                                                          all_goals try f64_step
                                                          all_goals try f64_step
                                                          all_goals try f64_step
                                          · sym =>
                                              f64_step
                                              all_goals try f64_step
                                              all_goals try f64_step
                                    · sym =>
                                        f64_step
                                        all_goals try f64_step
                                        all_goals try f64_step
                              · sym =>
                                  f64_step
                                  all_goals try f64_step
                                  all_goals try f64_step
                        · sym =>
                            f64_step
                            all_goals try f64_step
                            all_goals try f64_step
                  · sym =>
                      f64_step
                      all_goals try f64_step
                      all_goals try f64_step
            · sym =>
                f64_step
                all_goals try f64_step
                all_goals try f64_step
      · sym =>
          f64_step
          all_goals try f64_step
          all_goals try f64_step

end LeanQbe.T.Examples.Kissat.Proofs.Float64
