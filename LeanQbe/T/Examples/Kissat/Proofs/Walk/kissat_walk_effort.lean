/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Walk.kissat_walk_effort
public import LeanQbe.T.Examples.Kissat.Spec.Tiers.kissat_get_watermark
public import LeanQbe.T.Examples.Kissat.Proofs.Walk.Deps
public import LeanQbe.T.Examples.Kissat.Src.Walk
import LeanQbe.T.Examples.Kissat.Proofs.Walk.Basic
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb

/-!
# WP Soundness Proof for `kissat_walk_effort` (`Proofs.Walk.kissat_walk_effort`)

`framecalc.check = true`, `0` `public section`, `0` `Proof.*` imports.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.normIdx true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.Kissat.Proofs.Walk

open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Tiers
open LeanQbe.T.Examples.Kissat.Spec.Walk
open LeanQbe.T.Examples.Kissat.Src.Walk

public theorem kissat_walk_effort_wp (Γ : Env)
    (hWm : Γ.Has "kissat_get_watermark" Spec.Tiers.getWatermarkSpec) :
    ∀ a m Q X, walkEffortSpec a m Q X → Func.wp Γ kissat_walk_effort_body a m Q X := by
  rintro ⟨hp, mf, ⟨⟩⟩ m Q X ⟨h, ext, R, hm6, hm, hQ⟩
  have hwm := walkEffortSpec_getWatermark_of_spec hWm
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_join_group (fun _ m1 =>
          ∃ ext1, M6Geom hp ext1 ∧ M6ExtW2aRel ext ext1 ∧
            (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext1 ⋆ R) m1)
        (fun _ _ m1 ⟨ext1, hm6_1, hw2a_1, hm1⟩ => by
          sym =>
            fsteps_nogrp
            ftactic =>
              refine wp_join_group (fun _ m2 =>
                  M6Geom hp ext1 ∧ M6ExtW2aRel ext ext1 ∧
                    (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext1 ⋆ R) m2)
                (fun _ _ m2 ⟨hm6_2, hw2a_2, hm2⟩ => by
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      refine wp_join_group (fun _ m3 =>
                          M6Geom hp ext1 ∧ M6ExtW2aRel ext ext1 ∧
                            (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext1 ⋆ R) m3)
                        (fun _ _ m3 ⟨hm6_3, hw2a_3, hm3⟩ => by
                          sym =>
                            fsteps_nogrp
                            ftactic => exact hQ _ ext1 m3 hm6_3 hw2a_3 hm3)
                        (fun _ _ => by
                          sym =>
                            fsteps_nogrp <;> ftactic => exact ⟨hm6_2, hw2a_2, hm2⟩))
                (fun _ _ => by
                  sym =>
                    fsteps_nogrp <;> ftactic => exact ⟨hm6_1, hw2a_1, hm1⟩))
        (fun _ _ => by
          sym =>
            fsteps_nogrp
            · ftactic =>
                refine wp_call_of_spec _ _ (hwm (hp, 0#64, ()) m _ _
                  ⟨h, ext, R, by decide, hm6, hm, ?_⟩)
                intro r ext1 m1 hm6_1 hw2a_1 hm1
                sym => fsteps_nogrp; ftactic => exact ⟨ext1, hm6_1, hw2a_1, hm1⟩
            · ftactic =>
                refine wp_call_of_spec _ _ (hwm (hp, 4#64, ()) m _ _
                  ⟨h, ext, R, by decide, hm6, hm, ?_⟩)
                intro r ext1 m1 hm6_1 hw2a_1 hm1
                sym => fsteps_nogrp; ftactic => exact ⟨ext1, hm6_1, hw2a_1, hm1⟩)

end LeanQbe.T.Examples.Kissat.Proofs.Walk
