/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Walk.kissat_walk_effort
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
open LeanQbe.T.Examples.Kissat.Spec.Walk
open LeanQbe.T.Examples.Kissat.Src.Walk

public theorem kissat_walk_effort_wp (Γ : Env) :
    ∀ a m Q X, walkEffortSpec a m Q X → Func.wp Γ kissat_walk_effort_body a m Q X := by
  rintro ⟨hp, mf, ⟨⟩⟩ m Q X ⟨h, R, hm, hQ⟩
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_join_group (fun _ m1 => (Eq (h.At hp) ⋆ R) m1)
        (fun _ _ m1 hm1 => by
          sym =>
            fsteps_nogrp
            ftactic =>
              refine wp_join_group (fun _ m2 => (Eq (h.At hp) ⋆ R) m2)
                (fun _ _ m2 hm2 => by sym => fsteps_nogrp; ftactic => exact hm2)
                (fun _ _ => by sym => fsteps_nogrp <;> ftactic => exact hm1))
        (fun _ _ => by sym => fsteps_nogrp <;> ftactic => exact hm)

end LeanQbe.T.Examples.Kissat.Proofs.Walk
