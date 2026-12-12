/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Definition.kissat_def_kitten_add_ticks
public import LeanQbe.T.Examples.Kissat.Src.Definition
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Definition.Fa1Basic
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join

/-!
# FrameCalc WP Proof of `kissat_def_kitten_add_ticks`
(`Proofs.Definition.kissat_def_kitten_add_ticks`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.Kissat.Proofs.Definition

open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Definition
open LeanQbe.T.Examples.Kissat.Src.Definition

/-- FrameCalc WP soundness proof of `kissat_def_kitten_add_ticks` against
`defKittenAddTicksSpec`. -/
public theorem kissat_def_kitten_add_ticks_wp (Γ : Env) :
    ∀ a m Q X, defKittenAddTicksSpec a m Q X →
      Func.wp Γ kissat_def_kitten_add_ticks_body a m Q X := by
  rintro ⟨hp, delta, ⟨⟩⟩ m Q X ⟨h, scr, R, hlen, hm, hQ⟩
  have h4204 : 4204 < scr.length := by unfold fidK6MinLen at hlen; omega
  unfold Func.wp kissat_def_kitten_add_ticks_body
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_join_state_pure (ts := [i32]) (α := BitVec 32) (fun tk => (tk, ())) (fun _ => True)
        (fun _ tk _ => by
          sym =>
            fsteps
            ftactic =>
              refine hQ tk _ ?_
              unfold fkhTicks
              rw [show (4204 : Nat) = 16816 / 4 from rfl]
              framecalc)
        (fun Jt hJt => by
          sym =>
            fsteps
            all_goals ftactic => trivial)

end LeanQbe.T.Examples.Kissat.Proofs.Definition