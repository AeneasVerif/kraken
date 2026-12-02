/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Watch.kissat_sort_binary_watches
public import LeanQbe.T.Examples.Kissat.Src.Watch
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.C0HeadStep
import LeanQbe.T.Logic.ControlComb

/-!
# FrameCalc WP Soundness Proof for `kissat_sort_binary_watches`
(`Proofs.Watch.kissat_sort_binary_watches`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.normIdx true

namespace LeanQbe.T.Examples.Kissat.Proofs.Watch

open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Spec.Watch
open LeanQbe.T.Examples.Kissat.Src.Watch

/-- FrameCalc WP soundness proof for `kissat_sort_binary_watches` against
`Spec.Watch.sortBinaryWatchesSpec`. -/
public theorem kissat_sort_binary_watches_wp (Γ : Env) :
    ∀ a m Q X, sortBinaryWatchesSpec a m Q X →
      Func.wp Γ kissat_sort_binary_watches_body a m Q X := by
  rintro ⟨_, ⟨⟩⟩ m Q X ⟨_, _, _, _, _, hm, hQ⟩
  unfold Func.wp kissat_sort_binary_watches_body
  sym => fsteps

end LeanQbe.T.Examples.Kissat.Proofs.Watch
