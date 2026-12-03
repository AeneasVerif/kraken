/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Collect.kissat_flush_binary_watches
public import LeanQbe.T.Examples.Kissat.Proofs.Collect.kissat_flush_binary_watches_impl
public import LeanQbe.T.Examples.Kissat.Src.Collect
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper

/-!
# WP Soundness Proof for `kissat_flush_binary_watches`
(`Proofs.Collect.kissat_flush_binary_watches`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.normIdx true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.Kissat.Proofs.Collect

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Spec.Collect
open LeanQbe.T.Examples.Kissat.Src.Collect

public theorem kissat_flush_binary_watches_wp (Γ : Env)
    (hImpl : Γ.Has "kissat_flush_binary_watches_impl" flushBinaryWatchesImplSpec) :
    ∀ xs m Q X, flushBinaryWatchesSpec xs m Q X →
      Func.wp Γ kissat_flush_binary_watches_body xs m Q X := by
  rintro ⟨hp, ⟨⟩⟩ m Q X hSpec
  dsimp only [Func.wp, kissat_flush_binary_watches_body]
  sym =>
    fsteps
    ftactic =>
      refine LeanQbe.T.wp_call_of_spec _ _ ?_
      exact hImpl (hp, PUnit.unit) m Q X hSpec

end LeanQbe.T.Examples.Kissat.Proofs.Collect
