/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Collect.kissat_rewatch_arena
public import LeanQbe.T.Examples.Kissat.Spec.Collect.kissat_rewatch_arena_impl
public import LeanQbe.T.Examples.Kissat.Src.Collect
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper

/-!
# WP Soundness Proof for `kissat_rewatch_arena`
(`Proofs.Collect.kissat_rewatch_arena`)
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

public theorem kissat_rewatch_arena_wp (Γ : Env)
    (hImpl : Γ.Has "kissat_rewatch_arena_impl" rewatchArenaImplSpec) :
    ∀ xs m Q X, rewatchArenaSpec xs m Q X →
      Func.wp Γ kissat_rewatch_arena_body xs m Q X := by
  rintro ⟨hp, dst, ⟨⟩⟩ m Q X hSpec
  dsimp only [Func.wp, kissat_rewatch_arena_body]
  sym =>
    fsteps
    ftactic =>
      refine LeanQbe.T.wp_call_of_spec _ _ ?_
      exact hImpl (hp, dst, ()) m Q X hSpec

end LeanQbe.T.Examples.Kissat.Proofs.Collect
