/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Src.Definition
public import LeanQbe.T.Examples.Kissat.Spec.Definition.kissat_find_definition_dir
public import LeanQbe.T.Examples.Kissat.Spec.Definition.kissat_find_definition
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.ControlComb

/-!
# FrameCalc WP Proof of `kissat_find_definition` (`Proofs.Definition.kissat_find_definition`)

Direct wrapper delegating `kissat_find_definition(h, v, np, nn)` to
`kissat_find_definition_dir(h, v, np, nn, false)`
(`0` `Proof.*` imports, `0` `FullMem`, `0` `public section`, `set_option framecalc.check true`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Definition

open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Spec.Definition
open LeanQbe.T.Examples.Kissat.Src.Definition

/-- Canonical unframed WP soundness proof for `kissat_find_definition`. -/
public theorem kissat_find_definition_wp (Γ : Env)
    (hDir : Γ.Has "kissat_find_definition_dir" findDefinitionDirSpec) :
    ∀ a m Q X, findDefinitionSpec a m Q X →
      Func.wp Γ kissat_find_definition_body a m Q X := by
  rintro ⟨hp, v, np, nn, ⟨⟩⟩ m Q X
    ⟨h, Fg, vs, R, hb, hlen, hvals, htmk, h16k, hv, hnp, hnn, hpos, hneg, hm, hQ⟩
  unfold Func.wp kissat_find_definition_body
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_call_of_spec _ _ (hDir _ _ _ X ?_)
      dsimp only [findDefinitionDirSpec, vals, Arg.val]
      refine ⟨h, Fg, vs, R, hb, hlen, hvals, htmk, h16k, hv, hnp, hnn, hpos, hneg, hm, ?_⟩
      intro h' vs' m' hext htmk' hsp hsn hhi hm'
      sym =>
        fsteps_nogrp
        ftactic => exact hQ h' vs' m' hext htmk' hsp hsn hhi hm'

end LeanQbe.T.Examples.Kissat.Proofs.Definition
