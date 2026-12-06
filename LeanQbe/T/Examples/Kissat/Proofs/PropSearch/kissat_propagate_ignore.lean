/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.PropSearch.kissat_propagate_ignore
public import LeanQbe.T.Examples.Kissat.Spec.PropSearch.kissat_propagate_ignore_hot
public import LeanQbe.T.Examples.Kissat.Src.PropSearch
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper

/-!
# FrameCalc WP Soundness Proof for `kissat_propagate_ignore`
(`Proofs.PropSearch.kissat_propagate_ignore`)

Trivial forwarding proof: `Src.PropSearch.kissat_propagate_ignore_body` forwards directly
to `kissat_propagate_ignore_hot`, whose specification `propagateIgnoreHotSpec` is
definitionally equal to `propagateIgnoreSpec`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.PropSearch

open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Spec.PropSearch
open LeanQbe.T.Examples.Kissat.Src.PropSearch

/-- FrameCalc WP soundness proof for `kissat_propagate_ignore` (1-line forwarder to `_hot`). -/
public theorem kissat_propagate_ignore_wp (Γ : Env)
    (hHot : Γ.Has "kissat_propagate_ignore_hot" propagateIgnoreHotSpec) :
    ∀ a m Q X, propagateIgnoreSpec a m Q X →
      Func.wp Γ kissat_propagate_ignore_body a m Q X := by
  rintro ⟨hp, ignore_ref, ⟨⟩⟩ m Q X hPre
  unfold Func.wp kissat_propagate_ignore_body
  exact LeanQbe.T.wp_call_of_spec _ _ (hHot (hp, ignore_ref, ()) m Q X hPre)

end LeanQbe.T.Examples.Kissat.Proofs.PropSearch
