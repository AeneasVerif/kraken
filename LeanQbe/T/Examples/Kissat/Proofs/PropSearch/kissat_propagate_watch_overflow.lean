/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.PropSearch.kissat_propagate_watch_overflow
public import LeanQbe.T.Examples.Kissat.Spec.Watch.kissat_push_watch
public import LeanQbe.T.Examples.Kissat.Src.PropSearch
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper

/-!
# FrameCalc WP Soundness Proof for `kissat_propagate_watch_overflow`
(`Proofs.PropSearch.kissat_propagate_watch_overflow`)

Verifies `Src.PropSearch.kissat_propagate_watch_overflow_body` against
`Spec.PropSearch.propagateWatchOverflowSpec`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.normIdx true

namespace LeanQbe.T.Examples.Kissat.Proofs.PropSearch

open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Spec.Watch
open LeanQbe.T.Examples.Kissat.Spec.PropSearch
open LeanQbe.T.Examples.Kissat.Src.PropSearch

/-- FrameCalc WP soundness proof for `kissat_propagate_watch_overflow`. -/
public theorem kissat_propagate_watch_overflow_wp (Γ : Env)
    (hPush : Γ.Has "kissat_push_watch" pushWatchSpec) :
    ∀ a m Q X, propagateWatchOverflowSpec a m Q X →
      Func.wp Γ kissat_propagate_watch_overflow_body a m Q X := by
  rintro ⟨hp, rw_, w0, cref, ⟨⟩⟩ m Q X ⟨h, vs, R, hb, hl, hlay, hw0, hw1, hm, hQ⟩
  unfold Func.wp kissat_propagate_watch_overflow_body
  sym =>
    fsteps_nogrp
    · ftactic =>
        c0_hcall hPush
        exact ⟨h, vs, R, hb, hl, hlay, hw0, hw1, hm, hQ⟩

end LeanQbe.T.Examples.Kissat.Proofs.PropSearch
