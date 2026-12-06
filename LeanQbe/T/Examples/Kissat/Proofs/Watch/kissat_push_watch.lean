/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Watch.kissat_push_watch_impl
public import LeanQbe.T.Examples.Kissat.Spec.Watch.kissat_push_watch
public import LeanQbe.T.Examples.Kissat.Src.Watch
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ProofPrelude

/-!
# FrameCalc WP Soundness Proof for `kissat_push_watch`
(`Proofs.Watch.kissat_push_watch`)

Verifies `Src.Watch.kissat_push_watch_body` against `Spec.Watch.pushWatchSpec`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.normIdx true

namespace LeanQbe.T.Examples.Kissat.Proofs.Watch

open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto
open LeanQbe.T.Examples.Kissat.Spec.Watch
open LeanQbe.T.Examples.Kissat.Src.Watch

/-- FrameCalc WP soundness proof for `kissat_push_watch`. -/
public theorem kissat_push_watch_wp (Γ : Env)
    (hImpl : Γ.Has "kissat_push_watch_impl" pushWatchImplSpec) :
    ∀ a m Q X, pushWatchSpec a m Q X → Func.wp Γ kissat_push_watch_body a m Q X := by
  rintro ⟨hp, lit, w0, w1, cnt, ⟨⟩⟩ m Q X ⟨h, vs, R, hb, hl, hlay, hw0, hw1, hm, hQ⟩
  unfold Func.wp kissat_push_watch_body
  sym =>
    fsteps_nogrp
    · ftactic =>
        refine wp_call_of_spec _ _ ?_
        dsimp only [LeanQbe.T.vals, Arg.val]
        apply hImpl
        exact ⟨h, vs, R, hb, hl, hlay, hw0, hw1, hm, hQ⟩

end LeanQbe.T.Examples.Kissat.Proofs.Watch
