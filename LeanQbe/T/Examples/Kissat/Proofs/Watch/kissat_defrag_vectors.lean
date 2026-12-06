/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Watch.kissat_defrag_vectors_impl
public import LeanQbe.T.Examples.Kissat.Spec.Watch.kissat_defrag_vectors
public import LeanQbe.T.Examples.Kissat.Src.Watch
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ProofPrelude

/-!
# FrameCalc WP Soundness Proof for `kissat_defrag_vectors`
(`Proofs.Watch.kissat_defrag_vectors`)

Verifies `Src.Watch.kissat_defrag_vectors_body` against
`Spec.Watch.defragVectorsSpec`.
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

/-- FrameCalc WP soundness proof for `kissat_defrag_vectors`. -/
public theorem kissat_defrag_vectors_wp (Γ : Env)
    (hImpl : Γ.Has "kissat_defrag_vectors_impl" defragVectorsImplSpec) :
    ∀ a m Q X, defragVectorsSpec a m Q X → Func.wp Γ kissat_defrag_vectors_body a m Q X := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨h, vs, R, hb, hl, hlay, hm, hQ⟩
  unfold Func.wp kissat_defrag_vectors_body
  sym =>
    fsteps_nogrp
    · ftactic =>
        refine wp_call_of_spec _ _ ?_
        dsimp only [LeanQbe.T.vals, Arg.val]
        apply hImpl
        exact ⟨h, vs, R, hb, hl, hlay, hm, fun wvec' wstk' wsort' wlen' m' => hQ _ _ _ _ _⟩

end LeanQbe.T.Examples.Kissat.Proofs.Watch
