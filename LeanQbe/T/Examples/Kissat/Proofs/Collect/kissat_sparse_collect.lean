/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Collect.kissat_sparse_collect
public import LeanQbe.T.Examples.Kissat.Spec.Collect.kissat_sparse_collect_impl
public import LeanQbe.T.Examples.Kissat.Src.Collect
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper

/-!
# WP Soundness Proof for `kissat_sparse_collect` (`Proofs.Collect.kissat_sparse_collect`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.normIdx true
set_option framecalc.rankHyps true

namespace LeanQbe.T.Examples.Kissat.Proofs.Collect

open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Spec.Collect
open LeanQbe.T.Examples.Kissat.Src.Collect

public theorem kissat_sparse_collect_wp (Γ : Env)
    (hImpl : Γ.Has "kissat_sparse_collect_impl" sparseCollectImplSpec) :
    ∀ xs m Q X, sparseCollectSpec xs m Q X →
      Func.wp Γ kissat_sparse_collect_body xs m Q X := by
  rintro ⟨hp, ⟨⟩⟩ m Q X
    ⟨h, F0, F_cur, vs, R, hb, hcap_b, hlen, ⟨dm0, oom0, hdm0_pos, hw_dm⟩, hdwl0, hnd, hdm0, hrmk0,
      hm, hQ⟩
  sym =>
    fsteps
    fcall hImpl
    · ftactic =>
        sym =>
          fsteps
          ftactic =>
            refine hQ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
              (by framecalc) <;> assumption

end LeanQbe.T.Examples.Kissat.Proofs.Collect
