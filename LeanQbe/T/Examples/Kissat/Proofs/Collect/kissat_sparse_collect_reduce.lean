/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Collect.kissat_sparse_collect_reduce
public import LeanQbe.T.Examples.Kissat.Spec.Collect.kissat_sparse_collect_impl
public import LeanQbe.T.Examples.Kissat.Src.Collect
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper

/-!
# WP Soundness Proof for `kissat_sparse_collect_reduce`
(`Proofs.Collect.kissat_sparse_collect_reduce`)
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

public theorem kissat_sparse_collect_reduce_wp (Γ : Env)
    (hImpl : Γ.Has "kissat_sparse_collect_impl" sparseCollectImplSpec) :
    ∀ xs m Q X, sparseCollectReduceSpec xs m Q X →
      Func.wp Γ kissat_sparse_collect_reduce_body xs m Q X := by
  rintro ⟨hp, ufr, ⟨⟩⟩ m Q X
    ⟨h, F0, F_cur, vs, R, hb, hcap_b, hlen, hw0, hdwl0, hnd, hdm0, hrmk0, hm, hQ⟩
  sym =>
    fsteps
    ftactic =>
      refine wp_call_of_spec _ _ (hImpl _ m _ X ⟨h, F0, F_cur, vs, R, hb, hcap_b, hlen,
        hw0, hdwl0, hnd, hdm0, hrmk0, hm,
        fun r h' vs' m' h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20
          hm' => ?_⟩)
      sym =>
        fsteps
        ftactic =>
          exact hQ r h' vs' m' h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18
            h19 h20 hm'

end LeanQbe.T.Examples.Kissat.Proofs.Collect
