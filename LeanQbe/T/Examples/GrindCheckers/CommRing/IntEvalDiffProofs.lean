/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.GrindCheckers.CommRing.IntCheckLemmas

/-!
# `GrindCheckers.CommRing.IntEvalDiffProofs`: Profile B Goal Difference WP Proof

Specializes `CrpRpnKit.eval_diff_wp` (`RpnProofKit`) via `func_wp_of_renameCalls` to prove
`crp_int_eval_diff_wp` (`<= std3`, `0` sorry).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.GrindCheckers.CommRing

open Lean.Grind LeanQbe.T

/-- `crp_int_eval_diff` satisfies `intEvalDiffSpec`. -/
public theorem crp_int_eval_diff_wp (Γ : Env)
    (hEval : Γ.Has "crp_int_eval_rpn" intEvalRpnSpec)
    (hAdd : Γ.Has "crp_int_op_addsub" intOpAddSubSpec) :
    ∀ xs m Q X, intEvalDiffSpec xs m Q X → Func.wp Γ crp_int_eval_diff_body xs m Q X := by
  rintro ⟨prob, pwords, work, unit, pos, ⟨⟩⟩ mem Q X hspec
  rcases hspec with ⟨hdr0, pool0, tmon0, tcoef0, tmpM0, tmpC0, ix0, ix20, bp0, bnA0, bnB0, bnO0,
    ps, R, hs⟩
  rcases hs with ⟨hm, hpsL, hps58, hsp0, hwf0, hideal0, hQ⟩
  refine func_wp_of_renameCalls bv64ToIntSym Γ crp_bv64_eval_diff_body crp_int_eval_diff_body
    (prob, pwords, work, unit, pos, ()) mem Q X rfl ?_
  refine intRpnKit.eval_diff_wp (fun s => Γ (bv64ToIntSym s)) (int_has_evalRpn hEval)
    (int_has_opAddSub hAdd) (prob, pwords, work, unit, pos, ()) mem Q X
    ⟨hdr0, ⟨pool0, tmon0, tcoef0, tmpM0, tmpC0, ix0, ix20, bp0, bnA0, bnB0, bnO0⟩, ps, R,
      hm, hpsL, hps58, hsp0, hwf0, (intRpnKit_ideal_iff _ _).mpr hideal0,
      fun r hdr' st' m' hm' hpost =>
        hQ r hdr' st'.pool st'.tmon st'.tcoef st'.tmpMon
          st'.tmpCoef st'.ix st'.ix2 st'.bnPool st'.bnA st'.bnB st'.bnOut m' hm' fun hr => ?_⟩
  obtain ⟨hwf', hideal', hext', h2, hden⟩ := hpost hr
  exact ⟨hwf', (intRpnKit_ideal_iff _ _).mp hideal', hext', h2,
    fun {α : Type} [inst : CommRing α] ctx => hden ⟨α, inst⟩ ctx⟩

end LeanQbe.T.Examples.GrindCheckers.CommRing
