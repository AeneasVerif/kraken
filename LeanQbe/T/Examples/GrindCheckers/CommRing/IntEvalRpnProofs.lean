/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.GrindCheckers.CommRing.IntEvalLemmas

/-!
# `GrindCheckers.CommRing.IntEvalRpnProofs`: Profile B RPN Loop & Hypothesis Loader WP Proofs

Specializes `CrpRpnKit.eval_rpn_wp` and `CrpRpnKit.load_hyps_wp` (`RpnProofKit`) via
`func_wp_of_renameCalls` to prove `crp_int_eval_rpn_wp` and `crp_int_load_hyps_wp` (`<= std3`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.GrindCheckers.CommRing

open Lean.Grind LeanQbe.T

/-- `crp_int_eval_rpn` satisfies `intEvalRpnSpec`. -/
public theorem crp_int_eval_rpn_wp (Γ : Env)
    (hStep : Γ.Has "crp_int_eval_step" intEvalStepSpec) :
    ∀ xs m Q X, intEvalRpnSpec xs m Q X → Func.wp Γ crp_int_eval_rpn_body xs m Q X := by
  rintro ⟨work, unit, code, len, allow_cert, ⟨⟩⟩ mem Q X hspec
  rcases hspec with ⟨hdr, pool, tmon, tcoef, tmpMon, tmpCoef, ix, ix2, bnPool, bnA, bnB, bnOut,
    cs, R, hs⟩
  rcases hs with ⟨hm, hlenLe, hcsLt, hwf, hideal, hQ⟩
  refine func_wp_of_renameCalls bv64ToIntSym Γ crp_bv64_eval_rpn_body crp_int_eval_rpn_body
    (work, unit, code, len, allow_cert, ()) mem Q X rfl ?_
  refine intRpnKit.eval_rpn_wp (fun s => Γ (bv64ToIntSym s)) (int_has_evalStep hStep)
    (work, unit, code, len, allow_cert, ()) mem Q X
    ⟨hdr, ⟨pool, tmon, tcoef, tmpMon, tmpCoef, ix, ix2, bnPool, bnA, bnB, bnOut⟩, cs, R, hm,
      hlenLe, hcsLt, hwf, (intRpnKit_ideal_iff _ _).mpr hideal,
      fun r hdr' st' m' hm' hpost =>
        hQ r hdr' st'.pool st'.tmon st'.tcoef st'.tmpMon st'.tmpCoef
          st'.ix st'.ix2 st'.bnPool st'.bnA st'.bnB st'.bnOut m' hm' fun hr => ?_⟩
  obtain ⟨hwf', hideal', hext', hrpn⟩ := hpost hr
  exact ⟨hwf', (intRpnKit_ideal_iff _ _).mp hideal', hext', fun h0 =>
    ⟨(hrpn h0).1, fun {α : Type} [inst : CommRing α] ctx => by
      have h := (hrpn h0).2 ⟨α, inst⟩ ctx
      rwa [intRpnKit_stkList_eq, intRpnKit_stkList_eq] at h⟩⟩

/-- `crp_int_load_hyps` satisfies `intLoadHypsSpec`. -/
public theorem crp_int_load_hyps_wp (Γ : Env)
    (hEval : Γ.Has "crp_int_eval_rpn" intEvalRpnSpec) :
    ∀ xs m Q X, intLoadHypsSpec xs m Q X → Func.wp Γ crp_int_load_hyps_body xs m Q X := by
  rintro ⟨prob, pwords, work, unit, m, ⟨⟩⟩ mem Q X hspec
  rcases hspec with ⟨hdr, pool, tmon, tcoef, tmpMon, tmpCoef, ix, ix2, bnPool, bnA, bnB, bnOut,
    ps, R, hs⟩
  rcases hs with ⟨hm, hpsL, hps58, hps2, hm256, hsp0, hnh0, hns0, hwf, hideal, hQ⟩
  refine func_wp_of_renameCalls bv64ToIntSym Γ crp_bv64_load_hyps_body crp_int_load_hyps_body
    (prob, pwords, work, unit, m, ()) mem Q X rfl ?_
  refine intRpnKit.load_hyps_wp (fun s => Γ (bv64ToIntSym s)) (int_has_evalRpn hEval)
    (prob, pwords, work, unit, m, ()) mem Q X
    ⟨hdr, ⟨pool, tmon, tcoef, tmpMon, tmpCoef, ix, ix2, bnPool, bnA, bnB, bnOut⟩, ps, R,
      hm, hpsL, hps58, hps2, hm256, hsp0, hnh0, hns0, hwf, (intRpnKit_ideal_iff _ _).mpr hideal,
      fun pos hdr' st' m' hm' hpost =>
        hQ pos hdr' st'.pool st'.tmon st'.tcoef st'.tmpMon
          st'.tmpCoef st'.ix st'.ix2 st'.bnPool st'.bnA st'.bnB st'.bnOut m' hm' fun hpos => ?_⟩
  obtain ⟨hpLe, hwf', hideal', h2, h3, hskip, hhyps⟩ := hpost hpos
  exact ⟨hpLe, hwf', (intRpnKit_ideal_iff _ _).mp hideal', h2, h3, hskip,
    fun {α : Type} [inst : CommRing α] ctx hh h hlt => hhyps ⟨α, inst⟩ ctx hh h hlt⟩

end LeanQbe.T.Examples.GrindCheckers.CommRing
