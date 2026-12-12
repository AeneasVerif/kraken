/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.GrindCheckers.CommRing.IntMulLemmas

/-!
# `GrindCheckers.CommRing.IntPowStepProofs`: Profile B Pow-Step WP Proof

Specializes `CrpRpnKit.pow_step_wp` (`RpnProofKit`) via `func_wp_of_renameCalls` to prove
`crp_int_pow_step_wp` (`<= std3`, `0` sorry).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.GrindCheckers.CommRing

open Lean.Grind LeanQbe.T

/-- `crp_int_pow_step` satisfies `intPowStepSpec`. -/
public theorem crp_int_pow_step_wp (Γ : Env)
    (hMul : Γ.Has "crp_int_mul_slices" intMulSlicesSpec) :
    ∀ xs m Q X, intPowStepSpec xs m Q X → Func.wp Γ crp_int_pow_step_body xs m Q X := by
  rintro ⟨work, unit, e, ⟨⟩⟩ mem Q X hspec
  rcases hspec with ⟨hdr, pool, tmon, tcoef, tmpMon, tmpCoef, ix, ix2, bnPool, bnA, bnB, bnOut,
    R, hs⟩
  rcases hs with ⟨hm, hwf, hideal, hePos, hrBnd, hcBnd, hQ⟩
  refine func_wp_of_renameCalls bv64ToIntSym Γ crp_bv64_pow_step_body crp_int_pow_step_body
    (work, unit, e, ()) mem Q X rfl ?_
  refine intRpnKit.pow_step_wp (fun s => Γ (bv64ToIntSym s)) (int_has_mulSlices hMul)
    (work, unit, e, ()) mem Q X
    ⟨hdr, ⟨pool, tmon, tcoef, tmpMon, tmpCoef, ix, ix2, bnPool, bnA, bnB, bnOut⟩, R, hm, hwf,
      (intRpnKit_ideal_iff _ _).mpr hideal, hePos, hrBnd, hcBnd,
      fun r hdr' st' m' hm' hpost => hQ r hdr' st'.pool st'.tmon st'.tcoef st'.tmpMon st'.tmpCoef
        st'.ix st'.ix2 st'.bnPool st'.bnA st'.bnB st'.bnOut m' hm' fun hr => ?_⟩
  obtain ⟨hwf', hideal', hext', h2, h4, hstk, hr', hc', hden⟩ := hpost hr
  exact ⟨hwf', (intRpnKit_ideal_iff _ _).mp hideal', hext', h2, h4, hstk, hr', hc',
    fun {α : Type} [inst : CommRing α] ctx => hden ⟨α, inst⟩ ctx⟩

end LeanQbe.T.Examples.GrindCheckers.CommRing
