/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Factor.Base

/-!
# Specification of `kissat_has_factor_candidates`
(`Spec.Factor.kissat_has_factor_candidates`)

Small-footprint `2`-array read-only contract for `kissat_has_factor_candidates(h)`
(`0` `Proof.*` imports, `0` theorems).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Factor

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense

/-- Small-footprint `2`-array (`values`, `flags`) read-only contract for
`kissat_has_factor_candidates(h)`. -/
@[expose] def hasFactorCandidatesSpec : Spec [i64] [.bool] :=
  fun (hp, ()) m Q _ =>
    ∃ (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop),
      h.max_vars.toNat < 2 * dimacsBound ∧
      h.cur_vars.toNat ≤ h.max_vars.toNat ∧
      ArrLensOk h factorHasCandsArrs vs ∧
      (Eq (h.At hp) ⋆ ArrSet h factorHasCandsArrs vs ⋆ R) m ∧
      ∀ r : Bool, Q (r, ()) m

end LeanQbe.T.Examples.Kissat.Spec.Factor
