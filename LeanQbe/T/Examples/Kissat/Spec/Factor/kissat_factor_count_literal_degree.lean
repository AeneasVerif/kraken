/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Factor.Base

/-!
# Specification of `kissat_factor_count_literal_degree`
(`Spec.Factor.kissat_factor_count_literal_degree`)

Small-footprint `1`-array read-only contract for `kissat_factor_count_literal_degree(h, lit)`
(`0` `Proof.*` imports, `0` theorems).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Factor

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense

/-- Small-footprint `1`-array (`watch_vec`) read-only contract for
`kissat_factor_count_literal_degree(h, lit)`. -/
@[expose] def factorCountLitDegSpec : Spec [i64, i32] [i32] :=
  fun (hp, lit, ()) m Q _ =>
    ∃ (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop),
      h.max_vars.toNat < 2 * dimacsBound ∧
      h.cur_vars.toNat ≤ h.max_vars.toNat ∧
      lit.toNat < 2 * h.cur_vars.toNat ∧
      ArrLensOk h factorCountDegArrs vs ∧
      (Eq (h.At hp) ⋆ ArrSet h factorCountDegArrs vs ⋆ R) m ∧
      Q (BitVec.ofNat 32 (watchSize vs.watch_vec lit.toNat), ()) m

end LeanQbe.T.Examples.Kissat.Spec.Factor
