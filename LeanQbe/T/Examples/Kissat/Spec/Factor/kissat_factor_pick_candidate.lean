/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Factor.Base

/-!
# Specification of `kissat_factor_pick_candidate` (`Spec.Factor.kissat_factor_pick_candidate`)

Small-footprint `3`-array contract for `kissat_factor_pick_candidate(h, ncntd, f0)`
(`0` `Proof.*` imports, `0` theorems).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Factor

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense

/-- Small-footprint `3`-array (`factorPickCandArrs`: `repr`, `wsort`, `work_stk1`) contract
for `kissat_factor_pick_candidate(h, ncntd, f0)`: picks the best scored candidate in
`work_stk1[0 ..< ncntd]` (or `0xFFFFFFFF#32`) while zeroing `wsort` entries, leaving `repr`
and `work_stk1` unchanged. -/
@[expose] def factorPickCandidateSpec : Spec [i64, i32, i32] [i32] :=
  fun (hp, ncntd, f0, ()) m Q _ =>
    ∃ (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop),
      h.max_vars.toNat < 2 * dimacsBound ∧
      h.cur_vars.toNat ≤ h.max_vars.toNat ∧
      ArrLensOk h factorPickCandArrs vs ∧
      f0.toNat < 2 * h.cur_vars.toNat ∧
      ncntd.toNat ≤ 2 * h.max_vars.toNat ∧
      (∀ i < ncntd.toNat, (vs.work_stk1[i]?.getD 0#32).toNat < 2 * h.cur_vars.toNat) ∧
      (Eq (h.At hp) ⋆ ArrSet h factorPickCandArrs vs ⋆ R) m ∧
      ∀ (best : BitVec 32) (ws' : List (BitVec 32)) (m' : Mem 64),
        let vs' := vs.set .wsort ws'
        ws'.length = 2 * h.max_vars.toNat →
        (best = 0xFFFFFFFF#32 ∨ best.toNat < 2 * h.cur_vars.toNat) →
        (Eq (h.At hp) ⋆ ArrSet h factorPickCandArrs vs' ⋆ R) m' →
        Q (best, ()) m'

end LeanQbe.T.Examples.Kissat.Spec.Factor
