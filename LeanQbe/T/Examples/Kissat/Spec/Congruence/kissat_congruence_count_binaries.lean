/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Congruence.Base

/-!
# Specification of `kissat_congruence_count_binaries`
(`Spec.Congruence.kissat_congruence_count_binaries`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Congruence

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Watch

/-- Small-footprint `ArrSet` (`3` arrays) specification of
`kissat_congruence_count_binaries(h)`. -/
@[expose] def congCountBinsSpec : Spec [i64] [] :=
  fun (hp, ()) m Q _ =>
    ∃ (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop),
      WatchHdrBounds h ∧ ArrLensOk h congCountBinsArrs vs ∧
      (∀ l < 2 * h.cur_vars.toNat,
        watchOff vs.watch_vec l + watchSize vs.watch_vec l ≤ h.wcap.toNat) ∧
      (Eq (h.At hp) ⋆ ArrSet h congCountBinsArrs vs ⋆ R) m ∧
      ∀ (ws1' : List (BitVec 32)) (m' : Mem 64),
        ws1'.length = 2 * h.max_vars.toNat →
        (Eq (h.At hp) ⋆ ArrSet h congCountBinsArrs (vs.set .work_stk1 ws1') ⋆ R) m' → Q () m'

end LeanQbe.T.Examples.Kissat.Spec.Congruence
