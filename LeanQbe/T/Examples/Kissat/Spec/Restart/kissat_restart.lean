/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Restart.Base

/-!
# Specification of `kissat_restart` (`Spec.Restart.kissat_restart`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Restart

open Std.Internal.Sat
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense

/-- Small-footprint contract for `kissat_restart(h)`: owns `FullHdr` and the `16` arrays in
`restartArrs`, picks a reuse prefix via `kissat_next_random_decision_level` /
`kissat_next_decision_variable` and backtracks via `kissat_backtrack`, preserving
`CoreWitnessInv` and ensuring `h'.cur_level.toNat ≤ h.cur_level.toNat`. -/
@[expose] def restartSpec : Spec [i64] [] :=
  fun (hp, ()) m Q _ =>
    ∃ (F0 : CNF Nat) (F_cur : List (List Nat)) (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop),
      DenseHdrBounds h ∧ ArrLensOk h restartArrs vs ∧ CoreWitnessInv F0 F_cur h vs ∧
      (Eq (h.At hp) ⋆ ArrSet h restartArrs vs ⋆ R) m ∧
      ∀ (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
        RestartPost F0 F_cur h h' vs vs' →
        (Eq (h'.At hp) ⋆ ArrSet h' restartArrs vs' ⋆ R) m' →
        Q () m'

end LeanQbe.T.Examples.Kissat.Spec.Restart
