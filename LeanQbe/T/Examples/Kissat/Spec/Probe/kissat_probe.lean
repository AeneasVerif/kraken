/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Probe.Base

/-!
# Specification of `kissat_probe` (`Spec.Probe.kissat_probe`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Probe

open Std.Internal.Sat
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense

/-- Small-footprint M6 + `ArrSet` (`probeArrs`, `39` arrays) contract for
`kissat_probe(h, initial)`: runs initial or multi-round inprocessing probing (`congruence`,
`substitute`, `backbone`, `vivify`, `sweep`, `transitive_reduction`, `factor`, `classify`), saving
and restoring `h->probing` and updating `M6_WM_PROBE_TICKS`, returning `1#64` (preserving
`ProbeSparseInv` at level `0`) or `20#64` (`F0.Unsat`). -/
@[expose] def probeSpec : Spec [i64, .bool] [i64] :=
  fun (hp, _initial, ()) m Q _ =>
    ∃ (F0 : CNF Nat) (h : FullHdr) (ext : List (BitVec 64)) (vs : ArrVals) (R : Mem 64 → Prop),
      M6Geom hp ext ∧ ProbeHdrBounds h ∧ ArrLensOk h probeArrs vs ∧
      ProbeSparseInv F0 h vs ∧
      (ProbeMem hp h ext vs ⋆ R) m ∧
      ∀ (r : BitVec 64) (h' : FullHdr) (ext' : List (BitVec 64)) (vs' : ArrVals) (m' : Mem 64),
        M6Geom hp ext' → h.CfgEq h' → ProbeHdrBounds h' → ArrLensOk h' probeArrs vs' →
        h'.fuel.toNat ≤ h.fuel.toNat → (r = 1#64 ∨ r = 20#64) →
        (r = 20#64 → F0.Unsat) →
        (r = 1#64 → ProbeSparseInv F0 h' vs') →
        (ProbeMem hp h' ext' vs' ⋆ R) m' →
        Q (r, ()) m'

end LeanQbe.T.Examples.Kissat.Spec.Probe
