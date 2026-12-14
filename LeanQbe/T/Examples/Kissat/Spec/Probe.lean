/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Probe.Base

/-!
# Canonical Upward-Only Specification Module for `Probe` (`Spec.Probe`)

Coalesced specification module defining `Probe` contracts and `specs` matching
`Src.Probe.fns` 1-to-1 (`0` `Src.*` imports, `0` `Proof.*` imports, `0` theorems).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Probe

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open Std.Internal.Sat

/-- Small-footprint `FullHdr + M6HdrExt` contract for `kissat_probe_delta_ticks(h, initial)`:
preserves `h` verbatim, initializes `M6HdrExt` if uninitialized when `!initial`, and satisfies
`M6ExtW2aRel ext ext'`. -/
@[expose] def probeDeltaTicksSpec : Spec [i64, .bool] [i64] :=
  fun (hp, _initial, ()) m Q _ =>
    ∃ (h : FullHdr) (ext : List (BitVec 64)) (R : Mem 64 → Prop),
      M6Geom hp ext ∧
      (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ R) m ∧
      ∀ (r : BitVec 64) (ext' : List (BitVec 64)) (m' : Mem 64),
        M6Geom hp ext' → M6ExtW2aRel ext ext' →
        (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext' ⋆ R) m' →
        Q (r, ()) m'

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

/-- Canonical `2`-row `SpecEntry` table aligned 1-to-1 with `Src.Probe.fns`. -/
@[expose] def specs : List SpecEntry :=
  [ ⟨"kissat_probe_delta_ticks", [i64, .bool], [i64], probeDeltaTicksSpec, true⟩
  , ⟨"kissat_probe", [i64, .bool], [i64], probeSpec, true⟩ ]

end LeanQbe.T.Examples.Kissat.Spec.Probe
