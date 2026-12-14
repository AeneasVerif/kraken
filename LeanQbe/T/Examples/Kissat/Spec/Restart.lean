/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Restart.Base
public import LeanQbe.T.Examples.Kissat.Spec.Restart.kissat_switch_search_mode
public import LeanQbe.T.Logic.CanonicalEnv

/-!
# Canonical Upward-Only Specification Module for `Restart` (`Spec.Restart`)

Coalesced specification module defining `Restart` contracts and `specs` matching
`Src.Restart.fns` 1-to-1 (`0` `Src.*` imports, `0` `Proof.*` imports, `0` theorems).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Restart

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Spec
open Std.Internal.Sat
open LeanQbe.T.Examples.Kissat.Spec.Dense

/-- Small-footprint contract for `kissat_restarting(h)`: owns only `FullHdr`, updates at most
`rel_trigger` and `restart_limit` (unchanged when returning `0#64`), and returns `0#64` or
`1#64`. -/
@[expose] def restartingSpec : Spec [i64] [i64] :=
  fun (hp, ()) m Q _ =>
    ∃ (h : FullHdr) (R : Mem 64 → Prop),
      (Eq (h.At hp) ⋆ R) m ∧
      ∀ (rt' rl' r : BitVec 64) (m' : Mem 64),
        (r = 0#64 ∨ r = 1#64) →
        (r = 0#64 → rt' = h.rel_trigger ∧ rl' = h.restart_limit) →
        let h' := restartingHdr h rt' rl'
        (Eq (h'.At hp) ⋆ R) m' →
        Q (r, ()) m'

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

/-- Canonical `3`-row `SpecEntry` table matching `Src.Restart.fns` 1-to-1. -/
@[expose] def specs : List SpecEntry :=
  [ ⟨"kissat_restarting",         [i64], [i64], restartingSpec, true⟩
  , ⟨"kissat_restart",            [i64], [],    restartSpec,    true⟩
  , ⟨"kissat_switch_search_mode", [i64], [],    switchModeSpec, true⟩ ]

end LeanQbe.T.Examples.Kissat.Spec.Restart
