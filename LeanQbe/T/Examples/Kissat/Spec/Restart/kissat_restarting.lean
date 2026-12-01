/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Restart.Base

/-!
# Specification of `kissat_restarting` (`Spec.Restart.kissat_restarting`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Restart

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Spec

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

end LeanQbe.T.Examples.Kissat.Spec.Restart
