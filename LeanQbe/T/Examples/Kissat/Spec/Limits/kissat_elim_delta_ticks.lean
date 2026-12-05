/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Limits.Base

/-!
# Specification of `kissat_elim_delta_ticks` (`Spec.Limits.kissat_elim_delta_ticks`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Limits

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Spec

/-- Small-footprint contract for `kissat_elim_delta_ticks(h, initial)`: owns `FullHdr` and the
M6 extension array read-only and returns `elimDeltaTicksVal h ext initial` cleanly. -/
@[expose] def elimDeltaTicksSpec : Spec [i64, .bool] [i64] :=
  fun (hp, initial, ()) m Q _ =>
    ∃ (h : FullHdr) (ext : List (BitVec 64)) (R : Mem 64 → Prop),
      M6Geom hp ext ∧ (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ R) m ∧
      Q (elimDeltaTicksVal h ext initial, ()) m

end LeanQbe.T.Examples.Kissat.Spec.Limits
