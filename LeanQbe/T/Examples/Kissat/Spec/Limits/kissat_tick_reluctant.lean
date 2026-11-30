/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Limits.Base

/-!
# Specification of `kissat_tick_reluctant` (`Spec.Limits.kissat_tick_reluctant`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Limits

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Spec

/-- Small-footprint contract for `kissat_tick_reluctant(h)`: owns only `FullHdr` at `hp` and
updates it via `tickReluctantHdr h` (touching only `rel_wait`, `rel_u`, `rel_v`, `rel_trigger`). -/
@[expose] def tickReluctantSpec : Spec [i64] [] :=
  fun (hp, ()) m Q _ =>
    ∃ (h : FullHdr) (R : Mem 64 → Prop),
      (Eq (h.At hp) ⋆ R) m ∧
      ∀ m', (Eq ((tickReluctantHdr h).At hp) ⋆ R) m' → Q () m'

end LeanQbe.T.Examples.Kissat.Spec.Limits
