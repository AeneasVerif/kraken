/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Limits.Base

/-!
# Specification of `kissat_scale_delta_probe` (`Spec.Limits.kissat_scale_delta_probe`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Limits

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Spec

/-- Small-footprint contract for `kissat_scale_delta_probe(h, delta)`: owns `FullHdr` read-only
and returns an arbitrary `BitVec 64` scaled delta without mutating memory. -/
@[expose] def scaleDeltaProbeSpec : Spec [i64, i64] [i64] :=
  fun (hp, _delta, ()) m Q _ =>
    ∃ (h : FullHdr) (R : Mem 64 → Prop),
      (Eq (h.At hp) ⋆ R) m ∧ ∀ r : BitVec 64, Q (r, ()) m

end LeanQbe.T.Examples.Kissat.Spec.Limits
