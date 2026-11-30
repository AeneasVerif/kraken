/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Limits.Base

/-!
# Specification of `kissat_lcg_next` (`Spec.Limits.kissat_lcg_next`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Limits

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Spec

/-- Small-footprint contract for `kissat_lcg_next(h)`: owns only `FullHdr`, advances `rng_state`
by `lcgNextVal h.rng_state`, and returns `(lcgNextVal h.rng_state) >>> 32`. -/
@[expose] def lcgNextSpec : Spec [i64] [i64] :=
  fun (hp, ()) m Q _ =>
    ∃ (h : FullHdr) (R : Mem 64 → Prop),
      (Eq (h.At hp) ⋆ R) m ∧
      ∀ m',
        let rng' := lcgNextVal h.rng_state
        (Eq ((h.set_rng_state rng').At hp) ⋆ R) m' →
        Q (rng' >>> 32, ()) m'

end LeanQbe.T.Examples.Kissat.Spec.Limits
