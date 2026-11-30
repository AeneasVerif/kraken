/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Limits.Base

/-!
# Specification of `kissat_mode_state_init` (`Spec.Limits.kissat_mode_state_init`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Limits

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Spec

/-- Small-footprint contract for `kissat_mode_state_init(h)`: owns `FullHdr` (read-only) and
`glue_used` (`64` `u32`s), preserving `glue_used[0..35]` (`GuPrefixPres`) and establishing
`ModeStateInitOk gu'`. -/
@[expose] def modeStateInitSpec : Spec [i64] [] :=
  fun (hp, ()) m Q _ =>
    ∃ (h : FullHdr) (gu : List (BitVec 32)) (R : Mem 64 → Prop),
      gu.length = 64 ∧ (Eq (h.At hp) ⋆ array (t := i32) h.glue_used gu ⋆ R) m ∧
      ∀ (gu' : List (BitVec 32)) (m' : Mem 64),
        GuPrefixPres gu gu' → ModeStateInitOk gu' →
        (Eq (h.At hp) ⋆ array (t := i32) h.glue_used gu' ⋆ R) m' → Q () m'

end LeanQbe.T.Examples.Kissat.Spec.Limits
