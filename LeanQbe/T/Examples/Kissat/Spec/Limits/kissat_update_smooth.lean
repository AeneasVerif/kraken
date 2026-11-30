/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Limits.Base

/-!
# Specification of `kissat_update_smooth` (`Spec.Limits.kissat_update_smooth`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Limits

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Spec

/-- Small-footprint contract for `kissat_update_smooth(h, glue)`: owns only `FullHdr` at `hp`,
returning unchanged if `h.stable ≠ 0#64` and otherwise updating only
`{ema_fast_biased, ema_fast_exp, ema_slow_biased, ema_slow_exp}`. -/
@[expose] def updateSmoothSpec : Spec [i64, i64] [] :=
  fun (hp, _glue, ()) m Q _ =>
    ∃ (h : FullHdr) (R : Mem 64 → Prop),
      (Eq (h.At hp) ⋆ R) m ∧
      if h.stable ≠ 0#64 then
        Q () m
      else
        ∀ (fb fe sb se : BitVec 64) (m' : Mem 64),
          let h' :=
            (((h.set_ema_fast_biased fb).set_ema_fast_exp fe).set_ema_slow_biased
              sb).set_ema_slow_exp se
          (Eq (h'.At hp) ⋆ R) m' → Q () m'

end LeanQbe.T.Examples.Kissat.Spec.Limits
