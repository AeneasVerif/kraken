/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Limits.Base

/-!
# Specification of `kissat_swap_averages` (`Spec.Limits.kissat_swap_averages`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Limits

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Spec

/-- Small-footprint contract for `kissat_swap_averages(h, old_m, new_m)`: owns `FullHdr` and
`glue_used` (`64` `u32`s), modifies only `{stable, ema_fast_biased, ema_fast_exp,
ema_slow_biased, ema_slow_exp}` and `glue_used[36..63]`, preserving `GuPrefixPres` and
establishing `ModeStateInitOk gu'`. -/
@[expose] def swapAveragesSpec : Spec [i64, i64, i64] [] :=
  fun (hp, _old_m, new_m, ()) m Q _ =>
    ∃ (h : FullHdr) (gu : List (BitVec 32)) (R : Mem 64 → Prop),
      gu.length = 64 ∧ (Eq (h.At hp) ⋆ array (t := i32) h.glue_used gu ⋆ R) m ∧
      ∀ (fb fe sb se : BitVec 64) (gu' : List (BitVec 32)) (m' : Mem 64),
        let st' := if new_m ≠ 0#64 then 1#64 else 0#64
        let h' :=
          ((((h.set_stable st').set_ema_fast_biased fb).set_ema_fast_exp
            fe).set_ema_slow_biased sb).set_ema_slow_exp se
        GuPrefixPres gu gu' → ModeStateInitOk gu' →
        (Eq (h'.At hp) ⋆ array (t := i32) h.glue_used gu' ⋆ R) m' → Q () m'

end LeanQbe.T.Examples.Kissat.Spec.Limits
