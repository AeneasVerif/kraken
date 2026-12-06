/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Limits.Base

/-!
# Specification of `kissat_mark_added_literal` (`Spec.Limits.kissat_mark_added_literal`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Limits

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Spec

/-- Small-footprint contract for `kissat_mark_added_literal(h, lit)`: sets `FL_SUBSUME` and the
literal-polarity factoring bit (`FL_FACT_P`/`FL_FACT_N`) in `flags[lit >>> 1]` and increments
`glue_used[24..25]` (`FCT_GU_MARKED`) when that polarity bit transitions from `0` to `1`. -/
@[expose] def markAddedLiteralSpec : Spec [i64, i32] [] :=
  fun (hp, lit, ()) m Q _ =>
    ∃ (h : FullHdr) (fl gu : List (BitVec 32)) (R : Mem 64 → Prop),
      h.cur_vars.toNat < 2 ^ 32 ∧
      h.cur_vars.toNat ≤ fl.length ∧
      gu.length = 64 ∧
      (Eq (h.At hp) ⋆ array (t := i32) h.flags fl ⋆ array (t := i32) h.glue_used gu ⋆ R) m ∧
      if h.cur_vars.toNat ≤ lit.toNat / 2 then
        Q () m
      else
        ∀ m',
          let v := lit.toNat / 2
          let fv := fl[v]?.getD 0#32
          let fbit := if (lit &&& 1#32) ≠ 0#32 then 64#32 else 32#32
          let fl' := fl.set v (fv ||| 8#32 ||| fbit)
          let gu' := if (fv &&& fbit) = 0#32 then extSet64List gu 24 (extGet64Val gu 24 + 1#64) else
            gu
          (Eq (h.At hp) ⋆ array (t := i32) h.flags fl' ⋆
            array (t := i32) h.glue_used gu' ⋆ R) m' →
          Q () m'

end LeanQbe.T.Examples.Kissat.Spec.Limits
