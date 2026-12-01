/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Limits.Base

/-!
# Specification of `kissat_ext_set64` (`Spec.Limits.kissat_ext_set64`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Limits

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Spec

/-- Small-footprint contract for `kissat_ext_set64(h, idx, val)`: owns `FullHdr` and the
`64`-word `u32` `glue_used` table, updating `gu` to `extSet64List gu idx.toNat val` when
`idx.toNat < 63` without modifying `h`. -/
@[expose] def extSet64Spec : Spec [i64, i64, i64] [] :=
  fun (hp, idx, val, ()) m Q _ =>
    ∃ (h : FullHdr) (gu : List (BitVec 32)) (R : Mem 64 → Prop),
      gu.length = 64 ∧ (Eq (h.At hp) ⋆ array (t := i32) h.glue_used gu ⋆ R) m ∧
      ∀ m',
        let gu' := if idx.toNat < 63 then extSet64List gu idx.toNat val else gu
        (Eq (h.At hp) ⋆ array (t := i32) h.glue_used gu' ⋆ R) m' → Q () m'

end LeanQbe.T.Examples.Kissat.Spec.Limits
