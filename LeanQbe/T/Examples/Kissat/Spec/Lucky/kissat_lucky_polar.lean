/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Lucky.Base

/-!
# Specification of `kissat_lucky_polar` (`Spec.Lucky.kissat_lucky_polar`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Lucky

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Spec

/-- Small-footprint `5`-array read-only specification of `kissat_lucky_polar(h)`: Horn / polarity
quick check over `arena` and binary watches returning `0#64`, `1#64`, or `2#64` without modifying
memory. -/
@[expose] def luckyPolarSpec : Spec [i64] [i64] :=
  fun (hp, ()) m Q _ =>
    ∃ (h : FullHdr) (vals : List (BitVec 8)) (fl ar wvec wstk : List (BitVec 32))
      (R : Mem 64 → Prop),
      LuckyPolarOk h vals fl ar wvec wstk ∧
      (LuckyPolarMem hp h vals fl ar wvec wstk ⋆ R) m ∧
      ∀ (r : BitVec 64),
        (r = 0#64 ∨ r = 1#64 ∨ r = 2#64) →
        Q (r, ()) m

theorem luckyPolarSpec_xfree : Spec.XFree luckyPolarSpec := by xfree

end LeanQbe.T.Examples.Kissat.Spec.Lucky
