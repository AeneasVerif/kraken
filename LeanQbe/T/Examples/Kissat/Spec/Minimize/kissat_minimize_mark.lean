/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Minimize.Base

/-!
# Specification of `kissat_minimize_mark` (`Spec.Minimize.kissat_minimize_mark`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Minimize

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Spec
open Std.ExtHashMap

/-- Small-footprint specification of `kissat_minimize_mark(h, v, tag)`: marks variable `v` with
`tag` in `mark` and records newly marked variables in `min_clr` (or sets `min_clr_full := 1`). -/
@[expose] def kissatMinimizeMarkSpec : Spec [i64, i32, i8] [] :=
  fun (hp, v, tag, ()) m Q _ =>
    ∃ (h : FullHdr) (mrk : List (BitVec 8)) (mclr : List (BitVec 32)) (R : Mem 64 → Prop),
      h.cur_vars.toNat < 2 ^ 32 ∧ h.cur_vars.toNat ≤ mrk.length ∧
      h.cur_vars.toNat ≤ mclr.length ∧
      (Eq (h.At hp) ⋆ array (t := i8) h.mark mrk ⋆ array (t := i32) h.min_clr mclr ⋆ R) m ∧
      ∀ m',
        (Eq ((minMarkHdr h mrk v.toNat tag).At hp) ⋆
         array (t := i8) h.mark (minMarkMrk h mrk v.toNat tag) ⋆
         array (t := i32) h.min_clr (minMarkMclr h mrk mclr v.toNat tag) ⋆ R) m' →
        Q () m'

theorem kissatMinimizeMarkSpec_xfree : Spec.XFree kissatMinimizeMarkSpec := by xfree

end LeanQbe.T.Examples.Kissat.Spec.Minimize
