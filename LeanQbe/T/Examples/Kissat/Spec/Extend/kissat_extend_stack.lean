/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Extend.Base

/-!
# Specification of `kissat_extend_stack` (`Spec.Extend.kissat_extend_stack`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Extend

open LeanQbe.T
open Std.ExtHashMap
open LeanQbe.T.Examples.Kissat.Spec

/-- Small-footprint specification of `kissat_extend_stack(h)`.
Owns `FullHdr`, `values`, `flags`, and `extend_stk`; preserves `FullHdr`, `flags`, and
`extend_stk`, updating only `values` with unchanged length. -/
@[expose] def extendStackSpec : Spec [i64] [] :=
  fun (hp, ()) m Q _ =>
    ∃ (h : FullHdr) (vals : List (BitVec 8)) (fl ext : List (BitVec 32))
      (R : Mem 64 → Prop),
      ExtendStackOk h vals fl ext ∧
      (Eq (h.At hp) ⋆ array (t := i8) h.values vals ⋆
        array (t := i32) h.flags fl ⋆ array (t := i32) h.extend_stk ext ⋆ R) m ∧
      ∀ (vals' : List (BitVec 8)) (m' : Mem 64),
        vals'.length = vals.length →
        (Eq (h.At hp) ⋆ array (t := i8) h.values vals' ⋆
          array (t := i32) h.flags fl ⋆ array (t := i32) h.extend_stk ext ⋆ R) m' →
        Q () m'

theorem extendStackSpec_xfree : Spec.XFree extendStackSpec := by xfree

end LeanQbe.T.Examples.Kissat.Spec.Extend
