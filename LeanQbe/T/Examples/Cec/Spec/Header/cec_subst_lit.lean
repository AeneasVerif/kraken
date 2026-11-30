/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cec.Spec.Header.Base

/-!
# Specification of `cec_subst_lit` (`Spec.Header.cec_subst_lit`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cec.Spec.Header

open LeanQbe.T
open LeanQbe.T.Examples.Cec.Spec

/-- Pure literal polarity substitution contract for `cec_subst_lit(subst, l)`. -/
@[expose] public def cecSubstLitSpec : Spec [i64, i32] [i32] :=
  fun (subPtr, l, ()) m Q _ =>
    ∃ (sub : List (BitVec 32)) (w : BitVec 32) (R : Mem 64 → Prop),
      (l >>> 1).toNat < sub.length ∧
      sub[(l >>> 1).toNat]? = some w ∧
      (array (t := i32) subPtr sub ⋆ R) m ∧
      Q (w ^^^ (l &&& 1#32), ()) m

end LeanQbe.T.Examples.Cec.Spec.Header
