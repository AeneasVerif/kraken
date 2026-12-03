/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Collect.Base

/-!
# Specification of `kissat_collect_lit_rank` (`Spec.Collect.kissat_collect_lit_rank`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Collect

open LeanQbe.T
open Std.ExtHashMap

/-- Small-footprint `2`-array specification of `kissat_collect_lit_rank(vals, lvl, l)`. -/
@[expose] def collectLitRankSpec : Spec [i64, i64, i32] [i64] :=
  fun (vals_ptr, lvl_ptr, l, ()) m Q _ =>
    ∃ (vals : List (BitVec 8)) (lvl : List (BitVec 32)) (R : Mem 64 → Prop),
      l.toNat < vals.length ∧ l.toNat / 2 < lvl.length ∧
      (array (t := i8) vals_ptr vals ⋆ array (t := i32) lvl_ptr lvl ⋆ R) m ∧
      ∀ r : BitVec 64, Q (r, ()) m

end LeanQbe.T.Examples.Kissat.Spec.Collect
