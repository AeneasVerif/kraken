/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Backbone.Base

/-!
# Specification of `kissat_count_watches` (`Spec.Backbone.kissat_count_watches`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Backbone

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense

/-- Small-footprint read-only specification of `kissat_count_watches(h, lit)`.
Footprint: `FullHdr` + `watch_vec` + `watch_stk` (`2` arrays). -/
@[expose] def countWatchesSpec : Spec [i64, i32] [i64] :=
  fun (hp, lit, ()) m Q _ =>
    ∃ (h : FullHdr) (wvec wstk : List (BitVec 32)) (R : Mem 64 → Prop),
      OccCountOk wvec wstk lit ∧
      (Eq (h.At hp) ⋆ array (t := i32) h.watch_vec wvec ⋆
        array (t := i32) h.watch_stk wstk ⋆ R) m ∧
      ∀ r : BitVec 64, Q (r, ()) m

theorem countWatchesSpec_xfree : Spec.XFree countWatchesSpec := by xfree

end LeanQbe.T.Examples.Kissat.Spec.Backbone
