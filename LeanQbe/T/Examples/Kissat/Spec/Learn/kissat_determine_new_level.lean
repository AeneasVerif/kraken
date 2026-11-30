/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Learn.Base

/-!
# Specification of `kissat_determine_new_level` (`Spec.Learn.kissat_determine_new_level`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Learn

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Spec

/-- Small-footprint read-only specification of `kissat_determine_new_level(h, jump)`:
header-only (`0` arrays), returning `detNewLevel h.cur_level h.chrono_levels jump`. -/
@[expose] def detNewLevelSpec : Spec [i64, i64] [i64] :=
  fun (hp, jump, ()) m Q _ =>
    ∃ (h : FullHdr) (R : Mem 64 → Prop),
      (Eq (h.At hp) ⋆ R) m ∧
      Q (detNewLevel h.cur_level h.chrono_levels jump, ()) m

theorem detNewLevelSpec_xfree : Spec.XFree detNewLevelSpec := by xfree

end LeanQbe.T.Examples.Kissat.Spec.Learn
