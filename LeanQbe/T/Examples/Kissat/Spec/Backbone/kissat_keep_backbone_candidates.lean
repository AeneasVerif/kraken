/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Backbone.Base

/-!
# `kissat_keep_backbone_candidates` (`Spec.Backbone.kissat_keep_backbone_candidates`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Backbone

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Spec

/-- Small-footprint `2`-array contract for `kissat_keep_backbone_candidates(h, cand_n)`: marks
remaining active candidate literals in `flags` when none remain prioritized, preserving
`flags.length`, `work_stk1`, and header `h`. -/
@[expose] def keepBackboneCandidatesSpec : Spec [i64, i64] [] :=
  fun (hp, cand_n, ()) m Q _ =>
    ∃ (h : FullHdr) (fl ws1 : List (BitVec 32)) (R : Mem 64 → Prop),
      BbKeepOk cand_n.toNat fl ws1 ∧
      (Eq (h.At hp) ⋆ array (t := i32) h.flags fl ⋆
        array (t := i32) h.work_stk1 ws1 ⋆ R) m ∧
      ∀ (fl' : List (BitVec 32)) (m' : Mem 64),
        fl'.length = fl.length →
        (Eq (h.At hp) ⋆ array (t := i32) h.flags fl' ⋆
          array (t := i32) h.work_stk1 ws1 ⋆ R) m' →
        Q () m'

end LeanQbe.T.Examples.Kissat.Spec.Backbone
