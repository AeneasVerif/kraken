/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Backbone.Base

/-!
# `kissat_schedule_backbone_candidates` (`Spec.Backbone.kissat_schedule_backbone_candidates`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Backbone

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Spec

/-- Small-footprint `3`-array contract for `kissat_schedule_backbone_candidates(h)`: populates
`work_stk1[0 ..< cand_n)` with active unassigned candidate literals prioritized by `FL_BONE0`/`1`,
preserving `flags`, `values`, `work_stk1.length`, and header `h`. -/
@[expose] def scheduleBackboneCandidatesSpec : Spec [i64] [i64] :=
  fun (hp, ()) m Q _ =>
    ∃ (h : FullHdr) (fl : List (BitVec 32)) (vals : List (BitVec 8))
      (ws1 : List (BitVec 32)) (R : Mem 64 → Prop),
      BbSchedOk h fl vals ws1 ∧
      (Eq (h.At hp) ⋆ array (t := i32) h.flags fl ⋆ array (t := i8) h.values vals ⋆
        array (t := i32) h.work_stk1 ws1 ⋆ R) m ∧
      ∀ (cand_n : BitVec 64) (ws1' : List (BitVec 32)) (m' : Mem 64),
        cand_n.toNat ≤ 2 * h.cur_vars.toNat →
        ws1'.length = ws1.length →
        (∀ i < cand_n.toNat, (ws1'[i]?.getD 0#32).toNat < 2 * h.cur_vars.toNat) →
        (Eq (h.At hp) ⋆ array (t := i32) h.flags fl ⋆ array (t := i8) h.values vals ⋆
          array (t := i32) h.work_stk1 ws1' ⋆ R) m' →
        Q (cand_n, ()) m'

end LeanQbe.T.Examples.Kissat.Spec.Backbone
