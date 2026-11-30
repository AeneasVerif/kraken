/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Bump.Base

/-!
# Specification of `kissat_reassign_queue_stamps` (`Spec.Bump.kissat_reassign_queue_stamps`)

`FullMem`-free contract (`0` `Proof.*` imports, `0` theorems, `P-Spec = 0`).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Bump

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Spec

/-- Small-footprint specification of `kissat_reassign_queue_stamps(h)`: owns `FullHdr`, read-only
`q_next`, and `q_stamp`, updating `h.q_cur_stamp`, `h.q_search_stamp`, and `q_stamp` while
preserving `q_stamp.length`. -/
@[expose] def reassignQueueStampsSpec : Spec [i64] [] :=
  fun (hp, ()) m Q _ =>
    ∃ (h : FullHdr) (qn qs : List (BitVec 32)) (R : Mem 64 → Prop),
      QueueReassignOk h qn qs ∧
      (Eq (h.At hp) ⋆ array (t := i32) h.q_next qn ⋆ array (t := i32) h.q_stamp qs ⋆ R) m ∧
      ∀ (qcs' qss' : BitVec 64) (qs' : List (BitVec 32)) (m' : Mem 64),
        qs'.length = qs.length →
        (Eq (((h.set_q_cur_stamp qcs').set_q_search_stamp qss').At hp) ⋆
          array (t := i32) h.q_next qn ⋆ array (t := i32) h.q_stamp qs' ⋆ R) m' →
        Q () m'

end LeanQbe.T.Examples.Kissat.Spec.Bump
