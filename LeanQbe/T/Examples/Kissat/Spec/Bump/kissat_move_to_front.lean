/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Bump.Base

/-!
# Specification of `kissat_move_to_front` (`Spec.Bump.kissat_move_to_front`)

`FullMem`-free contract (`0` `Proof.*` imports, `0` theorems, `P-Spec = 0`).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Bump

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Spec

/-- Small-footprint specification of `kissat_move_to_front(h, v)`: owns `FullHdr`, `q_prev`,
`q_next`, `q_stamp`, and read-only `values`, updating the `5` VMTF queue scalars and `q_prev`/
`q_next`/`q_stamp` while preserving their lengths. -/
@[expose] def moveToFrontSpec : Spec [i64, i32] [] :=
  fun (hp, _v, ()) m Q _ =>
    ∃ (h : FullHdr) (qp qn qs : List (BitVec 32)) (vals : List (BitVec 8))
      (R : Mem 64 → Prop),
      MoveToFrontOk h qp qn qs vals ∧
      (Eq (h.At hp) ⋆ array (t := i32) h.q_prev qp ⋆ array (t := i32) h.q_next qn ⋆
        array (t := i32) h.q_stamp qs ⋆ array (t := i8) h.values vals ⋆ R) m ∧
      ∀ (qp' qn' qs' : List (BitVec 32)) (qf' ql' qcs' qsi' qss' : BitVec 64) (m' : Mem 64),
        qp'.length = qp.length → qn'.length = qn.length → qs'.length = qs.length →
        (Eq ((queueHdrSet h qf' ql' qcs' qsi' qss').At hp) ⋆
          array (t := i32) h.q_prev qp' ⋆ array (t := i32) h.q_next qn' ⋆
          array (t := i32) h.q_stamp qs' ⋆ array (t := i8) h.values vals ⋆ R) m' →
        Q () m'

end LeanQbe.T.Examples.Kissat.Spec.Bump
