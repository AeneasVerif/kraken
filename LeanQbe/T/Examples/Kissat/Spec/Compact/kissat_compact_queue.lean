/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Compact.Base

/-!
# Specification of `kissat_compact_queue` (`Spec.Compact.kissat_compact_queue`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Compact

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Spec

/-- Small-footprint `5`-array specification of `kissat_compact_queue(h, ncv)`:
sorts active variables in `[0 ..< ncv)` by `q_stamp` using `wsort`, rebuilds VMTF doubly-linked
links (`q_prev`, `q_next`, `q_stamp`), and updates only the `5` VMTF queue words via
`compactQueueUpdHdr` (`flags` is read-only). -/
@[expose] def compactQueueSpec : Spec [i64, i64] [] :=
  fun (hp, ncv, ()) m Q _ =>
    ∃ (h : FullHdr) (qs qp qn ws fl : List (BitVec 32)) (R : Mem 64 → Prop),
      CompactQueueOk ncv qs qp qn ws fl ∧
      (Eq (h.At hp) ⋆ array (t := i32) h.q_stamp qs ⋆ array (t := i32) h.q_prev qp ⋆
        array (t := i32) h.q_next qn ⋆ array (t := i32) h.wsort ws ⋆
        array (t := i32) h.flags fl ⋆ R) m ∧
      ∀ (qf' ql' qsi' qss' qcs' : BitVec 64) (qs' qp' qn' ws' : List (BitVec 32)) (m' : Mem 64),
        let h' := compactQueueUpdHdr h qf' ql' qsi' qss' qcs'
        qs'.length = qs.length → qp'.length = qp.length →
        qn'.length = qn.length → ws'.length = ws.length →
        (Eq (h'.At hp) ⋆ array (t := i32) h.q_stamp qs' ⋆ array (t := i32) h.q_prev qp' ⋆
          array (t := i32) h.q_next qn' ⋆ array (t := i32) h.wsort ws' ⋆
          array (t := i32) h.flags fl ⋆ R) m' →
        Q () m'

theorem compactQueueSpec_xfree : Spec.XFree compactQueueSpec := by xfree

end LeanQbe.T.Examples.Kissat.Spec.Compact
