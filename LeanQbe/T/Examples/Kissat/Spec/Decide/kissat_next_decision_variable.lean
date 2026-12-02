/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Decide.Base

/-!
# Specification of `kissat_next_decision_variable` (`Spec.Decide.kissat_next_decision_variable`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Decide

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Spec

/-- Small-footprint contract for `kissat_next_decision_variable(h)`: owns `FullHdr` and the `7`
arrays `nextDecVarArrs`, updating only `heap_len`/`q_search_idx`/`q_search_stamp` and
`heap`/`pos` (preserving lengths), and returns `-1` or an unassigned variable index
`< h.cur_vars`. -/
@[expose] def nextDecVarSpec : Spec [i64] [i64] :=
  fun (hp, ()) m Q _ =>
    ∃ (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop),
      NextDecVarOk h vs ∧
      (Eq (h.At hp) ⋆ ArrSet h nextDecVarArrs vs ⋆ R) m ∧
      ∀ (hl' qsi' qss' : BitVec 64) (hp' ps' : List (BitVec 32)) (r : BitVec 64) (m' : Mem 64),
        hp'.length = vs.heap.length → ps'.length = vs.pos.length →
        (r = 0xFFFFFFFFFFFFFFFF#64 ∨
          (r.toNat < h.cur_vars.toNat ∧ vs.values[2 * r.toNat]?.getD 0#8 = 0#8)) →
        let h' := nextDecVarHdr h hl' qsi' qss'
        let vs' := { vs with heap := hp', pos := ps' }
        (Eq (h'.At hp) ⋆ ArrSet h' nextDecVarArrs vs' ⋆ R) m' →
        Q (r, ()) m'

end LeanQbe.T.Examples.Kissat.Spec.Decide
