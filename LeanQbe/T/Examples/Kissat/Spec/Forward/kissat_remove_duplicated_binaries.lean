/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Forward.Base

/-!
# Specification of `kissat_remove_duplicated_binaries`
(`Spec.Forward.kissat_remove_duplicated_binaries`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Forward

open Std.Internal.Sat
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense

/-- Small-footprint `ArrSet` (`17` arrays) specification of
`kissat_remove_duplicated_binaries(h)`: deduplicates binary watches in dense mode, returning
`false` only on level-0 unsatisfiability (`F0.Unsat`), while framing `arena`, `mark`,
`last_learned`, and `tarjan_mark`. -/
@[expose] def removeDuplicatedBinariesSpec : Spec [i64] [.bool] :=
  fun (hp, ()) m Q _ =>
    ∃ (h : FullHdr) (F0 : CNF Nat) (F_cur : List (List Nat)) (vs : ArrVals) (R : Mem 64 → Prop),
      DenseHdrBounds h ∧ ArrLensOk h dedupBinsArrs vs ∧
      CoreWitnessInv F0 F_cur h vs ∧
      LitMarksClear h.max_vars.toNat vs.lit_mark ∧
      h.cur_level = 0#64 ∧ h.dense_mode ≠ 0#64 ∧
      (Eq (h.At hp) ⋆ ArrSet h dedupBinsArrs vs ⋆ R) m ∧
      ∀ (ok : Bool) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
        ForwardDenseFrame h h' → h'.wlen = h.wlen → vs'.arena = vs.arena →
        DenseHdrBounds h' → ArrLensOk h' dedupBinsArrs vs' →
        CoreWitnessInv F0 F_cur h' vs' →
        LitMarksClear h'.max_vars.toNat vs'.lit_mark →
        (ok = false → F0.Unsat) →
        (Eq (h'.At hp) ⋆ ArrSet h' dedupBinsArrs vs' ⋆ R) m' →
        Q (ok, ()) m'

theorem removeDuplicatedBinariesSpec_xfree : Spec.XFree removeDuplicatedBinariesSpec := by xfree

end LeanQbe.T.Examples.Kissat.Spec.Forward
