/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Decide.Base

/-!
# Specification of `kissat_decide_core` (`Spec.Decide.kissat_decide_core`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Decide

open Std.Internal.Sat
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense

/-- Small-footprint contract for `kissat_decide_core(h)`: owns `FullHdr` and the `16` arrays in
`decideArrs`, preserves `CoreWitnessInv` and `DecideFrameDecOk`, and either returns `0#64`
(no unassigned active variable) or makes one branching decision (`1#64`, advancing `cur_level` and
`trail_end` by `1`). -/
@[expose] def decideCoreSpec : Spec [i64] [i64] :=
  fun (hp, ()) m Q _ =>
    ∃ (F0 : CNF Nat) (F_cur : List (List Nat)) (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop),
      DenseHdrBounds h ∧ ArrLensOk h decideArrs vs ∧
      CoreWitnessInv F0 F_cur h vs ∧ DecideFrameDecOk h vs.frame_dec ∧
      (Eq (h.At hp) ⋆ ArrSet h decideArrs vs ⋆ R) m ∧
      ∀ (r : BitVec 64) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
        DecidePost F0 F_cur h h' vs vs' r →
        (Eq (h'.At hp) ⋆ ArrSet h' decideArrs vs' ⋆ R) m' →
        Q (r, ()) m'

end LeanQbe.T.Examples.Kissat.Spec.Decide
