/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Walk.Base

/-!
# Specification of `kissat_walk_pick_literal` (`Spec.Walk.kissat_walk_pick_literal`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Walk

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense

/-- Small-footprint `7`-array specification of `kissat_walk_pick_literal(h, cl_id, ncl)`:
requires and preserves `WalkTblExpsOk` while selecting a literal for WalkSAT flip. -/
@[expose] def walkPickLiteralSpec : Spec [i64, i32, i64] [i64] :=
  fun (hp, _, _, ()) m Q _ =>
    ∃ (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop),
      WalkHdrBounds h ∧
      ArrLensOk h walkPickArrs vs ∧
      WalkTblExpsOk vs.scratch_buf ∧
      (Eq (h.At hp) ⋆ ArrSet h walkPickArrs vs ⋆ R) m ∧
      ∀ (wk1' wk2' scr' : List (BitVec 32)) (r : BitVec 64) (m' : Mem 64),
        wk1'.length = vs.work_stk1.length →
        wk2'.length = vs.work_stk2.length →
        scr'.length = vs.scratch_buf.length →
        WalkTblExpsOk scr' →
        let vs' := ((vs.set .work_stk1 wk1').set .work_stk2 wk2').set .scratch_buf scr'
        (Eq (h.At hp) ⋆ ArrSet h walkPickArrs vs' ⋆ R) m' →
        Q (r, ()) m'

end LeanQbe.T.Examples.Kissat.Spec.Walk
