/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Substitute.Base

/-!
# Specification of `kissat_determine_representatives`
(`Spec.Substitute.kissat_determine_representatives`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Spec.Substitute

open Std.Internal.Sat
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense

/-- Exact `10`-array (`tarjanSccArrs`) specification of `kissat_determine_representatives(h)`:
runs iterative Tarjan SCC over the binary implication graph encoded in `watch_vec`/`watch_stk`,
populates `repr` with sound equivalence representatives (`ReprEquiv`) when `inconsistent = 0`,
collects entailed failed/contradiction units in `shrink_stk[0 ..< r)` (`UnitsSoundInv`), and clears
`tarjan_mark` and `tarjan_reach` on `[0 ..< 2 * cur_vars)`. -/
@[expose] public def tarjanSccSpec : Spec [i64] [i64] :=
  fun (hp, ()) m Q _ =>
    ∃ (F_cur : List (List Nat)) (h : FullHdr) (ar : List (BitVec 32)) (vs : ArrVals)
      (R : Mem 64 → Prop),
      DenseHdrBounds h ∧ ArrLensOk h tarjanSccArrs vs ∧
      WatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat
        ar vs.watch_vec vs.watch_stk ∧
      (h.inconsistent ≠ 0#64 → (cnfOfClauses F_cur).Unsat) ∧
      (SubstMem hp h tarjanSccArrs vs ⋆ R) m ∧
      ∀ (r tc' inc' rsz' asz' : BitVec 64)
        (repr' tmk' trc' ws1' ws2' wsort' sstk' : List (BitVec 32)) (m' : Mem 64),
        let h' := (((h.set_tmp_cnt tc').set_inconsistent inc').set_res_sz rsz').set_ant_sz asz'
        let vs' :=
          { vs with
            repr := repr', tarjan_mark := tmk', tarjan_reach := trc'
            work_stk1 := ws1', work_stk2 := ws2', wsort := wsort', shrink_stk := sstk' }
        ArrLensOk h' tarjanSccArrs vs' →
        r = rsz' → r.toNat ≤ h.max_vars.toNat →
        (inc' ≠ 0#64 → (cnfOfClauses F_cur).Unsat) →
        UnitsSoundInv F_cur h.cur_vars.toNat sstk' r.toNat →
        (inc' = 0#64 → ReprEquiv F_cur h.cur_vars.toNat repr') →
        (∀ l < 2 * h.cur_vars.toNat,
          tmk'[l]?.getD 0#32 = 0#32 ∧ trc'[l]?.getD 0#32 = 0#32) →
        (SubstMem hp h' tarjanSccArrs vs' ⋆ R) m' →
        Q (r, ()) m'

end LeanQbe.T.Examples.Kissat.Spec.Substitute
