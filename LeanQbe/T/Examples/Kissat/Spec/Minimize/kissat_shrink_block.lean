/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Minimize.Base

/-!
# Specification of `kissat_shrink_block` (`Spec.Minimize.kissat_shrink_block`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Minimize

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Spec
open Std.ExtHashMap

/-- Small-footprint specification of `kissat_shrink_block(h, beg, end_b, blvl, max_tr)`:
block-level UIP shrinking of `tmp[beg ..< end_b)` at decision level `blvl`. -/
@[expose] def kissatShrinkBlockSpec : Spec [i64, i64, i64, i32, i64] [.bool] :=
  fun (hp, beg, end_b, blvl, max_tr, ()) m Q _ =>
    ∃ (F_cur : List (List Nat)) (h : FullHdr) (keepLen : Nat)
      (vals mrk : List (BitVec 8))
      (tmp mclr lvl rsns sstk ws2 wsort ar trl tpos : List (BitVec 32))
      (R : Mem 64 → Prop),
      ShrinkBlkPre F_cur h keepLen beg end_b max_tr blvl
        vals mrk tmp mclr lvl rsns sstk ws2 wsort ar trl tpos ∧
      (Eq (h.At hp) ⋆ array (t := i32) h.tmp_lits tmp ⋆ array (t := i8) h.mark mrk ⋆
       array (t := i32) h.level lvl ⋆ array (t := i32) h.reason rsns ⋆
       array (t := i32) h.trail trl ⋆ array (t := i32) h.shrink_stk sstk ⋆
       array (t := i32) h.work_stk2 ws2 ⋆ array (t := i32) h.arena ar ⋆
       array (t := i32) h.wsort wsort ⋆ array (t := i32) h.min_clr mclr ⋆ R) m ∧
      ∀ (ok : Bool) (mrk' : List (BitVec 8))
        (tmp' mclr' sstk' wsort' : List (BitVec 32))
        (mcl' mcf' ticks' : BitVec 64) (m' : Mem 64),
        let h' := minDfsHdrUpd h mcl' mcf' ticks'
        ShrinkBlkPost F_cur h keepLen beg end_b blvl ok
          vals mrk mrk' tmp tmp' mclr mclr' lvl rsns sstk sstk' wsort wsort' ar trl mcl' mcf' →
        (Eq (h'.At hp) ⋆ array (t := i32) h.tmp_lits tmp' ⋆ array (t := i8) h.mark mrk' ⋆
         array (t := i32) h.level lvl ⋆ array (t := i32) h.reason rsns ⋆
         array (t := i32) h.trail trl ⋆ array (t := i32) h.shrink_stk sstk' ⋆
         array (t := i32) h.work_stk2 ws2 ⋆ array (t := i32) h.arena ar ⋆
         array (t := i32) h.wsort wsort' ⋆ array (t := i32) h.min_clr mclr' ⋆ R) m' →
        Q (ok, ()) m'

theorem kissatShrinkBlockSpec_xfree : Spec.XFree kissatShrinkBlockSpec := by xfree

end LeanQbe.T.Examples.Kissat.Spec.Minimize
