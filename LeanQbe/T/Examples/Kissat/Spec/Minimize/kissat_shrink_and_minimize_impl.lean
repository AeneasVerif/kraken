/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Minimize.Base

/-!
# Specification of `kissat_shrink_and_minimize_impl`
(`Spec.Minimize.kissat_shrink_and_minimize_impl`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Minimize

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Spec
open Std.ExtHashMap

/-- Small-footprint specification of `kissat_shrink_and_minimize_impl(h)`: top-level clause
minimization and block shrinking of `tmp[0 ..< tmp_len)`. -/
@[expose] def kissatShrinkAndMinimizeImplSpec : Spec [i64] [i64] :=
  fun (hp, ()) m Q _ =>
    ∃ (F_cur : List (List Nat)) (h : FullHdr) (vals mrk : List (BitVec 8))
      (tmp mclr lvl rsns sstk ws2 wsort ar trl tpos ws1 : List (BitVec 32))
      (R : Mem 64 → Prop),
      MinShrinkPre F_cur h vals mrk tmp mclr lvl rsns sstk ws2 wsort ar trl tpos ws1 ∧
      (Eq (h.At hp) ⋆ array (t := i32) h.tmp_lits tmp ⋆ array (t := i8) h.mark mrk ⋆
       array (t := i32) h.level lvl ⋆ array (t := i32) h.reason rsns ⋆
       array (t := i32) h.trail trl ⋆ array (t := i32) h.trail_pos tpos ⋆
       array (t := i32) h.shrink_stk sstk ⋆ array (t := i32) h.work_stk2 ws2 ⋆
       array (t := i32) h.wsort wsort ⋆ array (t := i32) h.min_clr mclr ⋆
       array (t := i32) h.arena ar ⋆ array (t := i32) h.work_stk1 ws1 ⋆ R) m ∧
      ∀ (preGlue : BitVec 64) (mrk' : List (BitVec 8))
        (tmp' mclr' sstk' ws2' wsort' ws1' : List (BitVec 32))
        (tl' mcl' mcf' conf' llits' mrem' ticks' resSz' : BitVec 64) (m' : Mem 64),
        let h' := minShrinkHdrUpd h tl' mcl' mcf' conf' llits' mrem' ticks' resSz'
        MinShrinkPost F_cur h vals mrk mrk' tmp tmp' mclr mclr' lvl sstk sstk' ws2 ws2'
          wsort wsort' ws1 ws1' tl' mcl' →
        (Eq (h'.At hp) ⋆ array (t := i32) h.tmp_lits tmp' ⋆ array (t := i8) h.mark mrk' ⋆
         array (t := i32) h.level lvl ⋆ array (t := i32) h.reason rsns ⋆
         array (t := i32) h.trail trl ⋆ array (t := i32) h.trail_pos tpos ⋆
         array (t := i32) h.shrink_stk sstk' ⋆ array (t := i32) h.work_stk2 ws2' ⋆
         array (t := i32) h.wsort wsort' ⋆ array (t := i32) h.min_clr mclr' ⋆
         array (t := i32) h.arena ar ⋆ array (t := i32) h.work_stk1 ws1' ⋆ R) m' →
        Q (preGlue, ()) m'

theorem kissatShrinkAndMinimizeImplSpec_xfree :
    Spec.XFree kissatShrinkAndMinimizeImplSpec := by xfree

end LeanQbe.T.Examples.Kissat.Spec.Minimize
