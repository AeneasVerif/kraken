/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Minimize.Base

/-!
# Specification of `kissat_minimize_literal` (`Spec.Minimize.kissat_minimize_literal`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Minimize

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Spec
open Std.ExtHashMap

/-- Small-footprint specification of `kissat_minimize_literal(h, root_lit, minimizing, lit_in_clause)`:
iterative DFS minimization check for `root_lit`. -/
@[expose] def kissatMinimizeLiteralSpec : Spec [i64, i32, .bool, .bool] [.bool] :=
  fun (hp, root_lit, _, _, ()) m Q _ =>
    ∃ (F_cur : List (List Nat)) (h : FullHdr) (vals mrk : List (BitVec 8))
      (mclr lvl rsns ws2 wsort ar trl : List (BitVec 32)) (keepSet : List Nat)
      (R : Mem 64 → Prop),
      MinLitDfsPre F_cur h root_lit vals mrk mclr lvl rsns ws2 wsort ar trl keepSet ∧
      0 < (lvl[root_lit.toNat / 2]?.getD 0#32).toNat ∧
      (Eq (h.At hp) ⋆ array (t := i32) h.reason rsns ⋆ array (t := i8) h.mark mrk ⋆
       array (t := i32) h.level lvl ⋆ array (t := i32) h.arena ar ⋆
       array (t := i32) h.wsort wsort ⋆ array (t := i32) h.work_stk2 ws2 ⋆
       array (t := i32) h.min_clr mclr ⋆ R) m ∧
      ∀ (ok : Bool) (mrk' : List (BitVec 8)) (mclr' wsort' : List (BitVec 32))
        (mcl' mcf' ticks' : BitVec 64) (m' : Mem 64),
        let h' := minDfsHdrUpd h mcl' mcf' ticks'
        MinMarkPost h vals mrk mrk' mclr mclr' wsort wsort' trl lvl rsns ar mcl' mcf' keepSet →
        (ok = true →
          (∀ keep', (∀ l ∈ keepSet, l = root_lit.toNat ∨ l ∈ keep') →
            MinMarkInv h.cur_vars.toNat h.cur_level.toNat h.trail_end.toNat h.arena_len.toNat
              mcl'.toNat mcf' vals mrk' mclr' trl lvl rsns ar keep') ∧
          MinMarkInv h.cur_vars.toNat h.cur_level.toNat h.trail_end.toNat h.arena_len.toNat
            (minMarkHdr h' mrk' (root_lit.toNat / 2) 2#8).min_clr_len.toNat
            (minMarkHdr h' mrk' (root_lit.toNat / 2) 2#8).min_clr_full
            vals (minMarkMrk h' mrk' (root_lit.toNat / 2) 2#8)
            (minMarkMclr h' mrk' mclr' (root_lit.toNat / 2) 2#8) trl lvl rsns ar keepSet) →
        (Eq (h'.At hp) ⋆ array (t := i32) h.reason rsns ⋆ array (t := i8) h.mark mrk' ⋆
         array (t := i32) h.level lvl ⋆ array (t := i32) h.arena ar ⋆
         array (t := i32) h.wsort wsort' ⋆ array (t := i32) h.work_stk2 ws2 ⋆
         array (t := i32) h.min_clr mclr' ⋆ R) m' →
        Q (ok, ()) m'

theorem kissatMinimizeLiteralSpec_xfree : Spec.XFree kissatMinimizeLiteralSpec := by xfree

end LeanQbe.T.Examples.Kissat.Spec.Minimize
