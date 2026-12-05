/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Collect.Base

/-!
# Specification of `kissat_sparse_sweep_clause` (`Spec.Collect.kissat_sparse_sweep_clause`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Collect

open Std.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense

/-- Small-footprint `20`-array contract for
`kissat_sparse_sweep_clause(h, src, dst, old_sz, at_root)` (`at_root` ignored in v2; sweeps
level-0 fixed/inactive literals, backtracks to level 0 on unit collapse, and folds binary reasons
when `PH_RSN` shrinks to size `2`). -/
@[expose] def sparseSweepClauseSpec : Spec [i64, i64, i64, i32, .bool] [i64] :=
  fun (hp, src, dst, old_sz, _at_root, ()) m Q _ =>
    ∃ (h : FullHdr) (F0 : CNF Nat) (F_cur : List (List Nat)) (vs : ArrVals)
      (R : Mem 64 → Prop),
      DenseHdrBounds h ∧
      ArrLensOk h collectSweepClauseArrs vs ∧
      dst.toNat ≤ src.toNat ∧
      3 ≤ old_sz.toNat ∧
      src.toNat + 3 + old_sz.toNat ≤ h.arena_len.toNat ∧
      h.dense_mode = 0#64 ∧
      (∀ j < old_sz.toNat,
        (vs.arena[src.toNat + 3 + j]?.getD 0#32).toNat < 2 * h.cur_vars.toNat) ∧
      CoreWitnessInv F0 F_cur (h.set_arena_len (BitVec.ofNat 64 dst.toNat)) vs ∧
      (∀ l < 2 * h.cur_vars.toNat,
        WatchSliceLtOk dst.toNat F_cur h.cur_vars.toNat dst.toNat vs.arena vs.watch_stk l
          (watchOff vs.watch_vec l) (watchSize vs.watch_vec l)) ∧
      (0 < h.cur_level.toNat → CollectReasonsMarked h vs) ∧
      (cnfOfClauses F_cur).EntailsClause
        (cnfClause (((vs.arena.drop (src.toNat + 3)).take old_sz.toNat).map BitVec.toNat)) ∧
      (Eq (h.At hp) ⋆ ArrSet h collectSweepClauseArrs vs ⋆ R) m ∧
      ∀ (r : BitVec 64) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
        CollectSweepHdrFrame h h' →
        DenseHdrBounds h' →
        ArrLensOk h' collectSweepClauseArrs vs' →
        (∀ a, a ∉ collectSweepClauseArrs → vs' a = vs a) →
        (∀ i, i < dst.toNat + 3 ∨ dst.toNat + 3 + old_sz.toNat ≤ i →
          vs'.arena[i]? = vs.arena[i]?) →
        CoreWitnessInv F0 F_cur (h'.set_arena_len (BitVec.ofNat 64 dst.toNat)) vs' →
        (∀ l < 2 * h'.cur_vars.toNat,
          WatchSliceLtOk dst.toNat F_cur h'.cur_vars.toNat dst.toNat vs'.arena vs'.watch_stk l
            (watchOff vs'.watch_vec l) (watchSize vs'.watch_vec l)) →
        h'.cur_level.toNat ≤ h.cur_level.toNat →
        (0 < h'.cur_level.toNat →
          h'.cur_level = h.cur_level ∧ vs'.values = vs.values ∧ vs'.level = vs.level ∧
          vs'.trail = vs.trail ∧ vs'.trail_pos = vs.trail_pos ∧
          h'.trail_end = h.trail_end ∧ h'.unflushed = h.unflushed ∧ r ≠ 1#64) →
        (h.cur_level = 0#64 → h.trail_end.toNat ≤ h'.trail_end.toNat) →
        (r = 0xFFFFFFFE#64 ∨ r = 0xFFFFFFFD#64 ∨ r = 1#64 ∨ r = 0xFFFFFFFF#64 ∨
          (3 ≤ r.toNat ∧ r.toNat ≤ old_sz.toNat)) →
        (r = 0xFFFFFFFE#64 → F0.Unsat) →
        (r = 0xFFFFFFFD#64 → h'.oom = 1#64) →
        (r ≠ 0xFFFFFFFD#64 → h'.oom = h.oom) →
        (r = 1#64 →
          h'.cur_level = 0#64 ∧
          (h.cur_level = 0#64 → h.trail_end.toNat < h'.trail_end.toNat)) →
        (3 ≤ r.toNat ∧ r.toNat ≤ old_sz.toNat →
          (∀ j < r.toNat,
            (vs'.arena[dst.toNat + 3 + j]?.getD 0#32).toNat < 2 * h.cur_vars.toNat) ∧
          List.Sublist (((vs'.arena.drop (dst.toNat + 3)).take r.toNat).map BitVec.toNat)
            (((vs.arena.drop (src.toNat + 3)).take old_sz.toNat).map BitVec.toNat) ∧
          (cnfOfClauses F_cur).EntailsClause
            (cnfClause (((vs'.arena.drop (dst.toNat + 3)).take r.toNat).map BitVec.toNat))) →
        (Eq (h'.At hp) ⋆ ArrSet h' collectSweepClauseArrs vs' ⋆ R) m' →
        Q (r, ()) m'

theorem sparseSweepClauseSpec_xfree : Spec.XFree sparseSweepClauseSpec := by xfree

end LeanQbe.T.Examples.Kissat.Spec.Collect
