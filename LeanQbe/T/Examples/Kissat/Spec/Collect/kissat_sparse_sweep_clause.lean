/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Collect.Base
public import LeanQbe.T.Examples.Kissat.Spec.Backtrack.Base

/-!
# Specification of `kissat_sparse_sweep_clause` (`Spec.Collect.kissat_sparse_sweep_clause`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Collect

open Std.Internal.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Backtrack

/-- Sweep-compatible core trail/value/level, compacted-arena prefix `[0 ..< dst)`, and
watch-slice `< dst` invariant (omits unswept arena reasons `>= src` while sweeping). -/
structure SweepClauseCoreInv (F0 : CNF Nat) (F_cur : List (List Nat)) (dst : Nat)
    (h : FullHdr) (vs : ArrVals) : Prop where
  ext_sound : ExtUnsatSound F0 h.cur_vars.toNat F_cur
  inconsistent_sound : h.inconsistent ≠ 0#64 → (cnfOfClauses F_cur).Unsat
  trail_inv : BacktrackTrailInv h vs.values vs.level vs.trail vs.trail_pos vs.frame_trail
  cur_level_le : h.cur_level.toNat ≤ h.trail_end.toNat
  dec_earliest : ∀ i j, i < h.trail_end.toNat → j < h.trail_end.toNat →
    (vs.level[(vs.trail[i]?.getD 0#32).toNat / 2]?.getD 0#32).toNat =
    (vs.level[(vs.trail[j]?.getD 0#32).toNat / 2]?.getD 0#32).toNat →
    (0 < (vs.level[(vs.trail[j]?.getD 0#32).toNat / 2]?.getD 0#32).toNat ∧
      vs.reason[(vs.trail[j]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32) →
    j ≤ i
  levels_inhabited : ∀ L, 1 ≤ L → L ≤ h.cur_level.toNat →
    ∃ i < h.trail_end.toNat, (vs.level[(vs.trail[i]?.getD 0#32).toNat / 2]?.getD 0#32).toNat = L
  vals_level0_sound : ∀ l < 2 * h.cur_vars.toNat,
    vs.values[l]?.getD 0#8 = 1#8 → (vs.level[l / 2]?.getD 0#32).toNat = 0 →
    (cnfOfClauses F_cur).EntailsClause (cnfClause [l])
  vals_level0_rsn_none : ∀ l < 2 * h.cur_vars.toNat,
    vs.values[l]?.getD 0#8 = 1#8 → (vs.level[l / 2]?.getD 0#32).toNat = 0 →
    vs.reason[l / 2]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32
  arena : ArenaClausesInv F_cur h.cur_vars.toNat dst vs.arena
  srch_ok : Arena.arenaLargeSrchOk (arenaClauseRefs vs.arena dst) vs.arena
  watch_layout : WatchStackLayout h.cur_vars.toNat h.wlen.toNat vs.watch_vec vs.watch_stk
  watch_slices : ∀ l < 2 * h.cur_vars.toNat,
    WatchSliceLtOk dst F_cur h.cur_vars.toNat dst vs.arena vs.watch_stk l
      (watchOff vs.watch_vec l) (watchSize vs.watch_vec l)

/-- Small-footprint `20`-array contract for
`kissat_sparse_sweep_clause(h, src, dst, old_sz, at_root)` (`at_root` ignored in v2; sweeps
level-0 fixed/inactive literals, backtracks to level 0 on empty/unit collapse or OOM, and folds
binary reasons when `PH_RSN` shrinks to size `2`). -/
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
      SweepClauseCoreInv F0 F_cur dst.toNat h vs ∧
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
        SweepClauseCoreInv F0 F_cur dst.toNat h' vs' →
        h'.cur_level.toNat ≤ h.cur_level.toNat →
        (0 < h'.cur_level.toNat →
          h'.cur_level = h.cur_level ∧ vs'.values = vs.values ∧ vs'.level = vs.level ∧
          vs'.trail = vs.trail ∧ vs'.trail_pos = vs.trail_pos ∧
          vs'.frame_trail = vs.frame_trail ∧ h'.trail_end = h.trail_end ∧
          h'.unflushed = h.unflushed ∧ r ≠ 1#64 ∧ r ≠ 0xFFFFFFFE#64 ∧ r ≠ 0xFFFFFFFD#64 ∧
          (r = 0xFFFFFFFF#64 →
            (vs'.reason = vs.reason ∧
              ((vs.arena[src.toNat]?.getD 0#32 &&& 0x00200000#32) = 0#32 ∨
                ∃ j < old_sz.toNat,
                  let lit := vs.arena[src.toNat + 3 + j]?.getD 0#32
                  lit.toNat / 2 < h.cur_vars.toNat ∧
                  (vs.level[lit.toNat / 2]?.getD 0#32).toNat = 0 ∧
                  vs.values[lit.toNat]?.getD 0#8 = 1#8)) ∨
            (let l0 := vs'.arena[dst.toNat + 3]?.getD 0#32
             let l1 := vs'.arena[dst.toNat + 4]?.getD 0#32
             let lits0 := ((vs.arena.drop (src.toNat + 3)).take old_sz.toNat).map BitVec.toNat
             l0.toNat < 2 * h.cur_vars.toNat ∧ l1.toNat < 2 * h.cur_vars.toNat ∧
             List.Sublist [l0.toNat, l1.toNat] lits0 ∧
             l0.toNat ∈ lits0 ∧ l1.toNat ∈ lits0 ∧
             (∀ l ∈ lits0, l = l0.toNat ∨ l = l1.toNat ∨
               (l < 2 * h.cur_vars.toNat ∧ (vs.level[l / 2]?.getD 0#32).toNat = 0 ∧
                 vs.values[l]?.getD 0#8 = 0xFF#8)) ∧
             (cnfOfClauses F_cur).EntailsClause (cnfClause [l0.toNat, l1.toNat]) ∧
             vs'.reason =
               (if (vs.arena[src.toNat]?.getD 0#32 &&& 0x00200000#32) = 0#32 then vs.reason
                else if l0.toNat / 2 < h.cur_vars.toNat ∧
                    (vs.reason[l0.toNat / 2]?.getD 0xFFFFFFFF#32).toNat = src.toNat then
                  vs.reason.set (l0.toNat / 2) ((l1 &&& 0x7FFFFFFF#32) ||| 0x80000000#32)
                else if l1.toNat / 2 < h.cur_vars.toNat ∧
                    (vs.reason[l1.toNat / 2]?.getD 0xFFFFFFFF#32).toNat = src.toNat then
                  vs.reason.set (l1.toNat / 2) ((l0 &&& 0x7FFFFFFF#32) ||| 0x80000000#32)
                else vs.reason)))) →
        (h.cur_level = 0#64 → h.trail_end.toNat ≤ h'.trail_end.toNat) →
        (r = 0xFFFFFFFE#64 ∨ r = 0xFFFFFFFD#64 ∨ r = 1#64 ∨ r = 0xFFFFFFFF#64 ∨
          (3 ≤ r.toNat ∧ r.toNat ≤ old_sz.toNat)) →
        (r = 0xFFFFFFFE#64 → h'.cur_level = 0#64 ∧ F0.Unsat) →
        (r = 0xFFFFFFFD#64 → h'.cur_level = 0#64 ∧ h'.oom = 1#64) →
        (r ≠ 0xFFFFFFFD#64 → h'.oom = h.oom) →
        (r = 1#64 →
          h'.cur_level = 0#64 ∧
          (h.cur_level = 0#64 → h.trail_end.toNat < h'.trail_end.toNat)) →
        (h.cur_level = 0#64 → ∀ l < 2 * h.cur_vars.toNat,
          vs.values[l]?.getD 0#8 ≠ 0#8 → vs'.values[l]? = vs.values[l]?) →
        (r = 1#64 → ∃ l < 2 * h'.cur_vars.toNat,
          vs'.values[l]?.getD 0#8 = 1#8 ∧
          (h.cur_level = 0#64 → vs.values[l]?.getD 0#8 = 0#8)) →
        (3 ≤ r.toNat ∧ r.toNat ≤ old_sz.toNat →
          h' = h ∧ (∀ a, a ≠ .arena → vs' a = vs a) ∧
          (∀ j < r.toNat,
            (vs'.arena[dst.toNat + 3 + j]?.getD 0#32).toNat < 2 * h.cur_vars.toNat) ∧
          List.Sublist (((vs'.arena.drop (dst.toNat + 3)).take r.toNat).map BitVec.toNat)
            (((vs.arena.drop (src.toNat + 3)).take old_sz.toNat).map BitVec.toNat) ∧
          (∀ l ∈ ((vs.arena.drop (src.toNat + 3)).take old_sz.toNat).map BitVec.toNat,
            l ∈ ((vs'.arena.drop (dst.toNat + 3)).take r.toNat).map BitVec.toNat ∨
            (l < 2 * h.cur_vars.toNat ∧ (vs.level[l / 2]?.getD 0#32).toNat = 0 ∧
              vs.values[l]?.getD 0#8 = 0xFF#8)) ∧
          (cnfOfClauses F_cur).EntailsClause
            (cnfClause (((vs'.arena.drop (dst.toNat + 3)).take r.toNat).map BitVec.toNat))) →
        (∀ l < 2 * h'.cur_vars.toNat,
          Arena.arenaWatchLargePairs vs'.watch_stk (watchOff vs'.watch_vec l)
            (watchSize vs'.watch_vec l) =
          Arena.arenaWatchLargePairs vs.watch_stk (watchOff vs.watch_vec l)
            (watchSize vs.watch_vec l)) →
        (Eq (h'.At hp) ⋆ ArrSet h' collectSweepClauseArrs vs' ⋆ R) m' →
        Q (r, ()) m'

theorem sparseSweepClauseSpec_xfree : Spec.XFree sparseSweepClauseSpec := by xfree

end LeanQbe.T.Examples.Kissat.Spec.Collect
