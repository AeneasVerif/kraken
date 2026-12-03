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

/-- Small-footprint `11`-array contract for
`kissat_sparse_sweep_clause(h, src, dst, old_sz, at_root)`. -/
@[expose] def sparseSweepClauseSpec : Spec [i64, i64, i64, i32, .bool] [i64] :=
  fun (hp, src, dst, old_sz, at_root, ()) m Q _ =>
    ∃ (h : FullHdr) (F0 : CNF Nat) (F_cur : List (List Nat)) (vs : ArrVals)
      (R : Mem 64 → Prop),
      DenseHdrBounds h ∧
      ArrLensOk h collectSweepClauseArrs vs ∧
      dst.toNat ≤ src.toNat ∧
      3 ≤ old_sz.toNat ∧
      src.toNat + 3 + old_sz.toNat ≤ h.arena_len.toNat ∧
      (at_root = true → h.cur_level = 0#64) ∧
      (∀ j < old_sz.toNat,
        (vs.arena[src.toNat + 3 + j]?.getD 0#32).toNat < 2 * h.cur_vars.toNat) ∧
      (at_root = true →
        Level0WitnessInv F0 F_cur (h.set_arena_len (BitVec.ofNat 64 dst.toNat)) vs ∧
        BinOnlyWatchesInv F_cur h.cur_vars.toNat h.wlen.toNat vs.watch_vec vs.watch_stk ∧
        (cnfOfClauses F_cur).EntailsClause
          (cnfClause
            (((vs.arena.drop (src.toNat + 3)).take old_sz.toNat).map BitVec.toNat))) ∧
      (Eq (h.At hp) ⋆ ArrSet h collectSweepClauseArrs vs ⋆ R) m ∧
      ∀ (r unass' unfl' te' wlen' wu' nb' oom' : BitVec 64) (vs' : ArrVals) (m' : Mem 64),
        let h' := collectSweepClauseHdr h unass' unfl' te' wlen' wu' nb' oom'
        DenseHdrBounds h' →
        ArrLensOk h' collectSweepClauseArrs vs' →
        (∀ a, a ∉ collectSweepClauseArrs → vs' a = vs a) →
        (∀ i, i < dst.toNat + 3 ∨ dst.toNat + 3 + old_sz.toNat ≤ i →
          vs'.arena[i]? = vs.arena[i]?) →
        (at_root = false →
          r = old_sz.setWidth 64 ∧ h' = h ∧
          (∀ a, a ≠ .arena → vs' a = vs a) ∧
          ∀ j < old_sz.toNat, vs'.arena[dst.toNat + 3 + j]? = vs.arena[src.toNat + 3 + j]?) →
        (at_root = true →
          Level0WitnessInv F0 F_cur (h'.set_arena_len (BitVec.ofNat 64 dst.toNat)) vs' ∧
          BinOnlyWatchesInv F_cur h'.cur_vars.toNat h'.wlen.toNat vs'.watch_vec vs'.watch_stk ∧
          h.trail_end.toNat ≤ te'.toNat ∧
          (r = 0xFFFFFFFE#64 ∨ r = 0xFFFFFFFD#64 ∨ r = 1#64 ∨ r = 0xFFFFFFFF#64 ∨
            (3 ≤ r.toNat ∧ r.toNat ≤ old_sz.toNat)) ∧
          (r = 0xFFFFFFFE#64 → F0.Unsat) ∧
          (r = 0xFFFFFFFD#64 → oom' = 1#64) ∧
          (r ≠ 0xFFFFFFFD#64 → oom' = h.oom) ∧
          (r = 1#64 → h.trail_end.toNat < te'.toNat) ∧
          (3 ≤ r.toNat ∧ r.toNat ≤ old_sz.toNat →
            (∀ j < r.toNat,
              (vs'.arena[dst.toNat + 3 + j]?.getD 0#32).toNat < 2 * h.cur_vars.toNat) ∧
            List.Sublist (((vs'.arena.drop (dst.toNat + 3)).take r.toNat).map BitVec.toNat)
              (((vs.arena.drop (src.toNat + 3)).take old_sz.toNat).map BitVec.toNat) ∧
            (cnfOfClauses F_cur).EntailsClause
              (cnfClause
                (((vs'.arena.drop (dst.toNat + 3)).take r.toNat).map BitVec.toNat)))) →
        (Eq (h'.At hp) ⋆ ArrSet h' collectSweepClauseArrs vs' ⋆ R) m' →
        Q (r, ()) m'

end LeanQbe.T.Examples.Kissat.Spec.Collect
