/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Collect.Base

/-!
# Specification of `kissat_sparse_collect_impl` (`Spec.Collect.kissat_sparse_collect_impl`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Collect

open Std.Internal.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense

/-- Small-footprint `22`-array contract for `kissat_sparse_collect_impl(h, use_first_red)`:
sweeps/compacts arena and binary watches from `0` or validated `first_reducible`, preserves
`CoreWitnessInv`, `DenseWatchLargeOk`, `ArenaVarsNodup`, `LastLearnedWf`, and optionally
backtracks to level `0` if a clause collapses to a unit. -/
@[expose] def sparseCollectImplSpec : Spec [i64, .bool] [i64] :=
  fun (hp, use_first_red, ()) m Q _ =>
    ∃ (h : FullHdr) (F0 : CNF Nat) (F_cur : List (List Nat)) (vs : ArrVals)
      (R : Mem 64 → Prop),
      DenseHdrBounds h ∧
      h.scratch_cap.toNat < dimacsBound ∧
      ArrLensOk h sparseCollectArrs vs ∧
      (∃ dm0 oom0 : BitVec 64, (0 < h.cur_level.toNat → dm0 = 0#64 ∧ oom0 = h.oom) ∧
        CoreWitnessInv F0 F_cur ((h.set_dense_mode dm0).set_oom oom0) vs) ∧
      ((if use_first_red then True else 0 < h.cur_level.toNat) → DenseWatchLargeOk h vs) ∧
      ArenaVarsNodup h.arena_len.toNat vs.arena ∧
      h.dense_mode = 0#64 ∧
      (0 < h.cur_level.toNat → CollectReasonsMarked h vs) ∧
      (Eq (h.At hp) ⋆ ArrSet h sparseCollectArrs vs ⋆ R) m ∧
      ∀ (r : BitVec 64) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
        SparseCollectHdrFrame h h' →
        DenseHdrBounds h' →
        ArrLensOk h' sparseCollectArrs vs' →
        (∀ a, a ∉ sparseCollectArrs → vs' a = vs a) →
        (r = 0#64 ∨ r = 1#64 ∨ r = 2#64 ∨ r = 3#64) →
        LastLearnedWf h'.arena_len.toNat vs'.arena vs'.last_learned →
        FirstReducibleOk h'.arena_len.toNat h'.first_reducible vs'.arena →
        CoreWitnessInv F0 F_cur h' vs' →
        DenseWatchLargeOk h' vs' →
        ArenaVarsNodup h'.arena_len.toNat vs'.arena →
        h'.arena_garbage.toNat ≤ h'.arena_len.toNat →
        (use_first_red = false → h.cur_level = 0#64 → h'.arena_garbage = 0#64) →
        h'.cur_level.toNat ≤ h.cur_level.toNat →
        (r = 0#64 ∨ r = 1#64 → h'.oom = 0#64) →
        (0 < h'.cur_level.toNat →
          r ≠ 1#64 ∧ r ≠ 2#64 ∧ h'.cur_level = h.cur_level ∧
          vs'.values = vs.values ∧ vs'.level = vs.level ∧
          vs'.trail = vs.trail ∧ vs'.trail_pos = vs.trail_pos ∧
          h'.trail_end = h.trail_end ∧ h'.unflushed = h.unflushed) →
        (h.cur_level = 0#64 → h.trail_end.toNat ≤ h'.trail_end.toNat) →
        (r = 1#64 →
          h'.cur_level = 0#64 ∧
          (h.cur_level = 0#64 → h.trail_end.toNat < h'.trail_end.toNat)) →
        (h.cur_level = 0#64 → ∀ l < 2 * h.cur_vars.toNat,
          vs.values[l]?.getD 0#8 ≠ 0#8 → vs'.values[l]? = vs.values[l]?) →
        (r = 1#64 → ∃ l < 2 * h'.cur_vars.toNat,
          vs'.values[l]?.getD 0#8 = 1#8 ∧
          (h.cur_level = 0#64 → vs.values[l]?.getD 0#8 = 0#8)) →
        (r = 2#64 → F0.Unsat) →
        (r = 3#64 → h'.oom ≠ 0#64) →
        (Eq (h'.At hp) ⋆ ArrSet h' sparseCollectArrs vs' ⋆ R) m' →
        Q (r, ()) m'

theorem sparseCollectImplSpec_xfree : Spec.XFree sparseCollectImplSpec := by xfree

end LeanQbe.T.Examples.Kissat.Spec.Collect
