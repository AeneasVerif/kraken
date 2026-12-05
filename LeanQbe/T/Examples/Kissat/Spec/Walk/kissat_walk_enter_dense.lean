/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Walk.Base
public import LeanQbe.T.Examples.Kissat.Spec.Collect.Base

/-!
# Specification of `kissat_walk_enter_dense` (`Spec.Walk.kissat_walk_enter_dense`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Walk

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Collect
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Forward
open LeanQbe.T.Examples.Kissat.Spec.Watch

/-- Small-footprint `7`-array specification of `kissat_walk_enter_dense(h)`: flushes large-clause
watches, extracts active/unassigned binary clauses into `scratch_buf`, and rebuilds binary-only
watch lists (`BinOnlyWatchesInv`) while preserving `values`, `level`, `LitMarksClear`, and
`WalkHdrBounds`. -/
@[expose] def walkEnterDenseSpec : Spec [i64] [] :=
  fun (hp, ()) m Q _ =>
    ∃ (h : FullHdr) (F_cur : List (List Nat)) (vs : ArrVals) (R : Mem 64 → Prop),
      WalkHdrBounds h ∧
      ArrLensOk h walkEnterDenseArrs vs ∧
      h.dense_mode = 0#64 ∧
      ModeWatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat
        h.dense_mode vs.arena vs.watch_vec vs.watch_stk ∧
      LitMarksClear h.max_vars.toNat vs.lit_mark ∧
      (Eq (h.At hp) ⋆ ArrSet h walkEnterDenseArrs vs ⋆ R) m ∧
      ∀ (wlen' wu' nb' oom' : BitVec 64) (vs' : ArrVals) (m' : Mem 64),
        let h' := walkEnterDenseHdr h wlen' wu' nb' oom'
        WalkHdrBounds h' →
        ArrLensOk h' walkEnterDenseArrs vs' →
        (∀ a, a ∉ walkEnterDenseArrs → vs' a = vs a) →
        vs'.values = vs.values →
        vs'.level = vs.level →
        LitMarksClear h'.max_vars.toNat vs'.lit_mark →
        BinOnlyWatchesInv F_cur h'.cur_vars.toNat h'.wlen.toNat vs'.watch_vec vs'.watch_stk →
        (Eq (h'.At hp) ⋆ ArrSet h' walkEnterDenseArrs vs' ⋆ R) m' →
        Q () m'

end LeanQbe.T.Examples.Kissat.Spec.Walk
