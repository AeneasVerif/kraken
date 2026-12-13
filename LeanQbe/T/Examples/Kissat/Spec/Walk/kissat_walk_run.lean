/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Walk.Base

/-!
# Specification of `kissat_walk_run` (`Spec.Walk.kissat_walk_run`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Walk

open Std.Internal.Sat
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Forward

/-- Small-footprint `28`-array (`+ M6HdrExt`) specification of `kissat_walk_run(h)`: performs
`kissat_walk_enter_dense`, ProbSAT local search, large-clause watch reconnection, and root/current
`kissat_search_propagate` while preserving `CoreWitnessInv`, `DenseWatchLargeOk`,
`LitMarksClear`, `ArenaVarsNodup`, `ArenaPermEq`, `glue_used[23]`, and `WalkHdrBounds`. -/
@[expose] def walkRunSpec : Spec [i64] [] :=
  fun (hp, ()) m Q _ =>
    ∃ (h : FullHdr) (F0 : CNF Nat) (F_cur : List (List Nat)) (ext : List (BitVec 64))
      (vs : ArrVals) (R : Mem 64 → Prop),
      M6Geom hp ext ∧
      WalkHdrBounds h ∧
      h.delayed_cap.toNat < dimacsBound ∧
      ArrLensOk h walkRunArrs vs ∧
      CoreWitnessInv F0 F_cur h vs ∧
      DenseWatchLargeOk h vs ∧
      LitMarksClear h.max_vars.toNat vs.lit_mark ∧
      ArenaVarsNodup h.arena_len.toNat vs.arena ∧
      h.dense_mode = 0#64 ∧
      h.cur_level = 0#64 ∧
      (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ ArrSet h walkRunArrs vs ⋆ R) m ∧
      ∀ (unass' unfl' wlen' wu' fuel' ctype' cref' c0' c1' oom' te' prop' st' qsi' qss' qf'
          ql' hl' nb' ag' ni' inc' wcnt' : BitVec 64)
        (ext' : List (BitVec 64)) (vs' : ArrVals) (m' : Mem 64),
        let h' := walkRunHdr h unass' unfl' wlen' wu' fuel' ctype' cref' c0' c1' oom' te' prop' st'
          qsi' qss' qf' ql' hl' nb' ag' ni' inc' wcnt'
        M6Geom hp ext' →
        WalkHdrBounds h' →
        ArrLensOk h' walkRunArrs vs' →
        (∀ a, a ∉ walkRunArrs → vs' a = vs a) →
        vs'.glue_used[23]? = vs.glue_used[23]? →
        CoreWitnessInv F0 F_cur h' vs' →
        DenseWatchLargeOk h' vs' →
        LitMarksClear h'.max_vars.toNat vs'.lit_mark →
        ArenaVarsNodup h'.arena_len.toNat vs'.arena →
        ArenaRefsGarbPerm h.arena_len.toNat vs.arena vs'.arena →
        h'.fuel.toNat ≤ h.fuel.toNat →
        (Eq (h'.At hp) ⋆ array64 (hp - 2304#64) ext' ⋆ ArrSet h' walkRunArrs vs' ⋆ R) m' →
        Q () m'

end LeanQbe.T.Examples.Kissat.Spec.Walk
