/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Walk.Base

/-!
# Specification of `kissat_rephase` (`Spec.Walk.kissat_rephase`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Walk

open Std.Internal.Sat
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Forward

/-- Small-footprint `31`-array (`+ M6HdrExt`) specification of `kissat_rephase(h)`:
backtracks to level `0` when `stable ≠ 0`, cycles through best/walk/inverted/original rephasing,
copies `phases` into `phases_target`, and updates `rephase_limit` while preserving
`CoreWitnessInv`, `LitMarksClear`, `ArenaVarsNodup`, `ArenaPermEq`, and `glue_used[23]`. -/
@[expose] def rephaseSpec : Spec [i64] [] :=
  fun (hp, ()) m Q _ =>
    ∃ (h : FullHdr) (F0 : CNF Nat) (F_cur : List (List Nat)) (ext : List (BitVec 64))
      (vs : ArrVals) (R : Mem 64 → Prop),
      M6Geom hp ext ∧
      WalkHdrBounds h ∧
      h.delayed_cap.toNat < dimacsBound ∧
      ArrLensOk h walkArrs vs ∧
      CoreWitnessInv F0 F_cur h vs ∧
      DenseWatchLargeOk h vs ∧
      LitMarksClear h.max_vars.toNat vs.lit_mark ∧
      ArenaVarsNodup h.arena_len.toNat vs.arena ∧
      h.dense_mode = 0#64 ∧
      (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ ArrSet h walkArrs vs ⋆ R) m ∧
      ∀ (unass' te' prop' cl' unfl' wlen' wu' nb' hl' qsi' qss' qf' ql' ta' ba' oom' fuel'
          ctype' cref' c0' c1' st' ag' ni' cfl' inc' wcnt' rep' rlim' : BitVec 64)
        (ext' : List (BitVec 64)) (vs' : ArrVals) (m' : Mem 64),
        let h' := rephaseHdr h unass' te' prop' cl' unfl' wlen' wu' nb' hl' qsi' qss' qf' ql'
          ta' ba' oom' fuel' ctype' cref' c0' c1' st' ag' ni' cfl' inc' wcnt' rep' rlim'
        M6Geom hp ext' →
        WalkHdrBounds h' →
        ArrLensOk h' walkArrs vs' →
        (∀ a, a ∉ walkArrs → vs' a = vs a) →
        vs'.glue_used[23]? = vs.glue_used[23]? →
        CoreWitnessInv F0 F_cur h' vs' →
        DenseWatchLargeOk h' vs' →
        LitMarksClear h'.max_vars.toNat vs'.lit_mark →
        ArenaVarsNodup h'.arena_len.toNat vs'.arena →
        ArenaRefsGarbPerm h.arena_len.toNat vs.arena vs'.arena →
        (h.stable ≠ 0#64 → cl' = 0#64) →
        cl'.toNat ≤ h.cur_level.toNat →
        h'.fuel.toNat ≤ h.fuel.toNat →
        (h'.cur_level ≠ 0#64 → vs'.frame_dec = vs.frame_dec) →
        (Eq (h'.At hp) ⋆ array64 (hp - 2304#64) ext' ⋆ ArrSet h' walkArrs vs' ⋆ R) m' →
        Q () m'

end LeanQbe.T.Examples.Kissat.Spec.Walk
