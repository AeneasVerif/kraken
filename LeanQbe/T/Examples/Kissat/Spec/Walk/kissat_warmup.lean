/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Walk.Base

/-!
# Specification of `kissat_warmup` (`Spec.Walk.kissat_warmup`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Walk

open Std.Internal.Sat
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense

/-- Small-footprint `21`-array (`+ M6HdrExt`) specification of `kissat_warmup(h)`: runs
probing-mode decision + conflict-ignoring propagation up to `cur_vars` steps, backtracks to
level `0`, and restores `probing` and `search_ticks` while preserving `CoreWitnessInv`,
`ArenaVarsNodup`, `ArenaPermEq`, and `cur_level`. -/
@[expose] def warmupSpec : Spec [i64] [] :=
  fun (hp, ()) m Q _ =>
    ∃ (h : FullHdr) (F0 : CNF Nat) (F_cur : List (List Nat)) (ext : List (BitVec 64))
      (vs : ArrVals) (R : Mem 64 → Prop),
      M6Geom hp ext ∧
      WalkHdrBounds h ∧
      h.delayed_cap.toNat < dimacsBound ∧
      ArrLensOk h walkWarmupArrs vs ∧
      CoreWitnessInv F0 F_cur h vs ∧
      DenseWatchLargeOk h vs ∧
      ArenaVarsNodup h.arena_len.toNat vs.arena ∧
      h.dense_mode = 0#64 ∧
      (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ ArrSet h walkWarmupArrs vs ⋆ R) m ∧
      ∀ (unass' te' prop' unfl' wlen' wu' hl' qsi' qss' qf' ql' ta' ba' oom' fuel' : BitVec 64)
        (ext' : List (BitVec 64)) (vs' : ArrVals) (m' : Mem 64),
        let h' := warmupHdr h unass' te' prop' unfl' wlen' wu' hl' qsi' qss' qf' ql' ta' ba'
          oom' fuel'
        M6Geom hp ext' →
        WalkHdrBounds h' →
        ArrLensOk h' walkWarmupArrs vs' →
        (∀ a, a ∉ walkWarmupArrs → vs' a = vs a) →
        vs'.glue_used[23]? = vs.glue_used[23]? →
        CoreWitnessInv F0 F_cur h' vs' →
        DenseWatchLargeOk h' vs' →
        ArenaVarsNodup h'.arena_len.toNat vs'.arena →
        ArenaPermEq h.arena_len.toNat vs.arena vs'.arena →
        h'.fuel.toNat ≤ h.fuel.toNat →
        (h'.cur_level ≠ 0#64 → vs'.frame_dec = vs.frame_dec) →
        (Eq (h'.At hp) ⋆ array64 (hp - 2304#64) ext' ⋆ ArrSet h' walkWarmupArrs vs' ⋆ R) m' →
        Q () m'

end LeanQbe.T.Examples.Kissat.Spec.Walk
