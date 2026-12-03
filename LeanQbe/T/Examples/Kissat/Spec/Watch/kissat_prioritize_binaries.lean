/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Watch.Base

/-!
# Specification of `kissat_prioritize_binaries` (`Spec.Watch.kissat_prioritize_binaries`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Watch

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense

/-- Small-footprint (`3`-array) specification of `kissat_prioritize_binaries(h)`: partitions each
literal's sparse watch slice so binary watches precede large watches using `scratch_buf`,
preserving `WatchesInv` and leaving `FullHdr` unchanged. -/
@[expose] def prioritizeBinariesSpec : Spec [i64] [.bool] :=
  fun (hp, ()) m Q _ =>
    ∃ (h : FullHdr) (F_cur : List (List Nat)) (alen : Nat) (ar : List (BitVec 32))
      (vs : ArrVals) (R : Mem 64 → Prop),
      WatchPrioBounds h ∧
      ArrLensOk h prioBinArrs vs ∧
      h.dense_mode = 0#64 ∧
      WatchesInv F_cur h.cur_vars.toNat alen h.wlen.toNat ar vs.watch_vec vs.watch_stk ∧
      (Eq (h.At hp) ⋆ ArrSet h prioBinArrs vs ⋆ R) m ∧
      ∀ (ok : Bool) (wstk' scr' : List (BitVec 32)) (m' : Mem 64),
        let vs' := (vs.set .watch_stk wstk').set .scratch_buf scr'
        ArrLensOk h prioBinArrs vs' →
        WatchesInv F_cur h.cur_vars.toNat alen h.wlen.toNat ar vs.watch_vec wstk' →
        (∀ l < 2 * h.cur_vars.toNat,
          Spec.Arena.arenaWatchLargePairs wstk'
            (watchOff vs.watch_vec l) (watchSize vs.watch_vec l) =
          Spec.Arena.arenaWatchLargePairs vs.watch_stk (watchOff vs.watch_vec l)
            (watchSize vs.watch_vec l)) →
        (Eq (h.At hp) ⋆ ArrSet h prioBinArrs vs' ⋆ R) m' →
        Q (ok, ()) m'

end LeanQbe.T.Examples.Kissat.Spec.Watch
