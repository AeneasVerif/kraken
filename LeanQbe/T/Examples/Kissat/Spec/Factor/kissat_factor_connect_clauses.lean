/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Factor.Base

/-!
# Specification of `kissat_factor_connect_clauses`
(`Spec.Factor.kissat_factor_connect_clauses`)

Small-footprint `10`-array contract for `kissat_factor_connect_clauses(h)` (`0` `Proof.*` imports,
`0` theorems).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Factor

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Watch

/-- Small-footprint `10`-array (`factorConnectArrs`) contract for
`kissat_factor_connect_clauses(h)`: flushes large watches into 1-word BVA occurrence format and
re-indexes active literal clauses, preserving `values` and `arena` while updating `h` via
`factorFlushHdr`. -/
@[expose] def factorConnectClausesSpec : Spec [i64] [] :=
  fun (hp, ()) m Q _ =>
    ∃ (F_cur : List (List Nat)) (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop),
      FactorHdrBounds h ∧
      ArrLensOk h factorConnectArrs vs ∧
      h.cur_level = 0#64 ∧ h.dense_mode ≠ 0#64 ∧
      ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena ∧
      ModeWatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat h.dense_mode
        vs.arena vs.watch_vec vs.watch_stk ∧
      WatchLevel0ValsSound F_cur h.cur_vars.toNat vs.values ∧
      (Eq (h.At hp) ⋆ ArrSet h factorConnectArrs vs ⋆ R) m ∧
      ∀ (wlen' wu' oom' : BitVec 64)
        (fl' wvec' rp' wstk' ws' ws1' ws2' tm' : List (BitVec 32)) (m' : Mem 64),
        let h' := (factorFlushHdr h wlen' wu').set_oom oom'
        let vs' := (((((((vs.set .flags fl').set .watch_vec wvec').set .repr rp').set
          .watch_stk wstk').set .wsort ws').set .work_stk1 ws1').set
          .work_stk2 ws2').set .tarjan_mark tm'
        FactorHdrBounds h' →
        ArrLensOk h' factorConnectArrs vs' →
        FactorWatchesInv F_cur h'.cur_vars.toNat h'.arena_len.toNat h'.wlen.toNat
          vs'.arena vs'.watch_vec vs'.watch_stk →
        (Eq (h'.At hp) ⋆ ArrSet h' factorConnectArrs vs' ⋆ R) m' →
        Q () m'

end LeanQbe.T.Examples.Kissat.Spec.Factor
