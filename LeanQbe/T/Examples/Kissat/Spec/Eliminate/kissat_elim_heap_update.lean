/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Eliminate.Base

/-!
# Specification of `kissat_elim_heap_update`
(`Spec.Eliminate.kissat_elim_heap_update`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Eliminate

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Gates

/-- Small-footprint `7`-array specification of `kissat_elim_heap_update(h, hlen, v)`:
if `v` is currently in the BVE heap (`hp[mv + v] < hlen`), recomputes `v`'s priority key in
`sim_sig` and restores the max-heap invariant in `work_stk1` via `elim_heap_{up,down}`. -/
@[expose] def elimHeapUpdateSpec : Spec [i64, i64, i32] [] :=
  fun (hp, _hlen, _v, ()) m Q _ =>
    ∃ (h : FullHdr) (wvec wstk qs ws1 ws2 : List (BitVec 32)) (sc ss : List (BitVec 64))
      (R : Mem 64 → Prop),
      BveHeapPushOk h wvec wstk qs ws1 sc ss ∧
      ws2.length = 2 * h.max_vars.toNat ∧
      WatchStackLayout h.cur_vars.toNat h.wlen.toNat wvec wstk ∧
      (Eq (h.At hp) ⋆ array (t := i32) h.watch_vec wvec ⋆
        array (t := i32) h.watch_stk wstk ⋆ array (t := i32) h.q_stamp qs ⋆
        array64 h.score sc ⋆ array (t := i32) h.work_stk1 ws1 ⋆
        array (t := i32) h.work_stk2 ws2 ⋆ array64 h.sim_sig ss ⋆ R) m ∧
      ∀ (ws1' : List (BitVec 32)) (ss' : List (BitVec 64)) (m' : Mem 64),
        ws1'.length = 2 * h.max_vars.toNat →
        ss'.length = h.max_vars.toNat →
        (Eq (h.At hp) ⋆ array (t := i32) h.watch_vec wvec ⋆
          array (t := i32) h.watch_stk wstk ⋆ array (t := i32) h.q_stamp qs ⋆
          array64 h.score sc ⋆ array (t := i32) h.work_stk1 ws1' ⋆
          array (t := i32) h.work_stk2 ws2 ⋆ array64 h.sim_sig ss' ⋆ R) m' →
        Q () m'

theorem elimHeapUpdateSpec_xfree : Spec.XFree elimHeapUpdateSpec := by xfree

end LeanQbe.T.Examples.Kissat.Spec.Eliminate