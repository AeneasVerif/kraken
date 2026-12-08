/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Gates.Base

/-!
# Specification of `kissat_elim_heap_push` (`Spec.Gates.kissat_elim_heap_push`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Gates

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense

/-- Small-footprint specification of `kissat_elim_heap_push(h, hlen, v)`:
recomputes variable `v`'s priority key into `sim_sig`, inserts or repositions `v` in `work_stk1`,
and returns the updated heap length `hlen' ≤ h.cur_vars` (whenever `hlen ≤ h.cur_vars`). -/
@[expose] def elimHeapPushSpec : Spec [i64, i64, i32] [i64] :=
  fun (hp, hlen, _v, ()) m Q _ =>
    ∃ (h : FullHdr) (wvec wstk qs ws1 : List (BitVec 32)) (sc ss : List (BitVec 64))
      (ws2 : Option (List (BitVec 32))) (R : Mem 64 → Prop),
      BveHeapPushOk h wvec wstk qs ws1 sc ss ∧
      BveOccOk h ws2 ∧
      WatchStackLayout h.cur_vars.toNat h.wlen.toNat wvec wstk ∧
      (Eq (h.At hp) ⋆ array (t := i32) h.watch_vec wvec ⋆
        array (t := i32) h.watch_stk wstk ⋆ array (t := i32) h.q_stamp qs ⋆
        array64 h.score sc ⋆ array (t := i32) h.work_stk1 ws1 ⋆
        array64 h.sim_sig ss ⋆ bveOccFrame h ws2 ⋆ R) m ∧
      ∀ (hlen' : BitVec 64) (ws1' : List (BitVec 32)) (ss' : List (BitVec 64)) (m' : Mem 64),
        ws1'.length = 2 * h.max_vars.toNat →
        ss'.length = h.max_vars.toNat →
        (hlen.toNat ≤ h.cur_vars.toNat → hlen'.toNat ≤ h.cur_vars.toNat) →
        (Eq (h.At hp) ⋆ array (t := i32) h.watch_vec wvec ⋆
          array (t := i32) h.watch_stk wstk ⋆ array (t := i32) h.q_stamp qs ⋆
          array64 h.score sc ⋆ array (t := i32) h.work_stk1 ws1' ⋆
          array64 h.sim_sig ss' ⋆ bveOccFrame h ws2 ⋆ R) m' →
        Q (hlen', ()) m'

end LeanQbe.T.Examples.Kissat.Spec.Gates