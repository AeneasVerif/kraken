/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Eliminate.Base

/-!
# Specification of `kissat_elim_collect_neighbors`
(`Spec.Eliminate.kissat_elim_collect_neighbors`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Eliminate

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense

/-- Small-footprint `7`-array specification of `kissat_elim_collect_neighbors(h, v)`:
collects up to `h.cur_vars` distinct active unassigned neighbor variables of `v` into
`work_stk2[0 ..< nn)` using `min_clr` deduplication, updating only `min_clr` and `work_stk2`. -/
@[expose] def elimCollectNeighborsSpec : Spec [i64, i32] [i64] :=
  fun (hp, _v, ()) m Q _ =>
    ∃ (h : FullHdr) (F_cur : List (List Nat)) (vals : List (BitVec 8))
      (fl ar wvec wstk mclr ws2 : List (BitVec 32)) (R : Mem 64 → Prop),
      ElimCollectNbrsOk h vals fl ar wvec wstk mclr ws2 ∧
      ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat ar ∧
      DenseWatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat ar wvec wstk ∧
      (Eq (h.At hp) ⋆ array (t := i8) h.values vals ⋆ array (t := i32) h.flags fl ⋆
        array (t := i32) h.arena ar ⋆ array (t := i32) h.watch_vec wvec ⋆
        array (t := i32) h.watch_stk wstk ⋆ array (t := i32) h.min_clr mclr ⋆
        array (t := i32) h.work_stk2 ws2 ⋆ R) m ∧
      ∀ (nn : BitVec 64) (mclr' ws2' : List (BitVec 32)) (m' : Mem 64),
        mclr'.length = h.max_vars.toNat →
        ws2'.length = 2 * h.max_vars.toNat →
        nn.toNat ≤ h.cur_vars.toNat →
        (∀ i < nn.toNat, (ws2'[i]?.getD 0#32).toNat < h.cur_vars.toNat) →
        (Eq (h.At hp) ⋆ array (t := i8) h.values vals ⋆ array (t := i32) h.flags fl ⋆
          array (t := i32) h.arena ar ⋆ array (t := i32) h.watch_vec wvec ⋆
          array (t := i32) h.watch_stk wstk ⋆ array (t := i32) h.min_clr mclr' ⋆
          array (t := i32) h.work_stk2 ws2' ⋆ R) m' →
        Q (nn, ()) m'

theorem elimCollectNeighborsSpec_xfree : Spec.XFree elimCollectNeighborsSpec := by xfree

end LeanQbe.T.Examples.Kissat.Spec.Eliminate
