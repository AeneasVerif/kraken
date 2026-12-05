/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Eliminate.Base

/-!
# Specification of `kissat_bve_collect_occurrences`
(`Spec.Eliminate.kissat_bve_collect_occurrences`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Eliminate

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Gates

/-- Small-footprint `ArrSet` (`10`-array) specification of
`kissat_bve_collect_occurrences(h, lit, out, cap)`: scans dense occurrence watches of `lit`
(pruning satisfied binary watches from `watch_stk`, marking `FL_ELIM_C`, and pushing onto the BVE
heap when `2048 ≤ h.scratch_cap`), and writes up to `cap` active binary / irredundant large entries
into `scratch_buf[out_off ..< out_off + cap)` (returning `0xFFFFFFFF#32` on overflow). -/
@[expose] def bveCollectOccurrencesSpec : Spec [i64, i32, i64, i32] [i32] :=
  fun (hp, lit, out_ptr, cap, ()) m Q _ =>
    ∃ (h : FullHdr) (F_cur : List (List Nat)) (vs : ArrVals) (out_off : Nat)
      (R : Mem 64 → Prop),
      DenseHdrBounds h ∧ h.scratch_cap.toNat < dimacsBound ∧
      ArrLensOk h bveCollectArrs vs ∧
      ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena ∧
      Arena.arenaLargeSrchOk (arenaClauseRefs vs.arena h.arena_len.toNat) vs.arena ∧
      ArenaVarsNodup h.arena_len.toNat vs.arena ∧
      ModeWatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat h.dense_mode
        vs.arena vs.watch_vec vs.watch_stk ∧
      lit.toNat < 2 * h.cur_vars.toNat ∧
      out_ptr = h.scratch_buf + BitVec.ofNat 64 (4 * out_off) ∧
      out_off + cap.toNat ≤ h.scratch_cap.toNat ∧
      (2048 ≤ h.scratch_cap.toNat → out_off + cap.toNat ≤ bveHeapIdx h) ∧
      vs.values[lit.toNat]?.getD 0#8 = 0#8 ∧
      (2048 ≤ h.scratch_cap.toNat →
        (vs.scratch_buf[bveHeapIdx h]?.getD 0#32).toNat ≤ h.cur_vars.toNat) ∧
      (Eq (h.At hp) ⋆ ArrSet h bveCollectArrs vs ⋆ R) m ∧
      ∀ (r : BitVec 32) (wu' nb' : BitVec 64) (vs' : ArrVals) (m' : Mem 64),
        let h' := (h.set_wusable wu').set_num_binary nb'
        ArrLensOk h' bveCollectArrs vs' →
        vs'.values = vs.values → vs'.arena = vs.arena →
        vs'.q_stamp = vs.q_stamp → vs'.score = vs.score →
        BveFlagsRel vs.values vs.flags vs'.flags →
        ModeWatchesInv F_cur h'.cur_vars.toNat h'.arena_len.toNat h'.wlen.toNat h'.dense_mode
          vs'.arena vs'.watch_vec vs'.watch_stk →
        (∀ i < h.scratch_cap.toNat,
          (i < out_off ∨ out_off + cap.toNat ≤ i) →
          (2048 ≤ h.scratch_cap.toNat → i ≠ bveHeapIdx h) →
          vs'.scratch_buf[i]? = vs.scratch_buf[i]?) →
        (2048 ≤ h.scratch_cap.toNat →
          (vs'.scratch_buf[bveHeapIdx h]?.getD 0#32).toNat ≤ h.cur_vars.toNat) →
        (r = 0xFFFFFFFF#32 ∨
          (r.toNat ≤ cap.toNat ∧
            ∀ i < r.toNat,
              BveEntryOk F_cur h.cur_vars.toNat h.arena_len.toNat vs'.arena lit.toNat
                (vs'.scratch_buf[out_off + i]?.getD 0#32))) →
        (Eq (h'.At hp) ⋆ ArrSet h' bveCollectArrs vs' ⋆ R) m' →
        Q (r, ()) m'

theorem bveCollectOccurrencesSpec_xfree : Spec.XFree bveCollectOccurrencesSpec := by xfree

end LeanQbe.T.Examples.Kissat.Spec.Eliminate