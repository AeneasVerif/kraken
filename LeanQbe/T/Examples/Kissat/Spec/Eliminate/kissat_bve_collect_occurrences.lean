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
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense

/-- Small-footprint `5`-array specification of `kissat_bve_collect_occurrences(h, lit, out, cap)`:
scans dense occurrence watches of `lit` and writes up to `cap` active binary / irredundant large
entries into `scratch_buf[out_off ..< out_off + cap)` (returning `0xFFFFFFFF#32` on overflow). -/
@[expose] def bveCollectOccurrencesSpec : Spec [i64, i32, i64, i32] [i32] :=
  fun (hp, lit, out_ptr, cap, ()) m Q _ =>
    ∃ (h : FullHdr) (F_cur : List (List Nat)) (vals : List (BitVec 8))
      (ar wvec wstk scr : List (BitVec 32)) (out_off : Nat) (R : Mem 64 → Prop),
      BveCollectOk h vals ar wvec wstk scr ∧
      ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat ar ∧
      DenseWatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat ar wvec wstk ∧
      lit.toNat < 2 * h.cur_vars.toNat ∧
      out_ptr = h.scratch_buf + BitVec.ofNat 64 (4 * out_off) ∧
      out_off + cap.toNat ≤ h.scratch_cap.toNat ∧
      (Eq (h.At hp) ⋆ array (t := i8) h.values vals ⋆ array (t := i32) h.arena ar ⋆
        array (t := i32) h.watch_vec wvec ⋆ array (t := i32) h.watch_stk wstk ⋆
        array (t := i32) h.scratch_buf scr ⋆ R) m ∧
      ∀ (r : BitVec 32) (scr' : List (BitVec 32)) (m' : Mem 64),
        scr'.length = h.scratch_cap.toNat →
        (∀ i < h.scratch_cap.toNat, (i < out_off ∨ out_off + cap.toNat ≤ i) →
          scr'[i]? = scr[i]?) →
        (r = 0xFFFFFFFF#32 ∨
          (r.toNat ≤ cap.toNat ∧
            ∀ i < r.toNat,
              BveEntryOk F_cur h.cur_vars.toNat h.arena_len.toNat ar lit.toNat
                (scr'[out_off + i]?.getD 0#32))) →
        (Eq (h.At hp) ⋆ array (t := i8) h.values vals ⋆ array (t := i32) h.arena ar ⋆
          array (t := i32) h.watch_vec wvec ⋆ array (t := i32) h.watch_stk wstk ⋆
          array (t := i32) h.scratch_buf scr' ⋆ R) m' →
        Q (r, ()) m'

theorem bveCollectOccurrencesSpec_xfree : Spec.XFree bveCollectOccurrencesSpec := by xfree

end LeanQbe.T.Examples.Kissat.Spec.Eliminate
