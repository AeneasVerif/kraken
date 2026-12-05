/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Compact.Base

/-!
# Specification of `kissat_compact_binaries` (`Spec.Compact.kissat_compact_binaries`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Compact

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense

/-- Small-footprint `5`-array specification of `kissat_compact_binaries(h, old_cv, ncv)`:
filters and remaps binary watches under `work_stk1` (`map`) and establishes `CompactUnmapBinsOk`,
modifying only `h.wusable`, `h.num_binary`, `watch_vec`, and `watch_stk` (`values`, `level`, and
`work_stk1` are read-only). -/
@[expose] def compactBinsSpec : Spec [i64, i64, i64] [] :=
  fun (hp, old_cv, ncv, ()) m Q _ =>
    ∃ (h : FullHdr) (F_cur : List (List Nat)) (inv : List (BitVec 32))
      (vals : List (BitVec 8)) (lvl ws1 wvec wstk : List (BitVec 32)) (R : Mem 64 → Prop),
      CompactBinsOk h old_cv ncv vals lvl ws1 wvec wstk ∧
      CompactBijOk old_cv.toNat ncv.toNat vals ws1 inv ∧
      (∃ (alen : Nat) (ar : List (BitVec 32)),
        WatchesInv F_cur old_cv.toNat alen h.wlen.toNat ar wvec wstk) ∧
      (Eq (h.At hp) ⋆ array (t := i8) h.values vals ⋆ array (t := i32) h.level lvl ⋆
        array (t := i32) h.work_stk1 ws1 ⋆ array (t := i32) h.watch_vec wvec ⋆
        array (t := i32) h.watch_stk wstk ⋆ R) m ∧
      ∀ (wu' nb' : BitVec 64) (wvec' wstk' : List (BitVec 32)) (m' : Mem 64),
        let h' := (h.set_wusable wu').set_num_binary nb'
        wvec'.length = wvec.length → wstk'.length = wstk.length →
        CompactUnmapBinsOk ncv.toNat inv F_cur old_cv.toNat h.wlen.toNat wvec' wstk' →
        (Eq (h'.At hp) ⋆ array (t := i8) h.values vals ⋆ array (t := i32) h.level lvl ⋆
          array (t := i32) h.work_stk1 ws1 ⋆ array (t := i32) h.watch_vec wvec' ⋆
          array (t := i32) h.watch_stk wstk' ⋆ R) m' →
        Q () m'

theorem compactBinsSpec_xfree : Spec.XFree compactBinsSpec := by xfree

end LeanQbe.T.Examples.Kissat.Spec.Compact
