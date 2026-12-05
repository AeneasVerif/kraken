/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Compact.Base

/-!
# Specification of `kissat_compact_assign_map` (`Spec.Compact.kissat_compact_assign_map`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Compact

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Spec

/-- Small-footprint `5`-array specification of `kissat_compact_assign_map(h)`:
assigns a dense bijection `(map, inv)` in `work_stk1`/`work_stk2` over surviving variables
(`FullHdr`, `values`, `flags`, and `level` are read-only). -/
@[expose] def compactAssignMapSpec : Spec [i64] [i64] :=
  fun (hp, ()) m Q _ =>
    ∃ (h : FullHdr) (vals : List (BitVec 8)) (fl lvl ws1 ws2 : List (BitVec 32))
      (R : Mem 64 → Prop),
      CompactAssignMapOk h vals fl lvl ws1 ws2 ∧
      (Eq (h.At hp) ⋆ array (t := i8) h.values vals ⋆ array (t := i32) h.flags fl ⋆
        array (t := i32) h.level lvl ⋆ array (t := i32) h.work_stk1 ws1 ⋆
        array (t := i32) h.work_stk2 ws2 ⋆ R) m ∧
      ∀ (ncv : BitVec 64) (ws1' ws2' : List (BitVec 32)) (m' : Mem 64),
        ws1'.length = ws1.length → ws2'.length = ws2.length →
        CompactBijOk h.cur_vars.toNat ncv.toNat vals ws1' ws2' →
        (∀ nv1 nv2, nv1 < ncv.toNat → nv2 < ncv.toNat → nv1 ≠ nv2 →
          ∀ ov1 ov2 : BitVec 32, ws2'[nv1]? = some ov1 → ws2'[nv2]? = some ov2 →
            ¬((lvl[ov1.toNat]?.getD 0#32 = 0#32 ∧ vals[2 * ov1.toNat]?.getD 0#8 ≠ 0#8) ∧
              (lvl[ov2.toNat]?.getD 0#32 = 0#32 ∧ vals[2 * ov2.toNat]?.getD 0#8 ≠ 0#8))) →
        (Eq (h.At hp) ⋆ array (t := i8) h.values vals ⋆ array (t := i32) h.flags fl ⋆
          array (t := i32) h.level lvl ⋆ array (t := i32) h.work_stk1 ws1' ⋆
          array (t := i32) h.work_stk2 ws2' ⋆ R) m' →
        Q (ncv, ()) m'

theorem compactAssignMapSpec_xfree : Spec.XFree compactAssignMapSpec := by xfree

end LeanQbe.T.Examples.Kissat.Spec.Compact
