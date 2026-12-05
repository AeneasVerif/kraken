/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Compact.Base

/-!
# Specification of `kissat_compact_record_extend` (`Spec.Compact.kissat_compact_record_extend`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Compact

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Spec

/-- Small-footprint `4`-array specification of `kissat_compact_record_extend(h, old_cv, ncv)`:
appends level-0 fixed units and the inverse variable remap to `extend_stk`, modifying only
`h.extend_len` and `extend_stk` (leaving both unchanged when returning `false`). -/
@[expose] def compactRecordExtSpec : Spec [i64, i64, i64] [.bool] :=
  fun (hp, old_cv, ncv, ()) m Q _ =>
    ∃ (h : FullHdr) (vals : List (BitVec 8)) (lvl ws2 extStk : List (BitVec 32))
      (R : Mem 64 → Prop),
      CompactRecordExtOk h old_cv ncv vals lvl ws2 extStk ∧
      (Eq (h.At hp) ⋆ array (t := i8) h.values vals ⋆ array (t := i32) h.level lvl ⋆
        array (t := i32) h.work_stk2 ws2 ⋆ array (t := i32) h.extend_stk extStk ⋆ R) m ∧
      ∀ (ok : Bool) (elen' : BitVec 64) (extStk' : List (BitVec 32)) (m' : Mem 64),
        extStk'.length = extStk.length →
        elen'.toNat ≤ h.extend_cap.toNat →
        (ok = false → elen' = h.extend_len ∧ extStk' = extStk) →
        (Eq ((h.set_extend_len elen').At hp) ⋆ array (t := i8) h.values vals ⋆
          array (t := i32) h.level lvl ⋆ array (t := i32) h.work_stk2 ws2 ⋆
          array (t := i32) h.extend_stk extStk' ⋆ R) m' →
        Q (ok, ()) m'

theorem compactRecordExtSpec_xfree : Spec.XFree compactRecordExtSpec := by xfree

end LeanQbe.T.Examples.Kissat.Spec.Compact
