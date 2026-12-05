/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Minimize.Base

/-!
# Specification of `kissat_shrink_lower_literal` (`Spec.Minimize.kissat_shrink_lower_literal`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Minimize

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Spec
open Std.ExtHashMap

/-- Small-footprint specification of `kissat_shrink_lower_literal(h, ot, ov)`: lower-level
antecedent check during block shrinking. -/
@[expose] def kissatShrinkLowerLiteralSpec : Spec [i64, i32, i32] [.bool] :=
  fun (hp, ot, ov, ()) m Q _ =>
    ∃ (F_cur : List (List Nat)) (h : FullHdr) (vals mrk : List (BitVec 8))
      (mclr lvl rsns ws2 wsort ar trl : List (BitVec 32)) (keepSet : List Nat)
      (R : Mem 64 → Prop),
      ov.toNat = ot.toNat / 2 ∧
      MinLitDfsPre F_cur h ot vals mrk mclr lvl rsns ws2 wsort ar trl keepSet ∧
      0 < (lvl[ot.toNat / 2]?.getD 0#32).toNat ∧
      (Eq (h.At hp) ⋆ array (t := i32) h.reason rsns ⋆ array (t := i8) h.mark mrk ⋆
       array (t := i32) h.level lvl ⋆ array (t := i32) h.arena ar ⋆
       array (t := i32) h.wsort wsort ⋆ array (t := i32) h.work_stk2 ws2 ⋆
       array (t := i32) h.min_clr mclr ⋆ R) m ∧
      ∀ (ok : Bool) (mrk' : List (BitVec 8)) (mclr' wsort' : List (BitVec 32))
        (mcl' mcf' ticks' : BitVec 64) (m' : Mem 64),
        let h' := minDfsHdrUpd h mcl' mcf' ticks'
        MinMarkPost h vals mrk mrk' mclr mclr' wsort wsort' trl lvl rsns ar mcl' mcf' keepSet →
        (ok = true → (mrk'[ov.toNat]?.getD 0#8 &&& 2#8) ≠ 0#8) →
        (Eq (h'.At hp) ⋆ array (t := i32) h.reason rsns ⋆ array (t := i8) h.mark mrk' ⋆
         array (t := i32) h.level lvl ⋆ array (t := i32) h.arena ar ⋆
         array (t := i32) h.wsort wsort' ⋆ array (t := i32) h.work_stk2 ws2 ⋆
         array (t := i32) h.min_clr mclr' ⋆ R) m' →
        Q (ok, ()) m'

theorem kissatShrinkLowerLiteralSpec_xfree : Spec.XFree kissatShrinkLowerLiteralSpec := by
  xfree

end LeanQbe.T.Examples.Kissat.Spec.Minimize
