/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Deduce.Base

/-!
# Specification of `kissat_reset_analyzed` (`Spec.Deduce.kissat_reset_analyzed`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Deduce

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Spec

/-- Small-footprint `2`-array specification of `kissat_reset_analyzed(h)`. -/
@[expose] def resetAnalyzedSpec : Spec [i64] [] :=
  fun (hp, ()) m Q _ =>
    ∃ (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop),
      ResetAnaOk h vs ∧
      (Eq (h.At hp) ⋆ ArrSet h resetAnaArrs vs ⋆ R) m ∧
      ∀ (mrk' : List (BitVec 8)) (m' : Mem 64),
        let h' := h.set_min_clr_len 0#64
        let vs' := { vs with mark := mrk' }
        mrk'.length = h.max_vars.toNat →
        (∀ v < h.max_vars.toNat, vs.mark[v]?.getD 0#8 = 0#8 → mrk'[v]?.getD 0#8 = 0#8) →
        (∀ i < h.min_clr_len.toNat, (vs.work_stk1[i]?.getD 0#32).toNat < h.cur_vars.toNat →
          mrk'[(vs.work_stk1[i]?.getD 0#32).toNat]?.getD 0#8 = 0#8) →
        (AnaMarksCov h vs.mark vs.work_stk1 → MrkZero h mrk') →
        (Eq (h'.At hp) ⋆ ArrSet h' resetAnaArrs vs' ⋆ R) m' → Q () m'

theorem resetAnalyzedSpec_xfree : Spec.XFree resetAnalyzedSpec := by xfree

end LeanQbe.T.Examples.Kissat.Spec.Deduce
