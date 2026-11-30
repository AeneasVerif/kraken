/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Compact.Base

/-!
# Specification of `kissat_compact_variables` (`Spec.Compact.kissat_compact_variables`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Compact

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense

/-- Small-footprint `ArrSet` (`16` arrays) specification of
`kissat_compact_variables(h, old_cv, ncv)`: zeroes `values[0 ..< 2 * old_cv)`, compacts per-var
tables via `work_stk2` (`inv`), resets the level-0 trail/conflict header fields, and conditionally
shrinks `d.mv` / grows `bva_cap` via `compactVarsUpdHdr`. -/
@[expose] def compactVarsSpec : Spec [i64, i64, i64] [] :=
  fun (hp, old_cv, ncv, ()) m Q _ =>
    ∃ (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop),
      h.max_vars.toNat < 2 * dimacsBound ∧
      h.cur_vars = old_cv ∧ old_cv.toNat ≤ h.max_vars.toNat ∧ ncv.toNat ≤ old_cv.toNat ∧
      ArrLensOk h compactVarsArrs vs ∧
      (∀ nv < ncv.toNat, (vs.work_stk2[nv]?.getD 0#32).toNat < old_cv.toNat) ∧
      (Eq (h.At hp) ⋆ ArrSet h compactVarsArrs vs ⋆ R) m ∧
      ∀ (tgt_asg bst_asg : BitVec 64) (vs' : ArrVals) (m' : Mem 64),
        let h' := compactVarsUpdHdr h ncv tgt_asg bst_asg
        ArrLensOk h' compactVarsArrs vs' →
        vs'.frame_trail = vs.frame_trail.set 0 0#32 →
        vs'.frame_dec = vs.frame_dec.set 0 0xFFFFFFFF#32 →
        (∀ l < 2 * h.max_vars.toNat, l < 2 * old_cv.toNat → vs'.values[l]?.getD 0#8 = 0#8) →
        vs'.work_stk2 = vs.work_stk2 →
        (Eq (h'.At hp) ⋆ ArrSet h' compactVarsArrs vs' ⋆ R) m' →
        Q () m'

theorem compactVarsSpec_xfree : Spec.XFree compactVarsSpec := by xfree

end LeanQbe.T.Examples.Kissat.Spec.Compact
