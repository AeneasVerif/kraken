/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Vivify.Base

/-!
# Specification of `kissat_vivify_instantiate_check` (`Spec.Vivify.kissat_vivify_instantiate_check`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Vivify

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense

/-- Small-footprint `ArrSet` (`3` arrays) specification of
`kissat_vivify_instantiate_check(h, sz, iolen, not_lit)`: verifies every literal in
`work_stk2[0 ..< iolen)` equals `not_lit` or appears in `tmp_lits[0 ..< sz - 1)` while restoring
`VivLitMarksClear`. -/
@[expose] def vivInstCheckSpec : Spec [i64, i32, i32, i32] [.bool] :=
  fun (hp, sz, iolen, not_lit, ()) m Q _ =>
    ∃ (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop),
      h.max_vars.toNat < 2 * dimacsBound ∧
      h.cur_vars.toNat ≤ h.max_vars.toNat ∧
      1 ≤ sz.toNat ∧
      sz.toNat ≤ h.max_vars.toNat ∧
      iolen.toNat ≤ h.max_vars.toNat ∧
      ArrLensOk h vivInstCheckArrs vs ∧
      VivLitMarksClear h.max_vars.toNat vs.lit_mark ∧
      (∀ k < sz.toNat, (vs.tmp_lits[k]?.getD 0#32).toNat < 2 * h.cur_vars.toNat) ∧
      (∀ i < iolen.toNat, (vs.work_stk2[i]?.getD 0#32).toNat < 2 * h.cur_vars.toNat) ∧
      (Eq (h.At hp) ⋆ ArrSet h vivInstCheckArrs vs ⋆ R) m ∧
      ∀ (ok : Bool) (lm' : List (BitVec 8)) (m' : Mem 64),
        let vs' : ArrVals := { vs with lit_mark := lm' }
        lm'.length = 2 * h.max_vars.toNat →
        VivLitMarksClear h.max_vars.toNat lm' →
        (ok = true → ∀ i < iolen.toNat,
          vs.work_stk2[i]?.getD 0#32 = not_lit ∨
          ∃ k, k + 1 < sz.toNat ∧ vs.work_stk2[i]?.getD 0#32 = vs.tmp_lits[k]?.getD 0#32) →
        (Eq (h.At hp) ⋆ ArrSet h vivInstCheckArrs vs' ⋆ R) m' →
        Q (ok, ()) m'

theorem vivInstCheckSpec_xfree : Spec.XFree vivInstCheckSpec := by xfree

end LeanQbe.T.Examples.Kissat.Spec.Vivify
