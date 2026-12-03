/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Congruence.Base

/-!
# Specification of `kissat_congruence_extract_condeq`
(`Spec.Congruence.kissat_congruence_extract_condeq`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Congruence

open LeanQbe.T

/-- Pure two-array `array64` specification of
`kissat_congruence_extract_condeq(cb, m, ceq, cap)`. -/
@[expose] def congExtractCondeqSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (cb, m, ceq, cap, ()) mem0 Q _ =>
    ∃ (F_cur : List (List Nat)) (cur_vars lit : Nat) (cb_xs ceq0 : List (BitVec 64))
      (R : Mem 64 → Prop),
      m.toNat ≤ cb_xs.length ∧ cb_xs.length < 2 ^ 61 ∧
      SortedRange64 cb_xs 0 m.toNat ∧
      (∀ k < m.toNat, CondBinElemOk F_cur cur_vars lit (cb_xs[k]?.getD 0#64)) ∧
      ceq0.length = cap.toNat ∧ cap.toNat < 2 ^ 61 ∧
      (array64 cb cb_xs ⋆ array64 ceq ceq0 ⋆ R) mem0 ∧
      ∀ (u : BitVec 64) (ceq' : List (BitVec 64)) (mem' : Mem 64),
        ceq'.length = cap.toNat → u.toNat ≤ cap.toNat →
        (∀ k < u.toNat, CondEqElemOk F_cur cur_vars lit (ceq'[k]?.getD 0#64)) →
        (array64 cb cb_xs ⋆ array64 ceq ceq' ⋆ R) mem' → Q (u, ()) mem'

end LeanQbe.T.Examples.Kissat.Spec.Congruence
