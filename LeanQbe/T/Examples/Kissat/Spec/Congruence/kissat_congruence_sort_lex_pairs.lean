/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Congruence.Base

/-!
# Specification of `kissat_congruence_sort_lex_pairs`
(`Spec.Congruence.kissat_congruence_sort_lex_pairs`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Congruence

open LeanQbe.T

/-- Pure `array (t := i32)` specification of
`kissat_congruence_sort_lex_pairs(scr, np)`. -/
@[expose] def congSortLexPairsSpec : Spec [i64, i64] [] :=
  fun (ap, np, ()) m Q _ =>
    ∃ (P : BitVec 32 → BitVec 32 → Prop) (a : List (BitVec 32)) (R : Mem 64 → Prop),
      (∀ x y, P x y → P y x) ∧
      2 * np.toNat ≤ a.length ∧ a.length < 2 ^ 61 ∧
      CongPairsOk P a np.toNat ∧ (array (t := i32) ap a ⋆ R) m ∧
      ∀ a' m',
        a'.length = a.length → CongPairsOk P a' np.toNat →
        (∀ idx, 2 * np.toNat ≤ idx → a'[idx]? = a[idx]?) →
        (array (t := i32) ap a' ⋆ R) m' → Q () m'

end LeanQbe.T.Examples.Kissat.Spec.Congruence
