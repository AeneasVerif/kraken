/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.Spec.ArtSolver.Base

/-!
# Spec for `bv_fill_miter_olit` (`Spec.ArtSolver.bv_fill_miter_olit`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Bitblast.Spec.ArtSolver

open LeanQbe.T

public section

/-- Canonical spec for `bv_fill_miter_olit(olit, lits, lhs_off, rhs_off, ew)`. -/
@[expose] def bvFillMiterOlitSpec : Spec [i64, i64, i32, i32, i32] [] :=
  fun ⟨olitPtr, litsPtr, lhsOff, rhsOff, ew, ⟨⟩⟩ m Q _X =>
    ∃ (olitBuf litsPool : List (BitVec 32)) (R : Mem 64 → Prop),
      olitBuf.length < 2 ^ 32 ∧
      litsPool.length < 2 ^ 32 ∧
      2 * ew.toNat ≤ olitBuf.length ∧
      lhsOff.toNat + ew.toNat ≤ litsPool.length ∧
      rhsOff.toNat + ew.toNat ≤ litsPool.length ∧
      (array (t := i32) olitPtr olitBuf ⋆ array (t := i32) litsPtr litsPool ⋆ R) m ∧
      ∀ (olitBuf' : List (BitVec 32)) (m' : Mem 64),
        olitBuf'.length = olitBuf.length →
        (∀ p, 2 * ew.toNat ≤ p → olitBuf'.getD p 0#32 = olitBuf.getD p 0#32) →
        (∀ j < ew.toNat,
          olitBuf'.getD j 0#32 = litsPool.getD (lhsOff.toNat + j) 0#32 ∧
          olitBuf'.getD (ew.toNat + j) 0#32 = litsPool.getD (rhsOff.toNat + j) 0#32) →
        (array (t := i32) olitPtr olitBuf' ⋆ array (t := i32) litsPtr litsPool ⋆ R) m' →
        Q ⟨⟩ m'

theorem bvFillMiterOlitSpec_xfree : bvFillMiterOlitSpec.XFree :=
  fun _ _ _ _ _ h => h

end

end LeanQbe.T.Examples.Bitblast.Spec.ArtSolver
