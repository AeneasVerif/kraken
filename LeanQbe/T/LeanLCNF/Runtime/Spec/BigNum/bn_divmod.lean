/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum.Base

/-!
# Specification of `bn_divmod` (`Runtime.Spec.BigNum.bn_divmod`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum

open LeanQbe.T
open LeanQbe.T.LeanLCNF.Runtime.Spec

@[expose] def bnDivModSpec : Spec [i64, i64, i64, i64, i64, i64] [] :=
    fun (a, na, b, nb, q, r, ()) m Q _ =>
  ∃ (aXs bXs qXs rXs : List (BitVec 64)) (R : Mem 64 → Prop),
    let aVal := limbsVal (aXs.take na.toNat)
    let bVal := limbsVal (bXs.take nb.toNat)
    0 < na.toNat ∧ 0 < nb.toNat ∧
    na.toNat ≤ aXs.length ∧ nb.toNat ≤ bXs.length ∧
    na.toNat ≤ qXs.length ∧ nb.toNat ≤ rXs.length ∧
    bXs[nb.toNat - 1]! ≠ 0#64 ∧
    (array64 a aXs ⋆ array64 b bXs ⋆ array64 q qXs ⋆ array64 r rXs ⋆ R) m ∧
    ∀ qXs' rXs' m',
      qXs'.length = qXs.length → rXs'.length = rXs.length →
      limbsVal (qXs'.take na.toNat) = aVal / bVal →
      limbsVal (rXs'.take nb.toNat) = aVal % bVal →
      (array64 a aXs ⋆ array64 b bXs ⋆ array64 q qXs' ⋆ array64 r rXs' ⋆ R) m' →
      Q () m'

theorem bnDivModSpec_xfree : Spec.XFree bnDivModSpec := by xfree

end LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum

end
