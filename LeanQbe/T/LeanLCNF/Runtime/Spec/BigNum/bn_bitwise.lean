/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum.Base

/-!
# Specification of `bn_bitwise` (`Runtime.Spec.BigNum.bn_bitwise`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum

open LeanQbe.T
open LeanQbe.T.LeanLCNF.Runtime.Spec

@[expose] def bnBitwiseSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
    fun (op, a, na, b, nb, out, ()) m Q _ =>
  ∃ (aXs bXs outXs : List (BitVec 64)) (R : Mem 64 → Prop),
    let aVal := limbsVal (aXs.take na.toNat)
    let bVal := limbsVal (bXs.take nb.toNat)
    let res :=
      if op = 0#64 then Nat.land aVal bVal
      else if op = 1#64 then Nat.lor aVal bVal
      else Nat.xor aVal bVal
    let tn := limbLenNat res
    let needOut := if op = 0#64 then min na.toNat nb.toNat else max na.toNat nb.toNat
    (op = 0#64 ∨ op = 1#64 ∨ op = 2#64) ∧
    na.toNat ≤ aXs.length ∧ nb.toNat ≤ bXs.length ∧ needOut ≤ outXs.length ∧
    (array64 a aXs ⋆ array64 b bXs ⋆ array64 out outXs ⋆ R) m ∧
    ∀ outXs' m',
      outXs'.length = outXs.length → tn ≤ outXs.length →
      limbsVal (outXs'.take tn) = res →
      (array64 a aXs ⋆ array64 b bXs ⋆ array64 out outXs' ⋆ R) m' →
      Q (BitVec.ofNat 64 tn, ()) m'

theorem bnBitwiseSpec_xfree : Spec.XFree bnBitwiseSpec := by xfree

end LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum

end
