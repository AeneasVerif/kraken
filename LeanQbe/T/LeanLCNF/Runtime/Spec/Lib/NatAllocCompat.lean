/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.Runtime.Ref.BigNumMath
public import LeanQbe.T.LeanLCNF.Runtime.Spec.RtState

/-!
# Compatibility Weakening for `lcnf_nat_alloc` (`Runtime.Spec.Lib.NatAllocCompat`)

Provides the non-progress-tracking `lcnfNatAllocSpec` caller contract (matching
`Runtime.Spec.Lib.AllocCompat` for `lcnf_alloc`); re-exported and related to
`lcnfNatAllocFullSpec` in `Runtime.Spec.BigNum.lcnf_nat_alloc`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum

open LeanQbe.T
open LeanQbe.T.LeanLCNF.Runtime.Ref
open LeanQbe.T.LeanLCNF.Runtime.Spec

@[expose] def lcnfNatAllocSpec : Spec [i64, i64] [i64] := fun (rt, nlimbs, ()) m Q _ =>
  let n' := max 1 nlimbs.toNat
  let bytes := 16 + 8 * n'
  ∃ (st : RtC0State) (R : Mem 64 → Prop),
    nlimbs.toNat ≤ mpzMaxLimbs ∧ st.Bounded48 ∧
    (st.hasFree bytes ∨ bytes ≤ st.rem) ∧
    (rtC0Inv rt st ⋆ R) m ∧
    ∀ p st' m',
      let obj : LcnfObj :=
        { addr := p
          rc := 1#32
          csSz := if bytes < 65536 then bytes else 0
          other := 0
          tag := mpzTag
          cap := n'
          arrSize := n'
          limbs := List.replicate n' 0#64 }
      obj.Wf → (p &&& 1#64) = 0#64 →
      st'.PreservesMeta st → st'.rem ≤ st.rem → st'.Bounded48 →
      (rtC0Inv rt st' ⋆ lcnfObjMem obj ⋆ R) m' → Q (p, ()) m'

theorem lcnfNatAllocSpec_xfree : Spec.XFree lcnfNatAllocSpec := by xfree

end LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum

end
