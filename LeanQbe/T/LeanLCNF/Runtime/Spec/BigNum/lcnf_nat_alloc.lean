/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum.Base

/-!
# Specification of `lcnf_nat_alloc` (`Runtime.Spec.BigNum.lcnf_nat_alloc`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum

open LeanQbe.T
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

@[expose] def lcnfNatAllocFullSpec : Spec [i64, i64] [i64] := fun (rt, nlimbs, ()) m Q _ =>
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
      st'.PreservesMeta st → st'.rem ≤ st.rem → st.rem - bytes ≤ st'.rem → st'.Bounded48 →
      (rtC0Inv rt st' ⋆ lcnfObjMem obj ⋆ R) m' → Q (p, ()) m'

theorem lcnfNatAllocSpec_xfree : Spec.XFree lcnfNatAllocSpec := by xfree

theorem lcnfNatAllocFullSpec_xfree : Spec.XFree lcnfNatAllocFullSpec := by xfree

theorem lcnfNatAllocSpec_to_full {xs : Tup Val [i64, i64]} {m : Mem 64}
    {Q : Post [i64]} {X : XPost} (h : lcnfNatAllocSpec xs m Q X) :
    lcnfNatAllocFullSpec xs m Q X := by
  rcases xs with ⟨rt, nlimbs, ⟨⟩⟩
  rcases h with ⟨st, R, h1, h2, h3, hm, hk⟩
  exact ⟨st, R, h1, h2, h3, hm, fun p st' m' hwf hp8 hpm hle _ hb48 hm' =>
    hk p st' m' hwf hp8 hpm hle hb48 hm'⟩

theorem lcnfNatAllocSpec_le_full : lcnfNatAllocSpec.Le lcnfNatAllocFullSpec :=
  fun _ _ _ _ h => lcnfNatAllocSpec_to_full h

end LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum

end
