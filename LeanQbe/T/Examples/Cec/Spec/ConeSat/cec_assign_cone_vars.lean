/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cec.Spec.ConeSat.Base

/-!
# Specification of `cec_assign_cone_vars` (`Spec.ConeSat.cec_assign_cone_vars`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cec.Spec.ConeSat

open LeanQbe.T
open LeanQbe.T.Examples.Cec.Spec
open LeanQbe.T.Examples.Bitblast.Ref

/-- Local cone numbering and gate topological validation for `cec_assign_cone_vars`. -/
@[expose] public def cecAssignConeVarsSpec : Spec [i64, i32, i32, i32] [.bool, i32] :=
  fun (cxPtr, lhs, rhs, nCone, ()) m Q _ =>
    ∃ (s : CecCtxState) (newW : List (BitVec 64)) (n2l l2n cone : List (BitVec 32))
      (ng : Aig) (R : Mem 64 → Prop),
      NewAigInv s newW ng ∧
      LocalClearInv s.new_cap.toNat n2l ∧
      l2n.length = s.new_cap.toNat ∧
      ConeBufValid s.n_pi.toNat s.new_len.toNat nCone.toNat cone ∧
      2 ≤ lhs.toNat ∧ (lhs >>> 1).toNat < s.new_len.toNat ∧
      (rhs.toNat ≥ 2 → (rhs >>> 1).toNat < s.new_len.toNat) ∧
      (coneMapMem cxPtr s newW n2l l2n cone ⋆ R) m ∧
      ∀ (ok : Bool) (nv : BitVec 32) (n2l' l2n' : List (BitVec 32)) m',
        (coneMapMem cxPtr s newW n2l' l2n' cone ⋆ R) m' →
        (ok = true →
          ConeAssignedInv s newW n2l' l2n' cone
            (UInt32.ofBitVec lhs) (UInt32.ofBitVec rhs) nCone.toNat nv.toNat) →
        (ok = false → LocalClearInv s.new_cap.toNat n2l' ∧ l2n'.length = s.new_cap.toNat) →
        Q (ok, nv, ()) m'

end LeanQbe.T.Examples.Cec.Spec.ConeSat
