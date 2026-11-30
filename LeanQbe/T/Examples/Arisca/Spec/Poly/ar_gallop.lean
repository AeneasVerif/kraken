/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Arisca.Spec.Poly.Base

/-!
# Specification of `ar_gallop` (`Arisca.Spec.Poly.ar_gallop`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Arisca.Spec.Poly

open LeanQbe.T
open LeanQbe.T.Examples.Arisca
open LeanQbe.T.Examples.Arisca.Spec
open LeanQbe.T.Examples.Arisca.Spec.Header

/-- WP specification for `ar_gallop(tm, pool, lo, n, q)`. -/
@[expose] def arGallopSpec : Spec [i64, i64, i32, i32, i64] [i32] :=
  fun ⟨tmPtr, poolPtr, lo, n, qPtr, ⟨⟩⟩ m Q _ =>
    ∃ (tmArr poolArr : List (BitVec 32)) (qOff : Nat) (R : Mem 64 → Prop),
      lo.toNat ≤ n.toNat ∧ n.toNat ≤ tmArr.length ∧
      qPtr = poolPtr + BitVec.ofNat 64 (4 * qOff) ∧
      MonoSliceOk poolArr qOff poolArr.length ∧
      (poolArr.getD qOff 0#32).toNat + 1 < 2 ^ 32 ∧
      (∀ i < n.toNat,
        MonoSliceOk poolArr (tmArr.getD i 0#32).toNat poolArr.length ∧
        (poolArr.getD (tmArr.getD i 0#32).toNat 0#32).toNat + 1 < 2 ^ 32) ∧
      (array (t := i32) tmPtr tmArr ⋆ array (t := i32) poolPtr poolArr ⋆ R) m ∧
      (∀ ret : BitVec 32, lo.toNat ≤ ret.toNat → ret.toNat ≤ n.toNat → Q (ret, ⟨⟩) m)

theorem arGallopSpec_xfree : Spec.XFree arGallopSpec := by xfree

end LeanQbe.T.Examples.Arisca.Spec.Poly

end
