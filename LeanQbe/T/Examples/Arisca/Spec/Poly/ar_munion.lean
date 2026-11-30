/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Arisca.Spec.Poly.Base

/-!
# Specification of `ar_munion` (`Arisca.Spec.Poly.ar_munion`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Arisca.Spec.Poly

open LeanQbe.T
open LeanQbe.T.Examples.Arisca
open LeanQbe.T.Examples.Arisca.Spec
open LeanQbe.T.Examples.Arisca.Spec.Header

/-- WP specification for `ar_munion(out, a, s, b)`. -/
@[expose] def arMunionSpec : Spec [i64, i64, i32, i64] [i64] :=
  fun ⟨outPtr, aPtr, sym, bPtr, ⟨⟩⟩ m Q _ =>
    ∃ (out0 : List (BitVec 32)) (aBase : BitVec 64) (aArr : List (BitVec 32)) (aOff : Nat)
      (bBase : BitVec 64) (bArr : List (BitVec 32)) (bOff : Nat) (R : Mem 64 → Prop),
      let la := (aArr.getD aOff 0#32).toNat
      let lb := (bArr.getD bOff 0#32).toNat
      aPtr = aBase + BitVec.ofNat 64 (4 * aOff) ∧
      bPtr = bBase + BitVec.ofNat 64 (4 * bOff) ∧
      MonoSliceOk aArr aOff aArr.length ∧
      MonoSliceOk bArr bOff bArr.length ∧
      la + 1 < 2 ^ 32 ∧ lb + 1 < 2 ^ 32 ∧
      (∃ idx, 1 ≤ idx ∧ idx ≤ la ∧ aArr.getD (aOff + idx) 0#32 = sym) ∧
      la + lb ≤ out0.length ∧ la + lb < 2 ^ 32 ∧
      (array (t := i32) outPtr out0 ⋆ array (t := i32) aBase aArr ⋆
        array (t := i32) bBase bArr ⋆ R) m ∧
      (∀ (sig : BitVec 64) (out' : List (BitVec 32)) (m' : Mem 64),
        out'.length = out0.length →
        (out'.getD 0 0#32).toNat + 1 ≤ la + lb →
        (∀ z, z ∈ symListAt out' 0 ↔
          (z ∈ symListAt aArr aOff ∧ z ≠ sym.toNat) ∨ z ∈ symListAt bArr bOff) →
        (MonoSorted aArr aOff → MonoSorted bArr bOff → MonoSorted out' 0) →
        (∀ x ∈ symListAt out' 0, (sig &&& sigBit (BitVec.ofNat 32 x)) ≠ 0#64) →
        (∀ idx, la + lb ≤ idx → out'.getD idx 0#32 = out0.getD idx 0#32) →
        (array (t := i32) outPtr out' ⋆ array (t := i32) aBase aArr ⋆
          array (t := i32) bBase bArr ⋆ R) m' →
        Q (sig, ⟨⟩) m')

theorem arMunionSpec_xfree : Spec.XFree arMunionSpec := by xfree

end LeanQbe.T.Examples.Arisca.Spec.Poly

end
