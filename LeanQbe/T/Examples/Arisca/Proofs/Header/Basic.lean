/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Arisca.Spec.Header.Base

/-!
# Shared Pure Helper Lemmas for `Proofs.Header` (`Arisca.Proofs.Header.Basic`)

Pure `BitVec` and `coeff128` modular arithmetic lemmas shared across `Proofs/Header/*.lean`
(`0` `Src.*` imports, `0` `Proof.*` imports, `0` `public section`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Arisca.Proofs.Header

open LeanQbe.T.Examples.Arisca.Spec.Header

public theorem bv_eq_sub_of_add_eq {w : Nat} {a b c : BitVec w} (h : a + b = c) :
    a = c - b := by
  calc
    a = a + b - b := (BitVec.add_sub_cancel a b).symm
    _ = c - b := by rw [h]

public theorem bv_eq_neg_of_add_eq_zero {w : Nat} {a b : BitVec w} (h : a + b = 0#w) :
    a = -b := by
  rw [bv_eq_sub_of_add_eq h, BitVec.zero_sub]

private theorem mod_pow128_mul64 (a b : Nat) :
    (a + 2 ^ 64 * (b % 2 ^ 64)) % 2 ^ 128 = (a + 2 ^ 64 * b) % 2 ^ 128 := by
  have hpow : (2 ^ 128 : Nat) = 2 ^ 64 * 2 ^ 64 := by decide
  rw [hpow, Nat.add_mod, Nat.mul_mod_mul_left, Nat.mod_mod, ← Nat.mul_mod_mul_left, ← Nat.add_mod]

public theorem coeff128_add_of_nat (n : Nat) (a b c d : BitVec 64) :
    coeff128 n a b + coeff128 n c d =
      BitVec.ofNat n ((a.toNat + 2 ^ 64 * b.toNat) + (c.toNat + 2 ^ 64 * d.toNat)) := by
  apply BitVec.eq_of_toNat_eq
  simp only [coeff128, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.add_mod_mod, Nat.mod_add_mod]

end LeanQbe.T.Examples.Arisca.Proofs.Header
