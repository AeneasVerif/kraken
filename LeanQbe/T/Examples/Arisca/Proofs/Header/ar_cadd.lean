/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Arisca.Spec.Header.ar_cadd
public import LeanQbe.T.Examples.Arisca.Src.Header
import LeanQbe.T.Examples.Arisca.Proofs.Header.Basic
import LeanQbe.T.Examples.Arisca.Proofs.Lib.Arith
import LeanQbe.T.Examples.Arisca.Proofs.Lib.Ctx
import LeanQbe.T.Logic.C0Step
import LeanQbe.T.Logic.C0HeadStep
import LeanQbe.T.Logic.C0StepAttr
meta import LeanQbe.T.Logic.C0StepAttr

/-!
# WP Soundness Proof for `ar_cadd` (`Arisca.Proofs.Header.ar_cadd`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Arisca.Proofs.Header

open LeanQbe.T
open LeanQbe.T.C0Step
open LeanQbe.T.Examples.Arisca.Proofs.Lib
open LeanQbe.T.Examples.Arisca.Spec.Header
open LeanQbe.T.Examples.Arisca.Src.Header

private theorem nat_sum_carry (a b kc kd k : Nat) (h : k ≤ a + b) :
    (a + b - k) + (kc + kd + k) = (a + kc) + (b + kd) := by omega

private theorem nat_sum_nocarry (a b kc kd : Nat) :
    (a + b) + (kc + kd) = (a + kc) + (b + kd) := by omega

/-- WP soundness proof for `ar_cadd` against `arCaddSpec`. -/
public theorem ar_cadd_wp (Γ : Env) :
    ∀ xs m Q X, arCaddSpec xs m Q X → Func.wp Γ ar_cadd_body xs m Q X := by
  rintro ⟨cx, al, ah, bl, bh, ⟨⟩⟩ m Q X ⟨s, R, hmasks, hm, hQ⟩
  c0_hsteps
  · try clear J hJ
    refine hQ _ _ ?_
    rw [coeff128_mask hmasks, coeff128_add_of_nat]
    apply coeff128_eq_of_mod128 hmasks.2.1
    have hlt : al.toNat + bl.toNat ≥ 2 ^ 64 := by
      have h1 : (al + bl).toNat < al.toNat := hc
      rw [BitVec.toNat_add] at h1; omega
    have hl : (al + bl).toNat = al.toNat + bl.toNat - 2 ^ 64 := by
      rw [BitVec.toNat_add]; omega
    have hh : (ah + bh + 1).toNat = (ah.toNat + bh.toNat + 1) % 2 ^ 64 := by
      rw [BitVec.toNat_add, BitVec.toNat_add, show (1 : BitVec 64).toNat = 1 from rfl,
        Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have heq : (al.toNat + bl.toNat - 2 ^ 64) + 2 ^ 64 * (ah.toNat + bh.toNat + 1) =
        (al.toNat + 2 ^ 64 * ah.toNat) + (bl.toNat + 2 ^ 64 * bh.toNat) := by
      rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]
      exact nat_sum_carry al.toNat bl.toNat (2 ^ 64 * ah.toNat) (2 ^ 64 * bh.toNat) (2 ^ 64) hlt
    rw [hh, mod_pow128_mul64, hl, heq]
  · try clear J hJ
    refine hQ _ _ ?_
    rw [coeff128_mask hmasks, coeff128_add_of_nat]
    apply coeff128_eq_of_mod128 hmasks.2.1
    have hlt : al.toNat + bl.toNat < 2 ^ 64 := by
      have h1 : al.toNat ≤ (al + bl).toNat := BitVec.not_lt.mp hc
      rw [BitVec.toNat_add] at h1; omega
    have hl : (al + bl).toNat = al.toNat + bl.toNat := by
      rw [BitVec.toNat_add, Nat.mod_eq_of_lt hlt]
    have hh : (ah + bh + 0).toNat = (ah.toNat + bh.toNat) % 2 ^ 64 := by
      rw [BitVec.toNat_add, BitVec.toNat_add, show (0 : BitVec 64).toNat = 0 from rfl,
        Nat.add_zero, Nat.mod_mod]
    have heq : (al.toNat + bl.toNat) + 2 ^ 64 * (ah.toNat + bh.toNat) =
        (al.toNat + 2 ^ 64 * ah.toNat) + (bl.toNat + 2 ^ 64 * bh.toNat) := by
      rw [Nat.mul_add]
      exact nat_sum_nocarry al.toNat bl.toNat (2 ^ 64 * ah.toNat) (2 ^ 64 * bh.toNat)
    rw [hh, mod_pow128_mul64, hl, heq]

end LeanQbe.T.Examples.Arisca.Proofs.Header
