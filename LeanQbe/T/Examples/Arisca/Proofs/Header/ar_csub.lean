/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Arisca.Spec.Header.ar_csub
public import LeanQbe.T.Examples.Arisca.Src.Header
import LeanQbe.T.Examples.Arisca.Proofs.Header.Basic
import LeanQbe.T.Examples.Arisca.Proofs.Lib.Arith
import LeanQbe.T.Examples.Arisca.Proofs.Lib.Ctx
import LeanQbe.T.Logic.ProofKit
import LeanQbe.T.Logic.C0Step
import LeanQbe.T.Logic.C0HeadStep
import LeanQbe.T.Logic.C0StepAttr
meta import LeanQbe.T.Logic.C0StepAttr

/-!
# WP Soundness Proof for `ar_csub` (`Arisca.Proofs.Header.ar_csub`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Arisca.Proofs.Header

open LeanQbe.T
open LeanQbe.T.C0Step
open LeanQbe.T.ProofKit
open LeanQbe.T.Examples.Arisca.Proofs.Lib
open LeanQbe.T.Examples.Arisca.Spec.Header
open LeanQbe.T.Examples.Arisca.Src.Header

private theorem bv64_sub_add2 (a b : BitVec 64) : ((a - b - 1) + b + 1#64) = a := by bv_omega
private theorem bv64_sub_zero_add (a b : BitVec 64) : ((a - b - 0) + b) = a := by bv_omega

private theorem nat_sub_borrow (a b kc kd k : Nat) (_h : a < b) (_hb : b ≤ k) :
    (k + a - b) + kc + (b + kd) = a + (kc + kd + k) := by omega

private theorem nat_sub_noborrow (a b kc kd : Nat) (h : b ≤ a) :
    (a - b) + kc + (b + kd) = a + (kc + kd) := by omega

/-- WP soundness proof for `ar_csub` against `arCsubSpec`. -/
public theorem ar_csub_wp (Γ : Env) :
    ∀ xs m Q X, arCsubSpec xs m Q X → Func.wp Γ ar_csub_body xs m Q X := by
  rintro ⟨cx, al, ah, bl, bh, ⟨⟩⟩ m Q X ⟨s, R, hmasks, hm, hQ⟩
  c0_hsteps
  · try clear J hJ
    refine hQ _ _ ?_
    rw [coeff128_mask hmasks]
    apply bv_eq_sub_of_add_eq
    rw [coeff128_add_of_nat]
    apply coeff128_eq_of_mod128 hmasks.2.1
    have hlt : al.toNat < bl.toNat := hc
    have hl : (al - bl).toNat = 2 ^ 64 + al.toNat - bl.toNat := by
      rw [BitVec.toNat_sub]; have := al.isLt; have := bl.isLt; omega
    have hbmod : ((ah - bh - 1).toNat + bh.toNat + 1) % 2 ^ 64 = ah.toNat := by
      have h1 := congrArg BitVec.toNat (bv64_sub_add2 ah bh)
      rw [BitVec.toNat_add, BitVec.toNat_add, show (1#64).toNat = 1 from rfl,
        Nat.add_mod, Nat.mod_mod, ← Nat.add_mod] at h1
      exact h1
    have hstep1 :
        ((al - bl).toNat + 2 ^ 64 * (ah - bh - 1).toNat + (bl.toNat + 2 ^ 64 * bh.toNat)) =
        al.toNat + 2 ^ 64 * ((ah - bh - 1).toNat + bh.toNat + 1) := by
      rw [hl, Nat.mul_add, Nat.mul_add, Nat.mul_one]
      exact nat_sub_borrow al.toNat bl.toNat (2 ^ 64 * (ah - bh - 1).toNat)
        (2 ^ 64 * bh.toNat) (2 ^ 64) hlt (by have := bl.isLt; omega)
    rw [hstep1, ← mod_pow128_mul64, hbmod]
  · try clear J hJ
    refine hQ _ _ ?_
    rw [coeff128_mask hmasks]
    apply bv_eq_sub_of_add_eq
    rw [coeff128_add_of_nat]
    apply coeff128_eq_of_mod128 hmasks.2.1
    have hle : bl.toNat ≤ al.toNat := BitVec.not_lt.mp hc
    have hl : (al - bl).toNat = al.toNat - bl.toNat := by
      rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr hle)]
    have hbmod : ((ah - bh - 0).toNat + bh.toNat) % 2 ^ 64 = ah.toNat := by
      simpa [BitVec.toNat_add] using congrArg BitVec.toNat (bv64_sub_zero_add ah bh)
    have hstep1 :
        ((al - bl).toNat + 2 ^ 64 * (ah - bh - 0).toNat + (bl.toNat + 2 ^ 64 * bh.toNat)) =
        al.toNat + 2 ^ 64 * ((ah - bh - 0).toNat + bh.toNat) := by
      rw [hl, Nat.mul_add]
      exact nat_sub_noborrow al.toNat bl.toNat (2 ^ 64 * (ah - bh - 0).toNat)
        (2 ^ 64 * bh.toNat) hle
    rw [hstep1, ← mod_pow128_mul64, hbmod]

end LeanQbe.T.Examples.Arisca.Proofs.Header
