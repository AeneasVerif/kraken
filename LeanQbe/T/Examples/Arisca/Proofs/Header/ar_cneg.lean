/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Arisca.Spec.Header.ar_cneg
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
# WP Soundness Proof for `ar_cneg` (`Arisca.Proofs.Header.ar_cneg`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Arisca.Proofs.Header

open LeanQbe.T
open LeanQbe.T.C0Step
open LeanQbe.T.ProofKit
open LeanQbe.T.Examples.Arisca.Proofs.Lib
open LeanQbe.T.Examples.Arisca.Spec.Header
open LeanQbe.T.Examples.Arisca.Src.Header

private theorem bv64_not_add_one_zero (a : BitVec 64) (h : (~~~a) + 1 = 0#64) : a = 0#64 := by
  bv_omega

/-- WP soundness proof for `ar_cneg` against `arCnegSpec`. -/
public theorem ar_cneg_wp (Γ : Env) :
    ∀ xs m Q X, arCnegSpec xs m Q X → Func.wp Γ ar_cneg_body xs m Q X := by
  rintro ⟨cx, al, ah, ⟨⟩⟩ m Q X ⟨s, R, hmasks, hm, hQ⟩
  c0_hsteps
  · try clear J hJ
    refine hQ _ _ ?_
    rw [coeff128_mask hmasks]
    apply bv_eq_neg_of_add_eq_zero
    rw [coeff128_add_of_nat]
    apply coeff128_eq_of_mod128 hmasks.2.1
    have hal0 : al = 0#64 := bv64_not_add_one_zero al hc
    subst hal0
    have hlo0 : ((~~~0#64 : BitVec 64) + 1).toNat = 0 := by decide
    have hbmod : (((~~~ah) + 1).toNat + ah.toNat) % 2 ^ 64 = 0 := by
      rw [BitVec.toNat_add, BitVec.toNat_not, show (1 : BitVec 64).toNat = 1 from rfl]
      have ha := ah.isLt
      by_cases ha0 : ah.toNat = 0
      · simp [ha0]
      · have hlt1 : 2 ^ 64 - 1 - ah.toNat + 1 < 2 ^ 64 := by omega
        have hlt2 : 2 ^ 64 - 1 - ah.toNat + 1 + ah.toNat = 2 ^ 64 := by omega
        rw [Nat.mod_eq_of_lt hlt1, hlt2, Nat.mod_self]
    have hstep :
        0 + 2 ^ 64 * ((~~~ah) + 1).toNat + (0 + 2 ^ 64 * ah.toNat) =
        0 + 2 ^ 64 * (((~~~ah) + 1).toNat + ah.toNat) := by
      rw [Nat.mul_add]; omega
    rw [hlo0, show (0#64 : BitVec 64).toNat = 0 from rfl, hstep, ← mod_pow128_mul64, hbmod]
  · try clear J hJ
    refine hQ _ _ ?_
    rw [coeff128_mask hmasks]
    apply bv_eq_neg_of_add_eq_zero
    rw [coeff128_add_of_nat]
    apply coeff128_eq_of_mod128 hmasks.2.1
    have hnz : al.toNat ≠ 0 := by
      intro hz
      have hal0 : al = 0#64 := BitVec.eq_of_toNat_eq hz
      apply hc; subst hal0; decide
    have hl0 : ((~~~al) + 1).toNat + al.toNat = 2 ^ 64 := by
      rw [BitVec.toNat_add, BitVec.toNat_not, show (1 : BitVec 64).toNat = 1 from rfl]
      have ha := al.isLt
      have hlt1 : 2 ^ 64 - 1 - al.toNat + 1 < 2 ^ 64 := by omega
      rw [Nat.mod_eq_of_lt hlt1]; omega
    have hh0 : ((~~~ah) + 0).toNat + ah.toNat = 2 ^ 64 - 1 := by
      rw [BitVec.toNat_add, BitVec.toNat_not, show (0 : BitVec 64).toNat = 0 from rfl, Nat.add_zero]
      have ha := ah.isLt
      have hlt1 : 2 ^ 64 - 1 - ah.toNat < 2 ^ 64 := by omega
      rw [Nat.mod_eq_of_lt hlt1]; omega
    have hsum_nat : ∀ a1 a2 kc kd : Nat, (a1 + kc) + (a2 + kd) = (a1 + a2) + (kc + kd) := by
      intros; omega
    have htot :
        ((~~~al) + 1).toNat + 2 ^ 64 * ((~~~ah) + 0).toNat + (al.toNat + 2 ^ 64 * ah.toNat) =
        2 ^ 128 := by
      rw [hsum_nat, ← Nat.mul_add, hl0, hh0]
    rw [htot]

end LeanQbe.T.Examples.Arisca.Proofs.Header
