/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Arisca.Spec.Header.ar_cfrom_small
public import LeanQbe.T.Examples.Arisca.Src.Header
import LeanQbe.T.Examples.Arisca.Proofs.Header.Basic
import LeanQbe.T.Examples.Arisca.Proofs.Lib.TacticsPrelude

/-!
# WP Soundness Proof for `ar_cfrom_small` (`Arisca.Proofs.Header.ar_cfrom_small`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.Arisca.Proofs.Header

open LeanQbe.T
open LeanQbe.T.Examples.Arisca.Proofs.Lib
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.FC.Ext
open scoped LeanQbe.T.C0Grind LeanQbe.T.Examples.Arisca.Proofs.Lib
open LeanQbe.T.Examples.Arisca.Spec.Header
open LeanQbe.T.Examples.Arisca.Src.Header

private theorem nat_add_sub_mid (x M K : Nat) (hx : x ≤ K) : x + M + (K - x) = M + K := by omega

private theorem pow64_mul_pred_add : 2 ^ 64 * (2 ^ 64 - 1) + 2 ^ 64 = 2 ^ 128 := by
  have h1 : 2 ^ 64 * (2 ^ 64 - 1) + 2 ^ 64 = 2 ^ 64 * ((2 ^ 64 - 1) + 1) := by
    rw [Nat.mul_add, Nat.mul_one]
  rw [h1, Nat.sub_add_cancel (Nat.pow_pos (by decide : 0 < 2)), ← Nat.pow_add]

private theorem not_zero_bv64_toNat : (~~~0 : BitVec 64).toNat = 2 ^ 64 - 1 := by
  rw [BitVec.toNat_not, show (0 : BitVec 64).toNat = 0 from rfl, Nat.sub_zero]

private theorem coeff128_from_small_neg (n : Nat) (hn2 : n ≤ 128) (v : BitVec 64)
    (hmsb : 2 ^ 63 ≤ v.toNat) : coeff128 n v (~~~0) = BitVec.ofInt n v.toInt := by
  have hadd_eq : coeff128 n v (~~~0) + BitVec.ofNat n (2 ^ 64 - v.toNat) = 0#n := by
    apply BitVec.eq_of_toNat_eq
    have hvlt := v.isLt
    have htot : (v.toNat + 2 ^ 64 * (~~~0 : BitVec 64).toNat) + (2 ^ 64 - v.toNat) =
        2 ^ n * 2 ^ (128 - n) := by
      rw [not_zero_bv64_toNat,
        nat_add_sub_mid v.toNat (2 ^ 64 * (2 ^ 64 - 1)) (2 ^ 64) (Nat.le_of_lt hvlt),
        pow64_mul_pred_add, ← Nat.pow_add, Nat.add_sub_cancel' hn2]
    dsimp only [coeff128]
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      ← Nat.add_mod, htot, Nat.mul_mod_right]
    exact (Nat.zero_mod _).symm
  have hneg := bv_eq_neg_of_add_eq_zero hadd_eq
  have hvint : v.toInt = (v.toNat : Int) - ((2 ^ 64 : Nat) : Int) := by
    rw [BitVec.toInt_eq_toNat_cond]
    by_cases h : 2 * v.toNat < 2 ^ 64
    · omega
    · simp only [h, ↓reduceIte]
  rw [hneg, hvint]
  have : (v.toNat : Int) - ((2 ^ 64 : Nat) : Int) = -((2 ^ 64 - v.toNat : Nat) : Int) := by
    have := v.isLt; omega
  rw [this, BitVec.ofInt_neg, BitVec.ofInt_natCast]

private theorem coeff128_from_small_pos (n : Nat) (v : BitVec 64) (hmsb : v.toNat < 2 ^ 63) :
    coeff128 n v 0 = BitVec.ofInt n v.toInt := by
  have hvint : v.toInt = (v.toNat : Int) := by
    rw [BitVec.toInt_eq_toNat_cond]
    by_cases h : 2 * v.toNat < 2 ^ 64
    · simp only [h, ↓reduceIte]
    · omega
  rw [hvint, BitVec.ofInt_natCast]
  rw [coeff128, show (0 : BitVec 64).toNat = 0 from rfl, Nat.mul_zero, Nat.add_zero]

/-- WP soundness proof for `ar_cfrom_small` against `arCfromSmallSpec`. -/
public theorem ar_cfrom_small_wp (Γ : Env) :
    ∀ xs m Q X, arCfromSmallSpec xs m Q X → Func.wp Γ ar_cfrom_small_body xs m Q X := by
  rintro ⟨cx, v, ⟨⟩⟩ m Q X ⟨s, R, hmasks, hm, hQ⟩
  sym =>
    fsteps
    · ftactic =>
        rw [coeff128_mask hmasks]
        have hmsb : 2 ^ 63 ≤ v.toNat := by
          have hnz : (v >>> (63 : Nat)).toNat ≠ 0 :=
            fun h => ‹¬v >>> (63 : Nat) = 0› (BitVec.eq_of_toNat_eq h)
          rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] at hnz; omega
        exact coeff128_from_small_neg s.modW hmasks.2.1 v hmsb
    · ftactic =>
        rw [coeff128_mask hmasks]
        have hmsb : v.toNat < 2 ^ 63 := by
          have hz : (v >>> (63 : Nat)).toNat = 0 := congrArg BitVec.toNat ‹v >>> (63 : Nat) = 0›
          rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] at hz; omega
        exact coeff128_from_small_pos s.modW v hmsb

end LeanQbe.T.Examples.Arisca.Proofs.Header
