/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Arisca.Spec.Header.Base
import LeanQbe.T.Logic.Arith

/-!
# Shared 128-bit Modular Arithmetic & Mask Lemmas (`Arisca.Proofs.Lib.Arith`)

Pure lemmas over `MasksOk` and `coeff128` shared across `Header`, `Parse`, `Poly`, and `Driver`
proofs (zero `Src.*` imports, zero `Proof.*` imports, zero `public section`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Arisca.Spec.Header

private theorem shl1_sub1_eq_maskVal64 (x : BitVec 32) {k : Nat}
    (hx : x.toNat = k) (hk : k < 64) :
    (1#64 <<< x.setWidth 64) - 1#64 = maskVal64 k := by
  have hpow : 2 ^ k < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) hk
  have hsh : (1#64 <<< x.setWidth 64).toNat = 2 ^ k := by
    rw [BitVec.shiftLeft_eq', BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, hx,
      show (1#64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega : k < 2 ^ 64),
      Nat.shiftLeft_eq, Nat.one_mul, Nat.mod_eq_of_lt hpow]
  have hpos : (1#64).toNat ≤ (1#64 <<< x.setWidth 64).toNat := by
    rw [show (1#64).toNat = 1 from rfl, hsh]; exact Nat.one_le_pow _ _ (by decide)
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr hpos), hsh, maskVal64,
    Nat.min_eq_left (Nat.le_of_lt hk), BitVec.toNat_ofNat]
  exact (Nat.mod_eq_of_lt (by omega)).symm

public theorem MasksOk.of_set_masks (n_out : BitVec 32)
    (hn1 : 1 ≤ n_out.toNat) (hn2 : n_out.toNat ≤ 128) :
    let mlo := if n_out.toNat ≥ 64 then ~~~0#64 else (1#64 <<< (n_out.setWidth 64)) - 1#64
    let mhi := if n_out.toNat ≥ 64 then
        (if n_out = 128#32 then ~~~0#64 else (1#64 <<< ((n_out - 64#32).setWidth 64)) - 1#64)
      else 0#64
    MasksOk n_out.toNat mlo mhi := by
  refine ⟨hn1, hn2, ?_, ?_⟩
  · by_cases h64 : n_out.toNat ≥ 64
    · simp only [h64, ↓reduceIte, maskVal64, Nat.min_eq_right h64]
      apply BitVec.eq_of_toNat_eq; decide
    · simp only [h64, ↓reduceIte]; exact shl1_sub1_eq_maskVal64 n_out rfl (by omega)
  · by_cases h64 : n_out.toNat ≥ 64
    · simp only [h64, ↓reduceIte]
      by_cases h128 : n_out = 128#32
      · subst h128; simp only [↓reduceIte, maskVal64]; apply BitVec.eq_of_toNat_eq; decide
      · have hne : n_out.toNat ≠ 128 := fun h => h128 (BitVec.eq_of_toNat_eq (by simpa using h))
        simp only [h128, ↓reduceIte]
        exact shl1_sub1_eq_maskVal64 (n_out - 64#32)
          (BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by show 64 ≤ n_out.toNat; omega)))
          (by omega)
    · simp [h64, maskVal64, show n_out.toNat - 64 = 0 by omega]

end LeanQbe.T.Examples.Arisca.Spec.Header

namespace LeanQbe.T.Examples.Arisca.Proofs.Lib

open LeanQbe.T.Examples.Arisca.Spec.Header

private theorem and_maskVal64_toNat (x : BitVec 64) (k : Nat) :
    (x &&& maskVal64 k).toNat = x.toNat % 2 ^ min k 64 := by
  have hk : min k 64 ≤ 64 := Nat.min_le_right k 64
  have hpow : 2 ^ min k 64 ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) hk
  have hpowpos : 0 < 2 ^ min k 64 := Nat.pow_pos (by decide)
  have hlt : 2 ^ min k 64 - 1 < 2 ^ 64 := by omega
  rw [BitVec.toNat_and, maskVal64, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  exact Nat.and_two_pow_sub_one_eq_mod x.toNat (min k 64)

public theorem coeff128_mask {n_out : Nat} {mlo mhi : BitVec 64} (hm : MasksOk n_out mlo mhi)
    (lo hi : BitVec 64) :
    coeff128 n_out (lo &&& mlo) (hi &&& mhi) = coeff128 n_out lo hi := by
  rcases hm with ⟨_, hn2, rfl, rfl⟩
  apply BitVec.eq_of_toNat_eq
  simp only [coeff128, BitVec.toNat_ofNat, and_maskVal64_toNat]
  by_cases h64 : n_out ≤ 64
  · have hmin1 : min n_out 64 = n_out := Nat.min_eq_left h64
    have hsub : n_out - 64 = 0 := by omega
    rw [hmin1, hsub]
    have hmod0 : hi.toNat % 2 ^ min 0 64 = 0 := by show hi.toNat % 1 = 0; exact Nat.mod_one _
    rw [hmod0, Nat.mul_zero, Nat.add_zero, Nat.mod_mod]
    have hpow : 2 ^ n_out ∣ 2 ^ 64 := Nat.pow_dvd_pow 2 h64
    rcases hpow with ⟨q, hq⟩
    rw [hq, Nat.mul_assoc, Nat.add_mul_mod_self_left]
  · have hmin1 : min n_out 64 = 64 := Nat.min_eq_right (by omega)
    have hmin2 : min (n_out - 64) 64 = n_out - 64 := Nat.min_eq_left (by omega)
    rw [hmin1, hmin2, Nat.mod_eq_of_lt lo.isLt]
    have hsplit : 2 ^ n_out = 2 ^ 64 * 2 ^ (n_out - 64) := by
      rw [← Nat.pow_add, Nat.add_sub_cancel' (by omega)]
    rw [hsplit]
    rw [Nat.add_mod, Nat.mul_mod_mul_left, Nat.mod_mod, ← Nat.mul_mod_mul_left, ← Nat.add_mod]

public theorem coeff128_eq_of_mod128 {n_out : Nat} (hn : n_out ≤ 128) (a b : Nat)
    (h : a % 2 ^ 128 = b % 2 ^ 128) : BitVec.ofNat n_out a = BitVec.ofNat n_out b := by
  apply BitVec.eq_of_toNat_eq
  have hdvd : 2 ^ n_out ∣ 2 ^ 128 := Nat.pow_dvd_pow 2 hn
  calc
    (BitVec.ofNat n_out a).toNat = a % 2 ^ n_out := @BitVec.toNat_ofNat a n_out
    _ = (a % 2 ^ 128) % 2 ^ n_out := (Nat.mod_mod_of_dvd a hdvd).symm
    _ = (b % 2 ^ 128) % 2 ^ n_out := by rw [h]
    _ = b % 2 ^ n_out := Nat.mod_mod_of_dvd b hdvd
    _ = (BitVec.ofNat n_out b).toNat := (@BitVec.toNat_ofNat b n_out).symm

public theorem coeff128_zero (n_out : Nat) : coeff128 n_out 0#64 0#64 = 0#n_out := by
  apply BitVec.eq_of_toNat_eq; simp [coeff128]

public theorem coeff128_one (n_out : Nat) : coeff128 n_out 1#64 0#64 = 1#n_out := by
  apply BitVec.eq_of_toNat_eq; simp [coeff128]

public theorem bv64_zext32_toNat (x : BitVec 32) :
    (BitVec.setWidth 64 x).toNat = x.toNat := by
  rw [BitVec.toNat_setWidth,
    Nat.mod_eq_of_lt (Nat.lt_trans x.isLt (by decide : 2 ^ 32 < 2 ^ 64))]

public theorem bv64_sw_mul4_eq (x : BitVec 32) :
    BitVec.setWidth 64 x * 4 = BitVec.ofNat 64 (4 * x.toNat) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, bv64_zext32_toNat, BitVec.toNat_ofNat,
    show (4 : BitVec 64).toNat = 4 from rfl, Nat.mul_comm,
    Nat.mod_eq_of_lt (by have := x.isLt; omega)]

end LeanQbe.T.Examples.Arisca.Proofs.Lib
