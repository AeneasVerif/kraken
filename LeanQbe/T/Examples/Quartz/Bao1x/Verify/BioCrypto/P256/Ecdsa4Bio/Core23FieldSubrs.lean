/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa4Bio.Core23Step
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa4Bio.Core23PureLift
import Kraken.RISCV.Regs
import LeanQbe.T.OpsLemmas

/-!
# Shared Core 2 & 3 Lazy Field Subroutines (`Ecdsa4Bio.Core23FieldSubrs`)

Verifies `sharedFieldImg` (`0x0008..0x01c0`, 440 B, byte-identical in `p256_4core_c2` and
`p256_4core_c3`) **ONCE** over `byteStepCT Config.rv32imc CtProfile.bao1x`, `Kraken.SeparationMem`,
and `P256FieldMath`:
1. `.Llazy_fold_add_reg` (`0x0164`) & `.Llazy_fold_sub_reg` (`0x0008`).
2. `.Llazy_load8` (`0x005a`).
3. `fe_add` (`0x0074`, linked to `P256FieldMath.feLazyAdd_spec`).
4. `fe_sub` (`0x00c0`, linked to `P256FieldMath.feLazySub_spec`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa4Bio.C23

open Kraken
open Kraken.RISCV
open Kraken.RISCV.CT
open LeanQbe.T.Examples.FiatCrypto.P256Ecc
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256

@[expose] public section

/-! ## 1. Shared Field Sub-Image (`0x0008..0x01c0`, Identical in Core 2 & Core 3) -/

/-- Exact 110 words (`440 B`) of `[0x0008, 0x01c0)` shared identically by `c2` and `c3`. -/
noncomputable def sharedFieldWords : List (BitVec 32) := ((c23ImemWords 2).drop 2).take 110
noncomputable def sharedFieldImg : ByteArray := wordsToByteArray sharedFieldWords

theorem sharedFieldWords_length : sharedFieldWords.length = 110 := by
  simp [sharedFieldWords, c23ImemWords_length]

private theorem sharedFieldWords_eq_c3 :
    ((c23ImemWords 3).drop 2).take 110 = sharedFieldWords := by decide +kernel

theorem sharedFieldImg_subimage_c2 :
    SubImageAt (c23Bytes 2) sharedFieldImg 0#32 0x0008#32 :=
  subImageAt_of_wordSlice (w0 := 2) (c23Words_fit 2)
    (by rw [sharedFieldWords_length, c23ImemWords_length]; decide)
    (by rw [sharedFieldWords_length]; rfl)

theorem sharedFieldImg_subimage_c3 :
    SubImageAt (c23Bytes 3) sharedFieldImg 0#32 0x0008#32 :=
  subImageAt_of_wordSlice (w0 := 2) (c23Words_fit 3)
    (by rw [sharedFieldWords_length, c23ImemWords_length]; decide)
    (by rw [sharedFieldWords_length]; exact sharedFieldWords_eq_c3)

theorem sharedFieldImg_pure : BioImagePureRv32eScratch sharedFieldImg 0x0008#32 :=
  bioImagePureRv32eScratch_of_check (by decide) (by decide +kernel)

/-! ## 2. Pure Arithmetic Specifications for Lazy Fold Add & Sub -/

/-- Exact limb output of `.Llazy_fold_add_reg` (`U + k * p256Delta mod 2^256`). -/
noncomputable def lazyFoldAddWords (u0 u1 u2 u3 u4 u5 u6 u7 k : BitVec 32) : List (BitVec 32) :=
  let o0 := u0 + k
  let c0 : BitVec 32 := if o0.ult k then 1#32 else 0#32
  let o1 := u1 + c0
  let c1 : BitVec 32 := if o1.ult c0 then 1#32 else 0#32
  let o2 := u2 + c1
  let c2 : BitVec 32 := if o2.ult c1 then 1#32 else 0#32
  let b2 := k - c2
  let o3 := u3 - b2
  let b3 : BitVec 32 := if u3.ult b2 then 1#32 else 0#32
  let o4 := u4 - b3
  let b4 : BitVec 32 := if u4.ult b3 then 1#32 else 0#32
  let o5 := u5 - b4
  let b5 : BitVec 32 := if u5.ult b4 then 1#32 else 0#32
  let b5k := b5 + k
  let o6 := u6 - b5k
  let b6 : BitVec 32 := if u6.ult b5k then 1#32 else 0#32
  let d7 := k - b6
  let o7 := u7 + d7
  [o0, o1, o2, o3, o4, o5, o6, o7]

theorem evalWords32_lazyFoldAddWords (u0 u1 u2 u3 u4 u5 u6 u7 k : BitVec 32)
    (hk : k.toNat ≤ 4) :
    evalWords32 (lazyFoldAddWords u0 u1 u2 u3 u4 u5 u6 u7 k) =
      (evalWords32 [u0, u1, u2, u3, u4, u5, u6, u7] + k.toNat * p256Delta) % 2 ^ 256 := by
  dsimp only [lazyFoldAddWords]
  have ⟨h0, hc0⟩ := u32_add_carry_spec k u0
  rw [BitVec.add_comm] at h0 hc0
  generalize hc0_eq : (if (u0 + k).ult k then 1#32 else 0#32) = c0 at h0 hc0 ⊢
  have ⟨h1, hc1⟩ := u32_add_carry_spec c0 u1
  rw [BitVec.add_comm] at h1 hc1
  generalize hc1_eq : (if (u1 + c0).ult c0 then 1#32 else 0#32) = c1 at h1 hc1 ⊢
  have ⟨h2, hc2⟩ := u32_add_carry_spec c1 u2
  rw [BitVec.add_comm] at h2 hc2
  generalize hc2_eq : (if (u2 + c1).ult c1 then 1#32 else 0#32) = c2 at h2 hc2 ⊢
  have hc2_le_k : c2.toNat ≤ k.toNat := by
    by_cases hkz : k = 0#32
    · subst hkz
      have h0z : c0 = 0#32 := by rw [← hc0_eq]; simp [BitVec.ult]
      have h1z : c1 = 0#32 := by rw [← hc1_eq, h0z]; simp [BitVec.ult]
      have h2z : c2 = 0#32 := by rw [← hc2_eq, h1z]; simp [BitVec.ult]
      simp [h2z]
    · have hkpos : 1 ≤ k.toNat := by
        have hnz : k.toNat ≠ 0 := fun h => hkz (BitVec.eq_of_toNat_eq h)
        omega
      omega
  have hb2Nat : (k - c2).toNat = k.toNat - c2.toNat := by
    rw [BitVec.toNat_sub]
    have := k.isLt
    omega
  have ⟨h3, hb3⟩ := u32_sub_borrow_spec u3 (k - c2)
  generalize (if u3.ult (k - c2) then 1#32 else 0#32) = b3 at h3 hb3 ⊢
  have ⟨h4, hb4⟩ := u32_sub_borrow_spec u4 b3
  generalize (if u4.ult b3 then 1#32 else 0#32) = b4 at h4 hb4 ⊢
  have ⟨h5, hb5⟩ := u32_sub_borrow_spec u5 b4
  generalize (if u5.ult b4 then 1#32 else 0#32) = b5 at h5 hb5 ⊢
  have hb5kNat : (b5 + k).toNat = b5.toNat + k.toNat := by
    rw [BitVec.toNat_add]
    omega
  have ⟨h6, hb6⟩ := u32_sub_borrow_spec u6 (b5 + k)
  generalize (if u6.ult (b5 + k) then 1#32 else 0#32) = b6 at h6 hb6 ⊢
  have h7mod : ((u7 + (k - b6)).toNat : Int) % (2 ^ 32 : Int) =
      ((u7.toNat : Int) + (k.toNat : Int) - (b6.toNat : Int)) % (2 ^ 32 : Int) := by
    have hu7 := u7.isLt
    have h1' : (u7 + (k - b6)).toNat = (u7.toNat + (k - b6).toNat) % 2 ^ 32 := BitVec.toNat_add ..
    have h2' : (k - b6).toNat = (2 ^ 32 - b6.toNat + k.toNat) % 2 ^ 32 := BitVec.toNat_sub ..
    rw [h1', h2']
    have : ((u7.toNat + (2 ^ 32 - b6.toNat + k.toNat) % 2 ^ 32) % 2 ^ 32 : Nat) =
        ((u7.toNat + 2 ^ 32 + k.toNat - b6.toNat) % 2 ^ 32 : Nat) := by omega
    rw [this]
    omega
  have hltOut : evalWords32
      [u0 + k, u1 + c0, u2 + c1, u3 - (k - c2), u4 - b3, u5 - b4, u6 - (b5 + k), u7 + (k - b6)] <
      2 ^ 256 := evalWords32_8_lt rfl
  have hDelta : (p256Delta : Int) = 2 ^ 224 - 2 ^ 192 - 2 ^ 96 + 1 := by decide
  have hModInt :
      ((evalWords32 [u0 + k, u1 + c0, u2 + c1, u3 - (k - c2), u4 - b3, u5 - b4, u6 - (b5 + k),
        u7 + (k - b6)] : Nat) : Int) % (2 ^ 256 : Int) =
      ((evalWords32 [u0, u1, u2, u3, u4, u5, u6, u7] + k.toNat * p256Delta : Nat) : Int) %
        (2 ^ 256 : Int) := by
    simp only [evalWords32_cons, evalWords32_nil, Nat.mul_zero, Nat.add_zero,
      Int.natCast_add, Int.natCast_mul, Int.natCast_pow, show ((2 : Nat) : Int) = 2 from rfl]
    rw [hDelta]
    obtain ⟨q7, hq7⟩ : ∃ q7 : Int, ((u7 + (k - b6)).toNat : Int) =
        (u7.toNat : Int) + (k.toNat : Int) - (b6.toNat : Int) + q7 * (2 ^ 32 : Int) := by
      have hdvd : (2 ^ 32 : Int) ∣ ((u7 + (k - b6)).toNat : Int) -
          ((u7.toNat : Int) + (k.toNat : Int) - (b6.toNat : Int)) := by
        apply Int.dvd_of_emod_eq_zero
        rw [Int.sub_emod, h7mod, Int.sub_self, Int.zero_emod]
      rcases hdvd with ⟨q, hq⟩
      exact ⟨q, by omega⟩
    rw [hq7]
    have hdiff :
        (((u0 + k).toNat : Int) + 2 ^ 32 * (((u1 + c0).toNat : Int) + 2 ^ 32 *
          (((u2 + c1).toNat : Int) + 2 ^ 32 * (((u3 - (k - c2)).toNat : Int) + 2 ^ 32 *
          (((u4 - b3).toNat : Int) + 2 ^ 32 * (((u5 - b4).toNat : Int) + 2 ^ 32 *
          (((u6 - (b5 + k)).toNat : Int) + 2 ^ 32 *
          ((u7.toNat : Int) + (k.toNat : Int) - (b6.toNat : Int) + q7 * 2 ^ 32)))))))) =
        ((u0.toNat : Int) + 2 ^ 32 * ((u1.toNat : Int) + 2 ^ 32 *
          ((u2.toNat : Int) + 2 ^ 32 * ((u3.toNat : Int) + 2 ^ 32 *
          ((u4.toNat : Int) + 2 ^ 32 * ((u5.toNat : Int) + 2 ^ 32 *
          ((u6.toNat : Int) + 2 ^ 32 * (u7.toNat : Int))))))) +
          (k.toNat : Int) * (2 ^ 224 - 2 ^ 192 - 2 ^ 96 + 1)) +
        q7 * (2 ^ 256 : Int) := by
      have e0 : ((u0 + k).toNat : Int) + 2 ^ 32 * (c0.toNat : Int) = (u0.toNat : Int) + k.toNat :=
        by
        exact_mod_cast (by omega : (u0 + k).toNat + 2 ^ 32 * c0.toNat = u0.toNat + k.toNat)
      have e1 : ((u1 + c0).toNat : Int) + 2 ^ 32 * (c1.toNat : Int) =
          (u1.toNat : Int) + c0.toNat := by
        exact_mod_cast (by omega : (u1 + c0).toNat + 2 ^ 32 * c1.toNat = u1.toNat + c0.toNat)
      have e2 : ((u2 + c1).toNat : Int) + 2 ^ 32 * (c2.toNat : Int) =
          (u2.toNat : Int) + c1.toNat := by
        exact_mod_cast (by omega : (u2 + c1).toNat + 2 ^ 32 * c2.toNat = u2.toNat + c1.toNat)
      have e3 : ((u3 - (k - c2)).toNat : Int) + ((k.toNat : Int) - (c2.toNat : Int)) =
          (u3.toNat : Int) + 2 ^ 32 * (b3.toNat : Int) := by
        have h3' : ((u3 - (k - c2)).toNat : Int) + (k.toNat : Int) =
            (u3.toNat : Int) + (c2.toNat : Int) + 2 ^ 32 * (b3.toNat : Int) := by
          exact_mod_cast (by omega :
            (u3 - (k - c2)).toNat + k.toNat = u3.toNat + c2.toNat + 2 ^ 32 * b3.toNat)
        omega
      have e4 : ((u4 - b3).toNat : Int) + (b3.toNat : Int) =
          (u4.toNat : Int) + 2 ^ 32 * (b4.toNat : Int) := by exact_mod_cast h4
      have e5 : ((u5 - b4).toNat : Int) + (b4.toNat : Int) =
          (u5.toNat : Int) + 2 ^ 32 * (b5.toNat : Int) := by exact_mod_cast h5
      have e6 : ((u6 - (b5 + k)).toNat : Int) + ((b5.toNat : Int) + (k.toNat : Int)) =
          (u6.toNat : Int) + 2 ^ 32 * (b6.toNat : Int) := by
        exact_mod_cast (by omega :
          (u6 - (b5 + k)).toNat + (b5.toNat + k.toNat) = u6.toNat + 2 ^ 32 * b6.toNat)
      omega
    rw [hdiff, Int.add_mul_emod_self_right]
  have hModNat : evalWords32
      [u0 + k, u1 + c0, u2 + c1, u3 - (k - c2), u4 - b3, u5 - b4, u6 - (b5 + k), u7 + (k - b6)] %
      2 ^ 256 = (evalWords32 [u0, u1, u2, u3, u4, u5, u6, u7] + k.toNat * p256Delta) % 2 ^ 256 := by
    exact_mod_cast hModInt
  rw [← hModNat, Nat.mod_eq_of_lt hltOut]

/-- Exact limb output of `.Llazy_fold_sub_reg` (`U - k * p256Delta mod 2^256`). -/
noncomputable def lazyFoldSubWords (u0 u1 u2 u3 u4 u5 u6 u7 k : BitVec 32) : List (BitVec 32) :=
  let b0 : BitVec 32 := if u0.ult k then 1#32 else 0#32
  let o0 := u0 - k
  let b1 : BitVec 32 := if u1.ult b0 then 1#32 else 0#32
  let o1 := u1 - b0
  let b2 : BitVec 32 := if u2.ult b1 then 1#32 else 0#32
  let o2 := u2 - b1
  let c2 := k - b2
  let o3 := u3 + c2
  let c3 : BitVec 32 := if o3.ult c2 then 1#32 else 0#32
  let o4 := u4 + c3
  let c4 : BitVec 32 := if o4.ult c3 then 1#32 else 0#32
  let o5 := u5 + c4
  let c5 : BitVec 32 := if o5.ult c4 then 1#32 else 0#32
  let c5k := c5 + k
  let o6 := u6 + c5k
  let c6 : BitVec 32 := if o6.ult c5k then 1#32 else 0#32
  let d7 := c6 - k
  let o7 := u7 + d7
  [o0, o1, o2, o3, o4, o5, o6, o7]

theorem evalWords32_lazyFoldSubWords (u0 u1 u2 u3 u4 u5 u6 u7 k : BitVec 32)
    (hk : k.toNat ≤ 4) :
    (evalWords32 (lazyFoldSubWords u0 u1 u2 u3 u4 u5 u6 u7 k) + k.toNat * p256Delta) % 2 ^ 256 =
      evalWords32 [u0, u1, u2, u3, u4, u5, u6, u7] := by
  dsimp only [lazyFoldSubWords]
  have ⟨h0, hb0⟩ := u32_sub_borrow_spec u0 k
  generalize hb0_eq : (if u0.ult k then 1#32 else 0#32) = b0 at h0 hb0 ⊢
  have ⟨h1, hb1⟩ := u32_sub_borrow_spec u1 b0
  generalize hb1_eq : (if u1.ult b0 then 1#32 else 0#32) = b1 at h1 hb1 ⊢
  have ⟨h2, hb2⟩ := u32_sub_borrow_spec u2 b1
  generalize hb2_eq : (if u2.ult b1 then 1#32 else 0#32) = b2 at h2 hb2 ⊢
  have hb2_le_k : b2.toNat ≤ k.toNat := by
    by_cases hkz : k = 0#32
    · subst hkz
      have h0z : b0 = 0#32 := by rw [← hb0_eq]; simp [BitVec.ult]
      have h1z : b1 = 0#32 := by rw [← hb1_eq, h0z]; simp [BitVec.ult]
      have h2z : b2 = 0#32 := by rw [← hb2_eq, h1z]; simp [BitVec.ult]
      simp [h2z]
    · have hkpos : 1 ≤ k.toNat := by
        have hnz : k.toNat ≠ 0 := fun h => hkz (BitVec.eq_of_toNat_eq h)
        omega
      omega
  have hc2Nat : (k - b2).toNat = k.toNat - b2.toNat := by
    rw [BitVec.toNat_sub]
    have := k.isLt
    omega
  have ⟨h3, hc3⟩ := u32_add_carry_spec (k - b2) u3
  rw [BitVec.add_comm] at h3 hc3
  generalize (if (u3 + (k - b2)).ult (k - b2) then 1#32 else 0#32) = c3 at h3 hc3 ⊢
  have ⟨h4, hc4⟩ := u32_add_carry_spec c3 u4
  rw [BitVec.add_comm] at h4 hc4
  generalize (if (u4 + c3).ult c3 then 1#32 else 0#32) = c4 at h4 hc4 ⊢
  have ⟨h5, hc5⟩ := u32_add_carry_spec c4 u5
  rw [BitVec.add_comm] at h5 hc5
  generalize (if (u5 + c4).ult c4 then 1#32 else 0#32) = c5 at h5 hc5 ⊢
  have hc5kNat : (c5 + k).toNat = c5.toNat + k.toNat := by
    rw [BitVec.toNat_add]
    omega
  have ⟨h6, hc6⟩ := u32_add_carry_spec (c5 + k) u6
  rw [BitVec.add_comm] at h6 hc6
  generalize (if (u6 + (c5 + k)).ult (c5 + k) then 1#32 else 0#32) = c6 at h6 hc6 ⊢
  have h7mod : ((u7 + (c6 - k)).toNat : Int) % (2 ^ 32 : Int) =
      ((u7.toNat : Int) + (c6.toNat : Int) - (k.toNat : Int)) % (2 ^ 32 : Int) := by
    have hu7 := u7.isLt
    have h1' : (u7 + (c6 - k)).toNat = (u7.toNat + (c6 - k).toNat) % 2 ^ 32 := BitVec.toNat_add ..
    have h2' : (c6 - k).toNat = (2 ^ 32 - k.toNat + c6.toNat) % 2 ^ 32 := BitVec.toNat_sub ..
    rw [h1', h2']
    have : ((u7.toNat + (2 ^ 32 - k.toNat + c6.toNat) % 2 ^ 32) % 2 ^ 32 : Nat) =
        ((u7.toNat + 2 ^ 32 + c6.toNat - k.toNat) % 2 ^ 32 : Nat) := by omega
    rw [this]
    omega
  have hltU : evalWords32 [u0, u1, u2, u3, u4, u5, u6, u7] < 2 ^ 256 := evalWords32_8_lt rfl
  have hDelta : (p256Delta : Int) = 2 ^ 224 - 2 ^ 192 - 2 ^ 96 + 1 := by decide
  have hModInt :
      ((evalWords32 [u0 - k, u1 - b0, u2 - b1, u3 + (k - b2), u4 + c3, u5 + c4, u6 + (c5 + k),
        u7 + (c6 - k)] + k.toNat * p256Delta : Nat) : Int) % (2 ^ 256 : Int) =
      ((evalWords32 [u0, u1, u2, u3, u4, u5, u6, u7] : Nat) : Int) % (2 ^ 256 : Int) := by
    simp only [evalWords32_cons, evalWords32_nil, Nat.mul_zero, Nat.add_zero,
      Int.natCast_add, Int.natCast_mul, Int.natCast_pow, show ((2 : Nat) : Int) = 2 from rfl]
    rw [hDelta]
    obtain ⟨q7, hq7⟩ : ∃ q7 : Int, ((u7 + (c6 - k)).toNat : Int) =
        (u7.toNat : Int) + (c6.toNat : Int) - (k.toNat : Int) + q7 * (2 ^ 32 : Int) := by
      have hdvd : (2 ^ 32 : Int) ∣ ((u7 + (c6 - k)).toNat : Int) -
          ((u7.toNat : Int) + (c6.toNat : Int) - (k.toNat : Int)) := by
        apply Int.dvd_of_emod_eq_zero
        rw [Int.sub_emod, h7mod, Int.sub_self, Int.zero_emod]
      rcases hdvd with ⟨q, hq⟩
      exact ⟨q, by omega⟩
    rw [hq7]
    have hdiff :
        (((u0 - k).toNat : Int) + 2 ^ 32 * (((u1 - b0).toNat : Int) + 2 ^ 32 *
          (((u2 - b1).toNat : Int) + 2 ^ 32 * (((u3 + (k - b2)).toNat : Int) + 2 ^ 32 *
          (((u4 + c3).toNat : Int) + 2 ^ 32 * (((u5 + c4).toNat : Int) + 2 ^ 32 *
          (((u6 + (c5 + k)).toNat : Int) + 2 ^ 32 *
          ((u7.toNat : Int) + (c6.toNat : Int) - (k.toNat : Int) + q7 * 2 ^ 32)))))))) +
          (k.toNat : Int) * (2 ^ 224 - 2 ^ 192 - 2 ^ 96 + 1) =
        ((u0.toNat : Int) + 2 ^ 32 * ((u1.toNat : Int) + 2 ^ 32 *
          ((u2.toNat : Int) + 2 ^ 32 * ((u3.toNat : Int) + 2 ^ 32 *
          ((u4.toNat : Int) + 2 ^ 32 * ((u5.toNat : Int) + 2 ^ 32 *
          ((u6.toNat : Int) + 2 ^ 32 * (u7.toNat : Int)))))))) +
        q7 * (2 ^ 256 : Int) := by
      have e0 : ((u0 - k).toNat : Int) + k.toNat =
          (u0.toNat : Int) + 2 ^ 32 * (b0.toNat : Int) := by exact_mod_cast h0
      have e1 : ((u1 - b0).toNat : Int) + b0.toNat =
          (u1.toNat : Int) + 2 ^ 32 * (b1.toNat : Int) := by exact_mod_cast h1
      have e2 : ((u2 - b1).toNat : Int) + b1.toNat =
          (u2.toNat : Int) + 2 ^ 32 * (b2.toNat : Int) := by exact_mod_cast h2
      have e3 : ((u3 + (k - b2)).toNat : Int) + 2 ^ 32 * (c3.toNat : Int) =
          (u3.toNat : Int) + ((k.toNat : Int) - (b2.toNat : Int)) := by
        have h3' : ((u3 + (k - b2)).toNat : Int) + 2 ^ 32 * (c3.toNat : Int) + (b2.toNat : Int) =
            (u3.toNat : Int) + (k.toNat : Int) := by
          exact_mod_cast (by omega :
            (u3 + (k - b2)).toNat + 2 ^ 32 * c3.toNat + b2.toNat = u3.toNat + k.toNat)
        omega
      have e4 : ((u4 + c3).toNat : Int) + 2 ^ 32 * (c4.toNat : Int) =
          (u4.toNat : Int) + c3.toNat := by
        exact_mod_cast (by omega : (u4 + c3).toNat + 2 ^ 32 * c4.toNat = u4.toNat + c3.toNat)
      have e5 : ((u5 + c4).toNat : Int) + 2 ^ 32 * (c5.toNat : Int) =
          (u5.toNat : Int) + c4.toNat := by
        exact_mod_cast (by omega : (u5 + c4).toNat + 2 ^ 32 * c5.toNat = u5.toNat + c4.toNat)
      have e6 : ((u6 + (c5 + k)).toNat : Int) + 2 ^ 32 * (c6.toNat : Int) =
          (u6.toNat : Int) + ((c5.toNat : Int) + (k.toNat : Int)) := by
        exact_mod_cast (by omega :
          (u6 + (c5 + k)).toNat + 2 ^ 32 * c6.toNat = u6.toNat + (c5.toNat + k.toNat))
      omega
    rw [hdiff, Int.add_mul_emod_self_right]
  have hModNat : (evalWords32
      [u0 - k, u1 - b0, u2 - b1, u3 + (k - b2), u4 + c3, u5 + c4, u6 + (c5 + k), u7 + (c6 - k)] +
      k.toNat * p256Delta) % 2 ^ 256 = evalWords32 [u0, u1, u2, u3, u4, u5, u6, u7] % 2 ^ 256 := by
    exact_mod_cast hModInt
  rw [hModNat, Nat.mod_eq_of_lt hltU]

/-! ## 3. Decoded Instruction Streams for `sharedFieldImg` (`0x0008..0x01c0`) -/

/-- `.Llazy_fold_sub_reg` (`0x0008..0x0058`, 28 instructions before `ret`). -/
noncomputable def lazyFoldSubBody : List (Nat × Instr) :=
  [ (4, ⟨.SLTU .a4 .s0 .a5⟩), (2, ⟨.SUB .s0 .s0 .a5⟩), (2, ⟨.SW .s0 ⟨.a0, .int64 0⟩⟩)
  , (4, ⟨.SLTU .a3 .s1 .a4⟩), (2, ⟨.SUB .s1 .s1 .a4⟩), (2, ⟨.SW .s1 ⟨.a0, .int64 4⟩⟩)
  , (4, ⟨.SLTU .a4 .gp .a3⟩), (4, ⟨.SUB .gp .gp .a3⟩), (4, ⟨.SUB .a4 .a5 .a4⟩)
  , (4, ⟨.SW .gp ⟨.a0, .int64 8⟩⟩)
  , (4, ⟨.ADD .a3 .tp .a4⟩), (4, ⟨.SLTU .a4 .a3 .a4⟩), (2, ⟨.SW .a3 ⟨.a0, .int64 12⟩⟩)
  , (4, ⟨.ADD .a3 .x26 .a4⟩), (4, ⟨.SLTU .a4 .a3 .a4⟩), (2, ⟨.SW .a3 ⟨.a0, .int64 16⟩⟩)
  , (4, ⟨.ADD .a3 .x27 .a4⟩), (4, ⟨.SLTU .a4 .a3 .a4⟩), (2, ⟨.SW .a3 ⟨.a0, .int64 20⟩⟩)
  , (2, ⟨.ADD .a4 .a4 .a5⟩), (4, ⟨.ADD .a3 .a1 .a4⟩), (4, ⟨.SLTU .a4 .a3 .a4⟩)
  , (2, ⟨.SW .a3 ⟨.a0, .int64 24⟩⟩)
  , (2, ⟨.SUB .a4 .a4 .a5⟩), (2, ⟨.ADD .a2 .a2 .a4⟩), (2, ⟨.SW .a2 ⟨.a0, .int64 28⟩⟩) ]

/-- `.Llazy_load8` (`0x005a..0x0072`, 9 instructions before `jr t2`). -/
noncomputable def lazyLoad8Body : List (Nat × Instr) :=
  [ (2, ⟨.LW .s0 ⟨.a0, .int64 0⟩⟩), (2, ⟨.LW .s1 ⟨.a0, .int64 4⟩⟩)
  , (4, ⟨.LW .gp ⟨.a0, .int64 8⟩⟩), (4, ⟨.LW .tp ⟨.a0, .int64 12⟩⟩)
  , (2, ⟨.LW .a3 ⟨.a0, .int64 20⟩⟩), (2, ⟨.ADD .x27 .x0 .a3⟩)
  , (4, ⟨.LW .x26 ⟨.a0, .int64 16⟩⟩), (2, ⟨.LW .a1 ⟨.a0, .int64 24⟩⟩)
  , (2, ⟨.LW .a2 ⟨.a0, .int64 28⟩⟩) ]

/-- `fe_add` loop body (`0x0078..0x00a8`, 20 instructions before `bne a4, x0, -48`). -/
noncomputable def feAddLoopBody : List (Nat × Instr) :=
  [ (2, ⟨.LW .a3 ⟨.a1, .int64 0⟩⟩), (2, ⟨.LW .a5 ⟨.a2, .int64 0⟩⟩)
  , (2, ⟨.ADD .a5 .a5 .t0⟩), (4, ⟨.SLTU .s0 .a5 .t0⟩)
  , (2, ⟨.ADD .a3 .a3 .a5⟩), (4, ⟨.SLTU .t0 .a3 .a5⟩)
  , (2, ⟨.SW .a3 ⟨.a0, .int64 0⟩⟩), (2, ⟨.ADD .t0 .t0 .s0⟩)
  , (2, ⟨.LW .a3 ⟨.a1, .int64 4⟩⟩), (2, ⟨.LW .a5 ⟨.a2, .int64 4⟩⟩)
  , (2, ⟨.ADD .a5 .a5 .t0⟩), (4, ⟨.SLTU .s0 .a5 .t0⟩)
  , (2, ⟨.ADD .a3 .a3 .a5⟩), (4, ⟨.SLTU .t0 .a3 .a5⟩)
  , (2, ⟨.SW .a3 ⟨.a0, .int64 4⟩⟩), (2, ⟨.ADD .t0 .t0 .s0⟩)
  , (2, ⟨.ADDI .a1 .a1 (.int64 8)⟩), (2, ⟨.ADDI .a2 .a2 (.int64 8)⟩)
  , (2, ⟨.ADDI .a0 .a0 (.int64 8)⟩), (2, ⟨.ADDI .a4 .a4 (.int64 (-1))⟩) ]

/-- `.Llazy_fold_add_reg` (`0x0164..0x01bc`, 28 instructions before `ret`). -/
noncomputable def lazyFoldAddBody : List (Nat × Instr) :=
  [ (2, ⟨.ADD .s0 .s0 .a5⟩), (2, ⟨.SW .s0 ⟨.a0, .int64 0⟩⟩), (4, ⟨.SLTU .a4 .s0 .a5⟩)
  , (2, ⟨.ADD .s1 .s1 .a4⟩), (2, ⟨.SW .s1 ⟨.a0, .int64 4⟩⟩), (4, ⟨.SLTU .a4 .s1 .a4⟩)
  , (4, ⟨.ADD .gp .gp .a4⟩), (4, ⟨.SLTU .a4 .gp .a4⟩), (4, ⟨.SUB .a4 .a5 .a4⟩)
  , (4, ⟨.SW .gp ⟨.a0, .int64 8⟩⟩)
  , (4, ⟨.SUB .a3 .tp .a4⟩), (4, ⟨.SLTU .a4 .tp .a4⟩), (4, ⟨.SW .a3 ⟨.a0, .int64 12⟩⟩)
  , (4, ⟨.SUB .a3 .x26 .a4⟩), (4, ⟨.SLTU .a4 .x26 .a4⟩), (4, ⟨.SW .a3 ⟨.a0, .int64 16⟩⟩)
  , (4, ⟨.SUB .a3 .x27 .a4⟩), (4, ⟨.SLTU .a4 .x27 .a4⟩), (2, ⟨.SW .a3 ⟨.a0, .int64 20⟩⟩)
  , (2, ⟨.ADD .a4 .a4 .a5⟩), (4, ⟨.SUB .a3 .a1 .a4⟩), (4, ⟨.SLTU .a4 .a1 .a4⟩)
  , (4, ⟨.SW .a3 ⟨.a0, .int64 24⟩⟩)
  , (4, ⟨.SUB .a5 .a5 .a4⟩), (2, ⟨.ADD .a2 .a2 .a5⟩), (2, ⟨.SW .a2 ⟨.a0, .int64 28⟩⟩) ]

/-- `fe_sub` body (`0x00c0..0x0160`, 56 instructions before `j -344` to `.Llazy_fold_sub_reg`). -/
noncomputable def feSubBody : List (Nat × Instr) :=
  [ (2, ⟨.LW .a3 ⟨.a1, .int64 0⟩⟩), (2, ⟨.LW .a4 ⟨.a2, .int64 0⟩⟩)
  , (4, ⟨.SLTU .a5 .a3 .a4⟩), (4, ⟨.SUB .s0 .a3 .a4⟩)
  , (2, ⟨.LW .a3 ⟨.a1, .int64 4⟩⟩), (2, ⟨.LW .a4 ⟨.a2, .int64 4⟩⟩)
  , (4, ⟨.SLTU .t0 .a3 .a5⟩), (2, ⟨.SUB .a3 .a3 .a5⟩), (4, ⟨.SLTU .a5 .a3 .a4⟩)
  , (4, ⟨.SUB .s1 .a3 .a4⟩), (2, ⟨.ADD .a5 .a5 .t0⟩)
  , (2, ⟨.LW .a3 ⟨.a1, .int64 8⟩⟩), (2, ⟨.LW .a4 ⟨.a2, .int64 8⟩⟩)
  , (4, ⟨.SLTU .t0 .a3 .a5⟩), (2, ⟨.SUB .a3 .a3 .a5⟩), (4, ⟨.SLTU .a5 .a3 .a4⟩)
  , (4, ⟨.SUB .gp .a3 .a4⟩), (2, ⟨.ADD .a5 .a5 .t0⟩)
  , (2, ⟨.LW .a3 ⟨.a1, .int64 12⟩⟩), (2, ⟨.LW .a4 ⟨.a2, .int64 12⟩⟩)
  , (4, ⟨.SLTU .t0 .a3 .a5⟩), (2, ⟨.SUB .a3 .a3 .a5⟩), (4, ⟨.SLTU .a5 .a3 .a4⟩)
  , (4, ⟨.SUB .tp .a3 .a4⟩), (2, ⟨.ADD .a5 .a5 .t0⟩)
  , (2, ⟨.LW .a3 ⟨.a1, .int64 16⟩⟩), (2, ⟨.LW .a4 ⟨.a2, .int64 16⟩⟩)
  , (4, ⟨.SLTU .t0 .a3 .a5⟩), (2, ⟨.SUB .a3 .a3 .a5⟩), (4, ⟨.SLTU .a5 .a3 .a4⟩)
  , (4, ⟨.SUB .x26 .a3 .a4⟩), (2, ⟨.ADD .a5 .a5 .t0⟩)
  , (2, ⟨.LW .a3 ⟨.a1, .int64 20⟩⟩), (2, ⟨.LW .a4 ⟨.a2, .int64 20⟩⟩)
  , (4, ⟨.SLTU .t0 .a3 .a5⟩), (2, ⟨.SUB .a3 .a3 .a5⟩), (4, ⟨.SLTU .a5 .a3 .a4⟩)
  , (4, ⟨.SUB .x27 .a3 .a4⟩), (2, ⟨.ADD .a5 .a5 .t0⟩)
  , (2, ⟨.LW .a3 ⟨.a1, .int64 24⟩⟩), (2, ⟨.LW .a4 ⟨.a2, .int64 24⟩⟩)
  , (4, ⟨.SLTU .t0 .a3 .a5⟩), (2, ⟨.SUB .a3 .a3 .a5⟩), (4, ⟨.SLTU .a5 .a3 .a4⟩)
  , (2, ⟨.SUB .a3 .a3 .a4⟩), (2, ⟨.ADD .t1 .x0 .a3⟩), (2, ⟨.ADD .a5 .a5 .t0⟩)
  , (2, ⟨.LW .a1 ⟨.a1, .int64 28⟩⟩), (2, ⟨.LW .a2 ⟨.a2, .int64 28⟩⟩)
  , (4, ⟨.SLTU .a4 .a1 .a5⟩), (2, ⟨.SUB .a1 .a1 .a5⟩), (4, ⟨.SLTU .a5 .a1 .a2⟩)
  , (4, ⟨.SUB .a2 .a1 .a2⟩), (2, ⟨.ADD .a5 .a5 .a4⟩)
  , (4, ⟨.SLTU .a4 .a2 .a5⟩), (2, ⟨.ADD .a1 .x0 .t1⟩), (2, ⟨.ADD .a5 .a5 .a4⟩) ]

theorem lazyFoldSub_stream_ok :
    checkHalfInsnStream ((wordsToHalfwords sharedFieldWords).drop 0)
      (lazyFoldSubBody ++ [(2, ⟨.JALR .x0 .ra (.int64 0)⟩)]) = true := by decide +kernel

theorem lazyLoad8_stream_ok :
    checkHalfInsnStream ((wordsToHalfwords sharedFieldWords).drop 41)
      (lazyLoad8Body ++ [(2, ⟨.JALR .x0 .t2 (.int64 0)⟩)]) = true := by decide +kernel

theorem feAddInit_stream_ok :
    checkHalfInsnStream ((wordsToHalfwords sharedFieldWords).drop 54)
      [(2, ⟨.ADDI .t0 .x0 (.int64 0)⟩), (2, ⟨.ADDI .a4 .x0 (.int64 4)⟩)] = true := by
  decide +kernel

theorem feAddLoop_stream_ok :
    checkHalfInsnStream ((wordsToHalfwords sharedFieldWords).drop 56)
      (feAddLoopBody ++ [(2, ⟨.BNE .a4 .x0 (.int64 (-48))⟩)]) = true := by decide +kernel

theorem feAddPost_stream_ok :
    checkHalfInsnStream ((wordsToHalfwords sharedFieldWords).drop 81)
      [ (2, ⟨.ADDI .a0 .a0 (.int64 (-32))⟩), (4, ⟨.JAL .t2 (.int64 (-82))⟩)
      , (4, ⟨.ADD .a3 .a2 .t0⟩), (4, ⟨.SLTU .a4 .a3 .t0⟩)
      , (4, ⟨.ADD .a5 .t0 .a4⟩), (2, ⟨.JAL .x0 (.int64 168)⟩) ] = true := by decide +kernel

theorem feSub_stream_ok :
    checkHalfInsnStream ((wordsToHalfwords sharedFieldWords).drop 92)
      (feSubBody ++ [(2, ⟨.JAL .x0 (.int64 (-344))⟩)]) = true := by decide +kernel

theorem lazyFoldAdd_stream_ok :
    checkHalfInsnStream ((wordsToHalfwords sharedFieldWords).drop 174)
      (lazyFoldAddBody ++ [(4, ⟨.JALR .x0 .ra (.int64 0)⟩)]) = true := by decide +kernel

/-! ## 4. Exact `byteStepCT` Theorems for `.Llazy_fold_add_reg`, `.Llazy_fold_sub_reg`,
`.Llazy_load8` -/

/-- Shared leakage trace of `.Llazy_fold_add_reg` at `0x0164` writing 8 words at `outPtr`. -/
noncomputable def lazyFoldAddLeak (outPtr ra : BitVec 32) : LeakTrace 32 :=
  [ .fetch 0x0164#32 2, .fetch 0x0166#32 2, .store outPtr .W32, .fetch 0x0168#32 4
  , .fetch 0x016c#32 2, .fetch 0x016e#32 2, .store (outPtr + 4#32) .W32, .fetch 0x0170#32 4
  , .fetch 0x0174#32 4, .fetch 0x0178#32 4, .fetch 0x017c#32 4
  , .fetch 0x0180#32 4, .store (outPtr + 8#32) .W32
  , .fetch 0x0184#32 4, .fetch 0x0188#32 4, .fetch 0x018c#32 4, .store (outPtr + 12#32) .W32
  , .fetch 0x0190#32 4, .fetch 0x0194#32 4, .fetch 0x0198#32 4, .store (outPtr + 16#32) .W32
  , .fetch 0x019c#32 4, .fetch 0x01a0#32 4, .fetch 0x01a4#32 2, .store (outPtr + 20#32) .W32
  , .fetch 0x01a6#32 2, .fetch 0x01a8#32 4, .fetch 0x01ac#32 4
  , .fetch 0x01b0#32 4, .store (outPtr + 24#32) .W32
  , .fetch 0x01b4#32 4, .fetch 0x01b8#32 2, .fetch 0x01ba#32 2, .store (outPtr + 28#32) .W32
  , .fetch 0x01bc#32 4, .jalr ra ]

/-- Shared leakage trace of `.Llazy_fold_sub_reg` at `0x0008` writing 8 words at `outPtr`. -/
noncomputable def lazyFoldSubLeak (outPtr ra : BitVec 32) : LeakTrace 32 :=
  [ .fetch 0x0008#32 4, .fetch 0x000c#32 2, .fetch 0x000e#32 2, .store outPtr .W32
  , .fetch 0x0010#32 4, .fetch 0x0014#32 2, .fetch 0x0016#32 2, .store (outPtr + 4#32) .W32
  , .fetch 0x0018#32 4, .fetch 0x001c#32 4, .fetch 0x0020#32 4
  , .fetch 0x0024#32 4, .store (outPtr + 8#32) .W32
  , .fetch 0x0028#32 4, .fetch 0x002c#32 4, .fetch 0x0030#32 2, .store (outPtr + 12#32) .W32
  , .fetch 0x0032#32 4, .fetch 0x0036#32 4, .fetch 0x003a#32 2, .store (outPtr + 16#32) .W32
  , .fetch 0x003c#32 4, .fetch 0x0040#32 4, .fetch 0x0044#32 2, .store (outPtr + 20#32) .W32
  , .fetch 0x0046#32 2, .fetch 0x0048#32 4, .fetch 0x004c#32 4
  , .fetch 0x0050#32 2, .store (outPtr + 24#32) .W32
  , .fetch 0x0052#32 2, .fetch 0x0054#32 2, .fetch 0x0056#32 2, .store (outPtr + 28#32) .W32
  , .fetch 0x0058#32 2, .jalr ra ]

/-- Shared leakage trace of `.Llazy_load8` at `0x005a` reading 8 words from `ptr`. -/
noncomputable def lazyLoad8Leak (ptr t2 : BitVec 32) : LeakTrace 32 :=
  [ .fetch 0x005a#32 2, .load ptr .W32
  , .fetch 0x005c#32 2, .load (ptr + 4#32) .W32
  , .fetch 0x005e#32 4, .load (ptr + 8#32) .W32
  , .fetch 0x0062#32 4, .load (ptr + 12#32) .W32
  , .fetch 0x0066#32 2, .load (ptr + 20#32) .W32
  , .fetch 0x0068#32 2
  , .fetch 0x006a#32 4, .load (ptr + 16#32) .W32
  , .fetch 0x006e#32 2, .load (ptr + 24#32) .W32
  , .fetch 0x0070#32 2, .load (ptr + 28#32) .W32
  , .fetch 0x0072#32 2, .jalr t2 ]

local macro "rget_simp" : tactic =>
  `(tactic| simp only [RegFile.get_set_same, RegFile.get_set_of_ne, RegFile.get_x0,
    ne_eq, reduceCtorEq, not_false_eq_true, BitVec.zero_add])

/-- **`.Llazy_fold_add_reg` (`0x0164`) Exact CT & Separation Spec:**
Computes `lazyFoldAddWords s0 s1 gp tp x26 x27 a1 a2 a5`, stores the 8 limbs at `a0`,
preserves `{ra, sp, t0, t1, t2, a0}` and frame `R`, and returns to `ra`. -/
theorem lazyFoldAdd_ct {outPtr ra : BitVec 32} {oldWs : List (BitVec 32)} {R : Mem 32 → Prop}
    (hal : isAligned .W32 outPtr = true) (hraEven : ra.getLsbD 0 = false)
    (holdLen : oldWs.length = 8)
    (rf0 : RegFile 32) (dm0 : Mem 32) (csrs0 : CsrFile 32) (tr0 : LeakTrace 32)
    (ha0 : rf0.get .a0 = outPtr) (hra : rf0.get .ra = ra)
    (hmem : dm0 =⋆ WordsAt outPtr oldWs ⋆ R) :
    let res := lazyFoldAddWords (rf0.get .s0) (rf0.get .s1) (rf0.get .gp) (rf0.get .tp)
      (rf0.get .x26) (rf0.get .x27) (rf0.get .a1) (rf0.get .a2) (rf0.get .a5)
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x sharedFieldImg 0x0008#32)
      (fun st =>
        st.ms.pc = Int64.ofBitVec (ra.zeroExtend 64) ∧
        (st.ms.data.dmem =⋆ WordsAt outPtr res ⋆ R) ∧
        st.ms.data.regs.get .a0 = outPtr ∧
        st.ms.data.regs.get .sp = rf0.get .sp ∧
        st.ms.data.regs.get .ra = ra ∧
        st.leak = tr0 ++ lazyFoldAddLeak outPtr ra)
      ⟨⟨⟨rf0, dm0, csrs0⟩, pcAt 0x0008#32 0x15c⟩, tr0⟩ := by
  match oldWs, holdLen with
  | [w0, w1, w2, w3, w4, w5, w6, w7], _ =>
    rw [wordsAt8_unfold] at hmem
    have hfit : (0x0008#32 : BitVec 32).toNat + 4 * sharedFieldWords.length ≤ 2 ^ 32 := by
      rw [sharedFieldWords_length]
      decide
    have hbodyChk : checkStraightLineBlock Config.rv32imc sharedFieldImg 0x0008#32
        (pcAt 0x0008#32 0x15c) lazyFoldAddBody = true :=
      checkStraightLineBlock_of_halfStream (h0 := 174) hfit (by decide)
        (checkHalfInsnStream_append_left lazyFoldAdd_stream_ok)
    have hretFd : fetchDecode Config.rv32imc sharedFieldImg 0x0008#32 (pcAt 0x0008#32 0x1b4) =
        some (4, ⟨.JALR .x0 .ra (.int64 0)⟩) :=
      fetchDecode_of_halfStream_single (h0 := 218) hfit (by decide) (by decide +kernel)
    let u0 := rf0.get .s0
    let u1 := rf0.get .s1
    let u2 := rf0.get .gp
    let u3 := rf0.get .tp
    let u4 := rf0.get .x26
    let u5 := rf0.get .x27
    let u6 := rf0.get .a1
    let u7 := rf0.get .a2
    let k := rf0.get .a5
    let o0 := u0 + k
    let c0 : BitVec 32 := if o0.ult k then 1#32 else 0#32
    let o1 := u1 + c0
    let c1 : BitVec 32 := if o1.ult c0 then 1#32 else 0#32
    let o2 := u2 + c1
    let c2 : BitVec 32 := if o2.ult c1 then 1#32 else 0#32
    let b2 := k - c2
    let o3 := u3 - b2
    let b3 : BitVec 32 := if u3.ult b2 then 1#32 else 0#32
    let o4 := u4 - b3
    let b4 : BitVec 32 := if u4.ult b3 then 1#32 else 0#32
    let o5 := u5 - b4
    let b5 : BitVec 32 := if u5.ult b4 then 1#32 else 0#32
    let b5k := b5 + k
    let o6 := u6 - b5k
    let b6 : BitVec 32 := if u6.ult b5k then 1#32 else 0#32
    let k7 := k - b6
    let o7 := u7 + k7
    have ha : ∀ j : Nat, j % 4 = 0 → isAligned .W32 (outPtr + BitVec.ofNat 32 j) = true :=
      fun j hj => isAligned_w32_add hal j hj
    refine eventually_trans _ _ _ _ (straightLineBlock_sound (cfg := Config.rv32imc) hbodyChk
      (Q := fun st =>
        st.ms.pc = pcAt 0x0008#32 0x1b4 ∧
        (st.ms.data.dmem =⋆ WordsAt outPtr [o0, o1, o2, o3, o4, o5, o6, o7] ⋆ R) ∧
        st.ms.data.regs.get .a0 = outPtr ∧
        st.ms.data.regs.get .sp = rf0.get .sp ∧
        st.ms.data.regs.get .ra = ra ∧
        st.leak = tr0 ++ (lazyFoldAddLeak outPtr ra).take 34) ?_) ?_
    · unfold lazyFoldAddBody
      refine sl_add (v := o0) rfl fun r1 hr1 => ?_
      have hr1_a0 : r1.get .a0 + (0 : Int64).toBitVec.setWidth 32 = outPtr := by
        rw [hr1]
        rget_simp
        rw [ha0, show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl, BitVec.add_zero]
      refine sl_sw (old := UInt32.ofBitVec w0) (by rw [hr1_a0]; ecancel) (by rw [hr1_a0]; exact hal)
        fun d1 hd1 => ?_
      rw [hr1_a0, show r1.get .s0 = o0 by rw [hr1]; rget_simp] at hd1
      refine sl_sltu (v := c0) (by rw [hr1]; rget_simp; rfl) fun r2 hr2 => ?_
      refine sl_add (v := o1) (by rw [hr2, hr1]; rget_simp; rfl) fun r3 hr3 => ?_
      have hr3_a0 : r3.get .a0 + (4 : Int64).toBitVec.setWidth 32 = outPtr + 4#32 := by
        rw [hr3, hr2, hr1]
        rget_simp
        rw [ha0]
        rfl
      refine sl_sw (old := UInt32.ofBitVec w1) (by rw [hr3_a0]; ecancel)
        (by rw [hr3_a0]; exact ha 4 (by decide)) fun d2 hd2 => ?_
      rw [hr3_a0, show r3.get .s1 = o1 by rw [hr3]; rget_simp] at hd2
      refine sl_sltu (v := c1) (by rw [hr3, hr2]; rget_simp; rfl) fun r4 hr4 => ?_
      have hr4_keep : r4.get .a0 = outPtr ∧ r4.get .sp = rf0.get .sp ∧ r4.get .ra = ra ∧
          r4.get .gp = u2 ∧ r4.get .tp = u3 ∧ r4.get .x26 = u4 ∧ r4.get .x27 = u5 ∧
          r4.get .a1 = u6 ∧ r4.get .a2 = u7 ∧ r4.get .a5 = k ∧ r4.get .a4 = c1 := by
        rw [hr4, hr3, hr2, hr1]
        rget_simp
        exact ⟨ha0, trivial, hra, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩
      clear hr1 hr2 hr3 hr4
      refine sl_add (v := o2)
        (by rw [hr4_keep.2.2.2.1, hr4_keep.2.2.2.2.2.2.2.2.2.2]) fun r5 hr5 => ?_
      refine sl_sltu (v := c2)
        (by rw [hr5]; rget_simp; rw [hr4_keep.2.2.2.2.2.2.2.2.2.2]) fun r6 hr6 => ?_
      refine sl_sub (v := b2)
        (by rw [hr6, hr5]; rget_simp; rw [hr4_keep.2.2.2.2.2.2.2.2.2.1]) fun r7 hr7 => ?_
      have hr7_a0 : r7.get .a0 + (8 : Int64).toBitVec.setWidth 32 = outPtr + 8#32 := by
        rw [hr7, hr6, hr5]
        rget_simp
        rw [hr4_keep.1]
        rfl
      refine sl_sw (old := UInt32.ofBitVec w2) (by rw [hr7_a0]; ecancel)
        (by rw [hr7_a0]; exact ha 8 (by decide)) fun d3 hd3 => ?_
      rw [hr7_a0, show r7.get .gp = o2 by rw [hr7, hr6, hr5]; rget_simp] at hd3
      have hr7_keep : r7.get .a0 = outPtr ∧ r7.get .sp = rf0.get .sp ∧ r7.get .ra = ra ∧
          r7.get .tp = u3 ∧ r7.get .x26 = u4 ∧ r7.get .x27 = u5 ∧
          r7.get .a1 = u6 ∧ r7.get .a2 = u7 ∧ r7.get .a5 = k ∧ r7.get .a4 = b2 := by
        rw [hr7, hr6, hr5]
        rget_simp
        exact ⟨hr4_keep.1, hr4_keep.2.1, hr4_keep.2.2.1, hr4_keep.2.2.2.2.1,
          hr4_keep.2.2.2.2.2.1, hr4_keep.2.2.2.2.2.2.1, hr4_keep.2.2.2.2.2.2.2.1,
          hr4_keep.2.2.2.2.2.2.2.2.1, hr4_keep.2.2.2.2.2.2.2.2.2.1, trivial⟩
      clear hr5 hr6 hr7 hr4_keep
      refine sl_sub (v := o3) (by rw [hr7_keep.2.2.2.1, hr7_keep.2.2.2.2.2.2.2.2.2]) fun r8 hr8 =>
        ?_
      refine sl_sltu (v := b3)
        (by rw [hr8]; rget_simp; rw [hr7_keep.2.2.2.1, hr7_keep.2.2.2.2.2.2.2.2.2]) fun r9 hr9 => ?_
      have hr9_a0 : r9.get .a0 + (12 : Int64).toBitVec.setWidth 32 = outPtr + 12#32 := by
        rw [hr9, hr8]
        rget_simp
        rw [hr7_keep.1]
        rfl
      refine sl_sw (old := UInt32.ofBitVec w3) (by rw [hr9_a0]; ecancel)
        (by rw [hr9_a0]; exact ha 12 (by decide)) fun d4 hd4 => ?_
      rw [hr9_a0, show r9.get .a3 = o3 by rw [hr9, hr8]; rget_simp] at hd4
      refine sl_sub (v := o4)
        (by rw [hr9, hr8]; rget_simp; rw [hr7_keep.2.2.2.2.1]) fun r10 hr10 => ?_
      refine sl_sltu (v := b4)
        (by rw [hr10, hr9, hr8]; rget_simp; rw [hr7_keep.2.2.2.2.1]) fun r11 hr11 => ?_
      have hr11_a0 : r11.get .a0 + (16 : Int64).toBitVec.setWidth 32 = outPtr + 16#32 := by
        rw [hr11, hr10, hr9, hr8]
        rget_simp
        rw [hr7_keep.1]
        rfl
      refine sl_sw (old := UInt32.ofBitVec w4) (by rw [hr11_a0]; ecancel)
        (by rw [hr11_a0]; exact ha 16 (by decide)) fun d5 hd5 => ?_
      rw [hr11_a0, show r11.get .a3 = o4 by rw [hr11, hr10]; rget_simp] at hd5
      have hr11_keep : r11.get .a0 = outPtr ∧ r11.get .sp = rf0.get .sp ∧ r11.get .ra = ra ∧
          r11.get .x27 = u5 ∧ r11.get .a1 = u6 ∧ r11.get .a2 = u7 ∧
          r11.get .a5 = k ∧ r11.get .a4 = b4 := by
        rw [hr11, hr10, hr9, hr8]
        rget_simp
        exact ⟨hr7_keep.1, hr7_keep.2.1, hr7_keep.2.2.1, hr7_keep.2.2.2.2.2.1,
          hr7_keep.2.2.2.2.2.2.1, hr7_keep.2.2.2.2.2.2.2.1, hr7_keep.2.2.2.2.2.2.2.2.1, trivial⟩
      clear hr8 hr9 hr10 hr11 hr7_keep
      refine sl_sub (v := o5) (by rw [hr11_keep.2.2.2.1, hr11_keep.2.2.2.2.2.2.2]) fun r12 hr12 =>
        ?_
      refine sl_sltu (v := b5)
        (by
          rw [hr12]; rget_simp; rw [hr11_keep.2.2.2.1, hr11_keep.2.2.2.2.2.2.2]) fun r13 hr13 => ?_
      have hr13_a0 : r13.get .a0 + (20 : Int64).toBitVec.setWidth 32 = outPtr + 20#32 := by
        rw [hr13, hr12]
        rget_simp
        rw [hr11_keep.1]
        rfl
      refine sl_sw (old := UInt32.ofBitVec w5) (by rw [hr13_a0]; ecancel)
        (by rw [hr13_a0]; exact ha 20 (by decide)) fun d6 hd6 => ?_
      rw [hr13_a0, show r13.get .a3 = o5 by rw [hr13, hr12]; rget_simp] at hd6
      refine sl_add (v := b5k)
        (by rw [hr13, hr12]; rget_simp; rw [hr11_keep.2.2.2.2.2.2.1]) fun r14 hr14 => ?_
      refine sl_sub (v := o6)
        (by rw [hr14, hr13, hr12]; rget_simp; rw [hr11_keep.2.2.2.2.1]) fun r15 hr15 => ?_
      refine sl_sltu (v := b6)
        (by rw [hr15, hr14, hr13, hr12]; rget_simp; rw [hr11_keep.2.2.2.2.1]) fun r16 hr16 => ?_
      have hr16_a0 : r16.get .a0 + (24 : Int64).toBitVec.setWidth 32 = outPtr + 24#32 := by
        rw [hr16, hr15, hr14, hr13, hr12]
        rget_simp
        rw [hr11_keep.1]
        rfl
      refine sl_sw (old := UInt32.ofBitVec w6) (by rw [hr16_a0]; ecancel)
        (by rw [hr16_a0]; exact ha 24 (by decide)) fun d7 hd7 => ?_
      rw [hr16_a0, show r16.get .a3 = o6 by rw [hr16, hr15]; rget_simp] at hd7
      refine sl_sub (v := k7)
        (by
          rw [hr16, hr15, hr14, hr13,
            hr12]; rget_simp; rw [hr11_keep.2.2.2.2.2.2.1]) fun r17 hr17 => ?_
      refine sl_add (v := o7)
        (by
          rw [hr17, hr16, hr15, hr14, hr13,
            hr12]; rget_simp; rw [hr11_keep.2.2.2.2.2.1]) fun r18 hr18 => ?_
      have hr18_a0 : r18.get .a0 + (28 : Int64).toBitVec.setWidth 32 = outPtr + 28#32 := by
        rw [hr18, hr17, hr16, hr15, hr14, hr13, hr12]
        rget_simp
        rw [hr11_keep.1]
        rfl
      refine sl_sw (old := UInt32.ofBitVec w7) (by rw [hr18_a0]; ecancel)
        (by rw [hr18_a0]; exact ha 28 (by decide)) fun d8 hd8 => ?_
      rw [hr18_a0, show r18.get .a2 = o7 by rw [hr18]; rget_simp] at hd8
      refine execStraightLineCT_nil ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩
      · rw [wordsAt8_unfold]
        ecancel
      · rw [hr18, hr17, hr16, hr15, hr14, hr13, hr12]
        rget_simp
        exact hr11_keep.1
      · rw [hr18, hr17, hr16, hr15, hr14, hr13, hr12]
        rget_simp
        exact hr11_keep.2.1
      · rw [hr18, hr17, hr16, hr15, hr14, hr13, hr12]
        rget_simp
        exact hr11_keep.2.2.1
      · rw [hr1_a0, hr3_a0, hr7_a0, hr9_a0, hr11_a0, hr13_a0, hr16_a0, hr18_a0]
        simp only [lazyFoldAddLeak, List.take, List.append_assoc, List.cons_append,
          List.nil_append]
        rfl
    · rintro ⟨⟨dF, pcF⟩, trF⟩ ⟨rfl, hdF, ha0F, hspF, hraF, htrF⟩
      exact byteStepCT_jr_done hretFd hraF hraEven
        ⟨rfl, hdF, ha0F, hspF, hraF, by
          dsimp only at htrF ⊢
          rw [htrF]
          simp only [lazyFoldAddLeak, List.take, List.append_assoc, List.cons_append,
            List.nil_append]
          rfl⟩

/-- **`.Llazy_fold_sub_reg` (`0x0008`) Exact CT & Separation Spec.** -/
theorem lazyFoldSub_ct {outPtr ra : BitVec 32} {oldWs : List (BitVec 32)} {R : Mem 32 → Prop}
    (hal : isAligned .W32 outPtr = true) (hraEven : ra.getLsbD 0 = false)
    (holdLen : oldWs.length = 8)
    (rf0 : RegFile 32) (dm0 : Mem 32) (csrs0 : CsrFile 32) (tr0 : LeakTrace 32)
    (ha0 : rf0.get .a0 = outPtr) (hra : rf0.get .ra = ra)
    (hmem : dm0 =⋆ WordsAt outPtr oldWs ⋆ R) :
    let res := lazyFoldSubWords (rf0.get .s0) (rf0.get .s1) (rf0.get .gp) (rf0.get .tp)
      (rf0.get .x26) (rf0.get .x27) (rf0.get .a1) (rf0.get .a2) (rf0.get .a5)
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x sharedFieldImg 0x0008#32)
      (fun st =>
        st.ms.pc = Int64.ofBitVec (ra.zeroExtend 64) ∧
        (st.ms.data.dmem =⋆ WordsAt outPtr res ⋆ R) ∧
        st.ms.data.regs.get .a0 = outPtr ∧
        st.ms.data.regs.get .sp = rf0.get .sp ∧
        st.ms.data.regs.get .ra = ra ∧
        st.leak = tr0 ++ lazyFoldSubLeak outPtr ra)
      ⟨⟨⟨rf0, dm0, csrs0⟩, pcAt 0x0008#32 0⟩, tr0⟩ := by
  match oldWs, holdLen with
  | [w0, w1, w2, w3, w4, w5, w6, w7], _ =>
    rw [wordsAt8_unfold] at hmem
    have hfit : (0x0008#32 : BitVec 32).toNat + 4 * sharedFieldWords.length ≤ 2 ^ 32 := by
      rw [sharedFieldWords_length]
      decide
    have hbodyChk : checkStraightLineBlock Config.rv32imc sharedFieldImg 0x0008#32
        (pcAt 0x0008#32 0) lazyFoldSubBody = true :=
      checkStraightLineBlock_of_halfStream (h0 := 0) hfit (by decide)
        (by simpa only [List.drop_zero] using checkHalfInsnStream_append_left lazyFoldSub_stream_ok)
    have hretFd : fetchDecode Config.rv32imc sharedFieldImg 0x0008#32 (pcAt 0x0008#32 0x50) =
        some (2, ⟨.JALR .x0 .ra (.int64 0)⟩) :=
      fetchDecode_of_halfStream_single (h0 := 40) hfit (by decide) (by decide +kernel)
    let u0 := rf0.get .s0
    let u1 := rf0.get .s1
    let u2 := rf0.get .gp
    let u3 := rf0.get .tp
    let u4 := rf0.get .x26
    let u5 := rf0.get .x27
    let u6 := rf0.get .a1
    let u7 := rf0.get .a2
    let k := rf0.get .a5
    let b0 : BitVec 32 := if u0.ult k then 1#32 else 0#32
    let o0 := u0 - k
    let b1 : BitVec 32 := if u1.ult b0 then 1#32 else 0#32
    let o1 := u1 - b0
    let b2 : BitVec 32 := if u2.ult b1 then 1#32 else 0#32
    let o2 := u2 - b1
    let c2 := k - b2
    let o3 := u3 + c2
    let c3 : BitVec 32 := if o3.ult c2 then 1#32 else 0#32
    let o4 := u4 + c3
    let c4 : BitVec 32 := if o4.ult c3 then 1#32 else 0#32
    let o5 := u5 + c4
    let c5 : BitVec 32 := if o5.ult c4 then 1#32 else 0#32
    let c5k := c5 + k
    let o6 := u6 + c5k
    let c6 : BitVec 32 := if o6.ult c5k then 1#32 else 0#32
    let k7 := c6 - k
    let o7 := u7 + k7
    have ha : ∀ j : Nat, j % 4 = 0 → isAligned .W32 (outPtr + BitVec.ofNat 32 j) = true :=
      fun j hj => isAligned_w32_add hal j hj
    refine eventually_trans _ _ _ _ (straightLineBlock_sound (cfg := Config.rv32imc) hbodyChk
      (Q := fun st =>
        st.ms.pc = pcAt 0x0008#32 0x50 ∧
        (st.ms.data.dmem =⋆ WordsAt outPtr [o0, o1, o2, o3, o4, o5, o6, o7] ⋆ R) ∧
        st.ms.data.regs.get .a0 = outPtr ∧
        st.ms.data.regs.get .sp = rf0.get .sp ∧
        st.ms.data.regs.get .ra = ra ∧
        st.leak = tr0 ++ (lazyFoldSubLeak outPtr ra).take 34) ?_) ?_
    · unfold lazyFoldSubBody
      refine sl_sltu (v := b0) rfl fun r1 hr1 => ?_
      refine sl_sub (v := o0) (by rw [hr1]; rget_simp; rfl) fun r2 hr2 => ?_
      have hr2_a0 : r2.get .a0 + (0 : Int64).toBitVec.setWidth 32 = outPtr := by
        rw [hr2, hr1]
        rget_simp
        rw [ha0, show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl, BitVec.add_zero]
      refine sl_sw (old := UInt32.ofBitVec w0) (by rw [hr2_a0]; ecancel) (by rw [hr2_a0]; exact hal)
        fun d1 hd1 => ?_
      rw [hr2_a0, show r2.get .s0 = o0 by rw [hr2]; rget_simp] at hd1
      refine sl_sltu (v := b1) (by rw [hr2, hr1]; rget_simp; rfl) fun r3 hr3 => ?_
      refine sl_sub (v := o1) (by rw [hr3, hr2, hr1]; rget_simp; rfl) fun r4 hr4 => ?_
      have hr4_a0 : r4.get .a0 + (4 : Int64).toBitVec.setWidth 32 = outPtr + 4#32 := by
        rw [hr4, hr3, hr2, hr1]
        rget_simp
        rw [ha0]
        rfl
      refine sl_sw (old := UInt32.ofBitVec w1) (by rw [hr4_a0]; ecancel)
        (by rw [hr4_a0]; exact ha 4 (by decide)) fun d2 hd2 => ?_
      rw [hr4_a0, show r4.get .s1 = o1 by rw [hr4]; rget_simp] at hd2
      have hr4_keep : r4.get .a0 = outPtr ∧ r4.get .sp = rf0.get .sp ∧ r4.get .ra = ra ∧
          r4.get .gp = u2 ∧ r4.get .tp = u3 ∧ r4.get .x26 = u4 ∧ r4.get .x27 = u5 ∧
          r4.get .a1 = u6 ∧ r4.get .a2 = u7 ∧ r4.get .a5 = k ∧ r4.get .a3 = b1 := by
        rw [hr4, hr3, hr2, hr1]
        rget_simp
        exact ⟨ha0, trivial, hra, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩
      clear hr1 hr2 hr3 hr4
      refine sl_sltu (v := b2)
        (by rw [hr4_keep.2.2.2.1, hr4_keep.2.2.2.2.2.2.2.2.2.2]) fun r5 hr5 => ?_
      refine sl_sub (v := o2)
        (by
          rw [hr5]; rget_simp; rw [hr4_keep.2.2.2.1, hr4_keep.2.2.2.2.2.2.2.2.2.2]) fun r6 hr6 => ?_
      refine sl_sub (v := c2)
        (by rw [hr6, hr5]; rget_simp; rw [hr4_keep.2.2.2.2.2.2.2.2.2.1]) fun r7 hr7 => ?_
      have hr7_a0 : r7.get .a0 + (8 : Int64).toBitVec.setWidth 32 = outPtr + 8#32 := by
        rw [hr7, hr6, hr5]
        rget_simp
        rw [hr4_keep.1]
        rfl
      refine sl_sw (old := UInt32.ofBitVec w2) (by rw [hr7_a0]; ecancel)
        (by rw [hr7_a0]; exact ha 8 (by decide)) fun d3 hd3 => ?_
      rw [hr7_a0, show r7.get .gp = o2 by rw [hr7, hr6]; rget_simp] at hd3
      have hr7_keep : r7.get .a0 = outPtr ∧ r7.get .sp = rf0.get .sp ∧ r7.get .ra = ra ∧
          r7.get .tp = u3 ∧ r7.get .x26 = u4 ∧ r7.get .x27 = u5 ∧
          r7.get .a1 = u6 ∧ r7.get .a2 = u7 ∧ r7.get .a5 = k ∧ r7.get .a4 = c2 := by
        rw [hr7, hr6, hr5]
        rget_simp
        exact ⟨hr4_keep.1, hr4_keep.2.1, hr4_keep.2.2.1, hr4_keep.2.2.2.2.1,
          hr4_keep.2.2.2.2.2.1, hr4_keep.2.2.2.2.2.2.1, hr4_keep.2.2.2.2.2.2.2.1,
          hr4_keep.2.2.2.2.2.2.2.2.1, hr4_keep.2.2.2.2.2.2.2.2.2.1, trivial⟩
      clear hr5 hr6 hr7 hr4_keep
      refine sl_add (v := o3) (by rw [hr7_keep.2.2.2.1, hr7_keep.2.2.2.2.2.2.2.2.2]) fun r8 hr8 =>
        ?_
      refine sl_sltu (v := c3)
        (by rw [hr8]; rget_simp; rw [hr7_keep.2.2.2.2.2.2.2.2.2]) fun r9 hr9 => ?_
      have hr9_a0 : r9.get .a0 + (12 : Int64).toBitVec.setWidth 32 = outPtr + 12#32 := by
        rw [hr9, hr8]
        rget_simp
        rw [hr7_keep.1]
        rfl
      refine sl_sw (old := UInt32.ofBitVec w3) (by rw [hr9_a0]; ecancel)
        (by rw [hr9_a0]; exact ha 12 (by decide)) fun d4 hd4 => ?_
      rw [hr9_a0, show r9.get .a3 = o3 by rw [hr9, hr8]; rget_simp] at hd4
      refine sl_add (v := o4)
        (by rw [hr9, hr8]; rget_simp; rw [hr7_keep.2.2.2.2.1]) fun r10 hr10 => ?_
      refine sl_sltu (v := c4) (by rw [hr10, hr9]; rget_simp; rfl) fun r11 hr11 => ?_
      have hr11_a0 : r11.get .a0 + (16 : Int64).toBitVec.setWidth 32 = outPtr + 16#32 := by
        rw [hr11, hr10, hr9, hr8]
        rget_simp
        rw [hr7_keep.1]
        rfl
      refine sl_sw (old := UInt32.ofBitVec w4) (by rw [hr11_a0]; ecancel)
        (by rw [hr11_a0]; exact ha 16 (by decide)) fun d5 hd5 => ?_
      rw [hr11_a0, show r11.get .a3 = o4 by rw [hr11, hr10]; rget_simp] at hd5
      have hr11_keep : r11.get .a0 = outPtr ∧ r11.get .sp = rf0.get .sp ∧ r11.get .ra = ra ∧
          r11.get .x27 = u5 ∧ r11.get .a1 = u6 ∧ r11.get .a2 = u7 ∧
          r11.get .a5 = k ∧ r11.get .a4 = c4 := by
        rw [hr11, hr10, hr9, hr8]
        rget_simp
        exact ⟨hr7_keep.1, hr7_keep.2.1, hr7_keep.2.2.1, hr7_keep.2.2.2.2.2.1,
          hr7_keep.2.2.2.2.2.2.1, hr7_keep.2.2.2.2.2.2.2.1, hr7_keep.2.2.2.2.2.2.2.2.1, trivial⟩
      clear hr8 hr9 hr10 hr11 hr7_keep
      refine sl_add (v := o5) (by rw [hr11_keep.2.2.2.1, hr11_keep.2.2.2.2.2.2.2]) fun r12 hr12 =>
        ?_
      refine sl_sltu (v := c5)
        (by rw [hr12]; rget_simp; rw [hr11_keep.2.2.2.2.2.2.2]) fun r13 hr13 => ?_
      have hr13_a0 : r13.get .a0 + (20 : Int64).toBitVec.setWidth 32 = outPtr + 20#32 := by
        rw [hr13, hr12]
        rget_simp
        rw [hr11_keep.1]
        rfl
      refine sl_sw (old := UInt32.ofBitVec w5) (by rw [hr13_a0]; ecancel)
        (by rw [hr13_a0]; exact ha 20 (by decide)) fun d6 hd6 => ?_
      rw [hr13_a0, show r13.get .a3 = o5 by rw [hr13, hr12]; rget_simp] at hd6
      refine sl_add (v := c5k)
        (by rw [hr13, hr12]; rget_simp; rw [hr11_keep.2.2.2.2.2.2.1]) fun r14 hr14 => ?_
      refine sl_add (v := o6)
        (by rw [hr14, hr13, hr12]; rget_simp; rw [hr11_keep.2.2.2.2.1]) fun r15 hr15 => ?_
      refine sl_sltu (v := c6) (by rw [hr15, hr14]; rget_simp; rfl) fun r16 hr16 => ?_
      have hr16_a0 : r16.get .a0 + (24 : Int64).toBitVec.setWidth 32 = outPtr + 24#32 := by
        rw [hr16, hr15, hr14, hr13, hr12]
        rget_simp
        rw [hr11_keep.1]
        rfl
      refine sl_sw (old := UInt32.ofBitVec w6) (by rw [hr16_a0]; ecancel)
        (by rw [hr16_a0]; exact ha 24 (by decide)) fun d7 hd7 => ?_
      rw [hr16_a0, show r16.get .a3 = o6 by rw [hr16, hr15]; rget_simp] at hd7
      refine sl_sub (v := k7)
        (by
          rw [hr16, hr15, hr14, hr13,
            hr12]; rget_simp; rw [hr11_keep.2.2.2.2.2.2.1]) fun r17 hr17 => ?_
      refine sl_add (v := o7)
        (by
          rw [hr17, hr16, hr15, hr14, hr13,
            hr12]; rget_simp; rw [hr11_keep.2.2.2.2.2.1]) fun r18 hr18 => ?_
      have hr18_a0 : r18.get .a0 + (28 : Int64).toBitVec.setWidth 32 = outPtr + 28#32 := by
        rw [hr18, hr17, hr16, hr15, hr14, hr13, hr12]
        rget_simp
        rw [hr11_keep.1]
        rfl
      refine sl_sw (old := UInt32.ofBitVec w7) (by rw [hr18_a0]; ecancel)
        (by rw [hr18_a0]; exact ha 28 (by decide)) fun d8 hd8 => ?_
      rw [hr18_a0, show r18.get .a2 = o7 by rw [hr18]; rget_simp] at hd8
      refine execStraightLineCT_nil ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩
      · rw [wordsAt8_unfold]
        ecancel
      · rw [hr18, hr17, hr16, hr15, hr14, hr13, hr12]
        rget_simp
        exact hr11_keep.1
      · rw [hr18, hr17, hr16, hr15, hr14, hr13, hr12]
        rget_simp
        exact hr11_keep.2.1
      · rw [hr18, hr17, hr16, hr15, hr14, hr13, hr12]
        rget_simp
        exact hr11_keep.2.2.1
      · rw [hr2_a0, hr4_a0, hr7_a0, hr9_a0, hr11_a0, hr13_a0, hr16_a0, hr18_a0]
        simp only [lazyFoldSubLeak, List.take, List.append_assoc, List.cons_append,
          List.nil_append]
        rfl
    · rintro ⟨⟨dF, pcF⟩, trF⟩ ⟨rfl, hdF, ha0F, hspF, hraF, htrF⟩
      exact byteStepCT_jr_done hretFd hraF hraEven
        ⟨rfl, hdF, ha0F, hspF, hraF, by
          dsimp only at htrF ⊢
          rw [htrF]
          simp only [lazyFoldSubLeak, List.take, List.append_assoc, List.cons_append,
            List.nil_append]
          rfl⟩

/-- **`.Llazy_load8` (`0x005a`) Exact CT Spec:**
Loads 8 words `[w0..w7]` from `a0` into `(s0, s1, gp, tp, x26, x27, a1, a2)`, preserves
`dmem` and `{ra, sp, t0, t1, t2, a0}`, and jumps to `t2`. -/
theorem lazyLoad8_ct {ptr t2 : BitVec 32} {ws : List (BitVec 32)} {R : Mem 32 → Prop}
    (hal : isAligned .W32 ptr = true) (ht2Even : t2.getLsbD 0 = false)
    (hlen : ws.length = 8)
    (rf0 : RegFile 32) (dm0 : Mem 32) (csrs0 : CsrFile 32) (tr0 : LeakTrace 32)
    (ha0 : rf0.get .a0 = ptr) (ht2 : rf0.get .t2 = t2)
    (hmem : dm0 =⋆ WordsAt ptr ws ⋆ R) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x sharedFieldImg 0x0008#32)
      (fun st =>
        st.ms.pc = Int64.ofBitVec (t2.zeroExtend 64) ∧
        st.ms.data.dmem = dm0 ∧
        st.ms.data.regs.get .s0 = ws.getD 0 0#32 ∧
        st.ms.data.regs.get .s1 = ws.getD 1 0#32 ∧
        st.ms.data.regs.get .gp = ws.getD 2 0#32 ∧
        st.ms.data.regs.get .tp = ws.getD 3 0#32 ∧
        st.ms.data.regs.get .x26 = ws.getD 4 0#32 ∧
        st.ms.data.regs.get .x27 = ws.getD 5 0#32 ∧
        st.ms.data.regs.get .a1 = ws.getD 6 0#32 ∧
        st.ms.data.regs.get .a2 = ws.getD 7 0#32 ∧
        st.ms.data.regs.get .a0 = ptr ∧
        st.ms.data.regs.get .sp = rf0.get .sp ∧
        st.ms.data.regs.get .ra = rf0.get .ra ∧
        st.ms.data.regs.get .t0 = rf0.get .t0 ∧
        st.leak = tr0 ++ lazyLoad8Leak ptr t2)
      ⟨⟨⟨rf0, dm0, csrs0⟩, pcAt 0x0008#32 0x52⟩, tr0⟩ := by
  match ws, hlen with
  | [w0, w1, w2, w3, w4, w5, w6, w7], _ =>
    rw [wordsAt8_unfold] at hmem
    have hfit : (0x0008#32 : BitVec 32).toNat + 4 * sharedFieldWords.length ≤ 2 ^ 32 := by
      rw [sharedFieldWords_length]
      decide
    have hbodyChk : checkStraightLineBlock Config.rv32imc sharedFieldImg 0x0008#32
        (pcAt 0x0008#32 0x52) lazyLoad8Body = true :=
      checkStraightLineBlock_of_halfStream (h0 := 41) hfit (by decide)
        (checkHalfInsnStream_append_left lazyLoad8_stream_ok)
    have hretFd : fetchDecode Config.rv32imc sharedFieldImg 0x0008#32 (pcAt 0x0008#32 0x6a) =
        some (2, ⟨.JALR .x0 .t2 (.int64 0)⟩) :=
      fetchDecode_of_halfStream_single (h0 := 53) hfit (by decide) (by decide +kernel)
    have ha : ∀ j : Nat, j % 4 = 0 → isAligned .W32 (ptr + BitVec.ofNat 32 j) = true :=
      fun j hj => isAligned_w32_add hal j hj
    refine eventually_trans _ _ _ _ (straightLineBlock_sound (cfg := Config.rv32imc) hbodyChk
      (Q := fun st =>
        st.ms.pc = pcAt 0x0008#32 0x6a ∧ st.ms.data.dmem = dm0 ∧
        st.ms.data.regs.get .s0 = w0 ∧ st.ms.data.regs.get .s1 = w1 ∧
        st.ms.data.regs.get .gp = w2 ∧ st.ms.data.regs.get .tp = w3 ∧
        st.ms.data.regs.get .x26 = w4 ∧ st.ms.data.regs.get .x27 = w5 ∧
        st.ms.data.regs.get .a1 = w6 ∧ st.ms.data.regs.get .a2 = w7 ∧
        st.ms.data.regs.get .a0 = ptr ∧ st.ms.data.regs.get .sp = rf0.get .sp ∧
        st.ms.data.regs.get .ra = rf0.get .ra ∧ st.ms.data.regs.get .t0 = rf0.get .t0 ∧
        st.ms.data.regs.get .t2 = t2 ∧
        st.leak = tr0 ++ (lazyLoad8Leak ptr t2).take 17) ?_) ?_
    · unfold lazyLoad8Body
      have h0 : rf0.get .a0 + (0 : Int64).toBitVec.setWidth 32 = ptr := by
        rw [ha0, show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl, BitVec.add_zero]
      refine sl_lw (v := w0) (by rw [h0]; ecancel) (by rw [h0]; exact hal) fun r1 hr1 => ?_
      have h1 : r1.get .a0 + (4 : Int64).toBitVec.setWidth 32 = ptr + 4#32 := by
        rw [hr1]; rget_simp; rw [ha0]; rfl
      refine sl_lw (v := w1) (by rw [h1]; ecancel)
        (by rw [h1]; exact ha 4 (by decide)) fun r2 hr2 => ?_
      have h2 : r2.get .a0 + (8 : Int64).toBitVec.setWidth 32 = ptr + 8#32 := by
        rw [hr2, hr1]; rget_simp; rw [ha0]; rfl
      refine sl_lw (v := w2) (by rw [h2]; ecancel)
        (by rw [h2]; exact ha 8 (by decide)) fun r3 hr3 => ?_
      have h3 : r3.get .a0 + (12 : Int64).toBitVec.setWidth 32 = ptr + 12#32 := by
        rw [hr3, hr2, hr1]; rget_simp; rw [ha0]; rfl
      refine sl_lw (v := w3) (by rw [h3]; ecancel)
        (by rw [h3]; exact ha 12 (by decide)) fun r4 hr4 => ?_
      have h4 : r4.get .a0 + (20 : Int64).toBitVec.setWidth 32 = ptr + 20#32 := by
        rw [hr4, hr3, hr2, hr1]; rget_simp; rw [ha0]; rfl
      refine sl_lw (v := w5) (by rw [h4]; ecancel)
        (by rw [h4]; exact ha 20 (by decide)) fun r5 hr5 => ?_
      refine sl_add (v := w5) (by rw [hr5]; rget_simp) fun r6 hr6 => ?_
      have h6 : r6.get .a0 + (16 : Int64).toBitVec.setWidth 32 = ptr + 16#32 := by
        rw [hr6, hr5, hr4, hr3, hr2, hr1]; rget_simp; rw [ha0]; rfl
      refine sl_lw (v := w4) (by rw [h6]; ecancel)
        (by rw [h6]; exact ha 16 (by decide)) fun r7 hr7 => ?_
      have h7 : r7.get .a0 + (24 : Int64).toBitVec.setWidth 32 = ptr + 24#32 := by
        rw [hr7, hr6, hr5, hr4, hr3, hr2, hr1]; rget_simp; rw [ha0]; rfl
      refine sl_lw (v := w6) (by rw [h7]; ecancel)
        (by rw [h7]; exact ha 24 (by decide)) fun r8 hr8 => ?_
      have h8 : r8.get .a0 + (28 : Int64).toBitVec.setWidth 32 = ptr + 28#32 := by
        rw [hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1]; rget_simp; rw [ha0]; rfl
      refine sl_lw (v := w7) (by rw [h8]; ecancel)
        (by rw [h8]; exact ha 28 (by decide)) fun r9 hr9 => ?_
      refine execStraightLineCT_nil ⟨rfl, rfl,
        (by rw [hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1]; rget_simp),
        (by rw [hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1]; rget_simp),
        (by rw [hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1]; rget_simp),
        (by rw [hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1]; rget_simp),
        (by rw [hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1]; rget_simp),
        (by rw [hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1]; rget_simp),
        (by rw [hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1]; rget_simp),
        (by rw [hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1]; rget_simp),
        (by rw [hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1]; rget_simp; exact ha0),
        (by rw [hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1]; rget_simp),
        (by rw [hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1]; rget_simp),
        (by rw [hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1]; rget_simp),
        (by rw [hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1]; rget_simp; exact ht2), ?_⟩
      rw [h0, h1, h2, h3, h4, h6, h7, h8]
      simp only [lazyLoad8Leak, List.take, List.append_assoc, List.cons_append, List.nil_append]
      rfl
    · rintro ⟨⟨dF, pcF⟩, trF⟩ ⟨rfl, hdF, hs0, hs1, hgp, htp, h26, h27, ha1, ha2, ha0F, hspF, hraF,
        ht0F, ht2F, htrF⟩
      exact byteStepCT_jr_done hretFd ht2F ht2Even
        ⟨rfl, hdF, hs0, hs1, hgp, htp, h26, h27, ha1, ha2, ha0F, hspF, hraF, ht0F, by
          dsimp only at htrF ⊢
          rw [htrF]
          simp only [lazyLoad8Leak, List.take, List.append_assoc, List.cons_append, List.nil_append]
          rfl⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa4Bio.C23
