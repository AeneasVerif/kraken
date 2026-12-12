/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0Ed25519NafProof
public import LeanQbe.T.Examples.Crypto.Sha512.Spec

/-!
# Pure Arithmetic, `.rodata`, & SHA-512 Padding Bridges for `VerifyingKey::verify_raw` Prep
(`LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0Ed25519VerifyRawPrepMath`)

Strictly `<= std3` (`[propext, Classical.choice, Quot.sound]`), zero-`sorry`, zero-`native_decide`,
zero-`bv_decide` pure mathematical and `.rodata` bridge lemmas supporting the top half of
`VerifyingKey::verify_raw` (`0x6001_2cfe..0x6001_3490`) on `bao1x-boot0.img`:

1. **Certified `.rodata` Bridges:** `RODATA_ED25519PH_DOM_OFF` (`0x6001_4624`),
   `RODATA_SCALAR29_R_OFF` (`0x6001_67e8`), `RODATA_SCALAR29_RR_OFF` (`0x6001_680c`), and
   `RODATA_BASEPOINT_X_OFF` (`0x6001_6880`, 160-byte `ExtPointRegion` = `edPointBase`).
2. **Wide 64-Byte `Scalar::from_bytes_mod_order_wide` Algebra:** exact 16-word → `(lo, hi)`
   radix-`2^29` limb unpack (`scalarWideLoLimbs`, `scalarWideHiLimbs`), Montgomery cancellation
   using explicit `R_inv`, 9-limb carry-propagating addition, and `sub_l` proving
   `scalar29Val h_red = leBytesToNat h_bytes % edL < edL` with limb 8 `< 2^24`.
3. **SHA-512 128-Bit Bit-Length Byte-Swap & Streaming Padding Equivalence:** exact 53-instruction
   formula (`sha512BitLenBswap`) matching `Sha512.Spec.u128ToBytesBE (8 * len)` and streaming
   block concatenation equivalence to `Sha512.Spec.sha512Pad`.
4. **Curve Negation & NAF-5 Lookup Table Congruence:** `nafTable5EntryOk_mod_congr` lifting
   mod-`p25519` coordinate negation (`Fe2625::neg` on `X` and `T`) to `edPointNeg A`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 550

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0

open Kraken.RISCV
open LeanQbe.T.Examples.Crypto.Ed25519
open LeanQbe.T.Examples.Crypto.Sha512.Spec

public section

/-! ## 1. Certified `.rodata` Constants & Separation Bridges -/

@[expose] def roDomB : Nat → UInt8 := fun i => ed25519phDomStr.getD i 0
@[expose] def roScalarRW : Nat → BitVec 32 := fun i => boot0U32At (RODATA_SCALAR29_R_OFF + 4 * i)
@[expose] def roScalarRRW : Nat → BitVec 32 := fun i => boot0U32At (RODATA_SCALAR29_RR_OFF + 4 * i)
@[expose] def roBpXW : Nat → BitVec 32 := fun i => boot0U32At (RODATA_BASEPOINT_X_OFF + 4 * i)
@[expose] def roBpYW : Nat → BitVec 32 := fun i => boot0U32At (RODATA_BASEPOINT_Y_OFF + 4 * i)
@[expose] def roBpZW : Nat → BitVec 32 := fun i => boot0U32At (RODATA_BASEPOINT_Z_OFF + 4 * i)
@[expose] def roBpTW : Nat → BitVec 32 := fun i => boot0U32At (RODATA_BASEPOINT_T_OFF + 4 * i)

theorem rodata_ed25519ph_dom_eq_byte :
    (CryptoRegionV2.rodata RODATA_ED25519PH_DOM_OFF 32).asSep =
      (CryptoRegionV2.byte 0x6001_4624#32 32 roDomB).asSep := by
  unfold CryptoRegionV2.asSep CryptoRegionV2.toBytes CryptoRegionV2.base roDomB; dsimp only
  exact congrArg (fun bs : List UInt8 => Eq (bs.At 0x6001_4624#32)) (by decide)

theorem rodata_scalarR_eq_word :
    (CryptoRegionV2.rodata RODATA_SCALAR29_R_OFF 36).asSep =
      (CryptoRegionV2.word 0x6001_67e8#32 9 roScalarRW).asSep := by
  unfold CryptoRegionV2.asSep CryptoRegionV2.toBytes CryptoRegionV2.base roScalarRW; dsimp only
  exact congrArg (fun bs : List UInt8 => Eq (bs.At 0x6001_67e8#32)) (by decide)

theorem rodata_scalarRR_eq_word :
    (CryptoRegionV2.rodata RODATA_SCALAR29_RR_OFF 36).asSep =
      (CryptoRegionV2.word 0x6001_680c#32 9 roScalarRRW).asSep := by
  unfold CryptoRegionV2.asSep CryptoRegionV2.toBytes CryptoRegionV2.base roScalarRRW; dsimp only
  exact congrArg (fun bs : List UInt8 => Eq (bs.At 0x6001_680c#32)) (by decide)

theorem rodata_basepoint_eq_ext :
    (CryptoRegionV2.rodata RODATA_BASEPOINT_X_OFF 160).asSep =
      ExtPointRegion 0x6001_6880#32 roBpXW roBpYW roBpZW roBpTW := by
  have hW : (CryptoRegionV2.rodata RODATA_BASEPOINT_X_OFF 160).asSep =
      (CryptoRegionV2.word 0x6001_6880#32 40
        (fun i => boot0U32At (RODATA_BASEPOINT_X_OFF + 4 * i))).asSep := by
    unfold CryptoRegionV2.asSep CryptoRegionV2.toBytes CryptoRegionV2.base; dsimp only
    exact congrArg (fun bs : List UInt8 => Eq (bs.At 0x6001_6880#32)) (by decide)
  rw [hW, word40_eq_extPointRegion]; unfold ExtPointRegion roBpXW roBpYW roBpZW roBpTW
  rw [wordRegionV2_congr 0x6001_6880#32 10
        (fun i => boot0U32At (RODATA_BASEPOINT_X_OFF + 4 * i))
        (fun i => boot0U32At (RODATA_BASEPOINT_X_OFF + 4 * i)) (fun _ _ => rfl),
      wordRegionV2_congr (0x6001_6880#32 + 40#32) 10
        (fun i => boot0U32At (RODATA_BASEPOINT_X_OFF + 4 * (10 + i)))
        (fun i => boot0U32At (RODATA_BASEPOINT_Y_OFF + 4 * i)) (fun i _ => congrArg boot0U32At (by
          dsimp only [RODATA_BASEPOINT_X_OFF, RODATA_BASEPOINT_Y_OFF]; omega)),
      wordRegionV2_congr (0x6001_6880#32 + 80#32) 10
        (fun i => boot0U32At (RODATA_BASEPOINT_X_OFF + 4 * (20 + i)))
        (fun i => boot0U32At (RODATA_BASEPOINT_Z_OFF + 4 * i)) (fun i _ => congrArg boot0U32At (by
          dsimp only [RODATA_BASEPOINT_X_OFF, RODATA_BASEPOINT_Z_OFF]; omega)),
      wordRegionV2_congr (0x6001_6880#32 + 120#32) 10
        (fun i => boot0U32At (RODATA_BASEPOINT_X_OFF + 4 * (30 + i)))
        (fun i => boot0U32At (RODATA_BASEPOINT_T_OFF + 4 * i)) (fun i _ => congrArg boot0U32At (by
          dsimp only [RODATA_BASEPOINT_X_OFF, RODATA_BASEPOINT_T_OFF]; omega))]

private theorem bnd9_of_limbs (w : Nat → BitVec 32) (B : Nat)
    (h0 : (w 0).toNat < B) (h1 : (w 1).toNat < B) (h2 : (w 2).toNat < B)
    (h3 : (w 3).toNat < B) (h4 : (w 4).toNat < B) (h5 : (w 5).toNat < B)
    (h6 : (w 6).toNat < B) (h7 : (w 7).toNat < B) (h8 : (w 8).toNat < B) :
    ∀ i < 9, (w i).toNat < B := by
  intro i hi
  match i with
  | 0 => exact h0 | 1 => exact h1 | 2 => exact h2 | 3 => exact h3 | 4 => exact h4
  | 5 => exact h5 | 6 => exact h6 | 7 => exact h7 | 8 => exact h8 | _ + 9 => omega

private theorem feBnd_of_limbs (w : Nat → BitVec 32) (B : Nat)
    (h0 : (w 0).toNat < B) (h1 : (w 1).toNat < B) (h2 : (w 2).toNat < B)
    (h3 : (w 3).toNat < B) (h4 : (w 4).toNat < B) (h5 : (w 5).toNat < B)
    (h6 : (w 6).toNat < B) (h7 : (w 7).toNat < B) (h8 : (w 8).toNat < B)
    (h9 : (w 9).toNat < B) : Fe2625Bnd B w := by
  intro i hi
  match i with
  | 0 => exact h0 | 1 => exact h1 | 2 => exact h2 | 3 => exact h3 | 4 => exact h4
  | 5 => exact h5 | 6 => exact h6 | 7 => exact h7 | 8 => exact h8 | 9 => exact h9
  | _ + 10 => omega

theorem rodata_scalarR_bnd : ∀ i < 9, (roScalarRW i).toNat < 2 ^ 29 :=
  bnd9_of_limbs roScalarRW (2 ^ 29)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

theorem rodata_scalarRR_bnd : ∀ i < 9, (roScalarRRW i).toNat < 2 ^ 29 :=
  bnd9_of_limbs roScalarRRW (2 ^ 29)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

theorem rodata_scalarR_val :
    scalar29Val (fun i => roScalarRW i.val) = 2 ^ 261 % edL :=
  bao1xBoot0_ed25519_rodata_exact.2.2.2.2.2.2.2.1

theorem rodata_scalarRR_val :
    scalar29Val (fun i => roScalarRRW i.val) = 2 ^ 522 % edL :=
  bao1xBoot0_ed25519_rodata_exact.2.2.2.2.2.2.2.2

theorem rodata_basepoint_bnds :
    Fe2625Bnd (2 ^ 26) roBpXW ∧ Fe2625Bnd (2 ^ 26) roBpYW ∧
    Fe2625Bnd (2 ^ 26) roBpZW ∧ Fe2625Bnd (2 ^ 26) roBpTW :=
  ⟨feBnd_of_limbs roBpXW (2 ^ 26) (by decide) (by decide) (by decide) (by decide) (by decide)
     (by decide) (by decide) (by decide) (by decide) (by decide),
   feBnd_of_limbs roBpYW (2 ^ 26) (by decide) (by decide) (by decide) (by decide) (by decide)
     (by decide) (by decide) (by decide) (by decide) (by decide),
   feBnd_of_limbs roBpZW (2 ^ 26) (by decide) (by decide) (by decide) (by decide) (by decide)
     (by decide) (by decide) (by decide) (by decide) (by decide),
   feBnd_of_limbs roBpTW (2 ^ 26) (by decide) (by decide) (by decide) (by decide) (by decide)
     (by decide) (by decide) (by decide) (by decide) (by decide)⟩

theorem rodata_basepoint_val :
    ExtPoint.mk (feVal roBpXW) (feVal roBpYW) (feVal roBpZW) (feVal roBpTW) = edPointBase :=
  bao1xBoot0_ed25519_rodata_exact.2.2.2.2.2.1


/-! ## 2. Wide 64-Byte `Scalar::from_bytes_mod_order_wide` Unpack & Montgomery Reduction -/

/-- Exact 9 low radix-`2^29` limbs extracted by `0x6001_31a0..0x6001_3294` from 16 `u32` words. -/
@[expose] def scalarWideLoLimbs (w : Nat → BitVec 32) : Nat → BitVec 32
  | 0 => w 0 &&& 0x1fffffff#32
  | 1 => ((w 1 <<< 3) ||| (w 0 >>> 29)) &&& 0x1fffffff#32
  | 2 => ((w 2 <<< 6) ||| (w 1 >>> 26)) &&& 0x1fffffff#32
  | 3 => ((w 3 <<< 9) ||| (w 2 >>> 23)) &&& 0x1fffffff#32
  | 4 => ((w 4 <<< 12) ||| (w 3 >>> 20)) &&& 0x1fffffff#32
  | 5 => ((w 5 <<< 15) ||| (w 4 >>> 17)) &&& 0x1fffffff#32
  | 6 => ((w 6 <<< 18) ||| (w 5 >>> 14)) &&& 0x1fffffff#32
  | 7 => ((w 6 >>> 11) ||| (w 7 <<< 21)) &&& 0x1fffffff#32
  | 8 => ((w 8 <<< 24) ||| (w 7 >>> 8)) &&& 0x1fffffff#32
  | _ => 0#32

/-- Exact 9 high radix-`2^29` limbs extracted by `0x6001_31f8..0x6001_32da` from 16 `u32` words. -/
@[expose] def scalarWideHiLimbs (w : Nat → BitVec 32) : Nat → BitVec 32
  | 0 => ((w 9 <<< 27) ||| (w 8 >>> 5)) &&& 0x1fffffff#32
  | 1 => (w 9 <<< 1) >>> 3
  | 2 => ((w 10 <<< 1) ||| (w 9 >>> 31)) &&& 0x1fffffff#32
  | 3 => ((w 10 >>> 28) ||| (w 11 <<< 4)) &&& 0x1fffffff#32
  | 4 => ((w 12 <<< 7) ||| (w 11 >>> 25)) &&& 0x1fffffff#32
  | 5 => ((w 13 <<< 10) ||| (w 12 >>> 22)) &&& 0x1fffffff#32
  | 6 => ((w 14 <<< 13) ||| (w 13 >>> 19)) &&& 0x1fffffff#32
  | 7 => ((w 14 >>> 16) ||| (w 15 <<< 16)) &&& 0x1fffffff#32
  | 8 => w 15 >>> 13
  | _ => 0#32

/-- Value of 16 consecutive little-endian 32-bit words as a 512-bit `Nat`. -/
@[expose] def leWords16ToNat (w : Nat → BitVec 32) : Nat :=
  (w 0).toNat + (w 1).toNat * 2 ^ 32 + (w 2).toNat * 2 ^ 64 + (w 3).toNat * 2 ^ 96 +
  (w 4).toNat * 2 ^ 128 + (w 5).toNat * 2 ^ 160 + (w 6).toNat * 2 ^ 192 +
  (w 7).toNat * 2 ^ 224 + (w 8).toNat * 2 ^ 256 + (w 9).toNat * 2 ^ 288 +
  (w 10).toNat * 2 ^ 320 + (w 11).toNat * 2 ^ 352 + (w 12).toNat * 2 ^ 384 +
  (w 13).toNat * 2 ^ 416 + (w 14).toNat * 2 ^ 448 + (w 15).toNat * 2 ^ 480

private theorem bv32_and_m29_toNat (x : BitVec 32) :
    (x &&& 0x1fffffff#32).toNat = x.toNat % 2 ^ 29 := by
  rw [BitVec.toNat_and, show (0x1fffffff#32 : BitVec 32).toNat = 2 ^ 29 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]

private theorem bv32_and_m29_lt (x : BitVec 32) : (x &&& 0x1fffffff#32).toNat < 2 ^ 29 := by
  rw [bv32_and_m29_toNat]; exact Nat.mod_lt _ (by decide)

private theorem nat_testBit_div_pow2 (n k i : Nat) :
    (n / 2 ^ k).testBit i = n.testBit (i + k) := by
  rw [← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight, Nat.add_comm]

private theorem nat_or_add_shift {a b s : Nat} (ha : a < 2 ^ s) :
    (b * 2 ^ s ||| a) = a + b * 2 ^ s := by
  have hAnd : (b * 2 ^ s) &&& a = 0 := by
    apply Nat.eq_of_testBit_eq; intro i
    rw [Nat.testBit_and, Nat.zero_testBit]
    by_cases hi : i < s
    · rw [Nat.mul_comm, Nat.testBit_two_pow_mul]; simp [show ¬(s ≤ i) by omega]
    · have ha0 : a.testBit i = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) (by omega)))
      simp [ha0]
  have hOr : ∀ x y : Nat, x &&& y = 0 → (x ||| y) = x + y := by
    intro x
    induction x using Nat.strongRecOn with
    | ind x ih =>
      intro y h0
      by_cases hx : x = 0
      · subst hx; simp
      · have hMod : x % 2 = 0 ∨ y % 2 = 0 := by
          have hb := congrArg (fun n => n.testBit 0) h0
          rw [Nat.testBit_and, Nat.zero_testBit] at hb
          simp only [Nat.testBit_zero] at hb
          rcases Nat.mod_two_eq_zero_or_one x with hx2 | hx2
          · exact Or.inl hx2
          · rcases Nat.mod_two_eq_zero_or_one y with hy2 | hy2
            · exact Or.inr hy2
            · simp [hx2, hy2] at hb
        have hDiv : (x / 2) &&& (y / 2) = 0 := by
          apply Nat.eq_of_testBit_eq; intro i
          have hb := congrArg (fun n => n.testBit (i + 1)) h0
          simp only [Nat.testBit_and, Nat.zero_testBit] at hb
          rw [Nat.testBit_and, Nat.zero_testBit, nat_testBit_div_pow2 x 1 i,
              nat_testBit_div_pow2 y 1 i]; exact hb
        have hRec := ih (x / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hx) (by decide)) (y / 2) hDiv
        have hOrDiv : (x ||| y) / 2 = (x / 2) ||| (y / 2) := by
          apply Nat.eq_of_testBit_eq; intro i
          rw [nat_testBit_div_pow2 (x ||| y) 1 i, Nat.testBit_or, Nat.testBit_or,
              nat_testBit_div_pow2 x 1 i, nat_testBit_div_pow2 y 1 i]
        have hOrMod : (x ||| y) % 2 = x % 2 + y % 2 := by
          have hb : (x ||| y).testBit 0 = (x.testBit 0 || y.testBit 0) := Nat.testBit_or x y 0
          simp only [Nat.testBit_zero] at hb
          rcases Nat.mod_two_eq_zero_or_one (x ||| y) with hxy | hxy <;>
            rcases Nat.mod_two_eq_zero_or_one x with hx2 | hx2 <;>
            rcases Nat.mod_two_eq_zero_or_one y with hy2 | hy2 <;>
            simp_all
        have hS1 := Nat.div_add_mod (x ||| y) 2
        have hS2 := Nat.div_add_mod x 2
        have hS3 := Nat.div_add_mod y 2
        omega
  rw [hOr _ _ hAnd, Nat.add_comm]

private theorem bv32_join29 (hi lo : BitVec 32) (s : Nat) (hs1 : 1 ≤ s) (hs2 : s ≤ 28) :
    (((hi <<< s) ||| (lo >>> (32 - s))) &&& 0x1fffffff#32).toNat =
      lo.toNat / 2 ^ (32 - s) + (hi.toNat % 2 ^ (29 - s)) * 2 ^ s := by
  have hLoLt : lo.toNat / 2 ^ (32 - s) < 2 ^ s := by
    have hlt := lo.isLt
    have hmul : 2 ^ (32 - s) * 2 ^ s = 2 ^ 32 := by
      rw [← Nat.pow_add, show 32 - s + s = 32 by omega]
    exact Nat.div_lt_of_lt_mul (hmul ▸ hlt)
  rw [bv32_and_m29_toNat, BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight,
      Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  have hMod : (hi.toNat * 2 ^ s) % 2 ^ 32 = (hi.toNat % 2 ^ (32 - s)) * 2 ^ s := by
    rw [show (2 : Nat) ^ 32 = 2 ^ (32 - s) * 2 ^ s by
      rw [← Nat.pow_add, show 32 - s + s = 32 by omega], Nat.mul_mod_mul_right]
  rw [hMod, nat_or_add_shift hLoLt]
  have h29 : (2 : Nat) ^ 29 = 2 ^ (29 - s) * 2 ^ s := by
    rw [← Nat.pow_add, show 29 - s + s = 29 by omega]
  have hD : (hi.toNat % 2 ^ (32 - s)) =
      (hi.toNat % 2 ^ (29 - s)) + ((hi.toNat % 2 ^ (32 - s)) / 2 ^ (29 - s)) * 2 ^ (29 - s) := by
    have hModMod : (hi.toNat % 2 ^ (32 - s)) % 2 ^ (29 - s) = hi.toNat % 2 ^ (29 - s) :=
      Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by omega))
    rw [← hModMod, Nat.mul_comm, Nat.mod_add_div]
  rw [hD, Nat.add_mul, Nat.mul_assoc, ← h29, ← Nat.add_assoc, Nat.add_mul_mod_self_right]
  apply Nat.mod_eq_of_lt
  have hM := Nat.mod_lt hi.toNat (Nat.two_pow_pos (29 - s))
  have h1 : (hi.toNat % 2 ^ (29 - s) + 1) * 2 ^ s ≤ 2 ^ (29 - s) * 2 ^ s :=
    Nat.mul_le_mul_right _ hM
  rw [Nat.add_mul, Nat.one_mul, ← h29] at h1; omega

private theorem bv32_join29_comm (lo hi : BitVec 32) (s : Nat) (hs1 : 1 ≤ s) (hs2 : s ≤ 28) :
    (((lo >>> (32 - s)) ||| (hi <<< s)) &&& 0x1fffffff#32).toNat =
      lo.toNat / 2 ^ (32 - s) + (hi.toNat % 2 ^ (29 - s)) * 2 ^ s := by
  rw [BitVec.or_comm]; exact bv32_join29 hi lo s hs1 hs2

private theorem bv32_hi1_toNat (w9 : BitVec 32) :
    ((w9 <<< 1) >>> 3).toNat = (w9.toNat / 4) % 2 ^ 29 := by
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, Nat.shiftRight_eq_div_pow,
      Nat.shiftLeft_eq]
  have h32 : (2 : Nat) ^ 32 = 2 ^ 31 * 2 ^ 1 := by decide
  rw [h32, Nat.mul_mod_mul_right, show (2 : Nat) ^ 3 = 2 ^ 1 * 2 ^ 2 by decide,
      ← Nat.div_div_eq_div_mul, Nat.mul_div_cancel _ (by decide),
      show (2 : Nat) ^ 31 = 2 ^ 2 * 2 ^ 29 by decide,
      Nat.mod_mul_right_div_self, show (2 : Nat) ^ 2 = 4 from rfl]

private theorem word_split2 (x : BitVec 32) (k : Nat) :
    x.toNat = x.toNat % 2 ^ k + (x.toNat / 2 ^ k) * 2 ^ k := by
  rw [Nat.mul_comm, Nat.mod_add_div]

private theorem word_split3 (w9 : BitVec 32) :
    w9.toNat = w9.toNat % 4 + ((w9.toNat / 4) % 2 ^ 29) * 4 + (w9.toNat / 2 ^ 31) * 2 ^ 31 := by
  have h1 := word_split2 w9 2
  have h2 : w9.toNat / 4 = (w9.toNat / 4) % 2 ^ 29 + (w9.toNat / 4 / 2 ^ 29) * 2 ^ 29 := by
    rw [Nat.mul_comm, Nat.mod_add_div]
  rw [Nat.div_div_eq_div_mul, show 4 * 2 ^ 29 = 2 ^ 31 by decide] at h2
  rw [show (2 : Nat) ^ 2 = 4 from rfl] at h1
  conv => lhs; rw [h1, h2]
  rw [Nat.add_mul, Nat.mul_assoc, show (2 : Nat) ^ 29 * 4 = 2 ^ 31 by decide, ← Nat.add_assoc]

private theorem leBytes4_eq_word (b : Nat → UInt8) (j : Nat) :
    (b (4 * j)).toNat + 256 * ((b (4 * j + 1)).toNat +
      256 * ((b (4 * j + 2)).toNat + 256 * (b (4 * j + 3)).toNat)) =
      (leBytesToWord b j).toNat := by
  unfold leBytesToWord
  have h0 := (b (4 * j)).toNat_lt; have h1 := (b (4 * j + 1)).toNat_lt
  have h2 := (b (4 * j + 2)).toNat_lt; have h3 := (b (4 * j + 3)).toNat_lt
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega

private theorem leBytesToNat_append (xs ys : List UInt8) :
    leBytesToNat (xs ++ ys) = leBytesToNat xs + leBytesToNat ys * 2 ^ (8 * xs.length) := by
  induction xs with
  | nil => simp [leBytesToNat]
  | cons a rest ih =>
    simp only [List.cons_append, leBytesToNat, List.length_cons, ih]
    rw [Nat.mul_add, Nat.mul_comm 256 (leBytesToNat ys * _), Nat.mul_assoc,
        show (2 : Nat) ^ (8 * rest.length) * 256 = 2 ^ (8 * (rest.length + 1)) by
          rw [show (256 : Nat) = 2 ^ 8 from rfl, ← Nat.pow_add]; congr 1]
    omega

private theorem leBytesToNat_4word (b : Nat → UInt8) (j : Nat) :
    leBytesToNat [b (4 * j), b (4 * j + 1), b (4 * j + 2), b (4 * j + 3)] =
      (leBytesToWord b j).toNat := by
  simp only [leBytesToNat, Nat.mul_zero, Nat.add_zero]
  exact leBytes4_eq_word b j

private theorem range_map_4_step (b : Nat → UInt8) (k : Nat) :
    (List.range (4 * (k + 1))).map b =
      (List.range (4 * k)).map b ++ [b (4 * k), b (4 * k + 1), b (4 * k + 2), b (4 * k + 3)] := by
  have h1 : 4 * (k + 1) = 4 * k + 1 + 1 + 1 + 1 := by omega
  rw [h1, List.range_succ, List.range_succ, List.range_succ, List.range_succ]
  simp only [List.map_append, List.map_cons, List.map_nil, List.append_assoc,
    List.cons_append, List.nil_append]

private def leWordsNToNat (w : Nat → BitVec 32) : Nat → Nat
  | 0 => 0
  | k + 1 => leWordsNToNat w k + (w k).toNat * 2 ^ (32 * k)

private theorem leBytesToNat_4k (b : Nat → UInt8) :
    ∀ k, leBytesToNat ((List.range (4 * k)).map b) = leWordsNToNat (leBytesToWord b) k
  | 0 => rfl
  | k + 1 => by
    rw [range_map_4_step, leBytesToNat_append, leBytesToNat_4k b k, leBytesToNat_4word,
        List.length_map, List.length_range, show 8 * (4 * k) = 32 * k by omega, leWordsNToNat]

theorem leBytesToNat_64_eq_leWords16 (b : Nat → UInt8) :
    leBytesToNat ((List.range 64).map b) = leWords16ToNat (leBytesToWord b) := by
  have h := leBytesToNat_4k b 16
  rw [show 4 * 16 = 64 from rfl] at h
  rw [h]; unfold leWords16ToNat
  simp only [leWordsNToNat, Nat.zero_add, Nat.mul_zero, Nat.pow_zero, Nat.mul_one]

theorem scalarWide_bnds (w : Nat → BitVec 32) :
    (∀ i < 9, (scalarWideLoLimbs w i).toNat < 2 ^ 29) ∧
    (∀ i < 9, (scalarWideHiLimbs w i).toNat < 2 ^ 29) := by
  refine ⟨bnd9_of_limbs _ (2 ^ 29)
      (bv32_and_m29_lt _) (bv32_and_m29_lt _) (bv32_and_m29_lt _) (bv32_and_m29_lt _)
      (bv32_and_m29_lt _) (bv32_and_m29_lt _) (bv32_and_m29_lt _) (bv32_and_m29_lt _)
      (bv32_and_m29_lt _),
    bnd9_of_limbs _ (2 ^ 29)
      (bv32_and_m29_lt _)
      (by rw [scalarWideHiLimbs, bv32_hi1_toNat]; exact Nat.mod_lt _ (by decide))
      (bv32_and_m29_lt _) (bv32_and_m29_lt _) (bv32_and_m29_lt _) (bv32_and_m29_lt _)
      (bv32_and_m29_lt _) (bv32_and_m29_lt _)
      (by simp only [scalarWideHiLimbs, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
          have := (w 15).isLt; omega)⟩

private theorem scalarWide_lo_part (w : Nat → BitVec 32) :
    scalar29Val (fun i => scalarWideLoLimbs w i.val) =
      (w 0).toNat + (w 1).toNat * 2 ^ 32 + (w 2).toNat * 2 ^ 64 + (w 3).toNat * 2 ^ 96 +
      (w 4).toNat * 2 ^ 128 + (w 5).toNat * 2 ^ 160 + (w 6).toNat * 2 ^ 192 +
      (w 7).toNat * 2 ^ 224 + (w 8).toNat % 2 ^ 5 * 2 ^ 256 := by
  unfold scalar29Val; simp only [scalarWideLoLimbs]
  rw [bv32_and_m29_toNat (w 0),
      bv32_join29 (w 1) (w 0) 3 (by decide) (by decide),
      bv32_join29 (w 2) (w 1) 6 (by decide) (by decide),
      bv32_join29 (w 3) (w 2) 9 (by decide) (by decide),
      bv32_join29 (w 4) (w 3) 12 (by decide) (by decide),
      bv32_join29 (w 5) (w 4) 15 (by decide) (by decide),
      bv32_join29 (w 6) (w 5) 18 (by decide) (by decide),
      bv32_join29_comm (w 6) (w 7) 21 (by decide) (by decide),
      bv32_join29 (w 8) (w 7) 24 (by decide) (by decide)]
  simp only [Nat.add_mul, Nat.mul_assoc, ← Nat.pow_add,
    show 32 - 3 = 29 from rfl, show 29 - 3 = 26 from rfl,
    show 29 - 6 = 23 from rfl, show 29 - 9 = 20 from rfl,
    show 29 - 12 = 17 from rfl, show 29 - 15 = 14 from rfl,
    show 29 - 18 = 11 from rfl, show 29 - 21 = 8 from rfl,
    show 29 - 24 = 5 from rfl]
  have h0 : (w 0).toNat % 2 ^ 29 + (w 0).toNat / 2 ^ 29 * 2 ^ 29 = (w 0).toNat :=
    (word_split2 (w 0) 29).symm
  have h1 : (w 1).toNat % 2 ^ 26 * 2 ^ 32 + (w 1).toNat / 2 ^ 26 * 2 ^ 58 =
      (w 1).toNat * 2 ^ 32 := by
    conv => rhs; rw [word_split2 (w 1) 26]
    rw [Nat.add_mul, Nat.mul_assoc, ← Nat.pow_add]
  have h2 : (w 2).toNat % 2 ^ 23 * 2 ^ 64 + (w 2).toNat / 2 ^ 23 * 2 ^ 87 =
      (w 2).toNat * 2 ^ 64 := by
    conv => rhs; rw [word_split2 (w 2) 23]
    rw [Nat.add_mul, Nat.mul_assoc, ← Nat.pow_add]
  have h3 : (w 3).toNat % 2 ^ 20 * 2 ^ 96 + (w 3).toNat / 2 ^ 20 * 2 ^ 116 =
      (w 3).toNat * 2 ^ 96 := by
    conv => rhs; rw [word_split2 (w 3) 20]
    rw [Nat.add_mul, Nat.mul_assoc, ← Nat.pow_add]
  have h4 : (w 4).toNat % 2 ^ 17 * 2 ^ 128 + (w 4).toNat / 2 ^ 17 * 2 ^ 145 =
      (w 4).toNat * 2 ^ 128 := by
    conv => rhs; rw [word_split2 (w 4) 17]
    rw [Nat.add_mul, Nat.mul_assoc, ← Nat.pow_add]
  have h5 : (w 5).toNat % 2 ^ 14 * 2 ^ 160 + (w 5).toNat / 2 ^ 14 * 2 ^ 174 =
      (w 5).toNat * 2 ^ 160 := by
    conv => rhs; rw [word_split2 (w 5) 14]
    rw [Nat.add_mul, Nat.mul_assoc, ← Nat.pow_add]
  have h6 : (w 6).toNat % 2 ^ 11 * 2 ^ 192 + (w 6).toNat / 2 ^ 11 * 2 ^ 203 =
      (w 6).toNat * 2 ^ 192 := by
    conv => rhs; rw [word_split2 (w 6) 11]
    rw [Nat.add_mul, Nat.mul_assoc, ← Nat.pow_add]
  have h7 : (w 7).toNat % 2 ^ 8 * 2 ^ 224 + (w 7).toNat / 2 ^ 8 * 2 ^ 232 =
      (w 7).toNat * 2 ^ 224 := by
    conv => rhs; rw [word_split2 (w 7) 8]
    rw [Nat.add_mul, Nat.mul_assoc, ← Nat.pow_add]
  conv => rhs; rw [← h0, ← h1, ← h2, ← h3, ← h4, ← h5, ← h6, ← h7]
  ac_rfl

private theorem scalarWide_hi_part (w : Nat → BitVec 32) :
    2 ^ 261 * scalar29Val (fun i => scalarWideHiLimbs w i.val) =
      (w 8).toNat / 2 ^ 5 * 2 ^ 261 + (w 9).toNat * 2 ^ 288 + (w 10).toNat * 2 ^ 320 +
      (w 11).toNat * 2 ^ 352 + (w 12).toNat * 2 ^ 384 + (w 13).toNat * 2 ^ 416 +
      (w 14).toNat * 2 ^ 448 + (w 15).toNat * 2 ^ 480 := by
  unfold scalar29Val; simp only [scalarWideHiLimbs]
  rw [bv32_join29 (w 9) (w 8) 27 (by decide) (by decide),
      bv32_hi1_toNat (w 9),
      bv32_join29 (w 10) (w 9) 1 (by decide) (by decide),
      bv32_join29_comm (w 10) (w 11) 4 (by decide) (by decide),
      bv32_join29 (w 12) (w 11) 7 (by decide) (by decide),
      bv32_join29 (w 13) (w 12) 10 (by decide) (by decide),
      bv32_join29 (w 14) (w 13) 13 (by decide) (by decide),
      bv32_join29_comm (w 14) (w 15) 16 (by decide) (by decide),
      BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have hC : ∀ a b : Nat, 2 ^ 261 * (a * 2 ^ b) = a * (2 ^ 261 * 2 ^ b) := fun a b => by
    rw [Nat.mul_comm (2 ^ 261), Nat.mul_assoc, Nat.mul_comm (2 ^ b)]
  simp only [Nat.mul_add, Nat.add_mul, hC, Nat.mul_assoc, ← Nat.pow_add,
    show 32 - 27 = 5 from rfl, show 29 - 27 = 2 from rfl,
    show 32 - 1 = 31 from rfl, show 29 - 1 = 28 from rfl,
    show 29 - 4 = 25 from rfl, show 29 - 7 = 22 from rfl,
    show 29 - 10 = 19 from rfl, show 29 - 13 = 16 from rfl,
    show 29 - 16 = 13 from rfl]
  rw [Nat.mul_comm (2 ^ 261) ((w 8).toNat / 2 ^ 5)]
  have h9 : (w 9).toNat % 2 ^ 2 * 2 ^ 288 + (w 9).toNat / 4 % 2 ^ 29 * 2 ^ 290 +
      (w 9).toNat / 2 ^ 31 * 2 ^ 319 = (w 9).toNat * 2 ^ 288 := by
    conv => rhs; rw [word_split3 (w 9)]
    rw [show (4 : Nat) = 2 ^ 2 from rfl,
        Nat.add_mul, Nat.add_mul, Nat.mul_assoc, Nat.mul_assoc, ← Nat.pow_add, ← Nat.pow_add]
  have h10 : (w 10).toNat % 2 ^ 28 * 2 ^ 320 + (w 10).toNat / 2 ^ 28 * 2 ^ 348 =
      (w 10).toNat * 2 ^ 320 := by
    conv => rhs; rw [word_split2 (w 10) 28]
    rw [Nat.add_mul, Nat.mul_assoc, ← Nat.pow_add]
  have h11 : (w 11).toNat % 2 ^ 25 * 2 ^ 352 + (w 11).toNat / 2 ^ 25 * 2 ^ 377 =
      (w 11).toNat * 2 ^ 352 := by
    conv => rhs; rw [word_split2 (w 11) 25]
    rw [Nat.add_mul, Nat.mul_assoc, ← Nat.pow_add]
  have h12 : (w 12).toNat % 2 ^ 22 * 2 ^ 384 + (w 12).toNat / 2 ^ 22 * 2 ^ 406 =
      (w 12).toNat * 2 ^ 384 := by
    conv => rhs; rw [word_split2 (w 12) 22]
    rw [Nat.add_mul, Nat.mul_assoc, ← Nat.pow_add]
  have h13 : (w 13).toNat % 2 ^ 19 * 2 ^ 416 + (w 13).toNat / 2 ^ 19 * 2 ^ 435 =
      (w 13).toNat * 2 ^ 416 := by
    conv => rhs; rw [word_split2 (w 13) 19]
    rw [Nat.add_mul, Nat.mul_assoc, ← Nat.pow_add]
  have h14 : (w 14).toNat % 2 ^ 16 * 2 ^ 448 + (w 14).toNat / 2 ^ 16 * 2 ^ 464 =
      (w 14).toNat * 2 ^ 448 := by
    conv => rhs; rw [word_split2 (w 14) 16]
    rw [Nat.add_mul, Nat.mul_assoc, ← Nat.pow_add]
  have h15 : (w 15).toNat % 2 ^ 13 * 2 ^ 480 + (w 15).toNat / 2 ^ 13 * 2 ^ 493 =
      (w 15).toNat * 2 ^ 480 := by
    conv => rhs; rw [word_split2 (w 15) 13]
    rw [Nat.add_mul, Nat.mul_assoc, ← Nat.pow_add]
  rw [← h9, ← h10, ← h11, ← h12, ← h13, ← h14, ← h15]
  simp only [Nat.add_assoc]

theorem scalarWide_val (w : Nat → BitVec 32) :
    scalar29Val (fun i => scalarWideLoLimbs w i.val) +
      2 ^ 261 * scalar29Val (fun i => scalarWideHiLimbs w i.val) = leWords16ToNat w := by
  rw [scalarWide_lo_part, scalarWide_hi_part]; unfold leWords16ToNat
  have h8 : (w 8).toNat % 2 ^ 5 * 2 ^ 256 + (w 8).toNat / 2 ^ 5 * 2 ^ 261 =
      (w 8).toNat * 2 ^ 256 := by
    conv => rhs; rw [word_split2 (w 8) 5]
    rw [Nat.add_mul, Nat.mul_assoc, ← Nat.pow_add]
  rw [← h8]; simp only [Nat.add_assoc]

theorem scalar29Val_lt_pow261 (a : Fin 9 → BitVec 32) (h : ∀ i : Fin 9, (a i).toNat < 2 ^ 29) :
    scalar29Val a < 2 ^ 261 := by
  have hstep : ∀ (x y k : Nat), x < 2 ^ k → y < 2 ^ 29 → x + y * 2 ^ k < 2 ^ (k + 29) := by
    intro x y k hx hy
    have h1 : (y + 1) * 2 ^ k ≤ 2 ^ 29 * 2 ^ k := Nat.mul_le_mul_right _ hy
    rw [Nat.add_mul, Nat.one_mul, ← Nat.pow_add, Nat.add_comm 29 k] at h1; omega
  unfold scalar29Val
  exact hstep _ _ 232 (hstep _ _ 203 (hstep _ _ 174 (hstep _ _ 145
    (hstep _ _ 116 (hstep _ _ 87 (hstep _ _ 58 (hstep _ _ 29
      (h ⟨0, by decide⟩) (h ⟨1, by decide⟩)) (h ⟨2, by decide⟩)) (h ⟨3, by decide⟩))
      (h ⟨4, by decide⟩)) (h ⟨5, by decide⟩)) (h ⟨6, by decide⟩)) (h ⟨7, by decide⟩))
      (h ⟨8, by decide⟩)

private def scalarMontRInv : Nat :=
  2853205326802785441228897529650942859810315295445226391519200280554739541986

private theorem scalarMontRInv_mul : (scalarMontRInv * 2 ^ 261) % edL = 1 := by decide

private theorem mont_cancel {m rhs : Nat} (hm : m < edL)
    (hCong : (2 ^ 261 * m) % edL = (rhs * (2 ^ 261 % edL)) % edL) : m = rhs % edL := by
  have h1 : (scalarMontRInv * (2 ^ 261 * m)) % edL =
      (scalarMontRInv * (rhs * (2 ^ 261 % edL))) % edL := by
    rw [Nat.mul_mod, hCong, ← Nat.mul_mod]
  have hL : (scalarMontRInv * (2 ^ 261 * m)) % edL = m := by
    rw [← Nat.mul_assoc, Nat.mul_mod, scalarMontRInv_mul, Nat.one_mul,
        Nat.mod_mod, Nat.mod_eq_of_lt hm]
  have hR : (scalarMontRInv * (rhs * (2 ^ 261 % edL))) % edL = rhs % edL := by
    have hA : (rhs * (2 ^ 261 % edL)) % edL = (rhs * 2 ^ 261) % edL :=
      Nat.mul_mod_mod rhs (2 ^ 261) edL
    rw [Nat.mul_mod scalarMontRInv, hA, ← Nat.mul_mod,
        Nat.mul_comm rhs (2 ^ 261), ← Nat.mul_assoc,
        Nat.mul_mod, scalarMontRInv_mul, Nat.one_mul, Nat.mod_mod]
  exact hL.symm.trans (h1.trans hR)

theorem scalar29_mont_lo_eq {lo lo_m : Nat} (hLt : lo_m < edL)
    (hCong : (2 ^ 261 * lo_m) % edL = (lo * (2 ^ 261 % edL)) % edL) : lo_m = lo % edL :=
  mont_cancel hLt hCong

theorem scalar29_mont_hi_eq {hi hi_m : Nat} (hLt : hi_m < edL)
    (hCong : (2 ^ 261 * hi_m) % edL = (hi * (2 ^ 522 % edL)) % edL) :
    hi_m = (hi * 2 ^ 261) % edL := by
  apply mont_cancel hLt
  rw [hCong, Nat.mul_mod_mod, Nat.mul_mod_mod,
      show (2 : Nat) ^ 522 = 2 ^ 261 * 2 ^ 261 by rw [← Nat.pow_add], Nat.mul_assoc]

/-- Functional model of the 9-limb carry-propagating addition loop (`0x6001_3350..0x6001_336c`). -/
@[expose] def scalarCarryStep (a b : Nat → BitVec 32) : Nat → BitVec 32
  | 0 => 0#32
  | k + 1 => (scalarCarryStep a b k >>> 29) + b k + a k

@[expose] def scalarAddLimb (a b : Nat → BitVec 32) (k : Nat) : BitVec 32 :=
  scalarCarryStep a b (k + 1) &&& 0x1fffffff#32

private theorem scalarCarryStep_val (a b : Nat → BitVec 32)
    (ha : ∀ i < 9, (a i).toNat < 2 ^ 29) (hb : ∀ i < 9, (b i).toNat < 2 ^ 29) :
    ∀ k ≤ 9, (scalarCarryStep a b k).toNat < 2 ^ 30 := by
  intro k
  induction k with
  | zero => intro _; simp [scalarCarryStep]
  | succ k ih =>
    intro hk
    have hPrev := ih (by omega)
    have hA := ha k (by omega); have hB := hb k (by omega)
    have hSh : (scalarCarryStep a b k >>> 29).toNat < 2 := by
      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; omega
    simp only [scalarCarryStep, BitVec.toNat_add]
    rw [Nat.mod_eq_of_lt (by omega :
      ((scalarCarryStep a b k >>> 29).toNat + (b k).toNat) % 2 ^ 32 + (a k).toNat < 2 ^ 32)]
    rw [Nat.mod_eq_of_lt (by omega :
      (scalarCarryStep a b k >>> 29).toNat + (b k).toNat < 2 ^ 32)]
    omega

private theorem scalarCarryStep_eq (a b : Nat → BitVec 32)
    (ha : ∀ i < 9, (a i).toNat < 2 ^ 29) (hb : ∀ i < 9, (b i).toNat < 2 ^ 29)
    (k : Nat) (hk : k < 9) :
    (scalarAddLimb a b k).toNat + (scalarCarryStep a b (k + 1)).toNat / 2 ^ 29 * 2 ^ 29 =
      (scalarCarryStep a b k).toNat / 2 ^ 29 + (a k).toNat + (b k).toNat := by
  have hPrev := scalarCarryStep_val a b ha hb k (by omega)
  have hA := ha k hk; have hB := hb k hk
  have hSh : (scalarCarryStep a b k >>> 29).toNat = (scalarCarryStep a b k).toNat / 2 ^ 29 := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have hSum : (scalarCarryStep a b (k + 1)).toNat =
      (scalarCarryStep a b k).toNat / 2 ^ 29 + (b k).toNat + (a k).toNat := by
    simp only [scalarCarryStep, BitVec.toNat_add, hSh]
    rw [Nat.mod_eq_of_lt (by omega :
          ((scalarCarryStep a b k).toNat / 2 ^ 29 + (b k).toNat) % 2 ^ 32 + (a k).toNat < 2 ^ 32),
        Nat.mod_eq_of_lt (by omega :
          (scalarCarryStep a b k).toNat / 2 ^ 29 + (b k).toNat < 2 ^ 32)]
  unfold scalarAddLimb; rw [bv32_and_m29_toNat, Nat.mul_comm, Nat.mod_add_div, hSum]; omega

theorem scalar29_carryAdd_sound (a b : Nat → BitVec 32)
    (ha : ∀ i < 9, (a i).toNat < 2 ^ 29) (hb : ∀ i < 9, (b i).toNat < 2 ^ 29)
    (hLt : scalar29Val (fun i => a i.val) + scalar29Val (fun i => b i.val) < 2 ^ 261) :
    (∀ i < 9, (scalarAddLimb a b i).toNat < 2 ^ 29) ∧
    scalar29Val (fun i => scalarAddLimb a b i.val) =
      scalar29Val (fun i => a i.val) + scalar29Val (fun i => b i.val) := by
  refine ⟨fun i _ => bv32_and_m29_lt _, ?_⟩
  let s := fun i => (scalarAddLimb a b i).toNat
  let c := fun i => (scalarCarryStep a b i).toNat / 2 ^ 29
  have hc0 : c 0 = 0 := by simp [c, scalarCarryStep]
  have hs := fun k hk => scalarCarryStep_eq a b ha hb k hk
  have hFull : scalar29Val (fun i => scalarAddLimb a b i.val) + c 9 * 2 ^ 261 =
      scalar29Val (fun i => a i.val) + scalar29Val (fun i => b i.val) := by
    have h0 := hs 0 (by decide); have h1 := hs 1 (by decide); have h2 := hs 2 (by decide)
    have h3 := hs 3 (by decide); have h4 := hs 4 (by decide); have h5 := hs 5 (by decide)
    have h6 := hs 6 (by decide); have h7 := hs 7 (by decide); have h8 := hs 8 (by decide)
    change s 0 + c 1 * 2 ^ 29 = c 0 + (a 0).toNat + (b 0).toNat at h0
    change s 1 + c 2 * 2 ^ 29 = c 1 + (a 1).toNat + (b 1).toNat at h1
    change s 2 + c 3 * 2 ^ 29 = c 2 + (a 2).toNat + (b 2).toNat at h2
    change s 3 + c 4 * 2 ^ 29 = c 3 + (a 3).toNat + (b 3).toNat at h3
    change s 4 + c 5 * 2 ^ 29 = c 4 + (a 4).toNat + (b 4).toNat at h4
    change s 5 + c 6 * 2 ^ 29 = c 5 + (a 5).toNat + (b 5).toNat at h5
    change s 6 + c 7 * 2 ^ 29 = c 6 + (a 6).toNat + (b 6).toNat at h6
    change s 7 + c 8 * 2 ^ 29 = c 7 + (a 7).toNat + (b 7).toNat at h7
    change s 8 + c 9 * 2 ^ 29 = c 8 + (a 8).toNat + (b 8).toNat at h8
    have hsc : ∀ (k k' : Nat) (hk : k + 29 = k') (x y z1 z2 z3 : Nat),
        x + y * 2 ^ 29 = z1 + z2 + z3 →
        x * 2 ^ k + y * 2 ^ k' = z1 * 2 ^ k + z2 * 2 ^ k + z3 * 2 ^ k := by
      intro k k' hk x y z1 z2 z3 hxy
      rw [← Nat.add_mul, ← Nat.add_mul, ← hxy, Nat.add_mul, Nat.mul_assoc,
          ← Nat.pow_add, Nat.add_comm 29 k, hk]
    have e1 := hsc 29 58 rfl _ _ _ _ _ h1; have e2 := hsc 58 87 rfl _ _ _ _ _ h2
    have e3 := hsc 87 116 rfl _ _ _ _ _ h3; have e4 := hsc 116 145 rfl _ _ _ _ _ h4
    have e5 := hsc 145 174 rfl _ _ _ _ _ h5; have e6 := hsc 174 203 rfl _ _ _ _ _ h6
    have e7 := hsc 203 232 rfl _ _ _ _ _ h7; have e8 := hsc 232 261 rfl _ _ _ _ _ h8
    unfold scalar29Val; dsimp only
    change s 0 + s 1 * 2 ^ 29 + s 2 * 2 ^ 58 + s 3 * 2 ^ 87 + s 4 * 2 ^ 116 +
      s 5 * 2 ^ 145 + s 6 * 2 ^ 174 + s 7 * 2 ^ 203 + s 8 * 2 ^ 232 + c 9 * 2 ^ 261 = _
    have hstep : ∀ {x cHi cLo aTerm bTerm aRest bRest rest : Nat},
        x + cHi = cLo + aTerm + bTerm →
        rest = cHi + aRest + bRest →
        x + rest = cLo + (aTerm + aRest) + (bTerm + bRest) := fun h1 h2 => by
      rw [h2, ← Nat.add_assoc, ← Nat.add_assoc, h1]; ac_rfl
    have t7 := hstep e7 e8
    have t6 := hstep e6 t7
    have t5 := hstep e5 t6
    have t4 := hstep e4 t5
    have t3 := hstep e3 t4
    have t2 := hstep e2 t3
    have t1 := hstep e1 t2
    have t0 := hstep h0 t1
    rw [hc0, Nat.zero_add] at t0
    have hAssoc9 : ∀ x0 x1 x2 x3 x4 x5 x6 x7 x8 : Nat,
        x0 + (x1 + (x2 + (x3 + (x4 + (x5 + (x6 + (x7 + x8))))))) =
        x0 + x1 + x2 + x3 + x4 + x5 + x6 + x7 + x8 := fun _ _ _ _ _ _ _ _ _ => by
      simp only [Nat.add_assoc]
    have hAssoc10 : ∀ x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 : Nat,
        x0 + x1 + x2 + x3 + x4 + x5 + x6 + x7 + x8 + x9 =
        x0 + (x1 + (x2 + (x3 + (x4 + (x5 + (x6 + (x7 + (x8 + x9)))))))) :=
      fun _ _ _ _ _ _ _ _ _ _ => by simp only [Nat.add_assoc]
    rw [hAssoc10, t0, hAssoc9 (a 0).toNat, hAssoc9 (b 0).toNat]
  have hc9 : c 9 = 0 := by
    match hc : c 9 with
    | 0 => rfl
    | k + 1 =>
      have hge : 1 ≤ k + 1 := by omega
      have hmul : 2 ^ 261 ≤ (k + 1) * 2 ^ 261 := by
        simpa using Nat.mul_le_mul_right (2 ^ 261) hge
      rw [hc] at hFull
      have : 2 ^ 261 ≤ scalar29Val (fun i => a i.val) + scalar29Val (fun i => b i.val) :=
        Nat.le_trans hmul (hFull ▸ Nat.le_add_left _ _)
      exact absurd hLt (Nat.not_lt.mpr this)
  rw [hc9, Nat.zero_mul, Nat.add_zero] at hFull; exact hFull

theorem scalar29_fromBytesWide_sound {lo hi lo_m hi_m h_red : Nat}
    (hLoLt : lo_m < edL) (hHiLt : hi_m < edL)
    (hLoEq : lo_m = lo % edL) (hHiEq : hi_m = (hi * 2 ^ 261) % edL)
    (hSub : h_red = if lo_m + hi_m < edL then lo_m + hi_m else lo_m + hi_m - edL) :
    h_red = (lo + 2 ^ 261 * hi) % edL ∧ h_red < edL := by
  have hMod : (lo_m + hi_m) % edL = (lo + 2 ^ 261 * hi) % edL := by
    rw [hLoEq, hHiEq, Nat.mul_comm (2 ^ 261) hi, ← Nat.add_mod]
  by_cases hlt : lo_m + hi_m < edL
  · simp only [hlt, ↓reduceIte] at hSub
    exact ⟨hSub.trans ((Nat.mod_eq_of_lt hlt).symm.trans hMod), hSub ▸ hlt⟩
  · simp only [hlt, ↓reduceIte] at hSub
    have hge : edL ≤ lo_m + hi_m := Nat.le_of_not_lt hlt
    have hlt2 : lo_m + hi_m - edL < edL := by omega
    have hModSub : (lo_m + hi_m) % edL = lo_m + hi_m - edL := by
      rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hlt2]
    exact ⟨hSub.trans (hModSub.symm.trans hMod), hSub ▸ hlt2⟩

theorem scalar29_limb8_lt_pow24 {a : Fin 9 → BitVec 32} (h : scalar29Val a < edL) :
    (a ⟨8, by decide⟩).toNat < 2 ^ 24 := by
  have hed : edL < 2 ^ 24 * 2 ^ 232 := by decide
  have hterm : (a ⟨8, by decide⟩).toNat * 2 ^ 232 ≤ scalar29Val a := by
    unfold scalar29Val; exact Nat.le_add_left _ _
  have hmul : (a ⟨8, by decide⟩).toNat * 2 ^ 232 < 2 ^ 24 * 2 ^ 232 :=
    Nat.lt_of_le_of_lt hterm (Nat.lt_trans h hed)
  exact Nat.lt_of_mul_lt_mul_right hmul

theorem edL_double_lt_pow261 : 2 * edL < 2 ^ 261 := by decide


/-! ## 3. SHA-512 128-Bit Bit-Length Byte-Swap (`0x6001_2f38..0x6001_2fe6`) & Padding -/

/-- Exact 53-instruction 128-bit bit-length shift (`* 1024 | (pos * 8)`) + 4×`bswap32`
computed by `0x6001_2f38..0x6001_2fe6`, returning `(s4, s6, s0, s8)` (MSB..LSB). -/
@[expose] def sha512BitLenBswap (b0 b1 b2 b3 pos : BitVec 32) :
    BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32 :=
  let m : BitVec 32 := 0x0000ff00#32
  let t4 := b2 >>> 22
  let a2 := b3 <<< 10
  let s4 := b1 >>> 22
  let s1 := b2 <<< 10
  let a1 := b0 >>> 22
  let s0 := b1 <<< 10
  let a5 := b0 <<< 10
  let a3 := pos <<< 3
  let t3 := b0 <<< 2
  let t5 := pos <<< 27
  let t1 := b1 <<< 2
  let t2 := b2 <<< 2
  let t0 := b3 <<< 2
  let t6 := a5 ||| a3
  let a3' := t3 &&& m
  let a5' := a5 >>> 24
  let a0 := t1 &&& m
  let t1' := a3' ||| a5'
  let a5'' := s0 >>> 24
  let a3'' := t2 &&& m
  let t2' := a0 ||| a5''
  let a5''' := s1 >>> 24
  let a0' := t0 &&& m
  let a3''' := a3'' ||| a5'''
  let a5'''' := a2 >>> 24
  let t0' := a0' ||| a5''''
  let a2' := a2 ||| t4
  let s1' := s1 ||| s4
  let s0' := s0 ||| a1
  let a1' := a1 <<< 24
  let s4' := s4 <<< 24
  let t4' := t4 <<< 24
  let a0'' := t6 &&& m
  let s0'' := s0' &&& m
  let s1'' := s1' &&& m
  let a2'' := a2' &&& m
  let a0''' := a0'' <<< 8
  let a4' := t5 ||| t1'
  let s0''' := s0'' <<< 8
  let a1'' := a1' ||| t2'
  let s1''' := s1'' <<< 8
  let a3'''' := s4' ||| a3'''
  let a2''' := a2'' <<< 8
  let a5''''' := t4' ||| t0'
  (a5''''' ||| a2''', a3'''' ||| s1''', s0''' ||| a1'', a4' ||| a0''')

/-- Byte-swap of one 32-bit word (`[b0, b1, b2, b3] ↦ [b3, b2, b1, b0]`). -/
private def vrBswap32 (x : BitVec 32) : BitVec 32 :=
  (x <<< 24) ||| ((x &&& 0x0000ff00#32) <<< 8) ||| ((x >>> 8) &&& 0x0000ff00#32) ||| (x >>> 24)

private theorem mask_ff00_lsb (k : Nat) (hk : k < 32) :
    (0x0000ff00#32 : BitVec 32).getLsbD k = decide (8 ≤ k ∧ k < 16) := by
  revert k; decide

private theorem bv32_getLsbD_ge (x : BitVec 32) (k : Nat) (hk : 32 ≤ k) :
    x.getLsbD k = false :=
  Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by decide) hk))

private theorem bswap_shift_pair (hi lo : BitVec 32) :
    let m : BitVec 32 := 0x0000ff00#32
    (((lo >>> 22) <<< 24) ||| (((hi <<< 2) &&& m) ||| ((hi <<< 10) >>> 24))) |||
    ((((hi <<< 10) ||| (lo >>> 22)) &&& m) <<< 8) =
      vrBswap32 ((hi <<< 10) ||| (lo >>> 22)) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi32
  unfold vrBswap32
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_ushiftRight, hi32, decide_true, Bool.true_and]
  by_cases h8 : i < 8
  · rw [mask_ff00_lsb i hi32]
    simp [h8, show ¬(8 ≤ i) by omega, show i < 24 by omega, show 24 + i < 32 by omega,
      show ¬(24 + i < 10) by omega, show 24 + i - 10 = 14 + i by omega,
      bv32_getLsbD_ge lo (22 + (24 + i)) (by omega)]
  · by_cases h16 : i < 16
    · rw [mask_ff00_lsb i hi32, mask_ff00_lsb (i - 8) (by omega)]
      simp [h8, h16, show 8 ≤ i by omega, show i < 24 by omega, show ¬(i < 2) by omega,
        show ¬(24 + i < 32) by omega, show 8 + i < 32 by omega, show ¬(8 + i < 10) by omega,
        show ¬(8 ≤ i - 8) by omega, show 8 + i - 10 = i - 2 by omega,
        bv32_getLsbD_ge lo (22 + (8 + i)) (by omega),
        bv32_getLsbD_ge lo (22 + (24 + i)) (by omega)]
    · by_cases h24 : i < 24
      · rw [mask_ff00_lsb i hi32, mask_ff00_lsb (i - 8) (by omega)]
        simp [h8, h16, h24, show 8 ≤ i by omega, show 8 ≤ i - 8 by omega,
          show i - 8 < 16 by omega, show ¬(24 + i < 32) by omega,
          bv32_getLsbD_ge lo (22 + (24 + i)) (by omega)]
      · rw [mask_ff00_lsb i hi32, mask_ff00_lsb (i - 8) (by omega)]
        simp [h8, h16, h24, show 8 ≤ i by omega, show ¬(i - 8 < 16) by omega,
          show ¬(24 + i < 32) by omega, show i - 24 < 10 by omega,
          bv32_getLsbD_ge lo (22 + (24 + i)) (by omega)]

private theorem bswap_shift_lo (b0 pos : BitVec 32) (hPos : pos.toNat < 128) :
    let m : BitVec 32 := 0x0000ff00#32
    ((pos <<< 27) ||| (((b0 <<< 2) &&& m) ||| ((b0 <<< 10) >>> 24))) |||
    ((((b0 <<< 10) ||| (pos <<< 3)) &&& m) <<< 8) =
      vrBswap32 ((b0 <<< 10) ||| (pos <<< 3)) := by
  have hPosHi : ∀ k, 7 ≤ k → pos.getLsbD k = false := fun k hk =>
    Nat.testBit_lt_two_pow
      (Nat.lt_of_lt_of_le (show pos.toNat < 2 ^ 7 from hPos)
        (Nat.pow_le_pow_right (by decide) hk))
  apply BitVec.eq_of_getLsbD_eq; intro i hi32
  unfold vrBswap32
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_ushiftRight, hi32, decide_true, Bool.true_and]
  by_cases h8 : i < 8
  · rw [mask_ff00_lsb i hi32]
    simp [h8, show ¬(8 ≤ i) by omega, show i < 24 by omega, show i < 27 by omega,
      show 24 + i < 32 by omega, show ¬(24 + i < 10) by omega, show ¬(24 + i < 3) by omega,
      show 24 + i - 10 = 14 + i by omega, hPosHi (24 + i - 3) (by omega)]
  · by_cases h16 : i < 16
    · rw [mask_ff00_lsb i hi32, mask_ff00_lsb (i - 8) (by omega)]
      simp [h8, h16, show 8 ≤ i by omega, show i < 24 by omega, show i < 27 by omega,
        show ¬(i < 2) by omega, show ¬(24 + i < 32) by omega, show 8 + i < 32 by omega,
        show ¬(8 + i < 10) by omega, show ¬(8 + i < 3) by omega, show ¬(8 ≤ i - 8) by omega,
        show 8 + i - 10 = i - 2 by omega, hPosHi (8 + i - 3) (by omega)]
    · by_cases h24 : i < 24
      · rw [mask_ff00_lsb i hi32, mask_ff00_lsb (i - 8) (by omega)]
        simp [h8, h16, h24, show 8 ≤ i by omega, show i < 27 by omega,
          show 8 ≤ i - 8 by omega, show i - 8 < 16 by omega, show ¬(24 + i < 32) by omega]
      · rw [mask_ff00_lsb i hi32, mask_ff00_lsb (i - 8) (by omega)]
        simp [h8, h16, h24, show 8 ≤ i by omega, show ¬(i - 8 < 16) by omega,
          show ¬(24 + i < 32) by omega, show i - 24 < 10 by omega, show i - 24 < 32 by omega]
        by_cases h27 : i < 27
        · simp [h27, show i - 24 < 3 by omega]
        · simp [h27, show ¬(i - 24 < 3) by omega, show i - 24 - 3 = i - 27 by omega]

private theorem sha512BitLenBswap_eq_bswap32 (b0 b1 b2 b3 pos : BitVec 32)
    (hPos : pos.toNat < 128) :
    sha512BitLenBswap b0 b1 b2 b3 pos =
      (vrBswap32 ((b3 <<< 10) ||| (b2 >>> 22)),
       vrBswap32 ((b2 <<< 10) ||| (b1 >>> 22)),
       vrBswap32 ((b1 <<< 10) ||| (b0 >>> 22)),
       vrBswap32 ((b0 <<< 10) ||| (pos <<< 3))) := by
  unfold sha512BitLenBswap; dsimp only
  refine Prod.ext (bswap_shift_pair b3 b2)
    (Prod.ext (bswap_shift_pair b2 b1)
      (Prod.ext ((BitVec.or_comm _ _).trans (bswap_shift_pair b1 b0))
        (bswap_shift_lo b0 pos hPos)))

/-- Serialize one `BitVec 32` into 4 little-endian bytes (`[b0, b1, b2, b3]`). -/
@[expose] def u32ToBytesLE (w : BitVec 32) : List UInt8 :=
  [ UInt8.ofBitVec (w.setWidth 8), UInt8.ofBitVec ((w >>> 8).setWidth 8),
    UInt8.ofBitVec ((w >>> 16).setWidth 8), UInt8.ofBitVec ((w >>> 24).setWidth 8) ]

private theorem u32ToBytesLE_bswap32 (w : BitVec 32) :
    u32ToBytesLE (vrBswap32 w) =
      [ UInt8.ofBitVec ((w >>> 24).setWidth 8), UInt8.ofBitVec ((w >>> 16).setWidth 8),
        UInt8.ofBitVec ((w >>> 8).setWidth 8), UInt8.ofBitVec (w.setWidth 8) ] := by
  have hb : ∀ (x y : BitVec 8), (∀ i < 8, x.getLsbD i = y.getLsbD i) → x = y :=
    fun _ _ h => BitVec.eq_of_getLsbD_eq h
  unfold u32ToBytesLE vrBswap32
  simp only [List.cons.injEq, and_true]
  refine ⟨congrArg UInt8.ofBitVec (hb _ _ fun i hi => ?_),
          congrArg UInt8.ofBitVec (hb _ _ fun i hi => ?_),
          congrArg UInt8.ofBitVec (hb _ _ fun i hi => ?_),
          congrArg UInt8.ofBitVec (hb _ _ fun i hi => ?_)⟩
  · simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_or, BitVec.getLsbD_and,
      BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, hi, decide_true, Bool.true_and]
    rw [mask_ff00_lsb i (by omega)]
    simp [show i < 24 by omega, show ¬(8 ≤ i) by omega]
  · simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_or, BitVec.getLsbD_and,
      BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, hi, decide_true, Bool.true_and]
    rw [mask_ff00_lsb (8 + i) (by omega), mask_ff00_lsb (8 + i - 8) (by omega)]
    simp [show 8 + i < 32 by omega, show 8 + i < 24 by omega, show 8 ≤ 8 + i by omega,
      show 8 + i < 16 by omega, show 8 + i - 8 = i by omega, show ¬(8 ≤ i) by omega,
      show 8 + (8 + i) = 16 + i by omega, bv32_getLsbD_ge w (24 + (8 + i)) (by omega)]
  · simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_or, BitVec.getLsbD_and,
      BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, hi, decide_true, Bool.true_and]
    rw [mask_ff00_lsb (16 + i) (by omega), mask_ff00_lsb (16 + i - 8) (by omega)]
    simp [show 16 + i < 32 by omega, show 16 + i < 24 by omega, show 8 ≤ 16 + i by omega,
      show ¬(16 + i < 16) by omega, show 16 + i - 8 = 8 + i by omega, show 8 ≤ 8 + i by omega,
      show 8 + i < 16 by omega, show ¬(16 + i < 8) by omega,
      bv32_getLsbD_ge w (24 + (16 + i)) (by omega)]
  · simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_or, BitVec.getLsbD_and,
      BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, hi, decide_true, Bool.true_and]
    rw [mask_ff00_lsb (24 + i) (by omega), mask_ff00_lsb (24 + i - 8) (by omega)]
    simp [show 24 + i < 32 by omega, show ¬(24 + i < 24) by omega, show 8 ≤ 24 + i by omega,
      show ¬(24 + i < 16) by omega, show ¬(24 + i - 8 < 16) by omega,
      show 24 + i - 24 = i by omega, bv32_getLsbD_ge w (24 + (24 + i)) (by omega)]

theorem sha512BitLenBswap_bytes_eq (blocks pos : Nat) (hBlk : blocks < 2 ^ 25) (hPos : pos < 128) :
    let (s4, s6, s0, s8) := sha512BitLenBswap (BitVec.ofNat 32 blocks) 0#32 0#32 0#32
      (BitVec.ofNat 32 pos)
    u32ToBytesLE s4 ++ u32ToBytesLE s6 ++ u32ToBytesLE s0 ++ u32ToBytesLE s8 =
      u128ToBytesBE (8 * (128 * blocks + pos)) := by
  have hPos32 : (BitVec.ofNat 32 pos).toNat < 128 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hPos
  dsimp only
  rw [sha512BitLenBswap_eq_bswap32 _ _ _ _ _ hPos32]
  have hZ : ((0#32 : BitVec 32) <<< 10 ||| (0#32 : BitVec 32) >>> 22) = 0#32 := by decide
  rw [hZ, u32ToBytesLE_bswap32, u32ToBytesLE_bswap32, u32ToBytesLE_bswap32]
  have hHi64 : 8 * (128 * blocks + pos) / 2 ^ 64 = 0 := by omega
  unfold u128ToBytesBE u64ToBytesBE
  rw [hHi64]
  have hLo : 8 * (128 * blocks + pos) = blocks * 1024 + pos * 8 := by omega
  rw [hLo]
  have hByte : ∀ (n k : Nat), k ≤ 56 →
      ((BitVec.ofNat 64 n >>> k).setWidth 8) = BitVec.ofNat 8 (n / 2 ^ k) := by
    intro n k hk; apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
        BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
    have h64 : (2 : Nat) ^ 64 = 2 ^ k * 2 ^ (64 - k) := by
      rw [← Nat.pow_add, show k + (64 - k) = 64 by omega]
    rw [h64, Nat.mod_mul_right_div_self,
        Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by omega))]
  have hLo0 : ((BitVec.ofNat 32 blocks <<< 10) ||| (BitVec.ofNat 32 pos <<< 3)).toNat =
      (blocks * 1024 + pos * 8) % 2 ^ 32 := by
    rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_shiftLeft,
        BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : blocks < 2 ^ 32),
        Nat.mod_eq_of_lt (by omega : pos < 2 ^ 32),
        Nat.shiftLeft_eq, Nat.shiftLeft_eq,
        Nat.mod_eq_of_lt (by omega : pos * 2 ^ 3 < 2 ^ 32)]
    have hMod : (blocks * 2 ^ 10) % 2 ^ 32 = (blocks % 2 ^ 22) * 2 ^ 10 := by
      rw [show (2 : Nat) ^ 32 = 2 ^ 22 * 2 ^ 10 by decide, Nat.mul_mod_mul_right]
    rw [hMod, nat_or_add_shift (s := 10) (by omega)]
    have hSp : blocks = blocks % 2 ^ 22 + blocks / 2 ^ 22 * 2 ^ 22 := by
      rw [Nat.mul_comm, Nat.mod_add_div]
    conv => rhs; rw [hSp]
    have hM22 : blocks % 2 ^ 22 < 2 ^ 22 := Nat.mod_lt blocks (by decide)
    have hP22 : (2 : Nat) ^ 22 = 4194304 := rfl
    have hP10 : (2 : Nat) ^ 10 = 1024 := rfl
    have hP32 : (2 : Nat) ^ 32 = 4294967296 := rfl
    have hEq : (blocks % 2 ^ 22 + blocks / 2 ^ 22 * 2 ^ 22) * 1024 + pos * 8 =
        (blocks % 2 ^ 22 * 1024 + pos * 8) + blocks / 2 ^ 22 * 2 ^ 32 := by omega
    rw [hEq, Nat.add_mul_mod_self_right,
        Nat.mod_eq_of_lt (by omega : blocks % 2 ^ 22 * 1024 + pos * 8 < 2 ^ 32)]
    omega
  have hLo1 : (((0#32 : BitVec 32) <<< 10) ||| (BitVec.ofNat 32 blocks >>> 22)).toNat =
      (blocks * 1024 + pos * 8) / 2 ^ 32 := by
    rw [show (0#32 : BitVec 32) <<< 10 = 0#32 by decide, BitVec.zero_or,
        BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
        Nat.shiftRight_eq_div_pow]
    omega
  have hBv8 : ∀ (w : BitVec 32) (k : Nat),
      ((w >>> k).setWidth 8) = BitVec.ofNat 8 (w.toNat / 2 ^ k) := fun w k => by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
        Nat.shiftRight_eq_div_pow]
  have hModDiv : ∀ (n s : Nat), s ≤ 24 → (n % 2 ^ 32) / 2 ^ s % 2 ^ 8 = (n / 2 ^ s) % 2 ^ 8 := by
    intro n s hs
    rw [show (2 : Nat) ^ 32 = 2 ^ s * 2 ^ (32 - s) by
          rw [← Nat.pow_add, show s + (32 - s) = 32 by omega],
        Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by omega))]
  have hDivDiv : ∀ (n s : Nat), (n / 2 ^ 32) / 2 ^ s = n / 2 ^ (32 + s) := by
    intro n s; rw [Nat.div_div_eq_div_mul, ← Nat.pow_add]
  simp only [List.cons_append, List.nil_append, List.cons.injEq, and_true]
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply congrArg UInt8.ofBitVec; rw [hBv8, hByte _ 56 (by decide)]
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat]; rw [hLo1, hDivDiv]
  · apply congrArg UInt8.ofBitVec; rw [hBv8, hByte _ 48 (by decide)]
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat]; rw [hLo1, hDivDiv]
  · apply congrArg UInt8.ofBitVec; rw [hBv8, hByte _ 40 (by decide)]
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat]; rw [hLo1, hDivDiv]
  · apply congrArg UInt8.ofBitVec
    rw [show ((((0#32 : BitVec 32) <<< 10 ||| BitVec.ofNat 32 blocks >>> 22).setWidth 8)) =
        (((0#32 : BitVec 32) <<< 10 ||| BitVec.ofNat 32 blocks >>> 22) >>> 0).setWidth 8 from rfl,
        hBv8, hByte _ 32 (by decide)]
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat]
    rw [hLo1, Nat.pow_zero, Nat.div_one]
  · apply congrArg UInt8.ofBitVec; rw [hBv8, hByte _ 24 (by decide)]
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat]
    rw [hLo0, hModDiv _ 24 (by decide)]
  · apply congrArg UInt8.ofBitVec; rw [hBv8, hByte _ 16 (by decide)]
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat]
    rw [hLo0, hModDiv _ 16 (by decide)]
  · apply congrArg UInt8.ofBitVec; rw [hBv8, hByte _ 8 (by decide)]
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat]
    rw [hLo0, hModDiv _ 8 (by decide)]
  · apply congrArg UInt8.ofBitVec
    rw [show ((((BitVec.ofNat 32 blocks <<< 10 ||| BitVec.ofNat 32 pos <<< 3).setWidth 8))) =
        (((BitVec.ofNat 32 blocks <<< 10 ||| BitVec.ofNat 32 pos <<< 3) >>> 0).setWidth 8) from rfl,
        show (BitVec.ofNat 64 (blocks * 1024 + pos * 8)).setWidth 8 =
        ((BitVec.ofNat 64 (blocks * 1024 + pos * 8) >>> 0).setWidth 8) from rfl,
        hBv8, hByte _ 0 (by decide)]
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat]
    rw [hLo0, Nat.pow_zero, Nat.div_one, Nat.div_one, Nat.mod_mod_of_dvd _ (by decide)]

private theorem replicate_add_vr (a b : Nat) (x : UInt8) :
    List.replicate (a + b) x = List.replicate a x ++ List.replicate b x := by
  induction a with
  | zero => simp
  | succ k ih => rw [Nat.succ_add, List.replicate_succ, List.replicate_succ, ih]; rfl

/-- Exact streaming SHA-512 padding identity: splitting `msg` into `128`-byte full blocks
(`blocks = msg.length / 128`) plus tail `tail = msg.drop (128 * blocks)` (`pos = msg.length % 128`)
and padding into 1 block (`pos < 112`) or 2 blocks (`112 ≤ pos < 128`) equals `sha512Pad msg`. -/
theorem sha512Pad_of_blocks_tail (msg : List UInt8) :
    let blocks := msg.length / 128
    let pos := msg.length % 128
    let full := msg.take (128 * blocks)
    let tail := msg.drop (128 * blocks)
    let pad1 := tail ++ [0x80] ++ List.replicate (127 - pos) 0
    let len16 := u128ToBytesBE (8 * (128 * blocks + pos))
    sha512Pad msg =
      if pos < 112 then
        full ++ (tail ++ [0x80] ++ List.replicate (111 - pos) 0 ++ len16)
      else
        full ++ pad1 ++ (List.replicate 112 0 ++ len16) := by
  intro blocks pos full tail pad1 len16
  have hLen : 128 * blocks + pos = msg.length := by
    dsimp only [blocks, pos]; exact Nat.div_add_mod msg.length 128
  have hSplit : full ++ tail = msg := List.take_append_drop (128 * blocks) msg
  unfold sha512Pad sha512ZeroPadCount
  dsimp only [len16, pad1]
  have hModEq : msg.length % 128 = pos := rfl
  rw [hModEq, ← hLen]
  conv => lhs; rw [← hSplit]
  by_cases hp : pos < 112
  · simp only [hp, ↓reduceIte, List.append_assoc]
  · simp only [hp, ↓reduceIte, replicate_add_vr (127 - pos) 112 0, List.append_assoc]


/-! ## 4. Curve Negation & `NafTable5EntryOk` Mod-`p25519` Congruence -/

private theorem feAdd_mod_vr {a1 a2 b1 b2 : Nat}
    (ha : a1 % p25519 = a2 % p25519) (hb : b1 % p25519 = b2 % p25519) :
    feAdd a1 b1 = feAdd a2 b2 := by
  unfold feAdd; rw [Nat.add_mod, ha, hb, ← Nat.add_mod]

private theorem feSub_mod_vr {a1 a2 b1 b2 : Nat}
    (ha : a1 % p25519 = a2 % p25519) (hb : b1 % p25519 = b2 % p25519) :
    feSub a1 b1 = feSub a2 b2 := by
  unfold feSub
  have hp : 0 < p25519 := by decide
  have hb1 : b1 % p25519 ≤ p25519 := Nat.le_of_lt (Nat.mod_lt b1 hp)
  have hb2 : b2 % p25519 ≤ p25519 := Nat.le_of_lt (Nat.mod_lt b2 hp)
  rw [Nat.add_sub_assoc hb1, Nat.add_sub_assoc hb2, Nat.add_mod a1, Nat.add_mod a2, ha, hb]

private theorem feMul_mod_vr {a1 a2 b1 b2 : Nat}
    (ha : a1 % p25519 = a2 % p25519) (hb : b1 % p25519 = b2 % p25519) :
    feMul a1 b1 = feMul a2 b2 := by
  unfold feMul; rw [Nat.mul_mod, ha, hb, ← Nat.mul_mod]

private theorem feSqr_mod_vr {a1 a2 : Nat} (ha : a1 % p25519 = a2 % p25519) :
    feSqr a1 = feSqr a2 := feMul_mod_vr ha ha

private theorem extPoint_add_mod_congr {P1 P2 Q1 Q2 : ExtPoint}
    (hP : P1.X % p25519 = P2.X % p25519 ∧ P1.Y % p25519 = P2.Y % p25519 ∧
          P1.Z % p25519 = P2.Z % p25519 ∧ P1.T % p25519 = P2.T % p25519)
    (hQ : Q1.X % p25519 = Q2.X % p25519 ∧ Q1.Y % p25519 = Q2.Y % p25519 ∧
          Q1.Z % p25519 = Q2.Z % p25519 ∧ Q1.T % p25519 = Q2.T % p25519) :
    edPointAdd P1 Q1 = edPointAdd P2 Q2 := by
  unfold edPointAdd
  dsimp only
  rw [feSub_mod_vr hP.2.1 hP.1, feSub_mod_vr hQ.2.1 hQ.1,
      feAdd_mod_vr hP.2.1 hP.1, feAdd_mod_vr hQ.2.1 hQ.1,
      feMul_mod_vr (congrArg (· % p25519) (feMul_mod_vr rfl hP.2.2.2)) hQ.2.2.2,
      feMul_mod_vr hP.2.2.1 hQ.2.2.1]

private theorem extPoint_double_mod_congr {P1 P2 : ExtPoint}
    (hP : P1.X % p25519 = P2.X % p25519 ∧ P1.Y % p25519 = P2.Y % p25519 ∧
          P1.Z % p25519 = P2.Z % p25519 ∧ P1.T % p25519 = P2.T % p25519) :
    edPointDouble P1 = edPointDouble P2 := by
  unfold edPointDouble; dsimp only
  rw [feSqr_mod_vr hP.1, feSqr_mod_vr hP.2.1, feSqr_mod_vr hP.2.2.1, feAdd_mod_vr hP.1 hP.2.1]

theorem extToProjNiels_edOddMul_mod_congr {P1 P2 : ExtPoint}
    (hP : P1.X % p25519 = P2.X % p25519 ∧ P1.Y % p25519 = P2.Y % p25519 ∧
          P1.Z % p25519 = P2.Z % p25519 ∧ P1.T % p25519 = P2.T % p25519) :
    ∀ j, extToProjNiels (edOddMul P1 j) = extToProjNiels (edOddMul P2 j)
  | 0 => by
    unfold edOddMul extToProjNiels
    rw [feAdd_mod_vr hP.2.1 hP.1, feSub_mod_vr hP.2.1 hP.1, hP.2.2.1,
        feMul_mod_vr rfl hP.2.2.2]
  | j + 1 => by
    have hStep : ∀ n, edOddMul P1 (n + 1) = edOddMul P2 (n + 1) := by
      intro n
      induction n with
      | zero =>
        rw [edOddMul_succ, edOddMul_succ, edOddMul_zero, edOddMul_zero,
            extPoint_double_mod_congr hP]
        exact extPoint_add_mod_congr ⟨rfl, rfl, rfl, rfl⟩ hP
      | succ k ih =>
        rw [edOddMul_succ P1 (k + 1), edOddMul_succ P2 (k + 1), ih, extPoint_double_mod_congr hP]
    rw [hStep j]

theorem nafTable5EntryOk_mod_congr {P1 P2 : ExtPoint} {w : Nat → BitVec 32} {j : Nat}
    (hP : P1.X % p25519 = P2.X % p25519 ∧ P1.Y % p25519 = P2.Y % p25519 ∧
          P1.Z % p25519 = P2.Z % p25519 ∧ P1.T % p25519 = P2.T % p25519)
    (hOk : NafTable5EntryOk P1 w j) : NafTable5EntryOk P2 w j := by
  unfold NafTable5EntryOk at hOk ⊢
  rw [← extToProjNiels_edOddMul_mod_congr hP j]; exact hOk

theorem edPointNeg_mod_eq {xW yW zW tW nxW ntW : Nat → BitVec 32} {A : ExtPoint}
    (hAX : feVal xW % p25519 = A.X % p25519) (hAY : feVal yW % p25519 = A.Y % p25519)
    (hAZ : feVal zW % p25519 = A.Z % p25519) (hAT : feVal tW % p25519 = A.T % p25519)
    (hNX : feVal nxW % p25519 = feNeg (feVal xW))
    (hNT : feVal ntW % p25519 = feNeg (feVal tW)) :
    let P1 : ExtPoint := ⟨feVal nxW, feVal yW, feVal zW, feVal ntW⟩
    let P2 : ExtPoint := edPointNeg A
    P1.X % p25519 = P2.X % p25519 ∧ P1.Y % p25519 = P2.Y % p25519 ∧
    P1.Z % p25519 = P2.Z % p25519 ∧ P1.T % p25519 = P2.T % p25519 := by
  have hNegMod : ∀ a b : Nat, a % p25519 = b % p25519 → feNeg a = feNeg b := fun a b hab => by
    unfold feNeg feSub; rw [hab]
  have hModFeNeg : ∀ a : Nat, feNeg a % p25519 = feNeg a := fun a =>
    Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide : 0 < p25519))
  refine ⟨?_, ?_, ?_, ?_⟩
  · dsimp only [edPointNeg]; rw [hNX, hNegMod _ _ hAX, hModFeNeg]
  · dsimp only [edPointNeg]; rw [hAY, Nat.mod_mod]
  · dsimp only [edPointNeg]; rw [hAZ, Nat.mod_mod]
  · dsimp only [edPointNeg]; rw [hNT, hNegMod _ _ hAT, hModFeNeg]

end -- public section

/--
info: 'LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.scalarWide_val'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms scalarWide_val

/--
info: 'LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.sha512BitLenBswap_bytes_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms sha512BitLenBswap_bytes_eq

/--
info: 'LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.nafTable5EntryOk_mod_congr'
depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms nafTable5EntryOk_mod_congr

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0
