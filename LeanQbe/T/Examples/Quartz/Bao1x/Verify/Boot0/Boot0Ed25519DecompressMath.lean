/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0Ed25519SqProof

/-!
# Pure Algebra & `.rodata` Bridges for `CompressedEdwardsY::decompress` (`0x6001_1232`)
(`LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0Ed25519DecompressMath`)

Strictly `<= std3` (`[propext, Classical.choice, Quot.sound]`), zero-`sorry`, zero-`native_decide`,
zero-`bv_decide`, zero 255-bit `omega`:
1. `.rodata` word-region bridges and `Fe2625TightBound` certificates for `RODATA_FE2625_ONE`,
   `RODATA_EDWARDS_D`, and `RODATA_SQRT_M1`.
2. Exact 32-byte → 10-limb `FieldElement2625::from_bytes` identity:
   `fe2625Val64 L = leBytesToNat ((List.range 32).map b) % 2 ^ 255` and
   `leBytesToNat ((List.range 32).map b) / 2 ^ 255 = (b 31).toNat / 128`.
3. Pure `Nat` soundness of `curve25519-dalek`'s `sqrt_ratio_i(u, v)` + sign selection
   (`dalekDecompress_sound`): exact extended twisted Edwards curve equation (`ExtPoint.Valid`,
   `ExtPoint.OnCurve`, `Z = 1`, `T = feMul X Y`, `Y = yRaw % p25519`, `X ≠ 0 → X % 2 = sign`),
   faithfully capturing `curve25519-dalek`'s non-canonical `yRaw ≥ p25519` modular reduction
   (`fe2625_reduce`) and acceptance of negative zero `(X = 0, sign = 1)`. Proves exact equivalence
   to `Ed25519.Spec.edPointDecode` on canonical inputs (`yRaw < p25519 ∧ ¬(X = 0 ∧ sign = 1)`),
   with automatic exclusion of `(X = 0, sign = 1)` under `¬edIsSmallOrder P` (making it 100% sound
   both for the 4 canonical burned-in root keys and for `verify_prehashed`/`verify_strict`, where
   `memcmp(R'.compress(), sig.take 32, 32) == 0` enforces canonical `edPointEncode` via
   `edPointDecode_edPointEncode`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0

open Kraken.RISCV
open LeanQbe.T.Examples.Crypto.Ed25519

/-! ## 1. `.rodata` Bridges & `Fe2625TightBound` for `ONE`, `EDWARDS_D`, `SQRT_M1` -/

public theorem rodata_d_eq_word :
    (CryptoRegionV2.rodata RODATA_EDWARDS_D_OFF 40).asSep =
      (CryptoRegionV2.word 0x6001_6920#32 10
        (fun i => boot0U32At (RODATA_EDWARDS_D_OFF + 4 * i))).asSep := by
  unfold CryptoRegionV2.asSep CryptoRegionV2.toBytes CryptoRegionV2.base; dsimp only
  exact congrArg (fun bs : List UInt8 => Eq (bs.At 0x6001_6920#32)) (by decide)

public theorem rodata_sqrt_m1_eq_word :
    (CryptoRegionV2.rodata RODATA_SQRT_M1_OFF 40).asSep =
      (CryptoRegionV2.word 0x6001_6948#32 10
        (fun i => boot0U32At (RODATA_SQRT_M1_OFF + 4 * i))).asSep := by
  unfold CryptoRegionV2.asSep CryptoRegionV2.toBytes CryptoRegionV2.base; dsimp only
  exact congrArg (fun bs : List UInt8 => Eq (bs.At 0x6001_6948#32)) (by decide)

public theorem rodata_d_val :
    fe2625Val (fun i : Fin 10 => boot0U32At (RODATA_EDWARDS_D_OFF + 4 * i.val)) = edD :=
  bao1xBoot0_ed25519_rodata_exact.2.2.1

public theorem rodata_sqrt_m1_val :
    fe2625Val (fun i : Fin 10 => boot0U32At (RODATA_SQRT_M1_OFF + 4 * i.val)) = edSqrtM1 :=
  bao1xBoot0_ed25519_rodata_exact.2.2.2.2.1

private theorem fe2625TightBound_of_limbs (w : Nat → BitVec 32)
    (h0 : (w 0).toNat < 2 ^ 26) (h1 : (w 1).toNat < 3 * 2 ^ 24)
    (h2 : (w 2).toNat < 2 ^ 26) (h3 : (w 3).toNat < 3 * 2 ^ 24)
    (h4 : (w 4).toNat < 2 ^ 26) (h5 : (w 5).toNat < 3 * 2 ^ 24)
    (h6 : (w 6).toNat < 2 ^ 26) (h7 : (w 7).toNat < 3 * 2 ^ 24)
    (h8 : (w 8).toNat < 2 ^ 26) (h9 : (w 9).toNat < 3 * 2 ^ 24) :
    Fe2625TightBound (fun i => w i.val) := by
  have hE : ∀ n, n % 2 = 0 → (if n % 2 = 0 then 2 ^ 26 else 3 * 2 ^ 24) = 2 ^ 26 :=
    fun _ h => ite_eq_left h
  have hO : ∀ n, n % 2 ≠ 0 → (if n % 2 = 0 then 2 ^ 26 else 3 * 2 ^ 24) = 3 * 2 ^ 24 :=
    fun _ h => ite_eq_right h
  intro ⟨k, hk⟩; dsimp only [Fe2625TightBound]
  by_cases h : k = 0; · subst h; rw [hE 0 rfl]; exact h0
  by_cases h : k = 1; · subst h; rw [hO 1 (by decide)]; exact h1
  by_cases h : k = 2; · subst h; rw [hE 2 rfl]; exact h2
  by_cases h : k = 3; · subst h; rw [hO 3 (by decide)]; exact h3
  by_cases h : k = 4; · subst h; rw [hE 4 rfl]; exact h4
  by_cases h : k = 5; · subst h; rw [hO 5 (by decide)]; exact h5
  by_cases h : k = 6; · subst h; rw [hE 6 rfl]; exact h6
  by_cases h : k = 7; · subst h; rw [hO 7 (by decide)]; exact h7
  by_cases h : k = 8; · subst h; rw [hE 8 rfl]; exact h8
  have h : k = 9 := by omega
  subst h; rw [hO 9 (by decide)]; exact h9

public theorem rodata_one_tight :
    Fe2625TightBound (fun i : Fin 10 => boot0U32At (RODATA_FE2625_ONE_OFF + 4 * i.val)) :=
  fe2625TightBound_of_limbs (fun i => boot0U32At (RODATA_FE2625_ONE_OFF + 4 * i))
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)

public theorem rodata_d_tight :
    Fe2625TightBound (fun i : Fin 10 => boot0U32At (RODATA_EDWARDS_D_OFF + 4 * i.val)) :=
  fe2625TightBound_of_limbs (fun i => boot0U32At (RODATA_EDWARDS_D_OFF + 4 * i))
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)

public theorem rodata_sqrt_m1_tight :
    Fe2625TightBound (fun i : Fin 10 => boot0U32At (RODATA_SQRT_M1_OFF + 4 * i.val)) :=
  fe2625TightBound_of_limbs (fun i => boot0U32At (RODATA_SQRT_M1_OFF + 4 * i))
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)


/-! ## 2. Exact 32-Byte → 10-Limb `FieldElement2625::from_bytes` Identity -/

/-- Exact 10 unreduced 32-bit limbs constructed by `0x6001_1264..0x6001_1374` from 32 bytes `b`. -/
@[expose] public def dalekFromBytesLimbs (b : Nat → UInt8) : Fin 10 → BitVec 32 :=
  let v (i : Nat) : BitVec 32 := (b i).toBitVec.zeroExtend 32
  fun i =>
    match i.val with
    | 0 => ((v 1 <<< 8) ||| v 0) ||| ((v 2 <<< 16) ||| (v 3 <<< 24))
    | 1 => ((v 5 <<< 14) ||| (v 4 <<< 6)) ||| (v 6 <<< 22)
    | 2 => ((v 8 <<< 13) ||| (v 7 <<< 5)) ||| (v 9 <<< 21)
    | 3 => ((v 11 <<< 11) ||| (v 10 <<< 3)) ||| (v 12 <<< 19)
    | 4 => ((v 14 <<< 10) ||| (v 13 <<< 2)) ||| (v 15 <<< 18)
    | 5 => ((v 17 <<< 8) ||| v 16) ||| ((v 18 <<< 16) ||| (v 19 <<< 24))
    | 6 => ((v 20 <<< 7) ||| (v 21 <<< 15)) ||| (v 22 <<< 23)
    | 7 => ((v 23 <<< 5) ||| (v 24 <<< 13)) ||| (v 25 <<< 21)
    | 8 => ((v 27 <<< 12) ||| (v 26 <<< 4)) ||| (v 28 <<< 20)
    | _ => ((v 30 <<< 10) ||| (v 29 <<< 2)) ||| ((v 31 <<< 25) >>> 7)

private theorem u8_zext32_toNat (x : UInt8) : (x.toBitVec.zeroExtend 32).toNat = x.toNat := by
  change (x.toBitVec.setWidth 32).toNat = x.toBitVec.toNat
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans x.toBitVec.isLt (by decide))]

private theorem nat_testBit_div_two (n i : Nat) : (n / 2).testBit i = n.testBit (i + 1) := by
  rw [Nat.testBit, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
      Nat.pow_succ, Nat.mul_comm, Nat.div_div_eq_div_mul]

private theorem nat_or_eq_add_of_and_zero : ∀ (a b : Nat), a &&& b = 0 → (a ||| b) = a + b := by
  intro a
  induction a using Nat.strongRecOn with
  | ind a ih =>
    intro b hAnd
    by_cases ha0 : a = 0
    · subst ha0; simp
    · have hDivAnd : (a / 2) &&& (b / 2) = 0 := by
        apply Nat.eq_of_testBit_eq; intro i
        rw [Nat.testBit_and, nat_testBit_div_two, nat_testBit_div_two, ← Nat.testBit_and,
            hAnd, Nat.zero_testBit, Nat.zero_testBit]
      have hDivOr : (a ||| b) / 2 = (a / 2) ||| (b / 2) := by
        apply Nat.eq_of_testBit_eq; intro i
        rw [nat_testBit_div_two, Nat.testBit_or, Nat.testBit_or, nat_testBit_div_two,
            nat_testBit_div_two]
      have hModAnd : (a % 2 = 1 → b % 2 = 0) := by
        intro ha1
        have h0 : (a &&& b).testBit 0 = false := by rw [hAnd]; rfl
        rw [Nat.testBit_and, Nat.testBit_zero, Nat.testBit_zero] at h0
        simp [ha1] at h0
        omega
      have hModOr : (a ||| b) % 2 = a % 2 + b % 2 := by
        have h0 : (a ||| b).testBit 0 = (a.testBit 0 || b.testBit 0) := Nat.testBit_or a b 0
        rw [Nat.testBit_zero, Nat.testBit_zero, Nat.testBit_zero] at h0
        have ha2 := Nat.mod_lt a (by decide : 0 < 2)
        have hb2 := Nat.mod_lt b (by decide : 0 < 2)
        have ho2 := Nat.mod_lt (a ||| b) (by decide : 0 < 2)
        by_cases ha1 : a % 2 = 1
        · have hb0 := hModAnd ha1
          rw [ha1, hb0] at h0
          have h1 : decide ((a ||| b) % 2 = 1) = true := by simpa using h0
          have h2 : (a ||| b) % 2 = 1 := of_decide_eq_true h1
          omega
        · by_cases hb1 : b % 2 = 1
          · have ha0 : a % 2 = 0 := by omega
            rw [ha0, hb1] at h0
            have h1 : decide ((a ||| b) % 2 = 1) = true := by simpa using h0
            have h2 : (a ||| b) % 2 = 1 := of_decide_eq_true h1
            omega
          · have ha0 : a % 2 = 0 := by omega
            have hb0 : b % 2 = 0 := by omega
            rw [ha0, hb0] at h0
            have h1 : decide ((a ||| b) % 2 = 1) = false := by simpa using h0
            have h2 : ¬((a ||| b) % 2 = 1) := of_decide_eq_false h1
            omega
      have hIH := ih (a / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero ha0) (by decide)) (b / 2) hDivAnd
      have hd1 := Nat.div_add_mod (a ||| b) 2
      have hd2 := Nat.div_add_mod a 2
      have hd3 := Nat.div_add_mod b 2
      rw [hDivOr, hIH, hModOr] at hd1; omega

private theorem nat_or_mul_pow {a b k : Nat} (ha : a < 2 ^ k) :
    (a ||| (b * 2 ^ k)) = a + b * 2 ^ k := by
  apply nat_or_eq_add_of_and_zero
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_and, Nat.zero_testBit]
  by_cases hi : i < k
  · rw [Nat.mul_comm, Nat.testBit_two_pow_mul, decide_eq_false (Nat.not_le.mpr hi)]; simp
  · have hF : a.testBit i = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le ha
      (Nat.pow_le_pow_right (by decide) (by omega)))
    rw [hF]; rfl

private theorem bv32_shl_u8_toNat (x : UInt8) (s : Nat) (hs : s ≤ 24) :
    ((x.toBitVec.zeroExtend 32) <<< s).toNat = x.toNat * 2 ^ s := by
  rw [BitVec.toNat_shiftLeft, u8_zext32_toNat, Nat.shiftLeft_eq]
  have hx := x.toNat_lt
  have hpow : 2 ^ s ≤ 2 ^ 24 := Nat.pow_le_pow_right (by decide) hs
  have hlt : x.toNat * 2 ^ s < 2 ^ 32 := by
    have h1 := Nat.mul_le_mul_left x.toNat hpow; omega
  exact Nat.mod_eq_of_lt hlt

private theorem bv32_shl25_shr7_u8 (x : UInt8) :
    (((x.toBitVec.zeroExtend 32) <<< 25) >>> 7).toNat = (x.toNat % 128) * 2 ^ 18 := by
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, u8_zext32_toNat,
      Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  have hmod : x.toNat * 2 ^ 25 % 2 ^ 32 = (x.toNat % 128) * 2 ^ 25 := by
    rw [show (2 : Nat) ^ 32 = 128 * 2 ^ 25 from rfl, Nat.mul_mod_mul_right]
  rw [hmod, show (2 : Nat) ^ 25 = 2 ^ 18 * 2 ^ 7 from rfl, ← Nat.mul_assoc,
      Nat.mul_div_cancel _ (by decide)]

private theorem or3_toNat (a b c : UInt8) (s : Nat) (hs : s ≤ 8) :
    (((b.toBitVec.zeroExtend 32 <<< (s + 8)) ||| (a.toBitVec.zeroExtend 32 <<< s)) |||
      (c.toBitVec.zeroExtend 32 <<< (s + 16))).toNat =
      (a.toNat + b.toNat * 2 ^ 8 + c.toNat * 2 ^ 16) * 2 ^ s := by
  have ha := a.toNat_lt; have hb := b.toNat_lt
  have haS : a.toNat * 2 ^ s < 2 ^ (s + 8) := by
    rw [Nat.pow_add, Nat.mul_comm (2 ^ s)]
    exact Nat.mul_lt_mul_of_pos_right ha (Nat.two_pow_pos s)
  have habS : a.toNat * 2 ^ s + b.toNat * 2 ^ (s + 8) < 2 ^ (s + 16) := by
    have hB : (b.toNat + 1) * 2 ^ (s + 8) ≤ 2 ^ 8 * 2 ^ (s + 8) :=
      Nat.mul_le_mul_right _ (by omega)
    rw [Nat.add_mul, Nat.one_mul] at hB
    rw [show (2 : Nat) ^ (s + 16) = 2 ^ 8 * 2 ^ (s + 8) by
      rw [← Nat.pow_add, show 8 + (s + 8) = s + 16 by omega]]
    omega
  rw [BitVec.toNat_or, BitVec.toNat_or, bv32_shl_u8_toNat a s (by omega),
      bv32_shl_u8_toNat b (s + 8) (by omega), bv32_shl_u8_toNat c (s + 16) (by omega),
      Nat.or_comm (b.toNat * 2 ^ (s + 8)), nat_or_mul_pow haS, nat_or_mul_pow habS]
  rw [Nat.pow_add, Nat.pow_add, Nat.add_mul, Nat.add_mul, Nat.mul_assoc, Nat.mul_assoc,
      Nat.mul_comm (2 ^ s) (2 ^ 8), Nat.mul_comm (2 ^ s) (2 ^ 16),
      ← Nat.mul_assoc b.toNat, ← Nat.mul_assoc c.toNat]

private theorem or3_toNat_sw (a b c : UInt8) (s : Nat) (hs : s ≤ 8) :
    (((a.toBitVec.zeroExtend 32 <<< s) ||| (b.toBitVec.zeroExtend 32 <<< (s + 8))) |||
      (c.toBitVec.zeroExtend 32 <<< (s + 16))).toNat =
      (a.toNat + b.toNat * 2 ^ 8 + c.toNat * 2 ^ 16) * 2 ^ s := by
  rw [BitVec.or_comm (a.toBitVec.zeroExtend 32 <<< s)]; exact or3_toNat a b c s hs

private theorem or4_toNat (a b c d : UInt8) :
    (((b.toBitVec.zeroExtend 32 <<< 8) ||| a.toBitVec.zeroExtend 32) |||
      ((c.toBitVec.zeroExtend 32 <<< 16) ||| (d.toBitVec.zeroExtend 32 <<< 24))).toNat =
      a.toNat + b.toNat * 2 ^ 8 + c.toNat * 2 ^ 16 + d.toNat * 2 ^ 24 := by
  have ha := a.toNat_lt; have hb := b.toNat_lt; have hc := c.toNat_lt
  rw [BitVec.toNat_or, BitVec.toNat_or, BitVec.toNat_or, u8_zext32_toNat,
      bv32_shl_u8_toNat b 8 (by decide), bv32_shl_u8_toNat c 16 (by decide),
      bv32_shl_u8_toNat d 24 (by decide)]
  rw [Nat.or_comm (b.toNat * 2 ^ 8), nat_or_mul_pow (k := 8) (by omega)]
  have hcd : (c.toNat * 2 ^ 16 ||| d.toNat * 2 ^ 24) = (c.toNat + d.toNat * 2 ^ 8) * 2 ^ 16 := by
    rw [show d.toNat * 2 ^ 24 = (d.toNat * 2 ^ 8) * 2 ^ 16 from by rw [Nat.mul_assoc]]
    rw [show c.toNat * 2 ^ 16 ||| d.toNat * 2 ^ 8 * 2 ^ 16 =
          (c.toNat ||| d.toNat * 2 ^ 8) * 2 ^ 16 by
      apply Nat.eq_of_testBit_eq; intro i
      rw [Nat.testBit_or, Nat.mul_comm _ (2 ^ 16), Nat.mul_comm _ (2 ^ 16),
          Nat.mul_comm _ (2 ^ 16), Nat.testBit_two_pow_mul, Nat.testBit_two_pow_mul,
          Nat.testBit_two_pow_mul]
      by_cases hi : 16 ≤ i <;> simp [hi, Nat.testBit_or]]
    rw [nat_or_mul_pow (k := 8) (by omega)]
  rw [hcd, nat_or_mul_pow (k := 16) (by omega), Nat.add_mul, Nat.mul_assoc]
  rw [show (2 : Nat) ^ 8 * 2 ^ 16 = 2 ^ 24 from rfl, ← Nat.add_assoc]

private theorem or3_top_toNat (a b c : UInt8) :
    (((b.toBitVec.zeroExtend 32 <<< 10) ||| (a.toBitVec.zeroExtend 32 <<< 2)) |||
      ((c.toBitVec.zeroExtend 32 <<< 25) >>> 7)).toNat =
      (a.toNat + b.toNat * 2 ^ 8 + (c.toNat % 128) * 2 ^ 16) * 2 ^ 2 := by
  have ha := a.toNat_lt; have hb := b.toNat_lt
  rw [BitVec.toNat_or, BitVec.toNat_or, bv32_shl_u8_toNat a 2 (by decide),
      bv32_shl_u8_toNat b 10 (by decide), bv32_shl25_shr7_u8 c,
      Nat.or_comm (b.toNat * 2 ^ 10), nat_or_mul_pow (k := 10) (by omega),
      nat_or_mul_pow (k := 18) (by omega)]
  omega

private theorem pow2_mul {a b c : Nat} (h : a + b = c) : (2 : Nat) ^ a * 2 ^ b = 2 ^ c := by
  rw [← Nat.pow_add, h]

private theorem le4_fold (a b c d r : Nat) :
    a + 256 * (b + 256 * (c + 256 * (d + 256 * r))) =
      (a + b * 2 ^ 8 + c * 2 ^ 16 + d * 2 ^ 24) + r * 2 ^ 32 := by omega

private theorem le3_fold (a b c r : Nat) :
    a + 256 * (b + 256 * (c + 256 * r)) =
      (a + b * 2 ^ 8 + c * 2 ^ 16) + r * 2 ^ 24 := by omega

private theorem le16_fold (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 r : Nat) :
    a0 + 256 * (a1 + 256 * (a2 + 256 * (a3 + 256 * (a4 + 256 * (a5 + 256 * (a6 +
    256 * (a7 + 256 * (a8 + 256 * (a9 + 256 * (a10 + 256 * (a11 + 256 * (a12 +
    256 * (a13 + 256 * (a14 + 256 * (a15 + 256 * r))))))))))))))) =
    ((a0 + a1 * 2 ^ 8 + a2 * 2 ^ 16 + a3 * 2 ^ 24) +
     (a4 + a5 * 2 ^ 8 + a6 * 2 ^ 16) * 2 ^ 32 +
     (a7 + a8 * 2 ^ 8 + a9 * 2 ^ 16) * 2 ^ 56 +
     (a10 + a11 * 2 ^ 8 + a12 * 2 ^ 16) * 2 ^ 80 +
     (a13 + a14 * 2 ^ 8 + a15 * 2 ^ 16) * 2 ^ 104) + r * 2 ^ 128 := by
  rw [le4_fold a0 a1 a2 a3, le3_fold a4 a5 a6, le3_fold a7 a8 a9,
      le3_fold a10 a11 a12, le3_fold a13 a14 a15]
  rw [Nat.add_mul _ _ (2 ^ 32), Nat.mul_assoc _ (2 ^ 24) (2 ^ 32),
      pow2_mul (by decide : 24 + 32 = 56), Nat.add_mul _ _ (2 ^ 56),
      Nat.mul_assoc _ (2 ^ 24) (2 ^ 56), pow2_mul (by decide : 24 + 56 = 80),
      Nat.add_mul _ _ (2 ^ 80), Nat.mul_assoc _ (2 ^ 24) (2 ^ 80),
      pow2_mul (by decide : 24 + 80 = 104), Nat.add_mul _ _ (2 ^ 104),
      Nat.mul_assoc _ (2 ^ 24) (2 ^ 104), pow2_mul (by decide : 24 + 104 = 128)]
  rw [← Nat.add_assoc, ← Nat.add_assoc, ← Nat.add_assoc, ← Nat.add_assoc]

private theorem le16_end (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 : Nat) :
    a0 + 256 * (a1 + 256 * (a2 + 256 * (a3 + 256 * (a4 + 256 * (a5 + 256 * (a6 +
    256 * (a7 + 256 * (a8 + 256 * (a9 + 256 * (a10 + 256 * (a11 + 256 * (a12 +
    256 * (a13 + 256 * (a14 + 256 * a15)))))))))))))) =
    (a0 + a1 * 2 ^ 8 + a2 * 2 ^ 16 + a3 * 2 ^ 24) +
    (a4 + a5 * 2 ^ 8 + a6 * 2 ^ 16) * 2 ^ 32 +
    (a7 + a8 * 2 ^ 8 + a9 * 2 ^ 16) * 2 ^ 56 +
    (a10 + a11 * 2 ^ 8 + a12 * 2 ^ 16) * 2 ^ 80 +
    (a13 + a14 * 2 ^ 8 + a15 * 2 ^ 16) * 2 ^ 104 := by
  have h := le16_fold a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 0
  rw [Nat.zero_mul, Nat.mul_zero, Nat.add_zero, Nat.add_zero] at h; exact h

private theorem nat_pack_lt {x y k m c : Nat} (hc : k + m = c) (hx : x < 2 ^ k) (hy : y < 2 ^ m) :
    x + y * 2 ^ k < 2 ^ c := by
  have h1 : (y + 1) * 2 ^ k ≤ 2 ^ m * 2 ^ k := Nat.mul_le_mul_right _ hy
  rw [Nat.add_mul, Nat.one_mul] at h1
  rw [← hc, Nat.pow_add, Nat.mul_comm (2 ^ k)]
  exact Nat.lt_of_lt_of_le (Nat.add_lt_add_right hx _) (by rw [Nat.add_comm]; exact h1)

private theorem leBytes_split32 (b : Nat → UInt8) :
    let n (i : Nat) := (b i).toNat
    let lo16 :=
      (n 0 + n 1 * 2 ^ 8 + n 2 * 2 ^ 16 + n 3 * 2 ^ 24) +
      (n 4 + n 5 * 2 ^ 8 + n 6 * 2 ^ 16) * 2 ^ 32 +
      (n 7 + n 8 * 2 ^ 8 + n 9 * 2 ^ 16) * 2 ^ 56 +
      (n 10 + n 11 * 2 ^ 8 + n 12 * 2 ^ 16) * 2 ^ 80 +
      (n 13 + n 14 * 2 ^ 8 + n 15 * 2 ^ 16) * 2 ^ 104
    let hi16 :=
      (n 16 + n 17 * 2 ^ 8 + n 18 * 2 ^ 16 + n 19 * 2 ^ 24) +
      (n 20 + n 21 * 2 ^ 8 + n 22 * 2 ^ 16) * 2 ^ 32 +
      (n 23 + n 24 * 2 ^ 8 + n 25 * 2 ^ 16) * 2 ^ 56 +
      (n 26 + n 27 * 2 ^ 8 + n 28 * 2 ^ 16) * 2 ^ 80 +
      (n 29 + n 30 * 2 ^ 8 + (n 31 % 128) * 2 ^ 16) * 2 ^ 104
    leBytesToNat ((List.range 32).map b) = lo16 + hi16 * 2 ^ 128 + (n 31 / 128) * 2 ^ 255 ∧
    lo16 + hi16 * 2 ^ 128 < 2 ^ 255 := by
  intro n lo16 hi16
  have hRng : List.range 32 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15,
      16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] := by decide
  have h4lt (i0 i1 i2 i3 : Nat) : n i0 + n i1 * 2 ^ 8 + n i2 * 2 ^ 16 + n i3 * 2 ^ 24 < 2 ^ 32 := by
    have := (b i0).toNat_lt; have := (b i1).toNat_lt; have := (b i2).toNat_lt
    have := (b i3).toNat_lt; dsimp only [n]; omega
  have h3lt (i0 i1 i2 : Nat) : n i0 + n i1 * 2 ^ 8 + n i2 * 2 ^ 16 < 2 ^ 24 := by
    have := (b i0).toNat_lt; have := (b i1).toNat_lt; have := (b i2).toNat_lt
    dsimp only [n]; omega
  have h3top : n 29 + n 30 * 2 ^ 8 + (n 31 % 128) * 2 ^ 16 < 2 ^ 23 := by
    have := (b 29).toNat_lt; have := (b 30).toNat_lt; dsimp only [n]; omega
  have hLoLt : lo16 < 2 ^ 128 :=
    nat_pack_lt (by decide : 104 + 24 = 128)
      (nat_pack_lt (by decide : 80 + 24 = 104)
        (nat_pack_lt (by decide : 56 + 24 = 80)
          (nat_pack_lt (by decide : 32 + 24 = 56) (h4lt 0 1 2 3) (h3lt 4 5 6))
          (h3lt 7 8 9)) (h3lt 10 11 12)) (h3lt 13 14 15)
  have hHiLt : hi16 < 2 ^ 127 :=
    nat_pack_lt (by decide : 104 + 23 = 127)
      (nat_pack_lt (by decide : 80 + 24 = 104)
        (nat_pack_lt (by decide : 56 + 24 = 80)
          (nat_pack_lt (by decide : 32 + 24 = 56) (h4lt 16 17 18 19) (h3lt 20 21 22))
          (h3lt 23 24 25)) (h3lt 26 27 28)) h3top
  constructor
  · rw [hRng]; dsimp only [List.map, leBytesToNat]; simp only [Nat.mul_zero, Nat.add_zero]
    change n 0 + 256 * (n 1 + 256 * (n 2 + 256 * (n 3 + 256 * (n 4 + 256 * (n 5 + 256 * (n 6 +
      256 * (n 7 + 256 * (n 8 + 256 * (n 9 + 256 * (n 10 + 256 * (n 11 + 256 * (n 12 +
      256 * (n 13 + 256 * (n 14 + 256 * (n 15 + 256 * (n 16 + 256 * (n 17 + 256 * (n 18 +
      256 * (n 19 + 256 * (n 20 + 256 * (n 21 + 256 * (n 22 + 256 * (n 23 + 256 * (n 24 +
      256 * (n 25 + 256 * (n 26 + 256 * (n 27 + 256 * (n 28 + 256 * (n 29 + 256 * (n 30 +
      256 * n 31)))))))))))))))))))))))))))))) = _
    rw [le16_fold (n 0) (n 1) (n 2) (n 3) (n 4) (n 5) (n 6) (n 7) (n 8) (n 9)
          (n 10) (n 11) (n 12) (n 13) (n 14) (n 15),
        le16_end (n 16) (n 17) (n 18) (n 19) (n 20) (n 21) (n 22) (n 23) (n 24) (n 25)
          (n 26) (n 27) (n 28) (n 29) (n 30) (n 31)]
    have hHiEq :
        ((n 16 + n 17 * 2 ^ 8 + n 18 * 2 ^ 16 + n 19 * 2 ^ 24) +
         (n 20 + n 21 * 2 ^ 8 + n 22 * 2 ^ 16) * 2 ^ 32 +
         (n 23 + n 24 * 2 ^ 8 + n 25 * 2 ^ 16) * 2 ^ 56 +
         (n 26 + n 27 * 2 ^ 8 + n 28 * 2 ^ 16) * 2 ^ 80 +
         (n 29 + n 30 * 2 ^ 8 + n 31 * 2 ^ 16) * 2 ^ 104) =
        hi16 + (n 31 / 128) * 2 ^ 127 := by
      have h31 : n 29 + n 30 * 2 ^ 8 + n 31 * 2 ^ 16 =
          (n 29 + n 30 * 2 ^ 8 + (n 31 % 128) * 2 ^ 16) + (n 31 / 128) * 2 ^ 23 := by
        have := Nat.div_add_mod (n 31) 128; omega
      rw [h31, Nat.add_mul _ _ (2 ^ 104), Nat.mul_assoc _ (2 ^ 23) (2 ^ 104),
          pow2_mul (by decide : 23 + 104 = 127), ← Nat.add_assoc]
    rw [hHiEq, Nat.add_mul hi16 _ (2 ^ 128), Nat.mul_assoc _ (2 ^ 127) (2 ^ 128),
        pow2_mul (by decide : 127 + 128 = 255), ← Nat.add_assoc]
  · exact nat_pack_lt (by decide : 128 + 127 = 255) hLoLt hHiLt

private theorem pack128_eq (a0 a1 a2 a3 a4 : Nat) :
    a0 * 2 ^ 128 + (a1 * 2 ^ 160 + (a2 * 2 ^ 184 + (a3 * 2 ^ 208 + a4 * 2 ^ 232))) =
      (a0 + a1 * 2 ^ 32 + a2 * 2 ^ 56 + a3 * 2 ^ 80 + a4 * 2 ^ 104) * 2 ^ 128 := by
  rw [Nat.add_mul _ _ (2 ^ 128), Nat.add_mul _ _ (2 ^ 128), Nat.add_mul _ _ (2 ^ 128),
      Nat.add_mul _ _ (2 ^ 128),
      Nat.mul_assoc a1 (2 ^ 32) (2 ^ 128), pow2_mul (by decide : 32 + 128 = 160),
      Nat.mul_assoc a2 (2 ^ 56) (2 ^ 128), pow2_mul (by decide : 56 + 128 = 184),
      Nat.mul_assoc a3 (2 ^ 80) (2 ^ 128), pow2_mul (by decide : 80 + 128 = 208),
      Nat.mul_assoc a4 (2 ^ 104) (2 ^ 128), pow2_mul (by decide : 104 + 128 = 232),
      Nat.add_assoc, Nat.add_assoc, Nat.add_assoc]

/-- Exact algebraic soundness of `FieldElement2625::from_bytes` (`0x6001_1264..0x6001_1374`):
`fe2625Val64 L = leBytesToNat pk % 2 ^ 255`, `leBytesToNat pk / 2 ^ 255 = (pk 31).toNat / 128`,
and every 64-bit limb fits strictly `< 2 ^ 60` (`< 2 ^ 32`). -/
public theorem dalekFromBytesLimbs_val (b : Nat → UInt8) :
    let L : Fin 10 → BitVec 64 := fun i => (dalekFromBytesLimbs b i).zeroExtend 64
    fe2625Val64 L = leBytesToNat ((List.range 32).map b) % 2 ^ 255 ∧
    leBytesToNat ((List.range 32).map b) / 2 ^ 255 = (b 31).toNat / 128 ∧
    ∀ i : Fin 10, (L i).toNat < 2 ^ 60 := by
  intro L
  have hz : ∀ x : BitVec 32, (x.zeroExtend 64).toNat = x.toNat := fun x => by
    change (x.setWidth 64).toNat = x.toNat
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans x.isLt (by decide))]
  obtain ⟨hSplit, hLt⟩ := leBytes_split32 b
  have hMod : leBytesToNat ((List.range 32).map b) % 2 ^ 255 =
      ((b 0).toNat + (b 1).toNat * 2 ^ 8 + (b 2).toNat * 2 ^ 16 + (b 3).toNat * 2 ^ 24 +
        ((b 4).toNat + (b 5).toNat * 2 ^ 8 + (b 6).toNat * 2 ^ 16) * 2 ^ 32 +
        ((b 7).toNat + (b 8).toNat * 2 ^ 8 + (b 9).toNat * 2 ^ 16) * 2 ^ 56 +
        ((b 10).toNat + (b 11).toNat * 2 ^ 8 + (b 12).toNat * 2 ^ 16) * 2 ^ 80 +
        ((b 13).toNat + (b 14).toNat * 2 ^ 8 + (b 15).toNat * 2 ^ 16) * 2 ^ 104) +
      (((b 16).toNat + (b 17).toNat * 2 ^ 8 + (b 18).toNat * 2 ^ 16 + (b 19).toNat * 2 ^ 24) +
        ((b 20).toNat + (b 21).toNat * 2 ^ 8 + (b 22).toNat * 2 ^ 16) * 2 ^ 32 +
        ((b 23).toNat + (b 24).toNat * 2 ^ 8 + (b 25).toNat * 2 ^ 16) * 2 ^ 56 +
        ((b 26).toNat + (b 27).toNat * 2 ^ 8 + (b 28).toNat * 2 ^ 16) * 2 ^ 80 +
        ((b 29).toNat + (b 30).toNat * 2 ^ 8 + ((b 31).toNat % 128) * 2 ^ 16) * 2 ^ 104) *
        2 ^ 128 := by
    rw [hSplit, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hLt]
  have hDiv : leBytesToNat ((List.range 32).map b) / 2 ^ 255 = (b 31).toNat / 128 := by
    rw [hSplit, Nat.add_mul_div_right _ _ (Nat.two_pow_pos 255), Nat.div_eq_of_lt hLt, Nat.zero_add]
  refine ⟨?_, hDiv, fun i => by
    rw [hz]; exact Nat.lt_trans (dalekFromBytesLimbs b i).isLt (by decide)⟩
  rw [hMod]; unfold fe2625Val64; dsimp only [L]
  simp only [hz]
  have h0 : (dalekFromBytesLimbs b ⟨0, by decide⟩).toNat =
      (b 0).toNat + (b 1).toNat * 2 ^ 8 + (b 2).toNat * 2 ^ 16 + (b 3).toNat * 2 ^ 24 :=
    or4_toNat (b 0) (b 1) (b 2) (b 3)
  have h1 : (dalekFromBytesLimbs b ⟨1, by decide⟩).toNat =
      ((b 4).toNat + (b 5).toNat * 2 ^ 8 + (b 6).toNat * 2 ^ 16) * 2 ^ 6 :=
    or3_toNat (b 4) (b 5) (b 6) 6 (by decide)
  have h2 : (dalekFromBytesLimbs b ⟨2, by decide⟩).toNat =
      ((b 7).toNat + (b 8).toNat * 2 ^ 8 + (b 9).toNat * 2 ^ 16) * 2 ^ 5 :=
    or3_toNat (b 7) (b 8) (b 9) 5 (by decide)
  have h3 : (dalekFromBytesLimbs b ⟨3, by decide⟩).toNat =
      ((b 10).toNat + (b 11).toNat * 2 ^ 8 + (b 12).toNat * 2 ^ 16) * 2 ^ 3 :=
    or3_toNat (b 10) (b 11) (b 12) 3 (by decide)
  have h4 : (dalekFromBytesLimbs b ⟨4, by decide⟩).toNat =
      ((b 13).toNat + (b 14).toNat * 2 ^ 8 + (b 15).toNat * 2 ^ 16) * 2 ^ 2 :=
    or3_toNat (b 13) (b 14) (b 15) 2 (by decide)
  have h5 : (dalekFromBytesLimbs b ⟨5, by decide⟩).toNat =
      (b 16).toNat + (b 17).toNat * 2 ^ 8 + (b 18).toNat * 2 ^ 16 + (b 19).toNat * 2 ^ 24 :=
    or4_toNat (b 16) (b 17) (b 18) (b 19)
  have h6 : (dalekFromBytesLimbs b ⟨6, by decide⟩).toNat =
      ((b 20).toNat + (b 21).toNat * 2 ^ 8 + (b 22).toNat * 2 ^ 16) * 2 ^ 7 :=
    or3_toNat_sw (b 20) (b 21) (b 22) 7 (by decide)
  have h7 : (dalekFromBytesLimbs b ⟨7, by decide⟩).toNat =
      ((b 23).toNat + (b 24).toNat * 2 ^ 8 + (b 25).toNat * 2 ^ 16) * 2 ^ 5 :=
    or3_toNat_sw (b 23) (b 24) (b 25) 5 (by decide)
  have h8 : (dalekFromBytesLimbs b ⟨8, by decide⟩).toNat =
      ((b 26).toNat + (b 27).toNat * 2 ^ 8 + (b 28).toNat * 2 ^ 16) * 2 ^ 4 :=
    or3_toNat (b 26) (b 27) (b 28) 4 (by decide)
  have h9 : (dalekFromBytesLimbs b ⟨9, by decide⟩).toNat =
      ((b 29).toNat + (b 30).toNat * 2 ^ 8 + ((b 31).toNat % 128) * 2 ^ 16) * 2 ^ 2 :=
    or3_top_toNat (b 29) (b 30) (b 31)
  rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9]
  rw [Nat.mul_assoc _ (2 ^ 6) (2 ^ 26), pow2_mul (by decide : 6 + 26 = 32),
      Nat.mul_assoc _ (2 ^ 5) (2 ^ 51), pow2_mul (by decide : 5 + 51 = 56),
      Nat.mul_assoc _ (2 ^ 3) (2 ^ 77), pow2_mul (by decide : 3 + 77 = 80),
      Nat.mul_assoc _ (2 ^ 2) (2 ^ 102), pow2_mul (by decide : 2 + 102 = 104),
      Nat.mul_assoc _ (2 ^ 7) (2 ^ 153), pow2_mul (by decide : 7 + 153 = 160),
      Nat.mul_assoc _ (2 ^ 5) (2 ^ 179), pow2_mul (by decide : 5 + 179 = 184),
      Nat.mul_assoc _ (2 ^ 4) (2 ^ 204), pow2_mul (by decide : 4 + 204 = 208),
      Nat.mul_assoc _ (2 ^ 2) (2 ^ 230), pow2_mul (by decide : 2 + 230 = 232)]
  rw [Nat.add_assoc, Nat.add_assoc, Nat.add_assoc, Nat.add_assoc, pack128_eq]


/-! ## 3. Pure `Nat` Soundness of `sqrt_ratio_i` & Equivalence to `Ed25519.Spec.edPointDecode` -/

/-- Candidate square root `uv3 * (uv7)^((p-5)/8)` computed by `curve25519-dalek` `sqrt_ratio_i`. -/
@[expose] public def dalekDecompressCand (y : Nat) : Nat :=
  let y2 := feSqr y
  let u := feSub y2 1
  let v := feAdd (feMul edD y2) 1
  let v2 := feSqr v
  let v3 := feMul v2 v
  let v6 := feSqr v3
  let v7 := feMul v6 v
  let uv3 := feMul u v3
  let uv7 := feMul u v7
  feMul uv3 (fePow252m3 uv7)

/-- Branchless candidate selection & sign normalization in `curve25519-dalek`'s `decompress`. -/
@[expose] public def dalekDecompressSelect (y sign u v cand : Nat) : Bool × ExtPoint :=
  let check := feMul v (feSqr cand)
  let s3 := decide (check = u)
  let s4 := decide (check = feNeg u)
  let s0 := decide (check = feMul (feNeg u) edSqrtM1)
  let r1 := if s4 || s0 then feMul cand edSqrtM1 else cand
  let r2 := if r1 % 2 = 1 then feNeg r1 else r1
  let xOut := if sign = 1 then feNeg r2 else r2
  (s3 || s4, ⟨xOut, y, 1, feMul xOut y⟩)

/-- Exact pure-`Nat` functional specification of `curve25519-dalek` `CompressedEdwardsY::decompress`
(`0x6001_1232`). Returns `(valid, P)` where `P = ⟨X, Y, 1, feMul X Y⟩`. -/
@[expose] public def dalekDecompressSpec (pk : Nat → UInt8) : Bool × ExtPoint :=
  let y := (leBytesToNat ((List.range 32).map pk) % 2 ^ 255) % p25519
  let y2 := feSqr y
  dalekDecompressSelect y ((pk 31).toNat / 128) (feSub y2 1) (feAdd (feMul edD y2) 1)
    (dalekDecompressCand y)

private theorem m_mul_l (a b p : Nat) : ((a % p) * b) % p = (a * b) % p := by
  rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
private theorem m_mul_r (a b p : Nat) : (a * (b % p)) % p = (a * b) % p := by
  rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
private theorem m_add_l (a b p : Nat) : ((a % p) + b) % p = (a + b) % p := by
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
private theorem m_add_r (a b p : Nat) : (a + (b % p)) % p = (a + b) % p := by
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]

-- Abstract-modulus `Nat` lemmas (never expose `2 ^ 255` to `omega`!)
private theorem nat_sub_sq_mod (p a : Nat) (ha : a ≤ p) :
    (p - a) * (p - a) % p = (a * a) % p := by
  have h1 : (p - a) * (p - a) + 2 * a * p = p * p + a * a := by
    have hsub : (p - a) + a = p := Nat.sub_add_cancel ha
    have hsq := congrArg (fun t => t * t) hsub
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_add] at hsq
    have h2 : a * (p - a) + a * a = a * p := by rw [← Nat.mul_add, hsub]
    have h3 : (p - a) * a = a * (p - a) := Nat.mul_comm _ _
    have h4 : 2 * a * p = 2 * (a * p) := Nat.mul_assoc 2 a p
    omega
  have hL : (p - a) * (p - a) % p = ((p - a) * (p - a) + 2 * a * p) % p := by
    rw [Nat.add_mul_mod_self_right]
  rw [hL, h1, Nat.mul_add_mod_self_left]

private theorem nat_mul_neg_mod (p a b : Nat) (hb : b < p) :
    (a * (p - b)) % p = (p - (a * b) % p) % p := by
  have hsum : a * (p - b) + a * b = a * p := by
    rw [← Nat.mul_add, Nat.sub_add_cancel (Nat.le_of_lt hb)]
  have h0 : (a * (p - b) % p + a * b % p) % p = 0 := by
    rw [← Nat.add_mod, hsum]; exact Nat.mul_mod_left a p
  have h1 : a * (p - b) % p < p := Nat.mod_lt _ (by omega)
  have h2 : a * b % p < p := Nat.mod_lt _ (by omega)
  generalize a * (p - b) % p = x at h0 h1 ⊢
  generalize a * b % p = y at h0 h2 ⊢
  by_cases hc : y = 0
  · subst hc; rw [Nat.add_zero, Nat.mod_eq_of_lt h1] at h0; rw [h0, Nat.sub_zero, Nat.mod_self]
  · have hEq : x + y = p := by
      by_cases hlt : x + y < p
      · rw [Nat.mod_eq_of_lt hlt] at h0; omega
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h0; omega
    rw [Nat.mod_eq_of_lt (by omega)]; omega

private theorem nat_two_mul_mod_odd_ne_zero {p u : Nat}
    (hp : p % 2 = 1) (hu0 : 0 < u) (huP : u < p) : (2 * u) % p ≠ 0 := by
  intro h
  by_cases hlt : 2 * u < p
  · rw [Nat.mod_eq_of_lt hlt] at h; omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h; omega

private theorem nat_sub_ne_self_of_odd {p u : Nat} (hp : p % 2 = 1) (hu : u ≤ p) : u ≠ p - u := by
  omega

private theorem nat_sub_parity_of_odd {p a : Nat} (hp : p % 2 = 1) (ha : a ≤ p) :
    (p - a) % 2 = 1 - a % 2 := by omega

private theorem nat_sub_two_mul_mod (p z : Nat) (hz : z < p) :
    (z + p - (z + z) % p) % p = (p - z) % p := by
  by_cases h2 : z + z < p
  · rw [Nat.mod_eq_of_lt h2]; congr 1; omega
  · have hm : (z + z) % p = z + z - p := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [hm, show z + p - (z + z - p) = p + (p - z) by omega, Nat.add_mod_left]

private theorem feNeg_def (a : Nat) : feNeg a = (p25519 - a % p25519) % p25519 := by
  unfold feNeg feSub; rw [Nat.zero_add]

private theorem feNeg_self_zero : feNeg 0 = 0 := by
  rw [feNeg_def, Nat.zero_mod, Nat.sub_zero, Nat.mod_self]

private theorem feNeg_of_pos {a : Nat} (ha0 : 0 < a) (haP : a < p25519) :
    feNeg a = p25519 - a := by
  rw [feNeg_def, Nat.mod_eq_of_lt haP, Nat.mod_eq_of_lt (Nat.sub_lt p25519_pos ha0)]

private theorem feNeg_invol {a : Nat} (haP : a < p25519) : feNeg (feNeg a) = a := by
  by_cases h0 : a = 0
  · subst h0; rw [feNeg_self_zero, feNeg_self_zero]
  · have ha0 : 0 < a := Nat.pos_of_ne_zero h0
    rw [feNeg_of_pos ha0 haP, feNeg_of_pos (Nat.sub_pos_of_lt haP) (Nat.sub_lt p25519_pos ha0)]
    exact Nat.sub_sub_self (Nat.le_of_lt haP)

private theorem feNeg_eq_zero_iff {a : Nat} (haP : a < p25519) : feNeg a = 0 ↔ a = 0 := by
  constructor
  · intro h; by_cases h0 : a = 0
    · exact h0
    · rw [feNeg_of_pos (Nat.pos_of_ne_zero h0) haP] at h
      exact absurd h (Nat.ne_of_gt (Nat.sub_pos_of_lt haP))
  · intro h; subst h; exact feNeg_self_zero

private theorem feNeg_parity {a : Nat} (ha0 : 0 < a) (haP : a < p25519) :
    feNeg a % 2 = 1 - a % 2 := by
  rw [feNeg_of_pos ha0 haP]
  exact nat_sub_parity_of_odd (by decide) (Nat.le_of_lt haP)

private theorem feSqr_feNeg (a : Nat) : feSqr (feNeg a) = feSqr a := by
  rw [feNeg_def]; unfold feSqr
  rw [m_mul_l, m_mul_r,
      nat_sub_sq_mod p25519 (a % p25519) (Nat.le_of_lt (Nat.mod_lt _ p25519_pos)),
      m_mul_l, m_mul_r]

private theorem feMul_feNeg (a b : Nat) : feMul a (feNeg b) = feNeg (feMul a b) := by
  rw [feNeg_def, feNeg_def]; unfold feMul
  rw [m_mul_r, nat_mul_neg_mod p25519 a (b % p25519) (Nat.mod_lt _ p25519_pos),
      m_mul_r, Nat.mod_mod]

private theorem feSqr_mul_i (a : Nat) : feSqr (feMul a edSqrtM1) = feNeg (feSqr a) := by
  have hi2 : (edSqrtM1 * edSqrtM1) % p25519 = p25519 - 1 := by decide
  have hEq : feSqr (feMul a edSqrtM1) = feMul (feSqr a) (feNeg 1) := by
    rw [feNeg_of_pos (by decide) (by decide)]
    unfold feSqr feMul
    rw [m_mul_l, m_mul_r, m_mul_l,
        show (a * edSqrtM1) * (a * edSqrtM1) = (a * a) * (edSqrtM1 * edSqrtM1) by ac_rfl,
        ← m_mul_r (a * a), hi2]
  rw [hEq, feMul_feNeg]; unfold feMul; rw [Nat.mul_one, Nat.mod_eq_of_lt (feSqr_lt a)]

private theorem feNeg_ne_self_of_pos {u : Nat} (hu0 : 0 < u) (huP : u < p25519) :
    u ≠ feNeg u := by
  rw [feNeg_of_pos hu0 huP]
  exact nat_sub_ne_self_of_odd (by decide) (Nat.le_of_lt huP)

private theorem feNeg_mul_i_ne_self {u : Nat} (hu0 : 0 < u) (huP : u < p25519) :
    u ≠ feMul (feNeg u) edSqrtM1 := by
  intro h
  have h1 : (u + u * edSqrtM1) % p25519 = 0 := by
    have hm : u % p25519 = (p25519 - u) * edSqrtM1 % p25519 := by
      calc u % p25519 = u := Nat.mod_eq_of_lt huP
        _ = feMul (feNeg u) edSqrtM1 := h
        _ = (p25519 - u) * edSqrtM1 % p25519 := by unfold feMul; rw [feNeg_of_pos hu0 huP]
    have h2 : (u + u * edSqrtM1) % p25519 =
        ((p25519 - u) * edSqrtM1 + u * edSqrtM1) % p25519 := by
      rw [← m_add_l, hm, m_add_l]
    rw [h2, ← Nat.add_mul, Nat.sub_add_cancel (Nat.le_of_lt huP), Nat.mul_mod_right]
  have hMul2 : ((p25519 + 1 - edSqrtM1) * (1 + edSqrtM1)) % p25519 = 2 := by decide
  have h2 : (2 * u) % p25519 = 0 := by
    have hK : (u * ((p25519 + 1 - edSqrtM1) * (1 + edSqrtM1))) % p25519 = (2 * u) % p25519 := by
      rw [← m_mul_r u, hMul2, Nat.mul_comm]
    have hZ : (u * ((p25519 + 1 - edSqrtM1) * (1 + edSqrtM1))) % p25519 = 0 := by
      rw [show u * ((p25519 + 1 - edSqrtM1) * (1 + edSqrtM1)) =
            (p25519 + 1 - edSqrtM1) * (u + u * edSqrtM1) by
          rw [Nat.mul_left_comm, Nat.mul_add, Nat.mul_one],
          ← m_mul_r, h1, Nat.mul_zero, Nat.zero_mod]
    rw [← hK, hZ]
  exact nat_two_mul_mod_odd_ne_zero (by decide) hu0 huP h2

private theorem feMul_v6_eq_v4_v3 (v : Nat) :
    feMul (feSqr (feMul (feSqr v) v)) v = feMul (feMul (feSqr v) v) (feSqr (feSqr v)) := by
  unfold feMul feSqr
  simp only [m_mul_l, m_mul_r]
  exact congrArg (· % p25519) (by ac_rfl)

private theorem v_mul_x2_eq_u_implies_onCurve {x y : Nat}
    (hx : x < p25519) (hy : y < p25519)
    (hEq : feMul (feAdd (feMul edD (feSqr y)) 1) (feSqr x) = feSub (feSqr y) 1) :
    (ExtPoint.mk x y 1 (feMul x y)).Valid := by
  have hP1 : (1 : Nat) < p25519 := by decide
  have hT : feMul x y < p25519 := feMul_lt x y
  refine ⟨⟨hx, hy, hP1, hT, ?_, ?_⟩, by dsimp only; decide⟩
  · have hLHS : ((edD * (y * y) + 1) * (x * x)) % p25519 = (feSqr y + p25519 - 1) % p25519 := by
      have h1 := hEq; unfold feMul feAdd feSqr feSub at h1
      rw [Nat.mod_eq_of_lt hP1] at h1
      rw [m_mul_l, m_mul_r, ← m_mul_l (edD * (y * y % p25519) % p25519 + 1),
          m_add_l, ← m_add_l (edD * (y * y % p25519)), m_mul_r edD, m_add_l, m_mul_l] at h1
      exact h1
    have hAdd1 : ((edD * (y * y) + 1) * (x * x) + 1) % p25519 = (y * y) % p25519 := by
      rw [← m_add_l, hLHS, m_add_l]
      have hge : 1 ≤ feSqr y + p25519 := Nat.le_trans (by decide : 1 ≤ p25519) (Nat.le_add_left _ _)
      rw [Nat.sub_add_cancel hge, Nat.add_mod_right]; unfold feSqr; exact Nat.mod_mod _ _
    have hT2 : (edD * (feMul x y * feMul x y)) % p25519 =
        (edD * (y * y) * (x * x)) % p25519 := by
      unfold feMul
      rw [← m_mul_r edD, m_mul_l (x * y), m_mul_r (x * y), m_mul_r edD]
      exact congrArg (· % p25519) (by ac_rfl)
    rw [← hAdd1, Nat.add_mul, Nat.one_mul, Nat.one_mul]
    rw [← m_add_r (x * x + 1), hT2, m_add_r]
    exact congrArg (· % p25519) (by ac_rfl)
  · rw [Nat.one_mul]; unfold feMul; exact (Nat.mod_mod _ _).symm

private theorem smallOrder_of_x_zero {y : Nat} (hy : y < p25519)
    (hOn : (ExtPoint.mk 0 y 1 0).OnCurve) : edIsSmallOrder ⟨0, y, 1, 0⟩ := by
  have hY2 : (y * y) % p25519 = 1 := by
    have h := hOn.2.2.2.2.1; dsimp only at h; rw [h]; decide
  have h1 : (edPointDouble ⟨0, y, 1, 0⟩).Equiv edPointNeutral := by
    unfold edPointDouble ExtPoint.Equiv edPointNeutral feAdd feSub feMul feSqr; dsimp only
    rw [show (0 * 0) % p25519 = 0 from rfl, hY2,
        show (1 * 1) % p25519 = 1 from by decide,
        show (1 + 1) % p25519 = 2 from by decide,
        show (0 + y) % p25519 = y from by rw [Nat.zero_add, Nat.mod_eq_of_lt hy],
        hY2, show (0 + 1) % p25519 = 1 from by decide]
    exact ⟨by decide, by decide⟩
  have hStep : ∀ P : ExtPoint, P.Equiv edPointNeutral →
      (edPointDouble P).Equiv edPointNeutral := fun P hP => by
    have hX0 : P.X % p25519 = 0 := by
      have h := hP.1; dsimp only [edPointNeutral] at h; rw [Nat.mul_one, Nat.zero_mul] at h; exact h
    have hYZ : P.Y % p25519 = P.Z % p25519 := by
      have h := hP.2; dsimp only [edPointNeutral] at h; rw [Nat.mul_one, Nat.one_mul] at h; exact h
    have hA : (P.X * P.X) % p25519 = 0 := by rw [← m_mul_l, hX0]; simp
    have hB : (P.Y * P.Y) % p25519 = (P.Z * P.Z) % p25519 := by
      rw [← m_mul_l, ← m_mul_r, hYZ, m_mul_l, m_mul_r]
    have hXY : (P.X + P.Y) % p25519 = P.Y % p25519 := by
      rw [← m_add_l, hX0, Nat.zero_add]
    unfold edPointDouble ExtPoint.Equiv edPointNeutral feAdd feSub feMul feSqr; dsimp only
    rw [hA, hB, hXY]
    have hz2Lt : (P.Z * P.Z) % p25519 < p25519 := Nat.mod_lt _ p25519_pos
    have hE : (P.Y % p25519 * (P.Y % p25519) % p25519 + p25519 -
        (0 + (P.Z * P.Z) % p25519) % p25519 % p25519) % p25519 = 0 := by
      rw [m_mul_l, m_mul_r, hB, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hz2Lt,
          Nat.add_sub_cancel_left, Nat.mod_self]
    have hG : ((P.Z * P.Z) % p25519 + p25519 - 0 % p25519) % p25519 = (P.Z * P.Z) % p25519 := by
      rw [Nat.zero_mod, Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt hz2Lt]
    have hH : feNeg ((0 + (P.Z * P.Z) % p25519) % p25519) =
        (p25519 - (P.Z * P.Z) % p25519) % p25519 := by
      rw [feNeg_def, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hz2Lt]
    have hF : ((P.Z * P.Z) % p25519 + p25519 -
        ((P.Z * P.Z) % p25519 + (P.Z * P.Z) % p25519) % p25519 % p25519) % p25519 =
        (p25519 - (P.Z * P.Z) % p25519) % p25519 := by
      rw [Nat.mod_mod]; exact nat_sub_two_mul_mod p25519 ((P.Z * P.Z) % p25519) hz2Lt
    rw [hE, hG, hH, hF]
    exact ⟨by simp, by rw [Nat.mul_one, Nat.one_mul, Nat.mul_comm]⟩
  unfold edIsSmallOrder edPointMul8
  exact hStep _ (hStep _ h1)

private theorem eq_zero_of_lt2_ne1 {a : Nat} (h : a < 2) (hne : a ≠ 1) : a = 0 := by omega

private theorem dalekDecompressSelect_sound (y sign u v cand : Nat)
    (huLt : u < p25519) (hCandLt : cand < p25519) (hSignLt : sign < 2)
    (hZeroCand : u = 0 → cand = 0) :
    let res := dalekDecompressSelect y sign u v cand
    (res.1 = true →
      feMul v (feSqr res.2.X) = u ∧ res.2.X < p25519 ∧ res.2.Y = y ∧ res.2.Z = 1 ∧
      res.2.T = feMul res.2.X y ∧ (res.2.X ≠ 0 → res.2.X % 2 = sign)) ∧
    edPointDecodeX y sign u v cand =
      if res.1 = true then
        if res.2.X = 0 ∧ sign = 1 then none else some res.2
      else none := by
  intro res
  let check := feMul v (feSqr cand)
  let s3 := decide (check = u)
  let s4 := decide (check = feNeg u)
  let s0 := decide (check = feMul (feNeg u) edSqrtM1)
  let r1 := if s4 || s0 then feMul cand edSqrtM1 else cand
  let r2 := if r1 % 2 = 1 then feNeg r1 else r1
  let xOut := if sign = 1 then feNeg r2 else r2
  have hRes1 : res.1 = (s3 || s4) := rfl
  have hRes2 : res.2 = ⟨xOut, y, 1, feMul xOut y⟩ := rfl
  have hResX : res.2.X = xOut := rfl
  have hResY : res.2.Y = y := rfl
  have hResZ : res.2.Z = 1 := rfl
  have hResT : res.2.T = feMul xOut y := rfl
  have hr1Lt : r1 < p25519 := by
    by_cases h : (s4 || s0) = true
    · change (if (s4 || s0) = true then feMul cand edSqrtM1 else cand) < p25519
      rw [ite_eq_left h]; exact feMul_lt _ _
    · change (if (s4 || s0) = true then feMul cand edSqrtM1 else cand) < p25519
      rw [ite_eq_right h]; exact hCandLt
  have hr2Lt : r2 < p25519 := by
    by_cases h : r1 % 2 = 1
    · change (if r1 % 2 = 1 then feNeg r1 else r1) < p25519
      rw [ite_eq_left h]; exact feNeg_lt _
    · change (if r1 % 2 = 1 then feNeg r1 else r1) < p25519
      rw [ite_eq_right h]; exact hr1Lt
  have hxLt : xOut < p25519 := by
    by_cases h : sign = 1
    · change (if sign = 1 then feNeg r2 else r2) < p25519
      rw [ite_eq_left h]; exact feNeg_lt _
    · change (if sign = 1 then feNeg r2 else r2) < p25519
      rw [ite_eq_right h]; exact hr2Lt
  have hxOutEq : xOut = if r1 % 2 ≠ sign then feNeg r1 else r1 := by
    change (if sign = 1 then feNeg (if r1 % 2 = 1 then feNeg r1 else r1)
      else (if r1 % 2 = 1 then feNeg r1 else r1)) = _
    have hr1p : r1 % 2 < 2 := Nat.mod_lt _ (by decide)
    by_cases h1 : r1 % 2 = 1 <;> by_cases hs : sign = 1
    · rw [ite_eq_left h1, ite_eq_left hs, ite_eq_right (by rw [h1, hs]; exact fun h => h rfl),
          feNeg_invol hr1Lt]
    · have hs0 := eq_zero_of_lt2_ne1 hSignLt hs
      rw [ite_eq_left h1, ite_eq_right hs, ite_eq_left (by rw [h1, hs0]; decide)]
    · have h10 := eq_zero_of_lt2_ne1 hr1p h1
      rw [ite_eq_right h1, ite_eq_left hs, ite_eq_left (by rw [h10, hs]; decide)]
    · have h10 := eq_zero_of_lt2_ne1 hr1p h1
      have hs0 := eq_zero_of_lt2_ne1 hSignLt hs
      rw [ite_eq_right h1, ite_eq_right hs, ite_eq_right (by rw [h10, hs0]; exact fun h => h rfl)]
  have hr2Even : r2 % 2 = 0 := by
    change (if r1 % 2 = 1 then feNeg r1 else r1) % 2 = 0
    have hr1p : r1 % 2 < 2 := Nat.mod_lt _ (by decide)
    by_cases h1 : r1 % 2 = 1
    · rw [ite_eq_left h1]
      have hpos : 0 < r1 := Nat.pos_of_ne_zero fun h0 => by rw [h0] at h1; cases h1
      rw [feNeg_parity hpos hr1Lt, h1]
    · rw [ite_eq_right h1]; exact eq_zero_of_lt2_ne1 hr1p h1
  have hxPar : xOut ≠ 0 → xOut % 2 = sign := by
    intro hne
    change (if sign = 1 then feNeg r2 else r2) ≠ 0 at hne
    change (if sign = 1 then feNeg r2 else r2) % 2 = sign
    by_cases hs : sign = 1
    · rw [ite_eq_left hs] at hne ⊢
      have hr2Pos : 0 < r2 := Nat.pos_of_ne_zero fun h0 => hne (by rw [h0, feNeg_self_zero])
      rw [feNeg_parity hr2Pos hr2Lt, hr2Even, hs]
    · rw [ite_eq_right hs, hr2Even, eq_zero_of_lt2_ne1 hSignLt hs]
  have hSqrX : feSqr xOut = feSqr r1 := by
    rw [hxOutEq]; by_cases h : r1 % 2 ≠ sign
    · rw [ite_eq_left h]; exact feSqr_feNeg r1
    · rw [ite_eq_right h]
  have hs3_t : check = u → s3 = true := fun h => decide_eq_true h
  have hs3_f : check ≠ u → s3 = false := fun h => decide_eq_false h
  have hs4_t : check = feNeg u → s4 = true := fun h => decide_eq_true h
  have hs4_f : check ≠ feNeg u → s4 = false := fun h => decide_eq_false h
  have hs0_f : check ≠ feMul (feNeg u) edSqrtM1 → s0 = false := fun h => decide_eq_false h
  have hr1_def : r1 = if (s4 || s0) = true then feMul cand edSqrtM1 else cand := rfl
  constructor
  · intro hVal
    rw [hRes1] at hVal
    rw [hResX, hResY, hResZ, hResT]
    have hDisj : check = u ∨ check = feNeg u := by
      rcases Bool.or_eq_true_iff.mp hVal with h | h
      · exact Or.inl (of_decide_eq_true h)
      · exact Or.inr (of_decide_eq_true h)
    refine ⟨?_, hxLt, rfl, rfl, rfl, hxPar⟩
    rw [hSqrX]
    by_cases hu0 : u = 0
    · have hChk0 : check = 0 := by
        rcases hDisj with h | h
        · rw [h, hu0]
        · rw [h, hu0, feNeg_self_zero]
      rw [hr1_def]; by_cases h : (s4 || s0) = true
      · rw [ite_eq_left h, feSqr_mul_i, feMul_feNeg, show feMul v (feSqr cand) = check from rfl,
            hChk0, feNeg_self_zero, hu0]
      · rw [ite_eq_right h, hu0]; exact hChk0
    · have huPos : 0 < u := Nat.pos_of_ne_zero hu0
      rcases hDisj with hU | hNU
      · have h4F := hs4_f (by rw [hU]; exact feNeg_ne_self_of_pos huPos huLt)
        have h0F := hs0_f (by rw [hU]; exact feNeg_mul_i_ne_self huPos huLt)
        rw [hr1_def, h4F, h0F]; exact hU
      · have h4T := hs4_t hNU
        rw [hr1_def, h4T, Bool.true_or, ite_eq_left rfl, feSqr_mul_i, feMul_feNeg,
            show feMul v (feSqr cand) = check from rfl, hNU, feNeg_invol huLt]
  · rw [hRes1, hResX, hRes2]
    change (match if check = u then some cand else
        if check = feNeg u then some (feMul cand edSqrtM1) else none with
      | none => none
      | some x0 =>
        if x0 = 0 ∧ sign = 1 then none
        else some (ExtPoint.mk (if x0 % 2 ≠ sign then feNeg x0 else x0) y 1
          (feMul (if x0 % 2 ≠ sign then feNeg x0 else x0) y))) = _
    by_cases hU : check = u
    · have hOr : (s3 || s4) = true := by rw [hs3_t hU, Bool.true_or]
      rw [ite_eq_left hU, hOr, ite_eq_left rfl]
      have hr1Eq : r1 = cand := by
        by_cases hu0 : u = 0
        · have hc0 : cand = 0 := hZeroCand hu0
          rw [hr1_def, hc0]; by_cases h : (s4 || s0) = true
          · rw [ite_eq_left h]; unfold feMul; rw [Nat.zero_mul, Nat.zero_mod]
          · rw [ite_eq_right h]
        · have huPos : 0 < u := Nat.pos_of_ne_zero hu0
          have h4F := hs4_f (by rw [hU]; exact feNeg_ne_self_of_pos huPos huLt)
          have h0F := hs0_f (by rw [hU]; exact feNeg_mul_i_ne_self huPos huLt)
          rw [hr1_def, h4F, h0F]; rfl
      have hxEq0 : (xOut = 0) ↔ (cand = 0) := by
        rw [hxOutEq, hr1Eq]; by_cases h : cand % 2 ≠ sign
        · rw [ite_eq_left h]; exact feNeg_eq_zero_iff hCandLt
        · rw [ite_eq_right h]
      change (if cand = 0 ∧ sign = 1 then none else
        some (ExtPoint.mk (if cand % 2 ≠ sign then feNeg cand else cand) y 1
          (feMul (if cand % 2 ≠ sign then feNeg cand else cand) y))) = _
      by_cases hc0 : cand = 0 ∧ sign = 1
      · have hX0 : xOut = 0 ∧ sign = 1 := ⟨hxEq0.mpr hc0.1, hc0.2⟩
        rw [ite_eq_left hc0, ite_eq_left hX0]
      · have hNotX0 : ¬(xOut = 0 ∧ sign = 1) := fun h => hc0 ⟨hxEq0.mp h.1, h.2⟩
        rw [ite_eq_right hc0, ite_eq_right hNotX0, hxOutEq, hr1Eq]
    · by_cases hNU : check = feNeg u
      · have hOr : (s3 || s4) = true := by rw [hs4_t hNU, Bool.or_true]
        rw [ite_eq_right hU, ite_eq_left hNU, hOr, ite_eq_left rfl]
        have hr1Eq : r1 = feMul cand edSqrtM1 := by
          rw [hr1_def, hs4_t hNU, Bool.true_or, ite_eq_left rfl]
        have hxEq0 : (xOut = 0) ↔ (feMul cand edSqrtM1 = 0) := by
          rw [hxOutEq, hr1Eq]; by_cases h : feMul cand edSqrtM1 % 2 ≠ sign
          · rw [ite_eq_left h]; exact feNeg_eq_zero_iff (feMul_lt _ _)
          · rw [ite_eq_right h]
        change (if feMul cand edSqrtM1 = 0 ∧ sign = 1 then none else
          some (ExtPoint.mk (if feMul cand edSqrtM1 % 2 ≠ sign then
              feNeg (feMul cand edSqrtM1) else feMul cand edSqrtM1) y 1
            (feMul (if feMul cand edSqrtM1 % 2 ≠ sign then
              feNeg (feMul cand edSqrtM1) else feMul cand edSqrtM1) y))) = _
        by_cases hc0 : feMul cand edSqrtM1 = 0 ∧ sign = 1
        · have hX0 : xOut = 0 ∧ sign = 1 := ⟨hxEq0.mpr hc0.1, hc0.2⟩
          rw [ite_eq_left hc0, ite_eq_left hX0]
        · have hNotX0 : ¬(xOut = 0 ∧ sign = 1) := fun h => hc0 ⟨hxEq0.mp h.1, h.2⟩
          rw [ite_eq_right hc0, ite_eq_right hNotX0, hxOutEq, hr1Eq]
      · have hOr : (s3 || s4) = false := by rw [hs3_f hU, hs4_f hNU]; rfl
        rw [ite_eq_right hU, ite_eq_right hNU, hOr, ite_eq_right (by decide)]

private theorem extPoint_eta (P : ExtPoint) (y : Nat)
    (hY : P.Y = y) (hZ : P.Z = 1) (hT : P.T = feMul P.X y) :
    P = ⟨P.X, y, 1, feMul P.X y⟩ := by
  cases P; dsimp only at *; subst hY hZ hT; rfl

private theorem extPoint_eta_zero (P : ExtPoint) (hX : P.X = 0) (hZ : P.Z = 1) (hT : P.T = 0) :
    P = ⟨0, P.Y, 1, 0⟩ := by
  cases P; dsimp only at *; subst hX hZ hT; rfl

/-- **Master Pure-`Nat` Soundness of `dalekDecompressSpec` (`<= std3`):**
Proves unconditional curve validity on every accepted point (`Y = yRaw % p25519`,
`X ≠ 0 → X % 2 = sign`), faithfully modeling `curve25519-dalek`'s non-canonical `yRaw ≥ p25519`
reduction (`fe2625_reduce`) and acceptance of negative zero `(X = 0, sign = 1)` — which diverge
from strict RFC 8032 `edPointDecode` only on non-canonical inputs. Proves every valid RFC 8032
`edPointDecode` is accepted with the identical `ExtPoint`, and conversely every accepted point with
`yRaw < p25519` and `¬(P.X = 0 ∧ sign = 1)` — in particular every non-small-order point with
`yRaw < p25519` — satisfies `edPointDecode = some P`. This is 100% sound for both the 4 canonical
burned-in root keys (`Boot0Ed25519Spec`) and `verify_prehashed`/`verify_strict` (where
`memcmp(R'.compress(), sig.take 32, 32) == 0` enforces canonical `edPointEncode` via
`edPointDecode_edPointEncode`). -/
public theorem dalekDecompress_sound (pk : Nat → UInt8) :
    let raw := leBytesToNat ((List.range 32).map pk)
    let yRaw := raw % 2 ^ 255
    let sign := (pk 31).toNat / 128
    let res := dalekDecompressSpec pk
    (res.1 = true →
      res.2.Valid ∧ res.2.Z = 1 ∧ res.2.T = feMul res.2.X res.2.Y ∧
      res.2.Y = yRaw % p25519 ∧ (res.2.X ≠ 0 → res.2.X % 2 = sign)) ∧
    (∀ Q, edPointDecode ((List.range 32).map pk) = some Q → res.1 = true ∧ res.2 = Q) ∧
    (res.1 = true → yRaw < p25519 → ¬(res.2.X = 0 ∧ sign = 1) →
      edPointDecode ((List.range 32).map pk) = some res.2) ∧
    (res.1 = true → yRaw < p25519 → ¬edIsSmallOrder res.2 →
      edPointDecode ((List.range 32).map pk) = some res.2) := by
  intro raw yRaw sign res
  have hSignLt : sign < 2 := by dsimp only [sign]; have := (pk 31).toNat_lt; omega
  have hSignEq : raw / 2 ^ 255 = sign := (dalekFromBytesLimbs_val pk).2.1
  let y := yRaw % p25519
  let y2 := feSqr y
  let u := feSub y2 1
  let v := feAdd (feMul edD y2) 1
  let cand := dalekDecompressCand y
  have hyLt : y < p25519 := Nat.mod_lt _ p25519_pos
  have hCandLt : cand < p25519 := feMul_lt _ _
  have hZeroCand : u = 0 → cand = 0 := fun hu0 => by
    dsimp only [cand, dalekDecompressCand]; rw [show feSub (feSqr y) 1 = u from rfl, hu0]
    unfold feMul; rw [Nat.zero_mul, Nat.zero_mod, Nat.zero_mul, Nat.zero_mod]
  obtain ⟨hSel1, hSelDec⟩ :=
    dalekDecompressSelect_sound y sign u v cand (feSub_lt _ _) hCandLt hSignLt hZeroCand
  have hResEq : res = dalekDecompressSelect y sign u v cand := rfl
  have hPart1 : res.1 = true →
      res.2.Valid ∧ res.2.Z = 1 ∧ res.2.T = feMul res.2.X res.2.Y ∧
      res.2.Y = yRaw % p25519 ∧ (res.2.X ≠ 0 → res.2.X % 2 = sign) := by
    rw [hResEq]; intro hV
    obtain ⟨hCurve, hxLt, hY, hZ, hT, hPar⟩ := hSel1 hV
    have hPeq := extPoint_eta (dalekDecompressSelect y sign u v cand).2 y hY hZ hT
    refine ⟨?_, hZ, by rw [hT, hY], hY, hPar⟩
    rw [hPeq]; exact v_mul_x2_eq_u_implies_onCurve hxLt hyLt hCurve
  have hDecEq : yRaw < p25519 →
      edPointDecode ((List.range 32).map pk) =
        if res.1 = true then
          if res.2.X = 0 ∧ sign = 1 then none else some res.2
        else none := by
    intro hyRawLt
    have hyEq : y = yRaw := Nat.mod_eq_of_lt hyRawLt
    unfold edPointDecode
    rw [List.length_map, List.length_range, ite_eq_right (by decide : ¬(32 ≠ 32))]
    dsimp only
    rw [show leBytesToNat ((List.range 32).map pk) / 2 ^ 255 = sign from hSignEq,
        show leBytesToNat ((List.range 32).map pk) % 2 ^ 255 = yRaw from rfl,
        ite_eq_right (Nat.not_le.mpr hyRawLt), ← hyEq]
    have hCandEq :
        feMul (feMul (feSub (feSqr y) 1) (feMul (feSqr (feAdd (feMul edD (feSqr y)) 1))
          (feAdd (feMul edD (feSqr y)) 1)))
          (fePow252m3 (feMul (feSub (feSqr y) 1)
            (feMul (feMul (feSqr (feAdd (feMul edD (feSqr y)) 1))
              (feAdd (feMul edD (feSqr y)) 1))
              (feSqr (feSqr (feAdd (feMul edD (feSqr y)) 1)))))) = cand := by
      dsimp only [cand, dalekDecompressCand]; rw [feMul_v6_eq_v4_v3]
    rw [hCandEq]; exact hSelDec
  refine ⟨hPart1, ?_, ?_, ?_⟩
  · intro Q hQ
    have hyRawLt : yRaw < p25519 := by
      unfold edPointDecode at hQ
      rw [List.length_map, List.length_range, ite_eq_right (by decide : ¬(32 ≠ 32))] at hQ
      dsimp only at hQ
      by_cases hge : yRaw ≥ p25519
      · rw [ite_eq_left hge] at hQ; cases hQ
      · exact Nat.lt_of_not_le hge
    rw [hDecEq hyRawLt] at hQ
    by_cases hV : res.1 = true
    · rw [ite_eq_left hV] at hQ
      by_cases hZ : res.2.X = 0 ∧ sign = 1
      · rw [ite_eq_left hZ] at hQ; cases hQ
      · rw [ite_eq_right hZ] at hQ; injection hQ with hEq; exact ⟨hV, hEq⟩
    · rw [ite_eq_right hV] at hQ; cases hQ
  · intro hV hyLt hNotZ
    rw [hDecEq hyLt, ite_eq_left hV, ite_eq_right hNotZ]
  · intro hV hyLt hNotSmall
    rw [hDecEq hyLt, ite_eq_left hV]
    have hNotZ : ¬(res.2.X = 0 ∧ sign = 1) := by
      intro ⟨hx0, _⟩
      obtain ⟨hVal, hZ, hT, hY, _⟩ := hPart1 hV
      have hOn := hVal.1
      have hT0 : res.2.T = 0 := by rw [hT, hx0]; unfold feMul; rw [Nat.zero_mul, Nat.zero_mod]
      have hPeq := extPoint_eta_zero res.2 hx0 hZ hT0
      have hYLt : res.2.Y < p25519 := by rw [hY]; exact Nat.mod_lt _ p25519_pos
      rw [hPeq] at hOn hNotSmall
      exact hNotSmall (smallOrder_of_x_zero hYLt hOn)
    rw [ite_eq_right hNotZ]

/--
info: 'LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.dalekDecompress_sound'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms dalekDecompress_sound

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0
