/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0Ed25519VerifyRawPrepSegA2

/-!
# `VerifyingKey::verify_raw` Segment A3 Part 1: `3× memset(64)`, BitLen, & SHA-512 Padding
(`LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0Ed25519VerifyRawPrepSegA3a`)

Strictly `<= std3` (`[propext, Classical.choice, Quot.sound]`), zero-`sorry`, zero-`native_decide`,
zero-`bv_decide` RV32IMAC machine-code proof of `0x6001_2eee..0x6001_300c/30aa` directly over
`Boot0Steps` on `bao1x-boot0.img`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0

open Kraken.RISCV
open LeanQbe.T.Examples.Crypto.Ed25519
open LeanQbe.T.Examples.Crypto.Sha512.Spec

public section

private abbrev SegA3aTrace := List (BitVec 32 × Nat × Operation)

private noncomputable def tr_a_ms64_1 : SegA3aTrace := [
  (0x60012eee#32, 4, .ADDI .a0 .sp (.int64 2047)), (0x60012ef2#32, 4, .ADDI .a0 .a0 (.int64 1929)),
  (0x60012ef6#32, 4, .ADDI .a2 .x0 (.int64 64)), (0x60012efa#32, 2, .ADDI .a1 .x0 (.int64 0)),
  (0x60012efc#32, 4, .AUIPC .ra (.int64 1)), (0x60012f00#32, 4, .JALR .ra .ra (.int64 (-256)))]
private noncomputable def tr_a_ms64_2 : SegA3aTrace := [
  (0x60012f04#32, 2, .ADDI .a0 .sp (.int64 624)), (0x60012f06#32, 4, .ADDI .a2 .x0 (.int64 64)),
  (0x60012f0a#32, 2, .ADDI .a1 .x0 (.int64 0)), (0x60012f0c#32, 4, .AUIPC .ra (.int64 1)),
  (0x60012f10#32, 4, .JALR .ra .ra (.int64 (-272)))]
private noncomputable def tr_a_ms64_3 : SegA3aTrace := [
  (0x60012f14#32, 2, .ADDI .a0 .sp (.int64 880)), (0x60012f16#32, 4, .ADDI .a2 .x0 (.int64 64)),
  (0x60012f1a#32, 2, .ADDI .a1 .x0 (.int64 0)), (0x60012f1c#32, 4, .AUIPC .ra (.int64 1)),
  (0x60012f20#32, 4, .JALR .ra .ra (.int64 (-288)))]
private noncomputable def tr_a_finLdPos : SegA3aTrace := [
  (0x60012f24#32, 4, .LBU .s5 ⟨.s7, (.int64 160)⟩)]
private noncomputable def tr_a_finLdBlk : SegA3aTrace := [
  (0x60012f28#32, 4, .LW .t3 ⟨.s7, (.int64 8)⟩), (0x60012f2c#32, 4, .LW .t1 ⟨.s7, (.int64 12)⟩),
  (0x60012f30#32, 4, .LW .t2 ⟨.s7, (.int64 16)⟩), (0x60012f34#32, 4, .LW .t0 ⟨.s7, (.int64 20)⟩)]
private noncomputable def tr_a_finAlu1 : SegA3aTrace := [
  (0x60012f38#32, 2, .LUI .a4 (.int64 16)), (0x60012f3a#32, 4, .ADDI .a6 .x0 (.int64 128)),
  (0x60012f3e#32, 4, .ADDI .a7 .x0 (.int64 127)), (0x60012f42#32, 4, .ADDI .a4 .a4 (.int64 (-256))),
  (0x60012f46#32, 4, .SRLI .t4 .t2 22), (0x60012f4a#32, 4, .SLLI .a2 .t0 10),
  (0x60012f4e#32, 4, .SRLI .s4 .t1 22), (0x60012f52#32, 4, .SLLI .s1 .t2 10),
  (0x60012f56#32, 4, .SRLI .a1 .t3 22), (0x60012f5a#32, 4, .SLLI .s0 .t1 10),
  (0x60012f5e#32, 4, .SLLI .a5 .t3 10), (0x60012f62#32, 4, .SLLI .a3 .s5 3),
  (0x60012f66#32, 2, .SLLI .t3 .t3 2), (0x60012f68#32, 4, .SLLI .t5 .s5 27),
  (0x60012f6c#32, 2, .SLLI .t1 .t1 2), (0x60012f6e#32, 2, .SLLI .t2 .t2 2),
  (0x60012f70#32, 2, .SLLI .t0 .t0 2), (0x60012f72#32, 4, .OR .t6 .a5 .a3),
  (0x60012f76#32, 4, .AND .a3 .t3 .a4), (0x60012f7a#32, 2, .SRLI .a5 .a5 24),
  (0x60012f7c#32, 4, .AND .a0 .t1 .a4), (0x60012f80#32, 4, .OR .t1 .a3 .a5),
  (0x60012f84#32, 4, .SRLI .a5 .s0 24), (0x60012f88#32, 4, .AND .a3 .t2 .a4),
  (0x60012f8c#32, 4, .OR .t2 .a0 .a5), (0x60012f90#32, 4, .SRLI .a5 .s1 24),
  (0x60012f94#32, 4, .AND .a0 .t0 .a4), (0x60012f98#32, 2, .OR .a3 .a3 .a5),
  (0x60012f9a#32, 4, .SRLI .a5 .a2 24), (0x60012f9e#32, 4, .OR .t0 .a0 .a5)]
private noncomputable def tr_a_finAlu2 : SegA3aTrace := [
  (0x60012fa2#32, 4, .ADD .t3 .s3 .s5), (0x60012fa6#32, 4, .OR .a2 .a2 .t4),
  (0x60012faa#32, 4, .OR .s1 .s1 .s4), (0x60012fae#32, 2, .OR .s0 .s0 .a1),
  (0x60012fb0#32, 2, .SLLI .a1 .a1 24), (0x60012fb2#32, 2, .SLLI .s4 .s4 24),
  (0x60012fb4#32, 2, .SLLI .t4 .t4 24), (0x60012fb6#32, 4, .AND .a0 .t6 .a4),
  (0x60012fba#32, 2, .AND .s0 .s0 .a4), (0x60012fbc#32, 2, .AND .s1 .s1 .a4),
  (0x60012fbe#32, 2, .AND .a2 .a2 .a4), (0x60012fc0#32, 2, .SLLI .a0 .a0 8),
  (0x60012fc2#32, 4, .OR .a4 .t5 .t1), (0x60012fc6#32, 2, .SLLI .s0 .s0 8),
  (0x60012fc8#32, 4, .OR .a1 .a1 .t2), (0x60012fcc#32, 2, .SLLI .s1 .s1 8),
  (0x60012fce#32, 4, .OR .a3 .s4 .a3), (0x60012fd2#32, 2, .SLLI .a2 .a2 8),
  (0x60012fd4#32, 4, .OR .a5 .t4 .t0), (0x60012fd8#32, 4, .OR .s8 .a4 .a0),
  (0x60012fdc#32, 2, .OR .s0 .s0 .a1), (0x60012fde#32, 4, .OR .s6 .a3 .s1),
  (0x60012fe2#32, 4, .OR .s4 .a5 .a2)]
private noncomputable def tr_a_finPadMs : SegA3aTrace := [
  (0x60012fee#32, 4, .ADDI .a0 .t3 (.int64 1)), (0x60012ff2#32, 4, .XORI .a2 .s5 (.int64 127)),
  (0x60012ff6#32, 2, .ADDI .a1 .x0 (.int64 0)), (0x60012ff8#32, 4, .AUIPC .ra (.int64 1)),
  (0x60012ffc#32, 4, .JALR .ra .ra (.int64 (-508)))]
private noncomputable def tr_a_finChk : SegA3aTrace := [
  (0x60013000#32, 4, .ANDI .a0 .s5 (.int64 112)), (0x60013004#32, 4, .ADDI .a1 .x0 (.int64 112))]

private theorem chk_a3a :
    boot0CheckTrace tr_a_ms64_1 ∧ boot0CheckTrace tr_a_ms64_2 ∧ boot0CheckTrace tr_a_ms64_3 ∧
    boot0CheckTrace tr_a_finLdPos ∧ boot0CheckTrace tr_a_finLdBlk ∧ boot0CheckTrace tr_a_finAlu1 ∧
    boot0CheckTrace tr_a_finAlu2 ∧ boot0CheckTrace tr_a_finPadMs ∧ boot0CheckTrace tr_a_finChk ∧
    boot0CheckTrace [(0x60012fe6#32, 4, .SB .a6 ⟨.t3, (.int64 0)⟩)] ∧
    boot0FetchDecode 0x60012fea#32 = some (4, ⟨.BEQ .s5 .a7 (.int64 34)⟩) ∧
    boot0FetchDecode 0x60013008#32 = some (4, ⟨.BNE .a0 .a1 (.int64 162)⟩) := by decide

theorem cal16_split_a3 (spF : BitVec 32) (w : Nat → BitVec 32) :
    (CryptoRegionV2.word (spF + (-64#32)) 16 w).asSep =
      (CryptoRegionV2.word (spF + (-64#32)) 12 w).asSep ⋆
      (CryptoRegionV2.word (spF + (-16#32)) 4 (fun i => w (12 + i))).asSep := by
  have h := wordRegionV2_split_at (spF + (-64#32)) 12 4 w (by decide)
  rw [show BitVec.ofNat 32 (4 * 12) = 48#32 from rfl, BitVec.add_assoc,
      show (-64#32 : BitVec 32) + 48#32 = -16#32 by decide] at h
  exact h

theorem cal16_merge_a3 (spF : BitVec 32) (w12 w4 : Nat → BitVec 32) :
    ∃ w16, (CryptoRegionV2.word (spF + (-64#32)) 12 w12).asSep ⋆
      (CryptoRegionV2.word (spF + (-16#32)) 4 w4).asSep =
      (CryptoRegionV2.word (spF + (-64#32)) 16 w16).asSep := by
  let w16 : Nat → BitVec 32 := fun i => if i < 12 then w12 i else w4 (i - 12)
  refine ⟨w16, ?_⟩
  rw [cal16_split_a3,
      wordRegionV2_congr (spF + (-64#32)) 12 w16 w12 (fun i hi => by dsimp only [w16]; simp [hi]),
      wordRegionV2_congr (spF + (-16#32)) 4 (fun i => w16 (12 + i)) w4 (fun i _ => by
        dsimp only [w16]; simp only [show ¬(12 + i < 12) by omega, ↓reduceIte]
        exact congrArg w4 (by omega))]

private theorem nat_add_eq_or_of_and_zero :
    ∀ (m a b : Nat), a < 2 ^ m → b < 2 ^ m → a &&& b = 0 → a + b = a ||| b
  | 0, a, b, ha, hb, _ => by rw [show a = 0 by omega, show b = 0 by omega]; rfl
  | k + 1, a, b, ha, hb, h0 => by
    have hBit0 : (a &&& b).testBit 0 = false := by rw [h0]; rfl
    rw [Nat.testBit_and, Nat.testBit_zero, Nat.testBit_zero] at hBit0
    have hDiv0 : (a / 2) &&& (b / 2) = 0 := by
      apply Nat.eq_of_testBit_eq; intro j
      rw [Nat.testBit_and, Nat.zero_testBit,
          show a / 2 = a >>> 1 from rfl, show b / 2 = b >>> 1 from rfl,
          Nat.testBit_shiftRight, Nat.testBit_shiftRight]
      have := congrArg (fun x => x.testBit (1 + j)) h0
      rwa [Nat.testBit_and, Nat.zero_testBit] at this
    have hRec := nat_add_eq_or_of_and_zero k (a / 2) (b / 2)
      (by rw [Nat.pow_succ] at ha; omega) (by rw [Nat.pow_succ] at hb; omega) hDiv0
    have hOrDiv : (a ||| b) / 2 = (a / 2) ||| (b / 2) := by
      apply Nat.eq_of_testBit_eq; intro j
      rw [Nat.testBit_or, show (a ||| b) / 2 = (a ||| b) >>> 1 from rfl,
          show a / 2 = a >>> 1 from rfl, show b / 2 = b >>> 1 from rfl,
          Nat.testBit_shiftRight, Nat.testBit_shiftRight, Nat.testBit_shiftRight, Nat.testBit_or]
    have hOrMod : (a ||| b) % 2 = a % 2 + b % 2 := by
      have hm0 := Nat.testBit_or a b 0
      simp only [Nat.testBit_zero] at hm0
      have ha2 : a % 2 = 0 ∨ a % 2 = 1 := by omega
      have hb2 : b % 2 = 0 ∨ b % 2 = 1 := by omega
      have hOr2 : (a ||| b) % 2 = 0 ∨ (a ||| b) % 2 = 1 := by omega
      rcases ha2 with ha2 | ha2 <;> rcases hb2 with hb2 | hb2 <;>
        rcases hOr2 with ho2 | ho2 <;> simp [ha2, hb2, ho2] at hBit0 hm0 ⊢
    omega

/-- Extends `sha512BitLenBswap_bytes_eq` to `blocks ≤ 2^25` (ALL `msg.length < 2^32`). -/
theorem sha512BitLenBswap_bytes_eq_le25 (blocks pos : Nat)
    (hBlk : blocks ≤ 2 ^ 25) (hPos : pos < 128) :
    let (s4, s6, s0, s8) := sha512BitLenBswap (BitVec.ofNat 32 blocks) 0#32 0#32 0#32
      (BitVec.ofNat 32 pos)
    u32ToBytesLE s4 ++ u32ToBytesLE s6 ++ u32ToBytesLE s0 ++ u32ToBytesLE s8 =
      u128ToBytesBE (8 * (128 * blocks + pos)) := by
  rcases Nat.lt_or_eq_of_le hBlk with hLt | rfl
  · exact sha512BitLenBswap_bytes_eq blocks pos hLt hPos
  · have h0 := sha512BitLenBswap_bytes_eq 0 pos (by decide) hPos
    dsimp only at h0 ⊢
    have hA1 : (BitVec.ofNat 32 (2 ^ 25) >>> 22) = 8#32 := by decide
    have hA5 : (BitVec.ofNat 32 (2 ^ 25) <<< 10) = 0#32 := by decide
    have hT3 : (BitVec.ofNat 32 (2 ^ 25) <<< 2) &&& 0x0000ff00#32 = 0#32 := by decide
    have hZ0 : (BitVec.ofNat 32 0 >>> 22) = 0#32 := by decide
    have hZ1 : (BitVec.ofNat 32 0 <<< 10) = 0#32 := by decide
    have hZ5 : (0#32 : BitVec 32) <<< 2 = 0#32 := by decide
    have hZ6 : (0#32 : BitVec 32) >>> 24 = 0#32 := by decide
    have hZ7 : (0#32 : BitVec 32) &&& 0x0000ff00#32 = 0#32 := by decide
    have hZ8 : (0#32 : BitVec 32) <<< 24 = 0#32 := by decide
    have hZ9 : (0#32 : BitVec 32) <<< 8 = 0#32 := by decide
    have h8b : (8#32 : BitVec 32) <<< 24 ||| 0#32 = 0x08000000#32 := by decide
    have hHi64 : 8 * (128 * 2 ^ 25 + pos) / 2 ^ 64 = 0 := by omega
    have hHi0 : 8 * (128 * 0 + pos) / 2 ^ 64 = 0 := by omega
    unfold sha512BitLenBswap u32ToBytesLE u128ToBytesBE u64ToBytesBE at h0 ⊢
    simp only [hA1, hA5, hT3, hZ0, hZ1, hZ5, hZ6, hZ7, hZ8, hZ9, h8b, hHi64,
      hHi0, BitVec.zero_or, BitVec.or_zero, List.cons_append, List.nil_append, List.cons.injEq,
      and_true] at h0 ⊢
    rcases h0 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, hb12, hb13, hb14, hb15⟩
    have hLoEq : ∀ s : Nat, s ≤ 24 →
        ((BitVec.ofNat 64 (8 * (128 * 2 ^ 25 + pos)) >>> s).setWidth 8) =
        ((BitVec.ofNat 64 (8 * (128 * 0 + pos)) >>> s).setWidth 8) := fun s hs => by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight,
          BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : 8 * (128 * 2 ^ 25 + pos) < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : 8 * (128 * 0 + pos) < 2 ^ 64),
          Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
      have hPow : (2 : Nat) ^ 32 = 2 ^ s * 2 ^ (32 - s) := by
        rw [← Nat.pow_add, show s + (32 - s) = 32 by omega]
      have hDvd : 2 ^ 8 ∣ 2 ^ (32 - s) := Nat.pow_dvd_pow 2 (by omega)
      rcases hDvd with ⟨c, hc⟩
      have hMul : 8 * (128 * 2 ^ 25 + pos) = 8 * (128 * 0 + pos) + 2 ^ s * (2 ^ 8 * (8 * c)) := by
        have h1 : 8 * (128 * 2 ^ 25 + pos) = 8 * (128 * 0 + pos) + 8 * 2 ^ 32 := by omega
        rw [h1, hPow, hc, Nat.mul_left_comm 8 (2 ^ s), Nat.mul_left_comm 8 (2 ^ 8)]
      rw [hMul, Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide)), Nat.add_mul_mod_self_left]
    have hHiByte : ∀ (s expected : Nat),
        (8 * (128 * 2 ^ 25 + pos) / 2 ^ s) % 256 = expected →
        UInt8.ofBitVec (BitVec.ofNat 8 expected) =
          UInt8.ofBitVec ((BitVec.ofNat 64 (8 * (128 * 2 ^ 25 + pos)) >>> s).setWidth 8) := by
      intro s expected hexp
      apply congrArg UInt8.ofBitVec; apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
          BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 8 * (128 * 2 ^ 25 + pos) < 2 ^ 64),
          Nat.shiftRight_eq_div_pow, show (2 : Nat) ^ 8 = 256 from rfl, hexp,
          Nat.mod_eq_of_lt (by rw [← hexp]; exact Nat.mod_lt _ (by decide))]
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      hHiByte 56 0 (by rw [Nat.div_eq_of_lt (by omega)]),
      hHiByte 48 0 (by rw [Nat.div_eq_of_lt (by omega)]),
      hHiByte 40 0 (by rw [Nat.div_eq_of_lt (by omega)]),
      hHiByte 32 8 (by
        rw [show 8 * (128 * 2 ^ 25 + pos) = 8 * pos + 2 ^ 32 * 8 by omega,
            Nat.add_mul_div_left _ _ (by decide),
            Nat.div_eq_of_lt (by omega : 8 * pos < 2 ^ 32)]),
      hb12.trans (congrArg UInt8.ofBitVec (hLoEq 24 (by decide)).symm),
      hb13.trans (congrArg UInt8.ofBitVec (hLoEq 16 (by decide)).symm),
      hb14.trans (congrArg UInt8.ofBitVec (hLoEq 8 (by decide)).symm),
      hb15.trans (congrArg UInt8.ofBitVec (hLoEq 0 (by decide)).symm)⟩

private theorem bv32_xor_127_vr (pos : Nat) (h : pos < 128) :
    BitVec.ofNat 32 pos ^^^ 127#32 = BitVec.ofNat 32 (127 - pos) := by
  have hAnd0 : pos &&& (pos ^^^ 127) = 0 := by
    apply Nat.eq_of_testBit_eq; intro j
    rw [Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit]
    by_cases hj : j < 7
    · have h7 : (127 : Nat).testBit j = true := by
        match j with | 0 | 1 | 2 | 3 | 4 | 5 | 6 => decide | _ + 7 => omega
      rw [h7]; cases pos.testBit j <;> rfl
    · have hp0 : pos.testBit j = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (show pos < 2 ^ 7 from h)
          (Nat.pow_le_pow_right (by decide) (by omega)))
      simp [hp0]
  have hOr127 : pos ||| (pos ^^^ 127) = 127 := by
    apply Nat.eq_of_testBit_eq; intro j
    rw [Nat.testBit_or, Nat.testBit_xor]
    by_cases hj : j < 7
    · have h7 : (127 : Nat).testBit j = true := by
        match j with | 0 | 1 | 2 | 3 | 4 | 5 | 6 => decide | _ + 7 => omega
      rw [h7]; cases pos.testBit j <;> rfl
    · have hp0 : pos.testBit j = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (show pos < 2 ^ 7 from h)
          (Nat.pow_le_pow_right (by decide) (by omega)))
      have h7 : (127 : Nat).testBit j = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : 127 < 2 ^ 7)
          (Nat.pow_le_pow_right (by decide) (by omega)))
      simp [hp0, h7]
  have hLt128 : pos ^^^ 127 < 128 := by
    have hGe : ∀ j, 7 ≤ j → (pos ^^^ 127).testBit j = false := fun j hj => by
      rw [Nat.testBit_xor]
      have hp0 : pos.testBit j = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (show pos < 2 ^ 7 from h)
          (Nat.pow_le_pow_right (by decide) hj))
      have h7 : (127 : Nat).testBit j = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : 127 < 2 ^ 7)
          (Nat.pow_le_pow_right (by decide) hj))
      simp [hp0, h7]
    have hMod7 : (pos ^^^ 127) % 2 ^ 7 = pos ^^^ 127 := by
      apply Nat.eq_of_testBit_eq; intro j
      rw [Nat.testBit_mod_two_pow]
      by_cases hj : j < 7
      · simp [hj]
      · simp [hj, hGe j (by omega)]
    rw [← hMod7]; exact Nat.mod_lt _ (by decide)
  have hEqSum := nat_add_eq_or_of_and_zero 7 pos (pos ^^^ 127) h hLt128 hAnd0
  rw [hOr127] at hEqSum
  have hNat : pos ^^^ 127 = 127 - pos := by omega
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_xor, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : pos < 2 ^ 32), Nat.mod_eq_of_lt (by decide : 127 < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : 127 - pos < 2 ^ 32), hNat]

private theorem bv32_and_112_eq_112_vr (pos : Nat) (h : pos < 128) :
    ((BitVec.ofNat 32 pos &&& 112#32) != 112#32) = decide (pos < 112) := by
  have hAnd : (pos &&& 112) = (pos / 16) * 16 := by
    apply Nat.eq_of_testBit_eq; intro j
    rw [Nat.testBit_and, show (pos / 16) * 16 = (pos / 16) * 2 ^ 4 by omega,
        Nat.testBit_mul_two_pow]
    by_cases h4 : j < 4
    · have h112 : (112 : Nat).testBit j = false := by
        match j with | 0 | 1 | 2 | 3 => decide | _ + 4 => omega
      simp [h112, show ¬(4 ≤ j) by omega]
    · by_cases h7 : j < 7
      · have h112 : (112 : Nat).testBit j = true := by
          match j with | 4 | 5 | 6 => decide | 0 | 1 | 2 | 3 | _ + 7 => omega
        rw [h112, Bool.and_true, decide_eq_true (by omega : 4 ≤ j), Bool.true_and,
            show (16 : Nat) = 2 ^ 4 from rfl, ← Nat.shiftRight_eq_div_pow,
            Nat.testBit_shiftRight, show 4 + (j - 4) = j by omega]
      · have h112 : (112 : Nat).testBit j = false :=
          Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : 112 < 2 ^ 7)
            (Nat.pow_le_pow_right (by decide) (by omega)))
        have hp0 : (pos / 16).testBit (j - 4) = false :=
          Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (show pos / 16 < 2 ^ 3 by omega)
            (Nat.pow_le_pow_right (by decide) (by omega)))
        simp [h112, hp0]
  have hEq : (BitVec.ofNat 32 pos &&& 112#32) = BitVec.ofNat 32 ((pos / 16) * 16) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : pos < 2 ^ 32), Nat.mod_eq_of_lt (by decide : 112 < 2 ^ 32),
        Nat.mod_eq_of_lt (by omega : pos / 16 * 16 < 2 ^ 32), hAnd]
  rw [hEq]
  by_cases hlt : pos < 112
  · simp only [hlt, decide_true, bne_iff_ne, ne_eq]
    intro heq
    have hN := congrArg BitVec.toNat heq
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
        show (112#32 : BitVec 32).toNat = 112 from rfl] at hN
    omega
  · simp only [hlt, decide_false, show pos / 16 = 7 by omega]; rfl

private theorem wordBytes_eq_shift8 (w : Nat → BitVec 32) (k r : Nat) (hr : r < 4) :
    wordBytes w (4 * k + r) = UInt8.ofBitVec ((w k >>> (8 * r)).setWidth 8) := by
  have hSh := wordBytes_shr_and w k
  have hTrunc : ∀ (b : UInt8) (v : BitVec 32), b.toBitVec.zeroExtend 32 = v →
      b = UInt8.ofBitVec (v.setWidth 8) := fun b v hv => by
    rw [← hv]; exact (u8_zext_trunc_id_vr b).symm
  have hMask : ∀ x : BitVec 32, (x &&& 0xff#32).setWidth 8 = x.setWidth 8 := fun x => by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_and]
    have hm : (0xff#32 : BitVec 32).getLsbD i = true := by revert i; decide
    simp [hi, hm]
  match r with
  | 0 => rw [hTrunc _ _ hSh.1, hMask]; rfl
  | 1 => rw [hTrunc _ _ hSh.2.1, hMask]; rfl
  | 2 => rw [hTrunc _ _ hSh.2.2.1, hMask]; rfl
  | 3 => exact hTrunc _ _ hSh.2.2.2
  | _ + 4 => omega

theorem u32ToBytesLE_word4_eq (base : BitVec 32) (s4 s6 s0 s8 : BitVec 32) :
    let w4 : Nat → BitVec 32 := fun i =>
      if i == 3 then s8 else if i == 2 then s0 else if i == 1 then s6 else s4
    let b16 := u32ToBytesLE s4 ++ u32ToBytesLE s6 ++ u32ToBytesLE s0 ++ u32ToBytesLE s8
    (CryptoRegionV2.word base 4 w4).asSep =
      (CryptoRegionV2.byte base 16 (fun i => b16.getD i 0)).asSep := by
  intro w4 b16
  rw [wordRegionV2_eq_byteRegionV2 base 4 w4]
  apply byteRegionV2_congr; intro i hi
  have hEq := wordBytes_eq_shift8 w4 (i / 4) (i % 4) (Nat.mod_lt i (by decide))
  rw [show 4 * (i / 4) + i % 4 = i by omega] at hEq
  rw [hEq]; dsimp only [w4, b16]
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 =>
    simp [u32ToBytesLE]
  | _ + 16 => omega

/-! ## 2. Segment A3 Part 1 (`0x6001_2eee..0x6001_300c / 30aa`): `3× memset`, BitLen, & Pad -/

private structure FinMidSnap where
  a2 : BitVec 32
  a3 : BitVec 32
  a4 : BitVec 32
  a6 : BitVec 32
  a7 : BitVec 32
  t0 : BitVec 32
  t1 : BitVec 32
  t2 : BitVec 32
  t4 : BitVec 32
  t5 : BitVec 32
  t6 : BitVec 32
  sp : BitVec 32
  cal : CalleeRegs

private def finMidOf (cs : CryptoSymStateV2) : FinMidSnap :=
  { a2 := (cs.regs.get .a2).eval, a3 := (cs.regs.get .a3).eval, a4 := (cs.regs.get .a4).eval,
    a6 := (cs.regs.get .a6).eval, a7 := (cs.regs.get .a7).eval, t0 := (cs.regs.get .t0).eval,
    t1 := (cs.regs.get .t1).eval, t2 := (cs.regs.get .t2).eval, t4 := (cs.regs.get .t4).eval,
    t5 := (cs.regs.get .t5).eval, t6 := (cs.regs.get .t6).eval, sp := (cs.regs.get .sp).eval,
    cal := getCalleeRegs cs.regs }

theorem vr_seg_a3_bitlen_pad (env : MmioEnv 32) {st : MmioState 32} {frame : Mem 32 → Prop}
    {spF pOut : BitVec 32} {blocks posF : Nat} {pad7 : BitVec 32}
    {bufF tail7 s624B s880B s3976B : Nat → UInt8}
    (hLay : Bao1xMmioMemLayout st.mach.data.dmem)
    (hPosLt : posF < 128)
    (hPc : st.mach.pc = pc64 0x60012eee#32)
    (hSp : st.mach.data.regs.get .sp = spF)
    (hS2 : st.mach.data.regs.get .s2 = pOut) (hS3 : st.mach.data.regs.get .s3 = spF + 2448#32)
    (hS7 : st.mach.data.regs.get .s7 = spF + 2416#32)
    (hSpAl : spF.toNat % 4 = 0) (hSpSr : InSramSpan spF 4192)
    (hMem : st.mach.data.dmem =⋆
      vrSha512StateSep (spF + 2416#32) blocks pad7 bufF posF tail7 ⋆
      (CryptoRegionV2.byte (spF + 624#32) 64 s624B).asSep ⋆
      (CryptoRegionV2.byte (spF + 880#32) 64 s880B).asSep ⋆
      (CryptoRegionV2.byte (spF + 3976#32) 64 s3976B).asSep ⋆ frame) :
    let bl := sha512BitLenBswap (BitVec.ofNat 32 blocks) 0#32 0#32 0#32 (BitVec.ofNat 32 posF)
    let s4v := bl.1; let s6v := bl.2.1; let s0v := bl.2.2.1; let s8v := bl.2.2.2
    let bufPad : Nat → UInt8 := fun i =>
      if i < posF then bufF i else if i = posF then 0x80 else 0
    ∃ (k : Nat) (sZ : MmioState 32),
      Boot0Steps env k st sZ ∧ sZ.mmioLog = st.mmioLog ∧
      sZ.mach.pc = pc64 (if posF < 112 then 0x600130aa#32 else 0x6001300c#32) ∧
      sZ.mach.data.regs.get .sp = spF ∧
      sZ.mach.data.regs.get .s0 = s0v ∧ sZ.mach.data.regs.get .s2 = pOut ∧
      sZ.mach.data.regs.get .s3 = spF + 2448#32 ∧ sZ.mach.data.regs.get .s4 = s4v ∧
      sZ.mach.data.regs.get .s6 = s6v ∧ sZ.mach.data.regs.get .s7 = spF + 2416#32 ∧
      sZ.mach.data.regs.get .s8 = s8v ∧ Bao1xMmioMemLayout sZ.mach.data.dmem ∧
      (sZ.mach.data.dmem =⋆
        vrSha512StateSep (spF + 2416#32) blocks pad7 bufPad posF tail7 ⋆
        (CryptoRegionV2.byte (spF + 624#32) 64 (fun _ => 0)).asSep ⋆
        (CryptoRegionV2.byte (spF + 880#32) 64 (fun _ => 0)).asSep ⋆
        (CryptoRegionV2.byte (spF + 3976#32) 64 (fun _ => 0)).asSep ⋆ frame) := by
  intro bl s4v s6v s0v s8v bufPad
  have hT := chk_a3a
  have hSha2416 : ∀ bf : Nat → UInt8,
      vrSha512StateSep (spF + 2416#32) blocks pad7 bf posF tail7 =
      (CryptoRegionV2.word (spF + 2416#32) 8 (vrSha512HdrW blocks pad7)).asSep ⋆
      (CryptoRegionV2.byte (spF + 2448#32) 128 bf).asSep ⋆
      (CryptoRegionV2.byte (spF + 2576#32) 1 (fun _ => UInt8.ofNat posF)).asSep ⋆
      (CryptoRegionV2.byte (spF + 2577#32) 7 tail7).asSep := fun bf => by
    unfold vrSha512StateSep
    rw [BitVec.add_assoc spF 2416#32 32#32, BitVec.add_assoc spF 2416#32 160#32,
        BitVec.add_assoc spF 2416#32 161#32]; rfl
  -- 3× `memset(..., 0, 64)` at `3976, 624, 880`
  let rf0 := st.mach.data.regs
  obtain ⟨s1a, hB1a, hL1a, hP1a, hD1a, hLy1a, hA0_1a, hA1_1a, hA2_1a, _, _, _, _, _, _, hRa1a,
    hSp1a, hCal1a⟩ :=
    symV2W_alu_snap env tr_a_ms64_1 hT.1 rfl PC_MEMSET
      { rfAluSnap rf0 with
        a0 := rf0.X2 + 2047#32 + 1929#32, a1 := 0#32, a2 := 64#32, ra := 0x60012f04#32 }
      hPc hLay rfl
  let frM1 := vrSha512StateSep (spF + 2416#32) blocks pad7 bufF posF tail7 ⋆
    (CryptoRegionV2.byte (spF + 624#32) 64 s624B).asSep ⋆
    (CryptoRegionV2.byte (spF + 880#32) 64 s880B).asSep ⋆ frame
  obtain ⟨k1, s1, hB1, hL1, hP1, hSp1, hCal1f, hLy1, hM1⟩ :=
    bao1xBoot0_memset_zero_any env s1a frM1 (spF + 3976#32) 0x60012f04#32 64 s3976B hLy1a hP1a
      (by rw [hA0_1a]; change rf0.get .sp + 2047#32 + 1929#32 = _
          rw [hSp, BitVec.add_assoc]; rfl)
      hA1_1a hA2_1a hRa1a (by decide)
      (inSramSpan_sub_vr hSpSr (off := 3976) (len := 64) (by decide))
      (by rw [hD1a]; exact sep_rw (by dsimp only [frM1]; ac_rfl) hMem)
  let rf1 := s1.mach.data.regs
  obtain ⟨s2a, hB2a, hL2a, hP2a, hD2a, hLy2a, hA0_2a, hA1_2a, hA2_2a, _, _, _, _, _, _, hRa2a,
    hSp2a, hCal2a⟩ :=
    symV2W_alu_snap env tr_a_ms64_2 hT.2.1 rfl PC_MEMSET
      { rfAluSnap rf1 with a0 := rf1.X2 + 624#32, a1 := 0#32, a2 := 64#32, ra := 0x60012f14#32 }
      hP1 hLy1 rfl
  let frM2 := vrSha512StateSep (spF + 2416#32) blocks pad7 bufF posF tail7 ⋆
    (CryptoRegionV2.byte (spF + 880#32) 64 s880B).asSep ⋆
    (CryptoRegionV2.byte (spF + 3976#32) 64 (fun _ => 0)).asSep ⋆ frame
  obtain ⟨k2, s2, hB2, hL2, hP2, hSp2, hCal2f, hLy2, hM2⟩ :=
    bao1xBoot0_memset_zero_any env s2a frM2 (spF + 624#32) 0x60012f14#32 64 s624B hLy2a hP2a
      (by rw [hA0_2a]; change rf1.get .sp + 624#32 = _
          rw [hSp1, hSp1a]; change rf0.get .sp + 624#32 = _; rw [hSp])
      hA1_2a hA2_2a hRa2a (by decide) (inSramSpan_sub_vr hSpSr (off := 624) (len := 64) (by decide))
      (by rw [hD2a]; exact sep_rw (by dsimp only [frM1, frM2]; ac_rfl) hM1)
  let rf2 := s2.mach.data.regs
  obtain ⟨s3a, hB3a, hL3a, hP3a, hD3a, hLy3a, hA0_3a, hA1_3a, hA2_3a, _, _, _, _, _, _, hRa3a,
    hSp3a, hCal3a⟩ :=
    symV2W_alu_snap env tr_a_ms64_3 hT.2.2.1 rfl PC_MEMSET
      { rfAluSnap rf2 with a0 := rf2.X2 + 880#32, a1 := 0#32, a2 := 64#32, ra := 0x60012f24#32 }
      hP2 hLy2 rfl
  let frM3 := vrSha512StateSep (spF + 2416#32) blocks pad7 bufF posF tail7 ⋆
    (CryptoRegionV2.byte (spF + 624#32) 64 (fun _ => 0)).asSep ⋆
    (CryptoRegionV2.byte (spF + 3976#32) 64 (fun _ => 0)).asSep ⋆ frame
  obtain ⟨k3, s3, hB3, hL3, hP3, hSp3, hCal3f, hLy3, hM3⟩ :=
    bao1xBoot0_memset_zero_any env s3a frM3 (spF + 880#32) 0x60012f24#32 64 s880B hLy3a hP3a
      (by rw [hA0_3a]; change rf2.get .sp + 880#32 = _
          rw [hSp2, hSp2a]; change rf1.get .sp + 880#32 = _
          rw [hSp1, hSp1a]; change rf0.get .sp + 880#32 = _; rw [hSp])
      hA1_3a hA2_3a hRa3a (by decide) (inSramSpan_sub_vr hSpSr (off := 880) (len := 64) (by decide))
      (by rw [hD3a]; exact sep_rw (by dsimp only [frM2, frM3]; ac_rfl) hM2)
  have hB03 := ((hB1a.trans hB1).trans (hB2a.trans hB2)).trans (hB3a.trans hB3)
  have hL03 : s3.mmioLog = st.mmioLog := by rw [hL3, hL3a, hL2, hL2a, hL1, hL1a]
  have hSp3' : s3.mach.data.regs.get .sp = spF :=
    hSp3.trans (hSp3a.trans (hSp2.trans (hSp2a.trans (hSp1.trans (hSp1a.trans hSp)))))
  have hCal3 : rfCalleeRegs s3.mach.data.regs = rfCalleeRegs rf0 :=
    (calleeRegs_of_forall hCal3f).trans (hCal3a.trans ((calleeRegs_of_forall hCal2f).trans
      (hCal2a.trans ((calleeRegs_of_forall hCal1f).trans hCal1a))))
  -- Load `pos` (`s5`) and `blocks` (`t3, t1, t2, t0`)
  let frZero3 := (CryptoRegionV2.byte (spF + 624#32) 64 (fun _ => 0)).asSep ⋆
    (CryptoRegionV2.byte (spF + 880#32) 64 (fun _ => 0)).asSep ⋆
    (CryptoRegionV2.byte (spF + 3976#32) 64 (fun _ => 0)).asSep ⋆ frame
  let rf3 := s3.mach.data.regs
  let r3 := mkCryptoRegsV2 rf3 [(.s7, .ptr 0 (spF + 2576#32) (-160#32))]
  have hAg3 : r3.agrees ⟨.byte (spF + 2576#32) 1 (fun _ => UInt8.ofNat posF), .empty, .empty,
      .empty, .empty, .empty⟩ rf3 := by
    apply mkCryptoRegsV2_agrees; intro p hp; simp only [List.mem_singleton] at hp; subst hp
    exact ⟨by simp, by dsimp only [RVal.eval]; rw [(calS7' hCal3).trans hS7, BitVec.add_assoc]
                       simp, rfl⟩
  let frPos := (CryptoRegionV2.word (spF + 2416#32) 8 (vrSha512HdrW blocks pad7)).asSep ⋆
    (CryptoRegionV2.byte (spF + 2448#32) 128 bufF).asSep ⋆
    (CryptoRegionV2.byte (spF + 2577#32) 7 tail7).asSep ⋆ frZero3
  have hSr2576 := inSramSpan_sub_vr hSpSr (off := 2576) (len := 1) (by decide)
  obtain ⟨s4, hB4, hL4, hP4, hM4, hLy4, _, _, _, _, _, _, _, _, _, _, hSp4, hCal4⟩ :=
    symV2W_mk1_snap env tr_a_finLdPos hT.2.2.2.1
      (r0 := .byte (spF + 2576#32) 1 (fun _ => UInt8.ofNat posF))
      (r1 := .byte (spF + 2576#32) 1 (fun _ => UInt8.ofNat posF)) (frame := frPos) 0x60012f28#32
      { rfAluSnap rf3 with
        cal := { rfCalleeRegs rf3 with
          s5 := (UInt8.ofNat posF).toBitVec.zeroExtend 32, s7 := (spF + 2576#32) + (-160#32) } }
      hP3 hAg3 (Nat.le_of_lt (inSramSpan_noWrap hSr2576))
      (by dsimp only [frM3] at hM3; rw [hSha2416 bufF] at hM3
          exact sep_rw (by dsimp only [frPos, frZero3]; ac_rfl) hM3)
      hSr2576 hLy3 rfl
  have hPosZext : (UInt8.ofNat posF).toBitVec.zeroExtend 32 = BitVec.ofNat 32 posF := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : posF < 256),
          Nat.mod_eq_of_lt (by omega : posF < 2 ^ 32)]
  have hS5_4 : s4.mach.data.regs.get .s5 = BitVec.ofNat 32 posF :=
    (calS5' hCal4).trans hPosZext
  have hS7_4 : s4.mach.data.regs.get .s7 = spF + 2416#32 := by
    rw [calS7' hCal4, BitVec.add_assoc]; simp
  let rf4 := s4.mach.data.regs
  let r4 := mkCryptoRegsV2 rf4 [(.s7, .ptr 0 (spF + 2416#32) 0#32)]
  let mHdr : CryptoMemV2 :=
    ⟨.word (spF + 2416#32) 8 (vrSha512HdrW blocks pad7), .empty, .empty, .empty, .empty, .empty⟩
  have hAg4 : r4.agrees mHdr rf4 := by
    apply mkCryptoRegsV2_agrees; intro p hp; simp only [List.mem_singleton] at hp; subst hp
    exact ⟨by simp, by dsimp only [RVal.eval]; rw [hS7_4, BitVec.add_zero], rfl⟩
  let frBlk := (CryptoRegionV2.byte (spF + 2448#32) 128 bufF).asSep ⋆
    (CryptoRegionV2.byte (spF + 2576#32) 1 (fun _ => UInt8.ofNat posF)).asSep ⋆
    (CryptoRegionV2.byte (spF + 2577#32) 7 tail7).asSep ⋆ frZero3
  have hSr2416 := inSramSpan_sub_vr hSpSr (off := 2416) (len := 32) (by decide)
  have hV2416 : (CryptoRegionV2.word (spF + 2416#32) 8 (vrSha512HdrW blocks pad7)).Valid :=
    ⟨bv32_al_off_vr hSpSr hSpAl (by decide) (by decide), Nat.le_of_lt (inSramSpan_noWrap hSr2416)⟩
  obtain ⟨_, s5, hB5, hL5, ⟨hP5, hR5, _⟩, _, hLy5, hD5Fn, hEq5⟩ :=
    symV2W_ckpt env (fun _ => false) tr_a_finLdBlk hT.2.2.2.2.1 (cs0 := ⟨0x60012f28#32, r4, mHdr⟩)
      (frame := frBlk)
      (fun cs => (cs.pc, (cs.regs.get .t3).eval, (cs.regs.get .t1).eval, (cs.regs.get .t2).eval,
                  (cs.regs.get .t0).eval, (cs.regs.get .sp).eval, getCalleeRegs cs.regs))
      (0x60012f38#32, BitVec.ofNat 32 blocks, 0#32, 0#32, 0#32, rf4.X2,
        { rfCalleeRegs rf4 with s7 := (spF + 2416#32) + 0#32 })
      ⟨hP4, hAg4,
        cryptoMemV2_mk1_matches hV2416 (sep_rw (by dsimp only [frPos, frBlk]; ac_rfl) hM4)⟩
      ⟨fun h => Bool.noConfusion h, fun h => Bool.noConfusion h, fun h => Bool.noConfusion h,
       fun h => Bool.noConfusion h, fun h => Bool.noConfusion h, fun h => Bool.noConfusion h⟩
      hLy4 rfl
  simp only [Prod.mk.injEq] at hEq5
  rcases hEq5 with ⟨e5P, e5T3, e5T1, e5T2, e5T0, e5Sp, e5Cal⟩
  have hD5 : s5.mach.data.dmem = s4.mach.data.dmem := hD5Fn rfl
  -- 53-insn `sha512BitLenBswap` in 2 pure-ALU hops (`tr_a_finAlu1` + `tr_a_finAlu2`)
  let rf5 := s5.mach.data.regs
  have hT3_5 : rf5.X28 = BitVec.ofNat 32 blocks := (hR5 .t3).1.trans e5T3
  have hT1_5 : rf5.X6 = 0#32 := (hR5 .t1).1.trans e5T1
  have hT2_5 : rf5.X7 = 0#32 := (hR5 .t2).1.trans e5T2
  have hT0_5 : rf5.X5 = 0#32 := (hR5 .t0).1.trans e5T0
  have hS5_5 : rf5.X21 = BitVec.ofNat 32 posF :=
    (calS5' (calleeRegs_rf_eq hR5 e5Cal)).trans hS5_4
  let m : BitVec 32 := 0x0000ff00#32
  let b0 := rf5.X28; let b1 := rf5.X6; let b2 := rf5.X7; let b3 := rf5.X5; let pv := rf5.X21
  let expMid : FinMidSnap :=
    { a2 := b3 <<< 10, a3 := (((b2 <<< 2) &&& m) ||| ((b2 <<< 10) >>> 24)), a4 := m,
      a6 := 128#32, a7 := 127#32, t0 := (((b3 <<< 2) &&& m) ||| ((b3 <<< 10) >>> 24)),
      t1 := (((b0 <<< 2) &&& m) ||| ((b0 <<< 10) >>> 24)),
      t2 := (((b1 <<< 2) &&& m) ||| ((b1 <<< 10) >>> 24)),
      t4 := b2 >>> 22, t5 := pv <<< 27, t6 := (b0 <<< 10) ||| (pv <<< 3), sp := rf5.X2,
      cal := { rfCalleeRegs rf5 with s0 := b1 <<< 10, s1 := b2 <<< 10, s4 := b1 >>> 22 } }
  let r5 := mkCryptoRegsV2 rf5 []
  obtain ⟨_, s6, hB6, hL6, hP6, hR6, hD6, hLy6, hEq6⟩ :=
    symV2W_alu env tr_a_finAlu1 hT.2.2.2.2.2.1 rfl (pc0 := 0x60012f38#32) (cr0 := r5)
      (fun cs => (cs.pc, finMidOf cs, (cs.regs.get .a1).eval))
      (0x60012fa2#32, expMid, b0 >>> 22) (hP5.trans (congrArg pc64 e5P))
      (mkCryptoRegsV2_agrees _ _ _ (by simp)) hLy5 rfl
  simp only [Prod.mk.injEq] at hEq6
  rcases hEq6 with ⟨e6P, e6Mid, e6A1⟩
  let rf6 := s6.mach.data.regs
  let r6 := mkCryptoRegsV2 rf6 []
  let s4r := ((rf6.X29 <<< 24) ||| rf6.X5) ||| (((rf6.X12 ||| rf6.X29) &&& rf6.X14) <<< 8)
  let s6r := ((rf6.X20 <<< 24) ||| rf6.X13) ||| (((rf6.X9 ||| rf6.X20) &&& rf6.X14) <<< 8)
  let s0r := (((rf6.X8 ||| rf6.X11) &&& rf6.X14) <<< 8) ||| ((rf6.X11 <<< 24) ||| rf6.X7)
  let s8r := (rf6.X30 ||| rf6.X6) ||| ((rf6.X31 &&& rf6.X14) <<< 8)
  obtain ⟨_, s7, hB7, hL7, hP7, hR7, hD7, hLy7, hEq7⟩ :=
    symV2W_alu env tr_a_finAlu2 hT.2.2.2.2.2.2.1 rfl (pc0 := 0x60012fa2#32) (cr0 := r6)
      (fun cs => (cs.pc, (cs.regs.get .t3).eval, (cs.regs.get .a6).eval, (cs.regs.get .a7).eval,
                  (cs.regs.get .sp).eval, getCalleeRegs cs.regs))
      (0x60012fe6#32, rf6.X19 + rf6.X21, rf6.X16, rf6.X17, rf6.X2,
        { rfCalleeRegs rf6 with
          s0 := s0r, s1 := ((rf6.X9 ||| rf6.X20) &&& rf6.X14) <<< 8,
          s4 := s4r, s6 := s6r, s8 := s8r })
      (hP6.trans (congrArg pc64 e6P)) (mkCryptoRegsV2_agrees _ _ _ (by simp)) hLy6 rfl
  simp only [Prod.mk.injEq] at hEq7
  rcases hEq7 with ⟨e7P, e7T3, e7A6, e7A7, e7Sp, e7Cal⟩
  have hCal6 := calleeRegs_rf_eq hR6 (congrArg FinMidSnap.cal e6Mid)
  have hCal7 := calleeRegs_rf_eq hR7 e7Cal
  have hS3_6 : rf6.X19 = spF + 2448#32 :=
    (calS3' hCal6).trans ((calS3' (calleeRegs_rf_eq hR5 e5Cal)).trans
      ((calS3' hCal4).trans ((calS3' hCal3).trans hS3)))
  have hS5_6 : rf6.X21 = BitVec.ofNat 32 posF := (calS5' hCal6).trans hS5_5
  have hS2_7 : s7.mach.data.regs.get .s2 = pOut :=
    (calS2' hCal7).trans ((calS2' hCal6).trans ((calS2' (calleeRegs_rf_eq hR5 e5Cal)).trans
      ((calS2' hCal4).trans ((calS2' hCal3).trans hS2))))
  have hS3_7 : s7.mach.data.regs.get .s3 = spF + 2448#32 := (calS3' hCal7).trans hS3_6
  have hS5_7 : s7.mach.data.regs.get .s5 = BitVec.ofNat 32 posF := (calS5' hCal7).trans hS5_6
  have hS7_7 : s7.mach.data.regs.get .s7 = spF + 2416#32 := by
    rw [(calS7' hCal7).trans ((calS7' hCal6).trans (calS7' (calleeRegs_rf_eq hR5 e5Cal))),
        BitVec.add_zero]
  have hSp7 : s7.mach.data.regs.get .sp = spF :=
    ((hR7 .sp).1.trans e7Sp).trans (((hR6 .sp).1.trans (congrArg FinMidSnap.sp e6Mid)).trans
      (((hR5 .sp).1.trans e5Sp).trans (hSp4.trans hSp3')))
  have hBitsEq : (s4r, s6r, s0r, s8r) = (s4v, s6v, s0v, s8v) := by
    have ha1 : rf6.X11 = b0 >>> 22 := (hR6 .a1).1.trans e6A1
    have ha2 : rf6.X12 = b3 <<< 10 := (hR6 .a2).1.trans (congrArg FinMidSnap.a2 e6Mid)
    have ha3 : rf6.X13 = (((b2 <<< 2) &&& m) ||| ((b2 <<< 10) >>> 24)) :=
      (hR6 .a3).1.trans (congrArg FinMidSnap.a3 e6Mid)
    have ha4 : rf6.X14 = m := (hR6 .a4).1.trans (congrArg FinMidSnap.a4 e6Mid)
    have ht0 : rf6.X5 = (((b3 <<< 2) &&& m) ||| ((b3 <<< 10) >>> 24)) :=
      (hR6 .t0).1.trans (congrArg FinMidSnap.t0 e6Mid)
    have ht1 : rf6.X6 = (((b0 <<< 2) &&& m) ||| ((b0 <<< 10) >>> 24)) :=
      (hR6 .t1).1.trans (congrArg FinMidSnap.t1 e6Mid)
    have ht2 : rf6.X7 = (((b1 <<< 2) &&& m) ||| ((b1 <<< 10) >>> 24)) :=
      (hR6 .t2).1.trans (congrArg FinMidSnap.t2 e6Mid)
    have ht4 : rf6.X29 = b2 >>> 22 := (hR6 .t4).1.trans (congrArg FinMidSnap.t4 e6Mid)
    have ht5 : rf6.X30 = pv <<< 27 := (hR6 .t5).1.trans (congrArg FinMidSnap.t5 e6Mid)
    have ht6 : rf6.X31 = (b0 <<< 10) ||| (pv <<< 3) :=
      (hR6 .t6).1.trans (congrArg FinMidSnap.t6 e6Mid)
    have hs0 : rf6.X8 = b1 <<< 10 := calS0' hCal6
    have hs1 : rf6.X9 = b2 <<< 10 := calS1' hCal6
    have hs4 : rf6.X20 = b1 >>> 22 := calS4' hCal6
    dsimp only [s4r, s6r, s0r, s8r, s4v, s6v, s0v, s8v]
    rw [ha1, ha2, ha3, ha4, ht0, ht1, ht2, ht4, ht5, ht6, hs0, hs1, hs4]
    dsimp only [b0, b1, b2, b3, pv, m]
    rw [hT3_5, hT1_5, hT2_5, hT0_5, hS5_5]; rfl
  -- Store `0x80` at `s3 + posF` via `symV2_store_sram_byte` + `BEQ s5, a7, 34`
  have hT3_7 : s7.mach.data.regs.get .t3 = (spF + 2448#32) + BitVec.ofNat 32 posF := by
    rw [(hR7 .t3).1.trans e7T3, hS3_6, hS5_6]
  have hA6_7 : s7.mach.data.regs.get .a6 = 128#32 :=
    ((hR7 .a6).1.trans e7A6).trans ((hR6 .a6).1.trans (congrArg FinMidSnap.a6 e6Mid))
  have hA7_7 : s7.mach.data.regs.get .a7 = 127#32 :=
    ((hR7 .a7).1.trans e7A7).trans ((hR6 .a7).1.trans (congrArg FinMidSnap.a7 e6Mid))
  let frSb := (CryptoRegionV2.word (spF + 2416#32) 8 (vrSha512HdrW blocks pad7)).asSep ⋆
    (CryptoRegionV2.byte (spF + 2576#32) 1 (fun _ => UInt8.ofNat posF)).asSep ⋆
    (CryptoRegionV2.byte (spF + 2577#32) 7 tail7).asSep ⋆ frZero3
  obtain ⟨s8, hB8, hL8, hP8, hR8, hLy8, hM8⟩ :=
    symV2_store_sram_byte env (sz := 4) (rs2 := .a6) (breg := .t3) (pc := 0x60012fe6#32)
      (base := spF + 2448#32) (v := 128#32) (n := 128) (bs := bufF) (off := BitVec.ofNat 32 posF)
      (fr := frSb) hT.2.2.2.2.2.2.2.2.2.1 (by decide)
      (hP7.trans (congrArg pc64 e7P)) hT3_7 hA6_7
      (inSramSpan_sub_vr hSpSr (off := 2448) (len := 128) (by decide))
      (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hPosLt) hLy7
      (by rw [hD7, hD6, hD5]; exact sep_rw (by dsimp only [frPos, frSb]; ac_rfl) hM4)
  have hB08 := ((((hB03.trans hB4).trans hB5).trans hB6).trans hB7).trans hB8
  have hL08 : s8.mmioLog = st.mmioLog := by rw [hL8, hL7, hL6, hL5, hL4, hL03]
  have hP8' : s8.mach.pc = pc64 0x60012fea#32 := hP8.trans (by decide)
  let buf8 : Nat → UInt8 := fun j => if j == posF then 0x80 else bufF j
  have hM8b : s8.mach.data.dmem =⋆ (CryptoRegionV2.byte (spF + 2448#32) 128 buf8).asSep ⋆ frSb := by
    rw [byteRegionV2_congr (spF + 2448#32) 128 _ buf8 (fun j _ => by
      dsimp only [buf8]
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : posF < 2 ^ 32)]; rfl)] at hM8
    exact hM8
  obtain ⟨s9, hS9, hL9, hP9, hR9, hD9⟩ :=
    boot0Step_beq env hP8' hT.2.2.2.2.2.2.2.2.2.2.1 (by decide)
  have hR9All : ∀ r, s9.mach.data.regs.get r = s7.mach.data.regs.get r := fun r => by
    rw [hR9, hR8]
  by_cases h127 : posF = 127
  · have hBr9 : (s8.mach.data.regs.get .s5 == s8.mach.data.regs.get .a7) = true := by
      rw [hR8, hS5_7, hA7_7, h127]; rfl
    simp only [hBr9, ↓reduceIte] at hP9
    have hNotLt : ¬(posF < 112) := by omega
    refine ⟨_, s9, hB08.trans (boot0Steps_one hS9), hL9.trans hL08,
      by simp only [hNotLt, ↓reduceIte]; exact hP9,
      (hR9All .sp).trans hSp7,
      (hR9All .s0).trans ((calS0' hCal7).trans (congrArg (fun t => t.2.2.1) hBitsEq)),
      (hR9All .s2).trans hS2_7, (hR9All .s3).trans hS3_7,
      (hR9All .s4).trans ((calS4' hCal7).trans (congrArg Prod.fst hBitsEq)),
      (hR9All .s6).trans ((calS6' hCal7).trans (congrArg (fun t => t.2.1) hBitsEq)),
      (hR9All .s7).trans hS7_7,
      (hR9All .s8).trans ((calS8' hCal7).trans (congrArg (fun t => t.2.2.2) hBitsEq)),
      hD9 ▸ hLy8, ?_⟩
    rw [hD9]
    rw [byteRegionV2_congr (spF + 2448#32) 128 buf8 bufPad (fun j hj => by
      dsimp only [buf8, bufPad]; by_cases hje : j = posF
      · subst hje; simp
      · simp [beq_eq_false_iff_ne.mpr hje, show j < posF by omega])] at hM8b
    rw [hSha2416 bufPad]; exact sep_rw (by dsimp only [frSb, frZero3]; ac_rfl) hM8b
  · have hBr9 : (s8.mach.data.regs.get .s5 == s8.mach.data.regs.get .a7) = false := by
      rw [hR8, hS5_7, hA7_7]; apply beq_false_of_ne; intro heq
      have hN := congrArg BitVec.toNat heq
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : posF < 2 ^ 32)] at hN; exact h127 hN
    simp only [hBr9, Bool.false_eq_true, ↓reduceIte] at hP9
    let rf9 := s9.mach.data.regs
    obtain ⟨s10, hB10, hL10, hP10, hD10, hLy10, hA0_10, hA1_10, hA2_10, _, _, _, _, _, _, hRa10,
      hSp10, hCal10⟩ :=
      symV2W_alu_snap env tr_a_finPadMs hT.2.2.2.2.2.2.2.1 rfl PC_MEMSET
        { rfAluSnap rf9 with
          a0 := rf9.X28 + 1#32, a1 := 0#32, a2 := rf9.X21 ^^^ 127#32, ra := 0x60013000#32 }
        hP9 (hD9 ▸ hLy8) rfl
    have hSpBuf8 := byteRegionV2_split_at (spF + 2448#32) (posF + 1) (127 - posF) buf8 (by omega)
    rw [show posF + 1 + (127 - posF) = 128 by omega] at hSpBuf8
    let frPm := (CryptoRegionV2.byte (spF + 2448#32) (posF + 1) buf8).asSep ⋆ frSb
    obtain ⟨k11, s11, hB11, hL11, hP11, hSp11, hCal11f, hLy11, hM11⟩ :=
      bao1xBoot0_memset_zero_any env s10 frPm ((spF + 2448#32) + BitVec.ofNat 32 (posF + 1))
        0x60013000#32 (127 - posF) (fun i => buf8 (posF + 1 + i)) hLy10 hP10
        (by rw [hA0_10]; change rf9.get .t3 + 1#32 = _
            rw [(hR9All .t3).trans hT3_7, BitVec.add_assoc,
                show (1#32 : BitVec 32) = BitVec.ofNat 32 1 from rfl, ← BitVec.ofNat_add])
        hA1_10
        (by rw [hA2_10]; change rf9.get .s5 ^^^ 127#32 = _
            rw [(hR9All .s5).trans hS5_7, bv32_xor_127_vr posF hPosLt])
        hRa10 (by decide)
        (by rw [BitVec.add_assoc, show (2448#32 : BitVec 32) = BitVec.ofNat 32 2448 from rfl,
                ← BitVec.ofNat_add]
            exact inSramSpan_sub_vr hSpSr (by omega))
        (by rw [hD10, hD9]; rw [hSpBuf8] at hM8b; exact sep_rw (by dsimp only [frPm]; ac_rfl) hM8b)
    let rf11 := s11.mach.data.regs
    have hCal11 : rfCalleeRegs rf11 = rfCalleeRegs rf9 :=
      (calleeRegs_of_forall hCal11f).trans hCal10
    obtain ⟨s12, hB12, hL12, hP12, hD12, hLy12, hA0_12, hA1_12, _, _, _, _, _, _, _, _, hSp12,
      hCal12⟩ :=
      symV2W_alu_snap env tr_a_finChk hT.2.2.2.2.2.2.2.2.1 rfl 0x60013008#32
        { rfAluSnap rf11 with a0 := rf11.X21 &&& 112#32, a1 := 112#32 } hP11 hLy11 rfl
    obtain ⟨s13, hS13, hL13, hP13, hR13, hD13⟩ :=
      boot0Step_bne env hP12 hT.2.2.2.2.2.2.2.2.2.2.2 (by decide)
    have hBr13 : (s12.mach.data.regs.get .a0 != s12.mach.data.regs.get .a1) =
        decide (posF < 112) := by
      rw [hA0_12, hA1_12]; change (rf11.get .s5 &&& 112#32 != 112#32) = _
      rw [(calS5' hCal11).trans ((hR9All .s5).trans hS5_7), bv32_and_112_eq_112_vr posF hPosLt]
    have hP13' : s13.mach.pc = pc64 (if posF < 112 then 0x600130aa#32 else 0x6001300c#32) := by
      rw [hP13, hBr13]; by_cases hlt : posF < 112 <;> simp [hlt] <;> decide
    have hGluePad : (CryptoRegionV2.byte (spF + 2448#32) (posF + 1) buf8).asSep ⋆
        (CryptoRegionV2.byte ((spF + 2448#32) + BitVec.ofNat 32 (posF + 1)) (127 - posF)
          (fun _ => 0)).asSep = (CryptoRegionV2.byte (spF + 2448#32) 128 bufPad).asSep := by
      have h := byteRegionV2_split_at (spF + 2448#32) (posF + 1) (127 - posF) bufPad (by omega)
      rw [show posF + 1 + (127 - posF) = 128 by omega] at h
      rw [h, byteRegionV2_congr _ (posF + 1) buf8 bufPad (fun j hj => by
            dsimp only [buf8, bufPad]; by_cases hje : j = posF
            · subst hje; simp
            · simp [beq_eq_false_iff_ne.mpr hje, show j < posF by omega]),
          byteRegionV2_congr _ (127 - posF) (fun _ => 0) (fun i => bufPad (posF + 1 + i))
            (fun i _ => by
              dsimp only [bufPad]
              simp [show ¬(posF + 1 + i < posF) by omega, show posF + 1 + i ≠ posF by omega])]
    have hCal13 : rfCalleeRegs s13.mach.data.regs = rfCalleeRegs rf9 :=
      cal_eq_of_rf hR13 (hCal12.trans hCal11)
    refine ⟨_, s13,
      ((((hB08.trans (boot0Steps_one hS9)).trans hB10).trans hB11).trans hB12).trans
        (boot0Steps_one hS13),
      by rw [hL13, hL12, hL11, hL10, hL9, hL08], hP13',
      get_eq_of_rf hR13 (hSp12.trans (hSp11.trans (hSp10.trans ((hR9All .sp).trans hSp7)))),
      (calS0' hCal13).trans ((hR9All .s0).trans ((calS0' hCal7).trans
        (congrArg (fun t => t.2.2.1) hBitsEq))),
      (calS2' hCal13).trans ((hR9All .s2).trans hS2_7),
      (calS3' hCal13).trans ((hR9All .s3).trans hS3_7),
      (calS4' hCal13).trans ((hR9All .s4).trans ((calS4' hCal7).trans
        (congrArg Prod.fst hBitsEq))),
      (calS6' hCal13).trans ((hR9All .s6).trans ((calS6' hCal7).trans
        (congrArg (fun t => t.2.1) hBitsEq))),
      (calS7' hCal13).trans ((hR9All .s7).trans hS7_7),
      (calS8' hCal13).trans ((hR9All .s8).trans ((calS8' hCal7).trans
        (congrArg (fun t => t.2.2.2) hBitsEq))),
      hD13 ▸ hLy12, ?_⟩
    rw [hD13, hD12]; dsimp only [frPm] at hM11
    have hM11' : s11.mach.data.dmem =⋆
        ((CryptoRegionV2.byte (spF + 2448#32) (posF + 1) buf8).asSep ⋆
         (CryptoRegionV2.byte ((spF + 2448#32) + BitVec.ofNat 32 (posF + 1)) (127 - posF)
           (fun _ => 0)).asSep) ⋆ frSb := sep_rw (by ac_rfl) hM11
    rw [hGluePad] at hM11'; rw [hSha2416 bufPad]
    exact sep_rw (by dsimp only [frSb, frZero3]; ac_rfl) hM11'

end -- public section

/--
info: 'LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.vr_seg_a3_bitlen_pad'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms vr_seg_a3_bitlen_pad

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0
