/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0Ed25519VerifyRawPrepSegA1
import LeanQbe.T.Logic.FrameCalc.Lemmas
meta import LeanQbe.T.Logic.FrameCalc.Tactic

/-!
# `VerifyingKey::verify_raw` Segment A2: Streaming `Sha512::update(msg)`
(`LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0Ed25519VerifyRawPrepSegA2`)

Strictly `<= std3` (`[propext, Classical.choice, Quot.sound]`), zero-`sorry`, zero-`native_decide`,
zero-`bv_decide` RV32IMAC machine-code proof of `VerifyingKey::verify_raw` Segment A2
(`0x6001_2e06..0x6001_2eee`, insns `85..162`) directly over `Boot0Steps` on `bao1x-boot0.img`:
- Handles both short messages (`msg.length < space`: 0 `compress_blocks` calls) and multi-block
  messages (`space ≤ msg.length`: 1st block fill + `compress_blocks(1)` + optional `remBlocks`
  DMA `compress_blocks` + tail copy).
- Maintains exact u128 block count `blocks = challenge.length / 128`, tail byte buffer
  `buf[0..posF) = challenge.drop (128 * blocks)`, ordered M0 `COMBOHASH` writes
  `vrSha512UpdWrites prehashed R pk msg`, and `Bao1xMmioMemLayout`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0

open Kraken.RISCV
open LeanQbe.T.Examples.Crypto.Ed25519
open LeanQbe.T.Examples.Crypto.Sha512.Spec

public section

/-! ## 1. Certified Segment A2 Traces (`0x6001_2e06..0x6001_2eee`) -/

private abbrev SegA2Trace := List (BitVec 32 × Nat × Operation)

private noncomputable def tr_a_upd0 : SegA2Trace := [
  (0x60012e06#32, 4, .LBU .s0 ⟨.sp, (.int64 168)⟩), (0x60012e0a#32, 4, .ADDI .a2 .x0 (.int64 128)),
  (0x60012e0e#32, 2, .SUB .a2 .a2 .s0), (0x60012e10#32, 4, .ADDI .s5 .sp (.int64 40))]
private noncomputable def tr_a_updLt : SegA2Trace := [
  (0x60012e18#32, 4, .ADD .a0 .s5 .s0), (0x60012e1c#32, 2, .ADD .a1 .x0 .s4),
  (0x60012e1e#32, 2, .ADD .a2 .x0 .s6), (0x60012e20#32, 4, .AUIPC .ra (.int64 1)),
  (0x60012e24#32, 4, .JALR .ra .ra (.int64 (-44)))]
private noncomputable def tr_a_updLtEnd : SegA2Trace := [
  (0x60012e28#32, 2, .ADD .s0 .s0 .s6), (0x60012e2a#32, 2, .JAL .x0 (.int64 170))]
private noncomputable def tr_a_updGe1 : SegA2Trace := [
  (0x60012e2e#32, 4, .ADD .s1 .s4 .a2), (0x60012e32#32, 4, .SUB .s6 .s6 .a2),
  (0x60012e36#32, 4, .ADD .a0 .s5 .s0), (0x60012e3a#32, 2, .ADD .a1 .x0 .s4),
  (0x60012e3c#32, 4, .AUIPC .ra (.int64 1)), (0x60012e40#32, 4, .JALR .ra .ra (.int64 (-72)))]
private noncomputable def tr_a_updGeC1a : SegA2Trace := [
  (0x60012e44#32, 2, .LW .a0 ⟨.sp, (.int64 16)⟩), (0x60012e46#32, 2, .LW .a1 ⟨.sp, (.int64 20)⟩),
  (0x60012e48#32, 2, .LW .a2 ⟨.sp, (.int64 24)⟩), (0x60012e4a#32, 2, .LW .a3 ⟨.sp, (.int64 28)⟩),
  (0x60012e4c#32, 4, .ADDI .a4 .a0 (.int64 1)), (0x60012e50#32, 4, .SLTIU .a0 .a4 (.int64 1)),
  (0x60012e54#32, 2, .ADD .a1 .a1 .a0), (0x60012e56#32, 4, .OR .a0 .a4 .a1),
  (0x60012e5a#32, 4, .SLTIU .a0 .a0 (.int64 1)), (0x60012e5e#32, 4, .ADD .a5 .a2 .a0),
  (0x60012e62#32, 4, .SLTU .a0 .a5 .a2), (0x60012e66#32, 2, .ADD .a3 .a3 .a0)]
private noncomputable def tr_a_updGeC1b : SegA2Trace := [
  (0x60012e68#32, 2, .LW .a0 ⟨.sp, (.int64 32)⟩), (0x60012e6a#32, 2, .SW .a4 ⟨.sp, (.int64 16)⟩),
  (0x60012e6c#32, 2, .SW .a1 ⟨.sp, (.int64 20)⟩), (0x60012e6e#32, 2, .SW .a5 ⟨.sp, (.int64 24)⟩),
  (0x60012e70#32, 2, .SW .a3 ⟨.sp, (.int64 28)⟩), (0x60012e72#32, 2, .ADDI .a2 .x0 (.int64 1)),
  (0x60012e74#32, 2, .ADD .a1 .x0 .s5), (0x60012e76#32, 4, .AUIPC .ra (.int64 1)),
  (0x60012e7a#32, 4, .JALR .ra .ra (.int64 (-340)))]
private noncomputable def tr_a_updGe2 : SegA2Trace := [
  (0x60012e7e#32, 2, .ADD .s4 .x0 .s1), (0x60012e80#32, 4, .ANDI .s1 .s6 (.int64 (-128))),
  (0x60012e84#32, 4, .ANDI .s0 .s6 (.int64 127)), (0x60012e88#32, 4, .SRLI .a2 .s6 7),
  (0x60012e8c#32, 2, .ADD .s1 .s1 .s4)]
private noncomputable def tr_a_updGeC2 : SegA2Trace := [
  (0x60012e90#32, 2, .LW .a0 ⟨.sp, (.int64 16)⟩), (0x60012e92#32, 2, .LW .a1 ⟨.sp, (.int64 20)⟩),
  (0x60012e94#32, 2, .LW .a3 ⟨.sp, (.int64 24)⟩), (0x60012e96#32, 2, .LW .a6 ⟨.sp, (.int64 28)⟩),
  (0x60012e98#32, 4, .ADD .a5 .a0 .a2), (0x60012e9c#32, 4, .SLTU .a0 .a5 .a0),
  (0x60012ea0#32, 4, .ADD .a4 .a1 .a0), (0x60012ea4#32, 4, .SLTU .a1 .a4 .a1),
  (0x60012ea8#32, 2, .AND .a1 .a1 .a0), (0x60012eaa#32, 2, .LW .a0 ⟨.sp, (.int64 32)⟩),
  (0x60012eac#32, 2, .ADD .a1 .a1 .a3), (0x60012eae#32, 4, .SLTU .a3 .a1 .a3),
  (0x60012eb2#32, 2, .ADD .a3 .a3 .a6), (0x60012eb4#32, 2, .SW .a5 ⟨.sp, (.int64 16)⟩),
  (0x60012eb6#32, 2, .SW .a4 ⟨.sp, (.int64 20)⟩), (0x60012eb8#32, 2, .SW .a1 ⟨.sp, (.int64 24)⟩),
  (0x60012eba#32, 2, .SW .a3 ⟨.sp, (.int64 28)⟩), (0x60012ebc#32, 2, .ADD .a1 .x0 .s4),
  (0x60012ebe#32, 4, .AUIPC .ra (.int64 1)), (0x60012ec2#32, 4, .JALR .ra .ra (.int64 (-412)))]
private noncomputable def tr_a_updTail : SegA2Trace := [
  (0x60012ec6#32, 2, .ADD .a0 .x0 .s5), (0x60012ec8#32, 2, .ADD .a1 .x0 .s1),
  (0x60012eca#32, 2, .ADD .a2 .x0 .s0), (0x60012ecc#32, 4, .AUIPC .ra (.int64 1)),
  (0x60012ed0#32, 4, .JALR .ra .ra (.int64 (-216)))]
private noncomputable def tr_a_updSave : SegA2Trace := [
  (0x60012ed4#32, 4, .SB .s0 ⟨.sp, (.int64 168)⟩),
  (0x60012ed8#32, 4, .ADDI .a0 .sp (.int64 2047)), (0x60012edc#32, 4, .ADDI .a0 .a0 (.int64 369)),
  (0x60012ee0#32, 2, .ADDI .a1 .sp (.int64 8)), (0x60012ee2#32, 4, .ADDI .a2 .x0 (.int64 168)),
  (0x60012ee6#32, 4, .AUIPC .ra (.int64 1)), (0x60012eea#32, 4, .JALR .ra .ra (.int64 (-242)))]

private theorem chk_a2 :
    boot0CheckTrace tr_a_upd0 ∧ boot0CheckTrace tr_a_updLt ∧ boot0CheckTrace tr_a_updLtEnd ∧
    boot0CheckTrace tr_a_updGe1 ∧ (boot0CheckTrace tr_a_updGeC1a ∧ boot0CheckTrace tr_a_updGeC1b) ∧
    boot0CheckTrace tr_a_updGe2 ∧ boot0CheckTrace tr_a_updGeC2 ∧ boot0CheckTrace tr_a_updTail ∧
    boot0CheckTrace tr_a_updSave ∧
    boot0FetchDecode 0x60012e14#32 = some (4, ⟨.BGEU .s6 .a2 (.int64 24)⟩) ∧
    boot0FetchDecode 0x60012e2c#32 = some (2, ⟨.BEQ .s0 .x0 (.int64 84)⟩) ∧
    boot0FetchDecode 0x60012e8e#32 = some (2, ⟨.BEQ .a2 .x0 (.int64 56)⟩) := by decide

private theorem cal16_split_vr (spF : BitVec 32) (w : Nat → BitVec 32) :
    (CryptoRegionV2.word (spF + (-64#32)) 16 w).asSep =
      (CryptoRegionV2.word (spF + (-64#32)) 12 w).asSep ⋆
      (CryptoRegionV2.word (spF + (-16#32)) 4 (fun i => w (12 + i))).asSep := by
  have h := wordRegionV2_split_at (spF + (-64#32)) 12 4 w (by decide)
  rw [show BitVec.ofNat 32 (4 * 12) = 48#32 from rfl, BitVec.add_assoc,
      show (-64#32 : BitVec 32) + 48#32 = -16#32 by decide] at h
  exact h

private theorem cal16_merge_vr (spF : BitVec 32) (w12 w4 : Nat → BitVec 32) :
    ∃ w16, (CryptoRegionV2.word (spF + (-64#32)) 12 w12).asSep ⋆
      (CryptoRegionV2.word (spF + (-16#32)) 4 w4).asSep =
      (CryptoRegionV2.word (spF + (-64#32)) 16 w16).asSep := by
  let w16 : Nat → BitVec 32 := fun i => if i < 12 then w12 i else w4 (i - 12)
  refine ⟨w16, ?_⟩
  rw [cal16_split_vr,
      wordRegionV2_congr (spF + (-64#32)) 12 w16 w12 (fun i hi => by dsimp only [w16]; simp [hi]),
      wordRegionV2_congr (spF + (-16#32)) 4 (fun i => w16 (12 + i)) w4 (fun i _ => by
        dsimp only [w16]; simp only [show ¬(12 + i < 12) by omega, ↓reduceIte]
        exact congrArg w4 (by omega))]

private theorem bv32_and_neg128_eq {rem0 : Nat} (hLt : rem0 < 2 ^ 32) :
    BitVec.ofNat 32 rem0 &&& (-128#32) = BitVec.ofNat 32 (128 * (rem0 / 128)) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hLt, Nat.mod_eq_of_lt (by omega : 128 * (rem0 / 128) < 2 ^ 32)]
  apply Nat.eq_of_testBit_eq; intro j
  rw [Nat.testBit_and]
  by_cases hj : j < 7
  · have hM0 : ((-128#32 : BitVec 32).toNat).testBit j = false := by revert j; decide
    rw [hM0, Bool.and_false, show 128 * (rem0 / 128) = (rem0 / 128) * 2 ^ 7 by omega,
        Nat.testBit_mul_two_pow]; simp [show ¬(7 ≤ j) by omega]
  · by_cases h32 : j < 32
    · have hM1 : ∀ k < 32, 7 ≤ k → ((-128#32 : BitVec 32).toNat).testBit k = true := by decide
      rw [hM1 j h32 (by omega), Bool.and_true,
          show 128 * (rem0 / 128) = (rem0 / 128) * 2 ^ 7 by omega,
          Nat.testBit_mul_two_pow, decide_eq_true (by omega : 7 ≤ j), Bool.true_and,
          show (128 : Nat) = 2 ^ 7 from rfl, ← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight,
          show 7 + (j - 7) = j by omega]
    · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hLt
            (Nat.pow_le_pow_right (by decide) (by omega))), Bool.false_and,
          Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by omega : 128 * (rem0 / 128) < 2 ^ 32)
            (Nat.pow_le_pow_right (by decide) (by omega)))]

/-! ## 2. Segment A2 Multi-Block Branch (`0x6001_2e2c..0x6001_2ed4`, `space ≤ msg.length`) -/

private theorem vr_seg_a2_rem_blocks (env : MmioEnv 32) (cc : Sha512CompressBlocksContract env)
    {s8 : MmioState 32} {frame : Mem 32 → Prop}
    {spF pOut msgPtr pad7 : BitVec 32} {prehashed : Bool}
    {cal6W : Nat → BitVec 32} {tail7 : Nat → UInt8}
    {R pk msg blk0L : List UInt8}
    (hLy8 : Bao1xMmioMemLayout s8.mach.data.dmem) (hLive : vrCombohashDoneLiveness env)
    (hRLen : R.length = 32) (hPkLen : pk.length = 32)
    (hMsgLt : msg.length < 2 ^ 32) (hMsgNW : msgPtr.toNat + msg.length < 2 ^ 32)
    (hGe : (if prehashed then 30 else 64) ≤ msg.length)
    (hRemAl : 128 ≤ msg.length - (if prehashed then 30 else 64) →
      (msgPtr + BitVec.ofNat 32 (if prehashed then 30 else 64)).toNat % 4 = 0)
    (hP8 : s8.mach.pc = pc64 (if (msg.length - (if prehashed then 30 else 64)) / 128 = 0
      then 0x60012ec6#32 else 0x60012e90#32))
    (hSp8 : s8.mach.data.regs.get .sp = spF)
    (hA2_8 : s8.mach.data.regs.get .a2 =
      BitVec.ofNat 32 ((msg.length - (if prehashed then 30 else 64)) / 128))
    (hS0_8 : s8.mach.data.regs.get .s0 =
      BitVec.ofNat 32 ((msg.length - (if prehashed then 30 else 64)) % 128))
    (hS1_8 : s8.mach.data.regs.get .s1 =
      (msgPtr + BitVec.ofNat 32 (if prehashed then 30 else 64)) +
      BitVec.ofNat 32 (128 * ((msg.length - (if prehashed then 30 else 64)) / 128)))
    (hS2_8 : s8.mach.data.regs.get .s2 = pOut)
    (hS3_8 : s8.mach.data.regs.get .s3 = spF + 2448#32)
    (hS4_8 : s8.mach.data.regs.get .s4 = msgPtr + BitVec.ofNat 32 (if prehashed then 30 else 64))
    (hS5_8 : s8.mach.data.regs.get .s5 = spF + 40#32)
    (hS7_8 : s8.mach.data.regs.get .s7 = spF + 2416#32)
    (hSpAl : spF.toNat % 4 = 0) (hSpSr : InSramSpan spF 4192)
    (hCalAl : (spF + (-64#32)).toNat % 4 = 0) (hCalSr : InSramSpan (spF + (-64#32)) 64)
    (hM8 : s8.mach.data.dmem =⋆
      (CryptoRegionV2.word (spF + (-64#32)) 16 cal6W).asSep ⋆
      (CryptoRegionV2.word (spF + 8#32) 8 (vrSha512HdrW 1 pad7)).asSep ⋆
      Eq (blk0L.At (spF + 40#32)) ⋆
      (CryptoRegionV2.byte (spF + 168#32) 1
        (fun _ => UInt8.ofNat (if prehashed then 98 else 64))).asSep ⋆
      (CryptoRegionV2.byte (spF + 169#32) 7 tail7).asSep ⋆
      (CryptoRegionV2.byte msgPtr msg.length (fun i => msg.getD i 0)).asSep ⋆ frame) :
    let pos0 := if prehashed then 98 else 64
    let space := if prehashed then 30 else 64
    let rem0 := msg.length - space
    let remBlocks := rem0 / 128
    let rem := rem0 % 128
    let challenge := vrSha512Challenge prehashed R pk msg
    let blocks := challenge.length / 128
    ∃ kM sM calM pfxM, Boot0Steps env kM s8 sM ∧
      sM.mmioLog = pfxM ++ s8.mmioLog ∧
      HasOrderedMmio pfxM
        (if remBlocks = 0 then []
         else vrCombohashPrefixWrites ((challenge.drop 128).take (128 * remBlocks))) ∧
      (∀ a v w, MmioEvent.read a v w ∈ pfxM → a = 0x4002_b00c#32) ∧
      MmioEvent.write (HW_COMBOHASH_BASE + 0x14#32) 4#32 32 ∉ pfxM ∧
      sM.mach.pc = pc64 0x60012ec6#32 ∧ sM.mach.data.regs.get .sp = spF ∧
      sM.mach.data.regs.get .s0 = BitVec.ofNat 32 rem ∧
      sM.mach.data.regs.get .s1 =
        (msgPtr + BitVec.ofNat 32 space) + BitVec.ofNat 32 (128 * remBlocks) ∧
      sM.mach.data.regs.get .s2 = pOut ∧ sM.mach.data.regs.get .s3 = spF + 2448#32 ∧
      sM.mach.data.regs.get .s5 = spF + 40#32 ∧ sM.mach.data.regs.get .s7 = spF + 2416#32 ∧
      Bao1xMmioMemLayout sM.mach.data.dmem ∧
      (sM.mach.data.dmem =⋆
        (CryptoRegionV2.word (spF + (-64#32)) 16 calM).asSep ⋆
        (CryptoRegionV2.word (spF + 8#32) 8 (vrSha512HdrW blocks pad7)).asSep ⋆
        Eq (blk0L.At (spF + 40#32)) ⋆
        (CryptoRegionV2.byte (spF + 168#32) 1 (fun _ => UInt8.ofNat pos0)).asSep ⋆
        (CryptoRegionV2.byte (spF + 169#32) 7 tail7).asSep ⋆
        (CryptoRegionV2.byte msgPtr msg.length (fun i => msg.getD i 0)).asSep ⋆ frame) := by
  intro pos0 space rem0 remBlocks rem challenge blocks
  have hT := chk_a2
  have hCal16Sp : (spF + (-64#32)) + 64#32 = spF := by rw [BitVec.add_assoc]; simp
  have hPrefLen : (vrSha512Prefix prehashed R pk).length = pos0 :=
    vrSha512Prefix_len prehashed R pk hRLen hPkLen
  have hChLen : challenge.length = pos0 + msg.length :=
    vrSha512Challenge_len prehashed R pk msg hRLen hPkLen
  have hPS : pos0 + space = 128 := by cases prehashed <;> rfl
  have hBlkGe : blocks = 1 + remBlocks := by dsimp only [blocks, remBlocks, rem0]; omega
  have hSr8 := inSramSpan_sub_vr hSpSr (off := 8) (len := 32) (by decide)
  have hV8 : (CryptoRegionV2.word (spF + 8#32) 8 (vrSha512HdrW 1 pad7)).Valid :=
    ⟨bv32_al_off_vr hSpSr hSpAl (by decide) (by decide), Nat.le_of_lt (inSramSpan_noWrap hSr8)⟩
  by_cases hRb0 : remBlocks = 0
  · have hRb0' : (msg.length - (if prehashed then 30 else 64)) / 128 = 0 := hRb0
    simp only [hRb0', ↓reduceIte] at hP8
    refine ⟨0, s8, cal6W, [], .refl _, rfl, (by simp [hRb0]; exact hasOrderedMmio_nil_vr _),
      (fun _ _ _ h => nomatch h), (fun h => nomatch h), hP8, hSp8, hS0_8, hS1_8, hS2_8, hS3_8,
      hS5_8, hS7_8, hLy8, ?_⟩
    rw [hBlkGe, hRb0]; exact hM8
  · have hRbPos : 0 < remBlocks := Nat.pos_of_ne_zero hRb0
    have hRb0' : ¬((msg.length - (if prehashed then 30 else 64)) / 128 = 0) := hRb0
    simp only [hRb0', ↓reduceIte] at hP8
    have hSpMsg1 : (CryptoRegionV2.byte msgPtr msg.length (fun i => msg.getD i 0)).asSep =
        (CryptoRegionV2.byte msgPtr space (fun i => msg.getD i 0)).asSep ⋆
        (CryptoRegionV2.byte (msgPtr + BitVec.ofNat 32 space) rem0
          (fun i => msg.getD (space + i) 0)).asSep := by
      have h := byteRegionV2_split_at msgPtr space rem0 (fun i => msg.getD i 0) (by omega)
      rw [show space + rem0 = msg.length by omega] at h; exact h
    let rf8 := s8.mach.data.regs
    let a2v : BitVec 32 := rf8.X12
    have hA2v : a2v = BitVec.ofNat 32 remBlocks := hA2_8
    have hAddBlk : (1#32 : BitVec 32) + a2v = BitVec.ofNat 32 blocks := by
      rw [hA2v, show (1#32 : BitVec 32) = BitVec.ofNat 32 1 from rfl, ← BitVec.ofNat_add, hBlkGe]
    have hNoCry : (1#32 + a2v).ult 1#32 = false := by
      rw [hAddBlk, BitVec.ult_eq_decide, BitVec.toNat_ofNat,
          show (1#32 : BitVec 32).toNat = 1 from rfl,
          Nat.mod_eq_of_lt (by omega : blocks < 2 ^ 32)]
      exact decide_eq_false (by omega)
    let hdr2Raw : Nat → BitVec 32 := fun i =>
      if i == 5 then (if (((if (0#32 + (if (1#32 + a2v).ult 1#32 then 1#32 else 0#32)).ult
        0#32 then 1#32 else 0#32) &&& (if (1#32 + a2v).ult 1#32 then 1#32 else 0#32)) + 0#32).ult
        0#32 then 1#32 else 0#32) + 0#32
      else if i == 4 then ((if (0#32 + (if (1#32 + a2v).ult 1#32 then 1#32 else 0#32)).ult 0#32
        then 1#32 else 0#32) &&& (if (1#32 + a2v).ult 1#32 then 1#32 else 0#32)) + 0#32
      else if i == 3 then 0#32 + (if (1#32 + a2v).ult 1#32 then 1#32 else 0#32)
      else if i == 2 then 1#32 + a2v
      else vrSha512HdrW 1 pad7 i
    have hHdr2Eq : ∀ i < 8, hdr2Raw i = vrSha512HdrW blocks pad7 i := fun i hi => by
      dsimp only [hdr2Raw, vrSha512HdrW]; rw [hNoCry]
      match i with
      | 0 | 1 | 3 | 4 | 5 | 6 | 7 => rfl
      | 2 => exact hAddBlk
      | _ + 8 => omega
    let r8 := mkCryptoRegsV2 rf8 [(.sp, .ptr 0 (spF + 8#32) (-8#32))]
    have hAg8 : r8.agrees ⟨.word (spF + 8#32) 8 (vrSha512HdrW 1 pad7), .empty, .empty, .empty,
        .empty, .empty⟩ rf8 := by
      apply mkCryptoRegsV2_agrees; intro p hp; simp only [List.mem_singleton] at hp; subst hp
      exact ⟨by simp, by dsimp only [RVal.eval]; rw [hSp8, BitVec.add_assoc]; simp, rfl⟩
    let frC2 := (CryptoRegionV2.word (spF + (-64#32)) 16 cal6W).asSep ⋆
      Eq (blk0L.At (spF + 40#32)) ⋆
      (CryptoRegionV2.byte (spF + 168#32) 1 (fun _ => UInt8.ofNat pos0)).asSep ⋆
      (CryptoRegionV2.byte (spF + 169#32) 7 tail7).asSep ⋆
      (CryptoRegionV2.byte msgPtr msg.length (fun i => msg.getD i 0)).asSep ⋆ frame
    obtain ⟨s9, hB9, hL9, hP9, hM9, hLy9, hA0_9, hA1_9, hA2_9, _, _, _, _, _, _, hRa9, hSp9,
      hCal9⟩ :=
      symV2W_mk1_snap env tr_a_updGeC2 hT.2.2.2.2.2.2.1
        (r0 := .word (spF + 8#32) 8 (vrSha512HdrW 1 pad7))
        (r1 := .word (spF + 8#32) 8 hdr2Raw) (frame := frC2)
        PC_COMBOHASH_SHA512_COMPRESS_BLOCKS
        { rfAluSnap rf8 with
          a0 := HW_COMBOHASH_BASE, a1 := 0#32 + rf8.X20,
          a3 := hdr2Raw 5, a4 := hdr2Raw 3, a5 := hdr2Raw 2, a6 := 0#32,
          ra := 0x60012ec6#32, sp := (spF + 8#32) + (-8#32) }
        hP8 hAg8 hV8 (by dsimp -failIfUnchanged only [frC2] at hM8 ⊢; fperm hM8) hSr8 hLy8 rfl
    rw [wordRegionV2_congr (spF + 8#32) 8 hdr2Raw (vrSha512HdrW blocks pad7) hHdr2Eq] at hM9
    let midL : List UInt8 := (challenge.drop 128).take (128 * remBlocks)
    have hMidLen : midL.length = 128 * remBlocks := by
      dsimp only [midL]; rw [List.length_take, List.length_drop, hChLen]; omega
    have hSpMsg2 : (CryptoRegionV2.byte msgPtr msg.length (fun i => msg.getD i 0)).asSep =
        (CryptoRegionV2.byte msgPtr space (fun i => msg.getD i 0)).asSep ⋆
        Eq (midL.At (msgPtr + BitVec.ofNat 32 space)) ⋆
        (CryptoRegionV2.byte
          ((msgPtr + BitVec.ofNat 32 space) + BitVec.ofNat 32 (128 * remBlocks)) rem
          (fun i => msg.getD (space + 128 * remBlocks + i) 0)).asSep := by
      have h2 := byteRegionV2_split_at (msgPtr + BitVec.ofNat 32 space) (128 * remBlocks) rem
        (fun i => msg.getD (space + i) 0) (by omega)
      rw [show 128 * remBlocks + rem = rem0 by omega] at h2
      have hMidAt : Eq (midL.At (msgPtr + BitVec.ofNat 32 space)) =
          (CryptoRegionV2.byte (msgPtr + BitVec.ofNat 32 space) (128 * remBlocks)
            (fun i => midL.getD i 0)).asSep := by
        conv => lhs; rw [← list_eq_range_map_getD midL, ← byteRegionV2_eq_at_list, hMidLen]
      rw [hSpMsg1, h2, hMidAt,
          byteRegionV2_congr _ (128 * remBlocks)
            (fun i => msg.getD (space + i) 0) (fun i => midL.getD i 0) (fun i hi => by
              dsimp only [midL, challenge, vrSha512Challenge]
              simp only [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hi,
                List.getElem?_drop]
              rw [List.getElem?_append_right (by rw [hPrefLen]; omega), hPrefLen,
                  show 128 + i - pos0 = space + i by omega]),
          byteRegionV2_congr _ rem (fun i => msg.getD (space + (128 * remBlocks + i)) 0)
            (fun i => msg.getD (space + 128 * remBlocks + i) 0)
            (fun _ _ => congrArg (fun k => msg.getD k 0) (by omega))]
      sep_perm
    let frCC2 := (CryptoRegionV2.word (spF + 8#32) 8 (vrSha512HdrW blocks pad7)).asSep ⋆
      Eq (blk0L.At (spF + 40#32)) ⋆
      (CryptoRegionV2.byte (spF + 168#32) 1 (fun _ => UInt8.ofNat pos0)).asSep ⋆
      (CryptoRegionV2.byte (spF + 169#32) 7 tail7).asSep ⋆
      (CryptoRegionV2.byte msgPtr space (fun i => msg.getD i 0)).asSep ⋆
      (CryptoRegionV2.byte
        ((msgPtr + BitVec.ofNat 32 space) + BitVec.ofNat 32 (128 * remBlocks)) rem
        (fun i => msg.getD (space + 128 * remBlocks + i) 0)).asSep ⋆ frame
    obtain ⟨k10, s10, cal10W, pfx2, hB10, hL10, hOrd2, hRds2, hNoO2, hP10, hSp10, hCal10f, hLy10,
      hM10⟩ :=
      cc.run s9 frCC2 (spF + (-64#32)) (msgPtr + BitVec.ofNat 32 space) 0x60012ec6#32 remBlocks
        cal6W midL hLy9 hLive hP9
        (by rw [hSp9, BitVec.add_assoc spF 8#32 (-8#32), BitVec.add_assoc spF (-64#32) 64#32]
            simp)
        hA0_9 (by rw [hA1_9]; change 0#32 + rf8.get .s4 = _
                  rw [BitVec.zero_add]; exact hS4_8)
        (hA2_9.trans hA2v) hRa9 (by decide) hRbPos hCalAl hCalSr
        (hRemAl (by dsimp only [remBlocks, rem0] at hRbPos; omega))
        (by rw [bv32_add_ofNat_toNat_vr (by omega)]; omega) hMidLen
        (by dsimp only [frC2] at hM9; rw [hSpMsg2] at hM9
            dsimp -failIfUnchanged only [frCC2] at hM9 ⊢; fperm hM9)
    have hCal10 : rfCalleeRegs s10.mach.data.regs = rfCalleeRegs rf8 :=
      (calleeRegs_of_forall hCal10f).trans hCal9
    refine ⟨_, s10, cal10W, pfx2, hB9.trans hB10, by rw [hL10, hL9],
      by simp [hRb0]; exact hOrd2, hRds2, hNoO2, hP10, hSp10.trans hCal16Sp,
      (calS0' hCal10).trans hS0_8, (calS1' hCal10).trans hS1_8,
      (calS2' hCal10).trans hS2_8, (calS3' hCal10).trans hS3_8,
      (calS5' hCal10).trans hS5_8, (calS7' hCal10).trans hS7_8, hLy10, ?_⟩
    dsimp only [frCC2] at hM10
    have hM10' : s10.mach.data.dmem =⋆
        (CryptoRegionV2.word (spF + (-64#32)) 16 cal10W).asSep ⋆
        (CryptoRegionV2.word (spF + 8#32) 8 (vrSha512HdrW blocks pad7)).asSep ⋆
        Eq (blk0L.At (spF + 40#32)) ⋆
        (CryptoRegionV2.byte (spF + 168#32) 1 (fun _ => UInt8.ofNat pos0)).asSep ⋆
        (CryptoRegionV2.byte (spF + 169#32) 7 tail7).asSep ⋆
        ((CryptoRegionV2.byte msgPtr space (fun i => msg.getD i 0)).asSep ⋆
         Eq (midL.At (msgPtr + BitVec.ofNat 32 space)) ⋆
         (CryptoRegionV2.byte
           ((msgPtr + BitVec.ofNat 32 space) + BitVec.ofNat 32 (128 * remBlocks)) rem
           (fun i => msg.getD (space + 128 * remBlocks + i) 0)).asSep) ⋆ frame := by fperm hM10
    rw [← hSpMsg2] at hM10'; exact hM10'

private theorem vr_seg_a2_ge_branch (env : MmioEnv 32) (cc : Sha512CompressBlocksContract env)
    {st : MmioState 32} {frame : Mem 32 → Prop}
    {spF pOut msgPtr : BitVec 32} {prehashed : Bool}
    {cal16W : Nat → BitVec 32} {pad7 : BitVec 32} {tail7 : Nat → UInt8}
    {R pk msg : List UInt8}
    (hLay : Bao1xMmioMemLayout st.mach.data.dmem) (hLive : vrCombohashDoneLiveness env)
    (hRLen : R.length = 32) (hPkLen : pk.length = 32)
    (hMsgLt : msg.length < 2 ^ 32) (hMsgNW : msgPtr.toNat + msg.length < 2 ^ 32)
    (hGe : (if prehashed then 30 else 64) ≤ msg.length)
    (hRemAl : 128 ≤ msg.length - (if prehashed then 30 else 64) →
      (msgPtr + BitVec.ofNat 32 (if prehashed then 30 else 64)).toNat % 4 = 0)
    (hPc : st.mach.pc = pc64 0x60012e2c#32)
    (hSp : st.mach.data.regs.get .sp = spF)
    (hA2 : st.mach.data.regs.get .a2 = BitVec.ofNat 32 (if prehashed then 30 else 64))
    (hS0 : st.mach.data.regs.get .s0 = BitVec.ofNat 32 (if prehashed then 98 else 64))
    (hS2 : st.mach.data.regs.get .s2 = pOut) (hS3 : st.mach.data.regs.get .s3 = spF + 2448#32)
    (hS4 : st.mach.data.regs.get .s4 = msgPtr) (hS5 : st.mach.data.regs.get .s5 = spF + 40#32)
    (hS6 : st.mach.data.regs.get .s6 = BitVec.ofNat 32 msg.length)
    (hS7 : st.mach.data.regs.get .s7 = spF + 2416#32)
    (hSpAl : spF.toNat % 4 = 0) (hSpSr : InSramSpan spF 4192)
    (hCalAl : (spF + (-64#32)).toNat % 4 = 0) (hCalSr : InSramSpan (spF + (-64#32)) 64)
    (hMem : let pos0 := if prehashed then 98 else 64
      let prefL := vrSha512Prefix prehashed R pk
      let buf0 : Nat → UInt8 := fun i => if i < pos0 then prefL.getD i 0 else 0
      st.mach.data.dmem =⋆
        (CryptoRegionV2.word (spF + (-64#32)) 16 cal16W).asSep ⋆
        (CryptoRegionV2.word (spF + 8#32) 8 (vrSha512HdrW 0 pad7)).asSep ⋆
        (CryptoRegionV2.byte (spF + 40#32) 128 buf0).asSep ⋆
        (CryptoRegionV2.byte (spF + 168#32) 1 (fun _ => UInt8.ofNat pos0)).asSep ⋆
        (CryptoRegionV2.byte (spF + 169#32) 7 tail7).asSep ⋆
        (CryptoRegionV2.byte msgPtr msg.length (fun i => msg.getD i 0)).asSep ⋆ frame) :
    let pos0 := if prehashed then 98 else 64
    let challenge := vrSha512Challenge prehashed R pk msg
    let blocks := challenge.length / 128
    let posF := challenge.length % 128
    let tailL := challenge.drop (128 * blocks)
    ∃ (k : Nat) (sT : MmioState 32) (calJ : Nat → BitVec 32)
      (bufF : Nat → UInt8) (pfx : List (MmioEvent 32)),
      Boot0Steps env k st sT ∧ sT.mmioLog = pfx ++ st.mmioLog ∧
      HasOrderedMmio pfx (vrSha512UpdWrites prehashed R pk msg) ∧
      (∀ a v w, MmioEvent.read a v w ∈ pfx → a = 0x4002_b00c#32) ∧
      MmioEvent.write (HW_COMBOHASH_BASE + 0x14#32) 4#32 32 ∉ pfx ∧
      sT.mach.pc = pc64 0x60012ed4#32 ∧ sT.mach.data.regs.get .sp = spF ∧
      sT.mach.data.regs.get .s0 = BitVec.ofNat 32 posF ∧
      sT.mach.data.regs.get .s2 = pOut ∧ sT.mach.data.regs.get .s3 = spF + 2448#32 ∧
      sT.mach.data.regs.get .s7 = spF + 2416#32 ∧
      Bao1xMmioMemLayout sT.mach.data.dmem ∧
      (∀ i < posF, bufF i = tailL.getD i 0) ∧
      (sT.mach.data.dmem =⋆
        (CryptoRegionV2.word (spF + (-64#32)) 16 calJ).asSep ⋆
        (CryptoRegionV2.word (spF + 8#32) 8 (vrSha512HdrW blocks pad7)).asSep ⋆
        (CryptoRegionV2.byte (spF + 40#32) 128 bufF).asSep ⋆
        (CryptoRegionV2.byte (spF + 168#32) 1 (fun _ => UInt8.ofNat pos0)).asSep ⋆
        (CryptoRegionV2.byte (spF + 169#32) 7 tail7).asSep ⋆
        (CryptoRegionV2.byte msgPtr msg.length (fun i => msg.getD i 0)).asSep ⋆ frame) := by
  intro pos0 challenge blocks posF tailL
  have hT := chk_a2; have hSpNW := inSramSpan_noWrap hSpSr
  let space : Nat := if prehashed then 30 else 64
  let prefL := vrSha512Prefix prehashed R pk
  let buf0 : Nat → UInt8 := fun i => if i < pos0 then prefL.getD i 0 else 0
  let rem0 : Nat := msg.length - space
  let remBlocks : Nat := rem0 / 128
  let rem : Nat := rem0 % 128
  have hPrefLen : prefL.length = pos0 := vrSha512Prefix_len prehashed R pk hRLen hPkLen
  have hChLen : challenge.length = pos0 + msg.length :=
    vrSha512Challenge_len prehashed R pk msg hRLen hPkLen
  have hPosSpace : pos0 + space = 128 := by cases prehashed <;> decide
  have hBlkGe : blocks = 1 + remBlocks := by
    dsimp only [blocks, remBlocks, rem0]; rw [hChLen]; omega
  have hPosGe : posF = rem := by dsimp only [posF, rem, rem0]; rw [hChLen]; omega
  have hCal16Sp : (spF + (-64#32)) + 64#32 = spF := by rw [BitVec.add_assoc]; simp
  have hCal4Off : (spF + (-64#32)) + 48#32 = spF + (-16#32) := by rw [BitVec.add_assoc]; rfl
  have hCal4Sp : (spF + (-16#32)) + 16#32 = spF := by rw [BitVec.add_assoc]; simp
  have hCal4Al : (spF + (-16#32)).toNat % 4 = 0 := by
    rw [← hCal4Off]; exact bv32_al_off_vr hCalSr hCalAl (by decide) (by decide)
  have hCal4Sr : InSramSpan (spF + (-16#32)) 16 := by
    rw [← hCal4Off]; exact inSramSpan_sub_vr hCalSr (off := 48) (len := 16) (by decide)
  -- `BEQ s0, x0, +84` at `0x60012e2c` NOT taken (`pos0 ∈ {64, 98} ≠ 0`)
  obtain ⟨s2b, hS2c, hL2c, hP2c, hR2c, hD2c⟩ :=
    boot0Step_beq env hPc hT.2.2.2.2.2.2.2.2.2.2.1 (by decide)
  have hBrPos0 : (st.mach.data.regs.get .s0 == st.mach.data.regs.get .x0) = false := by
    rw [hS0, show st.mach.data.regs.get .x0 = 0#32 from rfl]; cases prehashed <;> rfl
  simp only [hBrPos0, Bool.false_eq_true, ↓reduceIte] at hP2c
  -- `tr_a_updGe1` + `memcpy(spF + 40 + pos0, msgPtr, space)`
  let rf2b := s2b.mach.data.regs
  obtain ⟨s3, hB3, hL3, hP3, hD3, hLy3, hA0_3, hA1_3, hA2_3, _, _, _, _, _, _, hRa3, hSp3,
    hCal3⟩ :=
    symV2W_alu_snap env tr_a_updGe1 hT.2.2.2.1 rfl PC_MEMCPY
      { rfAluSnap rf2b with
        a0 := rf2b.X21 + rf2b.X8, a1 := 0#32 + rf2b.X20, ra := 0x60012e44#32,
        cal := { rfCalleeRegs rf2b with
          s1 := rf2b.X20 + rf2b.X12, s6 := rf2b.X22 - rf2b.X12 } } hP2c (hD2c ▸ hLay) rfl
  have hSpMsg1 := byteRegionV2_split_at msgPtr space rem0 (fun i => msg.getD i 0) (by omega)
  rw [show space + rem0 = msg.length by omega] at hSpMsg1
  have hSpBuf0 := byteRegionV2_split_at (spF + 40#32) pos0 space buf0 (by omega)
  rw [hPosSpace] at hSpBuf0
  let frMc1 := (CryptoRegionV2.word (spF + (-64#32)) 12 cal16W).asSep ⋆
    (CryptoRegionV2.byte (spF + 40#32) pos0 buf0).asSep ⋆
    (CryptoRegionV2.byte (msgPtr + BitVec.ofNat 32 space) rem0
      (fun i => msg.getD (space + i) 0)).asSep ⋆
    (CryptoRegionV2.word (spF + 8#32) 8 (vrSha512HdrW 0 pad7)).asSep ⋆
    (CryptoRegionV2.byte (spF + 168#32) 1 (fun _ => UInt8.ofNat pos0)).asSep ⋆
    (CryptoRegionV2.byte (spF + 169#32) 7 tail7).asSep ⋆ frame
  obtain ⟨k4, s4, cal4', hB4, hL4, hP4, hSp4, hCal4f, hLy4, hM4⟩ :=
    bao1xBoot0_memcpy_any env s3 frMc1 (spF + (-16#32))
      ((spF + 40#32) + BitVec.ofNat 32 pos0) msgPtr 0x60012e44#32 space
      (fun i => cal16W (12 + i)) (fun i => buf0 (pos0 + i)) (fun i => msg.getD i 0) hLy3 hP3
      (by rw [hSp3.trans (get_eq_of_rf hR2c hSp), hCal4Sp])
      (by rw [hA0_3]; change rf2b.get .s5 + rf2b.get .s0 = _
          rw [get_eq_of_rf hR2c hS5, get_eq_of_rf hR2c hS0])
      (by rw [hA1_3]; change 0#32 + rf2b.get .s4 = _
          rw [BitVec.zero_add]; exact get_eq_of_rf hR2c hS4)
      (hA2_3.trans (get_eq_of_rf hR2c hA2)) hRa3 (by decide) hCal4Al hCal4Sr
      (by rw [BitVec.add_assoc, show (40#32 : BitVec 32) = BitVec.ofNat 32 40 from rfl,
              ← BitVec.ofNat_add]
          exact inSramSpan_sub_vr hSpSr (by omega))
      (by omega)
      (by rw [hD3, hD2c]; dsimp only at hMem
          rw [cal16_split_vr spF cal16W, hSpBuf0, hSpMsg1] at hMem
          dsimp -failIfUnchanged only [frMc1] at hMem ⊢; fperm hMem)
  let blk0L : List UInt8 := challenge.take 128
  have hBlk0Len : blk0L.length = 128 := by simp [blk0L, hChLen]; omega
  have hBlk0Glue : (CryptoRegionV2.byte (spF + 40#32) pos0 buf0).asSep ⋆
      (CryptoRegionV2.byte ((spF + 40#32) + BitVec.ofNat 32 pos0) space
        (fun i => msg.getD i 0)).asSep = Eq (blk0L.At (spF + 40#32)) := by
    have h1 := byteRegionV2_split_at (spF + 40#32) pos0 space (fun i => blk0L.getD i 0) (by omega)
    rw [hPosSpace] at h1
    conv => rhs; rw [← list_eq_range_map_getD blk0L, ← byteRegionV2_eq_at_list, hBlk0Len, h1]
    rw [byteRegionV2_congr _ pos0 buf0 (fun i => blk0L.getD i 0) (fun i hi => by
          dsimp only [buf0, blk0L, challenge, vrSha512Challenge]
          simp only [hi, ↓reduceIte, List.getD_eq_getElem?_getD,
            List.getElem?_take_of_lt (by omega : i < 128)]
          rw [List.getElem?_append_left (by rw [hPrefLen]; omega)]),
        byteRegionV2_congr _ space (fun i => msg.getD i 0) (fun i => blk0L.getD (pos0 + i) 0)
          (fun i hi => by
            dsimp only [blk0L, challenge, vrSha512Challenge]
            simp only [List.getD_eq_getElem?_getD,
              List.getElem?_take_of_lt (by omega : pos0 + i < 128)]
            rw [List.getElem?_append_right (by rw [hPrefLen]; omega), hPrefLen,
                Nat.add_sub_cancel_left])]
  -- `tr_a_updGeC1` + `compress_blocks(1)`
  let rf4 := s4.mach.data.regs
  have hCal4 : rfCalleeRegs rf4 =
      { rfCalleeRegs rf2b with
        s1 := msgPtr + BitVec.ofNat 32 space, s6 := BitVec.ofNat 32 rem0 } := by
    have e1 : rf2b.X20 + rf2b.X12 = msgPtr + BitVec.ofNat 32 space := by
      change rf2b.get .s4 + rf2b.get .a2 = _
      rw [get_eq_of_rf hR2c hS4, get_eq_of_rf hR2c hA2]
    have e6 : rf2b.X22 - rf2b.X12 = BitVec.ofNat 32 rem0 := by
      change rf2b.get .s6 - rf2b.get .a2 = _
      rw [get_eq_of_rf hR2c hS6, get_eq_of_rf hR2c hA2]
      apply BitVec.eq_of_toNat_eq
      have hSp32 : space < 2 ^ 32 := by cases prehashed <;> decide
      rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt hMsgLt, Nat.mod_eq_of_lt hSp32,
          Nat.mod_eq_of_lt (by omega : rem0 < 2 ^ 32)]; omega
    rw [calleeRegs_of_forall hCal4f, hCal3, e1, e6]
  let r4 := mkCryptoRegsV2 rf4 [(.sp, .ptr 0 (spF + 8#32) (-8#32))]
  have hAg4 : r4.agrees ⟨.word (spF + 8#32) 8 (vrSha512HdrW 0 pad7), .empty, .empty, .empty,
      .empty, .empty⟩ rf4 := by
    apply mkCryptoRegsV2_agrees; intro p hp; simp only [List.mem_singleton] at hp; subst hp
    exact ⟨by simp, by dsimp only [RVal.eval]; rw [hSp4, hCal4Sp, BitVec.add_assoc]; simp, rfl⟩
  obtain ⟨cal5W, hC5W⟩ := cal16_merge_vr spF cal16W cal4'
  let frC1 := (CryptoRegionV2.word (spF + (-64#32)) 16 cal5W).asSep ⋆
    Eq (blk0L.At (spF + 40#32)) ⋆
    (CryptoRegionV2.byte (spF + 168#32) 1 (fun _ => UInt8.ofNat pos0)).asSep ⋆
    (CryptoRegionV2.byte (spF + 169#32) 7 tail7).asSep ⋆
    (CryptoRegionV2.byte msgPtr msg.length (fun i => msg.getD i 0)).asSep ⋆ frame
  have hSr8 := inSramSpan_sub_vr hSpSr (off := 8) (len := 32) (by decide)
  have hV8 : (CryptoRegionV2.word (spF + 8#32) 8 (vrSha512HdrW 0 pad7)).Valid :=
    ⟨bv32_al_off_vr hSpSr hSpAl (by decide) (by decide), Nat.le_of_lt (inSramSpan_noWrap hSr8)⟩
  let c0 : BitVec 32 := if (1#32 ||| 0#32).ult 1#32 then 1#32 else 0#32
  let c1 : BitVec 32 := if (0#32 + c0).ult 0#32 then 1#32 else 0#32
  have hc0 : c0 = 0#32 := by decide
  have hc1 : c1 = 0#32 := by decide
  obtain ⟨s5a, hB5a, hL5a, hP5a, hM5a, hLy5a, _, hA1_5a, _, hA3_5a, hA4_5a, hA5_5a, _, _, _, _,
    hSp5a, hCal5a⟩ :=
    symV2W_mk1_snap env tr_a_updGeC1a hT.2.2.2.2.1.1
      (r0 := .word (spF + 8#32) 8 (vrSha512HdrW 0 pad7))
      (r1 := .word (spF + 8#32) 8 (vrSha512HdrW 0 pad7)) (frame := frC1) 0x60012e68#32
      { rfAluSnap rf4 with
        a0 := c1, a1 := 0#32, a2 := 0#32, a3 := 0#32 + c1, a4 := 1#32, a5 := 0#32 + c0,
        sp := (spF + 8#32) + (-8#32) }
      hP4 hAg4 hV8
      (by dsimp only [frMc1] at hM4
          have hM4' : s4.mach.data.dmem =⋆
              (CryptoRegionV2.word (spF + 8#32) 8 (vrSha512HdrW 0 pad7)).asSep ⋆
              ((CryptoRegionV2.word (spF + (-64#32)) 12 cal16W).asSep ⋆
               (CryptoRegionV2.word (spF + (-16#32)) 4 cal4').asSep) ⋆
              ((CryptoRegionV2.byte (spF + 40#32) pos0 buf0).asSep ⋆
               (CryptoRegionV2.byte ((spF + 40#32) + BitVec.ofNat 32 pos0) space
                 (fun i => msg.getD i 0)).asSep) ⋆
              ((CryptoRegionV2.byte msgPtr space (fun i => msg.getD i 0)).asSep ⋆
               (CryptoRegionV2.byte (msgPtr + BitVec.ofNat 32 space) rem0
                 (fun i => msg.getD (space + i) 0)).asSep) ⋆
              (CryptoRegionV2.byte (spF + 168#32) 1 (fun _ => UInt8.ofNat pos0)).asSep ⋆
              (CryptoRegionV2.byte (spF + 169#32) 7 tail7).asSep ⋆ frame := by fperm hM4
          rw [hC5W, hBlk0Glue, ← hSpMsg1] at hM4'
          dsimp -failIfUnchanged only [frC1] at hM4' ⊢; fperm hM4')
      hSr8 hLy4 rfl
  let rf5a := s5a.mach.data.regs
  let hdr1Raw : Nat → BitVec 32 := fun i =>
    if i == 5 then rf5a.X13 else if i == 4 then rf5a.X15 else if i == 3 then rf5a.X11
    else if i == 2 then rf5a.X14 else vrSha512HdrW 0 pad7 i
  have hHdr1Eq : ∀ i < 8, hdr1Raw i = vrSha512HdrW 1 pad7 i := fun i hi => by
    dsimp only [hdr1Raw, vrSha512HdrW]
    match i with
    | 0 | 1 | 6 | 7 => rfl
    | 2 => exact hA4_5a
    | 3 => exact hA1_5a
    | 4 => change s5a.mach.data.regs.get .a5 = 0#32
           rw [hA5_5a]; change 0#32 + c0 = 0#32; rw [hc0]; rfl
    | 5 => change s5a.mach.data.regs.get .a3 = 0#32
           rw [hA3_5a]; change 0#32 + c1 = 0#32; rw [hc1]; rfl
    | _ + 8 => omega
  let r5a := mkCryptoRegsV2 rf5a [(.sp, .ptr 0 (spF + 8#32) (-8#32))]
  have hAg5a : r5a.agrees ⟨.word (spF + 8#32) 8 (vrSha512HdrW 0 pad7), .empty, .empty, .empty,
      .empty, .empty⟩ rf5a := by
    apply mkCryptoRegsV2_agrees; intro p hp; simp only [List.mem_singleton] at hp; subst hp
    exact ⟨by simp, by dsimp only [RVal.eval]; exact hSp5a, rfl⟩
  obtain ⟨s5, hB5b, hL5b, hP5, hM5, hLy5, hA0_5, hA1_5, hA2_5, _, _, _, _, _, _, hRa5, hSp5,
    hCal5b⟩ :=
    symV2W_mk1_snap env tr_a_updGeC1b hT.2.2.2.2.1.2
      (r0 := .word (spF + 8#32) 8 (vrSha512HdrW 0 pad7))
      (r1 := .word (spF + 8#32) 8 hdr1Raw) (frame := frC1) PC_COMBOHASH_SHA512_COMPRESS_BLOCKS
      { rfAluSnap rf5a with
        a0 := HW_COMBOHASH_BASE, a1 := 0#32 + rf5a.X21, a2 := 1#32,
        ra := 0x60012e7e#32, sp := (spF + 8#32) + (-8#32) }
      hP5a hAg5a hV8 hM5a hSr8 hLy5a rfl
  have hB5 := hB5a.trans hB5b
  have hL5 : s5.mmioLog = s4.mmioLog := hL5b.trans hL5a
  have hCal5 : rfCalleeRegs s5.mach.data.regs = rfCalleeRegs rf4 := hCal5b.trans hCal5a
  rw [wordRegionV2_congr (spF + 8#32) 8 hdr1Raw (vrSha512HdrW 1 pad7) hHdr1Eq] at hM5
  let frCC1 := (CryptoRegionV2.word (spF + 8#32) 8 (vrSha512HdrW 1 pad7)).asSep ⋆
    (CryptoRegionV2.byte (spF + 168#32) 1 (fun _ => UInt8.ofNat pos0)).asSep ⋆
    (CryptoRegionV2.byte (spF + 169#32) 7 tail7).asSep ⋆
    (CryptoRegionV2.byte msgPtr msg.length (fun i => msg.getD i 0)).asSep ⋆ frame
  obtain ⟨k6, s6, cal6W, pfx1, hB6, hL6, hOrd1, hRds1, hNoO1, hP6, hSp6, hCal6f, hLy6, hM6⟩ :=
    cc.run s5 frCC1 (spF + (-64#32)) (spF + 40#32) 0x60012e7e#32 1 cal5W blk0L hLy5 hLive hP5
      (by rw [hSp5, BitVec.add_assoc spF 8#32 (-8#32), BitVec.add_assoc spF (-64#32) 64#32]; simp)
      hA0_5 (by rw [hA1_5]; change 0#32 + rf5a.get .s5 = _; rw [BitVec.zero_add]
                exact (calS5' hCal5a).trans ((calS5' hCal4).trans (get_eq_of_rf hR2c hS5)))
      hA2_5 hRa5 (by decide) (by decide) hCalAl hCalSr
      (bv32_al_off_vr hSpSr hSpAl (by decide) (by decide))
      (by rw [bv32_add_ofNat_toNat_vr (k := 40) (by omega)]; omega) hBlk0Len
      (by dsimp -failIfUnchanged only [frC1, frCC1] at hM5 ⊢; fperm hM5)
  -- `tr_a_updGe2` + `BEQ a2, x0, +56`
  let rf6 := s6.mach.data.regs
  have hCal6 : rfCalleeRegs rf6 = rfCalleeRegs rf4 := (calleeRegs_of_forall hCal6f).trans hCal5
  obtain ⟨s7, hB7, hL7, hP7, hD7, hLy7, _, _, hA2_7, _, _, _, _, _, _, _, hSp7, hCal7⟩ :=
    symV2W_alu_snap env tr_a_updGe2 hT.2.2.2.2.2.1 rfl 0x60012e8e#32
      { rfAluSnap rf6 with
        a2 := rf6.X22 >>> 7,
        cal := { rfCalleeRegs rf6 with
          s0 := rf6.X22 &&& 127#32, s1 := (rf6.X22 &&& (-128#32)) + (0#32 + rf6.X9),
          s4 := 0#32 + rf6.X9 } } hP6 hLy6 rfl
  have hA2_7' : s7.mach.data.regs.get .a2 = BitVec.ofNat 32 remBlocks := by
    rw [hA2_7]; change rf6.get .s6 >>> 7 = _
    rw [(calS6' hCal6).trans (calS6' hCal4)]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : rem0 < 2 ^ 32), Nat.shiftRight_eq_div_pow,
        Nat.mod_eq_of_lt (by omega : remBlocks < 2 ^ 32)]
  have hS0_7 : s7.mach.data.regs.get .s0 = BitVec.ofNat 32 rem := by
    rw [calS0' hCal7]; change rf6.get .s6 &&& 127#32 = _
    rw [(calS6' hCal6).trans (calS6' hCal4)]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : rem0 < 2 ^ 32),
        show (127 : Nat) % 2 ^ 32 = 2 ^ 7 - 1 from rfl,
        Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (by omega : rem < 2 ^ 32)]
  have hS4_7 : s7.mach.data.regs.get .s4 = msgPtr + BitVec.ofNat 32 space := by
    rw [calS4' hCal7]; change 0#32 + rf6.get .s1 = _
    rw [BitVec.zero_add]; exact (calS1' hCal6).trans (calS1' hCal4)
  have hS1_7 : s7.mach.data.regs.get .s1 =
      (msgPtr + BitVec.ofNat 32 space) + BitVec.ofNat 32 (128 * remBlocks) := by
    rw [calS1' hCal7]; change (rf6.get .s6 &&& (-128#32)) + (0#32 + rf6.get .s1) = _
    rw [BitVec.zero_add, BitVec.add_comm, (calS1' hCal6).trans (calS1' hCal4),
        (calS6' hCal6).trans (calS6' hCal4), bv32_and_neg128_eq (by omega)]
  obtain ⟨s8, hS8, hL8, hP8, hR8, hD8⟩ :=
    boot0Step_beq env hP7 hT.2.2.2.2.2.2.2.2.2.2.2 (by decide)
  have hSp8 : s8.mach.data.regs.get .sp = spF :=
    get_eq_of_rf hR8 (hSp7.trans (hSp6.trans hCal16Sp))
  have hP8' : s8.mach.pc = pc64 (if remBlocks = 0 then 0x60012ec6#32 else 0x60012e90#32) := by
    by_cases hRb0 : remBlocks = 0
    · have hBr : (s7.mach.data.regs.get .a2 == s7.mach.data.regs.get .x0) = true := by
        rw [hA2_7', hRb0]; rfl
      simp only [hBr, hRb0, ↓reduceIte] at hP8 ⊢; exact hP8.trans (by decide)
    · have hBr : (s7.mach.data.regs.get .a2 == s7.mach.data.regs.get .x0) = false := by
        rw [hA2_7']; apply beq_false_of_ne; intro heq
        have hN := congrArg BitVec.toNat heq
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : remBlocks < 2 ^ 32)] at hN
        exact hRb0 hN
      simp only [hBr, hRb0, Bool.false_eq_true, ↓reduceIte] at hP8 ⊢; exact hP8.trans (by decide)
  obtain ⟨kM, sM, calM, pfxM, hBM, hLM, hOrdM, hRdsM, hNoOM, hPM, hSpM, hS0M, hS1M, hS2M, hS3M,
    hS5M, hS7M, hLyM, hMM⟩ :=
    vr_seg_a2_rem_blocks env cc (frame := frame) (pad7 := pad7) (cal6W := cal6W) (tail7 := tail7)
      (R := R) (pk := pk) (msg := msg) (blk0L := blk0L) (hD8 ▸ hD7 ▸ hLy6) hLive hRLen hPkLen
      hMsgLt hMsgNW hGe hRemAl hP8' hSp8 (get_eq_of_rf hR8 hA2_7') (get_eq_of_rf hR8 hS0_7)
      (get_eq_of_rf hR8 hS1_7)
      (get_eq_of_rf hR8 ((calS2' hCal7).trans ((calS2' hCal6).trans ((calS2' hCal4).trans
        (get_eq_of_rf hR2c hS2)))))
      (get_eq_of_rf hR8 ((calS3' hCal7).trans ((calS3' hCal6).trans ((calS3' hCal4).trans
        (get_eq_of_rf hR2c hS3)))))
      (get_eq_of_rf hR8 hS4_7)
      (get_eq_of_rf hR8 ((calS5' hCal7).trans ((calS5' hCal6).trans ((calS5' hCal4).trans
        (get_eq_of_rf hR2c hS5)))))
      (get_eq_of_rf hR8 ((calS7' hCal7).trans ((calS7' hCal6).trans ((calS7' hCal4).trans
        (get_eq_of_rf hR2c hS7)))))
      hSpAl hSpSr hCalAl hCalSr
      (by rw [hD8, hD7]; dsimp -failIfUnchanged only [frCC1] at hM6 ⊢; fperm hM6)
  -- Tail copy (`tr_a_updTail` + `memcpy(spF + 40, s1, rem)`) → `0x6001_2ed4`
  let rfM := sM.mach.data.regs
  obtain ⟨sT0, hBT0, hLT0, hPT0, hDT0, hLyT0, hA0T, hA1T, hA2T, _, _, _, _, _, _, hRaT, hSpT,
    hCalT⟩ :=
    symV2W_alu_snap env tr_a_updTail hT.2.2.2.2.2.2.2.1 rfl PC_MEMCPY
      { rfAluSnap rfM with
        a0 := 0#32 + rfM.X21, a1 := 0#32 + rfM.X9, a2 := 0#32 + rfM.X8, ra := 0x60012ed4#32 }
      hPM hLyM rfl
  have hRemLt128 : rem < 128 := Nat.mod_lt _ (by decide)
  have hSpBlk0 : Eq (blk0L.At (spF + 40#32)) =
      (CryptoRegionV2.byte (spF + 40#32) rem (fun i => blk0L.getD i 0)).asSep ⋆
      (CryptoRegionV2.byte ((spF + 40#32) + BitVec.ofNat 32 rem) (128 - rem)
        (fun i => blk0L.getD (rem + i) 0)).asSep := by
    have h := byteRegionV2_split_at (spF + 40#32) rem (128 - rem) (fun i => blk0L.getD i 0)
      (by omega)
    rw [show rem + (128 - rem) = 128 by omega] at h
    conv => lhs; rw [← list_eq_range_map_getD blk0L, ← byteRegionV2_eq_at_list, hBlk0Len, h]
  have hSpMsgTail : (CryptoRegionV2.byte msgPtr msg.length (fun i => msg.getD i 0)).asSep =
      (CryptoRegionV2.byte msgPtr (space + 128 * remBlocks) (fun i => msg.getD i 0)).asSep ⋆
      (CryptoRegionV2.byte
        ((msgPtr + BitVec.ofNat 32 space) + BitVec.ofNat 32 (128 * remBlocks)) rem
        (fun i => msg.getD (space + 128 * remBlocks + i) 0)).asSep := by
    have h := byteRegionV2_split_at msgPtr (space + 128 * remBlocks) rem
      (fun i => msg.getD i 0) (by omega)
    rw [show space + 128 * remBlocks + rem = msg.length by omega, BitVec.ofNat_add,
        ← BitVec.add_assoc] at h
    exact h
  let frMcT := (CryptoRegionV2.word (spF + (-64#32)) 12 calM).asSep ⋆
    (CryptoRegionV2.byte ((spF + 40#32) + BitVec.ofNat 32 rem) (128 - rem)
      (fun i => blk0L.getD (rem + i) 0)).asSep ⋆
    (CryptoRegionV2.byte msgPtr (space + 128 * remBlocks) (fun i => msg.getD i 0)).asSep ⋆
    (CryptoRegionV2.word (spF + 8#32) 8 (vrSha512HdrW blocks pad7)).asSep ⋆
    (CryptoRegionV2.byte (spF + 168#32) 1 (fun _ => UInt8.ofNat pos0)).asSep ⋆
    (CryptoRegionV2.byte (spF + 169#32) 7 tail7).asSep ⋆ frame
  obtain ⟨kT, sT, cal4T, hBT, hLT, hPT, hSpT', hCalTf, hLyT, hMT⟩ :=
    bao1xBoot0_memcpy_any env sT0 frMcT (spF + (-16#32)) (spF + 40#32)
      ((msgPtr + BitVec.ofNat 32 space) + BitVec.ofNat 32 (128 * remBlocks)) 0x60012ed4#32 rem
      (fun i => calM (12 + i)) (fun i => blk0L.getD i 0)
      (fun i => msg.getD (space + 128 * remBlocks + i) 0) hLyT0 hPT0
      (by rw [hSpT.trans hSpM, hCal4Sp])
      (by rw [hA0T]; change 0#32 + rfM.get .s5 = _; rw [BitVec.zero_add]; exact hS5M)
      (by rw [hA1T]; change 0#32 + rfM.get .s1 = _; rw [BitVec.zero_add]; exact hS1M)
      (by rw [hA2T]; change 0#32 + rfM.get .s0 = _; rw [BitVec.zero_add]; exact hS0M)
      hRaT (by decide) hCal4Al hCal4Sr
      (inSramSpan_sub_vr hSpSr (off := 40) (len := rem) (by omega))
      (by have hS : space + 128 * remBlocks + rem = msg.length := by omega
          have h1 : (msgPtr + BitVec.ofNat 32 space).toNat = msgPtr.toNat + space :=
            bv32_add_ofNat_toNat_vr (by omega)
          rw [bv32_add_ofNat_toNat_vr (by rw [h1]; omega), h1]; omega)
      (by rw [hDT0]; rw [cal16_split_vr spF calM, hSpBlk0, hSpMsgTail] at hMM
          dsimp -failIfUnchanged only [frMcT] at hMM ⊢; fperm hMM)
  let bufF : Nat → UInt8 := fun i =>
    if i < rem then msg.getD (space + 128 * remBlocks + i) 0 else blk0L.getD i 0
  have hGlueF : (CryptoRegionV2.byte (spF + 40#32) rem
        (fun i => msg.getD (space + 128 * remBlocks + i) 0)).asSep ⋆
      (CryptoRegionV2.byte ((spF + 40#32) + BitVec.ofNat 32 rem) (128 - rem)
        (fun i => blk0L.getD (rem + i) 0)).asSep =
      (CryptoRegionV2.byte (spF + 40#32) 128 bufF).asSep := by
    have h := byteRegionV2_split_at (spF + 40#32) rem (128 - rem) bufF (by omega)
    rw [show rem + (128 - rem) = 128 by omega] at h
    rw [h,
        byteRegionV2_congr _ rem _ bufF (fun i hi => by dsimp only [bufF]; simp [hi]),
        byteRegionV2_congr _ (128 - rem) _ (fun i => bufF (rem + i))
          (fun i _ => by dsimp only [bufF]; simp [show ¬(rem + i < rem) by omega])]
  obtain ⟨calJ, hCJ⟩ := cal16_merge_vr spF calM cal4T
  have hCalT' := (calleeRegs_of_forall hCalTf).trans hCalT
  have hOrdAll : HasOrderedMmio (pfxM ++ pfx1) (vrSha512UpdWrites prehashed R pk msg) := by
    have hU : vrSha512UpdWrites prehashed R pk msg = vrCombohashPrefixWrites blk0L ++
        (if remBlocks = 0 then []
         else vrCombohashPrefixWrites ((challenge.drop 128).take (128 * remBlocks))) := by
      unfold vrSha512UpdWrites
      simp only [show ¬(msg.length < (if prehashed then 30 else 64)) by omega, ↓reduceIte]; rfl
    rw [hU]; exact hasOrderedMmio_join_vr hOrd1 hOrdM
  refine ⟨_, sT, calJ, bufF, pfxM ++ pfx1,
    (((((((boot0Steps_one hS2c).trans hB3).trans hB4).trans hB5).trans hB6).trans hB7).trans
      (boot0Steps_one hS8)).trans (hBM.trans (hBT0.trans hBT)),
    by rw [hLT, hLT0, hLM, hL8, hL7, hL6, hL5, hL4, hL3, hL2c, List.append_assoc],
    hOrdAll, fun a v w hm => (List.mem_append.mp hm).elim (hRdsM a v w) (hRds1 a v w),
    fun hm => (List.mem_append.mp hm).elim hNoOM hNoO1,
    hPT, hSpT'.trans hCal4Sp, by rw [(calS0' hCalT').trans hS0M, hPosGe],
    (calS2' hCalT').trans hS2M, (calS3' hCalT').trans hS3M, (calS7' hCalT').trans hS7M, hLyT,
    fun i hi => by
      have hiR : i < rem := by omega
      dsimp only [bufF, tailL, challenge, vrSha512Challenge]
      simp only [hiR, ↓reduceIte, List.getD_eq_getElem?_getD, List.getElem?_drop]
      rw [List.getElem?_append_right (by rw [hPrefLen]; omega), hPrefLen,
          show 128 * blocks + i - pos0 = space + 128 * remBlocks + i by omega],
    ?_⟩
  dsimp only [frMcT] at hMT
  have hMT2 : sT.mach.data.dmem =⋆
      ((CryptoRegionV2.word (spF + (-64#32)) 12 calM).asSep ⋆
       (CryptoRegionV2.word (spF + (-16#32)) 4 cal4T).asSep) ⋆
      (CryptoRegionV2.word (spF + 8#32) 8 (vrSha512HdrW blocks pad7)).asSep ⋆
      ((CryptoRegionV2.byte (spF + 40#32) rem
         (fun i => msg.getD (space + 128 * remBlocks + i) 0)).asSep ⋆
       (CryptoRegionV2.byte ((spF + 40#32) + BitVec.ofNat 32 rem) (128 - rem)
         (fun i => blk0L.getD (rem + i) 0)).asSep) ⋆
      (CryptoRegionV2.byte (spF + 168#32) 1 (fun _ => UInt8.ofNat pos0)).asSep ⋆
      (CryptoRegionV2.byte (spF + 169#32) 7 tail7).asSep ⋆
      ((CryptoRegionV2.byte msgPtr (space + 128 * remBlocks)
         (fun i => msg.getD i 0)).asSep ⋆
       (CryptoRegionV2.byte
         ((msgPtr + BitVec.ofNat 32 space) + BitVec.ofNat 32 (128 * remBlocks)) rem
         (fun i => msg.getD (space + 128 * remBlocks + i) 0)).asSep) ⋆ frame := by fperm hMT
  rw [hCJ, hGlueF, ← hSpMsgTail] at hMT2; exact hMT2

/-! ## 3. Segment A2 Full (`0x6001_2e06..0x6001_2eee`): Streaming `Sha512::update(msg)` -/

/-- **Segment A2 (`0x6001_2e06..0x6001_2eee`, 78 insns + `memcpy` + `0/1/2× compress_blocks`):**
Streams `msg` through the working `Sha512` state at `spF + 8..176`, emits exact ordered M0
`COMBOHASH` writes `vrSha512UpdWrites prehashed R pk msg`, and copies the updated state back to
`spF + 2416..2584`. -/
theorem vr_seg_a2_update (env : MmioEnv 32) (cc : Sha512CompressBlocksContract env)
    {st : MmioState 32} {frame : Mem 32 → Prop}
    {spF pOut msgPtr : BitVec 32} {prehashed : Bool}
    {cal16W : Nat → BitVec 32} {pad7 : BitVec 32} {tail7 : Nat → UInt8}
    {R pk msg : List UInt8}
    (hLay : Bao1xMmioMemLayout st.mach.data.dmem) (hLive : vrCombohashDoneLiveness env)
    (hRLen : R.length = 32) (hPkLen : pk.length = 32)
    (hMsgLt : msg.length < 2 ^ 32) (hMsgNW : msgPtr.toNat + msg.length < 2 ^ 32)
    (hRemAl : 128 ≤ msg.length - (if prehashed then 30 else 64) →
      (msgPtr + BitVec.ofNat 32 (if prehashed then 30 else 64)).toNat % 4 = 0)
    (hPc : st.mach.pc = pc64 0x60012e06#32)
    (hSp : st.mach.data.regs.get .sp = spF)
    (hS2 : st.mach.data.regs.get .s2 = pOut) (hS3 : st.mach.data.regs.get .s3 = spF + 2448#32)
    (hS4 : st.mach.data.regs.get .s4 = msgPtr)
    (hS6 : st.mach.data.regs.get .s6 = BitVec.ofNat 32 msg.length)
    (hS7 : st.mach.data.regs.get .s7 = spF + 2416#32)
    (hSpAl : spF.toNat % 4 = 0) (hSpSr : InSramSpan spF 4192)
    (hCalAl : (spF + (-64#32)).toNat % 4 = 0) (hCalSr : InSramSpan (spF + (-64#32)) 64)
    (hMem : let pos0 := if prehashed then 98 else 64
      let prefL := vrSha512Prefix prehashed R pk
      let buf0 : Nat → UInt8 := fun i => if i < pos0 then prefL.getD i 0 else 0
      st.mach.data.dmem =⋆
        (CryptoRegionV2.word (spF + (-64#32)) 16 cal16W).asSep ⋆
        vrSha512StateSep (spF + 8#32) 0 pad7 buf0 pos0 tail7 ⋆
        vrSha512StateSep (spF + 2416#32) 0 pad7 buf0 pos0 tail7 ⋆
        (CryptoRegionV2.byte msgPtr msg.length (fun i => msg.getD i 0)).asSep ⋆ frame) :
    let challenge := vrSha512Challenge prehashed R pk msg
    let blocks := challenge.length / 128
    let posF := challenge.length % 128
    let tailL := challenge.drop (128 * blocks)
    ∃ (k : Nat) (s1 : MmioState 32) (cal16W' : Nat → BitVec 32)
      (bufF : Nat → UInt8) (pfx : List (MmioEvent 32)),
      Boot0Steps env k st s1 ∧ s1.mmioLog = pfx ++ st.mmioLog ∧
      HasOrderedMmio pfx (vrSha512UpdWrites prehashed R pk msg) ∧
      (∀ a v w, MmioEvent.read a v w ∈ pfx → a = 0x4002_b00c#32) ∧
      MmioEvent.write (HW_COMBOHASH_BASE + 0x14#32) 4#32 32 ∉ pfx ∧
      s1.mach.pc = pc64 0x60012eee#32 ∧ s1.mach.data.regs.get .sp = spF ∧
      s1.mach.data.regs.get .s2 = pOut ∧ s1.mach.data.regs.get .s3 = spF + 2448#32 ∧
      s1.mach.data.regs.get .s7 = spF + 2416#32 ∧
      Bao1xMmioMemLayout s1.mach.data.dmem ∧
      (∀ i < posF, bufF i = tailL.getD i 0) ∧
      (s1.mach.data.dmem =⋆
        (CryptoRegionV2.word (spF + (-64#32)) 16 cal16W').asSep ⋆
        vrSha512StateSep (spF + 8#32) blocks pad7 bufF posF tail7 ⋆
        vrSha512StateSep (spF + 2416#32) blocks pad7 bufF posF tail7 ⋆
        (CryptoRegionV2.byte msgPtr msg.length (fun i => msg.getD i 0)).asSep ⋆ frame) := by
  intro challenge blocks posF tailL
  have hT := chk_a2; have hSpNW := inSramSpan_noWrap hSpSr
  let pos0 : Nat := if prehashed then 98 else 64
  let space : Nat := if prehashed then 30 else 64
  let prefL := vrSha512Prefix prehashed R pk
  let buf0 : Nat → UInt8 := fun i => if i < pos0 then prefL.getD i 0 else 0
  have hPrefLen : prefL.length = pos0 := vrSha512Prefix_len prehashed R pk hRLen hPkLen
  have hChLen : challenge.length = pos0 + msg.length :=
    vrSha512Challenge_len prehashed R pk msg hRLen hPkLen
  have hCal4Off : (spF + (-64#32)) + 48#32 = spF + (-16#32) := by rw [BitVec.add_assoc]; rfl
  have hCal4Sp : (spF + (-16#32)) + 16#32 = spF := by rw [BitVec.add_assoc]; simp
  have hCal4Al : (spF + (-16#32)).toNat % 4 = 0 := by
    rw [← hCal4Off]; exact bv32_al_off_vr hCalSr hCalAl (by decide) (by decide)
  have hCal4Sr : InSramSpan (spF + (-16#32)) 16 := by
    rw [← hCal4Off]; exact inSramSpan_sub_vr hCalSr (off := 48) (len := 16) (by decide)
  have hSha8Unf : ∀ (b : Nat) (bf : Nat → UInt8) (p : Nat),
      vrSha512StateSep (spF + 8#32) b pad7 bf p tail7 =
      (CryptoRegionV2.word (spF + 8#32) 8 (vrSha512HdrW b pad7)).asSep ⋆
      (CryptoRegionV2.byte (spF + 40#32) 128 bf).asSep ⋆
      (CryptoRegionV2.byte (spF + 168#32) 1 (fun _ => UInt8.ofNat p)).asSep ⋆
      (CryptoRegionV2.byte (spF + 169#32) 7 tail7).asSep := fun b bf p => by
    unfold vrSha512StateSep
    rw [BitVec.add_assoc spF 8#32 32#32, BitVec.add_assoc spF 8#32 160#32,
        BitVec.add_assoc spF 8#32 161#32]; rfl
  -- Step 1: `tr_a_upd0` + `BGEU s6, a2`
  let rf0 := st.mach.data.regs
  let r0 := mkCryptoRegsV2 rf0 [(.sp, .ptr 0 (spF + 168#32) (-168#32))]
  have hAg0 : r0.agrees ⟨.byte (spF + 168#32) 1 (fun _ => UInt8.ofNat pos0), .empty, .empty,
      .empty, .empty, .empty⟩ rf0 := by
    apply mkCryptoRegsV2_agrees; intro p hp; simp only [List.mem_singleton] at hp; subst hp
    exact ⟨by simp, by dsimp only [RVal.eval]; rw [hSp, BitVec.add_assoc]; simp, rfl⟩
  let frU0 := (CryptoRegionV2.word (spF + (-64#32)) 16 cal16W).asSep ⋆
    (CryptoRegionV2.word (spF + 8#32) 8 (vrSha512HdrW 0 pad7)).asSep ⋆
    (CryptoRegionV2.byte (spF + 40#32) 128 buf0).asSep ⋆
    (CryptoRegionV2.byte (spF + 169#32) 7 tail7).asSep ⋆
    vrSha512StateSep (spF + 2416#32) 0 pad7 buf0 pos0 tail7 ⋆
    (CryptoRegionV2.byte msgPtr msg.length (fun i => msg.getD i 0)).asSep ⋆ frame
  have hSr168 := inSramSpan_sub_vr hSpSr (off := 168) (len := 1) (by decide)
  obtain ⟨s1, hB1, hL1, hP1, hM1, hLy1, _, _, hA2_1, _, _, _, _, _, _, _, hSp1, hCal1⟩ :=
    symV2W_mk1_snap env tr_a_upd0 hT.1
      (r0 := .byte (spF + 168#32) 1 (fun _ => UInt8.ofNat pos0))
      (r1 := .byte (spF + 168#32) 1 (fun _ => UInt8.ofNat pos0)) (frame := frU0)
      0x60012e14#32
      { rfAluSnap rf0 with
        a2 := 128#32 - (UInt8.ofNat pos0).toBitVec.zeroExtend 32,
        sp := (spF + 168#32) + (-168#32),
        cal := { rfCalleeRegs rf0 with
          s0 := (UInt8.ofNat pos0).toBitVec.zeroExtend 32,
          s5 := (spF + 168#32) + (-128#32) } }
      hPc hAg0 (Nat.le_of_lt (inSramSpan_noWrap hSr168))
      (by dsimp only at hMem; rw [hSha8Unf] at hMem
          dsimp -failIfUnchanged only [frU0] at hMem ⊢; fperm hMem)
      hSr168 hLay rfl
  have hPosSpace : pos0 + space = 128 := by cases prehashed <;> decide
  have hPos0Zext : (UInt8.ofNat pos0).toBitVec.zeroExtend 32 = BitVec.ofNat 32 pos0 := by
    cases prehashed <;> decide
  have hA2_1' : s1.mach.data.regs.get .a2 = BitVec.ofNat 32 space := by
    rw [hA2_1]; change 128#32 - (UInt8.ofNat pos0).toBitVec.zeroExtend 32 = _
    rw [hPos0Zext]; dsimp only [pos0, space]; cases prehashed <;> rfl
  have hSp1' : s1.mach.data.regs.get .sp = spF := by rw [hSp1, BitVec.add_assoc]; simp
  have hS0_1 : s1.mach.data.regs.get .s0 = BitVec.ofNat 32 pos0 := by
    rw [calS0' hCal1]; exact hPos0Zext
  have hS5_1 : s1.mach.data.regs.get .s5 = spF + 40#32 := by
    rw [calS5' hCal1]; change (spF + 168#32) + (-128#32) = _
    rw [BitVec.add_assoc spF, show (168#32 : BitVec 32) + (-128#32) = 40#32 by decide]
  have hS2_1 : s1.mach.data.regs.get .s2 = pOut := (calS2' hCal1).trans hS2
  have hS3_1 : s1.mach.data.regs.get .s3 = spF + 2448#32 := (calS3' hCal1).trans hS3
  have hS4_1 : s1.mach.data.regs.get .s4 = msgPtr := (calS4' hCal1).trans hS4
  have hS6_1 : s1.mach.data.regs.get .s6 = BitVec.ofNat 32 msg.length := (calS6' hCal1).trans hS6
  have hS7_1 : s1.mach.data.regs.get .s7 = spF + 2416#32 := (calS7' hCal1).trans hS7
  obtain ⟨s2, hS2b, hL2, hP2, hR2, hD2⟩ := boot0Step_bgeu env hP1 hT.2.2.2.2.2.2.2.2.2.1 (by decide)
  have hSpLt32 : space < 2 ^ 32 := by cases prehashed <;> decide
  have hUltSp : (s1.mach.data.regs.get .s6).ult (s1.mach.data.regs.get .a2) =
      decide (msg.length < space) := by
    rw [hS6_1, hA2_1', BitVec.ult_eq_decide, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt hMsgLt, Nat.mod_eq_of_lt hSpLt32]
  -- Branch to `0x6001_2ed4`
  have hAtJoin : ∃ kJ sJ calJ bufJ pfxJ, Boot0Steps env kJ s2 sJ ∧
      sJ.mmioLog = pfxJ ++ st.mmioLog ∧
      HasOrderedMmio pfxJ (vrSha512UpdWrites prehashed R pk msg) ∧
      (∀ a v w, MmioEvent.read a v w ∈ pfxJ → a = 0x4002_b00c#32) ∧
      MmioEvent.write (HW_COMBOHASH_BASE + 0x14#32) 4#32 32 ∉ pfxJ ∧
      sJ.mach.pc = pc64 0x60012ed4#32 ∧ sJ.mach.data.regs.get .sp = spF ∧
      sJ.mach.data.regs.get .s0 = BitVec.ofNat 32 posF ∧
      sJ.mach.data.regs.get .s2 = pOut ∧ sJ.mach.data.regs.get .s3 = spF + 2448#32 ∧
      sJ.mach.data.regs.get .s7 = spF + 2416#32 ∧ Bao1xMmioMemLayout sJ.mach.data.dmem ∧
      (∀ i < posF, bufJ i = tailL.getD i 0) ∧
      (sJ.mach.data.dmem =⋆
        (CryptoRegionV2.word (spF + (-64#32)) 16 calJ).asSep ⋆
        (CryptoRegionV2.word (spF + 8#32) 8 (vrSha512HdrW blocks pad7)).asSep ⋆
        (CryptoRegionV2.byte (spF + 40#32) 128 bufJ).asSep ⋆
        (CryptoRegionV2.byte (spF + 168#32) 1 (fun _ => UInt8.ofNat pos0)).asSep ⋆
        (CryptoRegionV2.byte (spF + 169#32) 7 tail7).asSep ⋆
        vrSha512StateSep (spF + 2416#32) 0 pad7 buf0 pos0 tail7 ⋆
        (CryptoRegionV2.byte msgPtr msg.length (fun i => msg.getD i 0)).asSep ⋆ frame) := by
    by_cases hLt : msg.length < space
    · have hBlk0 : blocks = 0 := by dsimp only [blocks]; rw [hChLen]; omega
      have hPosFEq : posF = pos0 + msg.length := by dsimp only [posF]; rw [hChLen]; omega
      have hUpdNil : vrSha512UpdWrites prehashed R pk msg = [] := by
        unfold vrSha512UpdWrites; simp [show msg.length < (if prehashed then 30 else 64) from hLt]
      simp only [hUltSp, decide_eq_true hLt, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hP2
      let rf2 := s2.mach.data.regs
      obtain ⟨s3, hB3, hL3, hP3, hD3, hLy3, hA0_3, hA1_3, hA2_3, _, _, _, _, _, _, hRa3, hSp3,
        hCal3⟩ :=
        symV2W_alu_snap env tr_a_updLt hT.2.1 rfl PC_MEMCPY
          { rfAluSnap rf2 with
            a0 := rf2.X21 + rf2.X8, a1 := 0#32 + rf2.X20, a2 := 0#32 + rf2.X22,
            ra := 0x60012e28#32 } hP2 (hD2 ▸ hLy1) rfl
      have hSpB : (CryptoRegionV2.byte (spF + 40#32) 128 buf0).asSep =
          (CryptoRegionV2.byte (spF + 40#32) pos0 buf0).asSep ⋆
          (CryptoRegionV2.byte ((spF + 40#32) + BitVec.ofNat 32 pos0) msg.length
            (fun i => buf0 (pos0 + i))).asSep ⋆
          (CryptoRegionV2.byte ((spF + 40#32) + BitVec.ofNat 32 (pos0 + msg.length))
            (128 - (pos0 + msg.length)) (fun i => buf0 (pos0 + msg.length + i))).asSep := by
        have h1 := byteRegionV2_split_at (spF + 40#32) pos0 (128 - pos0) buf0 (by omega)
        rw [show pos0 + (128 - pos0) = 128 by omega] at h1
        have h2 := byteRegionV2_split_at ((spF + 40#32) + BitVec.ofNat 32 pos0) msg.length
          (128 - (pos0 + msg.length)) (fun i => buf0 (pos0 + i)) (by omega)
        rw [show msg.length + (128 - (pos0 + msg.length)) = 128 - pos0 by omega,
            BitVec.add_assoc (spF + 40#32) (BitVec.ofNat 32 pos0) (BitVec.ofNat 32 msg.length),
            ← BitVec.ofNat_add] at h2
        rw [h1, h2,
            byteRegionV2_congr _ (128 - (pos0 + msg.length))
              (fun i => buf0 (pos0 + (msg.length + i))) (fun i => buf0 (pos0 + msg.length + i))
              (fun _ _ => congrArg buf0 (by omega))]
        sep_perm
      let frMc := (CryptoRegionV2.word (spF + (-64#32)) 12 cal16W).asSep ⋆
        (CryptoRegionV2.byte (spF + 40#32) pos0 buf0).asSep ⋆
        (CryptoRegionV2.byte ((spF + 40#32) + BitVec.ofNat 32 (pos0 + msg.length))
          (128 - (pos0 + msg.length)) (fun i => buf0 (pos0 + msg.length + i))).asSep ⋆
        (CryptoRegionV2.word (spF + 8#32) 8 (vrSha512HdrW 0 pad7)).asSep ⋆
        (CryptoRegionV2.byte (spF + 168#32) 1 (fun _ => UInt8.ofNat pos0)).asSep ⋆
        (CryptoRegionV2.byte (spF + 169#32) 7 tail7).asSep ⋆
        vrSha512StateSep (spF + 2416#32) 0 pad7 buf0 pos0 tail7 ⋆ frame
      obtain ⟨k4, s4, cal4', hB4, hL4, hP4, hSp4, hCal4f, hLy4, hM4⟩ :=
        bao1xBoot0_memcpy_any env s3 frMc (spF + (-16#32))
          ((spF + 40#32) + BitVec.ofNat 32 pos0) msgPtr 0x60012e28#32 msg.length
          (fun i => cal16W (12 + i)) (fun i => buf0 (pos0 + i)) (fun i => msg.getD i 0) hLy3 hP3
          (by rw [hSp3.trans (get_eq_of_rf hR2 hSp1'), hCal4Sp])
          (by rw [hA0_3]; change rf2.get .s5 + rf2.get .s0 = _
              rw [get_eq_of_rf hR2 hS5_1, get_eq_of_rf hR2 hS0_1])
          (by rw [hA1_3]; change 0#32 + rf2.get .s4 = _
              rw [BitVec.zero_add]; exact get_eq_of_rf hR2 hS4_1)
          (by rw [hA2_3]; change 0#32 + rf2.get .s6 = _
              rw [BitVec.zero_add]; exact get_eq_of_rf hR2 hS6_1)
          hRa3 (by decide) hCal4Al hCal4Sr
          (by rw [BitVec.add_assoc, show (40#32 : BitVec 32) = BitVec.ofNat 32 40 from rfl,
                  ← BitVec.ofNat_add]
              exact inSramSpan_sub_vr hSpSr (by omega))
          hMsgNW
          (by rw [hD3, hD2]; dsimp only [frU0] at hM1; rw [cal16_split_vr spF cal16W, hSpB] at hM1
              dsimp -failIfUnchanged only [frMc] at hM1 ⊢; fperm hM1)
      let rf4 := s4.mach.data.regs
      have hCal4 : rfCalleeRegs rf4 = rfCalleeRegs rf2 := (calleeRegs_of_forall hCal4f).trans hCal3
      obtain ⟨s5, hB5, hL5, hP5, hD5, hLy5, _, _, _, _, _, _, _, _, _, _, hSp5, hCal5⟩ :=
        symV2W_alu_snap env tr_a_updLtEnd hT.2.2.1 rfl 0x60012ed4#32
          { rfAluSnap rf4 with cal := { rfCalleeRegs rf4 with s0 := rf4.X8 + rf4.X22 } }
          hP4 hLy4 rfl
      let bufF : Nat → UInt8 := fun i =>
        if i < pos0 then buf0 i else if i < pos0 + msg.length then msg.getD (i - pos0) 0 else 0
      have hGlueB : (CryptoRegionV2.byte (spF + 40#32) pos0 buf0).asSep ⋆
          (CryptoRegionV2.byte ((spF + 40#32) + BitVec.ofNat 32 pos0) msg.length
            (fun i => msg.getD i 0)).asSep ⋆
          (CryptoRegionV2.byte ((spF + 40#32) + BitVec.ofNat 32 (pos0 + msg.length))
            (128 - (pos0 + msg.length)) (fun i => buf0 (pos0 + msg.length + i))).asSep =
          (CryptoRegionV2.byte (spF + 40#32) 128 bufF).asSep := by
        have h1 := byteRegionV2_split_at (spF + 40#32) pos0 (128 - pos0) bufF (by omega)
        rw [show pos0 + (128 - pos0) = 128 by omega] at h1
        have h2 := byteRegionV2_split_at ((spF + 40#32) + BitVec.ofNat 32 pos0) msg.length
          (128 - (pos0 + msg.length)) (fun i => bufF (pos0 + i)) (by omega)
        rw [show msg.length + (128 - (pos0 + msg.length)) = 128 - pos0 by omega,
            BitVec.add_assoc (spF + 40#32) (BitVec.ofNat 32 pos0) (BitVec.ofNat 32 msg.length),
            ← BitVec.ofNat_add] at h2
        rw [h1, h2,
            byteRegionV2_congr _ pos0 buf0 bufF (fun i hi => by dsimp only [bufF]; simp [hi]),
            byteRegionV2_congr _ msg.length (fun i => msg.getD i 0) (fun i => bufF (pos0 + i))
              (fun i hi => by
                dsimp only [bufF]; simp [show ¬(pos0 + i < pos0) by omega, hi]),
            byteRegionV2_congr _ (128 - (pos0 + msg.length))
              (fun i => buf0 (pos0 + msg.length + i)) (fun i => bufF (pos0 + (msg.length + i)))
              (fun i _ => by
                dsimp only [buf0, bufF]
                simp [show ¬(pos0 + msg.length + i < pos0) by omega,
                      show ¬(pos0 + (msg.length + i) < pos0) by omega,
                      show ¬(pos0 + (msg.length + i) < pos0 + msg.length) by omega])]
        ac_rfl
      obtain ⟨calJ, hCJ⟩ := cal16_merge_vr spF cal16W cal4'
      refine ⟨_, s5, calJ, bufF, [], (hB3.trans hB4).trans hB5,
        by rw [hL5, hL4, hL3, hL2, hL1]; rfl,
        (by rw [hUpdNil]; exact hasOrderedMmio_nil_vr _), (fun _ _ _ h => nomatch h),
        (fun h => nomatch h), hP5,
        hSp5.trans (hSp4.trans hCal4Sp),
        by rw [calS0' hCal5]; change rf4.get .s0 + rf4.get .s6 = _
           rw [(calS0' hCal4).trans (get_eq_of_rf hR2 hS0_1),
               (calS6' hCal4).trans (get_eq_of_rf hR2 hS6_1), ← BitVec.ofNat_add, hPosFEq],
        (calS2' hCal5).trans ((calS2' hCal4).trans (get_eq_of_rf hR2 hS2_1)),
        (calS3' hCal5).trans ((calS3' hCal4).trans (get_eq_of_rf hR2 hS3_1)),
        (calS7' hCal5).trans ((calS7' hCal4).trans (get_eq_of_rf hR2 hS7_1)), hLy5,
        fun i hi => by
          dsimp only [tailL, bufF, buf0, challenge, vrSha512Challenge]
          rw [hBlk0, Nat.mul_zero, List.drop_zero]
          by_cases h0 : i < pos0
          · simp only [h0, ↓reduceIte, List.getD_eq_getElem?_getD]
            rw [List.getElem?_append_left (by rw [hPrefLen]; omega)]
          · simp only [h0, ↓reduceIte, show i < pos0 + msg.length by omega,
              List.getD_eq_getElem?_getD]
            rw [List.getElem?_append_right (by rw [hPrefLen]; omega), hPrefLen],
        ?_⟩
      rw [hD5, hBlk0]; dsimp only [frMc] at hM4
      have hM4' : s4.mach.data.dmem =⋆
          ((CryptoRegionV2.word (spF + (-64#32)) 12 cal16W).asSep ⋆
           (CryptoRegionV2.word (spF + (-16#32)) 4 cal4').asSep) ⋆
          (CryptoRegionV2.word (spF + 8#32) 8 (vrSha512HdrW 0 pad7)).asSep ⋆
          ((CryptoRegionV2.byte (spF + 40#32) pos0 buf0).asSep ⋆
           (CryptoRegionV2.byte ((spF + 40#32) + BitVec.ofNat 32 pos0) msg.length
             (fun i => msg.getD i 0)).asSep ⋆
           (CryptoRegionV2.byte ((spF + 40#32) + BitVec.ofNat 32 (pos0 + msg.length))
             (128 - (pos0 + msg.length)) (fun i => buf0 (pos0 + msg.length + i))).asSep) ⋆
          (CryptoRegionV2.byte (spF + 168#32) 1 (fun _ => UInt8.ofNat pos0)).asSep ⋆
          (CryptoRegionV2.byte (spF + 169#32) 7 tail7).asSep ⋆
          vrSha512StateSep (spF + 2416#32) 0 pad7 buf0 pos0 tail7 ⋆
          (CryptoRegionV2.byte msgPtr msg.length (fun i => msg.getD i 0)).asSep ⋆ frame := by
        fperm hM4
      rw [hCJ, hGlueB] at hM4'; exact hM4'
    · simp only [hUltSp, decide_eq_false hLt, Bool.not_false, ↓reduceIte] at hP2
      let frGe := vrSha512StateSep (spF + 2416#32) 0 pad7 buf0 pos0 tail7 ⋆ frame
      obtain ⟨kJ, sJ, calJ, bufJ, pfxJ, hBJ, hLJ, hOrdJ, hRdsJ, hNoOJ, hPJ, hSpJ, hS0J, hS2J, hS3J,
        hS7J, hLyJ, hBufJ, hMJ⟩ :=
        vr_seg_a2_ge_branch env cc (frame := frGe) (hD2 ▸ hLy1) hLive hRLen hPkLen hMsgLt hMsgNW
          (Nat.le_of_not_lt hLt) hRemAl hP2 (get_eq_of_rf hR2 hSp1') (get_eq_of_rf hR2 hA2_1')
          (get_eq_of_rf hR2 hS0_1) (get_eq_of_rf hR2 hS2_1) (get_eq_of_rf hR2 hS3_1)
          (get_eq_of_rf hR2 hS4_1) (get_eq_of_rf hR2 hS5_1) (get_eq_of_rf hR2 hS6_1)
          (get_eq_of_rf hR2 hS7_1) hSpAl hSpSr hCalAl hCalSr
          (by rw [hD2]; exact (congrFun (by dsimp only [frU0, frGe]; ac_rfl) _).mp hM1)
      exact ⟨kJ, sJ, calJ, bufJ, pfxJ, hBJ, by rw [hLJ, hL2, hL1], hOrdJ, hRdsJ, hNoOJ, hPJ, hSpJ,
        hS0J, hS2J, hS3J, hS7J, hLyJ, hBufJ, (congrFun (by dsimp only [frGe]; ac_rfl) _).mp hMJ⟩
  -- Join point `0x6001_2ed4`: `SB s0, 168(sp)` + `memcpy(spF + 2416, spF + 8, 168)`
  obtain ⟨kJ, sJ, calJ, bufJ, pfxJ, hBJ, hLJ, hOrdJ, hRdsJ, hNoOJ, hPJ, hSpJ, hS0J, hS2J, hS3J,
    hS7J, hLyJ, hBufJ, hMJ⟩ := hAtJoin
  let rfJ := sJ.mach.data.regs
  let rJ := mkCryptoRegsV2 rfJ [(.sp, .ptr 0 (spF + 168#32) (-168#32))]
  have hAgJ : rJ.agrees ⟨.byte (spF + 168#32) 1 (fun _ => UInt8.ofNat pos0), .empty, .empty,
      .empty, .empty, .empty⟩ rfJ := by
    apply mkCryptoRegsV2_agrees; intro p hp; simp only [List.mem_singleton] at hp; subst hp
    exact ⟨by simp, by dsimp only [RVal.eval]; rw [hSpJ, BitVec.add_assoc]; simp, rfl⟩
  let posFB : Nat → UInt8 := fun j =>
    if j == 0 then UInt8.ofBitVec (rfJ.X8.setWidth 8) else UInt8.ofNat pos0
  have hPosFEq : ∀ i < 1, posFB i = UInt8.ofNat posF := fun i hi => by
    have hi0 : i = 0 := by omega
    subst hi0; dsimp only [posFB]
    rw [show rfJ.X8 = BitVec.ofNat 32 posF from hS0J]
    apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
    have hLt : posF < 128 := Nat.mod_lt _ (by decide)
    simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : posF < 256)]
  let frSv := (CryptoRegionV2.word (spF + (-64#32)) 16 calJ).asSep ⋆
    (CryptoRegionV2.word (spF + 8#32) 8 (vrSha512HdrW blocks pad7)).asSep ⋆
    (CryptoRegionV2.byte (spF + 40#32) 128 bufJ).asSep ⋆
    (CryptoRegionV2.byte (spF + 169#32) 7 tail7).asSep ⋆
    vrSha512StateSep (spF + 2416#32) 0 pad7 buf0 pos0 tail7 ⋆
    (CryptoRegionV2.byte msgPtr msg.length (fun i => msg.getD i 0)).asSep ⋆ frame
  obtain ⟨sK, hBK, hLK, hPK, hMK, hLyK, hA0K, hA1K, hA2K, _, _, _, _, _, _, hRaK, hSpK,
    hCalK⟩ :=
    symV2W_mk1_snap env tr_a_updSave hT.2.2.2.2.2.2.2.2.1
      (r0 := .byte (spF + 168#32) 1 (fun _ => UInt8.ofNat pos0))
      (r1 := .byte (spF + 168#32) 1 posFB) (frame := frSv) PC_MEMCPY
      { rfAluSnap rfJ with
        a0 := (spF + 168#32) + 2248#32, a1 := (spF + 168#32) + (-160#32),
        a2 := 168#32, ra := 0x60012eee#32, sp := (spF + 168#32) + (-168#32) }
      hPJ hAgJ (Nat.le_of_lt (inSramSpan_noWrap hSr168))
      (by dsimp -failIfUnchanged only [frSv] at hMJ ⊢; fperm hMJ) hSr168 hLyJ rfl
  rw [byteRegionV2_congr (spF + 168#32) 1 posFB (fun _ => UInt8.ofNat posF) hPosFEq] at hMK
  let frMcS := (CryptoRegionV2.word (spF + (-64#32)) 12 calJ).asSep ⋆
    (CryptoRegionV2.byte msgPtr msg.length (fun i => msg.getD i 0)).asSep ⋆ frame
  have hMK' : sK.mach.data.dmem =⋆
      (CryptoRegionV2.word (spF + (-16#32)) 4 (fun i => calJ (12 + i))).asSep ⋆
      (CryptoRegionV2.byte (spF + 2416#32) 168 (vrSha512Bytes 0 pad7 buf0 pos0 tail7)).asSep ⋆
      (CryptoRegionV2.byte (spF + 8#32) 168 (vrSha512Bytes blocks pad7 bufJ posF tail7)).asSep ⋆
      frMcS := by
    rw [← vrSha512StateSep_eq_byte168, ← vrSha512StateSep_eq_byte168, hSha8Unf]
    dsimp only [frSv] at hMK; rw [cal16_split_vr spF calJ] at hMK
    dsimp -failIfUnchanged only [frMcS] at hMK ⊢; fperm hMK
  obtain ⟨kL, sL, cal4', hBL, hLL, hPL, hSpL, hCalLf, hLyL, hML⟩ :=
    bao1xBoot0_memcpy_any env sK frMcS (spF + (-16#32)) (spF + 2416#32) (spF + 8#32)
      0x60012eee#32 168 (fun i => calJ (12 + i))
      (vrSha512Bytes 0 pad7 buf0 pos0 tail7) (vrSha512Bytes blocks pad7 bufJ posF tail7) hLyK hPK
      (by rw [hSpK, BitVec.add_assoc spF 168#32 (-168#32), BitVec.add_assoc spF (-16#32) 16#32]
          simp)
      (by rw [hA0K]; dsimp only
          rw [BitVec.add_assoc spF,
              show (168#32 : BitVec 32) + 2248#32 = 2416#32 by decide])
      (by rw [hA1K]; dsimp only
          rw [BitVec.add_assoc spF,
              show (168#32 : BitVec 32) + (-160#32) = 8#32 by decide])
      hA2K hRaK (by decide) hCal4Al hCal4Sr
      (inSramSpan_sub_vr hSpSr (off := 2416) (len := 168) (by decide))
      (by rw [bv32_add_ofNat_toNat_vr (k := 8) (by omega)]; omega) hMK'
  obtain ⟨calE, hCE⟩ := cal16_merge_vr spF calJ cal4'
  have hCalL := (calleeRegs_of_forall hCalLf).trans hCalK
  refine ⟨_, sL, calE, bufJ, pfxJ,
    (((hB1.trans (boot0Steps_one hS2b)).trans hBJ).trans hBK).trans hBL,
    by rw [hLL, hLK, hLJ], hOrdJ, hRdsJ, hNoOJ, hPL, hSpL.trans hCal4Sp,
    (calS2' hCalL).trans hS2J, (calS3' hCalL).trans hS3J, (calS7' hCalL).trans hS7J, hLyL, hBufJ,
    ?_⟩
  rw [← vrSha512StateSep_eq_byte168, ← vrSha512StateSep_eq_byte168] at hML
  have hML2 : sL.mach.data.dmem =⋆
      ((CryptoRegionV2.word (spF + (-64#32)) 12 calJ).asSep ⋆
       (CryptoRegionV2.word (spF + (-16#32)) 4 cal4').asSep) ⋆
      vrSha512StateSep (spF + 8#32) blocks pad7 bufJ posF tail7 ⋆
      vrSha512StateSep (spF + 2416#32) blocks pad7 bufJ posF tail7 ⋆
      (CryptoRegionV2.byte msgPtr msg.length (fun i => msg.getD i 0)).asSep ⋆ frame := by
    dsimp -failIfUnchanged only [frMcS] at hML ⊢; fperm hML
  rw [hCE] at hML2; exact hML2

end -- public section

/--
info: 'LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.vr_seg_a2_update'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms vr_seg_a2_update

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0
