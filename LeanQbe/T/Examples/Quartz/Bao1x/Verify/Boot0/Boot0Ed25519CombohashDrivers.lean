/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0Ed25519CombohashBase
import LeanQbe.T.Logic.FrameCalc.Lemmas
meta import LeanQbe.T.Logic.FrameCalc.Tactic

/-!
# Phase-2B Tier-4A Shard 2: SHA-512 DMA Burst, General `memset`, FIPS 180-4 Math, & Readout Loop
(`LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0Ed25519CombohashDrivers`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0

open Kraken.RISCV
open LeanQbe.T.Examples.Crypto.Sha512.Spec
open CombohashDriver

public section

/-! ## 4. Headline 2: `combohash_sha512_compress_blocks` (`0x6001_3d22`, `62` insns) -/

private noncomputable def tr_s512_sav : List (BitVec 32 × Nat × Operation) :=
  [(0x60013d22#32, 2, .ADDI .sp .sp (.int64 (-48))), (0x60013d24#32, 2, .SW .ra ⟨.sp, .int64 44⟩),
   (0x60013d26#32, 2, .SW .s0 ⟨.sp, .int64 40⟩), (0x60013d28#32, 2, .SW .s1 ⟨.sp, .int64 36⟩),
   (0x60013d2a#32, 2, .SW .s2 ⟨.sp, .int64 32⟩), (0x60013d2c#32, 2, .SW .s3 ⟨.sp, .int64 28⟩),
   (0x60013d2e#32, 2, .SW .s4 ⟨.sp, .int64 24⟩), (0x60013d30#32, 2, .SW .s5 ⟨.sp, .int64 20⟩),
   (0x60013d32#32, 2, .SW .s6 ⟨.sp, .int64 16⟩), (0x60013d34#32, 2, .SW .s7 ⟨.sp, .int64 12⟩),
   (0x60013d36#32, 2, .SW .s8 ⟨.sp, .int64 8⟩), (0x60013d38#32, 2, .SW .s9 ⟨.sp, .int64 4⟩)]
private noncomputable def tr_s512_pre : List (BitVec 32 × Nat × Operation) :=
  [(0x60013d3a#32, 2, .ADD .s0 .x0 .a2), (0x60013d3c#32, 2, .ADD .s2 .x0 .a1),
   (0x60013d3e#32, 2, .ADD .s1 .x0 .a0), (0x60013d40#32, 4, .LUI .a0 (.int64 262176)),
   (0x60013d44#32, 2, .ADDI .s5 .x0 (.int64 1)), (0x60013d46#32, 4, .ADDI .s6 .x0 (.int64 176)),
   (0x60013d4a#32, 2, .ADDI .s7 .x0 (.int64 15)), (0x60013d4c#32, 4, .ADDI .s3 .a0 (.int64 1024)),
   (0x60013d50#32, 4, .ADDI .s8 .x0 (.int64 90))]
private noncomputable def tr_s512_l1 : List (BitVec 32 × Nat × Operation) :=
  [(0x60013d54#32, 2, .ADDI .a0 .x0 (.int64 4)), (0x60013d56#32, 2, .ADD .s9 .x0 .s0)]
private noncomputable def tr_s512_l2 : List (BitVec 32 × Nat × Operation) :=
  [(0x60013d5e#32, 4, .SLLI .s4 .s9 7), (0x60013d62#32, 2, .ADD .a0 .x0 .s3),
   (0x60013d64#32, 2, .ADD .a1 .x0 .s2), (0x60013d66#32, 2, .ADD .a2 .x0 .s4),
   (0x60013d68#32, 4, .AUIPC .ra (.int64 0)), (0x60013d6c#32, 4, .JALR .ra .ra (.int64 140))]
private noncomputable def tr_s512_trig : List MmioStepSpec :=
  [.sw 0x60013d70#32 4 .x0 48 COMBOHASH_SFR_MSG, .sw 0x60013d74#32 4 .x0 52 COMBOHASH_SFR_HOUT,
   .alu 0x60013d78#32 4 (.ADDI .a0 .s9 (.int64 (-1))),
     .sw 0x60013d7c#32 2 .a0 16 COMBOHASH_SFR_OPT1,
   .sw 0x60013d7e#32 4 .s5 0 COMBOHASH_SFR_CRFUNC, .sw 0x60013d82#32 4 .s6 24 COMBOHASH_SFR_OPT3,
   .sw 0x60013d86#32 4 .s7 12 COMBOHASH_SFR_FR, .sw 0x60013d8a#32 4 .s8 4 COMBOHASH_SFR_AR]
private noncomputable def tr_s512_cln : List MmioStepSpec :=
  [.alu 0x60013d96#32 2 (.ADD .s2 .s2 .s4), .alu 0x60013d98#32 4 (.SUB .s0 .s0 .s9),
   .alu 0x60013d9c#32 4 (.ORI .a0 .a0 (.int64 1)), .sw 0x60013da0#32 2 .a0 12 COMBOHASH_SFR_FR,
   .sw 0x60013da2#32 4 .x0 20 COMBOHASH_SFR_OPT2]
private noncomputable def tr_s512_ep : List (BitVec 32 × Nat × Operation) :=
  [(0x60013da8#32, 2, .LW .ra ⟨.sp, .int64 44⟩), (0x60013daa#32, 2, .LW .s0 ⟨.sp, .int64 40⟩),
   (0x60013dac#32, 2, .LW .s1 ⟨.sp, .int64 36⟩), (0x60013dae#32, 2, .LW .s2 ⟨.sp, .int64 32⟩),
   (0x60013db0#32, 2, .LW .s3 ⟨.sp, .int64 28⟩), (0x60013db2#32, 2, .LW .s4 ⟨.sp, .int64 24⟩),
   (0x60013db4#32, 2, .LW .s5 ⟨.sp, .int64 20⟩), (0x60013db6#32, 2, .LW .s6 ⟨.sp, .int64 16⟩),
   (0x60013db8#32, 2, .LW .s7 ⟨.sp, .int64 12⟩), (0x60013dba#32, 2, .LW .s8 ⟨.sp, .int64 8⟩),
   (0x60013dbc#32, 2, .LW .s9 ⟨.sp, .int64 4⟩), (0x60013dbe#32, 2, .ADDI .sp .sp (.int64 48))]

private theorem chk_s512_tr :
    boot0CheckTrace tr_s512_sav ∧ boot0CheckTrace tr_s512_pre ∧ boot0CheckTrace tr_s512_l1 ∧
    boot0CheckTrace tr_s512_l2 ∧ boot0CheckTrace tr_s512_ep ∧
    boot0CheckTrace [(0x60013d5c#32, 2, .ADDI .s9 .x0 (.int64 4))] ∧
    mmioStepCheck .s1 0x60013d70#32 0x60013d8e#32 tr_s512_trig = true ∧
    mmioStepCheck .s1 0x60013d96#32 0x60013da6#32 tr_s512_cln = true := by decide
private theorem chk_s512_ins :
    boot0FetchDecode 0x60013d58#32 = some (4, ⟨.BLTU .s0 .a0 (.int64 6)⟩) ∧
    boot0FetchDecode 0x60013d8e#32 = some (2, ⟨.LW .a0 ⟨.s1, .int64 12⟩⟩) ∧
    boot0FetchDecode 0x60013d90#32 = some (2, ⟨.ANDI .a0 .a0 (.int64 1)⟩) ∧
    boot0FetchDecode 0x60013d92#32 = some (2, ⟨.BEQ .a0 .x0 (.int64 (-4))⟩) ∧
    boot0FetchDecode 0x60013d94#32 = some (2, ⟨.LW .a0 ⟨.s1, .int64 12⟩⟩) ∧
    boot0FetchDecode 0x60013da6#32 = some (2, ⟨.BNE .s0 .x0 (.int64 (-82))⟩) ∧
    boot0FetchDecode 0x60013dc0#32 = some (2, ⟨.JALR .x0 .ra (.int64 0)⟩) := by decide

private theorem ch_lt4_cases {k : Nat} (hk : k < 4) : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by
  match k with
  | 0 => exact Or.inl rfl | 1 => exact Or.inr (Or.inl rfl)
  | 2 => exact Or.inr (Or.inr (Or.inl rfl)) | 3 => exact Or.inr (Or.inr (Or.inr rfl))
  | _ + 4 => exact absurd hk (Nat.not_lt.mpr (Nat.le_add_left 4 _))
private theorem ch_lt8_cases {k : Nat} (hk : k < 8) :
    k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by
  by_cases h4 : k < 4
  · rcases ch_lt4_cases h4 with rfl|rfl|rfl|rfl <;> simp
  · have hlt : k - 4 < 4 := Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h4) hk
    have hkEq : k = 4 + (k - 4) := (Nat.add_sub_cancel' (Nat.le_of_not_lt h4)).symm
    rcases ch_lt4_cases hlt with h|h|h|h <;> (rw [hkEq, h]; simp)
private theorem ch_1to4_cases {c : Nat} (h1 : 1 ≤ c) (h4 : c ≤ 4) :
    c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 := by
  have hlt : c - 1 < 4 := Nat.sub_lt_left_of_lt_add h1 (Nat.lt_succ_of_le h4)
  have hcEq : c = 1 + (c - 1) := (Nat.add_sub_cancel' h1).symm
  rcases ch_lt4_cases hlt with h|h|h|h <;> (rw [hcEq, h]; simp)
private theorem ch_ofNat_ne_zero {n : Nat} (hpos : 0 < n) (hlt : n < 2 ^ 32) :
    BitVec.ofNat 32 n ≠ 0#32 := fun heq =>
  Nat.ne_of_gt hpos (by simpa [bv32_ofNat_toNat_lt _ hlt] using congrArg BitVec.toNat heq)
private theorem ch_bv32_sub_ofNat {a b : Nat} (hba : b ≤ a) (ha : a < 2 ^ 32) :
    BitVec.ofNat 32 a - BitVec.ofNat 32 b = BitVec.ofNat 32 (a - b) := by
  have hb := Nat.lt_of_le_of_lt hba ha; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr
        (by rw [bv32_ofNat_toNat_lt _ ha, bv32_ofNat_toNat_lt _ hb]; exact hba)),
      bv32_ofNat_toNat_lt _ ha, bv32_ofNat_toNat_lt _ hb,
      bv32_ofNat_toNat_lt _ (Nat.lt_of_le_of_lt (Nat.sub_le a b) ha)]
private theorem ch_bv32_add_neg1 {m : Nat} (h : m + 1 < 2 ^ 32) :
    BitVec.ofNat 32 (m + 1) + (-1 : Int64).toBitVec.setWidth 32 = BitVec.ofNat 32 m := by
  rw [show ((-1 : Int64).toBitVec.setWidth 32 : BitVec 32) = -BitVec.ofNat 32 1 by decide,
      ← BitVec.sub_eq_add_neg, ch_bv32_sub_ofNat (Nat.succ_pos m) h]; rfl
private theorem ch_sram_nw {dst : BitVec 32} {n : Nat} (hSpan : InSramSpan dst n) :
    dst.toNat + n < 2 ^ 32 := Nat.lt_of_le_of_lt hSpan.2 sram_top_lt_pow32_ch
private theorem ch_mul_sub_add {k a b : Nat} (h : a ≤ b) :
    k * a + (k * b - k * a) = k * b := Nat.add_sub_cancel' (Nat.mul_le_mul_left k h)
private theorem ch_interval_one {α : Type} (i j : Nat) (z : α) (f : Nat → α) :
    (if j == i then z else f j) = (if i ≤ j ∧ j < i + 1 then z else f j) := by
  by_cases hj : j = i
  · subst hj; simp
  · have hnot : ¬ (i ≤ j ∧ j < i + 1) :=
      fun ⟨h1, h2⟩ => hj (Nat.le_antisymm (Nat.le_of_lt_succ h2) h1)
    simp [beq_eq_false_iff_ne.mpr hj, hnot]
private theorem ch_interval_step {α : Type} (i m j : Nat) (z : α) (f : Nat → α) :
    (if i + 1 ≤ j ∧ j < i + 1 + m then z else if j == i then z else f j) =
    (if i ≤ j ∧ j < i + (m + 1) then z else f j) := by
  have heq : i + 1 + m = i + (m + 1) := by rw [Nat.add_assoc, Nat.add_comm 1 m]
  by_cases h1 : i + 1 ≤ j ∧ j < i + 1 + m
  · simp [h1, Nat.le_trans (Nat.le_succ i) h1.1, heq ▸ h1.2]
  · by_cases hj : j = i
    · subst hj; simp [h1]
    · simp [h1, beq_eq_false_iff_ne.mpr hj, show ¬ (i ≤ j ∧ j < i + (m + 1)) from fun ⟨ha, hb⟩ =>
        h1 ⟨Nat.succ_le_of_lt (Nat.lt_of_le_of_ne ha (Ne.symm hj)), heq.symm ▸ hb⟩]

private theorem bytesU32LEAt_drop_take (bs : List UInt8) (base len off : Nat) (h : off + 4 ≤ len) :
    bytesU32LEAt ((bs.drop base).take len) off = bytesU32LEAt bs (base + off) := by
  have hg : ∀ k < 4, ((bs.drop base).take len).getD (off + k) 0 = bs.getD (base + off + k) 0 :=
    fun k hk => by
    simp only [List.getD_eq_getElem?_getD,
      List.getElem?_take_of_lt (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk off) h),
      List.getElem?_drop, Nat.add_assoc]
  unfold bytesU32LEAt
  rw [show off = off + 0 from rfl, hg 0 (by decide), hg 1 (by decide), hg 2 (by decide),
      hg 3 (by decide)]; rfl

private def Sha512LoopInv (spBase srcPtr : BitVec 32) (nBlocks : Nat)
    (ownW1 : Nat → BitVec 32) (srcBytes : List UInt8) (frame : Mem 32 → Prop)
    (origS10 origS11 : BitVec 32) (done : Nat) (s : MmioState 32) (swLo : Nat → BitVec 32) : Prop :=
  done ≤ nBlocks ∧ s.mach.pc = pc64 (if done < nBlocks then 0x60013d54#32 else 0x60013da8#32) ∧
  Bao1xMmioMemLayout s.mach.data.dmem ∧
  ((CryptoRegionV2.word (spBase + 16#32) 12 ownW1).asSep ⋆
    ((CryptoRegionV2.word spBase 4 swLo).asSep ⋆
     ((CryptoRegionV2.word srcPtr (32 * nBlocks) (fun j => bytesU32LEAt srcBytes (4 * j))).asSep ⋆
         frame)))
    s.mach.data.dmem ∧
  s.mach.data.regs.get .sp = spBase + 16#32 ∧
  rfCalleeRegs s.mach.data.regs =
    ⟨BitVec.ofNat 32 (nBlocks - done), HW_COMBOHASH_BASE, srcPtr + BitVec.ofNat 32 (128 * done),
     HW_SEG_LKEY_MEM + 0x400#32, s.mach.data.regs.X20, 1#32, COMBOHASH_OPT3_HASH_SWAP,
     COMBOHASH_FR_CLEAR_ALL, COMBOHASH_AR_START, s.mach.data.regs.X25, origS10, origS11⟩

private theorem sha512_compress_burst (env : MmioEnv 32)
    (spBase srcPtr : BitVec 32) (nBlocks done : Nat) (ownW1 swLo : Nat → BitVec 32)
    (srcBytes : List UInt8) (frame : Mem 32 → Prop) (origS10 origS11 : BitVec 32)
    (hLive : CombohashDoneLiveness env) (hSpAl : spBase.toNat % 4 =
        0) (hSpSram : InSramSpan spBase 64)
    (hSrcAl : srcPtr.toNat % 4 = 0) (hSrcNW : srcPtr.toNat + 128 * nBlocks < 2 ^ 32)
    (s : MmioState 32)
    (hLS : Sha512LoopInv spBase srcPtr nBlocks ownW1 srcBytes frame origS10 origS11 done s swLo)
    (hLt : done < nBlocks) :
    let c := min (nBlocks - done) 4
    ∃ k s' swLo' pfxC, Boot0Steps env k s s' ∧
      s'.mmioLog = pfxC ++ s.mmioLog ∧
      HasOrderedMmio pfxC
        (combohashSha512ChunkWrites ((srcBytes.drop (128 * done)).take (128 * c)) c) ∧
      (∀ a v w, MmioEvent.read a v w ∈ pfxC → a = COMBOHASH_SFR_FR) ∧
      MmioEvent.write COMBOHASH_SFR_OPT2 4#32 32 ∉ pfxC ∧
      Sha512LoopInv spBase srcPtr nBlocks ownW1 srcBytes frame origS10 origS11 (done +
          c) s' swLo' := by
  have hT := chk_s512_tr; have hI := chk_s512_ins
  rcases hLS with ⟨_, hPc, hLay, hMem, hSp, hCal⟩
  simp only [hLt, ↓reduceIte] at hPc
  let rem := nBlocks - done; let c := min rem 4
  have h128N : 128 * nBlocks < 2 ^ 32 := Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hSrcNW
  have hNB32 : nBlocks < 2 ^ 32 :=
    Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (by decide)) h128N
  have hRemLt : rem < 2 ^ 32 := Nat.lt_of_le_of_lt (Nat.sub_le _ _) hNB32
  have hCGe : 1 ≤ c := Nat.le_min.mpr ⟨Nat.sub_pos_of_lt hLt, by decide⟩
  have hCLe : c ≤ 4 := Nat.min_le_right _ _; have hCLeRem : c ≤ rem := Nat.min_le_left _ _
  have hDoneCLe : done + c ≤ nBlocks := by
    have := Nat.add_le_add_left hCLeRem done; rwa [Nat.add_sub_cancel' (Nat.le_of_lt hLt)] at this
  have h128DoneLt : 128 * done < 2 ^ 32 :=
    Nat.lt_trans (Nat.mul_lt_mul_of_pos_left hLt (by decide)) h128N
  have hDoneAddNW : srcPtr.toNat + 128 * done < 2 ^ 32 :=
    Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_left 128 (Nat.le_of_lt hLt)) _) hSrcNW
  have hSrcAddTo : (srcPtr + BitVec.ofNat 32 (128 * done)).toNat = srcPtr.toNat + 128 * done := by
    rw [bv32_add_toNat_noWrap _ _ (by rw [bv32_ofNat_toNat_lt _ h128DoneLt]; exact hDoneAddNW),
        bv32_ofNat_toNat_lt _ h128DoneLt]
  have h32N : 4 * (32 * nBlocks) ≤ 2 ^ 32 := by rw [← Nat.mul_assoc]; exact Nat.le_of_lt h128N
  let rf := s.mach.data.regs
  have hS0 : rf.X8 = BitVec.ofNat 32 rem := congrArg CalleeRegs.s0 hCal
  have hS1 : rf.X9 = HW_COMBOHASH_BASE := congrArg CalleeRegs.s1 hCal
  have hS2 : rf.X18 = srcPtr + BitVec.ofNat 32 (128 * done) := congrArg CalleeRegs.s2 hCal
  have hS3 : rf.X19 = HW_SEG_LKEY_MEM + 0x400#32 := congrArg CalleeRegs.s3 hCal
  have hS5 : rf.X21 = 1#32 := congrArg CalleeRegs.s5 hCal
  have hS6 : rf.X22 = COMBOHASH_OPT3_HASH_SWAP := congrArg CalleeRegs.s6 hCal
  have hS7 : rf.X23 = COMBOHASH_FR_CLEAR_ALL := congrArg CalleeRegs.s7 hCal
  have hS8 : rf.X24 = COMBOHASH_AR_START := congrArg CalleeRegs.s8 hCal
  have hS10 : rf.X26 = origS10 := congrArg CalleeRegs.s10 hCal
  have hS11 : rf.X27 = origS11 := congrArg CalleeRegs.s11 hCal
  -- 1. Compute `c = min rem 4` (`0x60013d54..0x60013d5e`)
  obtain ⟨u1, hB1, hL1, hP1, hD1, h1A0, _, _, _, _, _, _, _, _, _, h1Sp, h1Cal⟩ :=
    mc_alu_seg env tr_s512_l1 hT.2.2.1 hPc 0x60013d58#32 4#32 rf.X11 rf.X12 rf.X13 rf.X14 rf.X16
      rf.X17 rf.X31 rf.X8 rf.X1 rf.X2 { rfCalleeRegs rf with s9 := 0#32 + rf.X8 } rfl
  obtain ⟨u2, hS2', hL2, hP2, hR2, hD2⟩ := boot0Step_bltu env hP1 hI.1 (by decide)
  have hBr2 : (u1.mach.data.regs.get .s0).ult (u1.mach.data.regs.get .a0) = decide (rem < 4) := by
    rw [show u1.mach.data.regs.get .s0 =
        BitVec.ofNat 32 rem from (congrArg CalleeRegs.s0 h1Cal).trans hS0,
        h1A0, BitVec.ult, bv32_ofNat_toNat_lt _ hRemLt]; rfl
  rw [hBr2] at hP2
  have hCap : ∃ kCap u3, Boot0Steps env kCap u2 u3 ∧ u3.mach.pc = pc64 0x60013d5e#32 ∧
      u3.mach.data.dmem = s.mach.data.dmem ∧ u3.mmioLog = s.mmioLog ∧
      u3.mach.data.regs.get .sp = spBase + 16#32 ∧
      rfCalleeRegs u3.mach.data.regs = { rfCalleeRegs rf with s9 := BitVec.ofNat 32 c } := by
    by_cases hLt4 : rem < 4
    · simp only [hLt4, decide_true, ↓reduceIte] at hP2
      refine ⟨0, u2, .refl _, hP2, hD2.trans hD1, hL2.trans hL1,
        (congrArg (·.get .sp) hR2).trans (h1Sp.trans hSp),
        (congrArg rfCalleeRegs hR2).trans (h1Cal.trans ?_)⟩
      rw [BitVec.zero_add, hS0, show rem = c from (Nat.min_eq_left (Nat.le_of_lt hLt4)).symm]
    · simp only [hLt4, decide_false, Bool.false_eq_true, ↓reduceIte] at hP2
      obtain ⟨u3, hB3, hL3, hP3, hD3, _, _, _, _, _, _, _, _, _, _, h3Sp, h3Cal⟩ :=
        mc_alu_seg env [(0x60013d5c#32, 2,
            .ADDI .s9 .x0 (.int64 4))] hT.2.2.2.2.2.1 hP2 0x60013d5e#32
          u2.mach.data.regs.X10 u2.mach.data.regs.X11 u2.mach.data.regs.X12 u2.mach.data.regs.X13
          u2.mach.data.regs.X14 u2.mach.data.regs.X16 u2.mach.data.regs.X17 u2.mach.data.regs.X31
          u2.mach.data.regs.X8 u2.mach.data.regs.X1 u2.mach.data.regs.X2
          { rfCalleeRegs u2.mach.data.regs with s9 := 4#32 } rfl
      refine ⟨1, u3, hB3, hP3, hD3.trans (hD2.trans hD1), by rw [hL3, hL2, hL1],
        h3Sp.trans ((congrArg (·.get .sp) hR2).trans (h1Sp.trans hSp)),
        h3Cal.trans ?_⟩
      rw [congrArg rfCalleeRegs hR2, h1Cal,
          show (4#32 : BitVec 32) = BitVec.ofNat 32 c from
            congrArg (BitVec.ofNat 32) (Nat.min_eq_right (Nat.le_of_not_lt hLt4)).symm]
  obtain ⟨_, u3, hBCap, hP3, hD3, hL3, hSp3, hCal3⟩ := hCap
  let rf3 := u3.mach.data.regs
  have h3S9 : rf3.X25 = BitVec.ofNat 32 c := congrArg CalleeRegs.s9 hCal3
  have h3S3 : rf3.X19 = HW_SEG_LKEY_MEM + 0x400#32 := (congrArg CalleeRegs.s3 hCal3).trans hS3
  have h3S2 : rf3.X18 = srcPtr + BitVec.ofNat 32 (128 * done) :=
    (congrArg CalleeRegs.s2 hCal3).trans hS2
  have hShl7 : BitVec.ofNat 32 c <<< 7 = BitVec.ofNat 32 (4 * (32 * c)) := by
    rcases ch_1to4_cases hCGe hCLe with h | h | h | h <;> rw [h] <;> decide
  -- 2. Call `memcpy(HW_SEG_LKEY_MEM + 0x400, srcPtr + 128*done, 128*c)` (`0x60013d5e..0x60013d70`)
  obtain ⟨u4, hB4, hL4, hP4, hD4, h4A0, h4A1, h4A2, _, _, _, _, _, _, h4Ra, h4Sp, h4Cal⟩ :=
    mc_alu_seg env tr_s512_l2 hT.2.2.2.1 hP3 PC_MEMCPY (0#32 + rf3.X19) (0#32 + rf3.X18)
      (0#32 + (rf3.X25 <<< 7)) rf3.X13 rf3.X14 rf3.X16 rf3.X17 rf3.X31 rf3.X8 0x60013d70#32 rf3.X2
      { rfCalleeRegs rf3 with s4 := rf3.X25 <<< 7 } rfl
  let srcW : Nat → BitVec 32 := fun j => bytesU32LEAt srcBytes (4 * j)
  let chunkW : Nat → BitVec 32 := fun j => srcW (32 * done + j)
  have hSp1Sum : 32 * done + (32 * nBlocks - 32 * done) = 32 * nBlocks :=
    ch_mul_sub_add (Nat.le_of_lt hLt)
  have hSp2Le : 32 * c ≤ 32 * nBlocks - 32 * done := by
    rw [← Nat.mul_sub_left_distrib]; exact Nat.mul_le_mul_left 32 hCLeRem
  have hSp2Sum : 32 * c + (32 * nBlocks - 32 * done - 32 * c) = 32 * nBlocks - 32 * done :=
    Nat.add_sub_cancel' hSp2Le
  have hSrcSp1 := wordRegionV2_split_at srcPtr (32 * done) (32 * nBlocks - 32 * done) srcW
    (hSp1Sum.symm ▸ h32N)
  rw [hSp1Sum, show 4 * (32 * done) = 128 * done by rw [← Nat.mul_assoc]] at hSrcSp1
  have hSrcSp2 := wordRegionV2_split_at (srcPtr + BitVec.ofNat 32 (128 * done)) (32 * c)
    (32 * nBlocks - 32 * done - 32 * c) (fun j => srcW (32 * done + j))
    (Nat.le_trans (Nat.mul_le_mul_left 4 (hSp2Sum.symm ▸ Nat.sub_le _ _)) h32N)
  rw [hSp2Sum] at hSrcSp2
  let restMc := (CryptoRegionV2.word (spBase + 16#32) 12 ownW1).asSep ⋆
    (CryptoRegionV2.word srcPtr (32 * done) srcW).asSep ⋆
    (CryptoRegionV2.word (srcPtr + BitVec.ofNat 32 (128 * done) + BitVec.ofNat 32 (4 * (32 * c)))
      (32 * nBlocks - 32 * done - 32 * c) (fun i => srcW (32 * done + (32 * c + i)))).asSep ⋆ frame
  have hM4Mc : ((CryptoRegionV2.word spBase 4 swLo).asSep ⋆
      (CryptoRegionV2.word (srcPtr + BitVec.ofNat 32 (128 * done)) (32 * c) chunkW).asSep ⋆ restMc)
      u4.mach.data.dmem := by
    rw [hD4, hD3]; have h := hMem; rw [hSrcSp1, hSrcSp2] at h; dsimp only [chunkW, restMc]
    exact chSep h
  have hSrcOffAl : (srcPtr + BitVec.ofNat 32 (128 * done)).toNat % 4 = 0 := by
    rw [hSrcAddTo, show 128 * done = 4 * (32 * done) by rw [← Nat.mul_assoc],
        Nat.add_mod, hSrcAl, Nat.mul_mod_right]
  have hSrcOffNW : (srcPtr + BitVec.ofNat 32 (128 * done)).toNat + 4 * (32 * c) < 2 ^ 32 := by
    rw [hSrcAddTo, ← Nat.mul_assoc, Nat.add_assoc, ← Nat.mul_add]
    exact Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_left 128 hDoneCLe) _) hSrcNW
  obtain ⟨_, u5, swLo', hBMc, hLogMc, hP5, _, hSp5, hCalMc, hLy5, hM5⟩ :=
    bao1xBoot0_memcpy_m2_to_m0_correct env u4 restMc spBase (HW_SEG_LKEY_MEM + 0x400#32)
      (srcPtr + BitVec.ofNat 32 (128 * done)) 0x60013d70#32 (32 * c) swLo chunkW
        (hD4 ▸ hD3 ▸ hLay) hP4
      (h4Sp.trans hSp3) (h4A0.trans (by rw [BitVec.zero_add,
          h3S3])) (h4A1.trans (by rw [BitVec.zero_add, h3S2]))
      (h4A2.trans (by rw [BitVec.zero_add, h3S9, hShl7])) h4Ra (by decide)
      (Nat.le_trans (by decide : 4 ≤ 32 * 1) (Nat.mul_le_mul_left 32 hCGe)) hSpAl
      ⟨hSpSram.1, Nat.le_trans (Nat.add_le_add_left (by decide) _) hSpSram.2⟩ (by decide)
      (by rw [show (HW_SEG_LKEY_MEM + 0x400#32).toNat = 0x4002_0400 by decide]
          exact Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_left 4
            (Nat.mul_le_mul_left 32 hCLe)) _) (by decide))
      (fun j hj => m0_dma_aperture j (32 * c) hj (Nat.mul_le_mul_left 32 hCLe))
      hSrcOffAl hSrcOffNW hM4Mc
  have hCal5 : rfCalleeRegs u5.mach.data.regs =
      { rfCalleeRegs rf with s4 := BitVec.ofNat 32 (128 * c), s9 := BitVec.ofNat 32 c } := by
    rw [rfCalleeRegs_of_forall hCalMc, h4Cal, hCal3, h3S9, hShl7,
        show 4 * (32 * c) = 128 * c by rw [← Nat.mul_assoc]]
  -- 3. Trigger + Poll + Clean + Branch (`0x60013d70..0x60013da8`)
  obtain ⟨u6, hBTrig, hP6, hD6, hR6, hLog6⟩ := mmioStepList_sound env .s1 tr_s512_trig u5
    0x60013d70#32 0x60013d8e#32 hT.2.2.2.2.2.2.1 hLy5 hP5 ((congrArg CalleeRegs.s1 hCal5).trans hS1)
  have hReg6 : ∀ r, r ≠ .a0 → u6.mach.data.regs.get r = u5.mach.data.regs.get r := fun r hr => by
    rw [hR6]
    exact mmioStepExec_preserves tr_s512_trig _ _ r (by
      cases r <;> first | exact absurd rfl hr | decide)
  obtain ⟨_, u7, pfxPoll, _, hBPoll, hP7, hD7, hR7, hLog7, _, _, hPollRds⟩ :=
    combohash_poll_live_reads .s1 (by decide) 0x60013d8e#32 0x60013d90#32
      0x60013d92#32 0x60013d94#32
      hI.2.1 hI.2.2.1 hI.2.2.2.1 (by decide) (by decide) (by decide) (by decide) (by decide)
      hLive u6 (hD6 ▸ hLy5) hP6
        ((hReg6 .s1 (by decide)).trans ((congrArg CalleeRegs.s1 hCal5).trans hS1))
  have hS1_7 : u7.mach.data.regs.get .s1 = HW_COMBOHASH_BASE :=
    (hR7 .s1 (by decide)).trans
      ((hReg6 .s1 (by decide)).trans ((congrArg CalleeRegs.s1 hCal5).trans hS1))
  obtain ⟨u7b, hS7b, hP7b, hR7b, hD7b, hLog7b⟩ := chMmioLwEx (env := env) COMBOHASH_SFR_FR
    (hD7 ▸ hD6 ▸ hLy5) hP7 hI.2.2.2.2.1 (by rw [hS1_7]; decide) (by decide) (Or.inl (by decide))
  obtain ⟨u8, hBCln, hP8, hD8, hR8, hLog8⟩ := mmioStepList_sound env .s1 tr_s512_cln u7b
    0x60013d96#32 0x60013da6#32 hT.2.2.2.2.2.2.2 (hD7b ▸ hD7 ▸ hD6 ▸ hLy5) hP7b
    (by rw [hR7b, regFile_get_set_of_ne _ (by decide), hS1_7])
  have hReg7b : ∀ r, r ≠ .a0 → u7b.mach.data.regs.get r = u5.mach.data.regs.get r := fun r hr => by
    rw [hR7b, regFile_get_set_of_ne _ hr.symm, hR7 r hr, hReg6 r hr]
  have hS0_8 : u8.mach.data.regs.get .s0 = BitVec.ofNat 32 (nBlocks - (done + c)) := by
    rw [hR8]; dsimp only [tr_s512_cln, mmioStepExec, mmioAluOp]
    rw [regFile_get_set_of_ne _ (by decide), regFile_get_set_same _ (by decide),
        regFile_get_set_of_ne _ (by decide), regFile_get_set_of_ne _ (by decide),
        hReg7b .s0 (by decide), hReg7b .s9 (by decide),
        show u5.mach.data.regs.get .s0 =
          BitVec.ofNat 32 rem from (congrArg CalleeRegs.s0 hCal5).trans hS0,
        show u5.mach.data.regs.get .s9 = BitVec.ofNat 32 c from congrArg CalleeRegs.s9 hCal5]
    rw [ch_bv32_sub_ofNat hCLeRem hRemLt, Nat.sub_sub]
  have hS2_8 : u8.mach.data.regs.get .s2 = srcPtr + BitVec.ofNat 32 (128 * (done + c)) := by
    rw [hR8]; dsimp only [tr_s512_cln, mmioStepExec, mmioAluOp]
    rw [regFile_get_set_of_ne _ (by decide), regFile_get_set_of_ne _ (by decide),
        regFile_get_set_same _ (by decide), hReg7b .s2 (by decide), hReg7b .s4 (by decide),
        show u5.mach.data.regs.get .s2 =
          srcPtr + BitVec.ofNat 32 (128 * done) from (congrArg CalleeRegs.s2 hCal5).trans hS2,
        show u5.mach.data.regs.get .s4 =
          BitVec.ofNat 32 (128 * c) from congrArg CalleeRegs.s4 hCal5,
        BitVec.add_assoc, ← BitVec.ofNat_add, ← Nat.mul_add]
  have hReg8 : ∀ r,
    r ≠ .a0 → r ≠ .s0 → r ≠ .s2 → u8.mach.data.regs.get r = u5.mach.data.regs.get r :=
      fun r h1 h2 h3 => by
    rw [hR8, mmioStepExec_preserves tr_s512_cln _ _ r (by
      cases r <;> first | exact absurd rfl h1 | exact absurd rfl h2 | exact absurd rfl h3 | decide),
      hReg7b r h1]
  obtain ⟨u9, hBr, hP9, hR9, hD9, hL9⟩ :=
    boot0Step_br_ex (env := env) .bne hP8 hI.2.2.2.2.2.1 (fun _ => by decide)
  have hBr9 : BrKind.bne.eval (u8.mach.data.regs.get .s0) (u8.mach.data.regs.get .x0) =
    decide (done + c < nBlocks) := by
    rw [hS0_8, regFile_get_x0]; unfold BrKind.eval
    by_cases hlt : done + c < nBlocks
    · simp [hlt,
        ch_ofNat_ne_zero (Nat.sub_pos_of_lt hlt) (Nat.lt_of_le_of_lt (Nat.sub_le _ _) hNB32)]
    · simp [hlt, Nat.sub_eq_zero_of_le (Nat.le_of_not_lt hlt)]
  have hP9' : u9.mach.pc = pc64 (if done + c < nBlocks then 0x60013d54#32 else 0x60013da8#32) := by
    rw [hP9, hBr9]; by_cases hlt : done + c < nBlocks <;> simp [hlt] <;> decide
  let dmaEvs := (List.range (32 * c)).map fun j =>
    MmioEvent.write (HW_SEG_LKEY_MEM + 0x400#32 + BitVec.ofNat 32 (4 * j)) (chunkW j) 32
  let trig3 : List (MmioEvent 32) :=
    [.write (HW_COMBOHASH_BASE + 0x10#32) (BitVec.ofNat 32 (c - 1)) 32,
     .write HW_COMBOHASH_BASE 1#32 32, .write (HW_COMBOHASH_BASE + 0x04#32) 0x5a#32 32]
  have hTrigOrd : HasOrderedMmio (mmioStepExec tr_s512_trig u5.mach.data.regs []).2 trig3 := by
    have hCm1 : u5.mach.data.regs.get .s9 + (-1 : Int64).toBitVec.setWidth 32 =
      BitVec.ofNat 32 (c - 1) := by
      rw [show u5.mach.data.regs.get .s9 = BitVec.ofNat 32 c from congrArg CalleeRegs.s9 hCal5]
      rcases ch_1to4_cases hCGe hCLe with h | h | h | h <;> rw [h] <;> decide
    have hLog : (mmioStepExec tr_s512_trig u5.mach.data.regs []).2 =
        [.write COMBOHASH_SFR_AR COMBOHASH_AR_START 32,
            .write COMBOHASH_SFR_FR COMBOHASH_FR_CLEAR_ALL 32,
         .write COMBOHASH_SFR_OPT3 COMBOHASH_OPT3_HASH_SWAP 32, .write COMBOHASH_SFR_CRFUNC 1#32 32,
         .write COMBOHASH_SFR_OPT1 (BitVec.ofNat 32 (c - 1)) 32,
         .write COMBOHASH_SFR_HOUT 0#32 32, .write COMBOHASH_SFR_MSG 0#32 32] := by
      dsimp only [tr_s512_trig, mmioStepExec, mmioAluOp]
      simp only [regFile_get_x0, regFile_get_set_same _ (by decide : Reg.a0 ≠ .x0),
        regFile_get_set_of_ne _ (by decide : Reg.a0 ≠ .s5),
        regFile_get_set_of_ne _ (by decide : Reg.a0 ≠ .s6),
        regFile_get_set_of_ne _ (by decide : Reg.a0 ≠ .s7),
        regFile_get_set_of_ne _ (by decide : Reg.a0 ≠ .s8), hCm1,
        show u5.mach.data.regs.get .s5 = 1#32 from (congrArg CalleeRegs.s5 hCal5).trans hS5,
        show u5.mach.data.regs.get .s6 = _ from (congrArg CalleeRegs.s6 hCal5).trans hS6,
        show u5.mach.data.regs.get .s7 = _ from (congrArg CalleeRegs.s7 hCal5).trans hS7,
        show u5.mach.data.regs.get .s8 = _ from (congrArg CalleeRegs.s8 hCal5).trans hS8]
    rw [hLog]
    exact ⟨[.write COMBOHASH_SFR_AR COMBOHASH_AR_START 32,
        .write COMBOHASH_SFR_FR COMBOHASH_FR_CLEAR_ALL 32,
        .write COMBOHASH_SFR_OPT3 COMBOHASH_OPT3_HASH_SWAP 32, .write COMBOHASH_SFR_CRFUNC 1#32 32],
      [.write COMBOHASH_SFR_HOUT 0#32 32, .write COMBOHASH_SFR_MSG 0#32 32], rfl,
      ⟨[.write COMBOHASH_SFR_AR COMBOHASH_AR_START 32,
        .write COMBOHASH_SFR_FR COMBOHASH_FR_CLEAR_ALL 32,
        .write COMBOHASH_SFR_OPT3 COMBOHASH_OPT3_HASH_SWAP 32], [], rfl, List.mem_cons_self ..⟩⟩
  have hLogApp : ∀ xs rf l, (mmioStepExec xs rf l).2 = (mmioStepExec xs rf []).2 ++ l := fun xs =>
    by
    induction xs with | nil => intros; rfl | cons hd rest ih =>
      intro rf l; cases hd with
      | alu => exact ih _ _
      | sw pc sz rs2 imm addr =>
        change (mmioStepExec rest rf (.write addr (rf.get rs2) 32 :: l)).2 =
          (mmioStepExec rest rf [.write addr (rf.get rs2) 32]).2 ++ l
        rw [ih _ (_ :: l), ih _ [_], List.append_assoc]; rfl
  let pfxC := (mmioStepExec tr_s512_cln u7b.mach.data.regs []).2 ++
    [.read COMBOHASH_SFR_FR (env.mmioRead u7.tick COMBOHASH_SFR_FR 32) 32] ++ pfxPoll ++
    (mmioStepExec tr_s512_trig u5.mach.data.regs []).2 ++ dmaEvs.reverse
  have hOrdChunk : HasOrderedMmio pfxC
    (combohashSha512ChunkWrites ((srcBytes.drop (128 * done)).take (128 * c)) c) := by
    have hDmaEq : dmaEvs = ((List.range (32 * c)).map fun j =>
        MmioEvent.write (HW_SEG_LKEY_MEM + 0x400#32 + BitVec.ofNat 32 (4 * j))
          (bytesU32LEAt ((srcBytes.drop (128 * done)).take (128 * c)) (4 * j)) 32) := by
      apply List.map_congr_left; intro j hj; rw [List.mem_range] at hj; dsimp only [chunkW, srcW]
      have h4j : 4 * j + 4 ≤ 128 * c := by
        rw [← Nat.mul_succ, show 128 * c = 4 * (32 * c) by rw [← Nat.mul_assoc]]
        exact Nat.mul_le_mul_left 4 (Nat.succ_le_of_lt hj)
      rw [bytesU32LEAt_drop_take srcBytes (128 * done) (128 * c) (4 * j) h4j,
          Nat.mul_add, ← Nat.mul_assoc]
    have hJ := hasOrderedMmio_append_pfx (a := (mmioStepExec tr_s512_cln u7b.mach.data.regs []).2 ++
      [.read COMBOHASH_SFR_FR (env.mmioRead u7.tick COMBOHASH_SFR_FR 32) 32] ++ pfxPoll)
      (hasOrderedMmio_join (hasOrderedMmio_rev_self dmaEvs) hTrigOrd)
    rw [show dmaEvs ++ trig3 =
      combohashSha512ChunkWrites ((srcBytes.drop (128 * done)).take (128 * c)) c by
        rw [hDmaEq]; rfl] at hJ
    simpa only [pfxC, List.append_assoc] using hJ
  have hM9 : ((CryptoRegionV2.word (spBase + 16#32) 12 ownW1).asSep ⋆
      ((CryptoRegionV2.word spBase 4 swLo').asSep ⋆
       ((CryptoRegionV2.word srcPtr (32 * nBlocks) srcW).asSep ⋆ frame))) u9.mach.data.dmem := by
    rw [hD9, hD8, hD7b, hD7, hD6, hSrcSp1, hSrcSp2]; dsimp only [chunkW, restMc] at hM5
    exact chSep hM5
  have hRdsC : ∀ a v w, MmioEvent.read a v w ∈ pfxC → a = COMBOHASH_SFR_FR := by
    intro a v w hm
    simp only [pfxC, List.mem_append, List.mem_singleton, List.mem_reverse] at hm
    rcases hm with (((hCln | hRd) | hPl) | hTr) | hDma
    · exact absurd hCln (mmioStepExec_no_read tr_s512_cln _ [] (fun _ _ _ h => by cases h) a v w)
    · exact (MmioEvent.read.inj hRd).1
    · obtain ⟨_, hEq⟩ := hPollRds _ hPl; exact (MmioEvent.read.inj hEq).1
    · exact absurd hTr (mmioStepExec_no_read tr_s512_trig _ [] (fun _ _ _ h => by cases h) a v w)
    · simp only [dmaEvs, List.mem_map] at hDma; rcases hDma with ⟨_, _, hEq⟩; cases hEq
  have hNoOpt2C : MmioEvent.write COMBOHASH_SFR_OPT2 4#32 32 ∉ pfxC := by
    intro hm
    simp only [pfxC, List.mem_append, List.mem_singleton, List.mem_reverse] at hm
    rcases hm with (((hCln | hRd) | hPl) | hTr) | hDma
    · dsimp only [tr_s512_cln, mmioStepExec, mmioAluOp] at hCln
      simp only [List.mem_cons, List.not_mem_nil, or_false, MmioEvent.write.injEq,
        regFile_get_set_of_ne _ (by decide : Reg.a0 ≠ .x0),
        regFile_get_set_of_ne _ (by decide : Reg.s0 ≠ .x0),
        regFile_get_set_of_ne _ (by decide : Reg.s2 ≠ .x0), regFile_get_x0] at hCln
      rcases hCln with ⟨_, hV, _⟩ | ⟨hA, _, _⟩
      · exact absurd hV (by decide)
      · exact absurd hA (by decide)
    · cases hRd
    · obtain ⟨_, hEq⟩ := hPollRds _ hPl; cases hEq
    · dsimp only [tr_s512_trig, mmioStepExec, mmioAluOp] at hTr
      simp only [List.mem_cons, List.not_mem_nil, or_false, MmioEvent.write.injEq] at hTr
      rcases hTr with ⟨hA, _, _⟩ | ⟨hA, _, _⟩ | ⟨hA, _, _⟩ | ⟨hA, _, _⟩ | ⟨hA, _, _⟩ |
        ⟨hA, _, _⟩ | ⟨hA, _, _⟩ <;> exact absurd hA (by decide)
    · simp only [dmaEvs, List.mem_map, List.mem_range] at hDma
      rcases hDma with ⟨j, hj, hEq⟩
      have hA := congrArg BitVec.toNat (MmioEvent.write.inj hEq).1
      have hBase : (HW_SEG_LKEY_MEM + 0x400#32).toNat = 0x4002_0400 := by decide
      have hOpt : COMBOHASH_SFR_OPT2.toNat = 0x4002_b014 := by decide
      have hj4 : 4 * j < 512 :=
        Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hj (by decide))
          (Nat.mul_le_mul_left 4 (Nat.mul_le_mul_left 32 hCLe))
      have hSum : 0x4002_0400 + 4 * j < 0x4002_b014 :=
        Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj4 _) (by decide)
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat, hBase, hOpt] at hA
      rw [Nat.mod_eq_of_lt (Nat.lt_trans hj4 (by decide)),
          Nat.mod_eq_of_lt (Nat.lt_trans hSum (by decide))] at hA
      exact Nat.ne_of_lt hSum hA
  refine ⟨_, u9, swLo', pfxC,
    (((((hB1.trans (boot0Steps_one hS2')).trans hBCap).trans hB4).trans hBMc).trans
      ((hBTrig.trans hBPoll).trans (((boot0Steps_one hS7b).trans hBCln).trans (boot0Steps_one
        hBr)))),
    by rw [hL9, hLog8, hLogApp, hLog7b, hLog7, hLog6, hLogApp, hLogMc, hL4, hL3]
       simp only [pfxC, List.append_assoc]; rfl,
    hOrdChunk, hRdsC, hNoOpt2C, hDoneCLe, hP9', by rw [hD9, hD8, hD7b, hD7, hD6]; exact hLy5, hM9,
    by rw [hR9, hReg8 .sp (by decide) (by decide) (by decide), hSp5], ?_⟩
  rw [hR9]; unfold rfCalleeRegs
  have hU := fun r h1 h2 h3 => hReg8 r h1 h2 h3
  have hD := fun {P : Prop} [Decidable P] (h : decide P = true) => of_decide_eq_true h
  congr 1
  · exact (hU .s1 (hD rfl) (hD rfl) (hD rfl)).trans ((congrArg CalleeRegs.s1 hCal5).trans hS1)
  · exact (hU .s3 (hD rfl) (hD rfl) (hD rfl)).trans ((congrArg CalleeRegs.s3 hCal5).trans hS3)
  · exact (hU .s5 (hD rfl) (hD rfl) (hD rfl)).trans ((congrArg CalleeRegs.s5 hCal5).trans hS5)
  · exact (hU .s6 (hD rfl) (hD rfl) (hD rfl)).trans ((congrArg CalleeRegs.s6 hCal5).trans hS6)
  · exact (hU .s7 (hD rfl) (hD rfl) (hD rfl)).trans ((congrArg CalleeRegs.s7 hCal5).trans hS7)
  · exact (hU .s8 (hD rfl) (hD rfl) (hD rfl)).trans ((congrArg CalleeRegs.s8 hCal5).trans hS8)
  · exact (hU .s10 (hD rfl) (hD rfl) (hD rfl)).trans ((congrArg CalleeRegs.s10 hCal5).trans hS10)
  · exact (hU .s11 (hD rfl) (hD rfl) (hD rfl)).trans ((congrArg CalleeRegs.s11 hCal5).trans hS11)

/-- Read-address-refined `combohash_sha512_compress_blocks` (`0x6001_3d22`): additionally certifies
that every `.read` event emitted during block compression targets `COMBOHASH_SFR_FR` (never the
digest window `HW_SEG_LKEY_MEM + 0x600..0x63f`). -/
theorem bao1xBoot0_combohash_sha512_compress_blocks_reads (env : MmioEnv 32)
    (st : MmioState 32) (frame : Mem 32 → Prop)
    (spBase srcPtr ra : BitVec 32) (nBlocks : Nat)
    (stackW : Nat → BitVec 32) (srcBytes : List UInt8)
    (hLayout : Bao1xMmioMemLayout st.mach.data.dmem) (hLive : CombohashDoneLiveness env)
    (hPc : st.mach.pc = pc64 PC_SHA512_COMPRESS_BLOCKS)
    (hSp : st.mach.data.regs.get .sp = spBase + 64#32)
    (hA0 : st.mach.data.regs.get .a0 = HW_COMBOHASH_BASE) (hA1 : st.mach.data.regs.get .a1 = srcPtr)
    (hA2 : st.mach.data.regs.get .a2 = BitVec.ofNat 32 nBlocks)
    (hRa : st.mach.data.regs.get .ra = ra) (hRaAl : ra.toNat % 2 = 0) (hNPos : 0 < nBlocks)
    (hSpAl : spBase.toNat % 4 = 0) (hSpSram : InSramSpan spBase 64)
    (hSrcAl : srcPtr.toNat % 4 = 0) (hSrcNoWrap : srcPtr.toNat + 128 * nBlocks < 2 ^ 32)
    (hSrcLen : srcBytes.length = 128 * nBlocks)
    (hMem : ((CryptoRegionV2.word spBase 16 stackW).asSep ⋆ Eq (srcBytes.At srcPtr) ⋆ frame)
      st.mach.data.dmem) :
    ∃ (k : Nat) (st' : MmioState 32) (stackW' : Nat → BitVec 32) (pfx : List (MmioEvent 32)),
      Boot0Steps env k st st' ∧ st'.mmioLog = pfx ++ st.mmioLog ∧
      HasOrderedMmio pfx (combohashPrefixWrites srcBytes) ∧
      (∀ a v w, MmioEvent.read a v w ∈ pfx → a = COMBOHASH_SFR_FR) ∧
      MmioEvent.write COMBOHASH_SFR_OPT2 4#32 32 ∉ pfx ∧
      st'.mach.pc = pc64 ra ∧ st'.mach.data.regs.get .sp = spBase + 64#32 ∧
      (∀ r ∈ rvCalleeSaved, st'.mach.data.regs.get r = st.mach.data.regs.get r) ∧
      Bao1xMmioMemLayout st'.mach.data.dmem ∧
      ((CryptoRegionV2.word spBase 16 stackW').asSep ⋆ Eq (srcBytes.At srcPtr) ⋆ frame)
        st'.mach.data.dmem := by
  have hT := chk_s512_tr; have hI := chk_s512_ins
  rw [(wordRegionV2_bytesU32LEAt srcPtr (32 * nBlocks) srcBytes
    (by rw [hSrcLen, ← Nat.mul_assoc])).symm] at hMem ⊢
  rw [wordRegionV2_split_at spBase 4 12 stackW (by decide),
      show BitVec.ofNat 32 (4 * 4) = 16#32 by decide] at hMem
  let rf0 := st.mach.data.regs
  let ownW1 : Nat → BitVec 32 := fun j =>
    if j == 1 then rf0.X25 else if j == 2 then rf0.X24 else if j == 3 then rf0.X23 else
    if j == 4 then rf0.X22 else if j == 5 then rf0.X21 else if j == 6 then rf0.X20 else
    if j == 7 then rf0.X19 else if j == 8 then rf0.X18 else if j == 9 then rf0.X9 else
    if j == 10 then rf0.X8 else if j == 11 then rf0.X1 else stackW (4 + j)
  let m0 : CryptoMemV2 :=
    ⟨.word (spBase + 16#32) 12 (fun i => stackW (4 + i)), .empty, .empty, .empty, .empty, .empty⟩
  let m1 : CryptoMemV2 := ⟨.word (spBase + 16#32) 12 ownW1, .empty, .empty, .empty, .empty, .empty⟩
  have hOwnAl := bv32_al_sram hSpSram (by decide : 16 ≤ 64) hSpAl (by decide)
  have hOwnSr := chSramSub hSpSram (by decide : 16 + 48 ≤ 64)
  have hOwnV : (CryptoRegionV2.word (spBase + 16#32) 12 (fun i => stackW (4 + i))).Valid :=
    ⟨hOwnAl, Nat.le_of_lt (bv32_nw_sram hSpSram (by decide : 16 + 48 ≤ 64))⟩
  let r0 := mkCryptoRegsV2 rf0 [(.sp, .ptr 0 (spBase + 16#32) 48#32)]
  have hAg0 : r0.agrees m0 rf0 := mkCryptoRegsV2_agrees m0 rf0 _ fun p hp => by
    simp only [List.mem_singleton] at hp; subst hp
    exact ⟨Reg.noConfusion, by dsimp only [RVal.eval]; rw [hSp, BitVec.add_assoc]; rfl, rfl⟩
  let restS := (CryptoRegionV2.word spBase 4 stackW).asSep ⋆
    ((CryptoRegionV2.word srcPtr (32 * nBlocks) (fun j => bytesU32LEAt srcBytes (4 * j))).asSep ⋆
      frame)
  obtain ⟨s1, hB1, hL1, hP1, hM1, _, hLy1, _, h1A0, h1A1, h1A2, _, _, _, _, _, _, _, h1Sp, h1Cal⟩ :=
    mc_seg_layout env tr_s512_sav hT.1 (frame := restS) hPc hAg0
      (cryptoMemV2_mk1_matches hOwnV (by dsimp only [restS]; exact chSep hMem))
      ⟨hOwnSr, trivial, trivial, trivial, trivial, trivial⟩ hLayout 0x60013d3a#32
      rf0.X10 rf0.X11 rf0.X12 rf0.X13 rf0.X14 rf0.X16 rf0.X17 rf0.X31 rf0.X8 rf0.X1
      (spBase + 16#32 + 0#32) (rfCalleeRegs rf0) m1 rfl
  let rf1 := s1.mach.data.regs
  obtain ⟨s2, hB2, hL2, hP2, hD2, _, _, _, _, _, _, _, _, _, _, h2Sp, h2Cal⟩ :=
    mc_alu_seg env tr_s512_pre hT.2.1 hP1 0x60013d54#32 (HW_SEG_LKEY_MEM + 0x400#32 - 1024#32)
      rf1.X11 rf1.X12 rf1.X13 rf1.X14 rf1.X16 rf1.X17 rf1.X31 (0#32 + rf1.X12) rf1.X1 rf1.X2
      ⟨0#32 + rf1.X12, 0#32 + rf1.X10, 0#32 + rf1.X11, HW_SEG_LKEY_MEM + 0x400#32, rf1.X20,
       1#32, COMBOHASH_OPT3_HASH_SWAP, COMBOHASH_FR_CLEAR_ALL, COMBOHASH_AR_START, rf1.X25,
       rf1.X26, rf1.X27⟩ rfl
  have hLoop : ∀ (fuel done : Nat) (s : MmioState 32) (swLo : Nat → BitVec 32),
      nBlocks - done ≤ fuel →
      Sha512LoopInv spBase srcPtr nBlocks ownW1 srcBytes frame rf0.X26 rf0.X27 done s swLo →
      ∃ k s' swLo' pfx, Boot0Steps env k s s' ∧ s'.mmioLog = pfx ++ s.mmioLog ∧
        HasOrderedMmio pfx (combohashPrefixWritesAux fuel (srcBytes.drop (128 * done))) ∧
        (∀ a v w, MmioEvent.read a v w ∈ pfx → a = COMBOHASH_SFR_FR) ∧
        MmioEvent.write COMBOHASH_SFR_OPT2 4#32 32 ∉ pfx ∧
        Sha512LoopInv spBase srcPtr nBlocks ownW1 srcBytes frame rf0.X26 rf0.X27 nBlocks
          s' swLo' := by
    intro fuel; induction fuel with
    | zero =>
      intro done s swLo hF hInv
      have hEq : done = nBlocks :=
        Nat.le_antisymm hInv.1 (Nat.sub_eq_zero_iff_le.mp (Nat.eq_zero_of_le_zero hF))
      subst done
      exact ⟨0, s, swLo, [], .refl _, rfl, trivial, (fun _ _ _ h => by cases h),
        (fun h => by cases h), hInv⟩
    | succ fuel' ih =>
      intro done s swLo hF hInv
      by_cases hDone : done < nBlocks
      · let c := min (nBlocks - done) 4
        have hCGe : 1 ≤ c := Nat.le_min.mpr ⟨Nat.sub_pos_of_lt hDone, by decide⟩
        obtain ⟨k1, s1', sw1, pfx1, hB1', hL1', hOrd1, hRds1, hNoO1, hInv1⟩ :=
          sha512_compress_burst env spBase srcPtr nBlocks done ownW1 swLo srcBytes frame rf0.X26
            rf0.X27 hLive hSpAl hSpSram hSrcAl hSrcNoWrap s hInv hDone
        have hRemLe : nBlocks - (done + c) ≤ fuel' := by
          rw [← Nat.sub_sub]; exact Nat.le_of_succ_le_succ (Nat.le_trans
            (Nat.le_trans (Nat.add_le_add_right (Nat.sub_le_sub_left hCGe _) 1)
              (Nat.le_of_eq (Nat.sub_add_cancel (Nat.sub_pos_of_lt hDone)))) hF)
        obtain ⟨k2, s2', sw2, pfx2, hB2', hL2', hOrd2, hRds2, hNoO2, hInv2⟩ :=
          ih (done + c) s1' sw1 hRemLe hInv1
        have hUnf : combohashPrefixWritesAux (fuel' + 1) (srcBytes.drop (128 * done)) =
            combohashSha512ChunkWrites ((srcBytes.drop (128 * done)).take (128 * c)) c ++
            combohashPrefixWritesAux fuel' (srcBytes.drop (128 * (done + c))) := by
          conv => lhs; unfold combohashPrefixWritesAux
          dsimp only [c]
          rw [List.length_drop, hSrcLen, ← Nat.mul_sub_left_distrib,
              Nat.mul_div_cancel_left _ (by decide : 0 < 128)]
          simp only [Nat.ne_of_gt (Nat.sub_pos_of_lt hDone), ↓reduceIte, List.drop_drop,
            ← Nat.mul_add]
        refine ⟨k1 + k2, s2', sw2, pfx2 ++ pfx1, hB1'.trans hB2',
          by rw [hL2', hL1', List.append_assoc],
          by rw [hUnf]; exact hasOrderedMmio_join hOrd1 hOrd2,
          fun a v w hm => (List.mem_append.mp hm).elim (hRds2 a v w) (hRds1 a v w),
          fun hm => (List.mem_append.mp hm).elim hNoO2 hNoO1, hInv2⟩
      · have hEq : done = nBlocks := Nat.le_antisymm hInv.1 (Nat.le_of_not_lt hDone)
        subst done
        have hRem0 : (srcBytes.drop (128 * nBlocks)).length / 128 = 0 := by
          rw [List.length_drop, hSrcLen, Nat.sub_self]
        exact ⟨0, s, swLo, [], .refl _, rfl,
          by unfold combohashPrefixWritesAux; simp only [hRem0, ↓reduceIte]; trivial,
          (fun _ _ _ h => by cases h), (fun h => by cases h), hInv⟩
  have hInv0 : Sha512LoopInv spBase srcPtr nBlocks ownW1 srcBytes frame rf0.X26 rf0.X27
      0 s2 stackW := by
    refine ⟨Nat.zero_le _, by simp [hNPos, hP2], hD2 ▸ hLy1, hD2 ▸ (cryptoMemV2_mk1_unmatch hM1).2,
      h2Sp.trans (h1Sp.trans (BitVec.add_zero _)), ?_⟩
    rw [h2Cal, BitVec.zero_add, BitVec.zero_add, BitVec.zero_add, Nat.sub_zero,
        show 128 * 0 = 0 from rfl, BitVec.add_zero,
        show rf1.X12 = BitVec.ofNat 32 nBlocks from h1A2.trans hA2,
        show rf1.X10 = HW_COMBOHASH_BASE from h1A0.trans hA0,
        show rf1.X11 = srcPtr from h1A1.trans hA1,
        show rf1.X20 = s2.mach.data.regs.X20 from (congrArg CalleeRegs.s4 h2Cal).symm,
        show rf1.X25 = s2.mach.data.regs.X25 from (congrArg CalleeRegs.s9 h2Cal).symm,
        show rf1.X26 = rf0.X26 from congrArg CalleeRegs.s10 h1Cal,
        show rf1.X27 = rf0.X27 from congrArg CalleeRegs.s11 h1Cal]
  obtain ⟨_, s3, swLo', pfx, hBL, hLL, hOrd, hRds, hNoOpt2, _, hP3, hLy3, hM3, hSp3, hCal3⟩ :=
    hLoop nBlocks 0 s2 stackW (Nat.sub_zero nBlocks ▸ Nat.le_refl nBlocks) hInv0
  simp only [Nat.lt_irrefl, ↓reduceIte] at hP3
  let rf3 := s3.mach.data.regs
  let r3 := mkCryptoRegsV2 rf3 [(.sp, .ptr 0 (spBase + 16#32) 0#32)]
  have hAg3 : r3.agrees m1 rf3 := mkCryptoRegsV2_agrees m1 _ _ fun p hp => by
    simp only [List.mem_singleton] at hp; subst hp
    exact ⟨Reg.noConfusion, by dsimp only [RVal.eval]; rw [hSp3, BitVec.add_zero], rfl⟩
  let restE := (CryptoRegionV2.word spBase 4 swLo').asSep ⋆
    ((CryptoRegionV2.word srcPtr (32 * nBlocks) (fun j => bytesU32LEAt srcBytes (4 * j))).asSep ⋆
      frame)
  obtain ⟨s4, hB4, hL4, hP4, _, _, hLy4, hD4Fn, _, _, _, _, _, _, _, _, _, h4Ra, h4Sp, h4Cal⟩ :=
    mc_seg_layout env tr_s512_ep hT.2.2.2.2.1 (frame := restE) hP3 hAg3
      (cryptoMemV2_mk1_matches ⟨hOwnAl, hOwnV.2⟩ hM3)
      ⟨hOwnSr, trivial, trivial, trivial, trivial, trivial⟩ hLy3 0x60013dc0#32
      rf3.X10 rf3.X11 rf3.X12 rf3.X13 rf3.X14 rf3.X16 rf3.X17 rf3.X31 rf0.X8 rf0.X1
      (spBase + 16#32 + 48#32)
      ⟨rf0.X8, rf0.X9, rf0.X18, rf0.X19, rf0.X20, rf0.X21, rf0.X22, rf0.X23, rf0.X24, rf0.X25,
       rf3.X26, rf3.X27⟩ m1 rfl
  obtain ⟨s5, hRet, hL5, hP5, hR5, hD5⟩ :=
    boot0Step_ret env hP4 (h4Ra.trans hRa) hRaAl hI.2.2.2.2.2.2
  have hOrdFin : HasOrderedMmio pfx (combohashPrefixWrites srcBytes) := by
    rwa [show combohashPrefixWritesAux nBlocks (srcBytes.drop (128 * 0)) =
      combohashPrefixWrites srcBytes by
      unfold combohashPrefixWrites; rw [show 128 * 0 = 0 from rfl, List.drop_zero, hSrcLen,
        Nat.mul_div_cancel_left _ (by decide : 0 < 128)]] at hOrd
  let stackW' : Nat → BitVec 32 := fun i => if i < 4 then swLo' i else ownW1 (i - 4)
  refine ⟨_, s5, stackW', pfx, ((hB1.trans hB2).trans hBL).trans (hB4.trans (boot0Steps_one hRet)),
    by rw [hL5, hL4, hLL, hL2, hL1], hOrdFin, hRds, hNoOpt2, hP5,
    by rw [hR5, h4Sp, BitVec.add_assoc]; rfl,
    calleeRegs_to_forall ((congrArg rfCalleeRegs hR5).trans (h4Cal.trans (by
      rw [show rf3.X26 = rf0.X26 from congrArg CalleeRegs.s10 hCal3,
          show rf3.X27 = rf0.X27 from congrArg CalleeRegs.s11 hCal3]; rfl))),
    hD5 ▸ hLy4,
    by rw [hD5, hD4Fn (by decide), wordRegionV2_split_at spBase 4 12 stackW' (by decide),
           show BitVec.ofNat 32 (4 * 4) = 16#32 by decide,
           wordRegionV2_congr spBase 4 stackW' swLo' (fun i hi => by simp [stackW', hi]),
           wordRegionV2_congr (spBase + 16#32) 12 (fun i => stackW' (4 + i)) ownW1
             (fun i _ => by simp [stackW', Nat.not_lt.mpr (Nat.le_add_right 4 i),
                 Nat.add_sub_cancel_left])]
       exact chSep hM3⟩

/-- **HEADLINE 2 — `combohash_sha512_compress_blocks` (`0x6001_3d22`, `62` insns, `<= std3`):** -/
theorem bao1xBoot0_combohash_sha512_compress_blocks_correct (env : MmioEnv 32)
    (st : MmioState 32) (frame : Mem 32 → Prop)
    (spBase srcPtr ra : BitVec 32) (nBlocks : Nat)
    (stackW : Nat → BitVec 32) (srcBytes : List UInt8)
    (hLayout : Bao1xMmioMemLayout st.mach.data.dmem) (hLive : CombohashDoneLiveness env)
    (hPc : st.mach.pc = pc64 PC_SHA512_COMPRESS_BLOCKS)
    (hSp : st.mach.data.regs.get .sp = spBase + 64#32)
    (hA0 : st.mach.data.regs.get .a0 = HW_COMBOHASH_BASE) (hA1 : st.mach.data.regs.get .a1 = srcPtr)
    (hA2 : st.mach.data.regs.get .a2 = BitVec.ofNat 32 nBlocks)
    (hRa : st.mach.data.regs.get .ra = ra) (hRaAl : ra.toNat % 2 = 0) (hNPos : 0 < nBlocks)
    (hSpAl : spBase.toNat % 4 = 0) (hSpSram : InSramSpan spBase 64)
    (hSrcAl : srcPtr.toNat % 4 = 0) (hSrcNoWrap : srcPtr.toNat + 128 * nBlocks < 2 ^ 32)
    (hSrcLen : srcBytes.length = 128 * nBlocks)
    (hMem : ((CryptoRegionV2.word spBase 16 stackW).asSep ⋆ Eq (srcBytes.At srcPtr) ⋆ frame)
      st.mach.data.dmem) :
    ∃ (k : Nat) (st' : MmioState 32) (stackW' : Nat → BitVec 32) (pfx : List (MmioEvent 32)),
      Boot0Steps env k st st' ∧ st'.mmioLog = pfx ++ st.mmioLog ∧
      HasOrderedMmio pfx (combohashPrefixWrites srcBytes) ∧
      st'.mach.pc = pc64 ra ∧ st'.mach.data.regs.get .sp = spBase + 64#32 ∧
      (∀ r ∈ rvCalleeSaved, st'.mach.data.regs.get r = st.mach.data.regs.get r) ∧
      Bao1xMmioMemLayout st'.mach.data.dmem ∧
      ((CryptoRegionV2.word spBase 16 stackW').asSep ⋆ Eq (srcBytes.At srcPtr) ⋆ frame)
        st'.mach.data.dmem := by
  obtain ⟨k, st', stackW', pfx, h1, h2, h3, _, _, h4, h5, h6, h7, h8⟩ :=
    bao1xBoot0_combohash_sha512_compress_blocks_reads env st frame spBase srcPtr ra nBlocks
      stackW srcBytes hLayout hLive hPc hSp hA0 hA1 hA2 hRa hRaAl hNPos hSpAl hSpSram
      hSrcAl hSrcNoWrap hSrcLen hMem
  exact ⟨k, st', stackW', pfx, h1, h2, h3, h4, h5, h6, h7, h8⟩

/-! ## 5a. General Zero-Fill `memset` (`0x6001_3dfc`, `35` insns) -/

private noncomputable def tr_ms_h1 : List (BitVec 32 × Nat × Operation) :=
  [(0x60013e02#32, 4, .SUB .a3 .x0 .a0), (0x60013e06#32, 4, .ANDI .a6 .a3 (.int64 3)),
   (0x60013e0a#32, 4, .ADD .a4 .a0 .a6)]
private noncomputable def tr_ms_h2 : List (BitVec 32 × Nat × Operation) :=
  [(0x60013e12#32, 2, .ADD .a5 .x0 .a6), (0x60013e14#32, 2, .ADD .a3 .x0 .a0)]
private noncomputable def tr_ms_w1 : List (BitVec 32 × Nat × Operation) :=
  [(0x60013e20#32, 4, .SUB .a2 .a2 .a6), (0x60013e24#32, 4, .ANDI .a3 .a2 (.int64 (-4))),
   (0x60013e28#32, 2, .ADD .a3 .a3 .a4)]
private noncomputable def tr_ms_w2 : List (BitVec 32 × Nat × Operation) :=
  [(0x60013e2e#32, 4, .ANDI .a6 .a1 (.int64 255)), (0x60013e32#32, 4, .LUI .a5 (.int64 4112)),
   (0x60013e36#32, 4, .ADDI .a5 .a5 (.int64 257)), (0x60013e3a#32, 4, .MUL .a5 .a6 .a5)]
private noncomputable def tr_ms_t1 : List (BitVec 32 × Nat × Operation) :=
  [(0x60013e46#32, 2, .ANDI .a2 .a2 (.int64 3)), (0x60013e48#32, 4, .ADD .a4 .a3 .a2)]
private noncomputable def tr_ms_sh : List (BitVec 32 × Nat × Operation) :=
  [(0x60013e5c#32, 2, .ADD .a3 .x0 .a0), (0x60013e5e#32, 4, .ADD .a4 .a0 .a2)]
private noncomputable def tr_ms_hb : List (BitVec 32 × Nat × Operation) :=
  [(0x60013e16#32, 4, .SB .a1 ⟨.a3, .int64 0⟩), (0x60013e1a#32, 2, .ADDI .a5 .a5 (.int64 (-1))),
   (0x60013e1c#32, 2, .ADDI .a3 .a3 (.int64 1))]
private noncomputable def tr_ms_tb : List (BitVec 32 × Nat × Operation) :=
  [(0x60013e50#32, 4, .SB .a1 ⟨.a3, .int64 0⟩), (0x60013e54#32, 2, .ADDI .a2 .a2 (.int64 (-1))),
   (0x60013e56#32, 2, .ADDI .a3 .a3 (.int64 1))]
private noncomputable def tr_ms_wl : List (BitVec 32 × Nat × Operation) :=
  [(0x60013e3e#32, 2, .SW .a5 ⟨.a4, .int64 0⟩), (0x60013e40#32, 2, .ADDI .a4 .a4 (.int64 4))]

private theorem chk_ms_tr :
    boot0CheckTrace [(0x60013dfc#32, 2, .ADDI .a3 .x0 (.int64 16))] ∧
    boot0CheckTrace tr_ms_h1 ∧ boot0CheckTrace tr_ms_h2 ∧ boot0CheckTrace tr_ms_w1 ∧
    boot0CheckTrace tr_ms_w2 ∧ boot0CheckTrace tr_ms_t1 ∧ boot0CheckTrace tr_ms_sh ∧
    boot0CheckTrace tr_ms_hb ∧ boot0CheckTrace tr_ms_tb ∧ boot0CheckTrace tr_ms_wl ∧
    boot0CheckTrace [(0x60013e66#32, 2, .JAL .x0 (.int64 (-12)))] := by decide
private theorem chk_ms_br :
    boot0FetchDecode 0x60013dfe#32 = some (4, ⟨.BLTU .a2 .a3 (.int64 94)⟩) ∧
    boot0FetchDecode 0x60013e0e#32 = some (4, ⟨.BGEU .a0 .a4 (.int64 18)⟩) ∧
    boot0FetchDecode 0x60013e1e#32 = some (2, ⟨.BNE .a5 .x0 (.int64 (-8))⟩) ∧
    boot0FetchDecode 0x60013e2a#32 = some (4, ⟨.BGEU .a4 .a3 (.int64 28)⟩) ∧
    boot0FetchDecode 0x60013e42#32 = some (4, ⟨.BLTU .a4 .a3 (.int64 (-4))⟩) ∧
    boot0FetchDecode 0x60013e4c#32 = some (4, ⟨.BGEU .a3 .a4 (.int64 14)⟩) ∧
    boot0FetchDecode 0x60013e58#32 = some (2, ⟨.BNE .a2 .x0 (.int64 (-8))⟩) ∧
    boot0FetchDecode 0x60013e5a#32 = some (2, ⟨.JALR .x0 .ra (.int64 0)⟩) ∧
    boot0FetchDecode 0x60013e62#32 = some (4, ⟨.BLTU .a0 .a4 (.int64 (-18))⟩) := by decide

private theorem memset_zero_byte_loop (env : MmioEnv 32) (isHead : Bool)
    (dst : BitVec 32) (len : Nat) (hSpan : InSramSpan dst len) (hLenPos : 0 < len)
    (frame : Mem 32 → Prop) (f0 : Nat → UInt8) (st : MmioState 32)
    (hLay : Bao1xMmioMemLayout st.mach.data.dmem)
    (hPc : st.mach.pc = pc64 (if isHead then 0x60013e16#32 else 0x60013e50#32))
    (hA1 : st.mach.data.regs.get .a1 = 0#32) (hA3 : st.mach.data.regs.get .a3 = dst)
    (hCnt : st.mach.data.regs.get (if isHead then .a5 else .a2) = BitVec.ofNat 32 len)
    (hMem : ((CryptoRegionV2.byte dst len f0).asSep ⋆ frame) st.mach.data.dmem) :
    ∃ k st', Boot0Steps env k st st' ∧
      st'.mach.pc = pc64 (if isHead then 0x60013e20#32 else 0x60013e5a#32) ∧
      st'.mmioLog = st.mmioLog ∧ Bao1xMmioMemLayout st'.mach.data.dmem ∧
      ((CryptoRegionV2.byte dst len (fun _ => 0)).asSep ⋆ frame) st'.mach.data.dmem ∧
      st'.mach.data.regs.get .a0 = st.mach.data.regs.get .a0 ∧ st'.mach.data.regs.get .a1 = 0#32 ∧
      (isHead = true → st'.mach.data.regs.get .a2 = st.mach.data.regs.get .a2) ∧
      st'.mach.data.regs.get .a4 = st.mach.data.regs.get .a4 ∧
      st'.mach.data.regs.get .a6 = st.mach.data.regs.get .a6 ∧
      st'.mach.data.regs.get .ra = st.mach.data.regs.get .ra ∧
      st'.mach.data.regs.get .sp = st.mach.data.regs.get .sp ∧
      rfCalleeRegs st'.mach.data.regs = rfCalleeRegs st.mach.data.regs := by
  have hT := chk_ms_tr; have hB := chk_ms_br
  have hNW : dst.toNat + len < 2 ^ 32 := ch_sram_nw hSpan
  have hLen32 : len < 2 ^ 32 := Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hNW
  let pcSb := if isHead then 0x60013e16#32 else 0x60013e50#32
  let pcEx := if isHead then 0x60013e20#32 else 0x60013e5a#32
  let cntR := if isHead then Reg.a5 else Reg.a2
  let trB := if isHead then tr_ms_hb else tr_ms_tb
  have hChkB : boot0CheckTrace trB := by
    cases isHead with | false => exact hT.2.2.2.2.2.2.2.2.1 | true => exact hT.2.2.2.2.2.2.2.1
  have hAux : ∀ rem cur f s, cur + rem = len → 0 < rem →
      Bao1xMmioMemLayout s.mach.data.dmem → s.mach.pc = pc64 pcSb →
      s.mach.data.regs.get .a1 = 0#32 → s.mach.data.regs.get .a3 = dst + BitVec.ofNat 32 cur →
      s.mach.data.regs.get cntR = BitVec.ofNat 32 rem →
      ((CryptoRegionV2.byte dst len f).asSep ⋆ frame) s.mach.data.dmem →
      ∃ k s', Boot0Steps env k s s' ∧ s'.mach.pc = pc64 pcEx ∧ s'.mmioLog = s.mmioLog ∧
        Bao1xMmioMemLayout s'.mach.data.dmem ∧
        ((CryptoRegionV2.byte dst len (fun j => if cur ≤ j ∧ j < cur + rem then 0 else f j)).asSep ⋆
          frame) s'.mach.data.dmem ∧
        s'.mach.data.regs.get .a0 = s.mach.data.regs.get .a0 ∧ s'.mach.data.regs.get .a1 = 0#32 ∧
        (isHead = true → s'.mach.data.regs.get .a2 = s.mach.data.regs.get .a2) ∧
        s'.mach.data.regs.get .a4 = s.mach.data.regs.get .a4 ∧
        s'.mach.data.regs.get .a6 = s.mach.data.regs.get .a6 ∧
        s'.mach.data.regs.get .ra = s.mach.data.regs.get .ra ∧
        s'.mach.data.regs.get .sp = s.mach.data.regs.get .sp ∧
        rfCalleeRegs s'.mach.data.regs = rfCalleeRegs s.mach.data.regs := by
    intro rem; induction rem with
    | zero => intro _ _ _ _ h0; exact absurd h0 (Nat.not_lt_zero _)
    | succ m ih =>
      intro cur f s hSum _ hL hP h1 h3 hC hM
      have hCurLt : cur < len := hSum ▸ Nat.lt_add_of_pos_right (Nat.succ_pos m)
      have hM1Lt32 : m + 1 < 2 ^ 32 := Nat.lt_of_le_of_lt (hSum ▸ Nat.le_add_left _ _) hLen32
      let off := BitVec.ofNat 32 cur
      have hOffN : off.toNat = cur := bv32_ofNat_toNat_lt _ (Nat.lt_trans hCurLt hLen32)
      let ms : CryptoMemV2 := ⟨.byte dst len f, .empty, .empty, .empty, .empty, .empty⟩
      let rs := mkCryptoRegsV2 s.mach.data.regs [(.a1, .val 0#32), (.a3, .ptr 0 dst off),
        (cntR, .val (BitVec.ofNat 32 (m + 1)))]
      have hAg : rs.agrees ms s.mach.data.regs := mkCryptoRegsV2_agrees ms _ _ fun p hp => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl
        · exact ⟨Reg.noConfusion, h1, trivial⟩
        · exact ⟨Reg.noConfusion, h3, rfl⟩
        · exact ⟨by cases isHead <;> exact Reg.noConfusion, hC, trivial⟩
      let fStep := fun j => if j == cur then UInt8.ofBitVec ((0#32 : BitVec 32).setWidth 8) else f j
      let rs1 :=
        (rs.set cntR (.val (BitVec.ofNat 32 (m + 1) + (-1 : Int64).toBitVec.setWidth 32))).set
        .a3 (.ptr 0 dst (off + (1 : Int64).toBitVec.setWidth 32))
      let ms1 := ms.set 0 (.byte dst len fStep)
      have hRun : cryptoSymTraceV2 trB ⟨pcSb, rs, ms⟩ =
          some ⟨if isHead then 0x60013e1e#32 else 0x60013e58#32, rs1, ms1⟩ := by
        cases isHead <;> dsimp only [trB, pcSb, cntR, rs1, ms1, fStep]
        · have hS1 := symV2_sb0_byte 4 .a1 .a3 0x60013e50#32 dst 0#32 0 len f off rs ms
            rfl rfl rfl (hOffN.symm ▸ hCurLt)
          rw [hOffN] at hS1
          exact symV2_cons rfl hS1 (symV2_cons rfl
            (symV2_addi_val 2 .a2 .a2 (-1) 0x60013e54#32 _ rs ms1 (by dsimp only [rs, cntR]; rfl))
            (symV2_cons rfl (symV2_addi_ptr 2 .a3 .a3 1 0x60013e56#32 dst off 0 _ ms1
              (by dsimp only [rs, cntR]; rfl)) rfl))
        · have hS1 := symV2_sb0_byte 4 .a1 .a3 0x60013e16#32 dst 0#32 0 len f off rs ms
            rfl rfl rfl (hOffN.symm ▸ hCurLt)
          rw [hOffN] at hS1
          exact symV2_cons rfl hS1 (symV2_cons rfl
            (symV2_addi_val 2 .a5 .a5 (-1) 0x60013e1a#32 _ rs ms1 (by dsimp only [rs, cntR]; rfl))
            (symV2_cons rfl (symV2_addi_ptr 2 .a3 .a3 1 0x60013e1c#32 dst off 0 _ ms1
              (by dsimp only [rs, cntR]; rfl)) rfl))
      obtain ⟨s1, hB1, hL1, ⟨hP1, hR1, hM1⟩, _, hLy1, _⟩ :=
        cryptoSymTraceV2_sound_layout env trB (cs := ⟨pcSb, rs, ms⟩) hChkB
          ⟨hP, hAg, cryptoMemV2_mk1_matches (Nat.le_of_lt hNW) hM⟩
          ⟨hSpan, trivial, trivial, trivial, trivial, trivial⟩ hL hRun
      dsimp only at hP1
      have hM1' := (cryptoMemV2_mk1_unmatch hM1).2
      have hCnt1 : s1.mach.data.regs.get cntR = BitVec.ofNat 32 m := by
        rw [(hR1 cntR).1]; change (rs1.get cntR).eval = _
        have hG : (rs1.get cntR).eval =
          BitVec.ofNat 32 (m + 1) + (-1 : Int64).toBitVec.setWidth 32 := by
          cases isHead <;> dsimp only [rs1, rs, cntR] <;> rfl
        rw [hG]; exact ch_bv32_add_neg1 hM1Lt32
      have hA3_1 : s1.mach.data.regs.get .a3 = dst + BitVec.ofNat 32 (cur + 1) := by
        rw [(hR1 .a3).1]; change dst + (off + (1 : Int64).toBitVec.setWidth 32) = _
        exact congrArg (dst + ·) (by
          dsimp only [off]; rw [show (1 : Int64).toBitVec.setWidth 32 = BitVec.ofNat 32 1 from rfl,
            ← BitVec.ofNat_add])
      have hBrDec : boot0FetchDecode (if isHead then 0x60013e1e#32 else 0x60013e58#32) =
          some (2, ⟨BrKind.bne.toOp cntR .x0 (-8)⟩) := by
        cases isHead with | false => exact hB.2.2.2.2.2.2.1 | true => exact hB.2.2.1
      obtain ⟨s2, hBr, hP2, hR2, hD2, hL2⟩ :=
        boot0Step_br_ex (env := env) .bne hP1 hBrDec (fun _ => by cases isHead <;> decide)
      have hBrEv : BrKind.bne.eval (s1.mach.data.regs.get cntR) (s1.mach.data.regs.get .x0) =
          decide (0 < m) := by
        rw [hCnt1, regFile_get_x0]; unfold BrKind.eval
        cases m with
        | zero => simp
        | succ m' =>
          simp [ch_ofNat_ne_zero (Nat.succ_pos m') (Nat.lt_trans (Nat.lt_succ_self _) hM1Lt32)]
      rw [hBrEv] at hP2
      have hCal1 : rfCalleeRegs s1.mach.data.regs = rfCalleeRegs s.mach.data.regs :=
        calleeRegs_rf_eq hR1 (by cases isHead <;> dsimp only [rs1, rs, cntR] <;> rfl)
      have hPr : ∀ r ∈ [Reg.a0, .a4, .a6, .ra, .sp],
          s2.mach.data.regs.get r = s.mach.data.regs.get r := fun r hr => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl|rfl|rfl|rfl|rfl <;>
          exact hR2 ▸ (hR1 _).1.trans (by cases isHead <;> dsimp only [rs1, rs, cntR] <;> rfl)
      have hPr1 : s2.mach.data.regs.get .a1 = 0#32 :=
        hR2 ▸ (hR1 .a1).1.trans (by cases isHead <;> dsimp only [rs1, rs, cntR] <;> rfl)
      have hPr2 : isHead = true → s2.mach.data.regs.get .a2 = s.mach.data.regs.get .a2 := fun hh =>
        by subst hh; exact hR2 ▸ (hR1 .a2).1.trans (by dsimp only [rs1, rs, cntR]; rfl)
      have hPr0 := hPr .a0 (by simp); have hPr4 := hPr .a4 (by simp)
      have hPr6 := hPr .a6 (by simp); have hPrRa := hPr .ra (by simp)
      have hPrSp := hPr .sp (by simp)
      cases m with
      | zero =>
        simp only [Nat.lt_irrefl, decide_false, Bool.false_eq_true, ↓reduceIte] at hP2
        have hPEx : s2.mach.pc = pc64 pcEx := hP2.trans (by cases isHead <;> decide)
        rw [byteRegionV2_congr dst len fStep (fun j => if cur ≤ j ∧ j < cur + 1 then 0 else f j)
          (fun j _ => ch_interval_one cur j 0 f)] at hM1'
        exact ⟨_, s2, hB1.trans (boot0Steps_one hBr), hPEx, hL2.trans hL1, hD2 ▸ hLy1, hD2 ▸ hM1',
          hPr0, hPr1, hPr2, hPr4, hPr6, hPrRa, hPrSp, hR2 ▸ hCal1⟩
      | succ m' =>
        simp only [Nat.zero_lt_succ, decide_true, ↓reduceIte] at hP2
        have hPBack : s2.mach.pc = pc64 pcSb := hP2.trans (by cases isHead <;> decide)
        have hSum' : cur + 1 + (m' + 1) = len := by rw [Nat.add_right_comm]; exact hSum
        obtain ⟨k2, s3, hB2, hP3, hL3, hLy3, hM3, h3_0, h3_1, h3_2, h3_4, h3_6, h3Ra, h3Sp,
            h3Cal⟩ :=
          ih (cur + 1) fStep s2 hSum' (Nat.succ_pos m') (hD2 ▸ hLy1) hPBack hPr1 (hR2 ▸ hA3_1)
            (hR2 ▸ hCnt1) (hD2 ▸ hM1')
        rw [byteRegionV2_congr dst len _ (fun j => if cur ≤ j ∧
            j < cur + (m' + 1 + 1) then 0 else f j)
          (fun j _ => by dsimp only [fStep]; exact ch_interval_step cur (m' + 1) j 0 f)] at hM3
        exact ⟨_, s3, (hB1.trans (boot0Steps_one hBr)).trans hB2, hP3, by rw [hL3, hL2, hL1], hLy3,
            hM3,
          h3_0.trans hPr0, h3_1, fun hh =>
            (h3_2 hh).trans (hPr2 hh), h3_4.trans hPr4, h3_6.trans hPr6,
          h3Ra.trans hPrRa, h3Sp.trans hPrSp, h3Cal.trans (hR2 ▸ hCal1)⟩
  obtain ⟨k, s', hB', hP', hL', hLy', hM', h0', h1', h2', h4', h6', hRa', hSp', hCal'⟩ :=
    hAux len 0 f0 st (Nat.zero_add len) hLenPos hLay hPc hA1
      (by rw [BitVec.add_zero]; exact hA3) hCnt hMem
  rw [byteRegionV2_congr dst len _ (fun _ => 0) (fun j hj => by simp [hj])] at hM'
  exact ⟨k, s', hB', hP', hL', hLy', hM', h0', h1', h2', h4', h6', hRa', hSp', hCal'⟩

private theorem memset_word_loop (env : MmioEnv 32) (baseW : BitVec 32) (nW : Nat)
    (hBaseWAl : baseW.toNat % 4 = 0) (hBaseWSr : InSramSpan baseW (4 * nW))
    (hMidNW : baseW.toNat + 4 * nW < 2 ^ 32) (restW : Mem 32 → Prop) :
    ∀ m i (w : Nat → BitVec 32) s, i + m = nW → 0 < m →
      Bao1xMmioMemLayout s.mach.data.dmem → s.mach.pc = pc64 0x60013e3e#32 →
      s.mach.data.regs.get .a4 = baseW + BitVec.ofNat 32 (4 * i) →
      s.mach.data.regs.get .a3 = baseW + BitVec.ofNat 32 (4 * nW) →
      s.mach.data.regs.get .a5 = 0#32 →
      ((CryptoRegionV2.word baseW nW w).asSep ⋆ restW) s.mach.data.dmem →
      ∃ k s', Boot0Steps env k s s' ∧ s'.mach.pc = pc64 0x60013e46#32 ∧ s'.mmioLog = s.mmioLog ∧
        Bao1xMmioMemLayout s'.mach.data.dmem ∧
        ((CryptoRegionV2.word baseW nW (fun j => if i ≤ j ∧ j < i + m then 0#32 else w j)).asSep ⋆
          restW) s'.mach.data.dmem ∧
        s'.mach.data.regs.get .a0 = s.mach.data.regs.get .a0 ∧
        s'.mach.data.regs.get .a1 = s.mach.data.regs.get .a1 ∧
        s'.mach.data.regs.get .a2 = s.mach.data.regs.get .a2 ∧
        s'.mach.data.regs.get .a3 = baseW + BitVec.ofNat 32 (4 * nW) ∧
        s'.mach.data.regs.get .ra = s.mach.data.regs.get .ra ∧
        s'.mach.data.regs.get .sp = s.mach.data.regs.get .sp ∧
        rfCalleeRegs s'.mach.data.regs = rfCalleeRegs s.mach.data.regs := by
  have hT := chk_ms_tr; have hB := chk_ms_br
  have h4nW32 : 4 * nW < 2 ^ 32 := Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hMidNW
  intro m; induction m with
  | zero => intro _ _ _ _ h0; exact absurd h0 (Nat.not_lt_zero _)
  | succ m' ih =>
    intro i w s hSum _ hL hP h4 h3 h5 hM
    have hiLt : i < nW := hSum ▸ Nat.lt_add_of_pos_right (Nat.succ_pos m')
    let off := BitVec.ofNat 32 (4 * i)
    have hOffN : off.toNat = 4 * i :=
      bv32_ofNat_toNat_lt _ (Nat.lt_trans (Nat.mul_lt_mul_of_pos_left hiLt (by decide)) h4nW32)
    let ms : CryptoMemV2 := ⟨.word baseW nW w, .empty, .empty, .empty, .empty, .empty⟩
    let rs := mkCryptoRegsV2 s.mach.data.regs [(.a4, .ptr 0 baseW off), (.a5, .val 0#32)]
    have hAg : rs.agrees ms s.mach.data.regs := mkCryptoRegsV2_agrees ms _ _ fun p hp => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl; exact ⟨Reg.noConfusion, h4, rfl⟩
      exact ⟨Reg.noConfusion, h5, trivial⟩
    let wStep := fun j => if j == i then 0#32 else w j; let ms1 := ms.set 0 (.word baseW nW wStep)
    have hRun : cryptoSymTraceV2 tr_ms_wl ⟨0x60013e3e#32, rs, ms⟩ =
        some ⟨0x60013e42#32, rs.set .a4 (.ptr 0 baseW (off + 4#32)), ms1⟩ := by
      have hS1 := symV2_sw0_word 2 .a5 .a4 0x60013e3e#32 baseW 0#32 0 nW w off rs ms rfl rfl rfl
        (hOffN.symm ▸ Nat.mul_mod_right 4 i)
        (hOffN.symm ▸ (Nat.mul_succ 4 i).symm ▸ Nat.mul_le_mul_left 4 (Nat.succ_le_of_lt hiLt))
      rw [hOffN, Nat.mul_div_cancel_left i (by decide : 0 < 4)] at hS1
      exact symV2_cons rfl hS1
        (symV2_cons rfl (symV2_addi_ptr 2 .a4 .a4 4 0x60013e40#32 baseW off 0 rs ms1 rfl) rfl)
    obtain ⟨u1, hBu1, hLu1, ⟨hPu1, hRu1, hMu1⟩, _, hLyu1, _⟩ :=
      cryptoSymTraceV2_sound_layout env tr_ms_wl (cs := ⟨0x60013e3e#32, rs, ms⟩)
        hT.2.2.2.2.2.2.2.2.2.1 ⟨hP, hAg, cryptoMemV2_mk1_matches ⟨hBaseWAl, Nat.le_of_lt hMidNW⟩ hM⟩
        ⟨hBaseWSr, trivial, trivial, trivial, trivial, trivial⟩ hL hRun
    dsimp only at hPu1
    have hMu1' := (cryptoMemV2_mk1_unmatch hMu1).2
    have h4u1 : u1.mach.data.regs.get .a4 = baseW + BitVec.ofNat 32 (4 * (i + 1)) := by
      rw [(hRu1 .a4).1]; change baseW + (off + 4#32) = _
      exact congrArg (baseW + ·) (by
        dsimp only [off]
        rw [show (4#32 : BitVec 32) = BitVec.ofNat 32 4 from rfl, ← BitVec.ofNat_add,
            ← Nat.mul_succ])
    have h3u1 : u1.mach.data.regs.get .a3 = baseW + BitVec.ofNat 32 (4 * nW) :=
      (hRu1 .a3).1.trans h3
    obtain ⟨u2, hBr, hLu2, hPu2, hRu2, hDu2⟩ := boot0Step_bltu env hPu1 hB.2.2.2.2.1 (by decide)
    have h4i1Le : 4 * (i + 1) ≤ 4 * nW := Nat.mul_le_mul_left 4 (Nat.succ_le_of_lt hiLt)
    rw [h4u1, h3u1, bv32_ult_add baseW _ _
      (Nat.lt_of_le_of_lt (Nat.add_le_add_left h4i1Le _) hMidNW) hMidNW] at hPu2
    have hCal1 := calleeRegs_rf_eq hRu1 rfl
    cases m' with
    | zero =>
      simp only [hSum, Nat.lt_irrefl, decide_false, Bool.false_eq_true, ↓reduceIte] at hPu2
      rw [wordRegionV2_congr baseW nW wStep (fun j => if i ≤ j ∧ j < i + 1 then 0#32 else w j)
        (fun j _ => ch_interval_one i j 0#32 w)] at hMu1'
      exact ⟨_, u2, hBu1.trans (boot0Steps_one hBr), hPu2, hLu2.trans hLu1, hDu2 ▸ hLyu1,
        hDu2 ▸ hMu1', hRu2 ▸ (hRu1 .a0).1, hRu2 ▸ (hRu1 .a1).1, hRu2 ▸ (hRu1 .a2).1, hRu2 ▸ h3u1,
        hRu2 ▸ (hRu1 .ra).1, hRu2 ▸ (hRu1 .sp).1, hRu2 ▸ hCal1⟩
    | succ m'' =>
      have hSum' : i + 1 + (m'' + 1) = nW := by rw [Nat.add_right_comm]; exact hSum
      have hi1Lt : i + 1 < nW := hSum' ▸ Nat.lt_add_of_pos_right (Nat.succ_pos m'')
      simp only [Nat.mul_lt_mul_of_pos_left hi1Lt (by decide : 0 < 4),
        decide_true, ↓reduceIte] at hPu2
      obtain ⟨_, u3, hBu2, hPu3, hLu3, hLyu3, hMu3, h3_0, h3_1, h3_2, h3_3, h3Ra, h3Sp, h3Cal⟩ :=
        ih (i + 1) wStep u2 hSum' (Nat.succ_pos m'') (hDu2 ▸ hLyu1) hPu2 (hRu2 ▸ h4u1)
          (hRu2 ▸ h3u1) (hRu2 ▸ (hRu1 .a5).1) (hDu2 ▸ hMu1')
      rw [wordRegionV2_congr baseW nW _ (fun j => if i ≤ j ∧
          j < i + (m'' + 1 + 1) then 0#32 else w j)
        (fun j _ => ch_interval_step i (m'' + 1) j 0#32 w)] at hMu3
      exact ⟨_, u3, (hBu1.trans (boot0Steps_one hBr)).trans hBu2, hPu3,
        by rw [hLu3, hLu2, hLu1], hLyu3, hMu3,
        h3_0.trans (hRu2 ▸ (hRu1 .a0).1), h3_1.trans (hRu2 ▸ (hRu1 .a1).1),
        h3_2.trans (hRu2 ▸ (hRu1 .a2).1), h3_3, h3Ra.trans (hRu2 ▸ (hRu1 .ra).1),
        h3Sp.trans (hRu2 ▸ (hRu1 .sp).1), h3Cal.trans (hRu2 ▸ hCal1)⟩

/-- General zero-fill `memset` (`0x6001_3dfc`, `35` insns, any alignment & any `n`). -/
theorem bao1xBoot0_memset_zero_bytes_correct (env : MmioEnv 32)
    (st : MmioState 32) (frame : Mem 32 → Prop)
    (dst ra : BitVec 32) (n : Nat) (initF : Nat → UInt8)
    (hLayout : Bao1xMmioMemLayout st.mach.data.dmem) (hPc : st.mach.pc = pc64 PC_MEMSET)
    (hA0 : st.mach.data.regs.get .a0 = dst) (hA1 : st.mach.data.regs.get .a1 = 0#32)
    (hA2 : st.mach.data.regs.get .a2 = BitVec.ofNat 32 n)
    (hRa : st.mach.data.regs.get .ra = ra) (hRaAl : ra.toNat % 2 = 0)
    (hSpan : InSramSpan dst n)
    (hMem : ((CryptoRegionV2.byte dst n initF).asSep ⋆ frame) st.mach.data.dmem) :
    ∃ (k : Nat) (st' : MmioState 32), Boot0Steps env k st st' ∧
      st'.mmioLog = st.mmioLog ∧ st'.mach.pc = pc64 ra ∧
      st'.mach.data.regs.get .a0 = dst ∧ st'.mach.data.regs.get .sp = st.mach.data.regs.get .sp ∧
      (∀ r ∈ rvCalleeSaved, st'.mach.data.regs.get r = st.mach.data.regs.get r) ∧
      Bao1xMmioMemLayout st'.mach.data.dmem ∧
      ((CryptoRegionV2.byte dst n (fun _ => 0)).asSep ⋆ frame) st'.mach.data.dmem := by
  have hT := chk_ms_tr; have hB := chk_ms_br; let rf0 := st.mach.data.regs
  have hNW : dst.toNat + n < 2 ^ 32 := ch_sram_nw hSpan
  have hN32 : n < 2 ^ 32 := Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hNW
  obtain ⟨s1, hB1, hL1, hP1, hD1, h1A0, h1A1, h1A2, h1A3, _, _, _, _, _, h1Ra, h1Sp, h1Cal⟩ :=
    mc_alu_seg env [(0x60013dfc#32, 2, .ADDI .a3 .x0 (.int64 16))] hT.1 hPc 0x60013dfe#32
      rf0.X10 rf0.X11 rf0.X12 16#32 rf0.X14 rf0.X16 rf0.X17 rf0.X31 rf0.X8 rf0.X1 rf0.X2
        (rfCalleeRegs rf0) rfl
  obtain ⟨s2, hS1, hL2, hP2, hR2, hD2⟩ := boot0Step_bltu env hP1 hB.1 (by decide)
  rw [show (s1.mach.data.regs.get .a2).ult (s1.mach.data.regs.get .a3) = decide (n < 16) by
    rw [h1A2.trans hA2, h1A3, BitVec.ult, bv32_ofNat_toNat_lt _ hN32]; rfl] at hP2
  by_cases hShort : n < 16
  · simp only [hShort, decide_true, ↓reduceIte] at hP2; let rf2 := s2.mach.data.regs
    obtain ⟨s3, hB3, hL3, hP3, hD3, h3A0, h3A1, h3A2, h3A3, h3A4, _, _, _, _, h3Ra, h3Sp, h3Cal⟩ :=
      mc_alu_seg env tr_ms_sh hT.2.2.2.2.2.2.1 hP2 0x60013e62#32 rf2.X10 rf2.X11 rf2.X12
        (0#32 + rf2.X10) (rf2.X10 +
            rf2.X12) rf2.X16 rf2.X17 rf2.X31 rf2.X8 rf2.X1 rf2.X2 (rfCalleeRegs rf2) rfl
    have h3A0' : s3.mach.data.regs.get .a0 = dst :=
      h3A0.trans ((congrArg (·.get .a0) hR2).trans (h1A0.trans hA0))
    have h3A4' : s3.mach.data.regs.get .a4 = dst + BitVec.ofNat 32 n := by
      rw [h3A4]; change s2.mach.data.regs.get .a0 + s2.mach.data.regs.get .a2 = _
      rw [hR2, h1A0.trans hA0, h1A2.trans hA2]
    obtain ⟨s4, hS3, hL4, hP4, hR4, hD4⟩ := boot0Step_bltu env hP3 hB.2.2.2.2.2.2.2.2 (by decide)
    rw [h3A0', h3A4', show dst.ult (dst + BitVec.ofNat 32 n) = decide (0 < n) by
      have := bv32_ult_add dst 0 n (Nat.add_zero dst.toNat ▸ dst.isLt) hNW
      rwa [BitVec.add_zero] at this] at hP4
    have h4A0 : s4.mach.data.regs.get .a0 = dst := (congrArg (·.get .a0) hR4).trans h3A0'
    have h4Ra : s4.mach.data.regs.get .ra = ra := (congrArg (·.get .ra) hR4).trans
      (h3Ra.trans ((congrArg (·.get .ra) hR2).trans (h1Ra.trans hRa)))
    have h4Sp : s4.mach.data.regs.get .sp = rf0.X2 := (congrArg (·.get .sp) hR4).trans
      (h3Sp.trans ((congrArg (·.get .sp) hR2).trans h1Sp))
    have h4Cal : rfCalleeRegs s4.mach.data.regs = rfCalleeRegs rf0 :=
      (congrArg rfCalleeRegs hR4).trans (h3Cal.trans ((congrArg rfCalleeRegs hR2).trans h1Cal))
    cases n with
    | zero =>
      simp only [Nat.lt_irrefl, decide_false, Bool.false_eq_true, ↓reduceIte] at hP4
      let rf4 := s4.mach.data.regs
      obtain ⟨s5, hB5, hL5, hP5, hD5, h5A0, _, _, _, _, _, _, _, _, h5Ra, h5Sp, h5Cal⟩ :=
        mc_alu_seg env [(0x60013e66#32, 2, .JAL .x0 (.int64 (-12)))] hT.2.2.2.2.2.2.2.2.2.2 hP4
          0x60013e5a#32 rf4.X10 rf4.X11 rf4.X12 rf4.X13 rf4.X14 rf4.X16 rf4.X17 rf4.X31 rf4.X8
          rf4.X1 rf4.X2 (rfCalleeRegs rf4) rfl
      obtain ⟨s6, hRet, hL6, hP6, hR6, hD6⟩ :=
        boot0Step_ret env hP5 (h5Ra.trans h4Ra) hRaAl hB.2.2.2.2.2.2.2.1
      refine ⟨_, s6,
        ((((hB1.trans (boot0Steps_one hS1)).trans hB3).trans (boot0Steps_one hS3)).trans hB5).trans
          (boot0Steps_one hRet), by rw [hL6, hL5, hL4, hL3, hL2, hL1], hP6,
        (congrArg (·.get .a0) hR6).trans (h5A0.trans h4A0),
        (congrArg (·.get .sp) hR6).trans (h5Sp.trans h4Sp),
        calleeRegs_to_forall ((congrArg rfCalleeRegs hR6).trans (h5Cal.trans h4Cal)),
        hD6 ▸ hD5 ▸ hD4 ▸ hD3 ▸ hD2 ▸ hD1 ▸ hLayout,
        by rw [hD6, hD5, hD4, hD3, hD2, hD1, byteRegionV2_congr dst 0 (fun _ => 0) initF
             (fun _ h => absurd h (Nat.not_lt_zero _))]; exact hMem⟩
    | succ n' =>
      simp only [Nat.zero_lt_succ, decide_true, ↓reduceIte] at hP4
      obtain ⟨_, s5, hBL, hP5, hL5, hLy5, hM5, h5A0, _, _, _, _, h5Ra, h5Sp, h5Cal⟩ :=
        memset_zero_byte_loop env false dst (n' + 1) hSpan (Nat.succ_pos n') frame initF s4
          (hD4 ▸ hD3 ▸ hD2 ▸ hD1 ▸ hLayout) hP4
          ((congrArg (·.get .a1) hR4).trans
            (h3A1.trans ((congrArg (·.get .a1) hR2).trans (h1A1.trans hA1))))
          ((congrArg (·.get .a3) hR4).trans (h3A3.trans (BitVec.zero_add _ |>.trans
            ((congrArg (·.get .a0) hR2).trans (h1A0.trans hA0)))))
          (by simp only [Bool.false_eq_true, ↓reduceIte]
              exact (congrArg (·.get .a2) hR4).trans
                (h3A2.trans ((congrArg (·.get .a2) hR2).trans (h1A2.trans hA2))))
          (hD4 ▸ hD3 ▸ hD2 ▸ hD1 ▸ hMem)
      obtain ⟨s6, hRet, hL6, hP6, hR6, hD6⟩ :=
        boot0Step_ret env hP5 (h5Ra.trans h4Ra) hRaAl hB.2.2.2.2.2.2.2.1
      refine ⟨_, s6,
        ((((hB1.trans (boot0Steps_one hS1)).trans hB3).trans (boot0Steps_one hS3)).trans hBL).trans
          (boot0Steps_one hRet), by rw [hL6, hL5, hL4, hL3, hL2, hL1], hP6,
        (congrArg (·.get .a0) hR6).trans (h5A0.trans h4A0),
        (congrArg (·.get .sp) hR6).trans (h5Sp.trans h4Sp),
        calleeRegs_to_forall ((congrArg rfCalleeRegs hR6).trans (h5Cal.trans h4Cal)),
        hD6 ▸ hLy5, hD6 ▸ hM5⟩
  · simp only [hShort, decide_false, Bool.false_eq_true, ↓reduceIte] at hP2
    let rf2 := s2.mach.data.regs
    have hGe16 : 16 ≤ n := Nat.le_of_not_lt hShort
    let head : Nat := (4 - dst.toNat % 4) % 4; let remN : Nat := n - head
    let nW : Nat := remN / 4; let tail : Nat := remN % 4
    have hHeadLt4 : head < 4 := Nat.mod_lt _ (by decide)
    have hHeadLe : head ≤ n := Nat.le_trans (Nat.le_of_lt hHeadLt4) (Nat.le_trans (by decide) hGe16)
    have hHeadRem : head + remN = n := Nat.add_sub_cancel' hHeadLe
    have h4nWTail : 4 * nW + tail = remN := Nat.div_add_mod remN 4
    have hHead32 : head < 2 ^ 32 := Nat.lt_trans hHeadLt4 (by decide)
    have hRem32 : remN < 2 ^ 32 := Nat.lt_of_le_of_lt (Nat.sub_le n head) hN32
    have hTail32 : tail < 2 ^ 32 := Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide)
    have hHead4nWLe : head + 4 * nW ≤ n :=
      hHeadRem ▸ Nat.add_le_add_left (h4nWTail ▸ Nat.le_add_right _ _) head
    have hHeadAllEq : head + 4 * nW + tail = n := by rw [Nat.add_assoc, h4nWTail, hHeadRem]
    have hHeadBv : (0#32 - dst) &&& 3#32 = BitVec.ofNat 32 head := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_and, show (3#32 : BitVec 32).toNat = 2 ^ 2 - 1 from rfl,
        Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_sub, BitVec.toNat_zero,
        bv32_ofNat_toNat_lt _ hHead32, Nat.add_zero,
        Nat.mod_mod_of_dvd _ (by decide : 2 ^ 2 ∣ 2 ^ 32)]
      have hdm := (Nat.div_add_mod dst.toNat 4).symm
      have hq : dst.toNat / 4 < 2 ^ 30 := Nat.div_lt_of_lt_mul dst.isLt
      have hrem4 : dst.toNat % 4 ≤ 4 := Nat.le_of_lt (Nat.mod_lt _ (by decide))
      dsimp only [head]
      generalize dst.toNat / 4 = q at hdm hq; generalize dst.toNat % 4 = r at hdm hrem4 ⊢
      have hsub : 2 ^ 32 - dst.toNat = (2 ^ 30 - 1 - q) * 4 + (4 - r) :=
        (Nat.eq_sub_of_add_eq (by
          rw [hdm, Nat.add_assoc, Nat.add_left_comm (4 - r), Nat.sub_add_cancel hrem4,
              Nat.add_comm (4 * q) 4, ← Nat.add_assoc, Nat.add_right_comm _ 4 (4 * q),
              Nat.mul_comm 4 q, ← Nat.add_mul,
              Nat.sub_add_cancel (Nat.le_sub_one_of_lt hq)])).symm
      rw [hsub, show (2 ^ 2 : Nat) = 4 from rfl, Nat.mul_add_mod_self_right]
    obtain ⟨s3, hB3, hL3, hP3, hD3, h3A0, h3A1, h3A2, _, h3A4, h3A6, _, _, _, h3Ra, h3Sp, h3Cal⟩ :=
      mc_alu_seg env tr_ms_h1 hT.2.1 hP2 0x60013e0e#32 rf2.X10 rf2.X11 rf2.X12 (0#32 - rf2.X10)
        (rf2.X10 + ((0#32 - rf2.X10) &&& 3#32)) ((0#32 - rf2.X10) &&& 3#32)
        rf2.X17 rf2.X31 rf2.X8 rf2.X1 rf2.X2 (rfCalleeRegs rf2) rfl
    have h3A0' := h3A0.trans ((congrArg (·.get .a0) hR2).trans (h1A0.trans hA0))
    have h3A1' := h3A1.trans ((congrArg (·.get .a1) hR2).trans (h1A1.trans hA1))
    have h3A2' := h3A2.trans ((congrArg (·.get .a2) hR2).trans (h1A2.trans hA2))
    have h3Ra' := h3Ra.trans ((congrArg (·.get .ra) hR2).trans (h1Ra.trans hRa))
    have h3Sp' := h3Sp.trans ((congrArg (·.get .sp) hR2).trans h1Sp)
    have h3Cal' := h3Cal.trans ((congrArg rfCalleeRegs hR2).trans h1Cal)
    have h3A6' : s3.mach.data.regs.get .a6 = BitVec.ofNat 32 head := by
      rw [h3A6]; change (0#32 - s2.mach.data.regs.get .a0) &&& 3#32 = _
      rw [hR2, h1A0.trans hA0]; exact hHeadBv
    have h3A4' : s3.mach.data.regs.get .a4 = dst + BitVec.ofNat 32 head := by
      rw [h3A4]
      change s2.mach.data.regs.get .a0 + ((0#32 - s2.mach.data.regs.get .a0) &&& 3#32) = _
      rw [hR2, h1A0.trans hA0, hHeadBv]
    obtain ⟨s4, hS3, hL4, hP4, hR4, hD4⟩ := boot0Step_bgeu env hP3 hB.2.1 (by decide)
    have hDstHeadNW : dst.toNat + head < 2 ^ 32 :=
      Nat.lt_of_le_of_lt (Nat.add_le_add_left hHeadLe _) hNW
    rw [h3A0', h3A4', show dst.ult (dst + BitVec.ofNat 32 head) = decide (0 < head) by
      have := bv32_ult_add dst 0 head (Nat.add_zero dst.toNat ▸ dst.isLt) hDstHeadNW
      rwa [BitVec.add_zero] at this] at hP4
    have hSpH := byteRegionV2_split_at dst head remN initF (hHeadRem.symm ▸ Nat.le_of_lt hN32)
    rw [hHeadRem] at hSpH
    have hSpT := byteRegionV2_split_at (dst + BitVec.ofNat 32 head) (4 * nW) tail
      (fun i => initF (head + i)) (h4nWTail.symm ▸ Nat.le_of_lt hRem32)
    rw [h4nWTail] at hSpT
    let midSep :=
      (CryptoRegionV2.byte (dst + BitVec.ofNat 32 head) (4 * nW) (fun i => initF (head + i))).asSep
    let tailSep := (CryptoRegionV2.byte (dst + BitVec.ofNat 32 head + BitVec.ofNat 32 (4 * nW)) tail
      (fun i => initF (head + (4 * nW + i)))).asSep
    have hM4Sp : ((CryptoRegionV2.byte dst head initF).asSep ⋆ (midSep ⋆ tailSep ⋆
        frame)) s4.mach.data.dmem := by
      rw [hD4, hD3, hD2, hD1]; rw [hSpH, hSpT] at hMem; dsimp only [midSep, tailSep]
      exact chSep hMem
    have hHeadDone : ∃ kH s5, Boot0Steps env kH s4 s5 ∧ s5.mach.pc = pc64 0x60013e20#32 ∧
        s5.mmioLog = st.mmioLog ∧ Bao1xMmioMemLayout s5.mach.data.dmem ∧
        ((CryptoRegionV2.byte dst head (fun _ => 0)).asSep ⋆ (midSep ⋆ tailSep ⋆
            frame)) s5.mach.data.dmem ∧
        s5.mach.data.regs.get .a0 = dst ∧ s5.mach.data.regs.get .a1 = 0#32 ∧
        s5.mach.data.regs.get .a2 = BitVec.ofNat 32 n ∧
        s5.mach.data.regs.get .a4 = dst + BitVec.ofNat 32 head ∧
        s5.mach.data.regs.get .a6 = BitVec.ofNat 32 head ∧
        s5.mach.data.regs.get .ra = ra ∧ s5.mach.data.regs.get .sp = rf0.X2 ∧
        rfCalleeRegs s5.mach.data.regs = rfCalleeRegs rf0 := by
      by_cases hh : 0 < head
      · simp only [hh, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hP4
        let rf4 := s4.mach.data.regs
        obtain ⟨_, h1, hBh1, hLh1, hPh1, hRh1, hDh1, hEqh1⟩ := symV2_alu_ckpt env tr_ms_h2 hT.2.2.1
          (fun cs => (cs.pc, cs.mem, (cs.regs.get .a0).eval, (cs.regs.get .a1).eval,
            (cs.regs.get .a2).eval, (cs.regs.get .a3).eval, (cs.regs.get .a4).eval,
            (cs.regs.get .a5).eval, (cs.regs.get .a6).eval, (cs.regs.get .ra).eval,
            (cs.regs.get .sp).eval, getCalleeRegs cs.regs))
          (0x60013e16#32, mEmpty, rf4.X10, rf4.X11, rf4.X12, 0#32 + rf4.X10, rf4.X14,
            0#32 + rf4.X16, rf4.X16, rf4.X1, rf4.X2, rfCalleeRegs rf4) hP4 rfl
        simp only [Prod.mk.injEq] at hEqh1
        rcases hEqh1 with ⟨ehPc, ehM, eh0, eh1, eh2, eh3, eh4, eh5, eh6, ehRa, ehSp, ehCal⟩
        have hDh1' := hDh1 ehM
        obtain ⟨kL, s5, hBL, hP5, hL5, hLy5, hM5, h5_0, h5_1, h5_2, h5_4, h5_6, h5Ra, h5Sp,
            h5Cal⟩ :=
          memset_zero_byte_loop env true dst head
            ⟨hSpan.1, Nat.le_trans (Nat.add_le_add_left hHeadLe _) hSpan.2⟩ hh _ initF h1
            (hDh1' ▸ hD4 ▸ hD3 ▸ hD2 ▸ hD1 ▸ hLayout) (hPh1.trans (congrArg pc64 ehPc))
            (by rw [(hRh1 .a1).1, eh1]; change s4.mach.data.regs.get .a1 = _; rw [hR4]; exact h3A1')
            (by rw [(hRh1 .a3).1, eh3,
                BitVec.zero_add]; change s4.mach.data.regs.get .a0 = _; rw [hR4]; exact h3A0')
            (by simp only [↓reduceIte]; rw [(hRh1 .a5).1, eh5,
                BitVec.zero_add]; change s4.mach.data.regs.get .a6 = _; rw [hR4]; exact h3A6')
            (hDh1' ▸ hM4Sp)
        exact ⟨_, s5, hBh1.trans hBL, hP5, by rw [hL5, hLh1, hL4, hL3, hL2, hL1], hLy5, hM5,
          h5_0.trans ((hRh1 .a0).1.trans (eh0.trans ((congrArg (·.get .a0) hR4).trans h3A0'))),
          h5_1, (h5_2 rfl).trans
            ((hRh1 .a2).1.trans (eh2.trans ((congrArg (·.get .a2) hR4).trans h3A2'))),
          h5_4.trans ((hRh1 .a4).1.trans (eh4.trans ((congrArg (·.get .a4) hR4).trans h3A4'))),
          h5_6.trans ((hRh1 .a6).1.trans (eh6.trans ((congrArg (·.get .a6) hR4).trans h3A6'))),
          h5Ra.trans ((hRh1 .ra).1.trans (ehRa.trans ((congrArg (·.get .ra) hR4).trans h3Ra'))),
          h5Sp.trans ((hRh1 .sp).1.trans (ehSp.trans ((congrArg (·.get .sp) hR4).trans h3Sp'))),
          h5Cal.trans ((calleeRegs_rf_eq hRh1 ehCal).trans
            ((congrArg rfCalleeRegs hR4).trans h3Cal'))⟩
      · simp only [hh, decide_false, Bool.not_false, ↓reduceIte] at hP4
        have hH0 : head = 0 := Nat.eq_zero_of_not_pos hh
        exact ⟨0, s4, .refl _, hP4, by rw [hL4, hL3, hL2, hL1], hD4 ▸ hD3 ▸ hD2 ▸ hD1 ▸ hLayout,
          by rw [byteRegionV2_congr dst head (fun _ => 0) initF
               (fun _ hj => absurd (hH0 ▸ hj) (Nat.not_lt_zero _))]; exact hM4Sp,
          hR4 ▸ h3A0', hR4 ▸ h3A1', hR4 ▸ h3A2', hR4 ▸ h3A4', hR4 ▸ h3A6', hR4 ▸ h3Ra', hR4 ▸ h3Sp',
            hR4 ▸ h3Cal'⟩
    obtain ⟨_, s5, hBH, hP5, hL5, hLy5, hM5, h5A0, h5A1, h5A2, h5A4, h5A6, h5Ra, h5Sp, h5Cal⟩ :=
      hHeadDone
    let rf5 := s5.mach.data.regs
    obtain ⟨s6, hB6, hL6, hP6, hD6, h6A0, h6A1, h6A2, h6A3, h6A4, _, _, _, _, h6Ra, h6Sp, h6Cal⟩ :=
      mc_alu_seg env tr_ms_w1 hT.2.2.2.1 hP5 0x60013e2a#32 rf5.X10 rf5.X11 (rf5.X12 - rf5.X16)
        (((rf5.X12 - rf5.X16) &&& (-4 : Int64).toBitVec.setWidth 32) +
            rf5.X14) rf5.X14 rf5.X16 rf5.X17 rf5.X31
        rf5.X8 rf5.X1 rf5.X2 (rfCalleeRegs rf5) rfl
    have hSubRem : BitVec.ofNat 32 n - BitVec.ofNat 32 head = BitVec.ofNat 32 remN :=
      ch_bv32_sub_ofNat hHeadLe hN32
    have hAnd4 : BitVec.ofNat 32 remN &&& (-4 : Int64).toBitVec.setWidth 32 =
      BitVec.ofNat 32 (4 * nW) := by
      rw [show ((-4 : Int64).toBitVec.setWidth 32 : BitVec 32) = ~~~3#32 by decide]
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, hi, decide_true, Bool.true_and,
        BitVec.getLsbD_ofNat, Nat.testBit_eq_decide_div_mod_eq]
      by_cases hi2 : i < 2
      · rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp hi2) with rfl | h0
        · simp [show (4 * nW) / 2 % 2 = 0 by
            rw [show 4 * nW = 2 * (2 * nW) by rw [← Nat.mul_assoc],
                Nat.mul_div_cancel_left _ (by decide : 0 < 2), Nat.mul_mod_right]]
        · obtain rfl : i = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ h0)
          simp [show (4 * nW) % 2 = 0 by
            rw [show 4 * nW = 2 * (2 * nW) by rw [← Nat.mul_assoc], Nat.mul_mod_right]]
      · have hiGe2 : 2 ≤ i := Nat.le_of_not_lt hi2
        rw [Nat.div_eq_of_lt (Nat.lt_of_lt_of_le (by decide : 3 < 2 ^ 2)
              (Nat.pow_le_pow_right (by decide) hiGe2)),
            show 2 ^ i = 4 * 2 ^ (i - 2) by
              rw [show (4 : Nat) = 2 ^ 2 from rfl, ← Nat.pow_add, Nat.add_sub_cancel' hiGe2],
            ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul,
            Nat.mul_div_cancel_left _ (by decide : 0 < 4)]
        simp only [Nat.zero_mod, show (0 = 1) ↔ False by decide, decide_false, Bool.not_false,
          Bool.and_true]; dsimp only [nW]
    have h6A2' : s6.mach.data.regs.get .a2 = BitVec.ofNat 32 remN := by
      rw [h6A2]; change rf5.get .a2 - rf5.get .a6 = _; rw [h5A2, h5A6, hSubRem]
    have h6A3' : s6.mach.data.regs.get .a3 =
      dst + BitVec.ofNat 32 head + BitVec.ofNat 32 (4 * nW) := by
      rw [h6A3]; change ((rf5.get .a2 - rf5.get .a6) &&& _) + rf5.get .a4 = _
      rw [h5A2, h5A6, h5A4, hSubRem, hAnd4, BitVec.add_comm]
    let baseW := dst + BitVec.ofNat 32 head
    have hNWPos : 0 < nW :=
      Nat.div_pos (Nat.le_sub_of_add_le (Nat.le_trans
        (Nat.le_trans (Nat.add_le_add_left (Nat.le_of_lt hHeadLt4) 4) (by decide)) hGe16))
        (by decide)
    have hMidNW : baseW.toNat + 4 * nW < 2 ^ 32 := bv32_nw_sram hSpan hHead4nWLe
    obtain ⟨s7, hS6, hL7, hP7, hR7, hD7⟩ := boot0Step_bgeu env hP6 hB.2.2.2.1 (by decide)
    rw [h6A4.trans h5A4, h6A3',
        show baseW.ult (baseW + BitVec.ofNat 32 (4 * nW)) = decide (0 < 4 * nW) by
      have := bv32_ult_add baseW 0 (4 * nW) (Nat.add_zero baseW.toNat ▸ baseW.isLt) hMidNW
      rwa [BitVec.add_zero] at this] at hP7
    simp only [Nat.mul_pos (by decide : 0 < 4) hNWPos, decide_true, Bool.not_true,
        Bool.false_eq_true, ↓reduceIte] at hP7
    let rf7 := s7.mach.data.regs
    obtain ⟨_, s8, hB8, hL8, hP8, hR8, hD8, hEq8⟩ := symV2_alu_ckpt env tr_ms_w2 hT.2.2.2.2.1
      (fun cs => (cs.pc, cs.mem, (cs.regs.get .a0).eval, (cs.regs.get .a1).eval,
        (cs.regs.get .a2).eval, (cs.regs.get .a3).eval, (cs.regs.get .a4).eval,
        (cs.regs.get .a5).eval, (cs.regs.get .ra).eval, (cs.regs.get .sp).eval,
        getCalleeRegs cs.regs))
      (0x60013e3e#32, mEmpty, rf7.X10, rf7.X11, rf7.X12, rf7.X13, rf7.X14,
        (rf7.X11 &&& 255#32) * (0x1010000#32 + 257#32), rf7.X1, rf7.X2, rfCalleeRegs rf7) hP7 rfl
    simp only [Prod.mk.injEq] at hEq8
    rcases hEq8 with ⟨e8Pc, e8M, e80, e81, e82, e83, e84, e85, e8Ra, e8Sp, e8Cal⟩
    have hD8' := hD8 e8M
    have hBaseWAl : baseW.toNat % 4 = 0 := by
      have hTo := bv32_add_toNat_noWrap dst (BitVec.ofNat 32 head)
        (by rw [bv32_ofNat_toNat_lt _ hHead32]; exact hDstHeadNW)
      rw [bv32_ofNat_toNat_lt _ hHead32] at hTo
      rw [show baseW.toNat = dst.toNat + head from hTo, Nat.add_mod]; dsimp only [head]
      rcases ch_lt4_cases (Nat.mod_lt dst.toNat (by decide)) with h | h | h | h <;>
        rw [h] <;> decide
    have hBaseWSr : InSramSpan baseW (4 * nW) := chSramSub hSpan hHead4nWLe
    let initW : Nat → BitVec 32 := fun j =>
      bytesU32LEAt ((List.range (4 * nW)).map fun i => initF (head + i)) (4 * j)
    let restW := (CryptoRegionV2.byte dst head (fun _ => 0)).asSep ⋆ tailSep ⋆ frame
    have hM8W : ((CryptoRegionV2.word baseW nW initW).asSep ⋆ restW) s8.mach.data.dmem := by
      rw [hD8', hD7, hD6]; dsimp only [midSep] at hM5
      rw [byte_eq_word_bytesU32LEAt baseW nW (fun i => initF (head + i))] at hM5
      dsimp only [restW, initW]; exact chSep hM5
    obtain ⟨_, s9, hBW, hP9, hL9, hLy9, hM9, h9A0, h9A1, h9A2, h9A3, h9Ra, h9Sp, h9Cal⟩ :=
      memset_word_loop env baseW nW hBaseWAl hBaseWSr hMidNW restW nW 0 initW s8
        (Nat.zero_add nW) hNWPos (hD8' ▸ hD7 ▸ hD6 ▸ hLy5) (hP8.trans (congrArg pc64 e8Pc))
        ((hR8 .a4).1.trans (e84.trans ((congrArg (·.get .a4) hR7).trans
          ((h6A4.trans h5A4).trans (BitVec.add_zero _).symm))))
        ((hR8 .a3).1.trans (e83.trans ((congrArg (·.get .a3) hR7).trans h6A3')))
        (by rw [(hR8 .a5).1, e85]; change (s7.mach.data.regs.get .a1 &&& 255#32) * _ = _
            rw [hR7, h6A1.trans h5A1]; decide) hM8W
    rw [wordRegionV2_congr baseW nW _ (fun _ => 0#32) (fun j hj => by simp [hj]),
        word_zero_eq_byte_zero baseW nW] at hM9
    let rf9 := s9.mach.data.regs
    obtain ⟨s10, hB10, hL10, hP10, hD10, h10A0, h10A1, h10A2, h10A3, h10A4, _, _, _, _, h10Ra,
        h10Sp, h10Cal⟩ :=
      mc_alu_seg env tr_ms_t1 hT.2.2.2.2.2.1 hP9 0x60013e4c#32 rf9.X10 rf9.X11
        (rf9.X12 &&& 3#32) rf9.X13 (rf9.X13 + (rf9.X12 &&& 3#32))
        rf9.X16 rf9.X17 rf9.X31 rf9.X8 rf9.X1 rf9.X2 (rfCalleeRegs rf9) rfl
    have hTailBv : BitVec.ofNat 32 remN &&& 3#32 = BitVec.ofNat 32 tail := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_and, show (3#32 : BitVec 32).toNat = 2 ^ 2 - 1 from rfl,
        Nat.and_two_pow_sub_one_eq_mod, bv32_ofNat_toNat_lt _ hRem32, bv32_ofNat_toNat_lt _ hTail32]
    have h9A2' : rf9.get .a2 = BitVec.ofNat 32 remN :=
      h9A2.trans ((hR8 .a2).1.trans (e82.trans ((congrArg (·.get .a2) hR7).trans h6A2')))
    have h10A2' : s10.mach.data.regs.get .a2 = BitVec.ofNat 32 tail := by
      rw [h10A2]; change rf9.get .a2 &&& 3#32 = _; rw [h9A2', hTailBv]
    have h10A4' : s10.mach.data.regs.get .a4 =
      baseW + BitVec.ofNat 32 (4 * nW) + BitVec.ofNat 32 tail := by
      rw [h10A4]; change rf9.get .a3 + (rf9.get .a2 &&& 3#32) = _; rw [h9A3, h9A2', hTailBv]
    obtain ⟨s11, hS10, hL11, hP11, hR11, hD11⟩ := boot0Step_bgeu env hP10 hB.2.2.2.2.2.1 (by decide)
    have hTailNW : (baseW + BitVec.ofNat 32 (4 * nW)).toNat + tail < 2 ^ 32 := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact bv32_nw_sram hSpan (Nat.le_of_eq hHeadAllEq)
    rw [h10A3.trans h9A3, h10A4',
        show (baseW + BitVec.ofNat 32 (4 * nW)).ult (baseW + BitVec.ofNat 32 (4 * nW) +
            BitVec.ofNat 32 tail) = decide (0 < tail) by
      have := bv32_ult_add (baseW + BitVec.ofNat 32 (4 * nW)) 0 tail
        (Nat.add_zero _ ▸ (baseW + BitVec.ofNat 32 (4 * nW)).isLt) hTailNW
      rwa [BitVec.add_zero] at this] at hP11
    let restT := (CryptoRegionV2.byte baseW (4 * nW) (fun _ => 0)).asSep ⋆
      (CryptoRegionV2.byte dst head (fun _ => 0)).asSep ⋆ frame
    have hM11T : (tailSep ⋆ restT) s11.mach.data.dmem := by
      rw [hD11, hD10]; dsimp only [restW] at hM9; dsimp only [restT]; exact chSep hM9
    have hTailDone : ∃ kT s12, Boot0Steps env kT s11 s12 ∧ s12.mach.pc = pc64 0x60013e5a#32 ∧
        s12.mmioLog = st.mmioLog ∧ Bao1xMmioMemLayout s12.mach.data.dmem ∧
        ((CryptoRegionV2.byte (baseW + BitVec.ofNat 32 (4 * nW)) tail (fun _ => 0)).asSep ⋆
          restT) s12.mach.data.dmem ∧
        s12.mach.data.regs.get .a0 = s11.mach.data.regs.get .a0 ∧
        s12.mach.data.regs.get .ra = s11.mach.data.regs.get .ra ∧
        s12.mach.data.regs.get .sp = s11.mach.data.regs.get .sp ∧
        rfCalleeRegs s12.mach.data.regs = rfCalleeRegs s11.mach.data.regs := by
      by_cases ht : 0 < tail
      · simp only [ht, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hP11
        have hTailSr : InSramSpan (baseW + BitVec.ofNat 32 (4 * nW)) tail := by
          rw [show baseW + BitVec.ofNat 32 (4 * nW) = dst + BitVec.ofNat 32 (head + 4 * nW) by
            dsimp only [baseW]; rw [BitVec.add_assoc, ← BitVec.ofNat_add]]
          exact chSramSub hSpan (Nat.le_of_eq hHeadAllEq)
        obtain ⟨kT, s12, hBT, hP12, hL12, hLy12, hM12, h12_0, _, _, _, _, h12Ra, h12Sp, h12Cal⟩ :=
          memset_zero_byte_loop env false (baseW + BitVec.ofNat 32 (4 * nW)) tail hTailSr ht restT
            (fun i => initF (head + (4 * nW + i))) s11 (hD11 ▸ hD10 ▸ hLy9) hP11
            ((congrArg (·.get .a1) hR11).trans (h10A1.trans (h9A1.trans ((hR8 .a1).1.trans
              (e81.trans ((congrArg (·.get .a1) hR7).trans (h6A1.trans h5A1)))))))
            (hR11 ▸ h10A3.trans h9A3)
            (by simp only [Bool.false_eq_true, ↓reduceIte]; exact hR11 ▸ h10A2') hM11T
        exact ⟨kT, s12, hBT, hP12, by rw [hL12, hL11, hL10, hL9, hL8, hL7, hL6, hL5], hLy12, hM12,
          h12_0, h12Ra, h12Sp, h12Cal⟩
      · simp only [ht, decide_false, Bool.not_false, ↓reduceIte] at hP11
        have hT0 : tail = 0 := Nat.eq_zero_of_not_pos ht
        exact ⟨0, s11, .refl _, hP11, by rw [hL11, hL10, hL9, hL8, hL7, hL6, hL5],
            hD11 ▸ hD10 ▸ hLy9,
          by rw [byteRegionV2_congr _ tail (fun _ => 0) _
               (fun _ hj => absurd (hT0 ▸ hj) (Nat.not_lt_zero _))]; exact hM11T,
          rfl, rfl, rfl, rfl⟩
    obtain ⟨_, s12, hBT, hP12, hL12, hLy12, hM12, h12_0, h12Ra, h12Sp, h12Cal⟩ := hTailDone
    have h11A0 := (congrArg (·.get .a0) hR11).trans (h10A0.trans (h9A0.trans
      ((hR8 .a0).1.trans (e80.trans ((congrArg (·.get .a0) hR7).trans (h6A0.trans h5A0))))))
    have h11Ra := (congrArg (·.get .ra) hR11).trans (h10Ra.trans (h9Ra.trans
      ((hR8 .ra).1.trans (e8Ra.trans ((congrArg (·.get .ra) hR7).trans (h6Ra.trans h5Ra))))))
    have h11Sp := (congrArg (·.get .sp) hR11).trans (h10Sp.trans (h9Sp.trans
      ((hR8 .sp).1.trans (e8Sp.trans ((congrArg (·.get .sp) hR7).trans (h6Sp.trans h5Sp))))))
    have h11Cal := (congrArg rfCalleeRegs hR11).trans (h10Cal.trans (h9Cal.trans
      ((calleeRegs_rf_eq hR8 e8Cal).trans
        ((congrArg rfCalleeRegs hR7).trans (h6Cal.trans h5Cal)))))
    obtain ⟨s13, hRet, hL13, hP13, hR13, hD13⟩ :=
      boot0Step_ret env hP12 (h12Ra.trans h11Ra) hRaAl hB.2.2.2.2.2.2.2.1
    have hZeroRe : ((CryptoRegionV2.byte dst n (fun _ => 0)).asSep ⋆ frame) s13.mach.data.dmem := by
      have h1 := byteRegionV2_split_at dst head remN (fun _ => 0)
        (hHeadRem.symm ▸ Nat.le_of_lt hN32)
      rw [hHeadRem] at h1
      have h2 := byteRegionV2_split_at baseW (4 * nW) tail (fun _ => 0)
        (h4nWTail.symm ▸ Nat.le_of_lt hRem32)
      rw [h4nWTail] at h2; rw [hD13, h1, h2]; dsimp only [restT] at hM12; exact chSep hM12
    refine ⟨_, s13,
        (((((((((hB1.trans (boot0Steps_one hS1)).trans hB3).trans (boot0Steps_one hS3)).trans
        hBH).trans hB6).trans (boot0Steps_one hS6)).trans hB8).trans hBW).trans
        (((hB10.trans (boot0Steps_one hS10)).trans hBT).trans (boot0Steps_one hRet))),
      hL13.trans hL12, hP13, hR13 ▸ h12_0.trans h11A0, hR13 ▸ h12Sp.trans h11Sp,
      calleeRegs_to_forall (hR13 ▸ h12Cal.trans h11Cal), hD13 ▸ hLy12, hZeroRe⟩

/-! ## 5b. FIPS 180-4 SHA-512 Padding, Bit-Length, & Hasher-State Math -/

theorem u128ToBytesBE_eq_bswap32 (payload : List UInt8) :
    let blocks := payload.length / 128; let pos := payload.length % 128
    let b0 := BitVec.ofNat 32 blocks; let b1 := BitVec.ofNat 32 (blocks >>> 32)
    let b2 := BitVec.ofNat 32 (blocks >>> 64); let b3 := BitVec.ofNat 32 (blocks >>> 96)
    let l0 := (b0 <<< 10) ||| (BitVec.ofNat 32 pos <<< 3); let l1 := (b1 <<< 10) ||| (b0 >>> 22)
    let l2 := (b2 <<< 10) ||| (b1 >>> 22); let l3 := (b3 <<< 10) ||| (b2 >>> 22)
    Int.toBytes 4 (bswap32 l3).toInt ++ Int.toBytes 4 (bswap32 l2).toInt ++
      Int.toBytes 4 (bswap32 l1).toInt ++
        Int.toBytes 4 (bswap32 l0).toInt = u128ToBytesBE (8 * payload.length) := by
  intro blocks pos b0 b1 b2 b3 l0 l1 l2 l3
  have hBitEq : 8 * payload.length = blocks * 2 ^ 10 + pos * 2 ^ 3 := by
    have hdm : payload.length = 128 * blocks + pos := (Nat.div_add_mod payload.length 128).symm
    conv => lhs; rw [hdm]
    rw [Nat.mul_add, Nat.mul_comm 8 (128 * blocks), Nat.mul_comm 128 blocks,
        Nat.mul_assoc blocks 128 8, Nat.mul_comm 8 pos]
  have hPosLt : pos < 128 := Nat.mod_lt _ (by decide)
  have hPos8Lt : pos * 2 ^ 3 < 2 ^ 10 := by
    change pos * 8 < 128 * 8; exact Nat.mul_lt_mul_of_pos_right hPosLt (by decide)
  have hDivDrop : ∀ k, 10 ≤ k →
      (blocks * 2 ^ 10 + pos * 2 ^ 3) / 2 ^ k = blocks / 2 ^ (k - 10) := fun k hk => by
    rw [show 2 ^ k = 2 ^ 10 * 2 ^ (k - 10) by rw [← Nat.pow_add, Nat.add_sub_cancel' hk],
        ← Nat.div_div_eq_div_mul, Nat.mul_comm blocks,
        Nat.mul_add_div (by decide : 0 < 2 ^ 10), Nat.div_eq_of_lt hPos8Lt, Nat.add_zero]
  have hL0 : l0 = BitVec.ofNat 32 (8 * payload.length) := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi; dsimp only [l0, b0]
    simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ofNat, hi, decide_true,
        Bool.true_and, Nat.testBit_eq_decide_div_mod_eq, hBitEq]
    by_cases h10 : i < 10
    · by_cases h3 : i < 3
      · have hMod0 : ∀ (a b d : Nat), 0 < d → (a * (d * 2) + b * (d * 2)) / d % 2 = 0 :=
          fun a b d hd => by
          rw [← Nat.add_mul, ← Nat.mul_assoc, Nat.mul_comm (a + b) d, Nat.mul_assoc,
              Nat.mul_div_cancel_left _ hd, Nat.mul_mod_left]
        rcases ch_lt4_cases (Nat.lt_trans h3 (by decide)) with rfl | rfl | rfl | rfl
        · simp [show (blocks * 2 ^ 10 + pos * 2 ^ 3) % 2 = 0 by
            have := hMod0 (blocks * 2 ^ 9) (pos * 2 ^ 2) 1 (by decide)
            simpa [Nat.mul_assoc] using this]
        · simp [show (blocks * 2 ^ 10 + pos * 2 ^ 3) / 2 % 2 = 0 by
            have := hMod0 (blocks * 2 ^ 8) (pos * 2) 2 (by decide)
            simpa [Nat.mul_assoc] using this]
        · simp [show (blocks * 2 ^ 10 + pos * 2 ^ 3) / 4 % 2 = 0 by
            have := hMod0 (blocks * 2 ^ 7) pos 4 (by decide)
            simpa [Nat.mul_assoc] using this]
        · exact absurd h3 (by decide)
      · have hi3 : 3 ≤ i := Nat.le_of_not_lt h3
        have hDiv : (blocks * 2 ^ 10 + pos * 2 ^ 3) / 2 ^ i =
            blocks * 2 ^ (10 - i) + pos / 2 ^ (i - 3) := by
          rw [show 2 ^ 10 = 2 ^ i * 2 ^ (10 - i) by
                rw [← Nat.pow_add, Nat.add_sub_cancel' (Nat.le_of_lt h10)],
              ← Nat.mul_assoc, Nat.mul_comm blocks (2 ^ i), Nat.mul_assoc,
              Nat.mul_add_div (Nat.pow_pos (by decide : 0 < 2)),
              show 2 ^ i = 2 ^ 3 * 2 ^ (i - 3) by rw [← Nat.pow_add, Nat.add_sub_cancel' hi3],
              Nat.mul_comm (2 ^ 3), Nat.mul_div_mul_right _ _ (by decide : 0 < 2 ^ 3)]
        have h10s : 10 - i = (9 - i) + 1 := by
          have h1 := (Nat.sub_add_cancel (Nat.sub_pos_of_lt h10)).symm
          rwa [Nat.sub_right_comm] at h1
        rw [hDiv, h10s, Nat.pow_succ, ← Nat.mul_assoc]
        simp only [h10, h3, Nat.lt_of_le_of_lt (Nat.sub_le i 3) hi, decide_true, decide_false,
          Bool.not_true, Bool.not_false, Bool.false_and, Bool.false_or, Bool.true_and,
          Nat.mul_add_mod_self_right]
    · have hi10 : 10 ≤ i := Nat.le_of_not_lt h10
      rw [hDivDrop i hi10, Nat.div_eq_of_lt (Nat.lt_of_lt_of_le (show pos < 2 ^ 7 from hPosLt)
        (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_sub_of_add_le hi10)))]
      simp [h10, Nat.not_lt.mpr (Nat.le_trans (by decide : 3 ≤ 10) hi10),
        Nat.lt_of_le_of_lt (Nat.sub_le i 10) hi]
  have hLHi : ∀ s, 1 ≤ s → ((BitVec.ofNat 32 (blocks >>> (32 * s)) <<< 10) |||
      (BitVec.ofNat 32 (blocks >>> (32 * (s - 1))) >>> 22)) =
        BitVec.ofNat 32 ((8 * payload.length) / 2 ^ (32 * s)) := fun s hs => by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight,
      BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and, Nat.testBit_eq_decide_div_mod_eq,
      Nat.shiftRight_eq_div_pow, hBitEq]
    have h32sGe10 : 10 ≤ 32 * s + i := Nat.le_trans (by decide : 10 ≤ 32 * 1)
      (Nat.le_trans (Nat.mul_le_mul_left 32 hs) (Nat.le_add_right _ i))
    rw [Nat.div_div_eq_div_mul (blocks * 2 ^ 10 + pos * 2 ^ 3), ← Nat.pow_add,
        hDivDrop _ h32sGe10]
    by_cases h10 : i < 10
    · have h22i : 22 + i < 32 := Nat.add_lt_add_left h10 22
      have hExp : 32 * (s - 1) + (22 + i) = 32 * s + i - 10 := by
        have h1 : 32 * (s - 1) + 32 = 32 * s := by
          rw [← Nat.mul_add_one, Nat.sub_add_cancel hs]
        have h2 : 32 * (s - 1) + (22 + i) + 10 = 32 * s + i := by
          rw [Nat.add_assoc (32 * (s - 1)), Nat.add_assoc 22, Nat.add_comm i 10,
              ← Nat.add_assoc 22 10 i, ← Nat.add_assoc, h1]
        exact Nat.eq_sub_of_add_eq h2
      simp only [h10, h22i, decide_true, Bool.not_true, Bool.false_and, Bool.false_or,
        Bool.true_and, Nat.div_div_eq_div_mul, ← Nat.pow_add, hExp]
    · have hi10 : 10 ≤ i := Nat.le_of_not_lt h10
      have h22n : ¬ (22 + i < 32) := Nat.not_lt.mpr (Nat.add_le_add_left hi10 22)
      simp only [h10, h22n, Nat.lt_of_le_of_lt (Nat.sub_le i 10) hi, decide_true, decide_false,
        Bool.not_false, Bool.true_and, Bool.false_and, Bool.or_false, Nat.div_div_eq_div_mul,
        ← Nat.pow_add, Nat.add_sub_assoc hi10]
  let N := 8 * payload.length
  have hB : ∀ w s b, 8 * s + 8 ≤ w →
      UInt8.ofBitVec (((BitVec.ofNat w (N / 2 ^ b)) >>> (8 * s)).setWidth 8) =
        UInt8.ofNat ((N / 2 ^ (b + 8 * s)) % 256) := fun w s b hw => by
    apply UInt8.toBitVec_inj.mp; apply BitVec.eq_of_toNat_eq
    change (((BitVec.ofNat w (N / 2 ^ b)) >>> (8 * s)).setWidth 8).toNat = (BitVec.ofNat 8 _).toNat
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
        Nat.shiftRight_eq_div_pow, Nat.pow_add, ← Nat.div_div_eq_div_mul]
    have h8le : 8 * s ≤ w := Nat.le_trans (Nat.le_add_right _ 8) hw
    rw [show 2 ^ w = 2 ^ (8 * s) * 2 ^ (w - 8 * s) by rw [← Nat.pow_add, Nat.add_sub_cancel' h8le],
        nat_mod_mul_div _ _ _ (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide)),
        Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (Nat.le_sub_of_add_le' hw)),
        Nat.mod_mod_of_dvd _ (by decide : 2 ^ 8 ∣ 256)]
  have hU64 : ∀ c c32, c + 32 = c32 →
      Int.toBytes 4 (bswap32 (BitVec.ofNat 32 (N / 2 ^ c32))).toInt ++
      Int.toBytes 4 (bswap32 (BitVec.ofNat 32 (N / 2 ^ c))).toInt =
        u64ToBytesBE (BitVec.ofNat 64 (N / 2 ^ c)) := fun c c32 hc => by
    rw [int_toBytes4_bswap32, int_toBytes4_bswap32]
    unfold u64ToBytesBE; simp only [List.cons_append, List.nil_append]
    have hS : ∀ s k, c32 + 8 * s = c + 8 * k → 8 * s + 8 ≤ 32 → 8 * k + 8 ≤ 64 →
        UInt8.ofBitVec ((BitVec.ofNat 32 (N / 2 ^ c32) >>> (8 * s)).setWidth 8) =
          UInt8.ofBitVec ((BitVec.ofNat 64 (N / 2 ^ c) >>> (8 * k)).setWidth 8) :=
      fun s k heq hs hk => (hB 32 s c32 hs).trans (heq ▸ (hB 64 k c hk).symm)
    have hL : ∀ s, 8 * s + 8 ≤ 32 →
        UInt8.ofBitVec ((BitVec.ofNat 32 (N / 2 ^ c) >>> (8 * s)).setWidth 8) =
          UInt8.ofBitVec ((BitVec.ofNat 64 (N / 2 ^ c) >>> (8 * s)).setWidth 8) :=
      fun s hs => (hB 32 s c hs).trans (hB 64 s c (Nat.le_trans hs (by decide))).symm
    have hZ32 : ∀ x, BitVec.ofNat 32 x = BitVec.ofNat 32 x >>> (8 * 0) := fun _ => by simp
    have hZ64 : ∀ x, BitVec.ofNat 64 x = BitVec.ofNat 64 x >>> (8 * 0) := fun _ => by simp
    simp only [List.cons.injEq, and_true]
    exact ⟨hS 3 7 (by rw [← hc, Nat.add_assoc]) (by decide) (by decide),
      hS 2 6 (by rw [← hc, Nat.add_assoc]) (by decide) (by decide),
      hS 1 5 (by rw [← hc, Nat.add_assoc]) (by decide) (by decide),
      by rw [hZ32]; exact hS 0 4 (by rw [← hc, Nat.add_assoc]) (by decide) (by decide),
      hL 3 (by decide), hL 2 (by decide), hL 1 (by decide),
      by rw [hZ32, hZ64]; exact hL 0 (by decide)⟩
  unfold u128ToBytesBE
  rw [show l3 = BitVec.ofNat 32 (N / 2 ^ 96) by simpa [l3, b3, b2, N] using hLHi 3 (by decide),
      show l2 = BitVec.ofNat 32 (N / 2 ^ 64) by simpa [l2, b2, b1, N] using hLHi 2 (by decide),
      show l1 = BitVec.ofNat 32 (N / 2 ^ 32) by simpa [l1, b1, b0, N] using hLHi 1 (by decide),
      hL0, List.append_assoc,
      show Int.toBytes 4 (bswap32 (BitVec.ofNat 32 (N / 2 ^ 32))).toInt ++
          Int.toBytes 4 (bswap32 (BitVec.ofNat 32 N)).toInt =
        u64ToBytesBE (BitVec.ofNat 64 N) by simpa using hU64 0 32 rfl, hU64 64 96 rfl]

theorem sha512Pad_drop_prefix_eq (payload : List UInt8) :
    let blocks := payload.length / 128; let pos := payload.length % 128
    let tail := payload.drop (128 * blocks)
    if pos < 112 then (sha512Pad payload).drop (128 * blocks) =
        tail ++ [0x80] ++ List.replicate (111 - pos) 0 ++ u128ToBytesBE (8 * payload.length)
    else (sha512Pad payload).drop (128 * blocks) =
        (tail ++ [0x80] ++ List.replicate (127 - pos) 0) ++ (List.replicate 112 0 ++
            u128ToBytesBE (8 * payload.length)) := by
  intro blocks pos tail
  have hRepAdd : ∀ a b, List.replicate (a + b) (0 : UInt8) = List.replicate a 0 ++
    List.replicate b 0 := fun a b => by
    induction a with
    | zero => simp
    | succ n ih => rw [Nat.succ_add, List.replicate_succ, List.replicate_succ, List.cons_append, ih]
  unfold sha512Pad sha512ZeroPadCount
  rw [List.append_assoc, List.append_assoc,
      List.drop_append_of_le_length (Nat.mul_div_le payload.length 128)]
  dsimp only [blocks, pos, tail]; split <;> simp only [hRepAdd, List.append_assoc]
theorem combohashBlockStreamWrites_1 (b : List UInt8) (h : b.length = 128) :
    combohashBlockStreamWrites b = combohashSha512ChunkWrites b 1 := by
  unfold combohashBlockStreamWrites; rw [h]
  simp [combohashBlockStreamWritesAux, List.take_of_length_le (Nat.le_of_eq h)]
theorem combohashBlockStreamWrites_2 (b1 b2 : List UInt8) (h1 : b1.length = 128)
    (h2 : b2.length = 128) :
    combohashBlockStreamWrites (b1 ++ b2) = combohashSha512ChunkWrites b1 1 ++
      combohashSha512ChunkWrites b2 1 := by
  unfold combohashBlockStreamWrites; rw [List.length_append, h1, h2]
  simp only [show (128 + 128) / 128 = 2 by decide, combohashBlockStreamWritesAux]
  rw [List.take_append_of_le_length (Nat.le_of_eq h1.symm),
      List.take_of_length_le (Nat.le_of_eq h1),
      List.drop_append_of_le_length (Nat.le_of_eq h1.symm),
      List.drop_of_length_le (Nat.le_of_eq h1),
      List.nil_append, List.take_of_length_le (Nat.le_of_eq h2), List.append_nil]
theorem combohashPrefixWrites_one (blk : List UInt8) (hLen : blk.length = 128) :
    combohashPrefixWrites blk = combohashSha512ChunkWrites blk 1 := by
  unfold combohashPrefixWrites; rw [hLen]; change combohashPrefixWritesAux 1 blk = _
  unfold combohashPrefixWritesAux; rw [hLen, show 128 / 128 = 1 by decide]; dsimp only
  simp only [show (1 = 0) = False by decide, ↓reduceIte, show min 1 4 = 1 by decide, Nat.mul_one,
    List.take_of_length_le (Nat.le_of_eq hLen), combohashPrefixWritesAux, List.append_nil]
theorem bv32_and_112_eq (k : Nat) (hk : k < 128) :
    (BitVec.ofNat 32 k &&& 112#32 == 112#32) = decide (112 ≤ k) :=
  (by decide : ∀ i : Fin 128,
      (BitVec.ofNat 32 i.val &&& 112#32 == 112#32) = decide (112 ≤ i.val)) ⟨k, hk⟩
theorem list_replicate_getD_zero (n i : Nat) : (List.replicate n (0 : UInt8)).getD i 0 = 0 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]; split <;> rfl

private theorem bytesU32LEAt_flatMap_u32LE (f : Nat → BitVec 32) (j : Nat) (hj : j < 8) :
    let u32LE (w : BitVec 32) : List UInt8 :=
      [UInt8.ofBitVec (w.setWidth 8), UInt8.ofBitVec ((w >>> 8).setWidth 8),
       UInt8.ofBitVec ((w >>> 16).setWidth 8), UInt8.ofBitVec ((w >>> 24).setWidth 8)]
    f j = bytesU32LEAt ((List.range 8).flatMap fun i => u32LE (f i)) (4 * j) := by
  intro u32LE
  rcases ch_lt8_cases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (simp only [show List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] by decide, List.flatMap_cons,
      List.flatMap_nil, u32LE, List.cons_append, List.nil_append, List.append_nil]
     exact (bytesU32LEAt_of_u32 (f _)).symm)

theorem sha512HasherStateBytesWithPad_split (hasherPtr : BitVec 32)
    (payload pad1 pad2 : List UInt8) (hp1 : pad1.length = 4) (hp2 : pad2.length = 7) :
    let blocks := payload.length / 128; let pos := payload.length % 128
    let tail := payload.drop (128 * blocks)
    let hdrW : Nat → BitVec 32 := fun i => match i with
      | 0 => HW_SEG_LKEY_MEM + 0x600#32 | 1 => 16#32
      | 2 => BitVec.ofNat 32 blocks | 3 => BitVec.ofNat 32 (blocks >>> 32)
      | 4 => BitVec.ofNat 32 (blocks >>> 64) | 5 => BitVec.ofNat 32 (blocks >>> 96)
      | 6 => HW_COMBOHASH_BASE | _ => bytesU32LEAt pad1 0
    let blkF : Nat → UInt8 := fun i => if i < pos then tail.getD i 0 else 0
    let tailF : Nat → UInt8 := fun i => if i == 0 then UInt8.ofNat pos else pad2.getD (i - 1) 0
    Eq ((sha512HasherStateBytesWithPad payload pad1 pad2).At hasherPtr) =
      (CryptoRegionV2.word hasherPtr 8 hdrW).asSep ⋆ (CryptoRegionV2.byte (hasherPtr +
          32#32) 128 blkF).asSep ⋆
      (CryptoRegionV2.byte (hasherPtr + 160#32) 8 tailF).asSep := by
  intro blocks pos tail hdrW blkF tailF
  let u32LE (w : BitVec 32) : List UInt8 :=
    [UInt8.ofBitVec (w.setWidth 8), UInt8.ofBitVec ((w >>> 8).setWidth 8),
    UInt8.ofBitVec ((w >>> 16).setWidth 8), UInt8.ofBitVec ((w >>> 24).setWidth 8)]
  let u128LE (n : Nat) : List UInt8 := (List.range 16).map fun i =>
    UInt8.ofNat ((n >>> (8 * i)) % 256)
  let hdrB :=
    u32LE (HW_SEG_LKEY_MEM + 0x600#32) ++ u32LE 16#32 ++ u128LE blocks ++ u32LE HW_COMBOHASH_BASE ++
      pad1
  let blkB := tail ++ List.replicate (128 - pos) 0
  let tailB := [UInt8.ofNat pos] ++ pad2
  have hTailLen : tail.length = pos := by
    dsimp only [tail, blocks, pos]; rw [List.length_drop]
    exact Nat.sub_eq_of_eq_add' (Nat.div_add_mod payload.length 128).symm
  have hHdrLen : hdrB.length = 32 := by simp [hdrB, u32LE, u128LE, hp1]
  have hBlkLen : blkB.length = 128 := by
    simp only [blkB, List.length_append, hTailLen, List.length_replicate]
    exact Nat.add_sub_cancel' (Nat.le_of_lt (Nat.mod_lt _ (by decide)))
  have hTailBLen : tailB.length = 8 := by simp [tailB, hp2]
  have hPad1Eq : pad1 = u32LE (bytesU32LEAt pad1 0) := by
    apply List.ext_getElem (by simp [u32LE, hp1])
    intro k hk1 _
    have hk4 : k < 4 := by omega
    have hU := u8_le_of_bytesU32LEAt pad1 0 k hk4
    rw [Nat.zero_add, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk1, Option.getD_some]
      at hU
    rw [← hU]
    have hCases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases hCases with rfl | rfl | rfl | rfl
    · simp only [u32LE, List.getElem_cons_zero, Nat.mul_zero, BitVec.ushiftRight_zero]
    · simp only [u32LE, List.getElem_cons_succ, List.getElem_cons_zero]
    · simp only [u32LE, List.getElem_cons_succ, List.getElem_cons_zero]
    · simp only [u32LE, List.getElem_cons_succ, List.getElem_cons_zero]
  have hW : (CryptoRegionV2.word hasherPtr 8 hdrW).asSep = Eq (hdrB.At hasherPtr) := by
    rw [← wordRegionV2_bytesU32LEAt hasherPtr 8 hdrB hHdrLen]
    refine wordRegionV2_congr hasherPtr 8 hdrW _ fun j hj => ?_
    have hCell : ∀ s k, k < 4 → UInt8.ofNat ((blocks >>> (8 * (4 * s + k))) % 256) =
        UInt8.ofBitVec (((BitVec.ofNat 32 (blocks >>> (32 * s))) >>> (8 * k)).setWidth 8) :=
          fun s k hk => by
      apply UInt8.toBitVec_inj.mp; apply BitVec.eq_of_toNat_eq
      change (BitVec.ofNat 8 _).toNat = (((BitVec.ofNat 32 _) >>> (8 * k)).setWidth 8).toNat
      simp only [BitVec.toNat_ofNat, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight,
        Nat.shiftRight_eq_div_pow, Nat.mod_mod_of_dvd _ (by decide : 2 ^ 8 ∣ 256)]
      have h8k32 : 8 * k + 8 ≤ 32 := by
        rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left 8 (Nat.succ_le_of_lt hk)
      have h8kLe : 8 * k ≤ 32 := Nat.le_trans (Nat.le_add_right _ 8) h8k32
      rw [show 2 ^ 32 = 2 ^ (8 * k) * 2 ^ (32 - 8 * k) by
            rw [← Nat.pow_add, Nat.add_sub_cancel' h8kLe],
          nat_mod_mul_div _ _ _ (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide)),
          Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (Nat.le_sub_of_add_le' h8k32)),
          Nat.div_div_eq_div_mul blocks, ← Nat.pow_add,
          show 32 * s + 8 * k = 8 * (4 * s + k) by rw [Nat.mul_add, ← Nat.mul_assoc]]
    have hSeg : ∀ s, ((List.range 4).map fun k =>
        UInt8.ofNat ((blocks >>> (8 * (4 * s + k))) % 256)) =
          u32LE (BitVec.ofNat 32 (blocks >>> (32 * s))) := fun s => by
      simp only [show List.range 4 = [0, 1, 2, 3] by decide, List.map_cons, List.map_nil, u32LE,
        hCell s 0 (by decide), hCell s 1 (by decide), hCell s 2 (by decide), hCell s 3 (by decide),
        Nat.mul_zero, BitVec.ushiftRight_zero]
    have hU128 : u128LE blocks =
        u32LE (hdrW 2) ++ u32LE (hdrW 3) ++ u32LE (hdrW 4) ++ u32LE (hdrW 5) := by
      have hR : List.range 16 =
          (List.range 4).map (4 * 0 + ·) ++ (List.range 4).map (4 * 1 + ·) ++
          (List.range 4).map (4 * 2 + ·) ++ (List.range 4).map (4 * 3 + ·) := by decide
      dsimp only [u128LE, hdrW]
      rw [hR, List.map_append, List.map_append, List.map_append,
          List.map_map, List.map_map, List.map_map, List.map_map]
      have h0 := hSeg 0; have h1 := hSeg 1; have h2 := hSeg 2; have h3 := hSeg 3
      dsimp only [Function.comp_def]; rw [h0, h1, h2, h3]; rfl
    have hHdrEq : hdrB = (List.range 8).flatMap (fun i => u32LE (hdrW i)) := by
      dsimp only [hdrB]; rw [hU128, hPad1Eq]
      simp only [show List.range 8 = [0,1,2,3,4,5,6,7] by decide, List.flatMap_cons,
        List.flatMap_nil, List.append_nil, List.append_assoc, hdrW]
    rw [hHdrEq]
    exact bytesU32LEAt_flatMap_u32LE hdrW j hj
  have hB : (CryptoRegionV2.byte (hasherPtr + 32#32) 128 blkF).asSep =
    Eq (blkB.At (hasherPtr + 32#32)) := by
    rw [← byteRegionV2_eq_list, hBlkLen]; refine byteRegionV2_congr _ 128 blkF _ fun i hi => ?_
    dsimp only [blkF, blkB]; by_cases hlt : i < pos
    · simp only [hlt, ↓reduceIte, List.getD_eq_getElem?_getD,
        List.getElem?_append_left (hTailLen.symm ▸ hlt)]
    · have hge : pos ≤ i := Nat.le_of_not_lt hlt
      simp only [hlt, ↓reduceIte, List.getD_eq_getElem?_getD,
        List.getElem?_append_right (hTailLen.symm ▸ hge), List.getElem?_replicate,
        hTailLen, Nat.sub_lt_sub_right hge hi, Option.getD_some]
  have hT : (CryptoRegionV2.byte (hasherPtr + 160#32) 8 tailF).asSep =
    Eq (tailB.At (hasherPtr + 160#32)) := by
    rw [← byteRegionV2_eq_list, hTailBLen]
    refine byteRegionV2_congr _ 8 tailF _ fun i _ => ?_
    dsimp only [tailF, tailB]; cases i with | zero => simp | succ m =>
      simp only [beq_false_of_ne (Nat.succ_ne_zero m), Bool.false_eq_true, ↓reduceIte,
        List.cons_append, List.nil_append, Nat.add_sub_cancel, List.getD_eq_getElem?_getD,
        List.getElem?_cons_succ]
  rw [show sha512HasherStateBytesWithPad payload pad1 pad2 = hdrB ++ blkB ++ tailB by
        unfold sha512HasherStateBytesWithPad
        simp only [hdrB, blkB, tailB, u32LE, u128LE, blocks, pos, tail, List.append_assoc],
      hW, hB, hT, Mem.At_append_sep (hdrB ++ blkB) tailB hasherPtr (by
        rw [List.length_append, hHdrLen, hBlkLen, hTailBLen]; decide),
      Mem.At_append_sep hdrB blkB hasherPtr (by rw [hHdrLen, hBlkLen]; decide),
      hHdrLen, List.length_append, hHdrLen, hBlkLen]

theorem sha512HasherStateBytes_split (hasherPtr : BitVec 32) (payload : List UInt8) :
    let blocks := payload.length / 128; let pos := payload.length % 128
    let tail := payload.drop (128 * blocks)
    let hdrW : Nat → BitVec 32 := fun i => match i with
      | 0 => HW_SEG_LKEY_MEM + 0x600#32 | 1 => 16#32
      | 2 => BitVec.ofNat 32 blocks | 3 => BitVec.ofNat 32 (blocks >>> 32)
      | 4 => BitVec.ofNat 32 (blocks >>> 64) | 5 => BitVec.ofNat 32 (blocks >>> 96)
      | 6 => HW_COMBOHASH_BASE | _ => 0#32
    let blkF : Nat → UInt8 := fun i => if i < pos then tail.getD i 0 else 0
    let tailF : Nat → UInt8 := fun i => if i == 0 then UInt8.ofNat pos else 0
    Eq ((sha512HasherStateBytes payload).At hasherPtr) =
      (CryptoRegionV2.word hasherPtr 8 hdrW).asSep ⋆ (CryptoRegionV2.byte (hasherPtr +
          32#32) 128 blkF).asSep ⋆
      (CryptoRegionV2.byte (hasherPtr + 160#32) 8 tailF).asSep := by
  intro blocks pos tail hdrW blkF tailF
  have h := sha512HasherStateBytesWithPad_split hasherPtr payload
    (List.replicate 4 0) (List.replicate 7 0) List.length_replicate List.length_replicate
  dsimp only at h
  rw [sha512HasherStateBytesWithPad_zero] at h
  rw [h,
    wordRegionV2_congr hasherPtr 8 _ hdrW (fun j _ => by
      rcases j with _ | _ | _ | _ | _ | _ | _ | _ <;> rfl),
    byteRegionV2_congr (hasherPtr + 160#32) 8 _ tailF (fun i _ => by
      cases i with
      | zero => rfl
      | succ m => exact list_replicate_getD_zero 7 m)]

private noncomputable def tr_fin_ro_body : List (BitVec 32 × Nat × Operation) :=
  [(0x60006efc#32, 4, .SRLI .a5 .a3 24), (0x60006f00#32, 4, .SRLI .s1 .a3 16),
   (0x60006f04#32, 4, .SRLI .s0 .a3 8), (0x60006f08#32, 4, .SRLI .a7 .a4 24),
   (0x60006f0c#32, 4, .SRLI .a2 .a4 16), (0x60006f10#32, 4, .SB .a3 ⟨.a1, .int64 4⟩),
   (0x60006f14#32, 4, .SB .s0 ⟨.a1, .int64 5⟩), (0x60006f18#32, 4, .SB .s1 ⟨.a1, .int64 6⟩),
   (0x60006f1c#32, 4, .SB .a5 ⟨.a1, .int64 7⟩), (0x60006f20#32, 4, .SRLI .a3 .a4 8),
   (0x60006f24#32, 4, .SB .a4 ⟨.a1, .int64 0⟩), (0x60006f28#32, 4, .SB .a3 ⟨.a1, .int64 1⟩),
   (0x60006f2c#32, 4, .SB .a2 ⟨.a1, .int64 2⟩), (0x60006f30#32, 4, .SB .a7 ⟨.a1, .int64 3⟩),
   (0x60006f34#32, 2, .ADDI .a1 .a1 (.int64 8)), (0x60006f36#32, 2, .ADDI .a0 .a0 (.int64 8))]

private theorem chk_fin_ro :
    boot0CheckTrace tr_fin_ro_body ∧
    boot0FetchDecode 0x60006ef8#32 = some (2, ⟨.LW .a3 ⟨.a0, .int64 4⟩⟩) ∧
    boot0FetchDecode 0x60006efa#32 = some (2, ⟨.LW .a4 ⟨.a0, .int64 0⟩⟩) ∧
    boot0FetchDecode 0x60006f38#32 = some (4, ⟨.BNE .a1 .a6 (.int64 (-64))⟩) := by decide
private theorem m0_digest_aperture (j : Nat) (hj : j < 16) :
    boot0Aperture (HW_SEG_LKEY_MEM + 0x600#32 + BitVec.ofNat 32 (4 * j)) = .m0 :=
  (by decide : ∀ k : Fin 16,
      boot0Aperture (HW_SEG_LKEY_MEM + 0x600#32 + BitVec.ofNat 32 (4 * k.val)) = .m0) ⟨j, hj⟩

/-- 8-iteration digest readout loop (`0x6000_6ef8..0x6000_6f38`, 16-insn body in 1 `rfl`). -/
theorem sha512_finalize_readout_loop (env : MmioEnv 32)
    (dst : BitVec 32) (frame : Mem 32 → Prop) (f0 : Nat → UInt8) (st : MmioState 32)
    (hLay : Bao1xMmioMemLayout st.mach.data.dmem) (hPc : st.mach.pc = pc64 0x60006ef8#32)
    (hA0 : st.mach.data.regs.get .a0 = HW_SEG_LKEY_MEM + 0x600#32)
    (hA1 : st.mach.data.regs.get .a1 = dst) (hA6 : st.mach.data.regs.get .a6 = dst + 64#32)
    (hSpan : InSramSpan dst 64)
    (hMem : ((CryptoRegionV2.byte dst 64 f0).asSep ⋆ frame) st.mach.data.dmem) :
    ∃ (k : Nat) (st' : MmioState 32) (pfxR : List (MmioEvent 32)) (rHi rLo : Nat → BitVec 32),
      Boot0Steps env k st st' ∧ st'.mach.pc = pc64 0x60006f3c#32 ∧
      st'.mmioLog = pfxR ++ st.mmioLog ∧ Bao1xMmioMemLayout st'.mach.data.dmem ∧
      pfxR = (((List.range 8).map fun w =>
        [.read (HW_SEG_LKEY_MEM + 0x600#32 + BitVec.ofNat 32 (8 * w + 4)) (rHi w) 32,
         .read (HW_SEG_LKEY_MEM + 0x600#32 + BitVec.ofNat 32 (8 * w)) (rLo w) 32]).flatten).reverse
        ∧ ((CryptoRegionV2.byte dst 64 (fun idx =>
        let w := idx / 8; let b := idx % 8
        if b < 4 then UInt8.ofBitVec ((rLo w >>> (8 * b)).setWidth 8)
        else UInt8.ofBitVec ((rHi w >>> (8 * (b - 4))).setWidth 8))).asSep ⋆ frame)
        st'.mach.data.dmem ∧
      st'.mach.data.regs.get .sp = st.mach.data.regs.get .sp ∧
      st'.mach.data.regs.get .s2 = st.mach.data.regs.get .s2 ∧
      st'.mach.data.regs.get .s8 = st.mach.data.regs.get .s8 ∧
      st'.mach.data.regs.get .s10 = st.mach.data.regs.get .s10 ∧
      st'.mach.data.regs.get .s11 = st.mach.data.regs.get .s11 := by
  have hC := chk_fin_ro; have hNW : dst.toNat + 64 < 2 ^ 32 := ch_sram_nw hSpan
  have hOne : ∀ w f s,
    w < 8 → Bao1xMmioMemLayout s.mach.data.dmem → s.mach.pc = pc64 0x60006ef8#32 →
      s.mach.data.regs.get .a0 = HW_SEG_LKEY_MEM + 0x600#32 + BitVec.ofNat 32 (8 * w) →
      s.mach.data.regs.get .a1 = dst + BitVec.ofNat 32 (8 * w) →
      s.mach.data.regs.get .a6 = dst + 64#32 →
      ((CryptoRegionV2.byte dst 64 f).asSep ⋆ frame) s.mach.data.dmem →
      ∃ s' vHi vLo, Boot0Steps env 19 s s' ∧
        s'.mach.pc = pc64 (if w + 1 < 8 then 0x60006ef8#32 else 0x60006f3c#32) ∧
        s'.mmioLog = [.read (HW_SEG_LKEY_MEM + 0x600#32 + BitVec.ofNat 32 (8 * w)) vLo 32,
          .read (HW_SEG_LKEY_MEM + 0x600#32 + BitVec.ofNat 32 (8 * w + 4)) vHi 32] ++ s.mmioLog ∧
        Bao1xMmioMemLayout s'.mach.data.dmem ∧
        ((CryptoRegionV2.byte dst 64 (fun idx =>
          if 8 * w ≤ idx ∧ idx < 8 * w + 8 then
            let b := idx - 8 * w
            if b < 4 then UInt8.ofBitVec ((vLo >>> (8 * b)).setWidth 8)
            else UInt8.ofBitVec ((vHi >>> (8 * (b - 4))).setWidth 8)
          else f idx)).asSep ⋆ frame) s'.mach.data.dmem ∧
        s'.mach.data.regs.get .a0 = HW_SEG_LKEY_MEM + 0x600#32 + BitVec.ofNat 32 (8 * (w + 1)) ∧
        s'.mach.data.regs.get .a1 = dst + BitVec.ofNat 32 (8 * (w + 1)) ∧
        s'.mach.data.regs.get .a6 = dst + 64#32 ∧
        s'.mach.data.regs.get .sp = s.mach.data.regs.get .sp ∧
        s'.mach.data.regs.get .s2 = s.mach.data.regs.get .s2 ∧
        s'.mach.data.regs.get .s8 = s.mach.data.regs.get .s8 ∧
        s'.mach.data.regs.get .s10 = s.mach.data.regs.get .s10 ∧
        s'.mach.data.regs.get .s11 = s.mach.data.regs.get .s11 := by
    intro w f s hw hL hP h0 h1 h6 hM
    have h8w8Le : 8 * w + 8 ≤ 64 := by
      rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left 8 (Nat.succ_le_of_lt hw)
    have h8wSum : 8 * w + (64 - 8 * w) = 64 :=
      Nat.add_sub_cancel' (Nat.le_trans (Nat.le_add_right _ 8) h8w8Le)
    have h8RemSum : 8 + (64 - 8 * w - 8) = 64 - 8 * w :=
      Nat.add_sub_cancel' (Nat.le_sub_of_add_le' h8w8Le)
    have h2wLt : 2 * w < 16 := Nat.mul_lt_mul_of_pos_left hw (by decide)
    have h2w1Lt : 2 * w + 1 < 16 := Nat.lt_of_lt_of_le (Nat.lt_succ_self _)
      (show 2 * w + 2 ≤ 16 by
        rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left 2 (Nat.succ_le_of_lt hw))
    have h8wEq : 8 * w = 4 * (2 * w) := Nat.mul_assoc 4 2 w
    have h8w4Eq : 8 * w + 4 = 4 * (2 * w + 1) := by rw [Nat.mul_succ, ← Nat.mul_assoc]
    have hAlD : ∀ j < 16,
      isAligned .W32 (HW_SEG_LKEY_MEM + 0x600#32 + BitVec.ofNat 32 (4 * j)) = true := fun j hj =>
      (by decide : ∀ k : Fin 16,
          isAligned .W32 (HW_SEG_LKEY_MEM + 0x600#32 + BitVec.ofNat 32 (4 * k.val)) = true) ⟨j, hj⟩
    obtain ⟨u1, hS0, hP1, hR1, hD1, hL1⟩ := chMmioLwEx (env := env)
      (HW_SEG_LKEY_MEM + 0x600#32 + BitVec.ofNat 32 (8 * w + 4)) hL hP hC.2.1
      (by rw [h0, BitVec.add_assoc,
          show (4 : Int64).toBitVec.setWidth 32 = BitVec.ofNat 32 4 from rfl, ← BitVec.ofNat_add])
      (h8w4Eq.symm ▸ hAlD (2 * w + 1) h2w1Lt)
      (Or.inl (h8w4Eq.symm ▸ m0_digest_aperture (2 * w + 1) h2w1Lt))
    obtain ⟨u2, hS1, hP2, hR2, hD2, hL2⟩ := chMmioLwEx (env := env)
      (HW_SEG_LKEY_MEM + 0x600#32 + BitVec.ofNat 32 (8 * w)) (hD1 ▸ hL) hP1 hC.2.2.1
      (by rw [hR1, regFile_get_set_of_ne _ (by decide), h0,
          show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl, BitVec.add_zero])
      (h8wEq.symm ▸ hAlD (2 * w) h2wLt) (Or.inl (h8wEq.symm ▸ m0_digest_aperture (2 * w) h2wLt))
    let vHi := env.mmioRead s.tick (HW_SEG_LKEY_MEM + 0x600#32 + BitVec.ofNat 32 (8 * w + 4)) 32
    let vLo := env.mmioRead u1.tick (HW_SEG_LKEY_MEM + 0x600#32 + BitVec.ofNat 32 (8 * w)) 32
    have hSp1 := byteRegionV2_split_at dst (8 * w) (64 - 8 * w) f (h8wSum.symm ▸ by decide)
    rw [h8wSum] at hSp1
    have hSp2 := byteRegionV2_split_at (dst + BitVec.ofNat 32 (8 * w)) 8 (64 - 8 * w - 8)
      (fun i => f (8 * w + i)) (h8RemSum.symm ▸ Nat.le_trans (Nat.sub_le _ _) (by decide))
    rw [h8RemSum] at hSp2
    let rest8 := (CryptoRegionV2.byte dst (8 * w) f).asSep ⋆
      (CryptoRegionV2.byte (dst + BitVec.ofNat 32 (8 * w) + BitVec.ofNat 32 8) (64 - 8 * w - 8)
        (fun i => f (8 * w + (8 + i)))).asSep ⋆ frame
    have hMu2 : ((CryptoRegionV2.byte (dst + BitVec.ofNat 32 (8 * w)) 8 (fun i => f (8 * w +
        i))).asSep ⋆ rest8) u2.mach.data.dmem := by
      rw [hD2, hD1]; rw [hSp1, hSp2] at hM; dsimp only [rest8]; exact chSep hM
    let b8 := dst + BitVec.ofNat 32 (8 * w)
    have hSp8 : InSramSpan b8 8 := chSramSub hSpan h8w8Le
    let f8 : Nat → UInt8 := fun j =>
      if j == 3 then UInt8.ofBitVec ((vLo >>> 24).setWidth 8) else
      if j == 2 then UInt8.ofBitVec ((vLo >>> 16).setWidth 8) else
      if j == 1 then UInt8.ofBitVec ((vLo >>> 8).setWidth 8) else
      if j == 0 then UInt8.ofBitVec (vLo.setWidth 8) else
      if j == 7 then UInt8.ofBitVec ((vHi >>> 24).setWidth 8) else
      if j == 6 then UInt8.ofBitVec ((vHi >>> 16).setWidth 8) else
      if j == 5 then UInt8.ofBitVec ((vHi >>> 8).setWidth 8) else
      if j == 4 then UInt8.ofBitVec (vHi.setWidth 8) else f (8 * w + j)
    let rf2 := u2.mach.data.regs
    let m0 : CryptoMemV2 :=
      ⟨.byte b8 8 (fun i => f (8 * w + i)), .empty, .empty, .empty, .empty, .empty⟩
    let m1 : CryptoMemV2 := ⟨.byte b8 8 f8, .empty, .empty, .empty, .empty, .empty⟩
    let r0 := mkCryptoRegsV2 rf2 [(.a1, .ptr 0 b8 0#32), (.a3, .val vHi), (.a4, .val vLo)]
    have hAg0 : r0.agrees m0 rf2 := mkCryptoRegsV2_agrees m0 rf2 _ fun p hp => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      have hPr : ∀ r, r ≠ .a3 → r ≠ .a4 → rf2.get r = s.mach.data.regs.get r := fun r h3 h4 => by
        dsimp only [rf2]
        rw [hR2, regFile_get_set_of_ne _ h4.symm, hR1, regFile_get_set_of_ne _ h3.symm]
      rcases hp with rfl | rfl | rfl
      · exact ⟨Reg.noConfusion, by dsimp only [RVal.eval]; rw [hPr .a1 (by decide) (by decide), h1,
          BitVec.add_zero], rfl⟩
      · exact ⟨Reg.noConfusion, by dsimp only [RVal.eval, rf2]; rw [hR2,
          regFile_get_set_of_ne _ (by decide), hR1, regFile_get_set_same _ (by decide)], trivial⟩
      · exact ⟨Reg.noConfusion, by dsimp only [RVal.eval, rf2]; rw [hR2,
          regFile_get_set_same _ (by decide)], trivial⟩
    obtain ⟨_, u3, hB3, hL3, ⟨hP3, hR3, hM3⟩, _, hLy3, _, hEq3⟩ :=
      symV2_ckpt_layout env tr_fin_ro_body (cs0 := ⟨0x60006efc#32, r0, m0⟩) hC.1 (frame := rest8)
      (fun cs => (cs.pc, cs.mem, (cs.regs.get .a0).eval, (cs.regs.get .a1).eval,
        (cs.regs.get .a6).eval, (cs.regs.get .sp).eval, (cs.regs.get .s2).eval,
        (cs.regs.get .s8).eval, (cs.regs.get .s10).eval, (cs.regs.get .s11).eval))
      (0x60006f38#32, m1, rf2.X10 + 8#32, b8 + 8#32, rf2.X16, rf2.X2, rf2.X18, rf2.X24, rf2.X26,
        rf2.X27)
      ⟨hP2, hAg0, cryptoMemV2_mk1_matches (Nat.le_of_lt (bv32_nw_sram hSpan h8w8Le)) hMu2⟩
      ⟨hSp8, trivial, trivial, trivial, trivial, trivial⟩ (hD2 ▸ hD1 ▸ hL) rfl
    simp only [Prod.mk.injEq] at hEq3
    rcases hEq3 with ⟨eP, eM, eA0, eA1, eA6, eSp, eS2, eS8, eS10, eS11⟩
    have hM3' := (cryptoMemV2_mk1_unmatch (eM ▸ hM3)).2
    have hPr : ∀ r, r ≠ .a3 → r ≠ .a4 →
        u2.mach.data.regs.get r = s.mach.data.regs.get r := fun r h3 h4 => by
      rw [hR2, regFile_get_set_of_ne _ h4.symm, hR1, regFile_get_set_of_ne _ h3.symm]
    have hA0u3 : u3.mach.data.regs.get .a0 =
        HW_SEG_LKEY_MEM + 0x600#32 + BitVec.ofNat 32 (8 * (w + 1)) := by
      rw [(hR3 .a0).1, eA0, show rf2.X10 = u2.mach.data.regs.get .a0 from rfl,
          hPr .a0 (by decide) (by decide), h0, BitVec.add_assoc,
          show (8#32 : BitVec 32) = BitVec.ofNat 32 8 from rfl, ← BitVec.ofNat_add, ← Nat.mul_succ]
    have hA1u3 : u3.mach.data.regs.get .a1 = dst + BitVec.ofNat 32 (8 * (w + 1)) := by
      rw [(hR3 .a1).1, eA1]; dsimp only [b8]
      rw [BitVec.add_assoc, show (8#32 : BitVec 32) = BitVec.ofNat 32 8 from rfl,
          ← BitVec.ofNat_add, ← Nat.mul_succ]
    have hA6u3 : u3.mach.data.regs.get .a6 = dst + 64#32 := by
      rw [(hR3 .a6).1, eA6, show rf2.X16 = u2.mach.data.regs.get .a6 from rfl,
          hPr .a6 (by decide) (by decide), h6]
    obtain ⟨u4, hBrS, hP4, hR4, hD4, hL4⟩ :=
      boot0Step_br_ex (env := env) .bne (hP3.trans (congrArg pc64 eP)) hC.2.2.2 (fun _ => by decide)
    have hBrEv : BrKind.bne.eval (u3.mach.data.regs.get .a1) (u3.mach.data.regs.get .a6) =
      decide (w + 1 < 8) := by
      rw [hA1u3, hA6u3]; unfold BrKind.eval; by_cases hlt : w + 1 < 8
      · have h8w1Lt : 8 * (w + 1) < 64 := Nat.mul_lt_mul_of_pos_left hlt (by decide)
        have h8w1_32 : 8 * (w + 1) < 2 ^ 32 := Nat.lt_trans h8w1Lt (by decide)
        have hNe : dst + BitVec.ofNat 32 (8 * (w + 1)) ≠ dst + 64#32 := fun heq => by
          have h := congrArg BitVec.toNat heq
          rw [bv32_add_toNat_noWrap _ _ (by
                rw [bv32_ofNat_toNat_lt _ h8w1_32]
                exact Nat.lt_trans (Nat.add_lt_add_left h8w1Lt _) hNW),
              bv32_add_toNat_noWrap _ _ hNW, bv32_ofNat_toNat_lt _ h8w1_32] at h
          exact Nat.ne_of_lt h8w1Lt (Nat.add_left_cancel h)
        simp [hlt, hNe]
      · have hw7 : w + 1 = 8 := Nat.le_antisymm (Nat.succ_le_of_lt hw) (Nat.le_of_not_lt hlt)
        simp [hw7]
    rw [show (if BrKind.bne.eval (u3.mach.data.regs.get .a1) (u3.mach.data.regs.get .a6) =
        true then 0x60006f38#32 + (-64 : Int64).toBitVec.setWidth 32
        else 0x60006f38#32 + 4#32) = if w + 1 < 8 then 0x60006ef8#32 else 0x60006f3c#32 by
          rw [hBrEv]; by_cases hlt : w + 1 < 8 <;> simp [hlt] <;> decide] at hP4
    have hMemBack : ((CryptoRegionV2.byte dst 64 (fun idx =>
        if 8 * w ≤ idx ∧ idx < 8 * w + 8 then
          let b := idx - 8 * w
          if b < 4 then UInt8.ofBitVec ((vLo >>> (8 * b)).setWidth 8)
            else UInt8.ofBitVec ((vHi >>> (8 * (b - 4))).setWidth 8)
        else f idx)).asSep ⋆ frame) u4.mach.data.dmem := by
      let g := fun idx => if 8 * w ≤ idx ∧ idx < 8 * w + 8 then
        let b := idx - 8 * w
        if b < 4 then UInt8.ofBitVec ((vLo >>> (8 * b)).setWidth 8)
          else UInt8.ofBitVec ((vHi >>> (8 * (b - 4))).setWidth 8) else f idx
      have hS1' := byteRegionV2_split_at dst (8 * w) (64 - 8 * w) g (h8wSum.symm ▸ by decide)
      rw [h8wSum] at hS1'
      have hS2' := byteRegionV2_split_at b8 8 (64 - 8 * w - 8) (fun i => g (8 * w + i))
        (h8RemSum.symm ▸ Nat.le_trans (Nat.sub_le _ _) (by decide))
      rw [h8RemSum] at hS2'
      rw [hD4, hS1', hS2',
          byteRegionV2_congr dst (8 * w) g f (fun i hi => by
            dsimp only [g]
            simp [show ¬(8 * w ≤ i ∧ i < 8 * w + 8) from fun h => Nat.not_le.mpr hi h.1]),
          byteRegionV2_congr _ (64 - 8 * w - 8) (fun i => g (8 * w + (8 + i)))
            (fun i => f (8 * w + (8 + i))) (fun i _ => by
            dsimp only [g]; simp [show ¬(8 * w + (8 + i) < 8 * w + 8) from
              Nat.not_lt.mpr (Nat.add_assoc (8 * w) 8 i ▸ Nat.le_add_right _ i)]),
          byteRegionV2_congr b8 8 (fun i => g (8 * w + i)) f8 (fun j hj => by
            rcases ch_lt8_cases hj with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
              (dsimp only [g, f8]; simp))]
      dsimp only [rest8] at hM3'; dsimp only [b8] at hM3' ⊢; exact chSep hM3'
    have hR4p (r : Reg) (hr : u3.mach.data.regs.get r = u2.mach.data.regs.get r)
        (h3 : decide (r ≠ .a3) = true) (h4 : decide (r ≠ .a4) = true) :
        u4.mach.data.regs.get r = s.mach.data.regs.get r :=
      (congrArg (·.get r) hR4).trans
        (hr.trans (hPr r (of_decide_eq_true h3) (of_decide_eq_true h4)))
    refine ⟨u4, vHi, vLo,
        ((boot0Steps_one hS0).trans (boot0Steps_one hS1)).trans (hB3.trans (boot0Steps_one hBrS)),
      hP4, by rw [hL4, hL3, hL2, hL1]; rfl, hD4 ▸ hLy3, hMemBack, hR4 ▸ hA0u3, hR4 ▸ hA1u3,
      hR4 ▸ hA6u3, hR4p .sp ((hR3 .sp).1.trans eSp) rfl rfl,
      hR4p .s2 ((hR3 .s2).1.trans eS2) rfl rfl, hR4p .s8 ((hR3 .s8).1.trans eS8) rfl rfl,
      hR4p .s10 ((hR3 .s10).1.trans eS10) rfl rfl, hR4p .s11 ((hR3 .s11).1.trans eS11) rfl rfl⟩
  have hIter : ∀ m, m ≤ 8 → ∃ (k : Nat) (s' : MmioState 32) (rHi rLo : Nat → BitVec 32),
      Boot0Steps env k st s' ∧ s'.mach.pc = pc64 (if m < 8 then 0x60006ef8#32 else 0x60006f3c#32) ∧
      s'.mmioLog = (((List.range m).map fun w =>
        [.read (HW_SEG_LKEY_MEM + 0x600#32 + BitVec.ofNat 32 (8 * w + 4)) (rHi w) 32,
         .read (HW_SEG_LKEY_MEM + 0x600#32 + BitVec.ofNat 32 (8 * w)) (rLo w) 32]).flatten).reverse
        ++ st.mmioLog ∧ Bao1xMmioMemLayout s'.mach.data.dmem ∧
      ((CryptoRegionV2.byte dst 64 (fun idx =>
        if idx < 8 * m then
          let w := idx / 8; let b := idx % 8
          if b < 4 then UInt8.ofBitVec ((rLo w >>> (8 * b)).setWidth 8)
            else UInt8.ofBitVec ((rHi w >>> (8 * (b - 4))).setWidth 8)
        else f0 idx)).asSep ⋆ frame) s'.mach.data.dmem ∧
      s'.mach.data.regs.get .a0 = HW_SEG_LKEY_MEM + 0x600#32 + BitVec.ofNat 32 (8 * m) ∧
      s'.mach.data.regs.get .a1 = dst + BitVec.ofNat 32 (8 * m) ∧
      s'.mach.data.regs.get .a6 = dst + 64#32 ∧
      s'.mach.data.regs.get .sp = st.mach.data.regs.get .sp ∧
      s'.mach.data.regs.get .s2 = st.mach.data.regs.get .s2 ∧
      s'.mach.data.regs.get .s8 = st.mach.data.regs.get .s8 ∧
      s'.mach.data.regs.get .s10 = st.mach.data.regs.get .s10 ∧
      s'.mach.data.regs.get .s11 = st.mach.data.regs.get .s11 := by
    intro m; induction m with
    | zero => intro _; exact ⟨0, st, fun _ => 0#32, fun _ => 0#32, .refl _, hPc, rfl, hLay,
        by rw [byteRegionV2_congr dst 64 _ f0 (fun _ _ => by simp)]; exact hMem,
        by rw [show 8 * 0 = 0 from rfl, BitVec.add_zero]; exact hA0,
        by rw [show 8 * 0 = 0 from rfl, BitVec.add_zero]; exact hA1, hA6, rfl, rfl, rfl, rfl, rfl⟩
    | succ m ih =>
      intro hm; have hmLt8 : m < 8 := Nat.lt_of_succ_le hm
      obtain ⟨k1, s1, rH1, rL1, hB1, hP1, hLg1, hLy1, hM1, h0_1, h1_1, h6_1, hSp1, hS21, hS81,
        hS101, hS111⟩ := ih (Nat.le_of_lt hmLt8)
      simp only [hmLt8, ↓reduceIte] at hP1
      obtain ⟨s2, vH, vL, hB2, hP2, hLg2, hLy2, hM2, h0_2, h1_2, h6_2, hSp2, hS22, hS82, hS102,
        hS112⟩ := hOne m _ s1 hmLt8 hLy1 hP1 h0_1 h1_1 h6_1 hM1
      let rH2 := fun w => if w == m then vH else rH1 w
      let rL2 := fun w => if w == m then vL else rL1 w
      rw [byteRegionV2_congr dst 64 _ (fun idx => if idx < 8 * (m + 1) then
        let w := idx / 8; let b := idx % 8
        if b < 4 then UInt8.ofBitVec ((rL2 w >>> (8 * b)).setWidth 8)
          else UInt8.ofBitVec ((rH2 w >>> (8 * (b - 4))).setWidth 8)
        else f0 idx) (fun idx _ => by
        by_cases hC : 8 * m ≤ idx ∧ idx < 8 * m + 8
        · have hSubLt8 : idx - 8 * m < 8 := Nat.sub_lt_left_of_lt_add hC.1 hC.2
          have hDiv : idx / 8 = m := by
            rw [← Nat.add_sub_cancel' hC.1, Nat.mul_add_div (by decide : 0 < 8),
                Nat.div_eq_of_lt hSubLt8, Nat.add_zero]
          have hMod : idx % 8 = idx - 8 * m := by
            conv => lhs; rw [← Nat.add_sub_cancel' hC.1]
            rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hSubLt8]
          simp [hC, show idx < 8 * (m + 1) from Nat.mul_succ 8 m ▸ hC.2, hDiv, hMod, rH2, rL2]
        · by_cases hP : idx < 8 * m
          · have hNe : idx / 8 ≠ m := Nat.ne_of_lt (Nat.div_lt_of_lt_mul hP)
            have hLt' := Nat.lt_trans hP
              (Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self m) (by decide))
            simp [hC, hP, hLt', rH2, rL2, hNe]
          · simp [hC, hP, show ¬ (idx < 8 * (m + 1)) from fun hlt =>
              hC ⟨Nat.le_of_not_lt hP, Nat.mul_succ 8 m ▸ hlt⟩])] at hM2
      refine ⟨k1 + 19, s2, rH2, rL2, hB1.trans hB2, hP2, ?_, hLy2, hM2, h0_2, h1_2, h6_2,
        hSp2.trans hSp1, hS22.trans hS21, hS82.trans hS81, hS102.trans hS101, hS112.trans hS111⟩
      let ev := fun (rH rL : Nat → BitVec 32) w =>
        [MmioEvent.read (HW_SEG_LKEY_MEM + 0x600#32 + BitVec.ofNat 32 (8 * w + 4)) (rH w) 32,
         MmioEvent.read (HW_SEG_LKEY_MEM + 0x600#32 + BitVec.ofNat 32 (8 * w)) (rL w) 32]
      have hMapEq : (List.range m).map (ev rH1 rL1) = (List.range m).map (ev rH2 rL2) :=
        List.map_congr_left fun w hw => by
          rw [List.mem_range] at hw; simp [ev, rH2, rL2, Nat.ne_of_lt hw]
      rw [hLg2, hLg1]; change _ = (((List.range (m + 1)).map (ev rH2 rL2)).flatten).reverse ++ _
      rw [List.range_succ, List.map_append, List.map_singleton, List.flatten_append,
          List.flatten_singleton, List.reverse_append, ← hMapEq]; simp [ev, rH2, rL2]
  obtain ⟨k, s', rHi, rLo, hB, hP, hLg, hLy, hM, _, _, _, hSp', hS2', hS8', hS10', hS11'⟩ :=
    hIter 8 (Nat.le_refl 8)
  simp only [Nat.lt_irrefl, ↓reduceIte] at hP
  rw [byteRegionV2_congr dst 64 _ (fun idx => let w := idx / 8; let b := idx % 8
    if b < 4 then UInt8.ofBitVec ((rLo w >>> (8 * b)).setWidth 8)
      else UInt8.ofBitVec ((rHi w >>> (8 * (b - 4))).setWidth 8))
    (fun idx hi => by simp [hi])] at hM
  exact ⟨k, s', _, rHi, rLo, hB, hP, hLg, hLy, rfl, hM, hSp', hS2', hS8', hS10', hS11'⟩

end -- public section
end LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0
