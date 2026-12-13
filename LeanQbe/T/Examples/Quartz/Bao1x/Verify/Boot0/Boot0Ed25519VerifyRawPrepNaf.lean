/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0Ed25519VerifyRawPrepScalar
import LeanQbe.T.Logic.FrameCalc.Lemmas
meta import LeanQbe.T.Logic.FrameCalc.Tactic

/-!
# `VerifyingKey::verify_raw` Segment C & Combined Segments B + C (`0x6001_311a..0x6001_3490`)
(`LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0Ed25519VerifyRawPrepNaf`)

Strictly `<= std3` (`[propext, Classical.choice, Quot.sound]`), zero-`sorry`, zero-`native_decide`,
zero-`bv_decide` RV32IMAC machine-code proof of `VerifyingKey::verify_raw` Segment C
(`0x6001_3398..0x6001_3490`: Negate `A`, `2× naf5`, leading-zero scan, `2× NafLookupTable5::from`)
composed with Segment B (`vr_segment_b_correct`) into `bao1xBoot0_verify_raw_scalar_naf_correct`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 550

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0

open Kraken.RISCV
open LeanQbe.T.Examples.Crypto.Ed25519

public section

private noncomputable def tr_c_cp1 : VrTrace := [
  (0x60013398#32, 2, .ADDI .a1 .sp (.int64 208)), (0x6001339a#32, 4, .ADDI .a0 .sp (.int64 1136)),
  (0x6001339e#32, 4, .ADDI .a2 .x0 (.int64 40)), (0x600133a2#32, 4, .AUIPC .ra (.int64 1)),
  (0x600133a6#32, 4, .JALR .ra .ra (.int64 (-1454)))]
private noncomputable def tr_c_neg1 : VrTrace := [
  (0x600133aa#32, 4, .ADDI .a0 .sp (.int64 1136)), (0x600133ae#32, 4, .AUIPC .ra (.int64 1048574)),
  (0x600133b2#32, 4, .JALR .ra .ra (.int64 (-990)))]
private noncomputable def tr_c_cp2 : VrTrace := [
  (0x600133b6#32, 2, .ADDI .a1 .sp (.int64 248)), (0x600133b8#32, 2, .ADDI .a0 .sp (.int64 504)),
  (0x600133ba#32, 4, .ADDI .a2 .x0 (.int64 40)), (0x600133be#32, 4, .AUIPC .ra (.int64 1)),
  (0x600133c2#32, 4, .JALR .ra .ra (.int64 (-1482)))]
private noncomputable def tr_c_cp3 : VrTrace := [
  (0x600133c6#32, 2, .ADDI .a1 .sp (.int64 288)), (0x600133c8#32, 2, .ADDI .a0 .sp (.int64 544)),
  (0x600133ca#32, 4, .ADDI .a2 .x0 (.int64 40)), (0x600133ce#32, 4, .AUIPC .ra (.int64 1)),
  (0x600133d2#32, 4, .JALR .ra .ra (.int64 (-1498)))]
private noncomputable def tr_c_cp4 : VrTrace := [
  (0x600133d6#32, 2, .ADDI .a1 .sp (.int64 328)), (0x600133d8#32, 4, .ADDI .a0 .sp (.int64 2047)),
  (0x600133dc#32, 4, .ADDI .a0 .a0 (.int64 369)), (0x600133e0#32, 4, .ADDI .a2 .x0 (.int64 40)),
  (0x600133e4#32, 4, .AUIPC .ra (.int64 1)), (0x600133e8#32, 4, .JALR .ra .ra (.int64 (-1520)))]
private noncomputable def tr_c_neg2 : VrTrace := [
  (0x600133ec#32, 4, .ADDI .a0 .sp (.int64 2047)), (0x600133f0#32, 4, .ADDI .a0 .a0 (.int64 369)),
  (0x600133f4#32, 4, .AUIPC .ra (.int64 1048574)),
  (0x600133f8#32, 4, .JALR .ra .ra (.int64 (-1060)))]
private noncomputable def tr_c_cp5 : VrTrace := [
  (0x600133fc#32, 2, .ADDI .a0 .sp (.int64 464)), (0x600133fe#32, 4, .ADDI .a1 .sp (.int64 1136)),
  (0x60013402#32, 4, .ADDI .a2 .x0 (.int64 40)), (0x60013406#32, 4, .AUIPC .ra (.int64 1)),
  (0x6001340a#32, 4, .JALR .ra .ra (.int64 (-1554)))]
private noncomputable def tr_c_cp6 : VrTrace := [
  (0x6001340e#32, 2, .ADDI .a0 .sp (.int64 584)), (0x60013410#32, 4, .ADDI .a1 .sp (.int64 2047)),
  (0x60013414#32, 4, .ADDI .a1 .a1 (.int64 369)), (0x60013418#32, 4, .ADDI .a2 .x0 (.int64 40)),
  (0x6001341c#32, 4, .AUIPC .ra (.int64 1)), (0x60013420#32, 4, .JALR .ra .ra (.int64 (-1576)))]
private noncomputable def tr_c_naf1 : VrTrace := [
  (0x60013424#32, 2, .ADDI .s0 .sp (.int64 400)), (0x60013426#32, 2, .ADDI .a0 .sp (.int64 624)),
  (0x60013428#32, 2, .ADDI .a1 .sp (.int64 432)), (0x6001342a#32, 2, .ADDI .s1 .sp (.int64 624)),
  (0x6001342c#32, 4, .AUIPC .ra (.int64 1048574)), (0x60013430#32, 4, .JALR .ra .ra (.int64 1110))]
private noncomputable def tr_c_naf2 : VrTrace := [
  (0x60013434#32, 2, .ADDI .a0 .sp (.int64 880)), (0x60013436#32, 2, .ADD .a1 .x0 .s0),
  (0x60013438#32, 4, .AUIPC .ra (.int64 1048574)), (0x6001343c#32, 4, .JALR .ra .ra (.int64 1098))]
private noncomputable def tr_c_sc_init : VrTrace := [
  (0x60013440#32, 4, .ADDI .a0 .x0 (.int64 255))]
private noncomputable def tr_c_sc1 : VrTrace := [
  (0x60013444#32, 2, .ADD .s0 .x0 .a0), (0x60013446#32, 2, .ADD .a0 .a0 .s1),
  (0x60013448#32, 4, .LBU .a0 ⟨.a0, (.int64 0)⟩)]
private noncomputable def tr_c_sc2 : VrTrace := [
  (0x60013450#32, 4, .ADD .a0 .s3 .s0), (0x60013454#32, 4, .LBU .a1 ⟨.a0, (.int64 0)⟩),
  (0x60013458#32, 4, .ADDI .a0 .s0 (.int64 (-1)))]
private noncomputable def tr_c_tbl1 : VrTrace := [
  (0x6001345e#32, 4, .ADDI .a0 .sp (.int64 1136)), (0x60013462#32, 2, .ADDI .a1 .sp (.int64 464)),
  (0x60013464#32, 4, .ADDI .s6 .sp (.int64 1136)), (0x60013468#32, 4, .AUIPC .ra (.int64 1048574)),
  (0x6001346c#32, 4, .JALR .ra .ra (.int64 1362))]
private noncomputable def tr_c_tbl2 : VrTrace := [
  (0x60013470#32, 4, .LUI .a1 (.int64 393239)), (0x60013474#32, 4, .ADDI .a1 .a1 (.int64 (-1920))),
  (0x60013478#32, 4, .ADDI .a0 .sp (.int64 2047)), (0x6001347c#32, 4, .ADDI .a0 .a0 (.int64 369)),
  (0x60013480#32, 4, .ADDI .s7 .sp (.int64 2047)), (0x60013484#32, 4, .ADDI .s7 .s7 (.int64 369)),
  (0x60013488#32, 4, .AUIPC .ra (.int64 1048574)), (0x6001348c#32, 4, .JALR .ra .ra (.int64 1330))]


private theorem chk_bc_c :
    boot0CheckTrace tr_c_cp1 ∧ boot0CheckTrace tr_c_neg1 ∧ boot0CheckTrace tr_c_cp2 ∧
    boot0CheckTrace tr_c_cp3 ∧ boot0CheckTrace tr_c_cp4 ∧ boot0CheckTrace tr_c_neg2 ∧
    boot0CheckTrace tr_c_cp5 ∧ boot0CheckTrace tr_c_cp6 ∧ boot0CheckTrace tr_c_naf1 ∧
    boot0CheckTrace tr_c_naf2 ∧ boot0CheckTrace tr_c_sc_init ∧ boot0CheckTrace tr_c_sc1 ∧
    boot0CheckTrace tr_c_sc2 ∧ boot0CheckTrace tr_c_tbl1 ∧ boot0CheckTrace tr_c_tbl2 := by decide


private theorem chk_c_br :
    boot0FetchDecode 0x6001344c#32 = some (2, ⟨.BNE .a0 .x0 (.int64 18)⟩) ∧
    boot0FetchDecode 0x6001344e#32 = some (2, ⟨.BEQ .s0 .x0 (.int64 16)⟩) ∧
    boot0FetchDecode 0x6001345c#32 = some (2, ⟨.BEQ .a1 .x0 (.int64 (-24))⟩) := by decide

/-! ## 6. Segment C (`0x6001_3398..0x6001_3490`): Negate `A`, `2× naf5`, Scan, `2× NafTable5` -/

/-- Single `tr_c_sc1` step (`0x6001_3444..0x6001_344c`): `s0 := i`, `a0 := aNaf[i]`. -/
private theorem vr_scan_sc1 {env : MmioEnv 32} {spF s2V : BitVec 32} {i : Nat}
    {aNaf bNaf : Nat → UInt8} (fr : Mem 32 → Prop) (hi : i < 256) (u : MmioState 32)
    (hPc : u.mach.pc = pc64 0x60013444#32) (hSp : u.mach.data.regs.get .sp = spF)
    (hA0 : u.mach.data.regs.get .a0 = BitVec.ofNat 32 i)
    (hS1 : u.mach.data.regs.get .s1 = spF + 624#32) (hS2 : u.mach.data.regs.get .s2 = s2V)
    (hS3 : u.mach.data.regs.get .s3 = spF + 880#32)
    (hMu : (CryptoMemV2.mk (.byte (spF + 624#32) 256 aNaf) (.byte (spF + 880#32) 256 bNaf)
      .empty .empty .empty .empty).Matches fr u.mach.data.dmem) :
    ∃ v1, Boot0Steps env 3 u v1 ∧ v1.mmioLog = u.mmioLog ∧
      v1.mach.pc = pc64 0x6001344c#32 ∧ v1.mach.data.regs.get .sp = spF ∧
      v1.mach.data.regs.get .s0 = BitVec.ofNat 32 i ∧
      v1.mach.data.regs.get .s1 = spF + 624#32 ∧ v1.mach.data.regs.get .s2 = s2V ∧
      v1.mach.data.regs.get .s3 = spF + 880#32 ∧
      v1.mach.data.regs.get .a0 = (aNaf i).toBitVec.zeroExtend 32 ∧
      (CryptoMemV2.mk (.byte (spF + 624#32) 256 aNaf) (.byte (spF + 880#32) 256 bNaf)
        .empty .empty .empty .empty).Matches fr v1.mach.data.dmem := by
  have hT := chk_bc_c
  let mS : CryptoMemV2 :=
    ⟨.byte (spF + 624#32) 256 aNaf, .byte (spF + 880#32) 256 bNaf, .empty, .empty, .empty, .empty⟩
  let rf := u.mach.data.regs
  let r1 : CryptoRegsV2 :=
    ⟨⟨⟨.val 0#32, .val rf.X1, .val spF, .val rf.X3⟩,
      ⟨.val rf.X4, .val rf.X5, .val rf.X6, .val rf.X7⟩,
      ⟨.val rf.X8, .ptr 0 (spF + 624#32) 0#32, .val (BitVec.ofNat 32 i), .val rf.X11⟩,
      ⟨.val rf.X12, .val rf.X13, .val rf.X14, .val rf.X15⟩⟩,
     ⟨⟨.val rf.X16, .val rf.X17, .val s2V, .val (spF + 880#32)⟩,
      ⟨.val rf.X20, .val rf.X21, .val rf.X22, .val rf.X23⟩,
      ⟨.val rf.X24, .val rf.X25, .val rf.X26, .val rf.X27⟩,
      ⟨.val rf.X28, .val rf.X29, .val rf.X30, .val rf.X31⟩⟩⟩
  have hAg1 : r1.agrees mS rf := by
    intro r; cases r <;> dsimp only [r1, CryptoRegsV2.get, RBank16.get, RQuad.get, RVal.eval,
      RVal.Valid, mS, CryptoMemV2.baseOf, CryptoRegionV2.base]
    · exact ⟨rfl, trivial⟩
    · exact ⟨rfl, trivial⟩
    · exact ⟨hSp, trivial⟩
    · exact ⟨rfl, trivial⟩
    · exact ⟨rfl, trivial⟩
    · exact ⟨rfl, trivial⟩
    · exact ⟨rfl, trivial⟩
    · exact ⟨rfl, trivial⟩
    · exact ⟨rfl, trivial⟩
    · exact ⟨hS1.trans (BitVec.add_zero _).symm, rfl⟩
    · exact ⟨hA0, trivial⟩
    · exact ⟨rfl, trivial⟩
    · exact ⟨rfl, trivial⟩
    · exact ⟨rfl, trivial⟩
    · exact ⟨rfl, trivial⟩
    · exact ⟨rfl, trivial⟩
    · exact ⟨rfl, trivial⟩
    · exact ⟨rfl, trivial⟩
    · exact ⟨hS2, trivial⟩
    · exact ⟨hS3, trivial⟩
    · exact ⟨rfl, trivial⟩
    · exact ⟨rfl, trivial⟩
    · exact ⟨rfl, trivial⟩
    · exact ⟨rfl, trivial⟩
    · exact ⟨rfl, trivial⟩
    · exact ⟨rfl, trivial⟩
    · exact ⟨rfl, trivial⟩
    · exact ⟨rfl, trivial⟩
    · exact ⟨rfl, trivial⟩
    · exact ⟨rfl, trivial⟩
    · exact ⟨rfl, trivial⟩
    · exact ⟨rfl, trivial⟩
  have hOffN : (0#32 + BitVec.ofNat 32 i).toNat = i := by
    rw [BitVec.zero_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  let r1m := (r1.set .s0 (.val (0#32 + BitVec.ofNat 32 i))).set .a0
    (.ptr 0 (spF + 624#32) (0#32 + BitVec.ofNat 32 i))
  have hLbu := symV2_lbu0_byte 4 .a0 .a0 0x60013448#32 (spF + 624#32) 0 256 aNaf
    (0#32 + BitVec.ofNat 32 i) r1m mS rfl rfl (by rw [hOffN]; omega)
  rw [hOffN] at hLbu
  have hRun1 : cryptoSymTraceV2 tr_c_sc1 ⟨0x60013444#32, r1, mS⟩ =
      some ⟨0x6001344c#32, r1m.set .a0 (.val ((aNaf i).toBitVec.zeroExtend 32)), mS⟩ :=
    symV2_cons rfl rfl (symV2_cons rfl rfl (symV2_cons rfl hLbu rfl))
  obtain ⟨v1, hBv1, hLv1, ⟨hPv1, hRv1, hMv1⟩⟩ :=
    cryptoSymTraceV2_sound env tr_c_sc1 hT.2.2.2.2.2.2.2.2.2.2.2.1 ⟨hPc, hAg1, hMu⟩ hRun1
  exact ⟨v1, hBv1, hLv1, hPv1, (hRv1 .sp).1, (hRv1 .s0).1.trans (BitVec.zero_add _),
    (hRv1 .s1).1.trans (BitVec.add_zero _), (hRv1 .s2).1, (hRv1 .s3).1, (hRv1 .a0).1, hMv1⟩

/-- Single `tr_c_sc2` step (`0x6001_3450..0x6001_345c`): `a1 := bNaf[k+1]`, `a0 := k`. -/
private theorem vr_scan_sc2 {env : MmioEnv 32} {spF s2V : BitVec 32} {k : Nat}
    {aNaf bNaf : Nat → UInt8} (fr : Mem 32 → Prop) (hk : k + 1 < 256) (u : MmioState 32)
    (hPc : u.mach.pc = pc64 0x60013450#32) (hSp : u.mach.data.regs.get .sp = spF)
    (hS0 : u.mach.data.regs.get .s0 = BitVec.ofNat 32 (k + 1))
    (hS1 : u.mach.data.regs.get .s1 = spF + 624#32) (hS2 : u.mach.data.regs.get .s2 = s2V)
    (hS3 : u.mach.data.regs.get .s3 = spF + 880#32)
    (hMu : (CryptoMemV2.mk (.byte (spF + 624#32) 256 aNaf) (.byte (spF + 880#32) 256 bNaf)
      .empty .empty .empty .empty).Matches fr u.mach.data.dmem) :
    ∃ v4, Boot0Steps env 3 u v4 ∧ v4.mmioLog = u.mmioLog ∧
      v4.mach.pc = pc64 0x6001345c#32 ∧ v4.mach.data.regs.get .sp = spF ∧
      v4.mach.data.regs.get .s0 = BitVec.ofNat 32 (k + 1) ∧
      v4.mach.data.regs.get .s1 = spF + 624#32 ∧ v4.mach.data.regs.get .s2 = s2V ∧
      v4.mach.data.regs.get .s3 = spF + 880#32 ∧
      v4.mach.data.regs.get .a1 = (bNaf (k + 1)).toBitVec.zeroExtend 32 ∧
      v4.mach.data.regs.get .a0 = BitVec.ofNat 32 k ∧
      (CryptoMemV2.mk (.byte (spF + 624#32) 256 aNaf) (.byte (spF + 880#32) 256 bNaf)
        .empty .empty .empty .empty).Matches fr v4.mach.data.dmem := by
  have hT := chk_bc_c
  let mS : CryptoMemV2 :=
    ⟨.byte (spF + 624#32) 256 aNaf, .byte (spF + 880#32) 256 bNaf, .empty, .empty, .empty, .empty⟩
  let rf := u.mach.data.regs
  let r2 : CryptoRegsV2 :=
    ⟨⟨⟨.val 0#32, .val rf.X1, .val spF, .val rf.X3⟩,
      ⟨.val rf.X4, .val rf.X5, .val rf.X6, .val rf.X7⟩,
      ⟨.val (BitVec.ofNat 32 (k + 1)), .val (spF + 624#32), .val rf.X10, .val rf.X11⟩,
      ⟨.val rf.X12, .val rf.X13, .val rf.X14, .val rf.X15⟩⟩,
     ⟨⟨.val rf.X16, .val rf.X17, .val s2V, .ptr 1 (spF + 880#32) 0#32⟩,
      ⟨.val rf.X20, .val rf.X21, .val rf.X22, .val rf.X23⟩,
      ⟨.val rf.X24, .val rf.X25, .val rf.X26, .val rf.X27⟩,
      ⟨.val rf.X28, .val rf.X29, .val rf.X30, .val rf.X31⟩⟩⟩
  have hAg2 : r2.agrees mS rf := by
    intro r; cases r <;> dsimp only [r2, CryptoRegsV2.get, RBank16.get, RQuad.get, RVal.eval,
      RVal.Valid, mS, CryptoMemV2.baseOf, CryptoRegionV2.base]
    · exact ⟨rfl, trivial⟩
    · exact ⟨rfl, trivial⟩
    · exact ⟨hSp, trivial⟩
    · exact ⟨rfl, trivial⟩
    · exact ⟨rfl, trivial⟩
    · exact ⟨rfl, trivial⟩
    · exact ⟨rfl, trivial⟩
    · exact ⟨rfl, trivial⟩
    · exact ⟨hS0, trivial⟩
    · exact ⟨hS1, trivial⟩
    · exact ⟨rfl, trivial⟩
    · exact ⟨rfl, trivial⟩
    · exact ⟨rfl, trivial⟩
    · exact ⟨rfl, trivial⟩
    · exact ⟨rfl, trivial⟩
    · exact ⟨rfl, trivial⟩
    · exact ⟨rfl, trivial⟩
    · exact ⟨rfl, trivial⟩
    · exact ⟨hS2, trivial⟩
    · exact ⟨hS3.trans (BitVec.add_zero _).symm, rfl⟩
    · exact ⟨rfl, trivial⟩
    · exact ⟨rfl, trivial⟩
    · exact ⟨rfl, trivial⟩
    · exact ⟨rfl, trivial⟩
    · exact ⟨rfl, trivial⟩
    · exact ⟨rfl, trivial⟩
    · exact ⟨rfl, trivial⟩
    · exact ⟨rfl, trivial⟩
    · exact ⟨rfl, trivial⟩
    · exact ⟨rfl, trivial⟩
    · exact ⟨rfl, trivial⟩
    · exact ⟨rfl, trivial⟩
  have hOff2N : (0#32 + BitVec.ofNat 32 (k + 1)).toNat = k + 1 := by
    rw [BitVec.zero_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  let r2m := r2.set .a0 (.ptr 1 (spF + 880#32) (0#32 + BitVec.ofNat 32 (k + 1)))
  have hLbu2 := symV2_lbu0_byte 4 .a1 .a0 0x60013454#32 (spF + 880#32) 1 256 bNaf
    (0#32 + BitVec.ofNat 32 (k + 1)) r2m mS rfl rfl (by rw [hOff2N]; omega)
  rw [hOff2N] at hLbu2
  have hRun2 : cryptoSymTraceV2 tr_c_sc2 ⟨0x60013450#32, r2, mS⟩ =
      some ⟨0x6001345c#32,
        ((r2m.set .a1 (.val ((bNaf (k + 1)).toBitVec.zeroExtend 32))).set .a0
          (.val (BitVec.ofNat 32 (k + 1) + (-1#32)))), mS⟩ :=
    symV2_cons rfl rfl (symV2_cons rfl hLbu2 (symV2_cons rfl rfl rfl))
  obtain ⟨v4, hBv4, hLv4, ⟨hPv4, hRv4, hMv4⟩⟩ :=
    cryptoSymTraceV2_sound env tr_c_sc2 hT.2.2.2.2.2.2.2.2.2.2.2.2.1 ⟨hPc, hAg2, hMu⟩ hRun2
  have hA0k : v4.mach.data.regs.get .a0 = BitVec.ofNat 32 k :=
    (hRv4 .a0).1.trans (by
      change BitVec.ofNat 32 (k + 1) + (-1#32) = BitVec.ofNat 32 k
      rw [show BitVec.ofNat 32 (k + 1) = BitVec.ofNat 32 k + 1#32 by
        rw [show (1#32 : BitVec 32) = BitVec.ofNat 32 1 from rfl, ← BitVec.ofNat_add],
        BitVec.add_assoc]; simp)
  exact ⟨v4, hBv4, hLv4, hPv4, (hRv4 .sp).1, (hRv4 .s0).1, (hRv4 .s1).1, (hRv4 .s2).1,
    (hRv4 .s3).1.trans (BitVec.add_zero _), (hRv4 .a1).1, hA0k, hMv4⟩

/-- Executes the leading-zero scan loop (`0x6001_3440..0x6001_345e`), finding `i0 < 256` in `s0`
such that `∀ j, i0 < j → j < 256 → aNaf j = 0 ∧ bNaf j = 0`. -/
private theorem vr_leading_zero_scan {env : MmioEnv 32} {st0 s : MmioState 32}
    {spF : BitVec 32} {c0 : CurveCal12} {aNaf bNaf : Nat → UInt8} (fr : Mem 32 → Prop)
    (hSpAl : spF.toNat % 4 = 0) (hSpNW : spF.toNat + 4192 < 2 ^ 32)
    (hS1 : c0.s1 = spF + 624#32) (hS3 : c0.s3 = spF + 880#32)
    (hAt : CurveAt env st0 s 0x60013440#32 spF c0
      ((CryptoRegionV2.byte (spF + 624#32) 256 aNaf).asSep ⋆
       (CryptoRegionV2.byte (spF + 880#32) 256 bNaf).asSep ⋆ fr)) :
    ∃ s' c1 i0, i0 < 256 ∧
      (∀ j, i0 < j → j < 256 → aNaf j = 0 ∧ bNaf j = 0) ∧
      CurveAt env st0 s' 0x6001345e#32 spF c1
        ((CryptoRegionV2.byte (spF + 624#32) 256 aNaf).asSep ⋆
         (CryptoRegionV2.byte (spF + 880#32) 256 bNaf).asSep ⋆ fr) ∧
      c1.s0 = BitVec.ofNat 32 i0 ∧ c1.s2 = c0.s2 := by
  have hT := chk_bc_c; have hBr := chk_c_br
  have hVA : (CryptoRegionV2.byte (spF + 624#32) 256 aNaf).Valid := by
    have := (vr_slot_valid hSpAl hSpNW 624 64 (fun _ => 0#32) (by decide) (by decide)).2.2
    dsimp only [CryptoRegionV2.Valid]; omega
  have hVB : (CryptoRegionV2.byte (spF + 880#32) 256 bNaf).Valid := by
    have := (vr_slot_valid hSpAl hSpNW 880 64 (fun _ => 0#32) (by decide) (by decide)).2.2
    dsimp only [CryptoRegionV2.Valid]; omega
  obtain ⟨s0, r0, hAt0, hR0, hO0⟩ :=
    aluStep_curveAt tr_c_sc_init hT.2.2.2.2.2.2.2.2.2.2.1 (fun r => (r.get .a0).eval)
      0x60013444#32 spF c0 255#32 hAt rfl
  let mS : CryptoMemV2 :=
    ⟨.byte (spF + 624#32) 256 aNaf, .byte (spF + 880#32) 256 bNaf,
     .empty, .empty, .empty, .empty⟩
  have hLoop : ∀ (i : Nat) (u : MmioState 32), i < 256 →
      (∃ n, Boot0Steps env n st0 u) → u.mmioLog = st0.mmioLog →
      u.mach.pc = pc64 0x60013444#32 → u.mach.data.regs.get .sp = spF →
      u.mach.data.regs.get .a0 = BitVec.ofNat 32 i →
      u.mach.data.regs.get .s1 = spF + 624#32 → u.mach.data.regs.get .s2 = c0.s2 →
      u.mach.data.regs.get .s3 = spF + 880#32 → mS.Matches fr u.mach.data.dmem →
      ∃ s' i0, i0 ≤ i ∧ (∀ j, i0 < j → j ≤ i → aNaf j = 0 ∧ bNaf j = 0) ∧
        (∃ n, Boot0Steps env n st0 s') ∧ s'.mmioLog = st0.mmioLog ∧
        s'.mach.pc = pc64 0x6001345e#32 ∧ s'.mach.data.regs.get .sp = spF ∧
        s'.mach.data.regs.get .s0 = BitVec.ofNat 32 i0 ∧
        s'.mach.data.regs.get .s2 = c0.s2 ∧ mS.Matches fr s'.mach.data.dmem := by
    intro i
    induction i with
    | zero =>
      intro u _ hB hL hPc hSp hA0 hS1u hS2u hS3u hMu
      obtain ⟨v1, hBv1, hLv1, hPv1, hSp1, hS01, _, hS21, _, hA01, hMv1⟩ :=
        vr_scan_sc1 fr (by decide) u hPc hSp hA0 hS1u hS2u hS3u hMu
      obtain ⟨v2, hBr1, hLv2, hPv2, hRv2, hDv2⟩ := boot0Step_bne env hPv1 hBr.1 (by decide)
      by_cases ha : (v1.mach.data.regs.get .a0 != v1.mach.data.regs.get .x0) = true
      · rw [ha] at hPv2; simp only [↓reduceIte] at hPv2
        exact ⟨v2, 0, Nat.le_refl 0, fun _ h1 h2 => by omega,
          ⟨_, hB.choose_spec.trans (hBv1.trans (boot0Steps_one hBr1))⟩,
          by rw [hLv2, hLv1, hL], hPv2.trans (by decide), hRv2 ▸ hSp1, hRv2 ▸ hS01,
          hRv2 ▸ hS21, hDv2 ▸ hMv1⟩
      · have haf : (v1.mach.data.regs.get .a0 != v1.mach.data.regs.get .x0) = false := by
          cases h : (v1.mach.data.regs.get .a0 != v1.mach.data.regs.get .x0) <;> simp_all
        rw [haf] at hPv2; simp only [Bool.false_eq_true, ↓reduceIte] at hPv2
        obtain ⟨v3, hBr2, hLv3, hPv3, hRv3, hDv3⟩ :=
          boot0Step_beq env (hPv2.trans (by decide)) hBr.2.1 (by decide)
        have hS0z : (v2.mach.data.regs.get .s0 == v2.mach.data.regs.get .x0) = true := by
          rw [hRv2, hS01]; rfl
        rw [hS0z] at hPv3; simp only [↓reduceIte] at hPv3
        exact ⟨v3, 0, Nat.le_refl 0, fun _ h1 h2 => by omega,
          ⟨_, hB.choose_spec.trans ((hBv1.trans (boot0Steps_one hBr1)).trans
            (boot0Steps_one hBr2))⟩,
          by rw [hLv3, hLv2, hLv1, hL], hPv3.trans (by decide), hRv3 ▸ hRv2 ▸ hSp1,
          hRv3 ▸ hRv2 ▸ hS01, hRv3 ▸ hRv2 ▸ hS21, hDv3 ▸ hDv2 ▸ hMv1⟩
    | succ k ih =>
      intro u hki hB hL hPc hSp hA0 hS1u hS2u hS3u hMu
      obtain ⟨v1, hBv1, hLv1, hPv1, hSp1, hS01, hS11, hS21, hS31, hA01, hMv1⟩ :=
        vr_scan_sc1 fr hki u hPc hSp hA0 hS1u hS2u hS3u hMu
      obtain ⟨v2, hBr1, hLv2, hPv2, hRv2, hDv2⟩ := boot0Step_bne env hPv1 hBr.1 (by decide)
      by_cases ha : aNaf (k + 1) = 0
      · have hA0z : (v1.mach.data.regs.get .a0 != v1.mach.data.regs.get .x0) = false := by
          rw [hA01, ha]; rfl
        rw [hA0z] at hPv2; simp only [Bool.false_eq_true, ↓reduceIte] at hPv2
        obtain ⟨v3, hBr2, hLv3, hPv3, hRv3, hDv3⟩ :=
          boot0Step_beq env (hPv2.trans (by decide)) hBr.2.1 (by decide)
        have hS0ne : (v2.mach.data.regs.get .s0 == v2.mach.data.regs.get .x0) = false := by
          rw [hRv2, hS01]; change (BitVec.ofNat 32 (k + 1) == 0#32) = false
          apply beq_eq_false_iff_ne.mpr; intro heq
          have := congrArg BitVec.toNat heq
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this; simp at this
        rw [hS0ne] at hPv3; simp only [Bool.false_eq_true, ↓reduceIte] at hPv3
        obtain ⟨v4, hBv4, hLv4, hPv4, hSp4, hS04, hS14, hS24, hS34, hA14, hA04, hMv4⟩ :=
          vr_scan_sc2 fr hki v3 (hPv3.trans (by decide)) (hRv3 ▸ hRv2 ▸ hSp1)
            (hRv3 ▸ hRv2 ▸ hS01) (hRv3 ▸ hRv2 ▸ hS11) (hRv3 ▸ hRv2 ▸ hS21) (hRv3 ▸ hRv2 ▸ hS31)
            (hDv3 ▸ hDv2 ▸ hMv1)
        obtain ⟨v5, hBr3, hLv5, hPv5, hRv5, hDv5⟩ := boot0Step_beq env hPv4 hBr.2.2 (by decide)
        by_cases hb : bNaf (k + 1) = 0
        · have hA1z : (v4.mach.data.regs.get .a1 == v4.mach.data.regs.get .x0) = true := by
            rw [hA14, hb]; rfl
          rw [hA1z] at hPv5; simp only [↓reduceIte] at hPv5
          obtain ⟨s', i0, hi0le, hZero, hBs', hLs', hPs', hSps', hS0s', hS2s', hMs'⟩ :=
            ih v5 (by omega)
              ⟨_, hB.choose_spec.trans (((((hBv1.trans (boot0Steps_one hBr1)).trans
                (boot0Steps_one hBr2)).trans hBv4).trans (boot0Steps_one hBr3)))⟩
              (by rw [hLv5, hLv4, hLv3, hLv2, hLv1, hL]) (hPv5.trans (by decide))
              (hRv5 ▸ hSp4) (hRv5 ▸ hA04) (hRv5 ▸ hS14) (hRv5 ▸ hS24) (hRv5 ▸ hS34)
              (hDv5 ▸ hMv4)
          exact ⟨s', i0, by omega, fun j hj1 hj2 => by
              by_cases hje : j = k + 1
              · subst hje; exact ⟨ha, hb⟩
              · exact hZero j hj1 (by omega),
            hBs', hLs', hPs', hSps', hS0s', hS2s', hMs'⟩
        · have hA1nz : (v4.mach.data.regs.get .a1 == v4.mach.data.regs.get .x0) = false := by
            rw [hA14]; change (((bNaf (k + 1)).toBitVec.zeroExtend 32) == 0#32) = false
            apply beq_eq_false_iff_ne.mpr; intro heq
            have := congrArg BitVec.toNat heq
            change ((bNaf (k + 1)).toBitVec.setWidth 32).toNat = 0 at this
            rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt
              (Nat.lt_trans (bNaf (k + 1)).toBitVec.isLt (by decide))] at this
            exact hb (UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq this))
          rw [hA1nz] at hPv5; simp only [Bool.false_eq_true, ↓reduceIte] at hPv5
          exact ⟨v5, k + 1, Nat.le_refl _, fun _ h1 h2 => by omega,
            ⟨_, hB.choose_spec.trans (((((hBv1.trans (boot0Steps_one hBr1)).trans
              (boot0Steps_one hBr2)).trans hBv4).trans (boot0Steps_one hBr3)))⟩,
            by rw [hLv5, hLv4, hLv3, hLv2, hLv1, hL], hPv5.trans (by decide),
            hRv5 ▸ hSp4, hRv5 ▸ hS04, hRv5 ▸ hS24, hDv5 ▸ hMv4⟩
      · have hA0nz : (v1.mach.data.regs.get .a0 != v1.mach.data.regs.get .x0) = true := by
          rw [hA01]; change (((aNaf (k + 1)).toBitVec.zeroExtend 32) != 0#32) = true
          simp only [bne, beq_eq_false_iff_ne, Bool.not_eq_true']
          intro heq
          have := congrArg BitVec.toNat heq
          change ((aNaf (k + 1)).toBitVec.setWidth 32).toNat = 0 at this
          rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt
            (Nat.lt_trans (aNaf (k + 1)).toBitVec.isLt (by decide))] at this
          exact ha (UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq this))
        rw [hA0nz] at hPv2; simp only [↓reduceIte] at hPv2
        exact ⟨v2, k + 1, Nat.le_refl _, fun _ h1 h2 => by omega,
          ⟨_, hB.choose_spec.trans (hBv1.trans (boot0Steps_one hBr1))⟩,
          by rw [hLv2, hLv1, hL], hPv2.trans (by decide), hRv2 ▸ hSp1,
          hRv2 ▸ hS01, hRv2 ▸ hS21, hDv2 ▸ hMv1⟩
  have hMS0 : mS.Matches fr s0.mach.data.dmem :=
    cryptoMemV2_mk2_matches hVA hVB hAt0.2.2.2.2.2
  obtain ⟨s', i0, hi0le, hZero, hBs', hLs', hPs', hSps', hS0s', hS2s', hMs'⟩ :=
    hLoop 255 s0 (by decide) hAt0.1 hAt0.2.1 hAt0.2.2.1 hAt0.2.2.2.1
      ((hR0 .a0).trans hO0) ((congrArg CurveCal12.s1 hAt0.2.2.2.2.1).trans hS1)
      (congrArg CurveCal12.s2 hAt0.2.2.2.2.1)
      ((congrArg CurveCal12.s3 hAt0.2.2.2.2.1).trans hS3) hMS0
  exact ⟨s', cal12OfRf s'.mach.data.regs, i0, by omega, fun j hj1 hj2 => hZero j hj1 (by omega),
    ⟨hBs', hLs', hPs', hSps', rfl, (cryptoMemV2_mk2_unmatch hMs').2.2⟩, hS0s', hS2s'⟩

/-- **Segment C (`0x6001_3398..0x6001_3490`, Negate `A` + `2× naf5` + Scan + `2× NafTable5`):**
Negates `A`, computes width-5 NAFs for `hCanon` (`aNaf`) and `S` (`bNaf`), scans leading zeros
into `s0 = i0`, and builds `NafLookupTable5` for `edPointNeg A` (`tblA`) and `edPointBase`
(`tblB`), arriving at `PC_VERIFY_RAW_INIT = 0x6001_3490#32`. -/
private theorem vr_segment_c_correct {env : MmioEnv 32} (vc : VerifyRawScalarContracts env)
    {st0 s : MmioState 32} {spCal : BitVec 32} {calWords : Nat} {c0 : CurveCal12}
    {calW axW ayW azW atW s464 s1136 s2416 : Nat → BitVec 32}
    {sB hCanon aNaf0 bNaf0 : Nat → UInt8} {A : ExtPoint}
    (fr : Mem 32 → Prop)
    (hCal : vc.cb.memcpyStack + 584 ≤ calWords ∧ vc.cb.subStack + 584 ≤ calWords ∧
            808 ≤ calWords ∧ vc.asExt.stackWords + 488 ≤ calWords)
    (hVCal : (CryptoRegionV2.word spCal calWords calW).Valid)
    (hCalNW : spCal.toNat + 4 * calWords < 2 ^ 32)
    (hSpFAl : (spCal + BitVec.ofNat 32 (4 * calWords)).toNat % 4 = 0)
    (hSpFNW : (spCal + BitVec.ofNat 32 (4 * calWords)).toNat + 4192 < 2 ^ 32)
    (hS3 : c0.s3 = (spCal + BitVec.ofNat 32 (4 * calWords)) + 880#32)
    (hBAX : Fe2625Bnd (2 ^ 26) axW) (hBAY : Fe2625Bnd (2 ^ 26) ayW)
    (hBAZ : Fe2625Bnd (2 ^ 26) azW) (hBAT : Fe2625Bnd (2 ^ 26) atW)
    (hAX : feVal axW % p25519 = A.X % p25519) (hAY : feVal ayW % p25519 = A.Y % p25519)
    (hAZ : feVal azW % p25519 = A.Z % p25519) (hAT : feVal atW % p25519 = A.T % p25519)
    (hHBnd : leBytesToNat ((List.range 32).map hCanon) < 2 ^ 255)
    (hSBnd : leBytesToNat ((List.range 32).map sB) < 2 ^ 255)
    (hAt : let spF := spCal + BitVec.ofNat 32 (4 * calWords)
      CurveAt env st0 s 0x60013398#32 spF c0
        ((CryptoRegionV2.word spCal calWords calW).asSep ⋆
         ExtPointRegion (spF + 208#32) axW ayW azW atW ⋆
         (CryptoRegionV2.byte (spF + 400#32) 32 sB).asSep ⋆
         (CryptoRegionV2.byte (spF + 432#32) 32 hCanon).asSep ⋆
         (CryptoRegionV2.word (spF + 464#32) 40 s464).asSep ⋆
         (CryptoRegionV2.byte (spF + 624#32) 256 aNaf0).asSep ⋆
         (CryptoRegionV2.byte (spF + 880#32) 256 bNaf0).asSep ⋆
         (CryptoRegionV2.word (spF + 1136#32) 320 s1136).asSep ⋆
         (CryptoRegionV2.word (spF + 2416#32) 320 s2416).asSep ⋆
         (CryptoRegionV2.rodata RODATA_EDWARDS_D2_OFF 40).asSep ⋆
         (CryptoRegionV2.rodata RODATA_BASEPOINT_X_OFF 160).asSep ⋆ fr)) :
    let spF := spCal + BitVec.ofNat 32 (4 * calWords)
    ∃ s' cEnd calW' negAW tblA tblB aNaf bNaf i0, i0 < 256 ∧
      (∀ j, i0 < j → j < 256 → aNaf j = 0 ∧ bNaf j = 0) ∧
      CurveAt env st0 s' 0x60013490#32 spF cEnd
        ((CryptoRegionV2.word spCal calWords calW').asSep ⋆
         ExtPointRegion (spF + 208#32) axW ayW azW atW ⋆
         (CryptoRegionV2.byte (spF + 400#32) 32 sB).asSep ⋆
         (CryptoRegionV2.byte (spF + 432#32) 32 hCanon).asSep ⋆
         (CryptoRegionV2.word (spF + 464#32) 40 negAW).asSep ⋆
         (CryptoRegionV2.byte (spF + 624#32) 256 aNaf).asSep ⋆
         (CryptoRegionV2.byte (spF + 880#32) 256 bNaf).asSep ⋆
         (CryptoRegionV2.word (spF + 1136#32) 320 tblA).asSep ⋆
         (CryptoRegionV2.word (spF + 2416#32) 320 tblB).asSep ⋆
         (CryptoRegionV2.rodata RODATA_EDWARDS_D2_OFF 40).asSep ⋆
         (CryptoRegionV2.rodata RODATA_BASEPOINT_X_OFF 160).asSep ⋆ fr) ∧
      cEnd.s0 = BitVec.ofNat 32 i0 ∧ cEnd.s2 = c0.s2 ∧
      cEnd.s6 = spF + 1136#32 ∧ cEnd.s7 = spF + 2416#32 ∧
      (∀ j < 256, naf5ValidDigit (aNaf j)) ∧ (∀ j < 256, naf5ValidDigit (bNaf j)) ∧
      nafSum aNaf = (leBytesToNat ((List.range 32).map hCanon) : Int) ∧
      nafSum bNaf = (leBytesToNat ((List.range 32).map sB) : Int) ∧
      (∀ j < 8, NafTable5EntryOk (edPointNeg A) tblA j) ∧
      (∀ j < 8, NafTable5EntryOk edPointBase tblB j) := by
  intro spF
  have hT := chk_bc_c
  have h208 := vr_slot_valid hSpFAl hSpFNW 208 10 axW (by decide) (by decide)
  have h248 := vr_slot_valid hSpFAl hSpFNW 248 10 ayW (by decide) (by decide)
  have h288 := vr_slot_valid hSpFAl hSpFNW 288 10 azW (by decide) (by decide)
  have h328 := vr_slot_valid hSpFAl hSpFNW 328 10 atW (by decide) (by decide)
  have h400 := vr_slot_valid hSpFAl hSpFNW 400 8 axW (by decide) (by decide)
  have h432 := vr_slot_valid hSpFAl hSpFNW 432 8 axW (by decide) (by decide)
  have h464 := vr_slot_valid hSpFAl hSpFNW 464 10 s464 (by decide) (by decide)
  have h464_40 := vr_slot_valid hSpFAl hSpFNW 464 40 s464 (by decide) (by decide)
  have h504 := vr_slot_valid hSpFAl hSpFNW 504 10 s464 (by decide) (by decide)
  have h544 := vr_slot_valid hSpFAl hSpFNW 544 10 s464 (by decide) (by decide)
  have h584 := vr_slot_valid hSpFAl hSpFNW 584 10 s464 (by decide) (by decide)
  have h624 := vr_slot_valid hSpFAl hSpFNW 624 64 axW (by decide) (by decide)
  have h880 := vr_slot_valid hSpFAl hSpFNW 880 64 axW (by decide) (by decide)
  have h1136 := vr_slot_valid hSpFAl hSpFNW 1136 10 s1136 (by decide) (by decide)
  have h1136_320 := vr_slot_valid hSpFAl hSpFNW 1136 320 s1136 (by decide) (by decide)
  have h2416 := vr_slot_valid hSpFAl hSpFNW 2416 10 s2416 (by decide) (by decide)
  have h2416_320 := vr_slot_valid hSpFAl hSpFNW 2416 320 s2416 (by decide) (by decide)
  -- Split `ExtPointRegion (spF + 208)`, `464 (40w)`, `1136 (10+310w)`, `2416 (10+310w)`
  have hSpA : ExtPointRegion (spF + 208#32) axW ayW azW atW =
      (CryptoRegionV2.word (spF + 208#32) 10 axW).asSep ⋆
      (CryptoRegionV2.word (spF + 248#32) 10 ayW).asSep ⋆
      (CryptoRegionV2.word (spF + 288#32) 10 azW).asSep ⋆
      (CryptoRegionV2.word (spF + 328#32) 10 atW).asSep := by
    unfold ExtPointRegion
    rw [BitVec.add_assoc spF 208#32 40#32, BitVec.add_assoc spF 208#32 80#32,
        BitVec.add_assoc spF 208#32 120#32]; rfl
  have hSp464 : (CryptoRegionV2.word (spF + 464#32) 40 s464).asSep =
      (CryptoRegionV2.word (spF + 464#32) 10 s464).asSep ⋆
      (CryptoRegionV2.word (spF + 504#32) 10 (fun i => s464 (10 + i))).asSep ⋆
      (CryptoRegionV2.word (spF + 544#32) 10 (fun i => s464 (20 + i))).asSep ⋆
      (CryptoRegionV2.word (spF + 584#32) 10 (fun i => s464 (30 + i))).asSep := by
    rw [word40_eq_extPointRegion]; unfold ExtPointRegion
    rw [BitVec.add_assoc spF 464#32 40#32, BitVec.add_assoc spF 464#32 80#32,
        BitVec.add_assoc spF 464#32 120#32]; rfl
  have h2416Eq : spF + 2416#32 = (spF + 2047#32) + 369#32 := by
    rw [BitVec.add_assoc spF, show (2047#32 : BitVec 32) + 369#32 = 2416#32 by decide]
  have hSp1136 : (CryptoRegionV2.word (spF + 1136#32) 320 s1136).asSep =
      (CryptoRegionV2.word (spF + 1136#32) 10 s1136).asSep ⋆
      (CryptoRegionV2.word (spF + 1176#32) 310 (fun i => s1136 (10 + i))).asSep := by
    have h := wordRegionV2_split_at (spF + 1136#32) 10 310 s1136 (by decide)
    rw [BitVec.add_assoc spF, show (1136#32 : BitVec 32) + BitVec.ofNat 32 (4 * 10) = 1176#32 by
      decide] at h; exact h
  have hSp2416 : (CryptoRegionV2.word (spF + 2416#32) 320 s2416).asSep =
      (CryptoRegionV2.word (spF + 2416#32) 10 s2416).asSep ⋆
      (CryptoRegionV2.word (spF + 2456#32) 310 (fun i => s2416 (10 + i))).asSep := by
    have h := wordRegionV2_split_at (spF + 2416#32) 10 310 s2416 (by decide)
    rw [BitVec.add_assoc spF, show (2416#32 : BitVec 32) + BitVec.ofNat 32 (4 * 10) = 2456#32 by
      decide] at h; exact h
  let pAX := (CryptoRegionV2.word (spF + 208#32) 10 axW).asSep
  let pAY := (CryptoRegionV2.word (spF + 248#32) 10 ayW).asSep
  let pAZ := (CryptoRegionV2.word (spF + 288#32) 10 azW).asSep
  let pAT := (CryptoRegionV2.word (spF + 328#32) 10 atW).asSep
  let p464_0 := (CryptoRegionV2.word (spF + 464#32) 10 s464).asSep
  let p504_0 := (CryptoRegionV2.word (spF + 504#32) 10 (fun i => s464 (10 + i))).asSep
  let p544_0 := (CryptoRegionV2.word (spF + 544#32) 10 (fun i => s464 (20 + i))).asSep
  let p584_0 := (CryptoRegionV2.word (spF + 584#32) 10 (fun i => s464 (30 + i))).asSep
  let p1136_0 := (CryptoRegionV2.word (spF + 1136#32) 10 s1136).asSep
  let p1176 := (CryptoRegionV2.word (spF + 1176#32) 310 (fun i => s1136 (10 + i))).asSep
  let p2416_0 := (CryptoRegionV2.word (spF + 2416#32) 10 s2416).asSep
  let p2456 := (CryptoRegionV2.word (spF + 2456#32) 310 (fun i => s2416 (10 + i))).asSep
  let pS := (CryptoRegionV2.byte (spF + 400#32) 32 sB).asSep
  let pH := (CryptoRegionV2.byte (spF + 432#32) 32 hCanon).asSep
  let pANaf0 := (CryptoRegionV2.byte (spF + 624#32) 256 aNaf0).asSep
  let pBNaf0 := (CryptoRegionV2.byte (spF + 880#32) 256 bNaf0).asSep
  let pRoD2 := (CryptoRegionV2.rodata RODATA_EDWARDS_D2_OFF 40).asSep
  let pRoBP := (CryptoRegionV2.rodata RODATA_BASEPOINT_X_OFF 160).asSep
  let bKeep := pS ⋆ pH ⋆ pANaf0 ⋆ pBNaf0 ⋆ pRoD2 ⋆ pRoBP ⋆ fr
  -- 1. `memcpy(sp+1136, sp+208, 40)` (`A.X → sp+1136`)
  let fr1 := pAY ⋆ pAZ ⋆ pAT ⋆ (p464_0 ⋆ p504_0 ⋆ p544_0 ⋆ p584_0) ⋆
    p1176 ⋆ p2416_0 ⋆ p2456 ⋆ bKeep
  obtain ⟨s1, calW1, hAt1⟩ :=
    vr_memcpy (retPc := 0x600133aa#32) (c1 := c0)
      fr1 tr_c_cp1 hT.1 (by omega) hVCal hCalNW (by decide)
      h1136.2.1 h1136.2.2 h208.2.1 h208.2.2 (by decide) hAt (by
        rw [hSpA, hSp464, hSp1136, hSp2416]
        let pC := (CryptoRegionV2.word spCal calWords calW).asSep
        change pC ⋆ (pAX ⋆ pAY ⋆ pAZ ⋆ pAT) ⋆ pS ⋆ pH ⋆
          (p464_0 ⋆ p504_0 ⋆ p544_0 ⋆ p584_0) ⋆ pANaf0 ⋆ pBNaf0 ⋆
          (p1136_0 ⋆ p1176) ⋆ (p2416_0 ⋆ p2456) ⋆ pRoD2 ⋆ pRoBP ⋆ fr = pC ⋆ p1136_0 ⋆ pAX ⋆ fr1
        dsimp only [fr1, bKeep]; sep_perm) rfl
  -- 2. `fe2625_neg(sp+1136)` (`nxW` at `sp+1136`)
  let fr2 := pAX ⋆ fr1
  obtain ⟨s2, calW2, nxW, hAt2, hNXMod, hNXBnd⟩ :=
    vr_feNeg (retPc := 0x600133b6#32) (c1 := c0)
      fr2 tr_c_neg1 hT.2.1 (by omega) ⟨hVCal.1, hVCal.2⟩ hCalNW
      ⟨h1136.2.1, Nat.le_of_lt h1136.2.2⟩ h1136.2.2
      (fun i hi => Nat.lt_trans (hBAX i hi) (by decide)) (by decide) hAt1 (by
        let pC := (CryptoRegionV2.word spCal calWords calW1).asSep
        let p1136x := (CryptoRegionV2.word (spF + 1136#32) 10 axW).asSep
        change pC ⋆ p1136x ⋆ pAX ⋆ fr1 = pC ⋆ p1136x ⋆ fr2; dsimp only [fr2]; sep_perm) rfl
  -- 3. `memcpy(sp+504, sp+248, 40)` (`A.Y → sp+504`)
  let pNX := (CryptoRegionV2.word (spF + 1136#32) 10 nxW).asSep
  let fr3 := pNX ⋆ pAX ⋆ pAZ ⋆ pAT ⋆ (p464_0 ⋆ p544_0 ⋆ p584_0) ⋆ p1176 ⋆ p2416_0 ⋆ p2456 ⋆ bKeep
  obtain ⟨s3, calW3, hAt3⟩ :=
    vr_memcpy (retPc := 0x600133c6#32) (c1 := c0)
      fr3 tr_c_cp2 hT.2.2.1 (by omega) ⟨hVCal.1, hVCal.2⟩ hCalNW (by decide)
      h504.2.1 h504.2.2 h248.2.1 h248.2.2 (by decide) hAt2 (by
        let pC := (CryptoRegionV2.word spCal calWords calW2).asSep
        change pC ⋆ pNX ⋆ fr2 = pC ⋆ p504_0 ⋆ pAY ⋆ fr3
        dsimp only [fr2, fr1, fr3]; sep_perm) rfl
  -- 4. `memcpy(sp+544, sp+288, 40)` (`A.Z → sp+544`)
  let p504y := (CryptoRegionV2.word (spF + 504#32) 10 ayW).asSep
  let fr4 := p504y ⋆ pAY ⋆ pNX ⋆ pAX ⋆ pAT ⋆ (p464_0 ⋆ p584_0) ⋆ p1176 ⋆ p2416_0 ⋆ p2456 ⋆ bKeep
  obtain ⟨s4, calW4, hAt4⟩ :=
    vr_memcpy (retPc := 0x600133d6#32) (c1 := c0)
      fr4 tr_c_cp3 hT.2.2.2.1 (by omega) ⟨hVCal.1, hVCal.2⟩ hCalNW (by decide)
      h544.2.1 h544.2.2 h288.2.1 h288.2.2 (by decide) hAt3 (by
        let pC := (CryptoRegionV2.word spCal calWords calW3).asSep
        change pC ⋆ p504y ⋆ pAY ⋆ fr3 = pC ⋆ p544_0 ⋆ pAZ ⋆ fr4
        dsimp only [fr3, fr4]; sep_perm) rfl
  -- 5. `memcpy(sp+2416, sp+328, 40)` (`A.T → sp+2416`)
  let p544z := (CryptoRegionV2.word (spF + 544#32) 10 azW).asSep
  let fr5 := p544z ⋆ pAZ ⋆ p504y ⋆ pAY ⋆ pNX ⋆ pAX ⋆ (p464_0 ⋆ p584_0) ⋆ p1176 ⋆ p2456 ⋆ bKeep
  obtain ⟨s5, calW5, hAt5⟩ :=
    vr_memcpy (retPc := 0x600133ec#32) (c1 := c0)
      fr5 tr_c_cp4 hT.2.2.2.2.1 (by omega) ⟨hVCal.1, hVCal.2⟩ hCalNW (by decide)
      h2416.2.1 h2416.2.2 h328.2.1 h328.2.2 (by decide) hAt4 (by
        let pC := (CryptoRegionV2.word spCal calWords calW4).asSep
        change pC ⋆ p544z ⋆ pAZ ⋆ fr4 = pC ⋆ p2416_0 ⋆ pAT ⋆ fr5
        dsimp only [fr4, fr5]; sep_perm) (by rw [h2416Eq]; rfl)
  -- 6. `fe2625_neg(sp+2416)` (`ntW` at `sp+2416`)
  let fr6 := pAT ⋆ fr5
  obtain ⟨s6, calW6, ntW, hAt6, hNTMod, hNTBnd⟩ :=
    vr_feNeg (retPc := 0x600133fc#32) (c1 := c0)
      fr6 tr_c_neg2 hT.2.2.2.2.2.1 (by omega) ⟨hVCal.1, hVCal.2⟩ hCalNW
      ⟨h2416.2.1, Nat.le_of_lt h2416.2.2⟩ h2416.2.2
      (fun i hi => Nat.lt_trans (hBAT i hi) (by decide)) (by decide) hAt5 (by
        let pC := (CryptoRegionV2.word spCal calWords calW5).asSep
        let p2416t := (CryptoRegionV2.word (spF + 2416#32) 10 atW).asSep
        change pC ⋆ p2416t ⋆ pAT ⋆ fr5 = pC ⋆ p2416t ⋆ fr6; dsimp only [fr6]; sep_perm)
      (by rw [h2416Eq]; rfl)
  -- 7. `memcpy(sp+464, sp+1136, 40)` (`nxW → sp+464`)
  let pNT := (CryptoRegionV2.word (spF + 2416#32) 10 ntW).asSep
  let fr7 := pNT ⋆ pAT ⋆ p544z ⋆ pAZ ⋆ p504y ⋆ pAY ⋆ pAX ⋆ p584_0 ⋆ p1176 ⋆ p2456 ⋆ bKeep
  obtain ⟨s7, calW7, hAt7⟩ :=
    vr_memcpy (retPc := 0x6001340e#32) (c1 := c0)
      fr7 tr_c_cp5 hT.2.2.2.2.2.2.1 (by omega) ⟨hVCal.1, hVCal.2⟩ hCalNW (by decide)
      h464.2.1 h464.2.2 h1136.2.1 h1136.2.2 (by decide) hAt6 (by
        let pC := (CryptoRegionV2.word spCal calWords calW6).asSep
        change pC ⋆ pNT ⋆ fr6 = pC ⋆ p464_0 ⋆ pNX ⋆ fr7
        dsimp only [fr6, fr5, fr7]; sep_perm) rfl
  -- 8. `memcpy(sp+584, sp+2416, 40)` (`ntW → sp+584`)
  let p464nx := (CryptoRegionV2.word (spF + 464#32) 10 nxW).asSep
  let fr8 := p464nx ⋆ pNX ⋆ pAT ⋆ p544z ⋆ pAZ ⋆ p504y ⋆ pAY ⋆ pAX ⋆ p1176 ⋆ p2456 ⋆ bKeep
  obtain ⟨s8, calW8, hAt8⟩ :=
    vr_memcpy (retPc := 0x60013424#32) (c1 := c0)
      fr8 tr_c_cp6 hT.2.2.2.2.2.2.2.1 (by omega) ⟨hVCal.1, hVCal.2⟩ hCalNW (by decide)
      h584.2.1 h584.2.2 h2416.2.1 h2416.2.2 (by decide) hAt7 (by
        let pC := (CryptoRegionV2.word spCal calWords calW7).asSep
        change pC ⋆ p464nx ⋆ pNX ⋆ fr7 = pC ⋆ p584_0 ⋆ pNT ⋆ fr8
        dsimp only [fr7, fr8]; sep_perm) (by rw [h2416Eq]; rfl)
  -- Reassemble `ExtPointRegion (spF + 208)`, `ExtPointRegion (spF + 464)`, `tblA0`, `tblB0`!
  let p584nt := (CryptoRegionV2.word (spF + 584#32) 10 ntW).asSep
  have hNegA : ExtPointRegion (spF + 464#32) nxW ayW azW ntW =
      p464nx ⋆ p504y ⋆ p544z ⋆ p584nt := by
    unfold ExtPointRegion
    rw [BitVec.add_assoc spF 464#32 40#32, BitVec.add_assoc spF 464#32 80#32,
        BitVec.add_assoc spF 464#32 120#32]; rfl
  let s1136' : Nat → BitVec 32 := fun i => if i < 10 then nxW i else s1136 i
  have hG1136 : pNX ⋆ p1176 = (CryptoRegionV2.word (spF + 1136#32) 320 s1136').asSep := by
    have h := wordRegionV2_split_at (spF + 1136#32) 10 310 s1136' (by decide)
    rw [BitVec.add_assoc spF, show (1136#32 : BitVec 32) + BitVec.ofNat 32 (4 * 10) = 1176#32 by
      decide] at h; rw [h]
    rw [wordRegionV2_congr _ 10 s1136' nxW (fun i hi => by dsimp only [s1136']; simp [hi]),
        wordRegionV2_congr _ 310 (fun i => s1136' (10 + i)) (fun i => s1136 (10 + i))
          (fun i _ => by dsimp only [s1136']; simp [show ¬(10 + i < 10) by omega])]
  let s2416' : Nat → BitVec 32 := fun i => if i < 10 then ntW i else s2416 i
  have hG2416 : pNT ⋆ p2456 = (CryptoRegionV2.word (spF + 2416#32) 320 s2416').asSep := by
    have h := wordRegionV2_split_at (spF + 2416#32) 10 310 s2416' (by decide)
    rw [BitVec.add_assoc spF, show (2416#32 : BitVec 32) + BitVec.ofNat 32 (4 * 10) = 2456#32 by
      decide] at h; rw [h]
    rw [wordRegionV2_congr _ 10 s2416' ntW (fun i hi => by dsimp only [s2416']; simp [hi]),
        wordRegionV2_congr _ 310 (fun i => s2416' (10 + i)) (fun i => s2416 (10 + i))
          (fun i _ => by dsimp only [s2416']; simp [show ¬(10 + i < 10) by omega])]
  let pExtA := ExtPointRegion (spF + 208#32) axW ayW azW atW
  let pExtNegA := ExtPointRegion (spF + 464#32) nxW ayW azW ntW
  let pTblA0 := (CryptoRegionV2.word (spF + 1136#32) 320 s1136').asSep
  let pTblB0 := (CryptoRegionV2.word (spF + 2416#32) 320 s2416').asSep
  let bCmn := pExtA ⋆ pExtNegA ⋆ pTblA0 ⋆ pTblB0 ⋆ pRoD2 ⋆ pRoBP ⋆ fr
  -- 9. `naf5(sp+624, sp+432)` (`s0 := sp+400`, `s1 := sp+624`)
  let c9 : CurveCal12 := { c0 with s0 := spF + 400#32, s1 := spF + 624#32 }
  let fr9 := pS ⋆ pBNaf0 ⋆ bCmn
  obtain ⟨s9, calW9, aNaf, hAt9, hADig, hASum⟩ :=
    vr_naf5 (retPc := 0x60013434#32) (c1 := c9)
      fr9 tr_c_naf1 hT.2.2.2.2.2.2.2.2.1 (by omega) ⟨hVCal.1, hVCal.2⟩ hCalNW
      h624.2.1 h624.2.2 h432.2.1 h432.2.2 hHBnd (by decide) hAt8 (by
        let pC := (CryptoRegionV2.word spCal calWords calW8).asSep
        change pC ⋆ p584nt ⋆ pNT ⋆ fr8 = pC ⋆ pANaf0 ⋆ pH ⋆ fr9
        have hSep12 : ∀ {a b c d e f g h i j k l : Mem 32 → Prop},
            a ⋆ b ⋆ (c ⋆ d ⋆ e ⋆ f ⋆ g ⋆ h ⋆ i ⋆ j ⋆ k ⋆ l) =
            (j ⋆ i ⋆ g ⋆ e) ⋆ (c ⋆ h ⋆ f ⋆ a) ⋆ (d ⋆ k) ⋆ (b ⋆ l) := by
          intros; sep_perm
        have hM : p584nt ⋆ pNT ⋆ (p464nx ⋆ pNX ⋆ pAT ⋆ p544z ⋆ pAZ ⋆ p504y ⋆ pAY ⋆ pAX ⋆
            p1176 ⋆ p2456) = pExtA ⋆ pExtNegA ⋆ pTblA0 ⋆ pTblB0 := by
          rw [hSep12]; dsimp only [pExtA, pExtNegA, pTblA0, pTblB0]
          rw [hSpA, hNegA, ← hG1136, ← hG2416]
        dsimp only [fr8, fr9, bCmn, bKeep]; rw [← hM]; sep_perm) rfl
  -- 10. `naf5(sp+880, sp+400)` (`a1 := s0 = sp+400`)
  let pANaf := (CryptoRegionV2.byte (spF + 624#32) 256 aNaf).asSep
  let fr10 := pANaf ⋆ pH ⋆ bCmn
  obtain ⟨s10, calW10, bNaf, hAt10, hBDig, hBSum⟩ :=
    vr_naf5 (retPc := 0x60013440#32) (c1 := c9)
      fr10 tr_c_naf2 hT.2.2.2.2.2.2.2.2.2.1 (by omega) ⟨hVCal.1, hVCal.2⟩ hCalNW
      h880.2.1 h880.2.2 h400.2.1 h400.2.2 hSBnd (by decide) hAt9 (by
        let pC := (CryptoRegionV2.word spCal calWords calW9).asSep
        change pC ⋆ pANaf ⋆ pH ⋆ fr9 = pC ⋆ pBNaf0 ⋆ pS ⋆ fr10
        dsimp only [fr9, fr10]; sep_perm)
      (by rw [show spF + 400#32 = 0#32 + (spF + 400#32) by rw [BitVec.zero_add]]; rfl)
  -- 11. Leading-zero scan loop (`0x60013440..0x6001345e`, finds `i0 < 256` in `s0`)
  let pCal10 := (CryptoRegionV2.word spCal calWords calW10).asSep
  let pBNaf := (CryptoRegionV2.byte (spF + 880#32) 256 bNaf).asSep
  let fr11 := pCal10 ⋆ pS ⋆ pH ⋆ bCmn
  obtain ⟨s11, c11, i0, hi0, hZero, hAt11, hC11S0, hC11S2⟩ :=
    vr_leading_zero_scan (c0 := c9) fr11 hSpFAl hSpFNW rfl hS3 (hAt10.reframe (by
      change pCal10 ⋆ pBNaf ⋆ pS ⋆ fr10 = pANaf ⋆ pBNaf ⋆ fr11
      dsimp only [fr10, fr11]; sep_perm))
  -- 12. `NafLookupTable5::from(sp+1136, sp+464)` (`s6 := sp+1136`, table for `edPointNeg A`)
  let c12 : CurveCal12 := { c11 with s6 := spF + 1136#32 }
  let fr12 := pANaf ⋆ pBNaf ⋆ pS ⋆ pH ⋆ pExtA ⋆ pTblB0 ⋆ pRoBP ⋆ fr
  obtain ⟨s12, calW12, tblA, hAt12, hTblA1⟩ :=
    vr_nafTable vc (pOut := spF + 1136#32) (pP := spF + 464#32) (retPc := 0x60013470#32) (c1 := c12)
      fr12 tr_c_tbl1 hT.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hCal ⟨hVCal.1, hVCal.2⟩ hCalNW
      h1136_320.2.1 h1136_320.2.2 ⟨h464_40.2.1, h464_40.2.2⟩ h464_40.2.2
      hNXBnd hBAY hBAZ hNTBnd (by decide) hAt11 (by
        change pANaf ⋆ pBNaf ⋆ fr11 = pCal10 ⋆ pTblA0 ⋆ pExtNegA ⋆ pRoD2 ⋆ fr12
        dsimp only [fr11, bCmn, fr12]; sep_perm) rfl
  have hTblA : ∀ j < 8, NafTable5EntryOk (edPointNeg A) tblA j := fun j hj =>
    nafTable5EntryOk_mod_congr (edPointNeg_mod_eq hAX hAY hAZ hAT hNXMod hNTMod) (hTblA1 j hj)
  -- 13. `NafLookupTable5::from(sp+2416, 0x6001_6880)` (`s7 := sp+2416`, table for `edPointBase`)
  let c13 : CurveCal12 := { c12 with s7 := spF + 2416#32 }
  let pCal12 := (CryptoRegionV2.word spCal calWords calW12).asSep
  let pTblA := (CryptoRegionV2.word (spF + 1136#32) 320 tblA).asSep
  let pBpExt := ExtPointRegion 0x6001_6880#32 roBpXW roBpYW roBpZW roBpTW
  let fr13 := pTblA ⋆ pExtNegA ⋆ pANaf ⋆ pBNaf ⋆ pS ⋆ pH ⋆ pExtA ⋆ fr
  obtain ⟨s13, calW13, tblB, hAt13a, hTblB1⟩ :=
    vr_nafTable vc (pOut := spF + 2416#32) (pP := 0x6001_6880#32)
      (retPc := 0x60013490#32) (c1 := c13)
      fr13 tr_c_tbl2 hT.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hCal ⟨hVCal.1, hVCal.2⟩ hCalNW
      h2416_320.2.1 h2416_320.2.2 ⟨by decide, by decide⟩ (by decide)
      rodata_basepoint_bnds.1 rodata_basepoint_bnds.2.1 rodata_basepoint_bnds.2.2.1
      rodata_basepoint_bnds.2.2.2 (by decide) hAt12 (by
        change pCal12 ⋆ pTblA ⋆ pExtNegA ⋆ pRoD2 ⋆ fr12 = pCal12 ⋆ pTblB0 ⋆ pBpExt ⋆ pRoD2 ⋆ fr13
        dsimp only [fr12, fr13, pRoBP, pBpExt]; rw [rodata_basepoint_eq_ext]; sep_perm)
      (by dsimp only [c13]; rw [h2416Eq]; rfl)
  have hTblB : ∀ j < 8, NafTable5EntryOk edPointBase tblB j := fun j hj => by
    rw [← rodata_basepoint_val]; exact hTblB1 j hj
  -- Glue `ExtPointRegion (spF + 464)` back to a single 40-word region `negAW`
  let negAW : Nat → BitVec 32 := fun i =>
    if i < 10 then nxW i else if i < 20 then ayW (i - 10) else
    if i < 30 then azW (i - 20) else ntW (i - 30)
  have hNegAW : (CryptoRegionV2.word (spF + 464#32) 40 negAW).asSep = pExtNegA := by
    rw [word40_eq_extPointRegion]; dsimp only [pExtNegA]; unfold ExtPointRegion
    rw [wordRegionV2_congr _ 10 negAW nxW (fun i hi => by dsimp only [negAW]; simp [hi]),
        wordRegionV2_congr _ 10 (fun i => negAW (10 + i)) ayW (fun i hi => by
          dsimp only [negAW]; simp [show ¬(10 + i < 10) by omega, show 10 + i < 20 by omega]),
        wordRegionV2_congr _ 10 (fun i => negAW (20 + i)) azW (fun i hi => by
          dsimp only [negAW]
          simp [show ¬(20 + i < 10) by omega, show ¬(20 + i < 20) by omega,
            show 20 + i < 30 by omega]),
        wordRegionV2_congr _ 10 (fun i => negAW (30 + i)) ntW (fun i _ => by
          dsimp only [negAW]
          simp [show ¬(30 + i < 10) by omega, show ¬(30 + i < 20) by omega,
            show ¬(30 + i < 30) by omega])]
  let pCal13 := (CryptoRegionV2.word spCal calWords calW13).asSep
  let pTblB := (CryptoRegionV2.word (spF + 2416#32) 320 tblB).asSep
  refine ⟨s13, c13, calW13, negAW, tblA, tblB, aNaf, bNaf, i0, hi0, hZero, hAt13a.reframe ?_,
    hC11S0, hC11S2, rfl, rfl, hADig, hBDig, hASum, hBSum, hTblA, hTblB⟩
  rw [hNegAW]
  change pCal13 ⋆ pTblB ⋆ pBpExt ⋆ pRoD2 ⋆ fr13 =
    pCal13 ⋆ pExtA ⋆ pS ⋆ pH ⋆ pExtNegA ⋆ pANaf ⋆ pBNaf ⋆ pTblA ⋆ pTblB ⋆ pRoD2 ⋆ pRoBP ⋆ fr
  dsimp only [fr13, pRoBP, pBpExt]; rw [rodata_basepoint_eq_ext]; sep_perm


/-! ## 7. Combined Segments B + C Headline Theorem (`0x6001_311a..0x6001_3490`) -/

/-- **Combined Machine-Code Correctness of `VerifyingKey::verify_raw` Segments B & C
(`0x6001_311a..0x6001_3490`, 253 RV32IMAC insns, `<= std3`):**
Starting immediately after the `COMBOHASH` challenge digest `hB` is written to `spF + 3976`,
executes wide scalar reduction mod `edL`, negates `A`, runs `2×` zero-assumption
`Scalar::non_adjacent_form(5)`, runs the leading-zero scan into `s0 = i0 < 256`, and runs `2×`
zero-assumption `NafLookupTable5::from`, arriving at `0x6001_3490#32` (`PC_VERIFY_RAW_INIT`)
with the exact registers and 4,192-byte stack layout required by
`bao1xBoot0_verify_raw_straus_compress_correct`. -/
theorem bao1xBoot0_verify_raw_scalar_naf_correct (env : MmioEnv 32)
    (vc : VerifyRawScalarContracts env) (calWords : Nat)
    (hCal : vc.cb.memcpyStack + 584 ≤ calWords ∧ vc.cb.subStack + 584 ≤ calWords ∧
            808 ≤ calWords ∧ vc.asExt.stackWords + 488 ≤ calWords)
    (st0 s : MmioState 32) (frame : Mem 32 → Prop) (spCal pOut32 : BitVec 32)
    (c0 : CurveCal12) (A : ExtPoint)
    (calW lo0W axW ayW azW atW rW s464 s1136 s2416 qW rRegW eRestW : Nat → BitVec 32)
    (sB s432 aNaf0 bNaf0 hB : Nat → UInt8)
    (hVCal : (CryptoRegionV2.word spCal calWords calW).Valid)
    (hCalNW : spCal.toNat + 4 * calWords < 2 ^ 32)
    (hSpFAl : (spCal + BitVec.ofNat 32 (4 * calWords)).toNat % 4 = 0)
    (hSpFNW : (spCal + BitVec.ofNat 32 (4 * calWords)).toNat + 4192 < 2 ^ 32)
    (hS1 : c0.s1 = (spCal + BitVec.ofNat 32 (4 * calWords)) + 3976#32)
    (hS2 : c0.s2 = pOut32)
    (hS7 : c0.s7 = (spCal + BitVec.ofNat 32 (4 * calWords)) + 2416#32)
    (hBAX : Fe2625Bnd (2 ^ 26) axW) (hBAY : Fe2625Bnd (2 ^ 26) ayW)
    (hBAZ : Fe2625Bnd (2 ^ 26) azW) (hBAT : Fe2625Bnd (2 ^ 26) atW)
    (hAX : feVal axW % p25519 = A.X % p25519) (hAY : feVal ayW % p25519 = A.Y % p25519)
    (hAZ : feVal azW % p25519 = A.Z % p25519) (hAT : feVal atW % p25519 = A.T % p25519)
    (hSBnd : leBytesToNat ((List.range 32).map sB) < 2 ^ 255)
    (hAt : let spF := spCal + BitVec.ofNat 32 (4 * calWords)
      CurveAt env st0 s 0x6001311a#32 spF c0
        ((CryptoRegionV2.word spCal calWords calW).asSep ⋆
         (CryptoRegionV2.word spF 52 lo0W).asSep ⋆
         ExtPointRegion (spF + 208#32) axW ayW azW atW ⋆
         (CryptoRegionV2.word (spF + 368#32) 8 rW).asSep ⋆
         (CryptoRegionV2.byte (spF + 400#32) 32 sB).asSep ⋆
         (CryptoRegionV2.byte (spF + 432#32) 32 s432).asSep ⋆
         (CryptoRegionV2.word (spF + 464#32) 40 s464).asSep ⋆
         (CryptoRegionV2.byte (spF + 624#32) 256 aNaf0).asSep ⋆
         (CryptoRegionV2.byte (spF + 880#32) 256 bNaf0).asSep ⋆
         (CryptoRegionV2.word (spF + 1136#32) 320 s1136).asSep ⋆
         (CryptoRegionV2.word (spF + 2416#32) 320 s2416).asSep ⋆
         (CryptoRegionV2.word (spF + 3696#32) 30 qW).asSep ⋆
         (CryptoRegionV2.word (spF + 3816#32) 40 rRegW).asSep ⋆
         (CryptoRegionV2.byte (spF + 3976#32) 64 hB).asSep ⋆
         (CryptoRegionV2.word (spF + 4040#32) 24 eRestW).asSep ⋆
         (CryptoRegionV2.rodata RODATA_SCALAR29_R_OFF 36).asSep ⋆
         (CryptoRegionV2.rodata RODATA_SCALAR29_RR_OFF 36).asSep ⋆
         (CryptoRegionV2.rodata RODATA_BASEPOINT_L_OFF 36).asSep ⋆
         (CryptoRegionV2.rodata RODATA_EDWARDS_D2_OFF 40).asSep ⋆
         (CryptoRegionV2.rodata RODATA_BASEPOINT_X_OFF 160).asSep ⋆ frame)) :
    let spF := spCal + BitVec.ofNat 32 (4 * calWords)
    ∃ (s' : MmioState 32) (cEnd : CurveCal12) (i0 : Nat)
      (calW' loW' tblA tblB qx0 qy0 qz0 rx0 ry0 rz0 rt0 ex0 ey0 ez0 et0 : Nat → BitVec 32)
      (aNaf bNaf : Nat → UInt8),
      i0 < 256 ∧ (∀ j, i0 < j → j < 256 → aNaf j = 0 ∧ bNaf j = 0) ∧
      CurveAt env st0 s' 0x60013490#32 spF cEnd
        ((CryptoRegionV2.word spCal calWords calW').asSep ⋆
         (CryptoRegionV2.word spF 156 loW').asSep ⋆
         (CryptoRegionV2.byte (spF + 624#32) 256 aNaf).asSep ⋆
         (CryptoRegionV2.byte (spF + 880#32) 256 bNaf).asSep ⋆
         (CryptoRegionV2.word (spF + 1136#32) 320 tblA).asSep ⋆
         (CryptoRegionV2.word (spF + 2416#32) 320 tblB).asSep ⋆
         ProjPointRegion (spF + 3696#32) qx0 qy0 qz0 ⋆
         ExtPointRegion (spF + 3816#32) rx0 ry0 rz0 rt0 ⋆
         ExtPointRegion (spF + 3976#32) ex0 ey0 ez0 et0 ⋆
         (CryptoRegionV2.rodata RODATA_SCALAR29_R_OFF 36).asSep ⋆
         (CryptoRegionV2.rodata RODATA_SCALAR29_RR_OFF 36).asSep ⋆
         (CryptoRegionV2.rodata RODATA_BASEPOINT_L_OFF 36).asSep ⋆
         (CryptoRegionV2.rodata RODATA_EDWARDS_D2_OFF 40).asSep ⋆
         (CryptoRegionV2.rodata RODATA_BASEPOINT_X_OFF 160).asSep ⋆ frame) ∧
      cEnd.s0 = BitVec.ofNat 32 i0 ∧ cEnd.s2 = pOut32 ∧
      cEnd.s6 = spF + 1136#32 ∧ cEnd.s7 = spF + 2416#32 ∧
      (∀ j < 256, naf5ValidDigit (aNaf j)) ∧ (∀ j < 256, naf5ValidDigit (bNaf j)) ∧
      nafSum aNaf = ((leBytesToNat ((List.range 64).map hB) % edL : Nat) : Int) ∧
      nafSum bNaf = (leBytesToNat ((List.range 32).map sB) : Int) ∧
      (∀ j < 8, NafTable5EntryOk (edPointNeg A) tblA j) ∧
      (∀ j < 8, NafTable5EntryOk edPointBase tblB j) := by
  intro spF
  -- Split multi-word regions into exact sub-slices needed by Segment B
  have hSp464 : (CryptoRegionV2.word (spF + 464#32) 40 s464).asSep =
      (CryptoRegionV2.word (spF + 464#32) 9 s464).asSep ⋆
      (CryptoRegionV2.word (spF + 500#32) 31 (fun i => s464 (9 + i))).asSep := by
    have h := wordRegionV2_split_at (spF + 464#32) 9 31 s464 (by decide)
    rw [BitVec.add_assoc spF, show (464#32 : BitVec 32) + BitVec.ofNat 32 (4 * 9) = 500#32 by
      decide] at h; exact h
  have hSp880 : (CryptoRegionV2.byte (spF + 880#32) 256 bNaf0).asSep =
      (CryptoRegionV2.word (spF + 880#32) 9 (leBytesToWord bNaf0)).asSep ⋆
      (CryptoRegionV2.byte (spF + 916#32) 220 (fun i => bNaf0 (36 + i))).asSep := by
    have h := byteRegionV2_split_at (spF + 880#32) 36 220 bNaf0 (by decide)
    rw [BitVec.add_assoc spF, show (880#32 : BitVec 32) + BitVec.ofNat 32 36 = 916#32 by
      decide] at h
    rw [h, wordRegionV2_leBytesToWord_eq_byte (spF + 880#32) 9 bNaf0]
  have hSp1136 : (CryptoRegionV2.word (spF + 1136#32) 320 s1136).asSep =
      (CryptoRegionV2.word (spF + 1136#32) 16 s1136).asSep ⋆
      (CryptoRegionV2.word (spF + 1200#32) 304 (fun i => s1136 (16 + i))).asSep := by
    have h := wordRegionV2_split_at (spF + 1136#32) 16 304 s1136 (by decide)
    rw [BitVec.add_assoc spF, show (1136#32 : BitVec 32) + BitVec.ofNat 32 (4 * 16) = 1200#32 by
      decide] at h; exact h
  have hSp3696 : (CryptoRegionV2.word (spF + 3696#32) 30 qW).asSep =
      (CryptoRegionV2.word (spF + 3696#32) 9 qW).asSep ⋆
      (CryptoRegionV2.word (spF + 3732#32) 21 (fun i => qW (9 + i))).asSep := by
    have h := wordRegionV2_split_at (spF + 3696#32) 9 21 qW (by decide)
    rw [BitVec.add_assoc spF, show (3696#32 : BitVec 32) + BitVec.ofNat 32 (4 * 9) = 3732#32 by
      decide] at h; exact h
  have hSp3816 : (CryptoRegionV2.word (spF + 3816#32) 40 rRegW).asSep =
      (CryptoRegionV2.word (spF + 3816#32) 9 rRegW).asSep ⋆
      (CryptoRegionV2.word (spF + 3852#32) 31 (fun i => rRegW (9 + i))).asSep := by
    have h := wordRegionV2_split_at (spF + 3816#32) 9 31 rRegW (by decide)
    rw [BitVec.add_assoc spF, show (3816#32 : BitVec 32) + BitVec.ofNat 32 (4 * 9) = 3852#32 by
      decide] at h; exact h
  let bLoKeep := (CryptoRegionV2.word spF 52 lo0W).asSep ⋆
    ExtPointRegion (spF + 208#32) axW ayW azW atW ⋆
    (CryptoRegionV2.word (spF + 368#32) 8 rW).asSep ⋆
    (CryptoRegionV2.byte (spF + 400#32) 32 sB).asSep
  let bTailB := (CryptoRegionV2.word (spF + 500#32) 31 (fun i => s464 (9 + i))).asSep ⋆
    (CryptoRegionV2.byte (spF + 624#32) 256 aNaf0).asSep ⋆
    (CryptoRegionV2.byte (spF + 916#32) 220 (fun i => bNaf0 (36 + i))).asSep ⋆
    (CryptoRegionV2.word (spF + 1200#32) 304 (fun i => s1136 (16 + i))).asSep ⋆
    (CryptoRegionV2.word (spF + 2416#32) 320 s2416).asSep ⋆
    (CryptoRegionV2.word (spF + 3732#32) 21 (fun i => qW (9 + i))).asSep ⋆
    (CryptoRegionV2.word (spF + 3852#32) 31 (fun i => rRegW (9 + i))).asSep ⋆
    (CryptoRegionV2.word (spF + 4040#32) 24 eRestW).asSep
  let bRoC := (CryptoRegionV2.rodata RODATA_EDWARDS_D2_OFF 40).asSep ⋆
    (CryptoRegionV2.rodata RODATA_BASEPOINT_X_OFF 160).asSep ⋆ frame
  let frB := bLoKeep ⋆ bTailB ⋆ bRoC
  obtain ⟨sB1, cB, calWB, s464', s880', s1136', s3696', s3816', hCanon, hAtB, hCBS2, hCBS3,
    hHCEq, hHCLt⟩ :=
    vr_segment_b_correct vc (s432 := s432) (s464 := s464) (s880 := leBytesToWord bNaf0)
      (s1136 := s1136) (s3696 := qW) (s3816 := rRegW) (hB := hB) frB (by omega)
      hVCal hCalNW hSpFAl hSpFNW hS1 hS7 (hAt.reframe (by
        rw [hSp464, hSp880, hSp1136, hSp3696, hSp3816]
        dsimp only [frB, bLoKeep, bTailB, bRoC, spF]; sep_perm))
  -- Reglue slices for Segment C
  let s464B : Nat → BitVec 32 := fun i => if i < 9 then s464' i else s464 i
  have hG464 : (CryptoRegionV2.word (spF + 464#32) 9 s464').asSep ⋆
      (CryptoRegionV2.word (spF + 500#32) 31 (fun i => s464 (9 + i))).asSep =
      (CryptoRegionV2.word (spF + 464#32) 40 s464B).asSep := by
    have h := wordRegionV2_split_at (spF + 464#32) 9 31 s464B (by decide)
    rw [BitVec.add_assoc spF, show (464#32 : BitVec 32) + BitVec.ofNat 32 (4 * 9) = 500#32 by
      decide] at h; rw [h]
    rw [wordRegionV2_congr _ 9 s464B s464' (fun i hi => by dsimp only [s464B]; simp [hi]),
        wordRegionV2_congr _ 31 (fun i => s464B (9 + i)) (fun i => s464 (9 + i))
          (fun i _ => by dsimp only [s464B]; simp [show ¬(9 + i < 9) by omega])]
  let bNafB : Nat → UInt8 := fun i =>
    if i < 36 then UInt8.ofBitVec ((s880' (i / 4) >>> (8 * (i % 4))).setWidth 8) else bNaf0 i
  have hG880 : (CryptoRegionV2.word (spF + 880#32) 9 s880').asSep ⋆
      (CryptoRegionV2.byte (spF + 916#32) 220 (fun i => bNaf0 (36 + i))).asSep =
      (CryptoRegionV2.byte (spF + 880#32) 256 bNafB).asSep := by
    have h := byteRegionV2_split_at (spF + 880#32) 36 220 bNafB (by decide)
    rw [BitVec.add_assoc spF, show (880#32 : BitVec 32) + BitVec.ofNat 32 36 = 916#32 by
      decide] at h; rw [h]
    have hW : (CryptoRegionV2.word (spF + 880#32) 9 s880').asSep =
        (CryptoRegionV2.byte (spF + 880#32) 36 bNafB).asSep := by
      rw [← wordRegionV2_leBytesToWord_eq_byte (spF + 880#32) 9 bNafB]
      apply wordRegionV2_congr; intro j hj
      unfold leBytesToWord; dsimp only [bNafB]
      have h0 : 4 * j < 36 := by omega
      have h1 : 4 * j + 1 < 36 := by omega
      have h2 : 4 * j + 2 < 36 := by omega
      have h3 : 4 * j + 3 < 36 := by omega
      simp only [h0, h1, h2, h3, ↓reduceIte,
        show 4 * j / 4 = j by omega, show 4 * j % 4 = 0 by omega,
        show (4 * j + 1) / 4 = j by omega, show (4 * j + 1) % 4 = 1 by omega,
        show (4 * j + 2) / 4 = j by omega, show (4 * j + 2) % 4 = 2 by omega,
        show (4 * j + 3) / 4 = j by omega, show (4 * j + 3) % 4 = 3 by omega]
      apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat]
      have hw : ∀ w : BitVec 32,
          ((UInt8.ofBitVec ((w >>> 0).setWidth 8)).toNat +
           (UInt8.ofBitVec ((w >>> 8).setWidth 8)).toNat * 256 +
           (UInt8.ofBitVec ((w >>> 16).setWidth 8)).toNat * 65536 +
           (UInt8.ofBitVec ((w >>> 24).setWidth 8)).toNat * 16777216) % 2 ^ 32 = w.toNat := by
        intro w
        change (((w >>> 0).setWidth 8).toNat + ((w >>> 8).setWidth 8).toNat * 256 +
          ((w >>> 16).setWidth 8).toNat * 65536 + ((w >>> 24).setWidth 8).toNat * 16777216) %
          2 ^ 32 = w.toNat
        simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
        have := w.isLt; omega
      exact (hw (s880' j)).symm
    rw [hW, byteRegionV2_congr _ 220 (fun i => bNafB (36 + i)) (fun i => bNaf0 (36 + i))
      (fun i _ => by dsimp only [bNafB]; simp [show ¬(36 + i < 36) by omega])]
  let s1136B : Nat → BitVec 32 := fun i => if i < 16 then s1136' i else s1136 i
  have hG1136 : (CryptoRegionV2.word (spF + 1136#32) 16 s1136').asSep ⋆
      (CryptoRegionV2.word (spF + 1200#32) 304 (fun i => s1136 (16 + i))).asSep =
      (CryptoRegionV2.word (spF + 1136#32) 320 s1136B).asSep := by
    have h := wordRegionV2_split_at (spF + 1136#32) 16 304 s1136B (by decide)
    rw [BitVec.add_assoc spF, show (1136#32 : BitVec 32) + BitVec.ofNat 32 (4 * 16) = 1200#32 by
      decide] at h; rw [h]
    rw [wordRegionV2_congr _ 16 s1136B s1136' (fun i hi => by dsimp only [s1136B]; simp [hi]),
        wordRegionV2_congr _ 304 (fun i => s1136B (16 + i)) (fun i => s1136 (16 + i))
          (fun i _ => by dsimp only [s1136B]; simp [show ¬(16 + i < 16) by omega])]
  let qWB : Nat → BitVec 32 := fun i => if i < 9 then s3696' i else qW i
  have hG3696 : (CryptoRegionV2.word (spF + 3696#32) 9 s3696').asSep ⋆
      (CryptoRegionV2.word (spF + 3732#32) 21 (fun i => qW (9 + i))).asSep =
      (CryptoRegionV2.word (spF + 3696#32) 30 qWB).asSep := by
    have h := wordRegionV2_split_at (spF + 3696#32) 9 21 qWB (by decide)
    rw [BitVec.add_assoc spF, show (3696#32 : BitVec 32) + BitVec.ofNat 32 (4 * 9) = 3732#32 by
      decide] at h; rw [h]
    rw [wordRegionV2_congr _ 9 qWB s3696' (fun i hi => by dsimp only [qWB]; simp [hi]),
        wordRegionV2_congr _ 21 (fun i => qWB (9 + i)) (fun i => qW (9 + i))
          (fun i _ => by dsimp only [qWB]; simp [show ¬(9 + i < 9) by omega])]
  let rWB : Nat → BitVec 32 := fun i => if i < 9 then s3816' i else rRegW i
  have hG3816 : (CryptoRegionV2.word (spF + 3816#32) 9 s3816').asSep ⋆
      (CryptoRegionV2.word (spF + 3852#32) 31 (fun i => rRegW (9 + i))).asSep =
      (CryptoRegionV2.word (spF + 3816#32) 40 rWB).asSep := by
    have h := wordRegionV2_split_at (spF + 3816#32) 9 31 rWB (by decide)
    rw [BitVec.add_assoc spF, show (3816#32 : BitVec 32) + BitVec.ofNat 32 (4 * 9) = 3852#32 by
      decide] at h; rw [h]
    rw [wordRegionV2_congr _ 9 rWB s3816' (fun i hi => by dsimp only [rWB]; simp [hi]),
        wordRegionV2_congr _ 31 (fun i => rWB (9 + i)) (fun i => rRegW (9 + i))
          (fun i _ => by dsimp only [rWB]; simp [show ¬(9 + i < 9) by omega])]
  let eWB : Nat → BitVec 32 := fun i => if i < 16 then leBytesToWord hB i else eRestW (i - 16)
  have hG3976 : (CryptoRegionV2.byte (spF + 3976#32) 64 hB).asSep ⋆
      (CryptoRegionV2.word (spF + 4040#32) 24 eRestW).asSep =
      (CryptoRegionV2.word (spF + 3976#32) 40 eWB).asSep := by
    have h := wordRegionV2_split_at (spF + 3976#32) 16 24 eWB (by decide)
    rw [BitVec.add_assoc spF, show (3976#32 : BitVec 32) + BitVec.ofNat 32 (4 * 16) = 4040#32 by
      decide] at h; rw [h]
    rw [← wordRegionV2_leBytesToWord_eq_byte (spF + 3976#32) 16 hB,
        wordRegionV2_congr _ 16 eWB (leBytesToWord hB) (fun i hi => by dsimp only [eWB]; simp [hi]),
        wordRegionV2_congr _ 24 (fun i => eWB (16 + i)) eRestW
          (fun i _ => by dsimp only [eWB]; simp [show ¬(16 + i < 16) by omega])]
  let bRoB := (CryptoRegionV2.rodata RODATA_SCALAR29_R_OFF 36).asSep ⋆
    (CryptoRegionV2.rodata RODATA_SCALAR29_RR_OFF 36).asSep ⋆
    (CryptoRegionV2.rodata RODATA_BASEPOINT_L_OFF 36).asSep
  let frC := (CryptoRegionV2.word spF 52 lo0W).asSep ⋆
    (CryptoRegionV2.word (spF + 368#32) 8 rW).asSep ⋆
    (CryptoRegionV2.word (spF + 3696#32) 30 qWB).asSep ⋆
    (CryptoRegionV2.word (spF + 3816#32) 40 rWB).asSep ⋆
    (CryptoRegionV2.word (spF + 3976#32) 40 eWB).asSep ⋆ bRoB ⋆ frame
  have hAtC0 := hAtB.reframe (by
    let pC := (CryptoRegionV2.word spCal calWords calWB).asSep
    let pLo0 := (CryptoRegionV2.word spF 52 lo0W).asSep
    let pExtA := ExtPointRegion (spF + 208#32) axW ayW azW atW
    let pR := (CryptoRegionV2.word (spF + 368#32) 8 rW).asSep
    let pS := (CryptoRegionV2.byte (spF + 400#32) 32 sB).asSep
    let pHC := (CryptoRegionV2.byte (spF + 432#32) 32 hCanon).asSep
    let pAN0 := (CryptoRegionV2.byte (spF + 624#32) 256 aNaf0).asSep
    let pS24 := (CryptoRegionV2.word (spF + 2416#32) 320 s2416).asSep
    let pD2 := (CryptoRegionV2.rodata RODATA_EDWARDS_D2_OFF 40).asSep
    let pBP := (CryptoRegionV2.rodata RODATA_BASEPOINT_X_OFF 160).asSep
    have h1 : (CryptoRegionV2.word (spF + 464#32) 9 s464').asSep ⋆
        (CryptoRegionV2.word (spF + 880#32) 9 s880').asSep ⋆
        (CryptoRegionV2.word (spF + 1136#32) 16 s1136').asSep ⋆
        (CryptoRegionV2.word (spF + 3696#32) 9 s3696').asSep ⋆
        (CryptoRegionV2.word (spF + 3816#32) 9 s3816').asSep ⋆
        (CryptoRegionV2.byte (spF + 3976#32) 64 hB).asSep ⋆ bTailB =
        (CryptoRegionV2.word (spF + 464#32) 40 s464B).asSep ⋆ pAN0 ⋆
        (CryptoRegionV2.byte (spF + 880#32) 256 bNafB).asSep ⋆
        (CryptoRegionV2.word (spF + 1136#32) 320 s1136B).asSep ⋆ pS24 ⋆
        (CryptoRegionV2.word (spF + 3696#32) 30 qWB).asSep ⋆
        (CryptoRegionV2.word (spF + 3816#32) 40 rWB).asSep ⋆
        (CryptoRegionV2.word (spF + 3976#32) 40 eWB).asSep := by
      rw [← hG464, ← hG880, ← hG1136, ← hG3696, ← hG3816, ← hG3976]
      dsimp only [bTailB, pAN0, pS24]; sep_perm
    have h3 : pC ⋆ pHC ⋆ (CryptoRegionV2.word (spF + 464#32) 9 s464').asSep ⋆
        (CryptoRegionV2.word (spF + 880#32) 9 s880').asSep ⋆
        (CryptoRegionV2.word (spF + 1136#32) 16 s1136').asSep ⋆
        (CryptoRegionV2.word (spF + 3696#32) 9 s3696').asSep ⋆
        (CryptoRegionV2.word (spF + 3816#32) 9 s3816').asSep ⋆
        (CryptoRegionV2.byte (spF + 3976#32) 64 hB).asSep ⋆
        (CryptoRegionV2.rodata RODATA_SCALAR29_R_OFF 36).asSep ⋆
        (CryptoRegionV2.rodata RODATA_SCALAR29_RR_OFF 36).asSep ⋆
        (CryptoRegionV2.rodata RODATA_BASEPOINT_L_OFF 36).asSep ⋆ frB =
        pC ⋆ pHC ⋆
        ((CryptoRegionV2.word (spF + 464#32) 9 s464').asSep ⋆
         (CryptoRegionV2.word (spF + 880#32) 9 s880').asSep ⋆
         (CryptoRegionV2.word (spF + 1136#32) 16 s1136').asSep ⋆
         (CryptoRegionV2.word (spF + 3696#32) 9 s3696').asSep ⋆
         (CryptoRegionV2.word (spF + 3816#32) 9 s3816').asSep ⋆
         (CryptoRegionV2.byte (spF + 3976#32) 64 hB).asSep ⋆ bTailB) ⋆
        bRoB ⋆ bLoKeep ⋆ bRoC := by
      dsimp only [frB, bRoB]; sep_perm
    change pC ⋆ pHC ⋆ (CryptoRegionV2.word (spF + 464#32) 9 s464').asSep ⋆
        (CryptoRegionV2.word (spF + 880#32) 9 s880').asSep ⋆
        (CryptoRegionV2.word (spF + 1136#32) 16 s1136').asSep ⋆
        (CryptoRegionV2.word (spF + 3696#32) 9 s3696').asSep ⋆
        (CryptoRegionV2.word (spF + 3816#32) 9 s3816').asSep ⋆
        (CryptoRegionV2.byte (spF + 3976#32) 64 hB).asSep ⋆
        (CryptoRegionV2.rodata RODATA_SCALAR29_R_OFF 36).asSep ⋆
        (CryptoRegionV2.rodata RODATA_SCALAR29_RR_OFF 36).asSep ⋆
        (CryptoRegionV2.rodata RODATA_BASEPOINT_L_OFF 36).asSep ⋆ frB =
        pC ⋆ pExtA ⋆ pS ⋆ pHC ⋆ (CryptoRegionV2.word (spF + 464#32) 40 s464B).asSep ⋆
        pAN0 ⋆ (CryptoRegionV2.byte (spF + 880#32) 256 bNafB).asSep ⋆
        (CryptoRegionV2.word (spF + 1136#32) 320 s1136B).asSep ⋆ pS24 ⋆ pD2 ⋆ pBP ⋆ frC
    rw [h3, h1]; dsimp only [bLoKeep, bRoC, frC, pExtA, pS, pD2, pBP]; sep_perm)
  obtain ⟨sEnd, cEnd, calWC, negAW, tblA, tblB, aNaf, bNaf, i0, hi0, hZero, hAtC, hS0E, hS2E,
    hS6E, hS7E, hADig, hBDig, hASum, hBSum, hTblA, hTblB⟩ :=
    vr_segment_c_correct vc frC hCal ⟨hVCal.1, hVCal.2⟩ hCalNW hSpFAl hSpFNW hCBS3
      hBAX hBAY hBAZ hBAT hAX hAY hAZ hAT (Nat.lt_trans hHCLt edL_lt_pow255) hSBnd hAtC0
  -- Glue `[spF .. spF + 624)` into single 156-word `loW'` (`52 + 40 + 8 + 8 + 8 + 40 = 156`)
  let loW' : Nat → BitVec 32 := fun i =>
    if i < 52 then lo0W i
    else if i < 62 then axW (i - 52)
    else if i < 72 then ayW (i - 62)
    else if i < 82 then azW (i - 72)
    else if i < 92 then atW (i - 82)
    else if i < 100 then rW (i - 92)
    else if i < 108 then leBytesToWord sB (i - 100)
    else if i < 116 then leBytesToWord hCanon (i - 108)
    else negAW (i - 116)
  have hGLo : (CryptoRegionV2.word spF 52 lo0W).asSep ⋆
      ExtPointRegion (spF + 208#32) axW ayW azW atW ⋆
      (CryptoRegionV2.word (spF + 368#32) 8 rW).asSep ⋆
      (CryptoRegionV2.byte (spF + 400#32) 32 sB).asSep ⋆
      (CryptoRegionV2.byte (spF + 432#32) 32 hCanon).asSep ⋆
      (CryptoRegionV2.word (spF + 464#32) 40 negAW).asSep =
      (CryptoRegionV2.word spF 156 loW').asSep := by
    have h1 := wordRegionV2_split_at spF 52 104 loW' (by decide)
    have h2 := wordRegionV2_split_at (spF + 208#32) 40 64 (fun i => loW' (52 + i)) (by decide)
    have h3 := wordRegionV2_split_at (spF + 368#32) 8 56 (fun i => loW' (92 + i)) (by decide)
    have h4 := wordRegionV2_split_at (spF + 400#32) 8 48 (fun i => loW' (100 + i)) (by decide)
    have h5 := wordRegionV2_split_at (spF + 432#32) 8 40 (fun i => loW' (108 + i)) (by decide)
    rw [BitVec.add_assoc spF, show (208#32 : BitVec 32) + BitVec.ofNat 32 (4 * 40) = 368#32 by
      decide] at h2
    rw [BitVec.add_assoc spF, show (368#32 : BitVec 32) + BitVec.ofNat 32 (4 * 8) = 400#32 by
      decide] at h3
    rw [BitVec.add_assoc spF, show (400#32 : BitVec 32) + BitVec.ofNat 32 (4 * 8) = 432#32 by
      decide] at h4
    rw [BitVec.add_assoc spF, show (432#32 : BitVec 32) + BitVec.ofNat 32 (4 * 8) = 464#32 by
      decide] at h5
    rw [h1, show BitVec.ofNat 32 (4 * 52) = 208#32 from rfl, h2,
        wordRegionV2_congr (spF + 368#32) 64 (fun i => loW' (52 + (40 + i)))
          (fun i => loW' (92 + i)) (fun i _ => congrArg loW' (by omega)), h3,
        wordRegionV2_congr (spF + 400#32) 56 (fun i => loW' (92 + (8 + i)))
          (fun i => loW' (100 + i)) (fun i _ => congrArg loW' (by omega)), h4,
        wordRegionV2_congr (spF + 432#32) 48 (fun i => loW' (100 + (8 + i)))
          (fun i => loW' (108 + i)) (fun i _ => congrArg loW' (by omega)), h5,
        wordRegionV2_congr (spF + 464#32) 40 (fun i => loW' (108 + (8 + i)))
          (fun i => loW' (116 + i)) (fun i _ => congrArg loW' (by omega))]
    rw [wordRegionV2_congr spF 52 loW' lo0W (fun i hi => by dsimp only [loW']; simp [hi]),
        word40_eq_extPointRegion (spF + 208#32) (fun i => loW' (52 + i))]
    unfold ExtPointRegion
    rw [wordRegionV2_congr _ 10 (fun i => loW' (52 + i)) axW (fun i hi => by
          dsimp only [loW']; simp [show ¬(52 + i < 52) by omega, show 52 + i < 62 by omega]),
        wordRegionV2_congr _ 10 (fun i => loW' (52 + (10 + i))) ayW (fun i hi => by
          dsimp only [loW']; simp [show ¬(52 + (10 + i) < 52) by omega,
            show ¬(52 + (10 + i) < 62) by omega, show 52 + (10 + i) < 72 by omega]
          exact congrArg ayW (by omega)),
        wordRegionV2_congr _ 10 (fun i => loW' (52 + (20 + i))) azW (fun i hi => by
          dsimp only [loW']; simp [show ¬(52 + (20 + i) < 52) by omega,
            show ¬(52 + (20 + i) < 62) by omega, show ¬(52 + (20 + i) < 72) by omega,
            show 52 + (20 + i) < 82 by omega]; exact congrArg azW (by omega)),
        wordRegionV2_congr _ 10 (fun i => loW' (52 + (30 + i))) atW (fun i hi => by
          dsimp only [loW']; simp [show ¬(52 + (30 + i) < 52) by omega,
            show ¬(52 + (30 + i) < 62) by omega, show ¬(52 + (30 + i) < 72) by omega,
            show ¬(52 + (30 + i) < 82) by omega, show 52 + (30 + i) < 92 by omega]
          exact congrArg atW (by omega)),
        wordRegionV2_congr _ 8 (fun i => loW' (92 + i)) rW (fun i hi => by
          dsimp only [loW']; simp [show ¬(92 + i < 52) by omega, show ¬(92 + i < 62) by omega,
            show ¬(92 + i < 72) by omega, show ¬(92 + i < 82) by omega,
            show ¬(92 + i < 92) by omega, show 92 + i < 100 by omega]),
        ← wordRegionV2_leBytesToWord_eq_byte (spF + 400#32) 8 sB,
        wordRegionV2_congr _ 8 (fun i => loW' (100 + i)) (leBytesToWord sB) (fun i hi => by
          dsimp only [loW']; simp [show ¬(100 + i < 52) by omega, show ¬(100 + i < 62) by omega,
            show ¬(100 + i < 72) by omega, show ¬(100 + i < 82) by omega,
            show ¬(100 + i < 92) by omega, show ¬(100 + i < 100) by omega,
            show 100 + i < 108 by omega]),
        ← wordRegionV2_leBytesToWord_eq_byte (spF + 432#32) 8 hCanon,
        wordRegionV2_congr _ 8 (fun i => loW' (108 + i)) (leBytesToWord hCanon) (fun i hi => by
          dsimp only [loW']; simp [show ¬(108 + i < 52) by omega, show ¬(108 + i < 62) by omega,
            show ¬(108 + i < 72) by omega, show ¬(108 + i < 82) by omega,
            show ¬(108 + i < 92) by omega, show ¬(108 + i < 100) by omega,
            show ¬(108 + i < 108) by omega, show 108 + i < 116 by omega]),
        wordRegionV2_congr _ 40 (fun i => loW' (116 + i)) negAW (fun i _ => by
          dsimp only [loW']; simp [show ¬(116 + i < 52) by omega, show ¬(116 + i < 62) by omega,
            show ¬(116 + i < 72) by omega, show ¬(116 + i < 82) by omega,
            show ¬(116 + i < 92) by omega, show ¬(116 + i < 100) by omega,
            show ¬(116 + i < 108) by omega, show ¬(116 + i < 116) by omega])]
    sep_perm
  refine ⟨sEnd, cEnd, i0, calWC, loW', tblA, tblB,
    qWB, (fun i => qWB (10 + i)), (fun i => qWB (20 + i)),
    rWB, (fun i => rWB (10 + i)), (fun i => rWB (20 + i)), (fun i => rWB (30 + i)),
    eWB, (fun i => eWB (10 + i)), (fun i => eWB (20 + i)), (fun i => eWB (30 + i)),
    aNaf, bNaf, hi0, hZero, hAtC.reframe ?_, hS0E, hS2E.trans (hCBS2.trans hS2), hS6E, hS7E,
    hADig, hBDig, (by rw [hASum, hHCEq]), hBSum, hTblA, hTblB⟩
  rw [← word30_eq_projPointRegion (spF + 3696#32) qWB,
      ← word40_eq_extPointRegion (spF + 3816#32) rWB,
      ← word40_eq_extPointRegion (spF + 3976#32) eWB, ← hGLo]
  dsimp only [frC, bRoB, spF]; sep_perm

end -- public section

/--
info: 'LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.bao1xBoot0_verify_raw_scalar_naf_correct'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms bao1xBoot0_verify_raw_scalar_naf_correct

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0
