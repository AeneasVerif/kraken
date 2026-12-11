/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0Ed25519UnalignedMemcpyBase
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0Ed25519NafBase

/-!
# Zero-Assumption Unaligned 64-Byte `memcpy(dst_al, src_al + 1, 64)` (`0x6001_3df4`)
(`LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0Ed25519Unaligned64`)

Strictly `<= std3` (`[propext, Classical.choice, Quot.sound]`), zero-`sorry`, zero-`native_decide`,
zero-`bv_decide` machine-code proof of `bao1xBoot0_memcpy_unaligned_64_from1` over `Boot0Steps` on
`bao1x-boot0.img`, covering the `Result<InternalSignature, _>` payload copies in both
`VerifyingKey::verify_prehashed` (`0x6000_6c9a`) and `VerifyingKey::verify_strict` (`0x6001_3840`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0

open Kraken.RISCV

private abbrev Mc64Trace := List (BitVec 32 × Nat × Operation)

private noncomputable def tr_m64_entry : Mc64Trace := [
  (0x60013df4#32, 4, .AUIPC .t1 (.int64 0x0)), (0x60013df8#32, 4, .JALR .x0 .t1 (.int64 116))]
private noncomputable def tr_m64_pro : Mc64Trace := [
  (0x60013e68#32, 2, .ADDI .sp .sp (.int64 (-16))), (0x60013e6a#32, 2, .SW .s0 ⟨.sp, (.int64 12)⟩),
  (0x60013e6c#32, 2, .ADDI .a3 .x0 (.int64 16))]
private noncomputable def tr_m64_al : Mc64Trace := [
  (0x60013e72#32, 4, .SUB .a3 .x0 .a0), (0x60013e76#32, 4, .ANDI .a6 .a3 (.int64 3)),
  (0x60013e7a#32, 4, .ADD .t6 .a0 .a6)]
private noncomputable def tr_m64_mid : Mc64Trace := [
  (0x60013e98#32, 4, .ADD .s0 .a1 .a6), (0x60013e9c#32, 4, .SUB .a7 .a2 .a6),
  (0x60013ea0#32, 4, .ANDI .a4 .a7 (.int64 (-4))), (0x60013ea4#32, 4, .ANDI .a2 .s0 (.int64 3)),
  (0x60013ea8#32, 4, .ADD .a3 .t6 .a4)]
private noncomputable def tr_m64_u01 : Mc64Trace := [
  (0x60013ef4#32, 2, .ADDI .a6 .x0 (.int64 0)), (0x60013ef6#32, 2, .ADDI .a5 .x0 (.int64 4)),
  (0x60013ef8#32, 2, .SW .x0 ⟨.sp, (.int64 8)⟩), (0x60013efa#32, 4, .SUB .t2 .a5 .a2),
  (0x60013efe#32, 4, .ADDI .t0 .sp (.int64 8)), (0x60013f02#32, 4, .ANDI .t1 .t2 (.int64 1)),
  (0x60013f06#32, 4, .OR .t0 .t0 .a2)]
private noncomputable def tr_m64_u2 : Mc64Trace := [
  (0x60013f58#32, 4, .LBU .a5 ⟨.s0, (.int64 0)⟩), (0x60013f5c#32, 4, .SB .a5 ⟨.t0, (.int64 0)⟩),
  (0x60013f60#32, 2, .ADDI .a6 .x0 (.int64 1)), (0x60013f62#32, 4, .ANDI .a5 .t2 (.int64 2))]
private noncomputable def tr_m64_u3a : Mc64Trace := [(0x60013f68#32, 4, .ADD .a5 .s0 .a6)]
private noncomputable def tr_m64_u3b : Mc64Trace := [(0x60013f70#32, 2, .ADD .a6 .a6 .t0)]
private noncomputable def tr_m64_u4 : Mc64Trace := [
  (0x60013f76#32, 2, .LW .t4 ⟨.sp, (.int64 8)⟩), (0x60013f78#32, 4, .SLLI .a6 .a2 3),
  (0x60013f7c#32, 4, .ADDI .a5 .t6 (.int64 4)), (0x60013f80#32, 4, .SUB .t5 .s0 .a2)]
private noncomputable def tr_m64_lpre : Mc64Trace := [
  (0x60013f26#32, 4, .SUB .a5 .x0 .a6), (0x60013f2a#32, 4, .ANDI .t3 .a5 (.int64 24))]
private noncomputable def tr_m64_lpost : Mc64Trace := [
  (0x60013f56#32, 2, .JAL .x0 (.int64 56)), (0x60013f8e#32, 4, .SB .x0 ⟨.sp, (.int64 4)⟩),
  (0x60013f92#32, 2, .ADDI .a5 .x0 (.int64 1)), (0x60013f94#32, 4, .SB .x0 ⟨.sp, (.int64 2)⟩)]
private noncomputable def tr_m64_f1 : Mc64Trace := [
  (0x60013f9c#32, 2, .ADDI .a5 .x0 (.int64 0)), (0x60013f9e#32, 2, .ADDI .t3 .x0 (.int64 0)),
  (0x60013fa0#32, 2, .ADDI .t4 .x0 (.int64 0)), (0x60013fa2#32, 2, .ADDI .a2 .sp (.int64 4)),
  (0x60013fa4#32, 2, .JAL .x0 (.int64 22)), (0x60013fba#32, 4, .ANDI .a1 .s0 (.int64 1))]
private noncomputable def tr_m64_f2 : Mc64Trace := [
  (0x60013fc4#32, 2, .ADD .t2 .t2 .t4), (0x60013fc6#32, 4, .LBU .a1 ⟨.t2, (.int64 4)⟩),
  (0x60013fca#32, 4, .SB .a1 ⟨.a2, (.int64 0)⟩), (0x60013fce#32, 4, .LBU .a2 ⟨.sp, (.int64 2)⟩),
  (0x60013fd2#32, 4, .LBU .a5 ⟨.sp, (.int64 4)⟩), (0x60013fd6#32, 2, .SLLI .a2 .a2 16),
  (0x60013fd8#32, 2, .OR .a2 .a2 .a5), (0x60013fda#32, 4, .SRL .a1 .t0 .a6),
  (0x60013fde#32, 4, .SUB .a5 .x0 .a6), (0x60013fe2#32, 4, .OR .a2 .t3 .a2),
  (0x60013fe6#32, 2, .ANDI .a5 .a5 (.int64 24)), (0x60013fe8#32, 4, .SLL .a2 .a2 .a5),
  (0x60013fec#32, 2, .OR .a1 .a1 .a2), (0x60013fee#32, 4, .SW .a1 ⟨.t1, (.int64 0)⟩),
  (0x60013ff2#32, 4, .ADD .a1 .s0 .a4), (0x60013ff6#32, 4, .ANDI .a2 .a7 (.int64 3)),
  (0x60013ffa#32, 4, .ADD .a4 .a3 .a2)]
private noncomputable def tr_m64_jepi : Mc64Trace := [
  (0x60014002#32, 2, .JAL .x0 (.int64 (-276))), (0x60013eee#32, 2, .LW .s0 ⟨.sp, (.int64 12)⟩),
  (0x60013ef0#32, 2, .ADDI .sp .sp (.int64 16))]

private theorem chk_m64_all :
    boot0CheckTrace tr_m64_entry ∧ boot0CheckTrace tr_m64_pro ∧ boot0CheckTrace tr_m64_al ∧
    boot0CheckTrace tr_m64_mid ∧ boot0CheckTrace tr_m64_u01 ∧ boot0CheckTrace tr_m64_u2 ∧
    boot0CheckTrace tr_m64_u3a ∧ boot0CheckTrace tr_m64_u3b ∧ boot0CheckTrace tr_m64_u4 ∧
    boot0CheckTrace tr_m64_lpre ∧ boot0CheckTrace tr_m64_lpost ∧ boot0CheckTrace tr_m64_f1 ∧
    boot0CheckTrace tr_m64_f2 ∧ boot0CheckTrace tr_m64_jepi ∧
    boot0FetchDecode 0x60013e6e#32 = some (4, ⟨.BLTU .a2 .a3 (.int64 102)⟩) ∧
    boot0FetchDecode 0x60013e7e#32 = some (4, ⟨.BGEU .a0 .t6 (.int64 26)⟩) ∧
    boot0FetchDecode 0x60013eac#32 = some (2, ⟨.BNE .a2 .x0 (.int64 72)⟩) ∧
    boot0FetchDecode 0x60013f0a#32 = some (4, ⟨.BNE .t1 .x0 (.int64 78)⟩) ∧
    boot0FetchDecode 0x60013f66#32 = some (2, ⟨.BEQ .a5 .x0 (.int64 (-82))⟩) ∧
    boot0FetchDecode 0x60013f84#32 = some (4, ⟨.BLTU .a5 .a3 (.int64 (-94))⟩) ∧
    boot0FetchDecode 0x60013f98#32 = some (4, ⟨.BNE .a2 .a5 (.int64 14)⟩) ∧
    boot0FetchDecode 0x60013fbe#32 = some (2, ⟨.BNE .a1 .x0 (.int64 6)⟩) ∧
    boot0FetchDecode 0x60013ffe#32 = some (4, ⟨.BLTU .a3 .a4 (.int64 (-288))⟩) ∧
    boot0FetchDecode 0x60013ef2#32 = some (2, ⟨.JALR .x0 .ra (.int64 0)⟩) := by decide

private theorem u8_zext_trunc_id' (b : UInt8) :
    UInt8.ofBitVec ((b.toBitVec.zeroExtend 32).setWidth 8) = b := by
  apply UInt8.eq_of_toBitVec_eq; change ((b.toBitVec.setWidth 32).setWidth 8) = b.toBitVec
  apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]

private theorem sp4_split' (spBase : BitVec 32) (stackW : Nat → BitVec 32) :
    (CryptoRegionV2.word spBase 4 stackW).asSep =
      (CryptoRegionV2.byte spBase 8 (wordBytes stackW)).asSep ⋆
      (CryptoRegionV2.word (spBase + 8#32) 1 (fun i => stackW (2 + i))).asSep ⋆
      (CryptoRegionV2.word (spBase + 12#32) 1 (fun i => stackW (3 + i))).asSep := by
  rw [wordRegionV2_split_at spBase 2 2 stackW (by decide),
      wordRegionV2_split_at (spBase + BitVec.ofNat 32 (4 * 2)) 1 1
        (fun i => stackW (2 + i)) (by decide),
      show BitVec.ofNat 32 (4 * 2) = 8#32 from rfl,
      show spBase + 8#32 + BitVec.ofNat 32 (4 * 1) = spBase + 12#32 by rw [BitVec.add_assoc]; rfl,
      wordRegionV2_eq_byteRegionV2 spBase 2 stackW,
      show (fun i => stackW (2 + (1 + i))) = fun i => stackW (3 + i) from
        funext fun i => by congr 1; omega]
  ac_rfl

private theorem chk_m64_ent_pro : boot0CheckTrace (tr_m64_entry ++ tr_m64_pro) := by decide

private theorem sp4_merge' (spBase : BitVec 32) (b8 : Nat → UInt8) (w2 w3 : BitVec 32) :
    ∃ stackW' : Nat → BitVec 32,
      (CryptoRegionV2.byte spBase 8 b8).asSep ⋆
      (CryptoRegionV2.word (spBase + 8#32) 1 (fun _ => w2)).asSep ⋆
      (CryptoRegionV2.word (spBase + 12#32) 1 (fun _ => w3)).asSep =
      (CryptoRegionV2.word spBase 4 stackW').asSep := by
  let w23 : Nat → BitVec 32 := fun i => if i = 0 then w2 else w3
  let stackW' : Nat → BitVec 32 := fun i => if i < 2 then bytesWord b8 i else w23 (i - 2)
  refine ⟨stackW', ?_⟩
  rw [wordRegionV2_split_at spBase 2 2 stackW' (by decide),
      wordRegionV2_split_at (spBase + BitVec.ofNat 32 (4 * 2)) 1 1
        (fun i => stackW' (2 + i)) (by decide),
      show BitVec.ofNat 32 (4 * 2) = 8#32 from rfl,
      show spBase + 8#32 + BitVec.ofNat 32 (4 * 1) = spBase + 12#32 by rw [BitVec.add_assoc]; rfl,
      byteRegionV2_eq_wordRegionV2 spBase 2 b8,
      wordRegionV2_congr spBase 2 (bytesWord b8) stackW' (fun i hi => by simp [stackW', hi]),
      wordRegionV2_congr (spBase + 8#32) 1 (fun _ => w2) (fun i => stackW' (2 + i)) (fun i hi => by
        have h0 : i = 0 := by omega
        subst h0; simp [stackW', w23]),
      wordRegionV2_congr (spBase + 12#32) 1 (fun _ => w3) (fun i => stackW' (2 + (1 + i)))
        (fun i hi => by
          have h0 : i = 0 := by omega
          subst h0; simp [stackW', w23])]
  ac_rfl

private theorem empty_matches_eq' (dmem : Mem 32) :
    (CryptoMemV2.mk .empty .empty .empty .empty .empty .empty).Matches
      (fun d => d = dmem) dmem := by
  refine ⟨trivial, trivial, trivial, trivial, trivial, trivial, ?_⟩
  unfold CryptoMemV2.asSep CryptoRegionV2.asSep; simp only [Std.ExtHashMap.emp_sep]

private theorem empty_matches_dmem_eq' {dmem dmem' : Mem 32}
    (h : (CryptoMemV2.mk .empty .empty .empty .empty .empty .empty).Matches
      (fun d => d = dmem) dmem') : dmem' = dmem := by
  rcases h with ⟨_, _, _, _, _, _, hSep⟩
  unfold CryptoMemV2.asSep CryptoRegionV2.asSep at hSep
  simp only [Std.ExtHashMap.emp_sep] at hSep; exact hSep

private theorem c12S0' (v : BitVec 32) {rf1 rf2 : RegFile 32}
    (h : cal12OfRf rf1 = cal12OfRf rf2) :
    { cal12OfRf rf1 with s0 := v } = { cal12OfRf rf2 with s0 := v } := by rw [h]

private theorem leBytesToWord_shift1 (b : Nat → UInt8) (i : Nat) :
    (leBytesToWord b i).ushiftRight 8 ||| (leBytesToWord b (i + 1) <<< 24) =
      leBytesToWord (fun j => b (j + 1)) i := by
  have hAnd0 : (leBytesToWord b i).ushiftRight 8 &&& (leBytesToWord b (i + 1) <<< 24) = 0#32 := by
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    change (((leBytesToWord b i) >>> 8) &&& (leBytesToWord b (i + 1) <<< 24)).getLsbD k =
      (0#32 : BitVec 32).getLsbD k
    rw [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft,
        BitVec.getLsbD_zero]
    by_cases h24 : k < 24
    · simp [show ¬(24 ≤ k) by omega]
    · have hGe : 32 ≤ 8 + k := by omega
      have hF : (leBytesToWord b i).getLsbD (8 + k) = false := by
        rw [BitVec.getLsbD]; exact Nat.testBit_lt_two_pow
          (Nat.lt_of_lt_of_le (leBytesToWord b i).isLt (Nat.pow_le_pow_right (by decide) hGe))
      simp [hF]
  rw [← BitVec.add_eq_or_of_and_eq_zero _ _ hAnd0]
  apply BitVec.eq_of_toNat_eq
  have h0 := (b (4 * i)).toNat_lt; have h1 := (b (4 * i + 1)).toNat_lt
  have h2 := (b (4 * i + 2)).toNat_lt; have h3 := (b (4 * i + 3)).toNat_lt
  have h4 := (b (4 * (i + 1))).toNat_lt; have h5 := (b (4 * (i + 1) + 1)).toNat_lt
  have h6 := (b (4 * (i + 1) + 2)).toNat_lt; have h7 := (b (4 * (i + 1) + 3)).toNat_lt
  have hN1 : (leBytesToWord b i).toNat =
      (b (4 * i)).toNat + (b (4 * i + 1)).toNat * 256 +
      (b (4 * i + 2)).toNat * 65536 + (b (4 * i + 3)).toNat * 16777216 := by
    unfold leBytesToWord; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hN2 : (leBytesToWord b (i + 1)).toNat =
      (b (4 * (i + 1))).toNat + (b (4 * (i + 1) + 1)).toNat * 256 +
      (b (4 * (i + 1) + 2)).toNat * 65536 + (b (4 * (i + 1) + 3)).toNat * 16777216 := by
    unfold leBytesToWord; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hN3 : (leBytesToWord (fun j => b (j + 1)) i).toNat =
      (b (4 * i + 1)).toNat + (b (4 * i + 2)).toNat * 256 +
      (b (4 * i + 3)).toNat * 65536 + (b (4 * (i + 1))).toNat * 16777216 := by
    unfold leBytesToWord; dsimp only
    rw [show 4 * i + 1 + 1 = 4 * i + 2 by omega, show 4 * i + 2 + 1 = 4 * i + 3 by omega,
        show 4 * i + 3 + 1 = 4 * (i + 1) by omega, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  change (((leBytesToWord b i) >>> 8) + (leBytesToWord b (i + 1) <<< 24)).toNat = _
  rw [BitVec.toNat_add, BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft,
      Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, hN1, hN2, hN3]
  have hShr : ((b (4 * i)).toNat + (b (4 * i + 1)).toNat * 256 +
      (b (4 * i + 2)).toNat * 65536 + (b (4 * i + 3)).toNat * 16777216) / 2 ^ 8 =
      (b (4 * i + 1)).toNat + (b (4 * i + 2)).toNat * 256 + (b (4 * i + 3)).toNat * 65536 := by
    omega
  have hShl : ((b (4 * (i + 1))).toNat + (b (4 * (i + 1) + 1)).toNat * 256 +
      (b (4 * (i + 1) + 2)).toNat * 65536 + (b (4 * (i + 1) + 3)).toNat * 16777216) *
      2 ^ 24 % 2 ^ 32 = (b (4 * (i + 1))).toNat * 16777216 := by
    have hEq : ((b (4 * (i + 1))).toNat + (b (4 * (i + 1) + 1)).toNat * 256 +
        (b (4 * (i + 1) + 2)).toNat * 65536 + (b (4 * (i + 1) + 3)).toNat * 16777216) * 2 ^ 24 =
        (b (4 * (i + 1))).toNat * 16777216 +
        ((b (4 * (i + 1) + 1)).toNat + (b (4 * (i + 1) + 2)).toNat * 256 +
         (b (4 * (i + 1) + 3)).toNat * 65536) * 2 ^ 32 := by omega
    rw [hEq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  rw [hShr, hShl, Nat.mod_eq_of_lt (by omega)]

private theorem mc_from1_pre (env : MmioEnv 32)
    (st : MmioState 32) (frMain : Mem 32 → Prop)
    (spBase dstBase srcBase ra : BitVec 32) (stackW srcW : Nat → BitVec 32)
    (hPc : st.mach.pc = pc64 PC_MEMCPY)
    (hSp : st.mach.data.regs.get .sp = spBase + 16#32)
    (hA0 : st.mach.data.regs.get .a0 = dstBase)
    (hA1 : st.mach.data.regs.get .a1 = srcBase + 1#32) (hA2 : st.mach.data.regs.get .a2 = 64#32)
    (hRa : st.mach.data.regs.get .ra = ra)
    (hSpAl : spBase.toNat % 4 = 0) (hSpWrap : spBase.toNat + 16 < 2 ^ 32)
    (hDstAl : dstBase.toNat % 4 = 0) (hDstWrap : dstBase.toNat + 64 < 2 ^ 32)
    (hSrcAl : srcBase.toNat % 4 = 0) (hSrcWrap : srcBase.toNat + 68 < 2 ^ 32)
    (hMem : st.mach.data.dmem =⋆
      (CryptoRegionV2.word (spBase + 12#32) 1 (fun i => stackW (3 + i))).asSep ⋆
      (CryptoRegionV2.word (spBase + 8#32) 1 (fun i => stackW (2 + i))).asSep ⋆
      (CryptoRegionV2.byte spBase 8 (wordBytes stackW)).asSep ⋆
      (CryptoRegionV2.byte srcBase 4 (wordBytes srcW)).asSep ⋆ frMain) :
    let rf0 := st.mach.data.regs
    let bsSp8 : Nat → UInt8 := fun j =>
      match j with | 0 => 0 | 1 => wordBytes srcW 1 | 2 => wordBytes srcW 2 | _ => wordBytes srcW 3
    ∃ (k : Nat) (stL : MmioState 32),
      Boot0Steps env k st stL ∧ stL.mmioLog = st.mmioLog ∧ stL.mach.pc = pc64 0x60013f2e#32 ∧
      stL.mach.data.regs.get .ra = ra ∧ stL.mach.data.regs.get .sp = spBase ∧
      stL.mach.data.regs.get .a2 = 1#32 ∧ stL.mach.data.regs.get .a3 = dstBase + 64#32 ∧
      stL.mach.data.regs.get .a4 = 64#32 ∧ stL.mach.data.regs.get .a6 = 8#32 ∧
      stL.mach.data.regs.get .a7 = 64#32 ∧ stL.mach.data.regs.get .t3 = 24#32 ∧
      stL.mach.data.regs.get .t4 = bytesWord bsSp8 0 ∧
      stL.mach.data.regs.get .t5 = srcBase ∧ stL.mach.data.regs.get .t6 = dstBase ∧
      cal12OfRf stL.mach.data.regs = { cal12OfRf rf0 with s0 := srcBase + 1#32 } ∧
      (stL.mach.data.dmem =⋆
        (CryptoRegionV2.word (spBase + 8#32) 1 (fun _ => bytesWord bsSp8 0)).asSep ⋆
        (CryptoRegionV2.word (spBase + 12#32) 1
          (fun j => if j == 0 then rf0.get .s0 else stackW (3 + j))).asSep ⋆
        (CryptoRegionV2.byte spBase 8 (wordBytes stackW)).asSep ⋆
        (CryptoRegionV2.byte srcBase 4 (wordBytes srcW)).asSep ⋆ frMain) := by
  intro rf0 bsSp8
  obtain ⟨hcEnt, hcPro, hcAl, hcMid, hcU01, hcU2, hcU3a, hcU3b, hcU4, hcLpre, _, _, _, _,
    hBr3e6e, hBr3e7e, hBr3eac, hBr3f0a, hBr3f66, hBr3f84, _⟩ := chk_m64_all
  let pSp12 := (CryptoRegionV2.word (spBase + 12#32) 1 (fun i => stackW (3 + i))).asSep
  let pSp8 := (CryptoRegionV2.word (spBase + 8#32) 1 (fun i => stackW (2 + i))).asSep
  let pSpB8 := (CryptoRegionV2.byte spBase 8 (wordBytes stackW)).asSep
  let pSrcB0 := (CryptoRegionV2.byte srcBase 4 (wordBytes srcW)).asSep
  let pSp12' := (CryptoRegionV2.word (spBase + 12#32) 1
    (fun j => if j == 0 then rf0.get .s0 else stackW (3 + j))).asSep
  let frEntry := pSp8 ⋆ pSpB8 ⋆ pSrcB0 ⋆ frMain
  have hVSp12 : (CryptoRegionV2.word (spBase + 12#32) 1 (fun i => stackW (3 + i))).Valid :=
    word1_valid_add 12 _ hSpAl (by decide) (by omega)
  have hVSp8 : (CryptoRegionV2.word (spBase + 8#32) 1 (fun i => stackW (2 + i))).Valid :=
    word1_valid_add 8 _ hSpAl (by decide) (by omega)
  have hVSrcB0 : (CryptoRegionV2.byte srcBase 4 (wordBytes srcW)).Valid := by
    dsimp only [CryptoRegionV2.Valid]; omega
  -- 1. Entry + prologue + BLTU(64, 16) not taken + align + BGEU(dst, dst) taken
  let m0 : CryptoMemV2 := ⟨.word (spBase + 12#32) 1 (fun i => stackW (3 + i)),
    .empty, .empty, .empty, .empty, .empty⟩
  let m1 : CryptoMemV2 := ⟨.word (spBase + 12#32) 1
    (fun j => if j == 0 then rf0.get .s0 else stackW (3 + j)),
    .empty, .empty, .empty, .empty, .empty⟩
  let r0 := mkCryptoRegsV2 rf0
    [(.sp, .ptr 0 (spBase + 12#32) 4#32), (.a0, .val dstBase),
     (.a1, .val (srcBase + 1#32)), (.a2, .val 64#32), (.ra, .val ra)]
  have hAg0 : r0.agrees m0 rf0 := by
    apply mkCryptoRegsV2_agrees; intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact ⟨by simp, hSp.trans (by dsimp only [RVal.eval]; rw [BitVec.add_assoc]; rfl), rfl⟩
    · exact ⟨by simp, hA0, trivial⟩
    · exact ⟨by simp, hA1, trivial⟩
    · exact ⟨by simp, hA2, trivial⟩
    · exact ⟨by simp, hRa, trivial⟩
  obtain ⟨cs1, st1, hT1, hB1, hL1, hPc1, hR1, hM1⟩ :=
    run_mc_exact env (tr_m64_entry ++ tr_m64_pro) chk_m64_ent_pro hPc hAg0
      (cryptoMemV2_mk1_matches hVSp12
        (sep_ac (by change pSp12 ⋆ pSp8 ⋆ pSpB8 ⋆ pSrcB0 ⋆ frMain = pSp12 ⋆ frEntry
                    dsimp only [frEntry]; ac_rfl) hMem))
      0x60013e6e#32 m1 rfl
  have hEq1 := Option.some.inj hT1
  obtain ⟨st2, hS2, hL2, hPc2, hR2, hD2⟩ := boot0Step_bltu env hPc1 hBr3e6e (by decide)
  have hBr2 : (st1.mach.data.regs.get .a2).ult (st1.mach.data.regs.get .a3) = false := by
    rw [evAg hR1 .a2 (v := 64#32) (by rw [← hEq1]; try rfl),
        evAg hR1 .a3 (v := 16#32) (by rw [← hEq1]; try rfl)]; decide
  simp only [hBr2, Bool.false_eq_true, ↓reduceIte] at hPc2
  obtain ⟨cs3, st3, hT3, hB3, hL3, hPc3, hR3, hM3⟩ :=
    run_mc_exact env tr_m64_al hcAl hPc2 (by rw [hR2]; exact hR1) (by rw [hD2]; exact hM1)
      0x60013e7e#32 m1 (by rw [← hEq1]; try rfl)
  rw [← hEq1] at hT3; have hEq3 := Option.some.inj hT3
  have hA6_3 : st3.mach.data.regs.get .a6 = 0#32 :=
    (evAg hR3 .a6 (by rw [← hEq3]; try rfl)).trans (aligned4_neg_and3 hDstAl)
  have hT6_3 : st3.mach.data.regs.get .t6 = dstBase := by
    rw [evAg hR3 .t6 (v := dstBase + ((0#32 - dstBase) &&& 3#32)) (by rw [← hEq3]; try rfl),
        aligned4_neg_and3 hDstAl, BitVec.add_zero]
  have hA0_3 : st3.mach.data.regs.get .a0 = dstBase := evAg hR3 .a0 (by rw [← hEq3]; try rfl)
  obtain ⟨st4, hS4, hL4, hPc4, hR4, hD4⟩ := boot0Step_bgeu env hPc3 hBr3e7e (by decide)
  have hBr4 : (st3.mach.data.regs.get .a0).ult (st3.mach.data.regs.get .t6) = false := by
    rw [hA0_3, hT6_3]; simp [BitVec.ult]
  simp only [hBr4, Bool.not_false, ↓reduceIte] at hPc4
  -- 2. mid + BNE(1, 0) taken -> 0x60013ef4
  let r4 := mkCryptoRegsV2 st4.mach.data.regs
    [(.sp, .val spBase), (.a1, .val (srcBase + 1#32)), (.a2, .val 64#32),
     (.a6, .val 0#32), (.t6, .val dstBase)]
  have hSp3 : st3.mach.data.regs.get .sp = spBase :=
    (evAg hR3 .sp (v := (spBase + 12#32) + (-12#32)) (by rw [← hEq3]; try rfl)).trans
      (by rw [BitVec.add_assoc]; simp)
  have hRa3 : st3.mach.data.regs.get .ra = ra := evAg hR3 .ra (by rw [← hEq3]; try rfl)
  have hCal3 : cal12OfRf st3.mach.data.regs = cal12OfRf rf0 := c12Ag hR3 (by rw [← hEq3]; try rfl)
  have hAg4 : r4.agrees m1 st4.mach.data.regs := by
    apply mkCryptoRegsV2_agrees; intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact ⟨by simp, by rw [hR4]; exact hSp3, trivial⟩
    · exact ⟨by simp, by rw [hR4]; exact evAg hR3 .a1 (by rw [← hEq3]; try rfl), trivial⟩
    · exact ⟨by simp, by rw [hR4]; exact evAg hR3 .a2 (by rw [← hEq3]; try rfl), trivial⟩
    · exact ⟨by simp, by rw [hR4]; exact hA6_3, trivial⟩
    · exact ⟨by simp, by rw [hR4]; exact hT6_3, trivial⟩
  obtain ⟨cs5, st5, hT5, hB5, hL5, hPc5, hR5, hM5⟩ :=
    run_mc_exact env tr_m64_mid hcMid hPc4 hAg4 (by rw [hD4]; exact hM3) 0x60013eac#32 m1 rfl
  have hEq5 := Option.some.inj hT5
  have hS0_5 : st5.mach.data.regs.get .s0 = srcBase + 1#32 :=
    (evAg hR5 .s0 (v := (srcBase + 1#32) + 0#32)
      (by rw [← hEq5]; try rfl)).trans (BitVec.add_zero _)
  have hA2_5 : st5.mach.data.regs.get .a2 = 1#32 := by
    rw [evAg hR5 .a2 (v := ((srcBase + 1#32) + 0#32) &&& 3#32) (by rw [← hEq5]; try rfl),
        BitVec.add_zero, aligned4_add1_and3 hSrcAl]
  have hA3_5 : st5.mach.data.regs.get .a3 = dstBase + 64#32 :=
    evAg hR5 .a3 (by rw [← hEq5]; try rfl)
  have hA4_5 : st5.mach.data.regs.get .a4 = 64#32 := evAg hR5 .a4 (by rw [← hEq5]; try rfl)
  have hA7_5 : st5.mach.data.regs.get .a7 = 64#32 := evAg hR5 .a7 (by rw [← hEq5]; try rfl)
  have hT6_5 : st5.mach.data.regs.get .t6 = dstBase := evAg hR5 .t6 (by rw [← hEq5]; try rfl)
  have hSp5 : st5.mach.data.regs.get .sp = spBase := evAg hR5 .sp (by rw [← hEq5]; try rfl)
  have hRa5 : st5.mach.data.regs.get .ra = ra :=
    (evAg hR5 .ra (by rw [← hEq5]; try rfl)).trans (by rw [hR4]; exact hRa3)
  have hCal5 : cal12OfRf st5.mach.data.regs = { cal12OfRf rf0 with s0 := srcBase + 1#32 } := by
    have h := c12Ag hR5 (by rw [← hEq5]; try rfl)
    rw [BitVec.add_zero] at h
    exact h.trans (c12S0' (srcBase + 1#32) (by rw [hR4]; exact hCal3))
  obtain ⟨st6, hS6, hL6, hPc6, hR6, hD6⟩ := boot0Step_bne env hPc5 hBr3eac (by decide)
  have hBr6 : (st5.mach.data.regs.get .a2 == st5.mach.data.regs.get .x0) = false := by
    rw [hA2_5, evAg hR5 .x0 (by rw [← hEq5]; try rfl)]; rfl
  simp only [bne, hBr6, Bool.not_false, ↓reduceIte] at hPc6
  -- 3. u01 (sw x0, 8(sp); t2=3; t0=sp+9; t1=1) + BNE(1,0) taken -> 0x60013f58
  let m6 : CryptoMemV2 := ⟨.word (spBase + 8#32) 1 (fun i => stackW (2 + i)),
    .byte srcBase 4 (wordBytes srcW), .empty, .empty, .empty, .empty⟩
  let m7 : CryptoMemV2 :=
    ⟨.word (spBase + 8#32) 1 (fun j => if j == 0 then 0#32 else stackW (2 + j)),
    .byte srcBase 4 (wordBytes srcW), .empty, .empty, .empty, .empty⟩
  let fr6 := pSp12' ⋆ pSpB8 ⋆ frMain
  have hM6 : m6.Matches fr6 st6.mach.data.dmem := by
    rw [hD6]; have hm := (cryptoMemV2_mk1_unmatch hM5).2
    change st5.mach.data.dmem =⋆ pSp12' ⋆ frEntry at hm
    exact cryptoMemV2_mk2_matches hVSp8 hVSrcB0
      (sep_ac (by change pSp12' ⋆ frEntry = pSp8 ⋆ pSrcB0 ⋆ fr6
                  dsimp only [frEntry, fr6]; ac_rfl) hm)
  let r6 := mkCryptoRegsV2 st6.mach.data.regs
    [(.sp, .ptr 0 (spBase + 8#32) (-8#32)), (.a2, .val 1#32)]
  have hAg6 : r6.agrees m6 st6.mach.data.regs := by
    apply mkCryptoRegsV2_agrees; intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact ⟨by simp, by
        rw [hR6]
        exact hSp5.trans (by dsimp only [RVal.eval]; rw [BitVec.add_assoc]; simp), rfl⟩
    · exact ⟨by simp, by rw [hR6]; exact hA2_5, trivial⟩
  obtain ⟨cs7, st7, hT7, hB7, hL7, hPc7, hR7, hM7⟩ :=
    run_mc_exact env tr_m64_u01 hcU01 hPc6 hAg6 hM6 0x60013f0a#32 m7 rfl
  have hEq7 := Option.some.inj hT7
  obtain ⟨st8, hS8, hL8, hPc8, hR8, hD8⟩ := boot0Step_bne env hPc7 hBr3f0a (by decide)
  have hBr8 : (st7.mach.data.regs.get .t1 == st7.mach.data.regs.get .x0) = false := by
    rw [evAg hR7 .t1 (by rw [← hEq7]; try rfl), evAg hR7 .x0 (by rw [← hEq7]; try rfl)]; rfl
  simp only [bne, hBr8, Bool.not_false, ↓reduceIte] at hPc8
  -- 4. u2 (LBU byte 1, SB sp+9, a6=1, a5=2) + BEQ(2,0) not taken + u3a + LH + u3b + SH
  have hT0_8 : st8.mach.data.regs.get .t0 = (spBase + 8#32) + 1#32 := by
    rw [hR8, evAg hR7 .t0 (v := ((spBase + 8#32) + ((-8#32) + 8#32)) ||| 1#32)
        (by rw [← hEq7]; try rfl),
        show ((-8#32 : BitVec 32) + 8#32) = 0#32 from rfl, BitVec.add_zero]
    exact aligned4_or_lt4 (by rw [BitVec.toNat_add, show (8#32 : BitVec 32).toNat = 8 from rfl,
      Nat.mod_eq_of_lt (by omega : spBase.toNat + 8 < 2 ^ 32)]; omega) (by decide)
  let m8 : CryptoMemV2 := ⟨.byte (spBase + 8#32) 4 (fun _ => 0),
    .byte srcBase 4 (wordBytes srcW), .empty, .empty, .empty, .empty⟩
  let spB8_9 : Nat → UInt8 := fun j => if j == 1 then wordBytes srcW 1 else 0
  let m9 : CryptoMemV2 := ⟨.byte (spBase + 8#32) 4 spB8_9,
    .byte srcBase 4 (wordBytes srcW), .empty, .empty, .empty, .empty⟩
  have hM8 : m8.Matches fr6 st8.mach.data.dmem := by
    rw [hD8]; have hm := (cryptoMemV2_mk2_unmatch hM7).2.2
    rw [wordRegionV2_congr (spBase + 8#32) 1 _ (fun _ => 0#32)
          (fun j hj => by have h0 : j = 0 := (by omega); subst h0; rfl),
        wordRegionV2_eq_byteRegionV2 (spBase + 8#32) 1 (fun _ => 0#32),
        byteRegionV2_congr (spBase + 8#32) 4 _ (fun _ => 0)
          (fun j hj => by
            have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
            rcases this with rfl | rfl | rfl | rfl <;> rfl)] at hm
    exact cryptoMemV2_mk2_matches (byte4_valid_add 8 _ (by omega)) hVSrcB0 hm
  have hCal8 : cal12OfRf st8.mach.data.regs = { cal12OfRf rf0 with s0 := srcBase + 1#32 } := by
    rw [hR8]; exact (c12Ag hR7 (by rw [← hEq7]; try rfl)).trans (by rw [hR6]; exact hCal5)
  have hSp8 : st8.mach.data.regs.get .sp = spBase := by
    rw [hR8, evAg hR7 .sp (v := (spBase + 8#32) + (-8#32)) (by rw [← hEq7]; try rfl),
        BitVec.add_assoc]; simp
  have hRa8 : st8.mach.data.regs.get .ra = ra := by
    rw [hR8]; exact (evAg hR7 .ra (by rw [← hEq7]; try rfl)).trans (by rw [hR6]; exact hRa5)
  have hA3_8 : st8.mach.data.regs.get .a3 = dstBase + 64#32 := by
    rw [hR8]; exact (evAg hR7 .a3 (by rw [← hEq7]; try rfl)).trans (by rw [hR6]; exact hA3_5)
  have hA4_8 : st8.mach.data.regs.get .a4 = 64#32 := by
    rw [hR8]; exact (evAg hR7 .a4 (by rw [← hEq7]; try rfl)).trans (by rw [hR6]; exact hA4_5)
  have hA7_8 : st8.mach.data.regs.get .a7 = 64#32 := by
    rw [hR8]; exact (evAg hR7 .a7 (by rw [← hEq7]; try rfl)).trans (by rw [hR6]; exact hA7_5)
  have hT6_8 : st8.mach.data.regs.get .t6 = dstBase := by
    rw [hR8]; exact (evAg hR7 .t6 (by rw [← hEq7]; try rfl)).trans (by rw [hR6]; exact hT6_5)
  have hA2_8 : st8.mach.data.regs.get .a2 = 1#32 := by
    rw [hR8]; exact evAg hR7 .a2 (by rw [← hEq7]; try rfl)
  let r8 := mkCryptoRegsV2 st8.mach.data.regs
    [(.s0, .ptr 1 srcBase 1#32), (.t0, .ptr 0 (spBase + 8#32) 1#32), (.t2, .val 3#32)]
  have hAg8 : r8.agrees m8 st8.mach.data.regs := by
    apply mkCryptoRegsV2_agrees; intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact ⟨by simp, congrArg CurveCal12.s0 hCal8, rfl⟩
    · exact ⟨by simp, hT0_8, rfl⟩
    · exact ⟨by simp, by rw [hR8]; exact evAg hR7 .t2 (by rw [← hEq7]; try rfl), trivial⟩
  obtain ⟨cs9, st9, hT9, hB9, hL9, hPc9, hR9, hM9⟩ := run_mc_exact env tr_m64_u2 hcU2 hPc8 hAg8 hM8
    0x60013f66#32 m9 (by
      have hU := u8_zext_trunc_id' (wordBytes srcW 1)
      dsimp only [tr_m64_u2, m9, m8, r8, spB8_9]; rw [← hU]; rfl)
  have hEq9 := Option.some.inj hT9
  obtain ⟨st10, hS10, hL10, hPc10, hR10, hD10⟩ := boot0Step_beq env hPc9 hBr3f66 (by decide)
  have hBr10 : (st9.mach.data.regs.get .a5 == st9.mach.data.regs.get .x0) = false := by
    rw [evAg hR9 .a5 (by rw [← hEq9]; try rfl), evAg hR9 .x0 (by rw [← hEq9]; try rfl)]; rfl
  simp only [hBr10, Bool.false_eq_true, ↓reduceIte] at hPc10
  obtain ⟨cs11, st11, hT11, hB11, hL11, hPc11, hR11, hM11⟩ :=
    run_mc_exact env tr_m64_u3a hcU3a hPc10 (by rw [hR10]; exact hR9) (by rw [hD10]; exact hM9)
      0x60013f6c#32 m9 (by rw [← hEq9]; try rfl)
  rw [← hEq9] at hT11; have hEq11 := Option.some.inj hT11
  have hA5_11 : st11.mach.data.regs.get .a5 = srcBase + 2#32 :=
    evAg hR11 .a5 (v := srcBase + (1#32 + 1#32)) (by rw [← hEq11]; try rfl)
  have hSrc2Al : (srcBase + 2#32).toNat % 2 = 0 := by
    rw [BitVec.toNat_add, show (2#32 : BitVec 32).toNat = 2 from rfl,
        Nat.mod_eq_of_lt (by omega : srcBase.toNat + 2 < 2 ^ 32)]; omega
  have hD11LH : st11.mach.data.dmem =⋆
      (Eq ([wordBytes srcW 2, wordBytes srcW 3].At (srcBase + 2#32))) ⋆
      ((Eq ([wordBytes srcW 0, wordBytes srcW 1].At srcBase)) ⋆
        (CryptoRegionV2.byte (spBase + 8#32) 4 spB8_9).asSep ⋆ fr6) := by
    have hSep := (cryptoMemV2_mk2_unmatch hM11).2.2
    rw [byte4_split_2_2 srcBase] at hSep; exact sep_ac (by ac_rfl) hSep
  obtain ⟨st12, hS12, hL12, hPc12, hD12, hR12⟩ := boot0Step_lh_3f6c env hPc11 hA5_11 hSrc2Al hD11LH
  let mE : CryptoMemV2 := ⟨.empty, .empty, .empty, .empty, .empty, .empty⟩
  let r12 := mkCryptoRegsV2 st12.mach.data.regs
    [(.a6, .val 1#32), (.t0, .val ((spBase + 8#32) + 1#32))]
  have hAg12 : r12.agrees mE st12.mach.data.regs := by
    apply mkCryptoRegsV2_agrees; intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact ⟨by simp, by rw [hR12]; exact evAg hR11 .a6 (by rw [← hEq11]; try rfl), trivial⟩
    · exact ⟨by simp, by rw [hR12]; exact evAg hR11 .t0 (by rw [← hEq11]; try rfl), trivial⟩
  obtain ⟨cs13, st13, hT13, hB13, hL13, hPc13, hR13, hM13⟩ :=
    run_mc_exact env tr_m64_u3b hcU3b hPc12 hAg12 (empty_matches_eq' _) 0x60013f72#32 mE rfl
  have hEq13 := Option.some.inj hT13
  have hD13Eq : st13.mach.data.dmem = st11.mach.data.dmem :=
    (empty_matches_dmem_eq' hM13).trans hD12
  have hA6_13 : st13.mach.data.regs.get .a6 = (spBase + 8#32) + 2#32 :=
    (evAg hR13 .a6 (v := 1#32 + ((spBase + 8#32) + 1#32)) (by rw [← hEq13]; try rfl)).trans
      (by rw [BitVec.add_comm 1#32, BitVec.add_assoc]; rfl)
  have hA5_13 : st13.mach.data.regs.get .a5 =
      (BitVec.ofInt 16 (Int.ofBytes [wordBytes srcW 2, wordBytes srcW 3])).signExtend 32 := by
    rw [evAg hR13 .a5 (v := st12.mach.data.regs.get .a5) (by rw [← hEq13]; try rfl), hR12]; rfl
  have hSp10Al : ((spBase + 8#32) + 2#32).toNat % 2 = 0 := by
    rw [BitVec.add_assoc, BitVec.toNat_add, show (8#32 + 2#32 : BitVec 32).toNat = 10 from rfl,
        Nat.mod_eq_of_lt (by omega : spBase.toNat + 10 < 2 ^ 32)]; omega
  have hD13SH : st13.mach.data.dmem =⋆
      (Eq ([(0 : UInt8), (0 : UInt8)].At ((spBase + 8#32) + 2#32))) ⋆
      ((Eq ([(0 : UInt8), wordBytes srcW 1].At (spBase + 8#32))) ⋆ pSrcB0 ⋆ fr6) := by
    rw [hD13Eq]; have hSep := (cryptoMemV2_mk2_unmatch hM11).2.2
    rw [byte4_split_2_2 (spBase + 8#32)] at hSep
    exact sep_ac (by dsimp only [pSrcB0, spB8_9]; ac_rfl) hSep
  obtain ⟨st14, hS14, hL14, hPc14, hR14, hD14⟩ :=
    boot0Step_sh_3f72 env hPc13 hA6_13 hA5_13 hSp10Al hD13SH
  rw [toBytes2_signExt_ofBytes] at hD14
  -- 5. u4 + BLTU(dst+4, dst+64) taken + lpre -> 0x60013f2e!
  have hSp8Word : (CryptoRegionV2.word (spBase + 8#32) 1 (fun _ => bytesWord bsSp8 0)).asSep =
      (Eq ([(0 : UInt8), wordBytes srcW 1].At (spBase + 8#32))) ⋆
      (Eq ([wordBytes srcW 2, wordBytes srcW 3].At ((spBase + 8#32) + 2#32))) := by
    have hBs : (CryptoRegionV2.byte (spBase + 8#32) 4 bsSp8).asSep =
        (Eq ([(0 : UInt8), wordBytes srcW 1].At (spBase + 8#32))) ⋆
        (Eq ([wordBytes srcW 2, wordBytes srcW 3].At ((spBase + 8#32) + 2#32))) :=
      byte4_split_2_2 (spBase + 8#32) bsSp8
    rw [← hBs, byteRegionV2_eq_wordRegionV2 (spBase + 8#32) 1]
    exact wordRegionV2_congr _ 1 _ _ (fun j hj => by have h0 : j = 0 := (by omega); subst h0; rfl)
  let m14 : CryptoMemV2 := ⟨.word (spBase + 8#32) 1 (fun _ => bytesWord bsSp8 0),
    .empty, .empty, .empty, .empty, .empty⟩
  have hM14 : m14.Matches (pSrcB0 ⋆ fr6) st14.mach.data.dmem :=
    cryptoMemV2_mk1_matches ⟨hVSp8.1, hVSp8.2⟩ (by rw [hSp8Word]; exact sep_ac (by ac_rfl) hD14)
  have hCal14 : cal12OfRf st14.mach.data.regs = { cal12OfRf rf0 with s0 := srcBase + 1#32 } := by
    rw [hR14, c12Ag hR13 (c := cal12OfRf st12.mach.data.regs) (by rw [← hEq13]; try rfl), hR12]
    exact (c12Ag hR11 (c := { cal12OfRf st8.mach.data.regs with s0 := srcBase + 1#32 })
      (by rw [← hEq11]; try rfl)).trans (by rw [hCal8])
  have hSp14 : st14.mach.data.regs.get .sp = spBase := by
    rw [hR14, evAg hR13 .sp (v := st12.mach.data.regs.get .sp) (by rw [← hEq13]; try rfl), hR12]
    exact (evAg hR11 .sp (by rw [← hEq11]; try rfl)).trans hSp8
  have hRa14 : st14.mach.data.regs.get .ra = ra := by
    rw [hR14, evAg hR13 .ra (v := st12.mach.data.regs.get .ra) (by rw [← hEq13]; try rfl), hR12]
    exact (evAg hR11 .ra (by rw [← hEq11]; try rfl)).trans hRa8
  have hA2_14 : st14.mach.data.regs.get .a2 = 1#32 := by
    rw [hR14, evAg hR13 .a2 (v := st12.mach.data.regs.get .a2) (by rw [← hEq13]; try rfl), hR12]
    exact (evAg hR11 .a2 (by rw [← hEq11]; try rfl)).trans hA2_8
  have hA3_14 : st14.mach.data.regs.get .a3 = dstBase + 64#32 := by
    rw [hR14, evAg hR13 .a3 (v := st12.mach.data.regs.get .a3) (by rw [← hEq13]; try rfl), hR12]
    exact (evAg hR11 .a3 (by rw [← hEq11]; try rfl)).trans hA3_8
  have hA4_14 : st14.mach.data.regs.get .a4 = 64#32 := by
    rw [hR14, evAg hR13 .a4 (v := st12.mach.data.regs.get .a4) (by rw [← hEq13]; try rfl), hR12]
    exact (evAg hR11 .a4 (by rw [← hEq11]; try rfl)).trans hA4_8
  have hA7_14 : st14.mach.data.regs.get .a7 = 64#32 := by
    rw [hR14, evAg hR13 .a7 (v := st12.mach.data.regs.get .a7) (by rw [← hEq13]; try rfl), hR12]
    exact (evAg hR11 .a7 (by rw [← hEq11]; try rfl)).trans hA7_8
  have hT6_14 : st14.mach.data.regs.get .t6 = dstBase := by
    rw [hR14, evAg hR13 .t6 (v := st12.mach.data.regs.get .t6) (by rw [← hEq13]; try rfl), hR12]
    exact (evAg hR11 .t6 (by rw [← hEq11]; try rfl)).trans hT6_8
  let r14 := mkCryptoRegsV2 st14.mach.data.regs
    [(.sp, .ptr 0 (spBase + 8#32) (-8#32)), (.a2, .val 1#32),
     (.t6, .val dstBase), (.s0, .val (srcBase + 1#32))]
  have hAg14 : r14.agrees m14 st14.mach.data.regs := by
    apply mkCryptoRegsV2_agrees; intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact ⟨by simp, hSp14.trans (by dsimp only [RVal.eval]; rw [BitVec.add_assoc]; simp), rfl⟩
    · exact ⟨by simp, hA2_14, trivial⟩
    · exact ⟨by simp, hT6_14, trivial⟩
    · exact ⟨by simp, congrArg CurveCal12.s0 hCal14, trivial⟩
  obtain ⟨cs15, st15, hT15, hB15, hL15, hPc15, hR15, hM15⟩ :=
    run_mc_exact env tr_m64_u4 hcU4 hPc14 hAg14 hM14 0x60013f84#32 m14 rfl
  have hEq15 := Option.some.inj hT15
  obtain ⟨st16, hS16, hL16, hPc16, hR16, hD16⟩ := boot0Step_bltu env hPc15 hBr3f84 (by decide)
  have hBr16 : (st15.mach.data.regs.get .a5).ult (st15.mach.data.regs.get .a3) = true := by
    rw [evAg hR15 .a5 (v := dstBase + 4#32) (by rw [← hEq15]; try rfl),
        evAg hR15 .a3 (v := st14.mach.data.regs.get .a3) (by rw [← hEq15]; try rfl), hA3_14,
        BitVec.ult, BitVec.toNat_add, BitVec.toNat_add,
        show (4#32 : BitVec 32).toNat = 4 from rfl, show (64#32 : BitVec 32).toNat = 64 from rfl,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    exact decide_eq_true (by omega)
  simp only [hBr16, ↓reduceIte] at hPc16
  obtain ⟨cs17, st17, hT17, hB17, hL17, hPc17, hR17, hM17⟩ :=
    run_mc_exact env tr_m64_lpre hcLpre hPc16 (by rw [hR16]; exact hR15)
      (by rw [hD16]; exact hM15) 0x60013f2e#32 m14 (by rw [← hEq15]; try rfl)
  rw [← hEq15] at hT17; have hEq17 := Option.some.inj hT17
  refine ⟨_, st17,
    ((((((((((((((hB1.trans (boot0Steps_one hS2)).trans hB3).trans (boot0Steps_one hS4)).trans
      hB5).trans (boot0Steps_one hS6)).trans hB7).trans (boot0Steps_one hS8)).trans
      hB9).trans (boot0Steps_one hS10)).trans hB11).trans (boot0Steps_one hS12)).trans
      hB13).trans (boot0Steps_one hS14)).trans hB15).trans ((boot0Steps_one hS16).trans hB17),
    by rw [hL17, hL16, hL15, hL14, hL13, hL12, hL11, hL10, hL9, hL8,
           hL7, hL6, hL5, hL4, hL3, hL2, hL1],
    hPc17,
    (evAg hR17 .ra (by rw [← hEq17]; try rfl)).trans hRa14,
    (evAg hR17 .sp (v := (spBase + 8#32) + (-8#32)) (by rw [← hEq17]; try rfl)).trans
      (by rw [BitVec.add_assoc]; simp),
    evAg hR17 .a2 (by rw [← hEq17]; try rfl),
    (evAg hR17 .a3 (by rw [← hEq17]; try rfl)).trans hA3_14,
    (evAg hR17 .a4 (by rw [← hEq17]; try rfl)).trans hA4_14,
    evAg hR17 .a6 (by rw [← hEq17]; try rfl),
    (evAg hR17 .a7 (by rw [← hEq17]; try rfl)).trans hA7_14,
    evAg hR17 .t3 (by rw [← hEq17]; try rfl),
    evAg hR17 .t4 (by rw [← hEq17]; try rfl),
    (evAg hR17 .t5 (v := (srcBase + 1#32) - 1#32) (by rw [← hEq17]; try rfl)).trans
      (by rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]; simp),
    evAg hR17 .t6 (by rw [← hEq17]; try rfl),
    (c12Ag hR17 (c := { cal12OfRf st14.mach.data.regs with s0 := srcBase + 1#32 })
      (by rw [← hEq17]; try rfl)).trans (by rw [hCal14]),
    sep_ac (by dsimp only [fr6, pSp12', pSpB8, pSrcB0]; ac_rfl) (cryptoMemV2_mk1_unmatch hM17).2⟩

/-- **100% ZERO-ASSUMPTION Unaligned `memcpy(dstBase, srcBase + 1, 64)` (`0x6001_3df4`) Directly
on `bao1x-boot0.img`:**
Copies bytes `1..65` of a 4-byte-aligned 68-byte buffer `srcB` at `srcBase` into a 4-byte-aligned
64-byte buffer at `dstBase` with ZERO MMIO events, restoring `sp` and ALL 12 `rvCalleeSaved`
registers and returning cleanly to `ra`. -/
public theorem bao1xBoot0_memcpy_unaligned_64_from1 (env : MmioEnv 32)
    (st : MmioState 32) (frame : Mem 32 → Prop)
    (spBase dstBase srcBase ra : BitVec 32) (stackW : Nat → BitVec 32)
    (dstInitB srcB : Nat → UInt8)
    (hPc : st.mach.pc = pc64 PC_MEMCPY)
    (hSp : st.mach.data.regs.get .sp = spBase + 16#32)
    (hA0 : st.mach.data.regs.get .a0 = dstBase)
    (hA1 : st.mach.data.regs.get .a1 = srcBase + 1#32) (hA2 : st.mach.data.regs.get .a2 = 64#32)
    (hRa : st.mach.data.regs.get .ra = ra) (hRaAl : ra.toNat % 2 = 0)
    (hSpAl : spBase.toNat % 4 = 0) (hSpWrap : spBase.toNat + 16 < 2 ^ 32)
    (hDstAl : dstBase.toNat % 4 = 0) (hDstWrap : dstBase.toNat + 64 < 2 ^ 32)
    (hSrcAl : srcBase.toNat % 4 = 0) (hSrcWrap : srcBase.toNat + 68 < 2 ^ 32)
    (hMem : st.mach.data.dmem =⋆
      (CryptoRegionV2.word spBase 4 stackW).asSep ⋆
      (CryptoRegionV2.byte dstBase 64 dstInitB).asSep ⋆
      (CryptoRegionV2.byte srcBase 68 srcB).asSep ⋆ frame) :
    ∃ (k : Nat) (st' : MmioState 32) (stackW' : Nat → BitVec 32),
      Boot0Steps env k st st' ∧ st'.mmioLog = st.mmioLog ∧ st'.mach.pc = pc64 ra ∧
      st'.mach.data.regs.get .sp = spBase + 16#32 ∧
      (∀ r ∈ rvCalleeSaved, st'.mach.data.regs.get r = st.mach.data.regs.get r) ∧
      (st'.mach.data.dmem =⋆
        (CryptoRegionV2.word spBase 4 stackW').asSep ⋆
        (CryptoRegionV2.byte dstBase 64 (fun j => srcB (j + 1))).asSep ⋆
        (CryptoRegionV2.byte srcBase 68 srcB).asSep ⋆ frame) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hcLpost, hcF1, hcF2, hcJepi,
    _, _, _, _, _, _, hBr3f98, hBr3fbe, hBr3ffe, hRet3ef2⟩ := chk_m64_all
  let rf0 := st.mach.data.regs
  let dstInit := leBytesToWord dstInitB
  let srcW := leBytesToWord srcB
  let outW := leBytesToWord (fun j => srcB (j + 1))
  have hDstSp : (CryptoRegionV2.byte dstBase 64 dstInitB).asSep =
      (CryptoRegionV2.word dstBase 15 dstInit).asSep ⋆
      (CryptoRegionV2.word (dstBase + 60#32) 1 (fun i => dstInit (15 + i))).asSep := by
    rw [← wordRegionV2_leBytesToWord_eq_byte dstBase 16 dstInitB,
        wordRegionV2_split_at dstBase 15 1 dstInit (by decide),
        show BitVec.ofNat 32 (4 * 15) = 60#32 from rfl]
  have hSrcSp : (CryptoRegionV2.byte srcBase 68 srcB).asSep =
      (CryptoRegionV2.byte srcBase 4 (wordBytes srcW)).asSep ⋆
      (CryptoRegionV2.word (srcBase + 4#32) 15 (fun i => srcW (i + 1))).asSep ⋆
      (CryptoRegionV2.byte (srcBase + 64#32) 4 (wordBytes (fun i => srcW (16 + i)))).asSep := by
    rw [← wordRegionV2_leBytesToWord_eq_byte srcBase 17 srcB,
        wordRegionV2_split_at srcBase 1 16 srcW (by decide),
        wordRegionV2_split_at (srcBase + BitVec.ofNat 32 (4 * 1)) 15 1
          (fun i => srcW (1 + i)) (by decide),
        show BitVec.ofNat 32 (4 * 1) = 4#32 from rfl,
        show srcBase + 4#32 + BitVec.ofNat 32 (4 * 15) = srcBase + 64#32 by
          rw [BitVec.add_assoc]; rfl,
        wordRegionV2_eq_byteRegionV2 srcBase 1 srcW,
        wordRegionV2_eq_byteRegionV2 (srcBase + 64#32) 1 _,
        show (fun i => srcW (1 + i)) = fun i => srcW (i + 1) from
          funext fun i => by congr 1; omega,
        show (fun i => srcW (1 + (15 + i))) = fun i => srcW (16 + i) from
          funext fun i => by congr 1; omega]
    ac_rfl
  let pSpB8 := (CryptoRegionV2.byte spBase 8 (wordBytes stackW)).asSep
  let pSp12' := (CryptoRegionV2.word (spBase + 12#32) 1
    (fun j => if j == 0 then rf0.get .s0 else stackW (3 + j))).asSep
  let pDst15 := (CryptoRegionV2.word dstBase 15 dstInit).asSep
  let pDst15' := (CryptoRegionV2.word (dstBase + 60#32) 1 (fun i => dstInit (15 + i))).asSep
  let pSrc0 := (CryptoRegionV2.byte srcBase 4 (wordBytes srcW)).asSep
  let pSrcMid := (CryptoRegionV2.word (srcBase + 4#32) 15 (fun i => srcW (i + 1))).asSep
  let pSrc16 := (CryptoRegionV2.byte (srcBase + 64#32) 4
    (wordBytes (fun i => srcW (16 + i)))).asSep
  let frMain := pDst15 ⋆ pDst15' ⋆ pSrcMid ⋆ pSrc16 ⋆ frame
  have hMemPre : st.mach.data.dmem =⋆
      (CryptoRegionV2.word (spBase + 12#32) 1 (fun i => stackW (3 + i))).asSep ⋆
      (CryptoRegionV2.word (spBase + 8#32) 1 (fun i => stackW (2 + i))).asSep ⋆
      pSpB8 ⋆ pSrc0 ⋆ frMain := by
    rw [sp4_split', hDstSp, hSrcSp] at hMem
    exact sep_ac
      (by dsimp only [frMain, pSpB8, pDst15, pDst15', pSrc0, pSrcMid, pSrc16]; ac_rfl) hMem
  obtain ⟨kPre, stL, hBPre, hLPre, hPcL, hRaL, hSpL, hA2L, hA3L, hA4L, hA6L, hA7L,
    hT3L, hT4L, hT5L, hT6L, hCalL, hDL⟩ :=
    mc_from1_pre env st frMain spBase dstBase srcBase ra stackW srcW hPc hSp hA0 hA1 hA2 hRa
      hSpAl hSpWrap hDstAl hDstWrap hSrcAl hSrcWrap hMemPre
  let bsSp8 : Nat → UInt8 := fun j =>
    match j with | 0 => 0 | 1 => wordBytes srcW 1 | 2 => wordBytes srcW 2 | _ => wordBytes srcW 3
  let pSp8' := (CryptoRegionV2.word (spBase + 8#32) 1 (fun _ => bytesWord bsSp8 0)).asSep
  let frLoop := pSp8' ⋆ pSp12' ⋆ pSpB8 ⋆ pSrc0 ⋆ pDst15' ⋆ pSrc16 ⋆ frame
  have hDL' : stL.mach.data.dmem =⋆ pDst15 ⋆ pSrcMid ⋆ frLoop := by
    change stL.mach.data.dmem =⋆ pSp8' ⋆ pSp12' ⋆ pSpB8 ⋆ pSrc0 ⋆ frMain at hDL
    exact sep_ac (by dsimp only [frMain, frLoop]; ac_rfl) hDL
  obtain ⟨kLoop, st18, hBLoop, hLLoop, hPc18, hRa18, hSp18, _, hA2_18, hA3_18, hA4_18, hA6_18,
    hA7_18, hCal18, hT0_18, hT1_18, hT2_18, hD18⟩ :=
    mc_unaligned_loop env frLoop dstBase srcBase 15 8 24 (by decide) (Or.inl ⟨rfl, rfl⟩)
      dstInit srcW (bytesWord bsSp8 0) hDstAl (by omega) hSrcAl (by omega) stL hPcL
      hT6L hT5L hT4L hA6L hT3L hA3L hDL'
  let loopW : Nat → BitVec 32 := fun i =>
    (if i = 0 then bytesWord bsSp8 0 else srcW i).ushiftRight 8 ||| (srcW (i + 1) <<< 24)
  have hLoopEq : ∀ i < 15, loopW i = outW i := fun i _ => by
    dsimp only [loopW]
    by_cases h0 : i = 0
    · subst h0; simp only [↓reduceIte]
      rw [show (bytesWord bsSp8 0).ushiftRight 8 = (srcW 0).ushiftRight 8 from
        bytesWord_0_b1_b2_b3_shr8 srcW]
      exact leBytesToWord_shift1 srcB 0
    · simp only [h0, ↓reduceIte]; exact leBytesToWord_shift1 srcB i
  -- Post-loop: final word 15 + BLTU(dst+64, dst+64) not taken + JAL epilogue + ret
  let pDstOut15 := (CryptoRegionV2.word dstBase 15 outW).asSep
  let m18 : CryptoMemV2 :=
    ⟨.byte spBase 8 (wordBytes stackW),
     .byte (srcBase + 64#32) 4 (wordBytes (fun i => srcW (16 + i))),
     .word (dstBase + 60#32) 1 (fun i => dstInit (15 + i)), .empty, .empty, .empty⟩
  let fr18 := pDstOut15 ⋆ pSrcMid ⋆ pSp8' ⋆ pSp12' ⋆ pSrc0 ⋆ frame
  have hVDst15 : (CryptoRegionV2.word (dstBase + 60#32) 1 (fun i => dstInit (15 + i))).Valid :=
    word1_valid_add 60 _ hDstAl (by decide) (by omega)
  have hVSrc16 : (CryptoRegionV2.byte (srcBase + 64#32) 4
      (wordBytes (fun i => srcW (16 + i)))).Valid := byte4_valid_add 64 _ (by omega)
  have hVSpB8 : (CryptoRegionV2.byte spBase 8 (wordBytes stackW)).Valid := by
    dsimp only [CryptoRegionV2.Valid]; omega
  have hM18 : m18.Matches fr18 st18.mach.data.dmem := by
    rw [wordRegionV2_congr dstBase 15 loopW outW hLoopEq] at hD18
    change st18.mach.data.dmem =⋆ pDstOut15 ⋆ pSrcMid ⋆ frLoop at hD18
    exact cryptoMemV2_mk3_matches hVSpB8 hVSrc16 hVDst15
      (sep_ac (by change pDstOut15 ⋆ pSrcMid ⋆ frLoop = pSpB8 ⋆ pSrc16 ⋆ pDst15' ⋆ fr18
                  dsimp only [frLoop, fr18]; ac_rfl) hD18)
  have hCal18Eq := hCal18.trans hCalL
  let r18 := mkCryptoRegsV2 st18.mach.data.regs
    [(.sp, .ptr 0 spBase 0#32), (.a2, .val 1#32), (.s0, .val (srcBase + 1#32)),
     (.t0, .val (srcW 15)), (.t1, .ptr 2 (dstBase + 60#32) 0#32),
     (.t2, .ptr 1 (srcBase + 64#32) (-4#32)), (.a3, .val (dstBase + 64#32)),
     (.a4, .val 64#32), (.a6, .val 8#32), (.a7, .val 64#32)]
  have hAg18 : r18.agrees m18 st18.mach.data.regs := by
    apply mkCryptoRegsV2_agrees; intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by simp, (hSp18.trans hSpL).trans (BitVec.add_zero spBase).symm, rfl⟩
    · exact ⟨by simp, hA2_18.trans hA2L, trivial⟩
    · exact ⟨by simp, congrArg CurveCal12.s0 hCal18Eq, trivial⟩
    · exact ⟨by simp, hT0_18, trivial⟩
    · exact ⟨by simp, hT1_18.trans (BitVec.add_zero _).symm, rfl⟩
    · exact ⟨by simp, hT2_18.trans (by dsimp only [RVal.eval]; rw [BitVec.add_assoc]; rfl), rfl⟩
    · exact ⟨by simp, hA3_18.trans hA3L, trivial⟩
    · exact ⟨by simp, hA4_18.trans hA4L, trivial⟩
    · exact ⟨by simp, hA6_18.trans hA6L, trivial⟩
    · exact ⟨by simp, hA7_18.trans hA7L, trivial⟩
  let spB8_19 : Nat → UInt8 := fun j =>
    if j == 2 then 0 else if j == 4 then 0 else wordBytes stackW j
  let m19 : CryptoMemV2 :=
    ⟨.byte spBase 8 spB8_19, .byte (srcBase + 64#32) 4 (wordBytes (fun i => srcW (16 + i))),
     .word (dstBase + 60#32) 1 (fun i => dstInit (15 + i)), .empty, .empty, .empty⟩
  obtain ⟨cs19, st19, hT19, hB19, hL19, hPc19, hR19, hM19⟩ :=
    run_mc_exact env tr_m64_lpost hcLpost hPc18 hAg18 hM18 0x60013f98#32 m19 rfl
  have hEq19 := Option.some.inj hT19
  obtain ⟨st20, hS20, hL20, hPc20, hR20, hD20⟩ := boot0Step_bne env hPc19 hBr3f98 (by decide)
  have hBr20 : (st19.mach.data.regs.get .a2 == st19.mach.data.regs.get .a5) = true := by
    rw [evAg hR19 .a2 (by rw [← hEq19]; try rfl), evAg hR19 .a5 (by rw [← hEq19]; try rfl)]; rfl
  simp only [bne, hBr20, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hPc20
  obtain ⟨cs21, st21, hT21, hB21, hL21, hPc21, hR21, hM21⟩ :=
    run_mc_exact env tr_m64_f1 hcF1 hPc20 (by rw [hR20]; exact hR19)
      (by rw [hD20]; exact hM19) 0x60013fbe#32 m19 (by rw [← hEq19]; try rfl)
  rw [← hEq19] at hT21; have hEq21 := Option.some.inj hT21
  obtain ⟨st22, hS22, hL22, hPc22, hR22, hD22⟩ := boot0Step_bne env hPc21 hBr3fbe (by decide)
  have hBr22 : (st21.mach.data.regs.get .a1 == st21.mach.data.regs.get .x0) = false := by
    rw [evAg hR21 .a1 (v := (srcBase + 1#32) &&& 1#32) (by rw [← hEq21]; try rfl),
        evAg hR21 .x0 (by rw [← hEq21]; try rfl), aligned4_add_odd_and1 hSrcAl (by decide)]; rfl
  simp only [bne, hBr22, Bool.not_false, ↓reduceIte] at hPc22
  let spB8F : Nat → UInt8 := fun j =>
    if j == 4 then wordBytes (fun i => srcW (16 + i)) 0 else spB8_19 j
  let w15Raw : BitVec 32 :=
    (srcW 15).ushiftRight 8 ||| ((0#32 ||| (((0 : UInt8).toBitVec.zeroExtend 32 <<< 16) |||
      (wordBytes (fun i => srcW (16 + i)) 0).toBitVec.zeroExtend 32)) <<< 24)
  have hW15Eq : w15Raw = outW 15 := by
    have hB0 :
        (wordBytes (fun i => srcW (16 + i)) 0).toBitVec.zeroExtend 32 = srcW 16 &&& 0xff#32 :=
      (wordBytes_shr_and (fun i => srcW (16 + i)) 0).1
    dsimp only [w15Raw, outW]
    rw [hB0, show ((0 : UInt8).toBitVec.zeroExtend 32 <<< 16) = 0#32 from rfl,
        BitVec.zero_or, BitVec.zero_or, bv32_and_ff_shl24]
    exact leBytesToWord_shift1 srcB 15
  let m23 : CryptoMemV2 :=
    ⟨.byte spBase 8 spB8F, .byte (srcBase + 64#32) 4 (wordBytes (fun i => srcW (16 + i))),
     .word (dstBase + 60#32) 1 (fun j => if j == 0 then w15Raw else dstInit (15 + j)),
     .empty, .empty, .empty⟩
  obtain ⟨cs23, st23, hT23, hB23, hL23, hPc23, hR23, hM23⟩ :=
    run_mc_exact env tr_m64_f2 hcF2 hPc22 (by rw [hR22]; exact hR21) (by rw [hD22]; exact hM21)
      0x60013ffe#32 m23 (by
        have hU := u8_zext_trunc_id' (wordBytes (fun i => srcW (16 + i)) 0)
        rw [← hEq21]; dsimp only [tr_m64_f2, m23, m19, spB8F, spB8_19, w15Raw]; rw [← hU]; rfl)
  rw [← hEq21] at hT23; have hEq23 := Option.some.inj hT23
  obtain ⟨st24, hS24, hL24, hPc24, hR24, hD24⟩ := boot0Step_bltu env hPc23 hBr3ffe (by decide)
  have hBr24 : (st23.mach.data.regs.get .a3).ult (st23.mach.data.regs.get .a4) = false := by
    rw [evAg hR23 .a3 (v := dstBase + 64#32) (by rw [← hEq23]; try rfl),
        evAg hR23 .a4 (v := (dstBase + 64#32) + (64#32 &&& 3#32)) (by rw [← hEq23]; try rfl),
        show (64#32 &&& 3#32 : BitVec 32) = 0#32 from rfl, BitVec.add_zero]
    simp [BitVec.ult]
  simp only [hBr24, Bool.false_eq_true, ↓reduceIte] at hPc24
  -- Epilogue + ret
  have hVSp12 : (CryptoRegionV2.word (spBase + 12#32) 1
      (fun j => if j == 0 then rf0.get .s0 else stackW (3 + j))).Valid :=
    word1_valid_add 12 _ hSpAl (by decide) (by omega)
  let m24 : CryptoMemV2 :=
    ⟨.word (spBase + 12#32) 1 (fun j => if j == 0 then rf0.get .s0 else stackW (3 + j)),
     .empty, .empty, .empty, .empty, .empty⟩
  let pDstOut15' := (CryptoRegionV2.word (dstBase + 60#32) 1 (fun _ => outW 15)).asSep
  let pSpB8F := (CryptoRegionV2.byte spBase 8 spB8F).asSep
  let fr24 := pSpB8F ⋆ pSp8' ⋆ pDstOut15 ⋆ pDstOut15' ⋆ pSrc0 ⋆ pSrcMid ⋆ pSrc16 ⋆ frame
  have hM24 : m24.Matches fr24 st24.mach.data.dmem := by
    rw [hD24]; have hSep := (cryptoMemV2_mk3_unmatch hM23).2.2.2
    rw [wordRegionV2_congr (dstBase + 60#32) 1 _ (fun _ => outW 15)
        (fun j hj => by have h0 : j = 0 := (by omega); subst h0; exact hW15Eq)] at hSep
    exact cryptoMemV2_mk1_matches hVSp12
      (sep_ac (by change pSpB8F ⋆ pSrc16 ⋆ pDstOut15' ⋆ fr18 = pSp12' ⋆ fr24
                  dsimp only [fr18, fr24]; ac_rfl) hSep)
  let r24 := mkCryptoRegsV2 st24.mach.data.regs [(.sp, .ptr 0 (spBase + 12#32) (-12#32))]
  have hAg24 : r24.agrees m24 st24.mach.data.regs := by
    apply mkCryptoRegsV2_agrees; intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp
    exact ⟨by simp, by
      rw [hR24]
      exact (evAg hR23 .sp (v := spBase + 0#32) (by rw [← hEq23]; try rfl)).trans
        (by dsimp only [RVal.eval]; rw [BitVec.add_zero, BitVec.add_assoc]; simp), rfl⟩
  obtain ⟨cs25, st25, hT25, hB25, hL25, hPc25, hR25, hM25⟩ :=
    run_mc_exact env tr_m64_jepi hcJepi hPc24 hAg24 hM24 0x60013ef2#32 m24 rfl
  have hEq25 := Option.some.inj hT25
  have hRa25 : st25.mach.data.regs.get .ra = ra :=
    (evAg hR25 .ra (by rw [← hEq25]; try rfl)).trans
      (by rw [hR24]; exact (evAg hR23 .ra (by rw [← hEq23]; try rfl)).trans (hRa18.trans hRaL))
  obtain ⟨st26, hRet, hLRet, hPc26, hR26, hD26⟩ := boot0Step_ret env hPc25 hRa25 hRaAl hRet3ef2
  obtain ⟨stackW', hSpMerge⟩ := sp4_merge' spBase spB8F (bytesWord bsSp8 0) (rf0.get .s0)
  have hDstMerge : pDstOut15 ⋆ pDstOut15' =
      (CryptoRegionV2.byte dstBase 64 (fun j => srcB (j + 1))).asSep := by
    rw [← wordRegionV2_leBytesToWord_eq_byte dstBase 16 (fun j => srcB (j + 1)),
        wordRegionV2_split_at dstBase 15 1 outW (by decide),
        show BitVec.ofNat 32 (4 * 15) = 60#32 from rfl,
        wordRegionV2_congr (dstBase + 60#32) 1 (fun i => outW (15 + i)) (fun _ => outW 15)
          (fun j hj => by have h0 : j = 0 := (by omega); subst h0; rfl)]
  have hCal25 : cal12OfRf st25.mach.data.regs = cal12OfRf rf0 := by
    have h1 := c12Ag hR25 (by rw [← hEq25]; try rfl)
    have h2 : cal12OfRf st24.mach.data.regs = { cal12OfRf rf0 with s0 := srcBase + 1#32 } := by
      rw [hR24, c12Ag hR23 (c := { cal12OfRf st18.mach.data.regs with s0 := srcBase + 1#32 })
        (by rw [← hEq23]; try rfl), hCal18Eq]
    have h3 : { cal12OfRf st24.mach.data.regs with s0 := rf0.get .s0 } = cal12OfRf rf0 := by
      rw [h2]; cases rf0; rfl
    exact h1.trans h3
  refine ⟨_, st26, stackW',
    (((((((hBPre.trans hBLoop).trans hB19).trans (boot0Steps_one hS20)).trans hB21).trans
      (boot0Steps_one hS22)).trans hB23).trans (boot0Steps_one hS24)).trans
      (hB25.trans (boot0Steps_one hRet)),
    by rw [hLRet, hL25, hL24, hL23, hL22, hL21, hL20, hL19, hLLoop, hLPre],
    hPc26,
    by rw [hR26, evAg hR25 .sp (v := (spBase + 12#32) + ((-12#32) + 16#32))
        (by rw [← hEq25]; try rfl), BitVec.add_assoc]; rfl,
    fun r hr => by
      rw [hR26]
      have hC := curveCalleeRegs_of_cal12_eq hCal25
      apply hC r
      simp only [rvCalleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [curveCalleeRegs],
    ?_⟩
  rw [hD26]
  have hm := (cryptoMemV2_mk1_unmatch hM25).2
  have hSp12Eq : pSp12' = (CryptoRegionV2.word (spBase + 12#32) 1 (fun _ => rf0.get .s0)).asSep :=
    wordRegionV2_congr _ 1 _ _ (fun j hj => by have h0 : j = 0 := (by omega); subst h0; rfl)
  rw [← hSpMerge, ← hDstMerge, hSrcSp]
  change st25.mach.data.dmem =⋆ pSp12' ⋆ fr24 at hm
  rw [hSp12Eq] at hm
  exact sep_ac (by dsimp only [fr24, pSpB8F, pSp8', pSrc0, pSrcMid, pSrc16]; ac_rfl) hm

/--
info: 'LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.bao1xBoot0_memcpy_unaligned_64_from1'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms bao1xBoot0_memcpy_unaligned_64_from1

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0
