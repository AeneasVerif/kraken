/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0Ed25519UnalignedMemcpyBase

/-!
# Bao1x Boot0 Unaligned 40-Byte `memcpy` Pair (`0x6001_3df4`)

End-to-end zero-assumption proofs of `bao1xBoot0_memcpy_unaligned_40_to3` and
`bao1xBoot0_memcpy_unaligned_40_from3` over `Boot0Steps` on `bao1x-boot0.img`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0

open Kraken.RISCV

private abbrev McTrace := List (BitVec 32 × Nat × Operation)
private noncomputable def tr_mc_entry : McTrace := [
  (0x60013df4#32, 4, .AUIPC .t1 (.int64 0x0)), (0x60013df8#32, 4, .JALR .x0 .t1 (.int64 116))]
private noncomputable def tr_mc_pro : McTrace := [
  (0x60013e68#32, 2, .ADDI .sp .sp (.int64 (-16))), (0x60013e6a#32, 2, .SW .s0 ⟨.sp, (.int64 12)⟩),
  (0x60013e6c#32, 2, .ADDI .a3 .x0 (.int64 16))]
private noncomputable def tr_mc_al : McTrace := [
  (0x60013e72#32, 4, .SUB .a3 .x0 .a0), (0x60013e76#32, 4, .ANDI .a6 .a3 (.int64 3)),
  (0x60013e7a#32, 4, .ADD .t6 .a0 .a6)]
private noncomputable def tr_mc_h1 : McTrace := [
  (0x60013e82#32, 2, .ADD .a4 .x0 .a6), (0x60013e84#32, 2, .ADD .a3 .x0 .a0),
  (0x60013e86#32, 2, .ADD .a5 .x0 .a1), (0x60013e88#32, 4, .LBU .a7 ⟨.a5, (.int64 0)⟩),
  (0x60013e8c#32, 2, .ADDI .a4 .a4 (.int64 (-1))), (0x60013e8e#32, 4, .SB .a7 ⟨.a3, (.int64 0)⟩),
  (0x60013e92#32, 2, .ADDI .a3 .a3 (.int64 1)), (0x60013e94#32, 2, .ADDI .a5 .a5 (.int64 1))]
private noncomputable def tr_mc_mid : McTrace := [
  (0x60013e98#32, 4, .ADD .s0 .a1 .a6), (0x60013e9c#32, 4, .SUB .a7 .a2 .a6),
  (0x60013ea0#32, 4, .ANDI .a4 .a7 (.int64 (-4))), (0x60013ea4#32, 4, .ANDI .a2 .s0 (.int64 3)),
  (0x60013ea8#32, 4, .ADD .a3 .t6 .a4)]
private noncomputable def tr_mc_u01 : McTrace := [
  (0x60013ef4#32, 2, .ADDI .a6 .x0 (.int64 0)), (0x60013ef6#32, 2, .ADDI .a5 .x0 (.int64 4)),
  (0x60013ef8#32, 2, .SW .x0 ⟨.sp, (.int64 8)⟩), (0x60013efa#32, 4, .SUB .t2 .a5 .a2),
  (0x60013efe#32, 4, .ADDI .t0 .sp (.int64 8)), (0x60013f02#32, 4, .ANDI .t1 .t2 (.int64 1)),
  (0x60013f06#32, 4, .OR .t0 .t0 .a2)]
private noncomputable def tr_mc_u2 : McTrace := [
  (0x60013f58#32, 4, .LBU .a5 ⟨.s0, (.int64 0)⟩), (0x60013f5c#32, 4, .SB .a5 ⟨.t0, (.int64 0)⟩),
  (0x60013f60#32, 2, .ADDI .a6 .x0 (.int64 1)), (0x60013f62#32, 4, .ANDI .a5 .t2 (.int64 2))]
private noncomputable def tr_mc_u3a : McTrace := [(0x60013f68#32, 4, .ADD .a5 .s0 .a6)]
private noncomputable def tr_mc_u3b : McTrace := [(0x60013f70#32, 2, .ADD .a6 .a6 .t0)]
private noncomputable def tr_mc_u4_to3 : McTrace := [
  (0x60013f76#32, 2, .LW .t4 ⟨.sp, (.int64 8)⟩), (0x60013f78#32, 4, .SLLI .a6 .a2 3),
  (0x60013f7c#32, 4, .ADDI .a5 .t6 (.int64 4)), (0x60013f80#32, 4, .SUB .t5 .s0 .a2)]
private noncomputable def tr_mc_u4_from3 : McTrace := [
  (0x60013f14#32, 2, .LW .t4 ⟨.sp, (.int64 8)⟩), (0x60013f16#32, 4, .SLLI .a6 .a2 3),
  (0x60013f1a#32, 4, .ADDI .a5 .t6 (.int64 4)), (0x60013f1e#32, 4, .SUB .t5 .s0 .a2)]
private noncomputable def tr_mc_lpre : McTrace := [
  (0x60013f26#32, 4, .SUB .a5 .x0 .a6), (0x60013f2a#32, 4, .ANDI .t3 .a5 (.int64 24))]
private noncomputable def tr_mc_lpost_f0 : McTrace := [
  (0x60013f56#32, 2, .JAL .x0 (.int64 56)), (0x60013f8e#32, 4, .SB .x0 ⟨.sp, (.int64 4)⟩),
  (0x60013f92#32, 2, .ADDI .a5 .x0 (.int64 1)), (0x60013f94#32, 4, .SB .x0 ⟨.sp, (.int64 2)⟩)]
private noncomputable def tr_mc_f1_to3 : McTrace := [
  (0x60013f9c#32, 2, .ADDI .a5 .x0 (.int64 0)), (0x60013f9e#32, 2, .ADDI .t3 .x0 (.int64 0)),
  (0x60013fa0#32, 2, .ADDI .t4 .x0 (.int64 0)), (0x60013fa2#32, 2, .ADDI .a2 .sp (.int64 4)),
  (0x60013fa4#32, 2, .JAL .x0 (.int64 22)), (0x60013fba#32, 4, .ANDI .a1 .s0 (.int64 1))]
private noncomputable def tr_mc_f1_from3 : McTrace := [
  (0x60013fa6#32, 4, .LBU .a5 ⟨.t2, (.int64 4)⟩), (0x60013faa#32, 4, .LBU .t3 ⟨.t2, (.int64 5)⟩),
  (0x60013fae#32, 2, .ADDI .t4 .x0 (.int64 2)), (0x60013fb0#32, 4, .SB .a5 ⟨.sp, (.int64 4)⟩),
  (0x60013fb4#32, 2, .SLLI .t3 .t3 8), (0x60013fb6#32, 4, .ADDI .a2 .sp (.int64 2)),
  (0x60013fba#32, 4, .ANDI .a1 .s0 (.int64 1))]
private noncomputable def tr_mc_f2 : McTrace := [
  (0x60013fc4#32, 2, .ADD .t2 .t2 .t4), (0x60013fc6#32, 4, .LBU .a1 ⟨.t2, (.int64 4)⟩),
  (0x60013fca#32, 4, .SB .a1 ⟨.a2, (.int64 0)⟩), (0x60013fce#32, 4, .LBU .a2 ⟨.sp, (.int64 2)⟩),
  (0x60013fd2#32, 4, .LBU .a5 ⟨.sp, (.int64 4)⟩), (0x60013fd6#32, 2, .SLLI .a2 .a2 16),
  (0x60013fd8#32, 2, .OR .a2 .a2 .a5), (0x60013fda#32, 4, .SRL .a1 .t0 .a6),
  (0x60013fde#32, 4, .SUB .a5 .x0 .a6), (0x60013fe2#32, 4, .OR .a2 .t3 .a2),
  (0x60013fe6#32, 2, .ANDI .a5 .a5 (.int64 24)), (0x60013fe8#32, 4, .SLL .a2 .a2 .a5),
  (0x60013fec#32, 2, .OR .a1 .a1 .a2), (0x60013fee#32, 4, .SW .a1 ⟨.t1, (.int64 0)⟩),
  (0x60013ff2#32, 4, .ADD .a1 .s0 .a4), (0x60013ff6#32, 4, .ANDI .a2 .a7 (.int64 3)),
  (0x60013ffa#32, 4, .ADD .a4 .a3 .a2)]
private noncomputable def tr_mc_tbody : McTrace := [
  (0x60013ede#32, 4, .LBU .a4 ⟨.a1, (.int64 0)⟩), (0x60013ee2#32, 2, .ADDI .a2 .a2 (.int64 (-1))),
  (0x60013ee4#32, 4, .SB .a4 ⟨.a3, (.int64 0)⟩), (0x60013ee8#32, 2, .ADDI .a3 .a3 (.int64 1)),
  (0x60013eea#32, 2, .ADDI .a1 .a1 (.int64 1))]
private noncomputable def tr_mc_jmp_epi : McTrace := [
  (0x60014002#32, 2, .JAL .x0 (.int64 (-276))), (0x60013eee#32, 2, .LW .s0 ⟨.sp, (.int64 12)⟩),
  (0x60013ef0#32, 2, .ADDI .sp .sp (.int64 16))]
private noncomputable def tr_mc_epi : McTrace := [
  (0x60013eee#32, 2, .LW .s0 ⟨.sp, (.int64 12)⟩), (0x60013ef0#32, 2, .ADDI .sp .sp (.int64 16))]

private theorem chk_mc_entry : boot0CheckTrace tr_mc_entry := by decide
private theorem chk_mc_pro : boot0CheckTrace tr_mc_pro := by decide
private theorem chk_mc_al : boot0CheckTrace tr_mc_al := by decide
private theorem chk_mc_h1 : boot0CheckTrace tr_mc_h1 := by decide
private theorem chk_mc_mid : boot0CheckTrace tr_mc_mid := by decide
private theorem chk_mc_u01 : boot0CheckTrace tr_mc_u01 := by decide
private theorem chk_mc_u2 : boot0CheckTrace tr_mc_u2 := by decide
private theorem chk_mc_u3a : boot0CheckTrace tr_mc_u3a := by decide
private theorem chk_mc_u3b : boot0CheckTrace tr_mc_u3b := by decide
private theorem chk_mc_u4_to3 : boot0CheckTrace tr_mc_u4_to3 := by decide
private theorem chk_mc_u4_from3 : boot0CheckTrace tr_mc_u4_from3 := by decide
private theorem chk_mc_lpre : boot0CheckTrace tr_mc_lpre := by decide
private theorem chk_mc_lpost_f0 : boot0CheckTrace tr_mc_lpost_f0 := by decide
private theorem chk_mc_f1_to3 : boot0CheckTrace tr_mc_f1_to3 := by decide
private theorem chk_mc_f1_from3 : boot0CheckTrace tr_mc_f1_from3 := by decide
private theorem chk_mc_f2 : boot0CheckTrace tr_mc_f2 := by decide
private theorem chk_mc_tbody : boot0CheckTrace tr_mc_tbody := by decide
private theorem chk_mc_jmp_epi : boot0CheckTrace tr_mc_jmp_epi := by decide
private theorem chk_mc_epi : boot0CheckTrace tr_mc_epi := by decide

private theorem dec_br_3e6e :
    boot0FetchDecode 0x60013e6e#32 = some (4, ⟨.BLTU .a2 .a3 (.int64 102)⟩) := by decide
private theorem dec_br_3e7e :
    boot0FetchDecode 0x60013e7e#32 = some (4, ⟨.BGEU .a0 .t6 (.int64 26)⟩) := by decide
private theorem dec_br_3e96 :
    boot0FetchDecode 0x60013e96#32 = some (2, ⟨.BNE .a4 .x0 (.int64 (-14))⟩) := by decide
private theorem dec_br_3eac :
    boot0FetchDecode 0x60013eac#32 = some (2, ⟨.BNE .a2 .x0 (.int64 72)⟩) := by decide
private theorem dec_br_3f0a :
    boot0FetchDecode 0x60013f0a#32 = some (4, ⟨.BNE .t1 .x0 (.int64 78)⟩) := by decide
private theorem dec_br_3f66 :
    boot0FetchDecode 0x60013f66#32 = some (2, ⟨.BEQ .a5 .x0 (.int64 (-82))⟩) := by decide
private theorem dec_br_3f84 :
    boot0FetchDecode 0x60013f84#32 = some (4, ⟨.BLTU .a5 .a3 (.int64 (-94))⟩) := by decide
private theorem dec_br_3f22 :
    boot0FetchDecode 0x60013f22#32 = some (4, ⟨.BGEU .a5 .a3 (.int64 102)⟩) := by decide
private theorem dec_br_3f98 :
    boot0FetchDecode 0x60013f98#32 = some (4, ⟨.BNE .a2 .a5 (.int64 14)⟩) := by decide
private theorem dec_br_3fbe :
    boot0FetchDecode 0x60013fbe#32 = some (2, ⟨.BNE .a1 .x0 (.int64 6)⟩) := by decide
private theorem dec_br_3ffe :
    boot0FetchDecode 0x60013ffe#32 = some (4, ⟨.BLTU .a3 .a4 (.int64 (-288))⟩) := by decide
private theorem dec_br_3eec :
    boot0FetchDecode 0x60013eec#32 = some (2, ⟨.BNE .a2 .x0 (.int64 (-14))⟩) := by decide
private theorem dec_ret_3ef2 :
    boot0FetchDecode 0x60013ef2#32 = some (2, ⟨.JALR .x0 .ra (.int64 0)⟩) := by decide


/-! ## 4. Unaligned 40-Byte `memcpy` Pair (`to3` & `from3`) -/

private theorem u8_zext_trunc_id (b : UInt8) :
    UInt8.ofBitVec ((b.toBitVec.zeroExtend 32).setWidth 8) = b := by
  apply UInt8.eq_of_toBitVec_eq; change ((b.toBitVec.setWidth 32).setWidth 8) = b.toBitVec
  apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]

private theorem sp4_split (spBase : BitVec 32) (stackW : Nat → BitVec 32) :
    (CryptoRegionV2.word spBase 4 stackW).asSep =
      (CryptoRegionV2.byte spBase 8 (wordBytes stackW)).asSep ⋆
      (CryptoRegionV2.word (spBase + 8#32) 1 (fun i => stackW (2 + i))).asSep ⋆
      (CryptoRegionV2.word (spBase + 12#32) 1 (fun i => stackW (3 + i))).asSep := by
  rw [wordRegionV2_split_at spBase 2 2 stackW (by decide),
      wordRegionV2_split_at (spBase + BitVec.ofNat 32 (4 * 2)) 1 1
        (fun i => stackW (2 + i)) (by decide)]
  rw [show BitVec.ofNat 32 (4 * 2) = 8#32 from rfl,
      show spBase + 8#32 + BitVec.ofNat 32 (4 * 1) = spBase + 12#32 by rw [BitVec.add_assoc]; rfl,
      wordRegionV2_eq_byteRegionV2 spBase 2 stackW,
      show (fun i => stackW (2 + (1 + i))) = fun i => stackW (3 + i) from
        funext fun i => by congr 1; omega]
  ac_rfl

private theorem word0_to_byte4_zero (b : BitVec 32) (w : Nat → BitVec 32) :
    (CryptoRegionV2.word b 1 (fun j => if j == 0 then 0#32 else w j)).asSep =
      (CryptoRegionV2.byte b 4 (fun _ => 0)).asSep := by
  rw [wordRegionV2_congr _ 1 _ (fun _ => 0#32) (fun j hj => by
    have : j = 0 := by omega
    subst this; rfl), wordRegionV2_eq_byteRegionV2]; rfl

private theorem empty_matches_eq (dmem : Mem 32) :
    (CryptoMemV2.mk .empty .empty .empty .empty .empty .empty).Matches (Eq dmem) dmem := by
  refine ⟨trivial, trivial, trivial, trivial, trivial, trivial, ?_⟩
  dsimp only [CryptoMemV2.asSep, CryptoRegionV2.asSep]
  simp only [Std.ExtHashMap.emp_sep, Std.ExtHashMap.sep_emp]

private theorem empty_matches_dmem_eq {dmem dmem' : Mem 32}
    (h : (CryptoMemV2.mk .empty .empty .empty .empty .empty .empty).Matches (Eq dmem) dmem') :
    dmem' = dmem := by
  have h1 := h.2.2.2.2.2.2; dsimp only [CryptoMemV2.asSep, CryptoRegionV2.asSep] at h1
  simp only [Std.ExtHashMap.emp_sep, Std.ExtHashMap.sep_emp] at h1; exact h1.symm


private theorem c12S0 {c1 c2 : CurveCal12} (s0' : BitVec 32) (h : c1 = c2) :
    CurveCal12.mk s0' c1.s1 c1.s2 c1.s3 c1.s4 c1.s5 c1.s6 c1.s7 c1.s8 c1.s9 c1.s10 c1.s11 =
    ⟨s0', c2.s1, c2.s2, c2.s3, c2.s4, c2.s5, c2.s6, c2.s7, c2.s8, c2.s9, c2.s10, c2.s11⟩ := by
  subst h; rfl

/-- Shared entry prefix `0x6001_3df4..0x6001_3e7e` for `len = 40` (`entry → pro → BLTU → al`). -/
private theorem mc_entry_pro_al (env : MmioEnv 32) (st : MmioState 32) (frRest : Mem 32 → Prop)
    (spBase a0Val a1Val ra : BitVec 32) (stackW : Nat → BitVec 32)
    (hPc : st.mach.pc = pc64 PC_MEMCPY)
    (hSp : st.mach.data.regs.get .sp = spBase + 16#32)
    (hA0 : st.mach.data.regs.get .a0 = a0Val) (hA1 : st.mach.data.regs.get .a1 = a1Val)
    (hA2 : st.mach.data.regs.get .a2 = 40#32) (hRa : st.mach.data.regs.get .ra = ra)
    (hSpAl : spBase.toNat % 4 = 0) (hSpWrap : spBase.toNat + 16 < 2 ^ 32)
    (hMem : st.mach.data.dmem =⋆
      (CryptoRegionV2.word (spBase + 12#32) 1 (fun i => stackW (3 + i))).asSep ⋆ frRest) :
    let rf0 := st.mach.data.regs
    ∃ (k : Nat) (st4 : MmioState 32),
      Boot0Steps env k st st4 ∧ st4.mmioLog = st.mmioLog ∧
      st4.mach.pc = pc64 0x60013e7e#32 ∧
      st4.mach.data.regs.get .ra = ra ∧ st4.mach.data.regs.get .sp = spBase ∧
      st4.mach.data.regs.get .a0 = a0Val ∧ st4.mach.data.regs.get .a1 = a1Val ∧
      st4.mach.data.regs.get .a2 = 40#32 ∧
      st4.mach.data.regs.get .a6 = (0#32 - a0Val) &&& 3#32 ∧
      st4.mach.data.regs.get .t6 = a0Val + ((0#32 - a0Val) &&& 3#32) ∧
      cal12OfRf st4.mach.data.regs = cal12OfRf rf0 ∧
      (st4.mach.data.dmem =⋆
        (CryptoRegionV2.word (spBase + 12#32) 1
          (fun j => if j == 0 then rf0.get .s0 else stackW (3 + j))).asSep ⋆ frRest) := by
  intro rf0
  let mE : CryptoMemV2 := ⟨.empty, .empty, .empty, .empty, .empty, .empty⟩
  obtain ⟨cs1, st1, hT1, hB1, hL1, hPc1, hR1, hM1⟩ := run_mc_exact env tr_mc_entry chk_mc_entry
    (m0 := mE) (cr0 := mkCryptoRegsV2 rf0 []) (frame := Eq st.mach.data.dmem) hPc
    (mkCryptoRegsV2_agrees _ _ _ (by simp)) (empty_matches_eq _) 0x60013e68#32 mE rfl
  have hD1Eq : st1.mach.data.dmem = st.mach.data.dmem := empty_matches_dmem_eq hM1
  have hEq1 := Option.some.inj hT1
  have hCal1 : cal12OfRf st1.mach.data.regs = cal12OfRf rf0 := c12Ag hR1 (by rw [← hEq1]; try rfl)
  have hVSp12 : (CryptoRegionV2.word (spBase + 12#32) 1 (fun i => stackW (3 + i))).Valid :=
    word1_valid_add 12 _ hSpAl (by decide) (by omega)
  let m1 : CryptoMemV2 :=
    ⟨.word (spBase + 12#32) 1 (fun i => stackW (3 + i)), .empty, .empty, .empty, .empty, .empty⟩
  have hM1s : m1.Matches frRest st1.mach.data.dmem :=
    cryptoMemV2_mk1_matches hVSp12 (by rw [hD1Eq]; exact hMem)
  let r1 : CryptoRegsV2 := mkCryptoRegsV2 st1.mach.data.regs
    [(.sp, .ptr 0 (spBase + 12#32) 4#32), (.a0, .val a0Val),
     (.a1, .val a1Val), (.a2, .val 40#32), (.ra, .val ra), (.s0, .val (rf0.get .s0))]
  have hAg1 : r1.agrees m1 st1.mach.data.regs := by
    apply mkCryptoRegsV2_agrees; intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by simp, (evAg hR1 .sp (by rw [← hEq1]; try rfl)).trans
        (hSp.trans (by dsimp only [RVal.eval]; rw [BitVec.add_assoc]; rfl)), rfl⟩
    · exact ⟨by simp, (evAg hR1 .a0 (by rw [← hEq1]; try rfl)).trans hA0, trivial⟩
    · exact ⟨by simp, (evAg hR1 .a1 (by rw [← hEq1]; try rfl)).trans hA1, trivial⟩
    · exact ⟨by simp, (evAg hR1 .a2 (by rw [← hEq1]; try rfl)).trans hA2, trivial⟩
    · exact ⟨by simp, (evAg hR1 .ra (by rw [← hEq1]; try rfl)).trans hRa, trivial⟩
    · exact ⟨by simp, evAg hR1 .s0 (by rw [← hEq1]; try rfl), trivial⟩
  let m2 : CryptoMemV2 :=
    ⟨.word (spBase + 12#32) 1 (fun j => if j == 0 then rf0.get .s0 else stackW (3 + j)),
     .empty, .empty, .empty, .empty, .empty⟩
  obtain ⟨cs2, st2, hT2, hB2, hL2, hPc2, hR2, hM2⟩ :=
    run_mc_exact env tr_mc_pro chk_mc_pro hPc1 hAg1 hM1s 0x60013e6e#32 m2 rfl
  have hEq2 := Option.some.inj hT2
  obtain ⟨st3, hS3, hL3, hPc3, hR3, hD3⟩ := boot0Step_bltu env hPc2 dec_br_3e6e (by decide)
  have hBr3 : (st2.mach.data.regs.get .a2).ult (st2.mach.data.regs.get .a3) = false := by
    rw [evAg hR2 .a2 (by rw [← hEq2]; try rfl),
        evAg hR2 .a3 (by rw [← hEq2]; try rfl)]; rfl
  simp only [hBr3, Bool.false_eq_true, ↓reduceIte] at hPc3
  obtain ⟨cs4, st4, hT4, hB4, hL4, hPc4, hR4, hM4⟩ :=
    run_mc_exact env tr_mc_al chk_mc_al hPc3 (by rw [hR3]; exact hR2)
      (by rw [hD3]; exact hM2) 0x60013e7e#32 m2 (by rw [← hEq2]; try rfl)
  rw [← hEq2] at hT4; have hEq4 := Option.some.inj hT4
  refine ⟨_, st4, ((hB1.trans hB2).trans (boot0Steps_one hS3)).trans hB4,
    hL4.trans (hL3.trans (hL2.trans hL1)), hPc4,
    evAg hR4 .ra (by rw [← hEq4]; try rfl),
    (evAg hR4 .sp (v := (spBase + 12#32) + (4#32 + (-16#32)))
      (by rw [← hEq4]; try rfl)).trans (by rw [BitVec.add_assoc]; simp),
    evAg hR4 .a0 (by rw [← hEq4]; try rfl),
    evAg hR4 .a1 (by rw [← hEq4]; try rfl),
    evAg hR4 .a2 (by rw [← hEq4]; try rfl),
    evAg hR4 .a6 (by rw [← hEq4]; try rfl),
    evAg hR4 .t6 (by rw [← hEq4]; try rfl),
    (c12Ag hR4 (by rw [← hEq4]; try rfl)).trans (c12S0 (rf0.get .s0) hCal1),
    (cryptoMemV2_mk1_unmatch hM4).2⟩

/-- Shared `tr_mc_u01 → BNE(3f0a)` step (`0x6001_3ef4..0x6001_3f58`) for `rem ∈ {1, 3}`. -/
private theorem mc_u01_step (env : MmioEnv 32) (st : MmioState 32) (frRest : Mem 32 → Prop)
    (spBase rem rem2 : BitVec 32) (w0 : Nat → BitVec 32)
    (hRem : (rem = 1#32 ∧ rem2 = 3#32) ∨ (rem = 3#32 ∧ rem2 = 1#32))
    (hPc : st.mach.pc = pc64 (0x60013eac#32 + (72 : Int64).toBitVec.setWidth 32))
    (hSp : st.mach.data.regs.get .sp = spBase) (hA2 : st.mach.data.regs.get .a2 = rem)
    (hSpAl : spBase.toNat % 4 = 0) (hSpWrap : spBase.toNat + 16 < 2 ^ 32)
    (hMem : st.mach.data.dmem =⋆ (CryptoRegionV2.word (spBase + 8#32) 1 w0).asSep ⋆ frRest) :
    ∃ (k : Nat) (st' : MmioState 32), Boot0Steps env k st st' ∧ st'.mmioLog = st.mmioLog ∧
      st'.mach.pc = pc64 (0x60013f0a#32 + (78 : Int64).toBitVec.setWidth 32) ∧
      st'.mach.data.regs.get .sp = spBase ∧ st'.mach.data.regs.get .a2 = rem ∧
      st'.mach.data.regs.get .t0 = (spBase + 8#32) + rem ∧ st'.mach.data.regs.get .t2 = rem2 ∧
      st'.mach.data.regs.get .ra = st.mach.data.regs.get .ra ∧
      st'.mach.data.regs.get .a3 = st.mach.data.regs.get .a3 ∧
      st'.mach.data.regs.get .a4 = st.mach.data.regs.get .a4 ∧
      st'.mach.data.regs.get .a7 = st.mach.data.regs.get .a7 ∧
      st'.mach.data.regs.get .t6 = st.mach.data.regs.get .t6 ∧
      cal12OfRf st'.mach.data.regs = cal12OfRf st.mach.data.regs ∧
      (st'.mach.data.dmem =⋆ (CryptoRegionV2.byte (spBase + 8#32) 4 (fun _ => 0)).asSep ⋆
        frRest) := by
  have hVSp8 : (CryptoRegionV2.word (spBase + 8#32) 1 w0).Valid :=
    word1_valid_add 8 _ hSpAl (by decide) (by omega)
  have hSp8Al : (spBase + 8#32).toNat % 4 = 0 := by
    rw [BitVec.toNat_add, show (8#32 : BitVec 32).toNat = 8 from rfl,
        Nat.mod_eq_of_lt (by omega : spBase.toNat + 8 < 2 ^ 32)]; omega
  let m0 : CryptoMemV2 :=
    ⟨.word (spBase + 8#32) 1 w0, .empty, .empty, .empty, .empty, .empty⟩
  let m1 : CryptoMemV2 :=
    ⟨.word (spBase + 8#32) 1 (fun j => if j == 0 then 0#32 else w0 j),
     .empty, .empty, .empty, .empty, .empty⟩
  rcases hRem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · let r0 : CryptoRegsV2 := mkCryptoRegsV2 st.mach.data.regs
      [(.sp, .ptr 0 (spBase + 8#32) (-8#32)), (.a2, .val 1#32)]
    have hAg0 : r0.agrees m0 st.mach.data.regs := by
      apply mkCryptoRegsV2_agrees; intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · exact ⟨by simp, hSp.trans (by dsimp only [RVal.eval]; rw [BitVec.add_assoc]; simp), rfl⟩
      · exact ⟨by simp, hA2, trivial⟩
    obtain ⟨cs1, st1, hT1, hB1, hL1, hPc1, hR1, hM1⟩ := run_mc_exact env tr_mc_u01 chk_mc_u01 hPc
      hAg0 (cryptoMemV2_mk1_matches hVSp8 hMem) 0x60013f0a#32 m1 rfl
    have hEq1 := Option.some.inj hT1
    obtain ⟨st2, hS2, hL2, hPc2, hR2, hD2⟩ := boot0Step_bne env hPc1 dec_br_3f0a (by decide)
    have hBr2 : (st1.mach.data.regs.get .t1 == st1.mach.data.regs.get .x0) = false := by
      rw [evAg hR1 .t1 (by rw [← hEq1]; try rfl), evAg hR1 .x0 (by rw [← hEq1]; try rfl)]; rfl
    simp only [bne, hBr2, Bool.not_false, ↓reduceIte] at hPc2
    refine ⟨_, st2, hB1.trans (boot0Steps_one hS2), hL2.trans hL1, hPc2,
      by rw [hR2]; exact (evAg hR1 .sp (v := (spBase + 8#32) + (-8#32))
           (by rw [← hEq1]; try rfl)).trans (by rw [BitVec.add_assoc]; simp),
      by rw [hR2]; exact evAg hR1 .a2 (by rw [← hEq1]; try rfl),
      by rw [hR2]; exact (evAg hR1 .t0 (v := ((spBase + 8#32) + (-8#32 + 8#32)) ||| 1#32)
           (by rw [← hEq1]; try rfl)).trans (by
           rw [show (-8#32 + 8#32 : BitVec 32) = 0#32 from rfl, BitVec.add_zero]
           exact aligned4_or_lt4 hSp8Al (by decide)),
      by rw [hR2]; exact evAg hR1 .t2 (by rw [← hEq1]; try rfl),
      by rw [hR2]; exact evAg hR1 .ra (by rw [← hEq1]; try rfl),
      by rw [hR2]; exact evAg hR1 .a3 (by rw [← hEq1]; try rfl),
      by rw [hR2]; exact evAg hR1 .a4 (by rw [← hEq1]; try rfl),
      by rw [hR2]; exact evAg hR1 .a7 (by rw [← hEq1]; try rfl),
      by rw [hR2]; exact evAg hR1 .t6 (by rw [← hEq1]; try rfl),
      by rw [hR2]; exact c12Ag hR1 (by rw [← hEq1]; try rfl),
      by rw [hD2, ← word0_to_byte4_zero (spBase + 8#32) w0]; exact (cryptoMemV2_mk1_unmatch hM1).2⟩
  · let r0 : CryptoRegsV2 := mkCryptoRegsV2 st.mach.data.regs
      [(.sp, .ptr 0 (spBase + 8#32) (-8#32)), (.a2, .val 3#32)]
    have hAg0 : r0.agrees m0 st.mach.data.regs := by
      apply mkCryptoRegsV2_agrees; intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · exact ⟨by simp, hSp.trans (by dsimp only [RVal.eval]; rw [BitVec.add_assoc]; simp), rfl⟩
      · exact ⟨by simp, hA2, trivial⟩
    obtain ⟨cs1, st1, hT1, hB1, hL1, hPc1, hR1, hM1⟩ := run_mc_exact env tr_mc_u01 chk_mc_u01 hPc
      hAg0 (cryptoMemV2_mk1_matches hVSp8 hMem) 0x60013f0a#32 m1 rfl
    have hEq1 := Option.some.inj hT1
    obtain ⟨st2, hS2, hL2, hPc2, hR2, hD2⟩ := boot0Step_bne env hPc1 dec_br_3f0a (by decide)
    have hBr2 : (st1.mach.data.regs.get .t1 == st1.mach.data.regs.get .x0) = false := by
      rw [evAg hR1 .t1 (by rw [← hEq1]; try rfl), evAg hR1 .x0 (by rw [← hEq1]; try rfl)]; rfl
    simp only [bne, hBr2, Bool.not_false, ↓reduceIte] at hPc2
    refine ⟨_, st2, hB1.trans (boot0Steps_one hS2), hL2.trans hL1, hPc2,
      by rw [hR2]; exact (evAg hR1 .sp (v := (spBase + 8#32) + (-8#32))
           (by rw [← hEq1]; try rfl)).trans (by rw [BitVec.add_assoc]; simp),
      by rw [hR2]; exact evAg hR1 .a2 (by rw [← hEq1]; try rfl),
      by rw [hR2]; exact (evAg hR1 .t0 (v := ((spBase + 8#32) + (-8#32 + 8#32)) ||| 3#32)
           (by rw [← hEq1]; try rfl)).trans (by
           rw [show (-8#32 + 8#32 : BitVec 32) = 0#32 from rfl, BitVec.add_zero]
           exact aligned4_or_lt4 hSp8Al (by decide)),
      by rw [hR2]; exact evAg hR1 .t2 (by rw [← hEq1]; try rfl),
      by rw [hR2]; exact evAg hR1 .ra (by rw [← hEq1]; try rfl),
      by rw [hR2]; exact evAg hR1 .a3 (by rw [← hEq1]; try rfl),
      by rw [hR2]; exact evAg hR1 .a4 (by rw [← hEq1]; try rfl),
      by rw [hR2]; exact evAg hR1 .a7 (by rw [← hEq1]; try rfl),
      by rw [hR2]; exact evAg hR1 .t6 (by rw [← hEq1]; try rfl),
      by rw [hR2]; exact c12Ag hR1 (by rw [← hEq1]; try rfl),
      by rw [hD2, ← word0_to_byte4_zero (spBase + 8#32) w0]; exact (cryptoMemV2_mk1_unmatch hM1).2⟩

/-- Phase 1 of `memcpy(dstBase + 3, srcBase, 40)`: entry through `0x6001_3f2e`, including the
head byte copy and single-step `.LH`/`.SH` halfword transfer. -/
private theorem mc_to3_pre (env : MmioEnv 32)
    (st : MmioState 32) (frMain : Mem 32 → Prop)
    (spBase dstBase srcBase ra : BitVec 32) (stackW dstInit srcW : Nat → BitVec 32)
    (hPc : st.mach.pc = pc64 PC_MEMCPY)
    (hSp : st.mach.data.regs.get .sp = spBase + 16#32)
    (hA0 : st.mach.data.regs.get .a0 = dstBase + 3#32)
    (hA1 : st.mach.data.regs.get .a1 = srcBase) (hA2 : st.mach.data.regs.get .a2 = 40#32)
    (hRa : st.mach.data.regs.get .ra = ra)
    (hSpAl : spBase.toNat % 4 = 0) (hSpWrap : spBase.toNat + 16 < 2 ^ 32)
    (hDstAl : dstBase.toNat % 4 = 0) (hDstWrap : dstBase.toNat + 44 < 2 ^ 32)
    (hSrcAl : srcBase.toNat % 4 = 0) (hSrcWrap : srcBase.toNat + 40 < 2 ^ 32)
    (hMem : st.mach.data.dmem =⋆
      (CryptoRegionV2.word (spBase + 12#32) 1 (fun i => stackW (3 + i))).asSep ⋆
      (CryptoRegionV2.word (spBase + 8#32) 1 (fun i => stackW (2 + i))).asSep ⋆
      (CryptoRegionV2.byte spBase 8 (wordBytes stackW)).asSep ⋆
      (CryptoRegionV2.byte dstBase 4 (wordBytes dstInit)).asSep ⋆
      (CryptoRegionV2.byte srcBase 4 (wordBytes srcW)).asSep ⋆ frMain) :
    let rf0 := st.mach.data.regs
    let bsSp8 : Nat → UInt8 := fun j =>
      match j with | 0 => 0 | 1 => wordBytes srcW 1 | 2 => wordBytes srcW 2 | _ => wordBytes srcW 3
    ∃ (k : Nat) (st20 : MmioState 32),
      Boot0Steps env k st st20 ∧ st20.mmioLog = st.mmioLog ∧
      st20.mach.pc = pc64 0x60013f2e#32 ∧
      st20.mach.data.regs.get .ra = ra ∧ st20.mach.data.regs.get .sp = spBase ∧
      st20.mach.data.regs.get .a2 = 1#32 ∧ st20.mach.data.regs.get .a3 = dstBase + 40#32 ∧
      st20.mach.data.regs.get .a4 = 36#32 ∧ st20.mach.data.regs.get .a6 = 8#32 ∧
      st20.mach.data.regs.get .a7 = 39#32 ∧ st20.mach.data.regs.get .t3 = 24#32 ∧
      st20.mach.data.regs.get .t4 = bytesWord bsSp8 0 ∧
      st20.mach.data.regs.get .t5 = srcBase ∧
      st20.mach.data.regs.get .t6 = dstBase + 4#32 ∧
      cal12OfRf st20.mach.data.regs = ⟨srcBase + 1#32, rf0.X9, rf0.X18, rf0.X19, rf0.X20, rf0.X21,
        rf0.X22, rf0.X23, rf0.X24, rf0.X25, rf0.X26, rf0.X27⟩ ∧
      (st20.mach.data.dmem =⋆
        (CryptoRegionV2.word (spBase + 8#32) 1 (fun _ => bytesWord bsSp8 0)).asSep ⋆
        (CryptoRegionV2.word (spBase + 12#32) 1
          (fun j => if j == 0 then rf0.get .s0 else stackW (3 + j))).asSep ⋆
        (CryptoRegionV2.byte spBase 8 (wordBytes stackW)).asSep ⋆
        (CryptoRegionV2.byte dstBase 4
          (fun j => if j == 3 then wordBytes srcW 0 else wordBytes dstInit j)).asSep ⋆
        (CryptoRegionV2.byte srcBase 4 (wordBytes srcW)).asSep ⋆ frMain) := by
  intro rf0 bsSp8
  let pSp12' := (CryptoRegionV2.word (spBase + 12#32) 1
    (fun j => if j == 0 then rf0.get .s0 else stackW (3 + j))).asSep
  let pSp8 := (CryptoRegionV2.word (spBase + 8#32) 1 (fun i => stackW (2 + i))).asSep
  let pSpB8 := (CryptoRegionV2.byte spBase 8 (wordBytes stackW)).asSep
  let pDstB0 := (CryptoRegionV2.byte dstBase 4 (wordBytes dstInit)).asSep
  let pSrcB0 := (CryptoRegionV2.byte srcBase 4 (wordBytes srcW)).asSep
  let frEntry := pSp8 ⋆ pSpB8 ⋆ pDstB0 ⋆ pSrcB0 ⋆ frMain
  obtain ⟨k4, st4, hB4, hL4, hPc4, hRa4, hSp4, hA0_4, hA1_4, hA2_4, hA6r, hT6r, hCal4, hD4⟩ :=
    mc_entry_pro_al env st frEntry spBase (dstBase + 3#32) srcBase ra stackW
      hPc hSp hA0 hA1 hA2 hRa hSpAl hSpWrap
      (sep_ac (by dsimp only [frEntry, pSp8, pSpB8, pDstB0, pSrcB0]; ac_rfl) hMem)
  have hA6_4 : st4.mach.data.regs.get .a6 = 1#32 := hA6r.trans (aligned4_neg_add3_and3 hDstAl)
  have hT6_4 : st4.mach.data.regs.get .t6 = dstBase + 4#32 :=
    hT6r.trans (by rw [aligned4_neg_add3_and3 hDstAl, BitVec.add_assoc]; rfl)
  obtain ⟨st5, hS5, hL5, hPc5, hR5, hD5⟩ := boot0Step_bgeu env hPc4 dec_br_3e7e (by decide)
  have hBr5 : (st4.mach.data.regs.get .a0).ult (st4.mach.data.regs.get .t6) = true := by
    rw [hA0_4, hT6_4, BitVec.ult, BitVec.toNat_add, BitVec.toNat_add,
        show (3#32 : BitVec 32).toNat = 3 from rfl, show (4#32 : BitVec 32).toNat = 4 from rfl,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    exact decide_eq_true (by omega)
  simp only [hBr5, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hPc5
  have hVSp8 : (CryptoRegionV2.word (spBase + 8#32) 1 (fun i => stackW (2 + i))).Valid :=
    word1_valid_add 8 _ hSpAl (by decide) (by omega)
  have hVDstB0 : (CryptoRegionV2.byte dstBase 4 (wordBytes dstInit)).Valid := by
    dsimp only [CryptoRegionV2.Valid]; omega
  have hVSrcB0 : (CryptoRegionV2.byte srcBase 4 (wordBytes srcW)).Valid := by
    dsimp only [CryptoRegionV2.Valid]; omega
  let fr5 := pSp12' ⋆ pSpB8 ⋆ frMain
  let m5 : CryptoMemV2 :=
    ⟨.word (spBase + 8#32) 1 (fun i => stackW (2 + i)),
     .byte dstBase 4 (wordBytes dstInit), .byte srcBase 4 (wordBytes srcW), .empty, .empty, .empty⟩
  let dstB0' : Nat → UInt8 := fun j => if j == 3 then wordBytes srcW 0 else wordBytes dstInit j
  let m6 : CryptoMemV2 :=
    ⟨.word (spBase + 8#32) 1 (fun i => stackW (2 + i)),
     .byte dstBase 4 dstB0', .byte srcBase 4 (wordBytes srcW), .empty, .empty, .empty⟩
  have hM5 : m5.Matches fr5 st5.mach.data.dmem :=
    cryptoMemV2_mk3_matches hVSp8 hVDstB0 hVSrcB0
      (by rw [hD5]
          exact sep_ac (by dsimp only [frEntry, fr5, pSp12', pSp8, pDstB0, pSrcB0]; ac_rfl) hD4)
  let r5 : CryptoRegsV2 := mkCryptoRegsV2 st5.mach.data.regs
    [(.a0, .ptr 1 dstBase 3#32), (.a1, .ptr 2 srcBase 0#32), (.a6, .val 1#32)]
  have hAg5 : r5.agrees m5 st5.mach.data.regs := by
    apply mkCryptoRegsV2_agrees; intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact ⟨by simp, by rw [hR5]; exact hA0_4, rfl⟩
    · exact ⟨by simp, by rw [hR5]; exact hA1_4.trans (BitVec.add_zero srcBase).symm, rfl⟩
    · exact ⟨by simp, by rw [hR5]; exact hA6_4, trivial⟩
  obtain ⟨cs6, st6, hT6, hB6, hL6, hPc6, hR6, hM6⟩ := run_mc_exact env tr_mc_h1 chk_mc_h1
    hPc5 hAg5 hM5 0x60013e96#32 m6 (by
      have hU := u8_zext_trunc_id (wordBytes srcW 0)
      dsimp only [tr_mc_h1, m6, m5, r5, dstB0']; rw [← hU]; rfl)
  have hEq6 := Option.some.inj hT6
  obtain ⟨st7, hS7, hL7, hPc7, hR7, hD7⟩ := boot0Step_bne env hPc6 dec_br_3e96 (by decide)
  have hBr7 : (st6.mach.data.regs.get .a4 == st6.mach.data.regs.get .x0) = true := by
    rw [evAg hR6 .a4 (by rw [← hEq6]; try rfl),
        evAg hR6 .x0 (by rw [← hEq6]; try rfl)]; rfl
  simp only [bne, hBr7, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hPc7
  have hCal7 : cal12OfRf st7.mach.data.regs = cal12OfRf rf0 := by
    rw [hR7]; exact (c12Ag hR6 (by rw [← hEq6]; try rfl)).trans (by rw [hR5]; exact hCal4)
  have hSp7 : st7.mach.data.regs.get .sp = spBase := by
    rw [hR7]; exact (evAg hR6 .sp (by rw [← hEq6]; try rfl)).trans (by rw [hR5]; exact hSp4)
  have hRa7 : st7.mach.data.regs.get .ra = ra := by
    rw [hR7]; exact (evAg hR6 .ra (by rw [← hEq6]; try rfl)).trans (by rw [hR5]; exact hRa4)
  let r7 : CryptoRegsV2 := mkCryptoRegsV2 st7.mach.data.regs
    [(.a1, .val srcBase), (.a2, .val 40#32), (.a6, .val 1#32), (.t6, .val (dstBase + 4#32))]
  have hAg7 : r7.agrees m6 st7.mach.data.regs := by
    apply mkCryptoRegsV2_agrees; intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact ⟨by simp, by rw [hR7]; exact (evAg hR6 .a1
        (v := srcBase + 0#32) (by rw [← hEq6]; try rfl)).trans (BitVec.add_zero srcBase), trivial⟩
    · exact ⟨by simp, by rw [hR7]; exact (evAg hR6 .a2
        (by rw [← hEq6]; try rfl)).trans (by rw [hR5]; exact hA2_4), trivial⟩
    · exact ⟨by simp, by rw [hR7]; exact evAg hR6 .a6 (by rw [← hEq6]; try rfl), trivial⟩
    · exact ⟨by simp, by rw [hR7]; exact (evAg hR6 .t6
        (by rw [← hEq6]; try rfl)).trans (by rw [hR5]; exact hT6_4), trivial⟩
  obtain ⟨cs8, st8, hT8, hB8, hL8, hPc8, hR8, hM8⟩ :=
    run_mc_exact env tr_mc_mid chk_mc_mid hPc7 hAg7 (by rw [hD7]; exact hM6) 0x60013eac#32 m6 rfl
  have hEq8 := Option.some.inj hT8
  have hA2_8 : st8.mach.data.regs.get .a2 = 1#32 :=
    (evAg hR8 .a2 (by rw [← hEq8]; try rfl)).trans (aligned4_add1_and3 hSrcAl)
  have hS0_8 : st8.mach.data.regs.get .s0 = srcBase + 1#32 := evAg hR8 .s0 (by rw [← hEq8]; try rfl)
  have hA3_8 : st8.mach.data.regs.get .a3 = dstBase + 40#32 :=
    (evAg hR8 .a3 (v := (dstBase + 4#32) + 36#32) (by rw [← hEq8]; try rfl)).trans
      (by rw [BitVec.add_assoc]; rfl)
  have hA4_8 : st8.mach.data.regs.get .a4 = 36#32 := evAg hR8 .a4 (by rw [← hEq8]; try rfl)
  have hA7_8 : st8.mach.data.regs.get .a7 = 39#32 := evAg hR8 .a7 (by rw [← hEq8]; try rfl)
  have hT6_8 : st8.mach.data.regs.get .t6 = dstBase + 4#32 := evAg hR8 .t6 (by rw [← hEq8]; try rfl)
  have hSp8 : st8.mach.data.regs.get .sp = spBase :=
    (evAg hR8 .sp (by rw [← hEq8]; try rfl)).trans hSp7
  have hRa8 : st8.mach.data.regs.get .ra = ra := (evAg hR8 .ra (by rw [← hEq8]; try rfl)).trans hRa7
  have hCal8 : cal12OfRf st8.mach.data.regs = ⟨srcBase + 1#32, rf0.X9, rf0.X18, rf0.X19, rf0.X20,
      rf0.X21, rf0.X22, rf0.X23, rf0.X24, rf0.X25, rf0.X26, rf0.X27⟩ :=
    (c12Ag hR8 (by rw [← hEq8]; try rfl)).trans (c12S0 (srcBase + 1#32) hCal7)
  obtain ⟨st9, hS9, hL9, hPc9, hR9, hD9⟩ := boot0Step_bne env hPc8 dec_br_3eac (by decide)
  have hBr9 : (st8.mach.data.regs.get .a2 == st8.mach.data.regs.get .x0) = false := by
    rw [hA2_8, evAg hR8 .x0 (by rw [← hEq8]; try rfl)]; rfl
  simp only [bne, hBr9, Bool.not_false, ↓reduceIte] at hPc9
  let pDstB0' := (CryptoRegionV2.byte dstBase 4 dstB0').asSep
  have hD9Sep : st9.mach.data.dmem =⋆
      (CryptoRegionV2.word (spBase + 8#32) 1 (fun i => stackW (2 + i))).asSep ⋆
      (pDstB0' ⋆ pSrcB0 ⋆ fr5) := by
    rw [hD9]
    exact sep_ac (by dsimp only [pDstB0', pSrcB0]; ac_rfl) (cryptoMemV2_mk3_unmatch hM8).2.2.2
  obtain ⟨kU01, st11, hBU01, hLU01, hPc11, hSp11, hA2_11, hT0_11, hT2_11, hRa11r, hA3_11r,
    hA4_11r, hA7_11r, hT6_11r, hCal11r, hD11⟩ :=
    mc_u01_step env st9 (pDstB0' ⋆ pSrcB0 ⋆ fr5) spBase 1#32 3#32 (fun i => stackW (2 + i))
      (Or.inl ⟨rfl, rfl⟩) hPc9 (by rw [hR9]; exact hSp8) (by rw [hR9]; exact hA2_8)
      hSpAl hSpWrap hD9Sep
  have hCal11 : cal12OfRf st11.mach.data.regs = cal12OfRf st8.mach.data.regs := by
    rw [hCal11r, hR9]
  have hRa11 : st11.mach.data.regs.get .ra = ra := hRa11r.trans (by rw [hR9]; exact hRa8)
  have hA3_11 : st11.mach.data.regs.get .a3 = dstBase + 40#32 :=
    hA3_11r.trans (by rw [hR9]; exact hA3_8)
  have hA4_11 : st11.mach.data.regs.get .a4 = 36#32 := hA4_11r.trans (by rw [hR9]; exact hA4_8)
  have hA7_11 : st11.mach.data.regs.get .a7 = 39#32 := hA7_11r.trans (by rw [hR9]; exact hA7_8)
  have hT6_11 : st11.mach.data.regs.get .t6 = dstBase + 4#32 :=
    hT6_11r.trans (by rw [hR9]; exact hT6_8)
  let m11 : CryptoMemV2 :=
    ⟨.byte (spBase + 8#32) 4 (fun _ => 0), .byte dstBase 4 dstB0',
     .byte srcBase 4 (wordBytes srcW), .empty, .empty, .empty⟩
  have hM11 : m11.Matches fr5 st11.mach.data.dmem :=
    cryptoMemV2_mk3_matches (byte4_valid_add 8 _ (by omega)) hVDstB0 hVSrcB0
      (sep_ac (by dsimp only [pDstB0', pSrcB0]; ac_rfl) hD11)
  let spB8_12 : Nat → UInt8 := fun j => if j == 1 then wordBytes srcW 1 else 0
  let m12 : CryptoMemV2 :=
    ⟨.byte (spBase + 8#32) 4 spB8_12, .byte dstBase 4 dstB0',
     .byte srcBase 4 (wordBytes srcW), .empty, .empty, .empty⟩
  let r11 : CryptoRegsV2 := mkCryptoRegsV2 st11.mach.data.regs
    [(.s0, .ptr 2 srcBase 1#32), (.t0, .ptr 0 (spBase + 8#32) 1#32), (.t2, .val 3#32)]
  have hAg11 : r11.agrees m11 st11.mach.data.regs := by
    apply mkCryptoRegsV2_agrees; intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact ⟨by simp, (congrArg CurveCal12.s0 hCal11).trans hS0_8, rfl⟩
    · exact ⟨by simp, hT0_11, rfl⟩
    · exact ⟨by simp, hT2_11, trivial⟩
  obtain ⟨cs12, st12, hT12, hB12, hL12, hPc12, hR12, hM12⟩ := run_mc_exact env tr_mc_u2 chk_mc_u2
    hPc11 hAg11 hM11 0x60013f66#32 m12 (by
      have hU := u8_zext_trunc_id (wordBytes srcW 1)
      dsimp only [tr_mc_u2, m12, m11, r11, spB8_12]; rw [← hU]; rfl)
  have hEq12 := Option.some.inj hT12
  obtain ⟨st13, hS13, hL13, hPc13, hR13, hD13⟩ := boot0Step_beq env hPc12 dec_br_3f66 (by decide)
  have hBr13 : (st12.mach.data.regs.get .a5 == st12.mach.data.regs.get .x0) = false := by
    rw [evAg hR12 .a5 (by rw [← hEq12]; try rfl),
        evAg hR12 .x0 (by rw [← hEq12]; try rfl)]; rfl
  simp only [hBr13, Bool.false_eq_true, ↓reduceIte] at hPc13
  obtain ⟨cs14, st14, hT14, hB14, hL14, hPc14, hR14, hM14⟩ :=
    run_mc_exact env tr_mc_u3a chk_mc_u3a hPc13 (by rw [hR13]; exact hR12)
      (by rw [hD13]; exact hM12) 0x60013f6c#32 m12 (by rw [← hEq12]; try rfl)
  rw [← hEq12] at hT14; have hEq14 := Option.some.inj hT14
  have hA5_14 : st14.mach.data.regs.get .a5 = srcBase + 2#32 :=
    (evAg hR14 .a5 (v := srcBase + (1#32 + 1#32)) (by rw [← hEq14]; try rfl))
  have hSrc2Al : (srcBase + 2#32).toNat % 2 = 0 := by
    rw [BitVec.toNat_add, show (2#32 : BitVec 32).toNat = 2 from rfl,
        Nat.mod_eq_of_lt (by omega : srcBase.toNat + 2 < 2 ^ 32)]; omega
  let pSp8B := (CryptoRegionV2.byte (spBase + 8#32) 4 spB8_12).asSep
  have hD14LH : st14.mach.data.dmem =⋆
      (Eq ([wordBytes srcW 2, wordBytes srcW 3].At (srcBase + 2#32))) ⋆
      ((Eq ([wordBytes srcW 0, wordBytes srcW 1].At srcBase)) ⋆ pSp8B ⋆ pDstB0' ⋆ fr5) := by
    have hSep := (cryptoMemV2_mk3_unmatch hM14).2.2.2
    rw [byte4_split_2_2 srcBase] at hSep
    exact sep_ac (by dsimp only [pSp8B, pDstB0']; ac_rfl) hSep
  obtain ⟨st15, hS15, hL15, hPc15, hD15, hR15⟩ := boot0Step_lh_3f6c env hPc14 hA5_14 hSrc2Al hD14LH
  let mE : CryptoMemV2 := ⟨.empty, .empty, .empty, .empty, .empty, .empty⟩
  let r15 : CryptoRegsV2 := mkCryptoRegsV2 st15.mach.data.regs
    [(.a6, .val 1#32), (.t0, .val ((spBase + 8#32) + 1#32))]
  have hAg15 : r15.agrees mE st15.mach.data.regs := by
    apply mkCryptoRegsV2_agrees; intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact ⟨by simp, by rw [hR15]; exact evAg hR14 .a6 (by rw [← hEq14]; try rfl),
        trivial⟩
    · exact ⟨by simp, by rw [hR15]; exact evAg hR14 .t0 (by rw [← hEq14]; try rfl),
        trivial⟩
  obtain ⟨cs16, st16, hT16, hB16, hL16, hPc16, hR16, hM16⟩ :=
    run_mc_exact env tr_mc_u3b chk_mc_u3b hPc15 hAg15 (empty_matches_eq _) 0x60013f72#32 mE rfl
  have hEq16 := Option.some.inj hT16
  have hD16Eq : st16.mach.data.dmem = st14.mach.data.dmem := (empty_matches_dmem_eq hM16).trans hD15
  have hA6_16 : st16.mach.data.regs.get .a6 = (spBase + 8#32) + 2#32 :=
    (evAg hR16 .a6 (v := 1#32 + ((spBase + 8#32) + 1#32))
      (by rw [← hEq16]; try rfl)).trans (by rw [BitVec.add_comm 1#32, BitVec.add_assoc]; rfl)
  have hA5_16 : st16.mach.data.regs.get .a5 =
      (BitVec.ofInt 16 (Int.ofBytes [wordBytes srcW 2, wordBytes srcW 3])).signExtend 32 := by
    rw [evAg hR16 .a5 (v := st15.mach.data.regs.get .a5) (by rw [← hEq16]; try rfl),
        hR15]; rfl
  have hSp10Al : ((spBase + 8#32) + 2#32).toNat % 2 = 0 := by
    rw [BitVec.add_assoc, BitVec.toNat_add, show (8#32 + 2#32 : BitVec 32).toNat = 10 from rfl,
        Nat.mod_eq_of_lt (by omega : spBase.toNat + 10 < 2 ^ 32)]; omega
  have hD16SH : st16.mach.data.dmem =⋆
      (Eq ([(0 : UInt8), (0 : UInt8)].At ((spBase + 8#32) + 2#32))) ⋆
      ((Eq ([(0 : UInt8), wordBytes srcW 1].At (spBase + 8#32))) ⋆ pDstB0' ⋆ pSrcB0 ⋆ fr5) := by
    rw [hD16Eq]; have hSep := (cryptoMemV2_mk3_unmatch hM14).2.2.2
    rw [byte4_split_2_2 (spBase + 8#32)] at hSep
    exact sep_ac (by dsimp only [pDstB0', pSrcB0, spB8_12]; ac_rfl) hSep
  obtain ⟨st17, hS17, hL17, hPc17, hR17, hD17⟩ :=
    boot0Step_sh_3f72 env hPc16 hA6_16 hA5_16 hSp10Al hD16SH
  rw [toBytes2_signExt_ofBytes] at hD17
  have hSp8Word : (CryptoRegionV2.word (spBase + 8#32) 1 (fun _ => bytesWord bsSp8 0)).asSep =
      (Eq ([(0 : UInt8), wordBytes srcW 1].At (spBase + 8#32))) ⋆
      (Eq ([wordBytes srcW 2, wordBytes srcW 3].At ((spBase + 8#32) + 2#32))) := by
    have hBs : (CryptoRegionV2.byte (spBase + 8#32) 4 bsSp8).asSep =
        (Eq ([(0 : UInt8), wordBytes srcW 1].At (spBase + 8#32))) ⋆
        (Eq ([wordBytes srcW 2, wordBytes srcW 3].At ((spBase + 8#32) + 2#32))) :=
      byte4_split_2_2 (spBase + 8#32) bsSp8
    rw [← hBs, byteRegionV2_eq_wordRegionV2 (spBase + 8#32) 1]
    exact wordRegionV2_congr _ 1 _ _ (fun j hj => by have : j = 0 := (by omega); subst this; rfl)
  let m17 : CryptoMemV2 :=
    ⟨.word (spBase + 8#32) 1 (fun _ => bytesWord bsSp8 0), .empty, .empty, .empty, .empty, .empty⟩
  let fr17 := pSp12' ⋆ pSpB8 ⋆ pDstB0' ⋆ pSrcB0 ⋆ frMain
  have hM17 : m17.Matches fr17 st17.mach.data.dmem :=
    cryptoMemV2_mk1_matches ⟨hVSp8.1, hVSp8.2⟩
      (by rw [hSp8Word]; exact sep_ac (by dsimp only [fr17, fr5]; ac_rfl) hD17)
  have hCal17 : cal12OfRf st17.mach.data.regs = ⟨srcBase + 1#32, rf0.X9, rf0.X18, rf0.X19, rf0.X20,
      rf0.X21, rf0.X22, rf0.X23, rf0.X24, rf0.X25, rf0.X26, rf0.X27⟩ := by
    rw [hR17]
    have h16 : cal12OfRf st16.mach.data.regs = cal12OfRf st15.mach.data.regs :=
      c12Ag hR16 (by rw [← hEq16]; try rfl)
    have h14 := c12Ag hR14 (by rw [← hEq14]; try rfl)
    rw [h16, hR15]; exact h14.trans (c12S0 (srcBase + 1#32) (hCal11.trans hCal8))
  have hSp17 : st17.mach.data.regs.get .sp = spBase := by
    rw [hR17, evAg hR16 .sp (v := st15.mach.data.regs.get .sp) (by rw [← hEq16]; try rfl), hR15]
    exact (evAg hR14 .sp (by rw [← hEq14]; try rfl)).trans hSp11
  have hRa17 : st17.mach.data.regs.get .ra = ra := by
    rw [hR17, evAg hR16 .ra (v := st15.mach.data.regs.get .ra) (by rw [← hEq16]; try rfl), hR15]
    exact (evAg hR14 .ra (by rw [← hEq14]; try rfl)).trans hRa11
  have hA2_17 : st17.mach.data.regs.get .a2 = 1#32 := by
    rw [hR17, evAg hR16 .a2 (v := st15.mach.data.regs.get .a2) (by rw [← hEq16]; try rfl), hR15]
    exact (evAg hR14 .a2 (by rw [← hEq14]; try rfl)).trans hA2_11
  have hA3_17 : st17.mach.data.regs.get .a3 = dstBase + 40#32 := by
    rw [hR17, evAg hR16 .a3 (v := st15.mach.data.regs.get .a3) (by rw [← hEq16]; try rfl), hR15]
    exact (evAg hR14 .a3 (by rw [← hEq14]; try rfl)).trans hA3_11
  have hA4_17 : st17.mach.data.regs.get .a4 = 36#32 := by
    rw [hR17, evAg hR16 .a4 (v := st15.mach.data.regs.get .a4) (by rw [← hEq16]; try rfl), hR15]
    exact (evAg hR14 .a4 (by rw [← hEq14]; try rfl)).trans hA4_11
  have hA7_17 : st17.mach.data.regs.get .a7 = 39#32 := by
    rw [hR17, evAg hR16 .a7 (v := st15.mach.data.regs.get .a7) (by rw [← hEq16]; try rfl), hR15]
    exact (evAg hR14 .a7 (by rw [← hEq14]; try rfl)).trans hA7_11
  have hT6_17 : st17.mach.data.regs.get .t6 = dstBase + 4#32 := by
    rw [hR17, evAg hR16 .t6 (v := st15.mach.data.regs.get .t6) (by rw [← hEq16]; try rfl), hR15]
    exact (evAg hR14 .t6 (by rw [← hEq14]; try rfl)).trans hT6_11
  have hS0_17 : st17.mach.data.regs.get .s0 = srcBase + 1#32 := congrArg CurveCal12.s0 hCal17
  let r17 : CryptoRegsV2 := mkCryptoRegsV2 st17.mach.data.regs
    [(.sp, .ptr 0 (spBase + 8#32) (-8#32)), (.a2, .val 1#32),
     (.t6, .val (dstBase + 4#32)), (.s0, .val (srcBase + 1#32))]
  have hAg17 : r17.agrees m17 st17.mach.data.regs := by
    apply mkCryptoRegsV2_agrees; intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact ⟨by simp, hSp17.trans (by dsimp only [RVal.eval]; rw [BitVec.add_assoc]; simp), rfl⟩
    · exact ⟨by simp, hA2_17, trivial⟩
    · exact ⟨by simp, hT6_17, trivial⟩
    · exact ⟨by simp, hS0_17, trivial⟩
  obtain ⟨cs18, st18, hT18, hB18, hL18, hPc18, hR18, hM18⟩ :=
    run_mc_exact env tr_mc_u4_to3 chk_mc_u4_to3 hPc17 hAg17 hM17 0x60013f84#32 m17 rfl
  have hEq18 := Option.some.inj hT18
  obtain ⟨st19, hS19, hL19, hPc19, hR19, hD19⟩ := boot0Step_bltu env hPc18 dec_br_3f84 (by decide)
  have hBr19 : (st18.mach.data.regs.get .a5).ult (st18.mach.data.regs.get .a3) = true := by
    rw [evAg hR18 .a5 (v := (dstBase + 4#32) + 4#32) (by rw [← hEq18]; try rfl),
        evAg hR18 .a3 (v := st17.mach.data.regs.get .a3) (by rw [← hEq18]; try rfl),
        hA3_17, BitVec.add_assoc, show (4#32 + 4#32 : BitVec 32) = 8#32 from rfl, BitVec.ult,
        BitVec.toNat_add, BitVec.toNat_add, show (8#32 : BitVec 32).toNat = 8 from rfl,
        show (40#32 : BitVec 32).toNat = 40 from rfl,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    exact decide_eq_true (by omega)
  simp only [hBr19, ↓reduceIte] at hPc19
  obtain ⟨cs20, st20, hT20, hB20, hL20, hPc20, hR20, hM20⟩ :=
    run_mc_exact env tr_mc_lpre chk_mc_lpre hPc19 (by rw [hR19]; exact hR18)
      (by rw [hD19]; exact hM18) 0x60013f2e#32 m17 (by rw [← hEq18]; try rfl)
  rw [← hEq18] at hT20; have hEq20 := Option.some.inj hT20
  refine ⟨_, st20,
    ((((((((((((((hB4.trans (boot0Steps_one hS5)).trans hB6).trans (boot0Steps_one hS7)).trans
      hB8).trans (boot0Steps_one hS9)).trans hBU01).trans hB12).trans (boot0Steps_one hS13)).trans
      hB14).trans (boot0Steps_one hS15)).trans hB16).trans (boot0Steps_one hS17)).trans hB18).trans
      (boot0Steps_one hS19)).trans hB20,
    hL20.trans (hL19.trans (hL18.trans (hL17.trans (hL16.trans (hL15.trans (hL14.trans
      (hL13.trans (hL12.trans (hLU01.trans (hL9.trans (hL8.trans (hL7.trans
      (hL6.trans (hL5.trans hL4)))))))))))))),
    hPc20,
    (evAg hR20 .ra (by rw [← hEq20]; try rfl)).trans hRa17,
    (evAg hR20 .sp (v := (spBase + 8#32) + (-8#32)) (by rw [← hEq20]; try rfl)).trans
      (by rw [BitVec.add_assoc]; simp),
    evAg hR20 .a2 (by rw [← hEq20]; try rfl),
    (evAg hR20 .a3 (by rw [← hEq20]; try rfl)).trans hA3_17,
    (evAg hR20 .a4 (by rw [← hEq20]; try rfl)).trans hA4_17,
    evAg hR20 .a6 (by rw [← hEq20]; try rfl),
    (evAg hR20 .a7 (by rw [← hEq20]; try rfl)).trans hA7_17,
    evAg hR20 .t3 (by rw [← hEq20]; try rfl),
    evAg hR20 .t4 (by rw [← hEq20]; try rfl),
    (evAg hR20 .t5 (v := (srcBase + 1#32) - 1#32) (by rw [← hEq20]; try rfl)).trans
      (by rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]; simp),
    evAg hR20 .t6 (by rw [← hEq20]; try rfl),
    (c12Ag hR20 (by rw [← hEq20]; try rfl)).trans
      (c12S0 (srcBase + 1#32) hCal17),
    sep_ac (by dsimp only [fr17, pSp12', pSpB8, pDstB0', pSrcB0]; ac_rfl)
      (cryptoMemV2_mk1_unmatch hM20).2⟩

/-- **Unaligned `memcpy(dstBase + 3, srcBase, 40)` (`0x6001_3df4`) on `bao1x-boot0.img`:**
Produces an 11-word staging buffer `stageW` satisfying `Shifted3Words srcW stageW`, preserving
`sp`, ALL 12 `rvCalleeSaved`, `srcW`, and exact `frame`. -/
public theorem bao1xBoot0_memcpy_unaligned_40_to3 (env : MmioEnv 32)
    (st : MmioState 32) (frame : Mem 32 → Prop)
    (spBase dstBase srcBase ra : BitVec 32) (stackW dstInit srcW : Nat → BitVec 32)
    (hPc : st.mach.pc = pc64 PC_MEMCPY)
    (hSp : st.mach.data.regs.get .sp = spBase + 16#32)
    (hA0 : st.mach.data.regs.get .a0 = dstBase + 3#32)
    (hA1 : st.mach.data.regs.get .a1 = srcBase) (hA2 : st.mach.data.regs.get .a2 = 40#32)
    (hRa : st.mach.data.regs.get .ra = ra) (hRaAl : ra.toNat % 2 = 0)
    (hSpAl : spBase.toNat % 4 = 0) (hSpWrap : spBase.toNat + 16 < 2 ^ 32)
    (hDstAl : dstBase.toNat % 4 = 0) (hDstWrap : dstBase.toNat + 44 < 2 ^ 32)
    (hSrcAl : srcBase.toNat % 4 = 0) (hSrcWrap : srcBase.toNat + 40 < 2 ^ 32)
    (hMem : st.mach.data.dmem =⋆
      (CryptoRegionV2.word spBase 4 stackW).asSep ⋆
      (CryptoRegionV2.word dstBase 11 dstInit).asSep ⋆
      (CryptoRegionV2.word srcBase 10 srcW).asSep ⋆ frame) :
    ∃ (k : Nat) (st' : MmioState 32) (stackW' stageW : Nat → BitVec 32),
      Boot0Steps env k st st' ∧ st'.mmioLog = st.mmioLog ∧ st'.mach.pc = pc64 ra ∧
      st'.mach.data.regs.get .sp = spBase + 16#32 ∧
      (∀ r ∈ rvCalleeSaved, st'.mach.data.regs.get r = st.mach.data.regs.get r) ∧
      (st'.mach.data.dmem =⋆
        (CryptoRegionV2.word spBase 4 stackW').asSep ⋆
        (CryptoRegionV2.word dstBase 11 stageW).asSep ⋆
        (CryptoRegionV2.word srcBase 10 srcW).asSep ⋆ frame) ∧
      Shifted3Words srcW stageW := by
  let rf0 := st.mach.data.regs
  have hDstSp : (CryptoRegionV2.word dstBase 11 dstInit).asSep =
      (CryptoRegionV2.byte dstBase 4 (wordBytes dstInit)).asSep ⋆
      (CryptoRegionV2.word (dstBase + 4#32) 8 (fun i => dstInit (1 + i))).asSep ⋆
      (CryptoRegionV2.word (dstBase + 36#32) 1 (fun i => dstInit (9 + i))).asSep ⋆
      (CryptoRegionV2.byte (dstBase + 40#32) 4 (wordBytes (fun i => dstInit (10 + i)))).asSep := by
    rw [wordRegionV2_split_at dstBase 1 10 dstInit (by decide),
        wordRegionV2_split_at (dstBase + BitVec.ofNat 32 (4 * 1)) 8 2
          (fun i => dstInit (1 + i)) (by decide),
        wordRegionV2_split_at (dstBase + BitVec.ofNat 32 (4 * 1) + BitVec.ofNat 32 (4 * 8)) 1 1
          (fun i => dstInit (1 + (8 + i))) (by decide)]
    rw [show BitVec.ofNat 32 (4 * 1) = 4#32 from rfl,
        show dstBase + 4#32 + BitVec.ofNat 32 (4 * 8) = dstBase + 36#32 by
          rw [BitVec.add_assoc]; rfl,
        show dstBase + 36#32 + 4#32 = dstBase + 40#32 by rw [BitVec.add_assoc]; rfl,
        wordRegionV2_eq_byteRegionV2 dstBase 1 dstInit,
        wordRegionV2_eq_byteRegionV2 (dstBase + 40#32) 1 _,
        show (fun i => dstInit (1 + (8 + i))) = fun i => dstInit (9 + i) from
          funext fun i => by congr 1; omega,
        show (fun i => dstInit (1 + (8 + (1 + i)))) = fun i => dstInit (10 + i) from
          funext fun i => by congr 1; omega]
    ac_rfl
  have hSrcSp : (CryptoRegionV2.word srcBase 10 srcW).asSep =
      (CryptoRegionV2.byte srcBase 4 (wordBytes srcW)).asSep ⋆
      (CryptoRegionV2.word (srcBase + 4#32) 8 (fun i => srcW (i + 1))).asSep ⋆
      (CryptoRegionV2.byte (srcBase + 36#32) 4 (wordBytes (fun i => srcW (9 + i)))).asSep := by
    rw [wordRegionV2_split_at srcBase 1 9 srcW (by decide),
        wordRegionV2_split_at (srcBase + BitVec.ofNat 32 (4 * 1)) 8 1
          (fun i => srcW (1 + i)) (by decide)]
    rw [show BitVec.ofNat 32 (4 * 1) = 4#32 from rfl,
        show srcBase + 4#32 + BitVec.ofNat 32 (4 * 8) = srcBase + 36#32 by
          rw [BitVec.add_assoc]; rfl,
        wordRegionV2_eq_byteRegionV2 srcBase 1 srcW,
        wordRegionV2_eq_byteRegionV2 (srcBase + 36#32) 1 _,
        show (fun i => srcW (1 + i)) = fun i => srcW (i + 1) from
          funext fun i => by congr 1; omega,
        show (fun i => srcW (1 + (8 + i))) = fun i => srcW (9 + i) from
          funext fun i => by congr 1; omega]
    ac_rfl
  let pSpB8 := (CryptoRegionV2.byte spBase 8 (wordBytes stackW)).asSep
  let pSp12' := (CryptoRegionV2.word (spBase + 12#32) 1
    (fun j => if j == 0 then rf0.get .s0 else stackW (3 + j))).asSep
  let pDstMid0 := (CryptoRegionV2.word (dstBase + 4#32) 8 (fun i => dstInit (1 + i))).asSep
  let pDst9 := (CryptoRegionV2.word (dstBase + 36#32) 1 (fun i => dstInit (9 + i))).asSep
  let pDst10 := (CryptoRegionV2.byte (dstBase + 40#32) 4
    (wordBytes (fun i => dstInit (10 + i)))).asSep
  let pSrcMid := (CryptoRegionV2.word (srcBase + 4#32) 8 (fun i => srcW (i + 1))).asSep
  let pSrc9 := (CryptoRegionV2.byte (srcBase + 36#32) 4 (wordBytes (fun i => srcW (9 + i)))).asSep
  let pSrc0 := (CryptoRegionV2.byte srcBase 4 (wordBytes srcW)).asSep
  let frMain := pDstMid0 ⋆ pDst9 ⋆ pDst10 ⋆ pSrcMid ⋆ pSrc9 ⋆ frame
  have hMemPre : st.mach.data.dmem =⋆
      (CryptoRegionV2.word (spBase + 12#32) 1 (fun i => stackW (3 + i))).asSep ⋆
      (CryptoRegionV2.word (spBase + 8#32) 1 (fun i => stackW (2 + i))).asSep ⋆
      pSpB8 ⋆ (CryptoRegionV2.byte dstBase 4 (wordBytes dstInit)).asSep ⋆ pSrc0 ⋆ frMain := by
    rw [sp4_split, hDstSp, hSrcSp] at hMem
    exact sep_ac (by dsimp only [frMain, pSpB8, pDstMid0, pDst9, pDst10, pSrcMid, pSrc9, pSrc0]
                     ac_rfl) hMem
  obtain ⟨kPre, st20, hBPre, hLPre, hPc20, hRa20, hSp20, hA2_20, hA3_20, hA4_20, hA6_20, hA7_20,
    hT3_20, hT4_20, hT5_20, hT6_20, hCal20, hD20⟩ :=
    mc_to3_pre env st frMain spBase dstBase srcBase ra stackW dstInit srcW hPc hSp hA0 hA1 hA2 hRa
      hSpAl hSpWrap hDstAl hDstWrap hSrcAl hSrcWrap hMemPre
  let bsSp8 : Nat → UInt8 := fun j =>
    match j with | 0 => 0 | 1 => wordBytes srcW 1 | 2 => wordBytes srcW 2 | _ => wordBytes srcW 3
  let pSp8' := (CryptoRegionV2.word (spBase + 8#32) 1 (fun _ => bytesWord bsSp8 0)).asSep
  let dstB0' : Nat → UInt8 := fun j => if j == 3 then wordBytes srcW 0 else wordBytes dstInit j
  let pDst0' := (CryptoRegionV2.byte dstBase 4 dstB0').asSep
  let frLoop := pSp8' ⋆ pSp12' ⋆ pSpB8 ⋆ pDst0' ⋆ pSrc0 ⋆ pDst9 ⋆ pDst10 ⋆ pSrc9 ⋆ frame
  have hDst4Nat : (dstBase + 4#32).toNat = dstBase.toNat + 4 := by
    rw [BitVec.toNat_add, show (4#32 : BitVec 32).toNat = 4 from rfl, Nat.mod_eq_of_lt (by omega)]
  have hD20L : st20.mach.data.dmem =⋆ pDstMid0 ⋆ pSrcMid ⋆ frLoop := by
    change st20.mach.data.dmem =⋆ pSp8' ⋆ pSp12' ⋆ pSpB8 ⋆ pDst0' ⋆ pSrc0 ⋆ frMain at hD20
    exact sep_ac (by dsimp only [frMain, frLoop]; ac_rfl) hD20
  obtain ⟨kLoop, st21, hBLoop, hLLoop, hPc21, hRa21, hSp21, _, hA2_21, hA3_21, hA4_21, hA6_21,
    hA7_21, hCal21, hT0_21, hT1_21, hT2_21, hD21⟩ :=
    mc_unaligned_loop env frLoop (dstBase + 4#32) srcBase 8 8 24 (by decide) (Or.inl ⟨rfl, rfl⟩)
      (fun i => dstInit (1 + i)) srcW (bytesWord bsSp8 0)
      (by rw [hDst4Nat]; omega) (by rw [hDst4Nat]; omega) hSrcAl (by omega) st20 hPc20
      hT6_20 hT5_20 hT4_20 hA6_20 hT3_20
      (hA3_20.trans (by rw [BitVec.add_assoc]; rfl)) hD20L
  let loopW : Nat → BitVec 32 := fun i =>
    (if i = 0 then bytesWord bsSp8 0 else srcW i).ushiftRight 8 ||| (srcW (i + 1) <<< 24)
  let pLoopW := (CryptoRegionV2.word (dstBase + 4#32) 8 loopW).asSep
  let m21 : CryptoMemV2 :=
    ⟨.byte spBase 8 (wordBytes stackW),
     .byte (srcBase + 36#32) 4 (wordBytes (fun i => srcW (9 + i))),
     .word (dstBase + 36#32) 1 (fun i => dstInit (9 + i)), .empty, .empty, .empty⟩
  let midW : Nat → BitVec 32 := fun i => (srcW i).ushiftRight 8 ||| (srcW (i + 1) <<< 24)
  let fr21 := pLoopW ⋆ pSrcMid ⋆ pSp8' ⋆ pSp12' ⋆ pDst0' ⋆ pSrc0 ⋆ pDst10 ⋆ frame
  have hVDst9 : (CryptoRegionV2.word (dstBase + 36#32) 1 (fun i => dstInit (9 + i))).Valid :=
    word1_valid_add 36 _ hDstAl (by decide) (by omega)
  have hVSrc9 : (CryptoRegionV2.byte (srcBase + 36#32) 4
      (wordBytes (fun i => srcW (9 + i)))).Valid := byte4_valid_add 36 _ (by omega)
  have hVSpB8 : (CryptoRegionV2.byte spBase 8 (wordBytes stackW)).Valid := by
    dsimp only [CryptoRegionV2.Valid]; omega
  have hM21 : m21.Matches fr21 st21.mach.data.dmem := by
    change st21.mach.data.dmem =⋆ pLoopW ⋆ pSrcMid ⋆ frLoop at hD21
    exact cryptoMemV2_mk3_matches hVSpB8 hVSrc9 hVDst9
      (sep_ac (by change pLoopW ⋆ pSrcMid ⋆ frLoop = pSpB8 ⋆ pSrc9 ⋆ pDst9 ⋆ fr21
                  dsimp only [frLoop, fr21]; ac_rfl) hD21)
  have hCal21Eq := hCal21.trans hCal20
  let r21 : CryptoRegsV2 := mkCryptoRegsV2 st21.mach.data.regs
    [(.sp, .ptr 0 spBase 0#32), (.a2, .val 1#32), (.s0, .val (srcBase + 1#32)),
     (.t0, .val (srcW 8)), (.t1, .ptr 2 (dstBase + 36#32) 0#32),
     (.t2, .ptr 1 (srcBase + 36#32) (-4#32)), (.a3, .val (dstBase + 40#32)),
     (.a4, .val 36#32), (.a6, .val 8#32), (.a7, .val 39#32)]
  have hAg21 : r21.agrees m21 st21.mach.data.regs := by
    apply mkCryptoRegsV2_agrees; intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by simp, (hSp21.trans hSp20).trans (BitVec.add_zero spBase).symm, rfl⟩
    · exact ⟨by simp, hA2_21.trans hA2_20, trivial⟩
    · exact ⟨by simp, congrArg CurveCal12.s0 hCal21Eq, trivial⟩
    · exact ⟨by simp, hT0_21, trivial⟩
    · exact ⟨by simp, hT1_21.trans (by
        dsimp only [RVal.eval]; rw [BitVec.add_assoc, BitVec.add_zero]; rfl), rfl⟩
    · exact ⟨by simp, hT2_21.trans (by dsimp only [RVal.eval]; rw [BitVec.add_assoc]; rfl), rfl⟩
    · exact ⟨by simp, hA3_21.trans hA3_20, trivial⟩
    · exact ⟨by simp, hA4_21.trans hA4_20, trivial⟩
    · exact ⟨by simp, hA6_21.trans hA6_20, trivial⟩
    · exact ⟨by simp, hA7_21.trans hA7_20, trivial⟩
  let spB8_22 : Nat → UInt8 := fun j =>
    if j == 2 then 0 else if j == 4 then 0 else wordBytes stackW j
  let m22 : CryptoMemV2 :=
    ⟨.byte spBase 8 spB8_22, .byte (srcBase + 36#32) 4 (wordBytes (fun i => srcW (9 + i))),
     .word (dstBase + 36#32) 1 (fun i => dstInit (9 + i)), .empty, .empty, .empty⟩
  obtain ⟨cs22, st22, hT22, hB22, hL22, hPc22, hR22, hM22⟩ :=
    run_mc_exact env tr_mc_lpost_f0 chk_mc_lpost_f0 hPc21 hAg21 hM21 0x60013f98#32 m22 rfl
  have hEq22 := Option.some.inj hT22
  obtain ⟨st23, hS23, hL23, hPc23, hR23, hD23⟩ := boot0Step_bne env hPc22 dec_br_3f98 (by decide)
  have hBr23 : (st22.mach.data.regs.get .a2 == st22.mach.data.regs.get .a5) = true := by
    rw [evAg hR22 .a2 (by rw [← hEq22]; try rfl),
        evAg hR22 .a5 (by rw [← hEq22]; try rfl)]; rfl
  simp only [bne, hBr23, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hPc23
  obtain ⟨cs24, st24, hT24, hB24, hL24, hPc24, hR24, hM24⟩ :=
    run_mc_exact env tr_mc_f1_to3 chk_mc_f1_to3 hPc23 (by rw [hR23]; exact hR22)
      (by rw [hD23]; exact hM22) 0x60013fbe#32 m22 (by rw [← hEq22]; try rfl)
  rw [← hEq22] at hT24; have hEq24 := Option.some.inj hT24
  obtain ⟨st25, hS25, hL25, hPc25, hR25, hD25⟩ := boot0Step_bne env hPc24 dec_br_3fbe (by decide)
  have hBr25 : (st24.mach.data.regs.get .a1 == st24.mach.data.regs.get .x0) = false := by
    rw [evAg hR24 .a1 (v := (srcBase + 1#32) &&& 1#32) (by rw [← hEq24]; try rfl),
        evAg hR24 .x0 (by rw [← hEq24]; try rfl),
        aligned4_add_odd_and1 hSrcAl (by decide)]; rfl
  simp only [bne, hBr25, Bool.not_false, ↓reduceIte] at hPc25
  let spB8F : Nat → UInt8 := fun j =>
    if j == 4 then wordBytes (fun i => srcW (9 + i)) 0 else spB8_22 j
  let w9Raw : BitVec 32 :=
    (srcW 8).ushiftRight 8 ||| ((0#32 ||| (((0 : UInt8).toBitVec.zeroExtend 32 <<< 16) |||
      (wordBytes (fun i => srcW (9 + i)) 0).toBitVec.zeroExtend 32)) <<< 24)
  have hW9Eq : w9Raw = midW 8 := by
    have hB0 : (wordBytes (fun i => srcW (9 + i)) 0).toBitVec.zeroExtend 32 = srcW 9 &&& 0xff#32 :=
      (wordBytes_shr_and (fun i => srcW (9 + i)) 0).1
    dsimp only [w9Raw, midW]
    rw [hB0, show ((0 : UInt8).toBitVec.zeroExtend 32 <<< 16) = 0#32 from rfl,
        BitVec.zero_or, BitVec.zero_or, bv32_and_ff_shl24]
  let m26 : CryptoMemV2 :=
    ⟨.byte spBase 8 spB8F, .byte (srcBase + 36#32) 4 (wordBytes (fun i => srcW (9 + i))),
     .word (dstBase + 36#32) 1 (fun j => if j == 0 then w9Raw else dstInit (9 + j)),
     .empty, .empty, .empty⟩
  obtain ⟨cs26, st26, hT26, hB26, hL26, hPc26, hR26, hM26⟩ :=
    run_mc_exact env tr_mc_f2 chk_mc_f2 hPc25 (by rw [hR25]; exact hR24)
      (by rw [hD25]; exact hM24) 0x60013ffe#32 m26 (by
        have hU := u8_zext_trunc_id (wordBytes (fun i => srcW (9 + i)) 0)
        rw [← hEq24]; dsimp only [tr_mc_f2, m26, m22, spB8F, spB8_22, w9Raw]; rw [← hU]; rfl)
  rw [← hEq24] at hT26; have hEq26 := Option.some.inj hT26
  obtain ⟨st27, hS27, hL27, hPc27, hR27, hD27⟩ := boot0Step_bltu env hPc26 dec_br_3ffe (by decide)
  have hBr27 : (st26.mach.data.regs.get .a3).ult (st26.mach.data.regs.get .a4) = true := by
    rw [evAg hR26 .a3 (v := dstBase + 40#32) (by rw [← hEq26]; try rfl),
        evAg hR26 .a4 (v := (dstBase + 40#32) + (39#32 &&& 3#32)) (by rw [← hEq26]; try rfl),
        BitVec.add_assoc, show (40#32 + (39#32 &&& 3#32) : BitVec 32) = 43#32 from rfl,
        BitVec.ult, BitVec.toNat_add, BitVec.toNat_add,
        show (40#32 : BitVec 32).toNat = 40 from rfl, show (43#32 : BitVec 32).toNat = 43 from rfl,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    exact decide_eq_true (by omega)
  simp only [hBr27, ↓reduceIte] at hPc27
  have hVSp12 : (CryptoRegionV2.word (spBase + 12#32) 1
      (fun j => if j == 0 then rf0.get .s0 else stackW (3 + j))).Valid :=
    word1_valid_add 12 _ hSpAl (by decide) (by omega)
  have hVDst10 : (CryptoRegionV2.byte (dstBase + 40#32) 4
      (wordBytes (fun i => dstInit (10 + i)))).Valid := byte4_valid_add 40 _ (by omega)
  let m27 : CryptoMemV2 :=
    ⟨.byte (dstBase + 40#32) 4 (wordBytes (fun i => dstInit (10 + i))),
     .byte (srcBase + 36#32) 4 (wordBytes (fun i => srcW (9 + i))),
     .word (spBase + 12#32) 1 (fun j => if j == 0 then rf0.get .s0 else stackW (3 + j)),
     .empty, .empty, .empty⟩
  let pSpB8F := (CryptoRegionV2.byte spBase 8 spB8F).asSep
  let pDst9' := (CryptoRegionV2.word (dstBase + 36#32) 1 (fun _ => midW 8)).asSep
  let fr27 := pSpB8F ⋆ pDst9' ⋆ pLoopW ⋆ pSrcMid ⋆ pSp8' ⋆ pDst0' ⋆ pSrc0 ⋆ frame
  have hM27 : m27.Matches fr27 st27.mach.data.dmem := by
    rw [hD27]; have hSep := (cryptoMemV2_mk3_unmatch hM26).2.2.2
    rw [wordRegionV2_congr (dstBase + 36#32) 1 _ (fun _ => midW 8)
        (fun j hj => by have : j = 0 := (by omega); subst this; exact hW9Eq)] at hSep
    change st26.mach.data.dmem =⋆ pSpB8F ⋆ pSrc9 ⋆ pDst9' ⋆ fr21 at hSep
    exact cryptoMemV2_mk3_matches hVDst10 hVSrc9 hVSp12
      (sep_ac (by change pSpB8F ⋆ pSrc9 ⋆ pDst9' ⋆ fr21 = pDst10 ⋆ pSrc9 ⋆ pSp12' ⋆ fr27
                  dsimp only [fr21, fr27]; ac_rfl) hSep)
  let r27 : CryptoRegsV2 := mkCryptoRegsV2 st27.mach.data.regs
    [(.a3, .ptr 0 (dstBase + 40#32) 0#32), (.a1, .ptr 1 (srcBase + 36#32) 1#32),
     (.a2, .val 3#32), (.sp, .ptr 2 (spBase + 12#32) (-12#32))]
  have hAg27 : r27.agrees m27 st27.mach.data.regs := by
    apply mkCryptoRegsV2_agrees; intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact ⟨by simp, by rw [hR27]; exact (evAg hR26 .a3
        (v := dstBase + 40#32) (by rw [← hEq26]; try rfl)).trans (BitVec.add_zero _).symm, rfl⟩
    · exact ⟨by simp, by rw [hR27]; exact (evAg hR26 .a1
        (v := (srcBase + 1#32) + 36#32) (by rw [← hEq26]; try rfl)).trans (by
          dsimp only [RVal.eval]; rw [BitVec.add_assoc, BitVec.add_assoc]; rfl), rfl⟩
    · exact ⟨by simp, by rw [hR27]; exact evAg hR26 .a2 (by rw [← hEq26]; try rfl), trivial⟩
    · exact ⟨by simp, by rw [hR27]; exact (evAg hR26 .sp
        (v := spBase + 0#32) (by rw [← hEq26]; try rfl)).trans (by
          dsimp only [RVal.eval]; rw [BitVec.add_zero, BitVec.add_assoc]; simp), rfl⟩
  let dstB10_1 : Nat → UInt8 := fun j =>
    if j == 0 then wordBytes (fun i => srcW (9 + i)) 1 else wordBytes (fun i => dstInit (10 + i)) j
  let dstB10_2 : Nat → UInt8 := fun j =>
    if j == 1 then wordBytes (fun i => srcW (9 + i)) 2 else dstB10_1 j
  let dstB10' : Nat → UInt8 := fun j =>
    if j == 2 then wordBytes (fun i => srcW (9 + i)) 3 else dstB10_2 j
  let mkMT (b : Nat → UInt8) : CryptoMemV2 :=
    ⟨.byte (dstBase + 40#32) 4 b, .byte (srcBase + 36#32) 4 (wordBytes (fun i => srcW (9 + i))),
     .word (spBase + 12#32) 1 (fun j => if j == 0 then rf0.get .s0 else stackW (3 + j)),
     .empty, .empty, .empty⟩
  obtain ⟨cs28, st28, hT28, hB28, hL28, hPc28, hR28, hM28⟩ :=
    run_mc_exact env tr_mc_tbody chk_mc_tbody hPc27 hAg27 hM27 0x60013eec#32 (mkMT dstB10_1) (by
      have hU := u8_zext_trunc_id (wordBytes (fun i => srcW (9 + i)) 1)
      dsimp only [tr_mc_tbody, mkMT, m27, r27, dstB10_1]; rw [← hU]; rfl)
  have hEq28 := Option.some.inj hT28
  obtain ⟨st29, hS29, hL29, hPc29, hR29, hD29⟩ := boot0Step_bne env hPc28 dec_br_3eec (by decide)
  have hBr29 : (st28.mach.data.regs.get .a2 == st28.mach.data.regs.get .x0) = false := by
    rw [evAg hR28 .a2 (by rw [← hEq28]; try rfl),
        evAg hR28 .x0 (by rw [← hEq28]; try rfl)]; rfl
  simp only [bne, hBr29, Bool.not_false, ↓reduceIte] at hPc29
  obtain ⟨cs30, st30, hT30, hB30, hL30, hPc30, hR30, hM30⟩ :=
    run_mc_exact env tr_mc_tbody chk_mc_tbody hPc29 (by rw [hR29]; exact hR28)
      (by rw [hD29]; exact hM28) 0x60013eec#32 (mkMT dstB10_2) (by
        have hU := u8_zext_trunc_id (wordBytes (fun i => srcW (9 + i)) 2)
        rw [← hEq28]; dsimp only [tr_mc_tbody, mkMT, dstB10_2]; rw [← hU]; rfl)
  rw [← hEq28] at hT30; have hEq30 := Option.some.inj hT30
  obtain ⟨st31, hS31, hL31, hPc31, hR31, hD31⟩ := boot0Step_bne env hPc30 dec_br_3eec (by decide)
  have hBr31 : (st30.mach.data.regs.get .a2 == st30.mach.data.regs.get .x0) = false := by
    rw [evAg hR30 .a2 (by rw [← hEq30]; try rfl),
        evAg hR30 .x0 (by rw [← hEq30]; try rfl)]; rfl
  simp only [bne, hBr31, Bool.not_false, ↓reduceIte] at hPc31
  obtain ⟨cs32, st32, hT32, hB32, hL32, hPc32, hR32, hM32⟩ :=
    run_mc_exact env tr_mc_tbody chk_mc_tbody hPc31 (by rw [hR31]; exact hR30)
      (by rw [hD31]; exact hM30) 0x60013eec#32 (mkMT dstB10') (by
        have hU := u8_zext_trunc_id (wordBytes (fun i => srcW (9 + i)) 3)
        rw [← hEq30]; dsimp only [tr_mc_tbody, mkMT, dstB10']; rw [← hU]; rfl)
  rw [← hEq30] at hT32; have hEq32 := Option.some.inj hT32
  obtain ⟨st33, hS33, hL33, hPc33, hR33, hD33⟩ := boot0Step_bne env hPc32 dec_br_3eec (by decide)
  have hBr33 : (st32.mach.data.regs.get .a2 == st32.mach.data.regs.get .x0) = true := by
    rw [evAg hR32 .a2 (by rw [← hEq32]; try rfl),
        evAg hR32 .x0 (by rw [← hEq32]; try rfl)]; rfl
  simp only [bne, hBr33, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hPc33
  obtain ⟨cs34, st34, hT34, hB34, hL34, hPc34, hR34, hM34⟩ :=
    run_mc_exact env tr_mc_epi chk_mc_epi hPc33 (by rw [hR33]; exact hR32)
      (by rw [hD33]; exact hM32) 0x60013ef2#32 (mkMT dstB10') (by rw [← hEq32]; try rfl)
  rw [← hEq32] at hT34; have hEq34 := Option.some.inj hT34
  have hRa34 : st34.mach.data.regs.get .ra = ra := by
    rw [evAg hR34 .ra (by rw [← hEq34]; try rfl), hR27]
    exact (evAg hR26 .ra (by rw [← hEq26]; try rfl)).trans (hRa21.trans hRa20)
  obtain ⟨st35, hRet, hL35, hPc35, hR35, hD35⟩ := boot0Step_ret env hPc34 hRa34 hRaAl dec_ret_3ef2
  let stageW : Nat → BitVec 32 := fun i =>
    if i = 0 then bytesWord dstB0' 0 else if i < 10 then midW (i - 1) else bytesWord dstB10' 0
  obtain ⟨stSp3, hGSp3⟩ := glue2 (b := spBase) (n1 := 2) (n2 := 1)
    (bytesWord spB8F) (fun _ => bytesWord bsSp8 0) (by decide)
  obtain ⟨stackW', hGSp4⟩ := glue2 (b := spBase) (n1 := 3) (n2 := 1) stSp3
    (fun j => if j == 0 then rf0.get .s0 else stackW (3 + j)) (by decide)
  have hStageAsSep : (CryptoRegionV2.word dstBase 11 stageW).asSep =
      pDst0' ⋆ pLoopW ⋆ pDst9' ⋆ (CryptoRegionV2.byte (dstBase + 40#32) 4 dstB10').asSep := by
    rw [wordRegionV2_split_at dstBase 1 10 stageW (by decide),
        wordRegionV2_split_at (dstBase + BitVec.ofNat 32 (4 * 1)) 8 2
          (fun i => stageW (1 + i)) (by decide),
        wordRegionV2_split_at (dstBase + BitVec.ofNat 32 (4 * 1) + BitVec.ofNat 32 (4 * 8)) 1 1
          (fun i => stageW (1 + (8 + i))) (by decide)]
    rw [show BitVec.ofNat 32 (4 * 1) = 4#32 from rfl,
        show dstBase + 4#32 + BitVec.ofNat 32 (4 * 8) = dstBase + 36#32 by
          rw [BitVec.add_assoc]; rfl,
        show dstBase + 36#32 + 4#32 = dstBase + 40#32 by rw [BitVec.add_assoc]; rfl,
        byteRegionV2_eq_wordRegionV2 (dstBase + 40#32) 1 dstB10']
    rw [wordRegionV2_congr dstBase 1 stageW (bytesWord dstB0') (fun j hj => by
          have : j = 0 := (by omega); subst this; rfl),
        wordRegionV2_congr (dstBase + 4#32) 8 (fun i => stageW (1 + i)) loopW (fun i hi => by
          dsimp only [stageW, midW, loopW]
          simp only [show ¬(1 + i = 0) by omega, show 1 + i < 10 by omega, ↓reduceIte,
                     show 1 + i - 1 = i by omega]
          by_cases h0 : i = 0
          · subst h0; simp only [↓reduceIte]; rw [← bytesWord_0_b1_b2_b3_shr8]; rfl
          · simp [h0]),
        wordRegionV2_congr (dstBase + 36#32) 1 (fun i => stageW (1 + (8 + i))) (fun _ => midW 8)
          (fun i hi => by have : i = 0 := (by omega); subst this; rfl),
        wordRegionV2_congr (dstBase + 40#32) 1 (fun i => stageW (1 + (8 + (1 + i))))
          (bytesWord dstB10') (fun i hi => by have : i = 0 := (by omega); subst this; rfl)]
    rw [← byteRegionV2_eq_wordRegionV2 dstBase 1 dstB0']
    change pDst0' ⋆ ((pLoopW ⋆ (pDst9' ⋆ _))) = _; ac_rfl
  have hD35Final : st35.mach.data.dmem =⋆
      (CryptoRegionV2.word spBase 4 stackW').asSep ⋆
      (CryptoRegionV2.word dstBase 11 stageW).asSep ⋆
      (CryptoRegionV2.word srcBase 10 srcW).asSep ⋆ frame := by
    have hSep := (cryptoMemV2_mk3_unmatch hM34).2.2.2
    rw [hD35, ← hGSp4, ← hGSp3, ← byteRegionV2_eq_wordRegionV2 spBase 2 spB8F,
        hStageAsSep, hSrcSp,
        show BitVec.ofNat 32 (4 * 2) = 8#32 from rfl,
        show BitVec.ofNat 32 (4 * 3) = 12#32 from rfl]
    change st34.mach.data.dmem =⋆ _ ⋆ pSrc9 ⋆ pSp12' ⋆ fr27 at hSep
    change st34.mach.data.dmem =⋆ ((pSpB8F ⋆ pSp8') ⋆ pSp12') ⋆
      (pDst0' ⋆ pLoopW ⋆ pDst9' ⋆ _) ⋆ (pSrc0 ⋆ pSrcMid ⋆ pSrc9) ⋆ frame
    exact sep_ac (by dsimp only [fr27]; ac_rfl) hSep
  have hShifted : Shifted3Words srcW stageW := by
    refine ⟨?_, ?_, ?_⟩
    · dsimp only [stageW, bytesWord, dstB0']; simp only [wordBytes, Nat.zero_div, Nat.zero_mod]
      exact bytesWord_b0_top _ _ _ (srcW 0)
    · intro k hk; dsimp only [stageW, midW]
      simp [show k + 1 < 10 by omega]
    · dsimp only [stageW, bytesWord, dstB10', dstB10_2, dstB10_1]; simp only [wordBytes]
      exact bytesWord_tail3_and24 (srcW 9) _
  have hCal35 : cal12OfRf st35.mach.data.regs = cal12OfRf rf0 := by
    rw [hR35]
    have h26 := (c12Ag hR26 (by rw [← hEq26]; try rfl)).trans
      (c12S0 (srcBase + 1#32) hCal21Eq)
    exact (c12Ag hR34 (by rw [← hEq34]; try rfl)).trans
      (by rw [hR27]; exact c12S0 (rf0.get .s0) h26)
  refine ⟨_, st35, stackW', stageW,
    (((((((hBPre.trans hBLoop).trans hB22).trans (boot0Steps_one hS23)).trans hB24).trans
      (boot0Steps_one hS25)).trans hB26).trans (boot0Steps_one hS27)).trans
      ((((((hB28.trans (boot0Steps_one hS29)).trans hB30).trans (boot0Steps_one hS31)).trans
        hB32).trans (boot0Steps_one hS33)).trans (hB34.trans (boot0Steps_one hRet))),
    hL35.trans (hL34.trans (hL33.trans (hL32.trans (hL31.trans (hL30.trans (hL29.trans (hL28.trans
      (hL27.trans (hL26.trans (hL25.trans (hL24.trans (hL23.trans (hL22.trans
      (hLLoop.trans hLPre)))))))))))))),
    hPc35, by rw [hR35]; exact (evAg hR34 .sp
                (v := (spBase + 12#32) + (-12#32 + 16#32)) (by rw [← hEq34]; try rfl)).trans
                (by rw [BitVec.add_assoc]; rfl),
    curveCalleeRegs_of_cal12_eq hCal35, hD35Final, hShifted⟩

/-- Phase 1 of `memcpy(dstBase, srcBase + 3, 40)`: entry through `0x6001_3f2e`. -/
private theorem mc_from3_pre (env : MmioEnv 32)
    (st : MmioState 32) (frMain : Mem 32 → Prop)
    (spBase dstBase srcBase ra : BitVec 32) (stackW stageW : Nat → BitVec 32)
    (hPc : st.mach.pc = pc64 PC_MEMCPY)
    (hSp : st.mach.data.regs.get .sp = spBase + 16#32)
    (hA0 : st.mach.data.regs.get .a0 = dstBase)
    (hA1 : st.mach.data.regs.get .a1 = srcBase + 3#32) (hA2 : st.mach.data.regs.get .a2 = 40#32)
    (hRa : st.mach.data.regs.get .ra = ra)
    (hSpAl : spBase.toNat % 4 = 0) (hSpWrap : spBase.toNat + 16 < 2 ^ 32)
    (hDstAl : dstBase.toNat % 4 = 0) (hDstWrap : dstBase.toNat + 40 < 2 ^ 32)
    (hSrcAl : srcBase.toNat % 4 = 0) (hSrcWrap : srcBase.toNat + 44 < 2 ^ 32)
    (hMem : st.mach.data.dmem =⋆
      (CryptoRegionV2.word (spBase + 12#32) 1 (fun i => stackW (3 + i))).asSep ⋆
      (CryptoRegionV2.word (spBase + 8#32) 1 (fun i => stackW (2 + i))).asSep ⋆
      (CryptoRegionV2.byte spBase 8 (wordBytes stackW)).asSep ⋆
      (CryptoRegionV2.byte srcBase 4 (wordBytes stageW)).asSep ⋆ frMain) :
    let rf0 := st.mach.data.regs
    let spB8 : Nat → UInt8 := fun j => if j == 3 then wordBytes stageW 3 else 0
    ∃ (k : Nat) (st14 : MmioState 32),
      Boot0Steps env k st st14 ∧ st14.mmioLog = st.mmioLog ∧
      st14.mach.pc = pc64 0x60013f2e#32 ∧
      st14.mach.data.regs.get .ra = ra ∧ st14.mach.data.regs.get .sp = spBase ∧
      st14.mach.data.regs.get .a2 = 3#32 ∧ st14.mach.data.regs.get .a3 = dstBase + 40#32 ∧
      st14.mach.data.regs.get .a4 = 40#32 ∧ st14.mach.data.regs.get .a6 = 24#32 ∧
      st14.mach.data.regs.get .a7 = 40#32 ∧ st14.mach.data.regs.get .t3 = 8#32 ∧
      st14.mach.data.regs.get .t4 = bytesWord spB8 0 ∧
      st14.mach.data.regs.get .t5 = srcBase ∧ st14.mach.data.regs.get .t6 = dstBase ∧
      cal12OfRf st14.mach.data.regs = ⟨srcBase + 3#32, rf0.X9, rf0.X18, rf0.X19, rf0.X20, rf0.X21,
        rf0.X22, rf0.X23, rf0.X24, rf0.X25, rf0.X26, rf0.X27⟩ ∧
      (st14.mach.data.dmem =⋆
        (CryptoRegionV2.word (spBase + 8#32) 1 (fun _ => bytesWord spB8 0)).asSep ⋆
        (CryptoRegionV2.word (spBase + 12#32) 1
          (fun j => if j == 0 then rf0.get .s0 else stackW (3 + j))).asSep ⋆
        (CryptoRegionV2.byte spBase 8 (wordBytes stackW)).asSep ⋆
        (CryptoRegionV2.byte srcBase 4 (wordBytes stageW)).asSep ⋆ frMain) := by
  intro rf0 spB8
  let pSp12' := (CryptoRegionV2.word (spBase + 12#32) 1
    (fun j => if j == 0 then rf0.get .s0 else stackW (3 + j))).asSep
  let pSp8 := (CryptoRegionV2.word (spBase + 8#32) 1 (fun i => stackW (2 + i))).asSep
  let pSpB8 := (CryptoRegionV2.byte spBase 8 (wordBytes stackW)).asSep
  let pSrc0 := (CryptoRegionV2.byte srcBase 4 (wordBytes stageW)).asSep
  let frEntry := pSp8 ⋆ pSpB8 ⋆ pSrc0 ⋆ frMain
  obtain ⟨k4, st4, hB4, hL4, hPc4, hRa4, hSp4, hA0_4, hA1_4, hA2_4, hA6r, hT6r, hCal4, hD4⟩ :=
    mc_entry_pro_al env st frEntry spBase dstBase (srcBase + 3#32) ra stackW
      hPc hSp hA0 hA1 hA2 hRa hSpAl hSpWrap
      (sep_ac (by dsimp only [frEntry, pSp8, pSpB8, pSrc0]; ac_rfl) hMem)
  have hA6_4 : st4.mach.data.regs.get .a6 = 0#32 := hA6r.trans (aligned4_neg_and3 hDstAl)
  have hT6_4 : st4.mach.data.regs.get .t6 = dstBase :=
    hT6r.trans (by rw [aligned4_neg_and3 hDstAl, BitVec.add_zero])
  obtain ⟨st5, hS5, hL5, hPc5, hR5, hD5⟩ := boot0Step_bgeu env hPc4 dec_br_3e7e (by decide)
  have hBr5 : (st4.mach.data.regs.get .a0).ult (st4.mach.data.regs.get .t6) = false := by
    rw [hA0_4, hT6_4, BitVec.ult]; exact decide_eq_false (Nat.lt_irrefl _)
  simp only [hBr5, Bool.not_false, ↓reduceIte] at hPc5
  have hVSp8 : (CryptoRegionV2.word (spBase + 8#32) 1 (fun i => stackW (2 + i))).Valid :=
    word1_valid_add 8 _ hSpAl (by decide) (by omega)
  have hVSrc0 : (CryptoRegionV2.byte srcBase 4 (wordBytes stageW)).Valid := by
    dsimp only [CryptoRegionV2.Valid]; omega
  let fr5 := pSp12' ⋆ pSpB8 ⋆ frMain
  let m5 : CryptoMemV2 :=
    ⟨.word (spBase + 8#32) 1 (fun i => stackW (2 + i)),
     .byte srcBase 4 (wordBytes stageW), .empty, .empty, .empty, .empty⟩
  have hM5 : m5.Matches fr5 st5.mach.data.dmem :=
    cryptoMemV2_mk2_matches hVSp8 hVSrc0
      (by rw [hD5]; exact sep_ac (by dsimp only [frEntry, fr5, pSp12', pSp8, pSrc0]; ac_rfl) hD4)
  let r5 : CryptoRegsV2 := mkCryptoRegsV2 st5.mach.data.regs
    [(.a1, .val (srcBase + 3#32)), (.a2, .val 40#32), (.a6, .val 0#32), (.t6, .val dstBase)]
  have hAg5 : r5.agrees m5 st5.mach.data.regs := by
    apply mkCryptoRegsV2_agrees; intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact ⟨by simp, by rw [hR5]; exact hA1_4, trivial⟩
    · exact ⟨by simp, by rw [hR5]; exact hA2_4, trivial⟩
    · exact ⟨by simp, by rw [hR5]; exact hA6_4, trivial⟩
    · exact ⟨by simp, by rw [hR5]; exact hT6_4, trivial⟩
  obtain ⟨cs6, st6, hT6, hB6, hL6, hPc6, hR6, hM6⟩ :=
    run_mc_exact env tr_mc_mid chk_mc_mid hPc5 hAg5 hM5 0x60013eac#32 m5 rfl
  have hEq6 := Option.some.inj hT6
  have hA2_6 : st6.mach.data.regs.get .a2 = 3#32 :=
    (evAg hR6 .a2 (v := ((srcBase + 3#32) + 0#32) &&& 3#32)
      (by rw [← hEq6]; try rfl)).trans (by rw [BitVec.add_zero]; exact aligned4_add3_and3 hSrcAl)
  have hS0_6 : st6.mach.data.regs.get .s0 = srcBase + 3#32 :=
    (evAg hR6 .s0 (v := (srcBase + 3#32) + 0#32) (by rw [← hEq6]; try rfl)).trans
      (BitVec.add_zero _)
  have hA3_6 : st6.mach.data.regs.get .a3 = dstBase + 40#32 :=
    evAg hR6 .a3 (by rw [← hEq6]; try rfl)
  have hA4_6 : st6.mach.data.regs.get .a4 = 40#32 := evAg hR6 .a4 (by rw [← hEq6]; try rfl)
  have hA7_6 : st6.mach.data.regs.get .a7 = 40#32 := evAg hR6 .a7 (by rw [← hEq6]; try rfl)
  have hT6_6 : st6.mach.data.regs.get .t6 = dstBase := evAg hR6 .t6 (by rw [← hEq6]; try rfl)
  have hSp6 : st6.mach.data.regs.get .sp = spBase :=
    (evAg hR6 .sp (by rw [← hEq6]; try rfl)).trans (by rw [hR5]; exact hSp4)
  have hRa6 : st6.mach.data.regs.get .ra = ra :=
    (evAg hR6 .ra (by rw [← hEq6]; try rfl)).trans (by rw [hR5]; exact hRa4)
  have hCal6 : cal12OfRf st6.mach.data.regs = ⟨srcBase + 3#32, rf0.X9, rf0.X18, rf0.X19, rf0.X20,
      rf0.X21, rf0.X22, rf0.X23, rf0.X24, rf0.X25, rf0.X26, rf0.X27⟩ := by
    have h := c12Ag hR6 (by rw [← hEq6]; try rfl)
    rw [BitVec.add_zero] at h; exact h.trans (by rw [hR5]; exact c12S0 (srcBase + 3#32) hCal4)
  obtain ⟨st7, hS7, hL7, hPc7, hR7, hD7⟩ := boot0Step_bne env hPc6 dec_br_3eac (by decide)
  have hBr7 : (st6.mach.data.regs.get .a2 == st6.mach.data.regs.get .x0) = false := by
    rw [hA2_6, evAg hR6 .x0 (by rw [← hEq6]; try rfl)]; rfl
  simp only [bne, hBr7, Bool.not_false, ↓reduceIte] at hPc7
  have hD7Sep : st7.mach.data.dmem =⋆
      (CryptoRegionV2.word (spBase + 8#32) 1 (fun i => stackW (2 + i))).asSep ⋆ (pSrc0 ⋆ fr5) := by
    rw [hD7]; exact sep_ac (by dsimp only [pSrc0]; ac_rfl) (cryptoMemV2_mk2_unmatch hM6).2.2
  obtain ⟨kU01, st9, hBU01, hLU01, hPc9, hSp9, hA2_9, hT0_9, hT2_9, hRa9r, hA3_9r, hA4_9r,
    hA7_9r, hT6_9r, hCal9r, hD9⟩ :=
    mc_u01_step env st7 (pSrc0 ⋆ fr5) spBase 3#32 1#32 (fun i => stackW (2 + i))
      (Or.inr ⟨rfl, rfl⟩) hPc7 (by rw [hR7]; exact hSp6) (by rw [hR7]; exact hA2_6)
      hSpAl hSpWrap hD7Sep
  have hCal9 : cal12OfRf st9.mach.data.regs = cal12OfRf st6.mach.data.regs := by rw [hCal9r, hR7]
  have hRa9 : st9.mach.data.regs.get .ra = ra := hRa9r.trans (by rw [hR7]; exact hRa6)
  have hA3_9 : st9.mach.data.regs.get .a3 = dstBase + 40#32 :=
    hA3_9r.trans (by rw [hR7]; exact hA3_6)
  have hA4_9 : st9.mach.data.regs.get .a4 = 40#32 := hA4_9r.trans (by rw [hR7]; exact hA4_6)
  have hA7_9 : st9.mach.data.regs.get .a7 = 40#32 := hA7_9r.trans (by rw [hR7]; exact hA7_6)
  have hT6_9 : st9.mach.data.regs.get .t6 = dstBase := hT6_9r.trans (by rw [hR7]; exact hT6_6)
  let m9 : CryptoMemV2 :=
    ⟨.byte (spBase + 8#32) 4 (fun _ => 0),
     .byte srcBase 4 (wordBytes stageW), .empty, .empty, .empty, .empty⟩
  have hM9 : m9.Matches fr5 st9.mach.data.dmem :=
    cryptoMemV2_mk2_matches (byte4_valid_add 8 _ (by omega)) hVSrc0
      (sep_ac (by dsimp only [pSrc0]; ac_rfl) hD9)
  let m10 : CryptoMemV2 :=
    ⟨.byte (spBase + 8#32) 4 spB8, .byte srcBase 4 (wordBytes stageW),
     .empty, .empty, .empty, .empty⟩
  let r9 : CryptoRegsV2 := mkCryptoRegsV2 st9.mach.data.regs
    [(.s0, .ptr 1 srcBase 3#32), (.t0, .ptr 0 (spBase + 8#32) 3#32), (.t2, .val 1#32)]
  have hAg9 : r9.agrees m9 st9.mach.data.regs := by
    apply mkCryptoRegsV2_agrees; intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact ⟨by simp, (congrArg CurveCal12.s0 hCal9).trans hS0_6, rfl⟩
    · exact ⟨by simp, hT0_9, rfl⟩
    · exact ⟨by simp, hT2_9, trivial⟩
  obtain ⟨cs10, st10, hT10, hB10, hL10, hPc10, hR10, hM10⟩ := run_mc_exact env tr_mc_u2 chk_mc_u2
    hPc9 hAg9 hM9 0x60013f66#32 m10 (by
      have hU := u8_zext_trunc_id (wordBytes stageW 3)
      dsimp only [tr_mc_u2, m10, m9, r9, spB8]; rw [← hU]; rfl)
  have hEq10 := Option.some.inj hT10
  obtain ⟨st11, hS11, hL11, hPc11, hR11, hD11⟩ := boot0Step_beq env hPc10 dec_br_3f66 (by decide)
  have hBr11 : (st10.mach.data.regs.get .a5 == st10.mach.data.regs.get .x0) = true := by
    rw [evAg hR10 .a5 (by rw [← hEq10]; try rfl),
        evAg hR10 .x0 (by rw [← hEq10]; try rfl)]; rfl
  simp only [hBr11, ↓reduceIte] at hPc11
  let m11 : CryptoMemV2 :=
    ⟨.word (spBase + 8#32) 1 (fun _ => bytesWord spB8 0), .empty, .empty, .empty, .empty, .empty⟩
  let fr11 := pSp12' ⋆ pSpB8 ⋆ pSrc0 ⋆ frMain
  have hM11 : m11.Matches fr11 st11.mach.data.dmem := by
    rw [hD11]; refine cryptoMemV2_mk1_matches ⟨hVSp8.1, hVSp8.2⟩ ?_
    have hSep := (cryptoMemV2_mk2_unmatch hM10).2.2
    rw [byteRegionV2_eq_wordRegionV2 (spBase + 8#32) 1 spB8,
        wordRegionV2_congr (spBase + 8#32) 1 (bytesWord spB8) (fun _ => bytesWord spB8 0)
          (fun j hj => by have : j = 0 := (by omega); subst this; rfl)] at hSep
    exact sep_ac (by dsimp only [fr11, fr5, pSrc0]; ac_rfl) hSep
  have hCal11 : cal12OfRf st11.mach.data.regs = ⟨srcBase + 3#32, rf0.X9, rf0.X18, rf0.X19, rf0.X20,
      rf0.X21, rf0.X22, rf0.X23, rf0.X24, rf0.X25, rf0.X26, rf0.X27⟩ := by
    rw [hR11]
    exact (c12Ag hR10 (by rw [← hEq10]; try rfl)).trans
      (c12S0 (srcBase + 3#32) (hCal9.trans hCal6))
  have hSp11 : st11.mach.data.regs.get .sp = spBase := by
    rw [hR11]; exact (evAg hR10 .sp (by rw [← hEq10]; try rfl)).trans hSp9
  have hRa11 : st11.mach.data.regs.get .ra = ra := by
    rw [hR11]; exact (evAg hR10 .ra (by rw [← hEq10]; try rfl)).trans hRa9
  have hA2_11 : st11.mach.data.regs.get .a2 = 3#32 := by
    rw [hR11]; exact (evAg hR10 .a2 (by rw [← hEq10]; try rfl)).trans hA2_9
  have hA3_11 : st11.mach.data.regs.get .a3 = dstBase + 40#32 := by
    rw [hR11]; exact (evAg hR10 .a3 (by rw [← hEq10]; try rfl)).trans hA3_9
  have hA4_11 : st11.mach.data.regs.get .a4 = 40#32 := by
    rw [hR11]; exact (evAg hR10 .a4 (by rw [← hEq10]; try rfl)).trans hA4_9
  have hA7_11 : st11.mach.data.regs.get .a7 = 40#32 := by
    rw [hR11]; exact (evAg hR10 .a7 (by rw [← hEq10]; try rfl)).trans hA7_9
  have hT6_11 : st11.mach.data.regs.get .t6 = dstBase := by
    rw [hR11]; exact (evAg hR10 .t6 (by rw [← hEq10]; try rfl)).trans hT6_9
  have hS0_11 : st11.mach.data.regs.get .s0 = srcBase + 3#32 := congrArg CurveCal12.s0 hCal11
  let r11 : CryptoRegsV2 := mkCryptoRegsV2 st11.mach.data.regs
    [(.sp, .ptr 0 (spBase + 8#32) (-8#32)), (.a2, .val 3#32),
     (.t6, .val dstBase), (.s0, .val (srcBase + 3#32))]
  have hAg11 : r11.agrees m11 st11.mach.data.regs := by
    apply mkCryptoRegsV2_agrees; intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact ⟨by simp, hSp11.trans (by dsimp only [RVal.eval]; rw [BitVec.add_assoc]; simp), rfl⟩
    · exact ⟨by simp, hA2_11, trivial⟩
    · exact ⟨by simp, hT6_11, trivial⟩
    · exact ⟨by simp, hS0_11, trivial⟩
  obtain ⟨cs12, st12, hT12, hB12, hL12, hPc12, hR12, hM12⟩ :=
    run_mc_exact env tr_mc_u4_from3 chk_mc_u4_from3 hPc11 hAg11 hM11 0x60013f22#32 m11 rfl
  have hEq12 := Option.some.inj hT12
  obtain ⟨st13, hS13, hL13, hPc13, hR13, hD13⟩ := boot0Step_bgeu env hPc12 dec_br_3f22 (by decide)
  have hBr13 : (st12.mach.data.regs.get .a5).ult (st12.mach.data.regs.get .a3) = true := by
    rw [evAg hR12 .a5 (v := dstBase + 4#32) (by rw [← hEq12]; try rfl),
        evAg hR12 .a3 (v := st11.mach.data.regs.get .a3) (by rw [← hEq12]; try rfl),
        hA3_11, BitVec.ult, BitVec.toNat_add, BitVec.toNat_add,
        show (4#32 : BitVec 32).toNat = 4 from rfl, show (40#32 : BitVec 32).toNat = 40 from rfl,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    exact decide_eq_true (by omega)
  simp only [hBr13, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hPc13
  obtain ⟨cs14, st14, hT14, hB14, hL14, hPc14, hR14, hM14⟩ :=
    run_mc_exact env tr_mc_lpre chk_mc_lpre hPc13 (by rw [hR13]; exact hR12)
      (by rw [hD13]; exact hM12) 0x60013f2e#32 m11 (by rw [← hEq12]; try rfl)
  rw [← hEq12] at hT14; have hEq14 := Option.some.inj hT14
  refine ⟨_, st14,
    ((((((((hB4.trans (boot0Steps_one hS5)).trans hB6).trans (boot0Steps_one hS7)).trans
      hBU01).trans hB10).trans (boot0Steps_one hS11)).trans hB12).trans
      (boot0Steps_one hS13)).trans hB14,
    hL14.trans (hL13.trans (hL12.trans (hL11.trans (hL10.trans (hLU01.trans
      (hL7.trans (hL6.trans (hL5.trans hL4)))))))),
    hPc14,
    (evAg hR14 .ra (by rw [← hEq14]; try rfl)).trans hRa11,
    (evAg hR14 .sp (v := (spBase + 8#32) + (-8#32)) (by rw [← hEq14]; try rfl)).trans
      (by rw [BitVec.add_assoc]; simp),
    evAg hR14 .a2 (by rw [← hEq14]; try rfl),
    (evAg hR14 .a3 (by rw [← hEq14]; try rfl)).trans hA3_11,
    (evAg hR14 .a4 (by rw [← hEq14]; try rfl)).trans hA4_11,
    evAg hR14 .a6 (by rw [← hEq14]; try rfl),
    (evAg hR14 .a7 (by rw [← hEq14]; try rfl)).trans hA7_11,
    evAg hR14 .t3 (by rw [← hEq14]; try rfl),
    evAg hR14 .t4 (by rw [← hEq14]; try rfl),
    (evAg hR14 .t5 (v := (srcBase + 3#32) - 3#32) (by rw [← hEq14]; try rfl)).trans
      (by rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]; simp),
    evAg hR14 .t6 (by rw [← hEq14]; try rfl),
    (c12Ag hR14 (by rw [← hEq14]; try rfl)).trans
      (c12S0 (srcBase + 3#32) hCal11),
    sep_ac (by dsimp only [fr11, pSp12', pSpB8, pSrc0]; ac_rfl)
      (cryptoMemV2_mk1_unmatch hM14).2⟩

/-- **Unaligned `memcpy(dstBase, srcBase + 3, 40)` (`0x6001_3df4`) on `bao1x-boot0.img`:**
Given an 11-word staging buffer `stageW` satisfying `Shifted3Words origW stageW`, restores the
exact 10-word `origW` at `dstBase`, preserving `sp`, ALL 12 `rvCalleeSaved`, `stageW`, and
exact `frame`. -/
public theorem bao1xBoot0_memcpy_unaligned_40_from3 (env : MmioEnv 32)
    (st : MmioState 32) (frame : Mem 32 → Prop)
    (spBase dstBase srcBase ra : BitVec 32) (stackW dstInit origW stageW : Nat → BitVec 32)
    (hShifted : Shifted3Words origW stageW)
    (hPc : st.mach.pc = pc64 PC_MEMCPY)
    (hSp : st.mach.data.regs.get .sp = spBase + 16#32)
    (hA0 : st.mach.data.regs.get .a0 = dstBase)
    (hA1 : st.mach.data.regs.get .a1 = srcBase + 3#32) (hA2 : st.mach.data.regs.get .a2 = 40#32)
    (hRa : st.mach.data.regs.get .ra = ra) (hRaAl : ra.toNat % 2 = 0)
    (hSpAl : spBase.toNat % 4 = 0) (hSpWrap : spBase.toNat + 16 < 2 ^ 32)
    (hDstAl : dstBase.toNat % 4 = 0) (hDstWrap : dstBase.toNat + 40 < 2 ^ 32)
    (hSrcAl : srcBase.toNat % 4 = 0) (hSrcWrap : srcBase.toNat + 44 < 2 ^ 32)
    (hMem : st.mach.data.dmem =⋆
      (CryptoRegionV2.word spBase 4 stackW).asSep ⋆
      (CryptoRegionV2.word dstBase 10 dstInit).asSep ⋆
      (CryptoRegionV2.word srcBase 11 stageW).asSep ⋆ frame) :
    ∃ (k : Nat) (st' : MmioState 32) (stackW' : Nat → BitVec 32),
      Boot0Steps env k st st' ∧ st'.mmioLog = st.mmioLog ∧ st'.mach.pc = pc64 ra ∧
      st'.mach.data.regs.get .sp = spBase + 16#32 ∧
      (∀ r ∈ rvCalleeSaved, st'.mach.data.regs.get r = st.mach.data.regs.get r) ∧
      (st'.mach.data.dmem =⋆
        (CryptoRegionV2.word spBase 4 stackW').asSep ⋆
        (CryptoRegionV2.word dstBase 10 origW).asSep ⋆
        (CryptoRegionV2.word srcBase 11 stageW).asSep ⋆ frame) := by
  let rf0 := st.mach.data.regs
  have hDstSp : (CryptoRegionV2.word dstBase 10 dstInit).asSep =
      (CryptoRegionV2.word dstBase 9 dstInit).asSep ⋆
      (CryptoRegionV2.word (dstBase + 36#32) 1 (fun i => dstInit (9 + i))).asSep := by
    rw [wordRegionV2_split_at dstBase 9 1 dstInit (by decide),
        show BitVec.ofNat 32 (4 * 9) = 36#32 from rfl]
  have hSrcSp : (CryptoRegionV2.word srcBase 11 stageW).asSep =
      (CryptoRegionV2.byte srcBase 4 (wordBytes stageW)).asSep ⋆
      (CryptoRegionV2.word (srcBase + 4#32) 9 (fun i => stageW (i + 1))).asSep ⋆
      (CryptoRegionV2.byte (srcBase + 40#32) 4 (wordBytes (fun i => stageW (10 + i)))).asSep := by
    rw [wordRegionV2_split_at srcBase 1 10 stageW (by decide),
        wordRegionV2_split_at (srcBase + BitVec.ofNat 32 (4 * 1)) 9 1
          (fun i => stageW (1 + i)) (by decide)]
    rw [show BitVec.ofNat 32 (4 * 1) = 4#32 from rfl,
        show srcBase + 4#32 + BitVec.ofNat 32 (4 * 9) = srcBase + 40#32 by
          rw [BitVec.add_assoc]; rfl,
        wordRegionV2_eq_byteRegionV2 srcBase 1 stageW,
        wordRegionV2_eq_byteRegionV2 (srcBase + 40#32) 1 _,
        show (fun i => stageW (1 + i)) = fun i => stageW (i + 1) from
          funext fun i => by congr 1; omega,
        show (fun i => stageW (1 + (9 + i))) = fun i => stageW (10 + i) from
          funext fun i => by congr 1; omega]
    ac_rfl
  let pSpB8 := (CryptoRegionV2.byte spBase 8 (wordBytes stackW)).asSep
  let pSp12' := (CryptoRegionV2.word (spBase + 12#32) 1
    (fun j => if j == 0 then rf0.get .s0 else stackW (3 + j))).asSep
  let pDst0_9 := (CryptoRegionV2.word dstBase 9 dstInit).asSep
  let pDst9 := (CryptoRegionV2.word (dstBase + 36#32) 1 (fun i => dstInit (9 + i))).asSep
  let pSrc0 := (CryptoRegionV2.byte srcBase 4 (wordBytes stageW)).asSep
  let pSrcMid := (CryptoRegionV2.word (srcBase + 4#32) 9 (fun i => stageW (i + 1))).asSep
  let pSrc10 := (CryptoRegionV2.byte (srcBase + 40#32) 4
    (wordBytes (fun i => stageW (10 + i)))).asSep
  let frMain := pDst0_9 ⋆ pDst9 ⋆ pSrcMid ⋆ pSrc10 ⋆ frame
  have hMemPre : st.mach.data.dmem =⋆
      (CryptoRegionV2.word (spBase + 12#32) 1 (fun i => stackW (3 + i))).asSep ⋆
      (CryptoRegionV2.word (spBase + 8#32) 1 (fun i => stackW (2 + i))).asSep ⋆
      pSpB8 ⋆ pSrc0 ⋆ frMain := by
    rw [sp4_split, hDstSp, hSrcSp] at hMem
    exact sep_ac (by
      dsimp only [frMain, pSpB8, pDst0_9, pDst9, pSrc0, pSrcMid, pSrc10]; ac_rfl) hMem
  obtain ⟨kPre, st14, hBPre, hLPre, hPc14, hRa14, hSp14, hA2_14, hA3_14, hA4_14, hA6_14, hA7_14,
    hT3_14, hT4_14, hT5_14, hT6_14, hCal14, hD14⟩ :=
    mc_from3_pre env st frMain spBase dstBase srcBase ra stackW stageW hPc hSp hA0 hA1 hA2 hRa
      hSpAl hSpWrap hDstAl hDstWrap hSrcAl hSrcWrap hMemPre
  let spB8 : Nat → UInt8 := fun j => if j == 3 then wordBytes stageW 3 else 0
  let t4Val : BitVec 32 := bytesWord spB8 0
  have ht4Shr24 : t4Val.ushiftRight 24 = origW 0 &&& 0xff#32 := by
    have hB3 : (wordBytes stageW 3).toBitVec.zeroExtend 32 = (stageW 0).ushiftRight 24 :=
      (wordBytes_shr_and stageW 0).2.2.2
    have hB3' : wordBytes stageW 3 = (Int.toBytes 4 (origW 0).toInt).getD 0 0 := by
      have h1 : (wordBytes stageW 3).toBitVec.zeroExtend 32 =
          ((Int.toBytes 4 (origW 0).toInt).getD 0 0).toBitVec.zeroExtend 32 := by
        rw [hB3, hShifted.1]; exact (wordBytes_shr_and origW 0).1.symm
      apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro i hi
      have h := congrArg (fun v : BitVec 32 => v.getLsbD i) h1
      rw [u8_zext32_getLsbD, u8_zext32_getLsbD] at h; simpa [hi] using h
    dsimp only [t4Val, bytesWord, spB8]; simp only [hB3']
    exact bytesWord_b0_top 0 0 0 (origW 0)
  let pSp8' := (CryptoRegionV2.word (spBase + 8#32) 1 (fun _ => t4Val)).asSep
  let frLoop := pSp8' ⋆ pSp12' ⋆ pSpB8 ⋆ pSrc0 ⋆ pDst9 ⋆ pSrc10 ⋆ frame
  have hD14L : st14.mach.data.dmem =⋆ pDst0_9 ⋆ pSrcMid ⋆ frLoop := by
    change st14.mach.data.dmem =⋆ pSp8' ⋆ pSp12' ⋆ pSpB8 ⋆ pSrc0 ⋆ frMain at hD14
    exact sep_ac (by dsimp only [frMain, frLoop]; ac_rfl) hD14
  obtain ⟨kLoop, st15, hBLoop, hLLoop, hPc15, hRa15, hSp15, _, hA2_15, hA3_15, hA4_15, hA6_15,
    hA7_15, hCal15, hT0_15, hT1_15, hT2_15, hD15⟩ :=
    mc_unaligned_loop env frLoop dstBase srcBase 9 24 8 (by decide) (Or.inr ⟨rfl, rfl⟩)
      dstInit stageW t4Val hDstAl (by omega) hSrcAl (by omega) st14 hPc14
      hT6_14 hT5_14 hT4_14 hA6_14 hT3_14 hA3_14 hD14L
  let loopOutW : Nat → BitVec 32 := fun i =>
    (if i = 0 then t4Val else stageW i).ushiftRight 24 ||| (stageW (i + 1) <<< 8)
  have hLoopIsOrig : ∀ i < 9, loopOutW i = origW i := by
    intro i hi; dsimp only [loopOutW]
    by_cases h0 : i = 0
    · subst h0; simp only [↓reduceIte, ht4Shr24, hShifted.2.1 0 (by decide)]
      exact unshift3_word_eq (origW 0) (origW 1)
    · simp only [h0, ↓reduceIte]
      have hm1 : stageW i = (origW (i - 1)).ushiftRight 8 ||| (origW i <<< 24) := by
        simpa [show i - 1 + 1 = i by omega] using hShifted.2.1 (i - 1) (by omega)
      have hm2 : stageW (i + 1) = (origW i).ushiftRight 8 ||| (origW (i + 1) <<< 24) :=
        hShifted.2.1 i hi
      rw [hm1, hm2]; exact unshift3_mid_eq (origW (i - 1)) (origW i) (origW (i + 1))
  let pDstOrig9 := (CryptoRegionV2.word dstBase 9 origW).asSep
  let m15 : CryptoMemV2 :=
    ⟨.byte spBase 8 (wordBytes stackW),
     .byte (srcBase + 40#32) 4 (wordBytes (fun i => stageW (10 + i))),
     .word (dstBase + 36#32) 1 (fun i => dstInit (9 + i)), .empty, .empty, .empty⟩
  let fr15 := pDstOrig9 ⋆ pSrcMid ⋆ pSp8' ⋆ pSp12' ⋆ pSrc0 ⋆ frame
  have hVDst9 : (CryptoRegionV2.word (dstBase + 36#32) 1 (fun i => dstInit (9 + i))).Valid :=
    word1_valid_add 36 _ hDstAl (by decide) (by omega)
  have hVSrc10 : (CryptoRegionV2.byte (srcBase + 40#32) 4
      (wordBytes (fun i => stageW (10 + i)))).Valid := byte4_valid_add 40 _ (by omega)
  have hVSpB8 : (CryptoRegionV2.byte spBase 8 (wordBytes stackW)).Valid := by
    dsimp only [CryptoRegionV2.Valid]; omega
  have hM15 : m15.Matches fr15 st15.mach.data.dmem := by
    refine cryptoMemV2_mk3_matches hVSpB8 hVSrc10 hVDst9 ?_
    rw [wordRegionV2_congr dstBase 9 loopOutW origW hLoopIsOrig] at hD15
    change st15.mach.data.dmem =⋆ pDstOrig9 ⋆ pSrcMid ⋆ frLoop at hD15
    exact sep_ac (by change pDstOrig9 ⋆ pSrcMid ⋆ frLoop = pSpB8 ⋆ pSrc10 ⋆ pDst9 ⋆ fr15
                     dsimp only [frLoop, fr15]; ac_rfl) hD15
  have hCal15Eq := hCal15.trans hCal14
  let r15 : CryptoRegsV2 := mkCryptoRegsV2 st15.mach.data.regs
    [(.sp, .ptr 0 spBase 0#32), (.a2, .val 3#32), (.s0, .val (srcBase + 3#32)),
     (.t0, .val (stageW 9)), (.t1, .ptr 2 (dstBase + 36#32) 0#32),
     (.t2, .ptr 1 (srcBase + 40#32) (-4#32)), (.a3, .val (dstBase + 40#32)),
     (.a4, .val 40#32), (.a6, .val 24#32), (.a7, .val 40#32)]
  have hAg15 : r15.agrees m15 st15.mach.data.regs := by
    apply mkCryptoRegsV2_agrees; intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by simp, (hSp15.trans hSp14).trans (BitVec.add_zero spBase).symm, rfl⟩
    · exact ⟨by simp, hA2_15.trans hA2_14, trivial⟩
    · exact ⟨by simp, congrArg CurveCal12.s0 hCal15Eq, trivial⟩
    · exact ⟨by simp, hT0_15, trivial⟩
    · exact ⟨by simp, hT1_15.trans (BitVec.add_zero _).symm, rfl⟩
    · exact ⟨by simp, hT2_15.trans (by dsimp only [RVal.eval]; rw [BitVec.add_assoc]; rfl), rfl⟩
    · exact ⟨by simp, hA3_15.trans hA3_14, trivial⟩
    · exact ⟨by simp, hA4_15.trans hA4_14, trivial⟩
    · exact ⟨by simp, hA6_15.trans hA6_14, trivial⟩
    · exact ⟨by simp, hA7_15.trans hA7_14, trivial⟩
  let spB8_16 : Nat → UInt8 := fun j =>
    if j == 2 then 0 else if j == 4 then 0 else wordBytes stackW j
  let m16 : CryptoMemV2 :=
    ⟨.byte spBase 8 spB8_16, .byte (srcBase + 40#32) 4 (wordBytes (fun i => stageW (10 + i))),
     .word (dstBase + 36#32) 1 (fun i => dstInit (9 + i)), .empty, .empty, .empty⟩
  obtain ⟨cs16, st16, hT16, hB16, hL16, hPc16, hR16, hM16⟩ :=
    run_mc_exact env tr_mc_lpost_f0 chk_mc_lpost_f0 hPc15 hAg15 hM15 0x60013f98#32 m16 rfl
  have hEq16 := Option.some.inj hT16
  obtain ⟨st17, hS17, hL17, hPc17, hR17, hD17⟩ := boot0Step_bne env hPc16 dec_br_3f98 (by decide)
  have hBr17 : (st16.mach.data.regs.get .a2 == st16.mach.data.regs.get .a5) = false := by
    rw [evAg hR16 .a2 (by rw [← hEq16]; try rfl),
        evAg hR16 .a5 (by rw [← hEq16]; try rfl)]; rfl
  simp only [bne, hBr17, Bool.not_false, ↓reduceIte] at hPc17
  let spB8_18 : Nat → UInt8 := fun j =>
    if j == 4 then wordBytes (fun i => stageW (10 + i)) 0 else spB8_16 j
  let m18 : CryptoMemV2 :=
    ⟨.byte spBase 8 spB8_18, .byte (srcBase + 40#32) 4 (wordBytes (fun i => stageW (10 + i))),
     .word (dstBase + 36#32) 1 (fun i => dstInit (9 + i)), .empty, .empty, .empty⟩
  obtain ⟨cs18, st18, hT18, hB18, hL18, hPc18, hR18, hM18⟩ :=
    run_mc_exact env tr_mc_f1_from3 chk_mc_f1_from3 hPc17 (by rw [hR17]; exact hR16)
      (by rw [hD17]; exact hM16) 0x60013fbe#32 m18 (by
        have hU := u8_zext_trunc_id (wordBytes (fun i => stageW (10 + i)) 0)
        rw [← hEq16]; dsimp only [tr_mc_f1_from3, m18, m16, spB8_18]; rw [← hU]; rfl)
  rw [← hEq16] at hT18; have hEq18 := Option.some.inj hT18
  obtain ⟨st19, hS19, hL19, hPc19, hR19, hD19⟩ := boot0Step_bne env hPc18 dec_br_3fbe (by decide)
  have hBr19 : (st18.mach.data.regs.get .a1 == st18.mach.data.regs.get .x0) = false := by
    rw [evAg hR18 .a1 (v := (srcBase + 3#32) &&& 1#32) (by rw [← hEq18]; try rfl),
        evAg hR18 .x0 (by rw [← hEq18]; try rfl),
        aligned4_add_odd_and1 hSrcAl (by decide)]; rfl
  simp only [bne, hBr19, Bool.not_false, ↓reduceIte] at hPc19
  let spB8F : Nat → UInt8 := fun j =>
    if j == 2 then wordBytes (fun i => stageW (10 + i)) 2 else spB8_18 j
  let w9Raw : BitVec 32 :=
    (stageW 9).ushiftRight 24 |||
      ((((wordBytes (fun i => stageW (10 + i)) 1).toBitVec.zeroExtend 32 <<< 8) |||
        (((wordBytes (fun i => stageW (10 + i)) 2).toBitVec.zeroExtend 32 <<< 16) |||
          (wordBytes (fun i => stageW (10 + i)) 0).toBitVec.zeroExtend 32)) <<< 8)
  have hW9Eq : w9Raw = origW 9 := by
    dsimp only [w9Raw]; rw [hShifted.2.1 8 (by decide)]
    exact unshift3_last_eq (origW 8) (origW 9) (stageW 10) hShifted.2.2
  let m20 : CryptoMemV2 :=
    ⟨.byte spBase 8 spB8F, .byte (srcBase + 40#32) 4 (wordBytes (fun i => stageW (10 + i))),
     .word (dstBase + 36#32) 1 (fun j => if j == 0 then w9Raw else dstInit (9 + j)),
     .empty, .empty, .empty⟩
  obtain ⟨cs20, st20, hT20, hB20, hL20, hPc20, hR20, hM20⟩ :=
    run_mc_exact env tr_mc_f2 chk_mc_f2 hPc19 (by rw [hR19]; exact hR18)
      (by rw [hD19]; exact hM18) 0x60013ffe#32 m20 (by
        have hU := u8_zext_trunc_id (wordBytes (fun i => stageW (10 + i)) 2)
        rw [← hEq18]; dsimp only [tr_mc_f2, m20, m18, spB8F, spB8_18, spB8_16, w9Raw]
        rw [← hU]; rfl)
  rw [← hEq18] at hT20; have hEq20 := Option.some.inj hT20
  obtain ⟨st21, hS21, hL21, hPc21, hR21, hD21⟩ := boot0Step_bltu env hPc20 dec_br_3ffe (by decide)
  have hBr21 : (st20.mach.data.regs.get .a3).ult (st20.mach.data.regs.get .a4) = false := by
    rw [evAg hR20 .a3 (v := dstBase + 40#32) (by rw [← hEq20]; try rfl),
        evAg hR20 .a4 (v := (dstBase + 40#32) + (40#32 &&& 3#32)) (by rw [← hEq20]; try rfl),
        show (40#32 &&& 3#32 : BitVec 32) = 0#32 from rfl, BitVec.add_zero, BitVec.ult]
    exact decide_eq_false (Nat.lt_irrefl _)
  simp only [hBr21, Bool.false_eq_true, ↓reduceIte] at hPc21
  have hVSp12 : (CryptoRegionV2.word (spBase + 12#32) 1
      (fun j => if j == 0 then rf0.get .s0 else stackW (3 + j))).Valid :=
    word1_valid_add 12 _ hSpAl (by decide) (by omega)
  let m21 : CryptoMemV2 :=
    ⟨.word (spBase + 12#32) 1 (fun j => if j == 0 then rf0.get .s0 else stackW (3 + j)),
     .empty, .empty, .empty, .empty, .empty⟩
  let pSpB8F := (CryptoRegionV2.byte spBase 8 spB8F).asSep
  let pDstOrigLast := (CryptoRegionV2.word (dstBase + 36#32) 1 (fun _ => origW 9)).asSep
  let fr21 := pSpB8F ⋆ pSrc10 ⋆ pDstOrigLast ⋆ pDstOrig9 ⋆ pSrcMid ⋆ pSp8' ⋆ pSrc0 ⋆ frame
  have hM21 : m21.Matches fr21 st21.mach.data.dmem := by
    rw [hD21]; have hSep := (cryptoMemV2_mk3_unmatch hM20).2.2.2
    rw [wordRegionV2_congr (dstBase + 36#32) 1 _ (fun _ => origW 9)
        (fun j hj => by have : j = 0 := (by omega); subst this; exact hW9Eq)] at hSep
    change st20.mach.data.dmem =⋆ pSpB8F ⋆ pSrc10 ⋆ pDstOrigLast ⋆ fr15 at hSep
    exact cryptoMemV2_mk1_matches hVSp12
      (sep_ac (by change pSpB8F ⋆ pSrc10 ⋆ pDstOrigLast ⋆ fr15 = pSp12' ⋆ fr21
                  dsimp only [fr15, fr21]; ac_rfl) hSep)
  let r21 : CryptoRegsV2 := mkCryptoRegsV2 st21.mach.data.regs
    [(.sp, .ptr 0 (spBase + 12#32) (-12#32))]
  have hAg21 : r21.agrees m21 st21.mach.data.regs := by
    apply mkCryptoRegsV2_agrees; intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp
    exact ⟨by simp, by rw [hR21]; exact (evAg hR20 .sp
      (v := spBase + 0#32) (by rw [← hEq20]; try rfl)).trans (by
        dsimp only [RVal.eval]; rw [BitVec.add_zero, BitVec.add_assoc]; simp), rfl⟩
  obtain ⟨cs22, st22, hT22, hB22, hL22, hPc22, hR22, hM22⟩ :=
    run_mc_exact env tr_mc_jmp_epi chk_mc_jmp_epi hPc21 hAg21 hM21 0x60013ef2#32 m21 rfl
  have hEq22 := Option.some.inj hT22
  have hRa22 : st22.mach.data.regs.get .ra = ra := by
    rw [evAg hR22 .ra (by rw [← hEq22]; try rfl), hR21]
    exact (evAg hR20 .ra (by rw [← hEq20]; try rfl)).trans (hRa15.trans hRa14)
  obtain ⟨st23, hRet, hL23, hPc23, hR23, hD23⟩ := boot0Step_ret env hPc22 hRa22 hRaAl dec_ret_3ef2
  obtain ⟨stSp3, hGSp3⟩ := glue2 (b := spBase) (n1 := 2) (n2 := 1)
    (bytesWord spB8F) (fun _ => t4Val) (by decide)
  obtain ⟨stackW', hGSp4⟩ := glue2 (b := spBase) (n1 := 3) (n2 := 1) stSp3
    (fun j => if j == 0 then rf0.get .s0 else stackW (3 + j)) (by decide)
  have hDstOrig : (CryptoRegionV2.word dstBase 10 origW).asSep = pDstOrig9 ⋆ pDstOrigLast := by
    rw [wordRegionV2_split_at dstBase 9 1 origW (by decide),
        show BitVec.ofNat 32 (4 * 9) = 36#32 from rfl,
        wordRegionV2_congr (dstBase + 36#32) 1 (fun i => origW (9 + i)) (fun _ => origW 9)
          (fun j hj => by have : j = 0 := (by omega); subst this; rfl)]
  have hD23Final : st23.mach.data.dmem =⋆
      (CryptoRegionV2.word spBase 4 stackW').asSep ⋆
      (CryptoRegionV2.word dstBase 10 origW).asSep ⋆
      (CryptoRegionV2.word srcBase 11 stageW).asSep ⋆ frame := by
    have hSep := (cryptoMemV2_mk1_unmatch hM22).2
    rw [hD23, ← hGSp4, ← hGSp3, ← byteRegionV2_eq_wordRegionV2 spBase 2 spB8F, hDstOrig, hSrcSp,
        show BitVec.ofNat 32 (4 * 2) = 8#32 from rfl,
        show BitVec.ofNat 32 (4 * 3) = 12#32 from rfl]
    change st22.mach.data.dmem =⋆ pSp12' ⋆ fr21 at hSep
    change st22.mach.data.dmem =⋆ ((pSpB8F ⋆ pSp8') ⋆ pSp12') ⋆
      (pDstOrig9 ⋆ pDstOrigLast) ⋆ (pSrc0 ⋆ pSrcMid ⋆ pSrc10) ⋆ frame
    exact sep_ac (by dsimp only [fr21]; ac_rfl) hSep
  have hCal23 : cal12OfRf st23.mach.data.regs = cal12OfRf rf0 := by
    rw [hR23]
    have h20 := (c12Ag hR20 (by rw [← hEq20]; try rfl)).trans
      (c12S0 (srcBase + 3#32) hCal15Eq)
    exact (c12Ag hR22 (by rw [← hEq22]; try rfl)).trans
      (by rw [hR21]; exact c12S0 (rf0.get .s0) h20)
  refine ⟨_, st23, stackW',
    (((((((hBPre.trans hBLoop).trans hB16).trans (boot0Steps_one hS17)).trans hB18).trans
      (boot0Steps_one hS19)).trans hB20).trans (boot0Steps_one hS21)).trans
      (hB22.trans (boot0Steps_one hRet)),
    hL23.trans (hL22.trans (hL21.trans (hL20.trans (hL19.trans (hL18.trans (hL17.trans
      (hL16.trans (hLLoop.trans hLPre)))))))),
    hPc23, by rw [hR23]; exact (evAg hR22 .sp
                (v := (spBase + 12#32) + (-12#32 + 16#32)) (by rw [← hEq22]; try rfl)).trans
                (by rw [BitVec.add_assoc]; rfl),
    curveCalleeRegs_of_cal12_eq hCal23, hD23Final⟩

/--
info: 'LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.bao1xBoot0_memcpy_unaligned_40_to3'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms bao1xBoot0_memcpy_unaligned_40_to3

/--
info: 'LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.bao1xBoot0_memcpy_unaligned_40_from3'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms bao1xBoot0_memcpy_unaligned_40_from3

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0
