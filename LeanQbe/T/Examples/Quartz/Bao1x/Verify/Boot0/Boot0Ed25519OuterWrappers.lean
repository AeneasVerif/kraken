/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0Ed25519VerifyStrictBase

/-!
# End-to-End Verification of Both Outer Ed25519 Wrappers (`verify_prehashed` & `verify_strict`)
(`LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0Ed25519OuterWrappers`)

Strictly `<= std3` (`[propext, Classical.choice, Quot.sound]`), zero-`sorry`, zero-`native_decide`,
zero-`bv_decide` machine-code verification of ALL 107 instructions across the two outer
`ed25519-dalek` wrappers directly over `Boot0Steps` on `bao1x-boot0.img` (closing Audit R92 `P0-2`,
`P1-6`, `P1-7`, and `P1-8`):
1. **`VerifyingKey::verify_prehashed` (`0x6000_6c72..0x6000_6d02`, 47 insns, stack `320` B):**
   Composes ZERO-ASSUMPTION `bao1xBoot0_internalSignature_tryFrom_correct`, ZERO-ASSUMPTION
   `bao1xBoot0_memcpy_unaligned_64_from1`, ZERO-ASSUMPTION `bao1xBoot0_memcpy_aligned_correct`,
   ZERO-ASSUMPTION `bao1xBoot0_sha512_finalize_framed`, trace-scoped `ow.verifyRaw`, and
   ZERO-ASSUMPTION `bao1xBoot0_memcmp_correct`, proving `bao1xBoot0_verify_prehashed_correct`,
   `bao1xBoot0_verify_prehashed_sound`, and `bao1xBoot0_verify_prehashed_implies_rfc8032`.
2. **`VerifyingKey::verify_strict` (`0x6001_3816..0x6001_38cc`, 60 insns, stack `416` B):**
   Composes ZERO-ASSUMPTION `bao1xBoot0_internalSignature_tryFrom_correct`, ZERO-ASSUMPTION
   `bao1xBoot0_memcpy_unaligned_64_from1`, ZERO-ASSUMPTION `bao1xBoot0_decompress_correct`,
   ZERO-ASSUMPTION `bao1xBoot0_memcpy_aligned_correct`, ZERO-ASSUMPTION
   `bao1xBoot0_ed_is_small_order_zeroAssump` on `R` and `A`, trace-scoped `ow.verifyRaw`
   (with read-only `MsgPreservingFrame`), and ZERO-ASSUMPTION `bao1xBoot0_memcmp_correct`, proving
   `bao1xBoot0_verify_strict_correct`, `bao1xBoot0_verify_strict_sound`, and
   `bao1xBoot0_verify_strict_implies_rfc8032`.
3. **Zero-Hypothesis Non-Vacuity Witness (`outerWrapperContracts_nonvacuous`):**
   Concretely inhabits `CombohashDoneLiveness`, `Sha512FinalizeContract`, `PrehashedMmioConsistent`,
   `StrictMmioConsistent`, and demonstrates zero contradiction on distinct messages `[0x00]` vs
   `[0x01]` over a single write-blind `MmioEnv 32`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0

open Kraken.RISCV
open LeanQbe.T.Examples.Crypto.Ed25519
open LeanQbe.T.Examples.Crypto.Sha512.Spec

/-! ## 1. Private Certified Traces & Symbolic Execution Helpers (`verify_strict` Top Half) -/

private abbrev OwStTrace := List (BitVec 32 × Nat × Operation)

private noncomputable def tr_st_pro : OwStTrace := [
  (0x60013816#32, 2, .ADDI .sp .sp (.int64 (-416))),
  (0x60013818#32, 4, .SW .ra ⟨.sp, (.int64 412)⟩), (0x6001381c#32, 4, .SW .s0 ⟨.sp, (.int64 408)⟩),
  (0x60013820#32, 4, .SW .s1 ⟨.sp, (.int64 404)⟩), (0x60013824#32, 4, .SW .s2 ⟨.sp, (.int64 400)⟩),
  (0x60013828#32, 2, .ADD .s2 .x0 .a2), (0x6001382a#32, 2, .ADD .s1 .x0 .a1),
  (0x6001382c#32, 2, .ADD .s0 .x0 .a0), (0x6001382e#32, 2, .ADDI .a0 .sp (.int64 236)),
  (0x60013830#32, 2, .ADD .a1 .x0 .a3), (0x60013832#32, 4, .AUIPC .ra (.int64 0xffffe)),
  (0x60013836#32, 4, .JALR .ra .ra (.int64 1040))]
private noncomputable def tr_st_chk1 : OwStTrace := [
  (0x6001383a#32, 4, .LBU .a0 ⟨.sp, (.int64 236)⟩)]
private noncomputable def tr_st_c1 : OwStTrace := [
  (0x60013840#32, 4, .ADDI .a1 .sp (.int64 237)), (0x60013844#32, 2, .ADDI .a0 .sp (.int64 12)),
  (0x60013846#32, 4, .ADDI .a2 .x0 (.int64 64)), (0x6001384a#32, 4, .AUIPC .ra (.int64 0x0)),
  (0x6001384e#32, 4, .JALR .ra .ra (.int64 1450))]
private noncomputable def tr_st_c2 : OwStTrace := [
  (0x60013852#32, 2, .ADDI .a0 .sp (.int64 236)), (0x60013854#32, 2, .ADDI .a1 .sp (.int64 12)),
  (0x60013856#32, 4, .AUIPC .ra (.int64 0xffffe)),
  (0x6001385a#32, 4, .JALR .ra .ra (.int64 (-1572)))]
private noncomputable def tr_st_chk2 : OwStTrace := [
  (0x6001385e#32, 2, .LW .a0 ⟨.sp, (.int64 236)⟩)]

private theorem chk_st_top :
    boot0CheckTrace tr_st_pro ∧ boot0CheckTrace tr_st_chk1 ∧ boot0CheckTrace tr_st_c1 ∧
    boot0CheckTrace tr_st_c2 ∧ boot0CheckTrace tr_st_chk2 ∧
    boot0FetchDecode 0x6001383e#32 = some (2, ⟨.BNE .a0 .x0 (.int64 78)⟩) ∧
    boot0FetchDecode 0x60013860#32 = some (2, ⟨.BEQ .a0 .x0 (.int64 44)⟩) := by decide

private def mEmpOw : CryptoMemV2 := ⟨.empty, .empty, .empty, .empty, .empty, .empty⟩

private theorem emp_matches_ow (dmem : Mem 32) : mEmpOw.Matches (fun d => d = dmem) dmem := by
  refine ⟨trivial, trivial, trivial, trivial, trivial, trivial, ?_⟩
  unfold mEmpOw CryptoMemV2.asSep CryptoRegionV2.asSep; simp only [Std.ExtHashMap.emp_sep]

private theorem emp_unmatch_ow {dmem dmem' : Mem 32}
    (h : mEmpOw.Matches (fun d => d = dmem) dmem') : dmem' = dmem := by
  rcases h with ⟨_, _, _, _, _, _, hS⟩
  unfold mEmpOw CryptoMemV2.asSep CryptoRegionV2.asSep at hS
  simp only [Std.ExtHashMap.emp_sep] at hS; exact hS

private theorem run_ow_mem {env : MmioEnv 32} (tr : OwStTrace) (hChk : boot0CheckTrace tr)
    {pc0 pc1 : BitVec 32} {cr0 : CryptoRegsV2} {m0 m1 : CryptoMemV2} {fr : Mem 32 → Prop}
    {st : MmioState 32} (hPc : st.mach.pc = pc64 pc0) (hAg : cr0.agrees m0 st.mach.data.regs)
    (hM : m0.Matches fr st.mach.data.dmem)
    (hRun : (cryptoSymTraceV2 tr ⟨pc0, cr0, m0⟩).map (fun s => (s.pc, s.mem)) = some (pc1, m1)) :
    ∃ (cs' : CryptoSymStateV2) (st' : MmioState 32),
      cryptoSymTraceV2 tr ⟨pc0, cr0, m0⟩ = some cs' ∧ Boot0Steps env tr.length st st' ∧
      st'.mmioLog = st.mmioLog ∧ st'.mach.pc = pc64 pc1 ∧
      cs'.regs.agrees m1 st'.mach.data.regs ∧ m1.Matches fr st'.mach.data.dmem := by
  cases hT : cryptoSymTraceV2 tr ⟨pc0, cr0, m0⟩ with
  | none => rw [hT] at hRun; cases hRun
  | some cs' =>
    rw [hT] at hRun; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hRun
    obtain ⟨hP, hMe⟩ := hRun
    obtain ⟨st', hB, hL, hPc', hR', hM'⟩ := cryptoSymTraceV2_sound env tr hChk ⟨hPc, hAg, hM⟩ hT
    exact ⟨cs', st', rfl, hB, hL, hP ▸ hPc', hMe ▸ hR', hMe ▸ hM'⟩

private theorem run_ow_alu {env : MmioEnv 32} (tr : OwStTrace) (hChk : boot0CheckTrace tr)
    {pc0 pc1 : BitVec 32} {cr0 : CryptoRegsV2} {st : MmioState 32}
    (hPc : st.mach.pc = pc64 pc0) (hAg : cr0.agrees mEmpOw st.mach.data.regs)
    (hRun : (cryptoSymTraceV2 tr ⟨pc0, cr0, mEmpOw⟩).map (fun s => (s.pc, s.mem)) =
      some (pc1, mEmpOw)) :
    ∃ (cs' : CryptoSymStateV2) (st' : MmioState 32),
      cryptoSymTraceV2 tr ⟨pc0, cr0, mEmpOw⟩ = some cs' ∧ Boot0Steps env tr.length st st' ∧
      st'.mmioLog = st.mmioLog ∧ st'.mach.pc = pc64 pc1 ∧
      cs'.regs.agrees mEmpOw st'.mach.data.regs ∧ st'.mach.data.dmem = st.mach.data.dmem := by
  obtain ⟨cs', st', hT, hB, hL, hPc', hR', hM'⟩ :=
    run_ow_mem tr hChk hPc hAg (emp_matches_ow st.mach.data.dmem) hRun
  exact ⟨cs', st', hT, hB, hL, hPc', hR', emp_unmatch_ow hM'⟩

private theorem evOw {m : CryptoMemV2} {cr : CryptoRegsV2} {rf : RegFile 32}
    (h : cr.agrees m rf) (r : Reg) {v : BitVec 32} (hv : (cr.get r).eval = v) :
    rf.get r = v := (h r).1.trans hv

private theorem sep_ow_dec_in (A B C D E F G H I J K L M N O P : Mem 32 → Prop) :
    (A ⋆ B) ⋆ (C ⋆ D) ⋆ (E ⋆ F) ⋆ (G ⋆ H ⋆ I ⋆ (J ⋆ K ⋆ L ⋆ M ⋆ N ⋆ O ⋆ P)) =
      B ⋆ E ⋆ F ⋆ C ⋆ M ⋆ N ⋆ O ⋆ (A ⋆ G ⋆ D ⋆ H ⋆ I ⋆ J ⋆ K ⋆ L ⋆ P) := by ac_rfl

private theorem sep_ow_dec_out (A B C D E F G H I J K L M N O P : Mem 32 → Prop) :
    A ⋆ B ⋆ C ⋆ D ⋆ E ⋆ F ⋆ G ⋆ (H ⋆ I ⋆ J ⋆ K ⋆ L ⋆ M ⋆ N ⋆ O ⋆ P) =
      B ⋆ ((H ⋆ A) ⋆ I ⋆ (D ⋆ J) ⋆ K ⋆ C ⋆ L ⋆ (M ⋆ N ⋆ O ⋆ E ⋆ F ⋆ G ⋆ P)) := by ac_rfl

private theorem sep_ow_tf_in (A B C D E F G H I J K L M N O P : Mem 32 → Prop) :
    I ⋆ ((A ⋆ B) ⋆ C ⋆ D ⋆ E ⋆ (F ⋆ G ⋆ H) ⋆ (J ⋆ K ⋆ L ⋆ M ⋆ N ⋆ O ⋆ P)) =
      B ⋆ F ⋆ K ⋆ L ⋆ (A ⋆ C ⋆ D ⋆ E ⋆ G ⋆ H ⋆ I ⋆ J ⋆ M ⋆ N ⋆ O ⋆ P) := by ac_rfl

private theorem sep_ow_tf_out (A B C D E F G H I J K L M N O P : Mem 32 → Prop) :
    A ⋆ B ⋆ C ⋆ D ⋆ (E ⋆ F ⋆ G ⋆ H ⋆ I ⋆ J ⋆ K ⋆ L ⋆ M ⋆ N ⋆ O ⋆ P) =
      B ⋆ ((E ⋆ A) ⋆ F ⋆ G ⋆ H ⋆ I ⋆ J ⋆ K ⋆ (L ⋆ C ⋆ D ⋆ M ⋆ N ⋆ O ⋆ P)) := by ac_rfl

/-! ## 2. Phase 1 of `verify_strict`: `memcpy64` + ZERO-ASSUMPTION `decompress` (`0x6001_3840`) -/

private theorem st_phase1_decompress_tail (env : MmioEnv 32) (ow : OuterWrapperContracts env)
    (calWords : Nat)
    (hCal : 612 ≤ calWords ∧ ow.verifyRaw.stackWords ≤ calWords)
    (stEntry st4 : MmioState 32) (hLPre4 : st4.mmioLog = stEntry.mmioLog)
    (frame : Mem 32 → Prop)
    (spCal vkPtr msgPtr sigPtr ra s0Init s1Init s2Init : BitVec 32)
    (calW2 frmW axW ayW azW atW svW1 : Nat → BitVec 32)
    (pkB sigB sret68 : Nat → UInt8) (msg : List UInt8) (A : ExtPoint)
    (hPc4 : st4.mach.pc = pc64 0x60013840#32)
    (hSp4 : st4.mach.data.regs.get .sp = spCal + BitVec.ofNat 32 (4 * calWords))
    (hS0_4 : st4.mach.data.regs.get .s0 = vkPtr)
    (hS1_4 : st4.mach.data.regs.get .s1 = msgPtr)
    (hS2_4 : st4.mach.data.regs.get .s2 = BitVec.ofNat 32 msg.length)
    (hRaAl : ra.toNat % 2 = 0)
    (hSpAl : spCal.toNat % 4 = 0) (hSpSram : InSramSpan spCal (4 * (calWords + 104)))
    (hVkAl : vkPtr.toNat % 4 = 0) (hVkWrap : vkPtr.toNat + 192 < 2 ^ 32)
    (hVkDom : vkPtr.toNat + 192 ≤ (BOOT0_START + BitVec.ofNat 32 RODATA_ED25519PH_DOM_OFF).toNat ∨
      (BOOT0_START + BitVec.ofNat 32 RODATA_ED25519PH_DOM_OFF).toNat + 32 ≤ vkPtr.toNat)
    (hMsgLen : msg.length < 2 ^ 32) (hMsgWrap : msgPtr.toNat + msg.length < 2 ^ 32)
    (hRemAl : 128 ≤ msg.length - 64 → (msgPtr + 64#32).toNat % 4 = 0)
    (hBX : Fe2625Bnd (2 ^ 26) axW) (hBY : Fe2625Bnd (2 ^ 26) ayW)
    (hBZ : Fe2625Bnd (2 ^ 26) azW) (hBT : Fe2625Bnd (2 ^ 26) atW)
    (hAX : feVal axW % p25519 = A.X % p25519) (hAY : feVal ayW % p25519 = A.Y % p25519)
    (hAZ : feVal azW % p25519 = A.Z % p25519) (hAT : feVal atW % p25519 = A.T % p25519)
    (hSLt : leBytesToNat ((List.range 32).map (fun i => sigB (32 + i))) < edL)
    (hCopy68 : ∀ j < 64, sret68 (j + 1) = sigB j)
    (hSv0 : svW1 0 = s2Init) (hSv1 : svW1 1 = s1Init)
    (hSv2 : svW1 2 = s0Init) (hSv3 : svW1 3 = ra)
    (hLayF : LayoutPreservingFrame spCal (calWords + 104)
      (VerifyingKeyRegion vkPtr pkB axW ayW azW atW ⋆
       (CryptoRegionV2.byte sigPtr 64 sigB).asSep ⋆
       (CryptoRegionV2.rodata RODATA_BASEPOINT_L_OFF 36).asSep ⋆
       (CryptoRegionV2.rodata RODATA_FE2625_ONE_OFF 40).asSep ⋆
       (CryptoRegionV2.rodata RODATA_EDWARDS_D_OFF 40).asSep ⋆
       (CryptoRegionV2.rodata RODATA_SQRT_M1_OFF 40).asSep ⋆ frame))
    (hMsgF : MsgPreservingFrame spCal (calWords + 104) msgPtr msg
      (VerifyingKeyRegion vkPtr pkB axW ayW azW atW ⋆
       (CryptoRegionV2.byte sigPtr 64 sigB).asSep ⋆
       (CryptoRegionV2.rodata RODATA_BASEPOINT_L_OFF 36).asSep ⋆
       (CryptoRegionV2.rodata RODATA_FE2625_ONE_OFF 40).asSep ⋆
       (CryptoRegionV2.rodata RODATA_EDWARDS_D_OFF 40).asSep ⋆
       (CryptoRegionV2.rodata RODATA_SQRT_M1_OFF 40).asSep ⋆ frame))
    (hM4 : let spF := spCal + BitVec.ofNat 32 (4 * calWords)
      st4.mach.data.dmem =⋆
        (CryptoRegionV2.word spCal calWords calW2).asSep ⋆
        (CryptoRegionV2.word spF 3 frmW).asSep ⋆
        (CryptoRegionV2.byte (spF + 12#32) 64 (wordBytes (fun i => frmW (3 + i)))).asSep ⋆
        (CryptoRegionV2.word (spF + 76#32) 40 (fun i => frmW (19 + i))).asSep ⋆
        (CryptoRegionV2.byte (spF + 236#32) 68 sret68).asSep ⋆
        (CryptoRegionV2.word (spF + 304#32) 24 (fun i => frmW (76 + i))).asSep ⋆
        (CryptoRegionV2.word (spF + 400#32) 4 svW1).asSep ⋆
        VerifyingKeyRegion vkPtr pkB axW ayW azW atW ⋆
        (CryptoRegionV2.byte sigPtr 64 sigB).asSep ⋆
        (CryptoRegionV2.rodata RODATA_BASEPOINT_L_OFF 36).asSep ⋆
        (CryptoRegionV2.rodata RODATA_FE2625_ONE_OFF 40).asSep ⋆
        (CryptoRegionV2.rodata RODATA_EDWARDS_D_OFF 40).asSep ⋆
        (CryptoRegionV2.rodata RODATA_SQRT_M1_OFF 40).asSep ⋆ frame) :
    let pkL : List UInt8 := (List.range 32).map pkB
    let rL : List UInt8 := (List.range 32).map sigB
    let sL : List UInt8 := (List.range 32).map (fun i => sigB (32 + i))
    let decR := dalekDecompressSpec sigB
    ∃ (k : Nat) (stF : MmioState 32) (calW' frmW' : Nat → BitVec 32),
      Boot0Steps env k st4 stF ∧
      (∃ pfx, stF.mmioLog = pfx ++ stEntry.mmioLog ∧
        (pfx = [] ∨ (countOpt2Ifstart pfx = 1 ∧ countDigestReads pfx = 16))) ∧
      stF.mach.pc = pc64 ra ∧
      stF.mach.data.regs.get .sp = spCal + BitVec.ofNat 32 (4 * (calWords + 104)) ∧
      stF.mach.data.regs.get .s0 = s0Init ∧ stF.mach.data.regs.get .s1 = s1Init ∧
      stF.mach.data.regs.get .s2 = s2Init ∧
      (stF.mach.data.dmem =⋆
        (CryptoRegionV2.word spCal calWords calW').asSep ⋆
        (CryptoRegionV2.word (spCal + BitVec.ofNat 32 (4 * calWords)) 104 frmW').asSep ⋆
        VerifyingKeyRegion vkPtr pkB axW ayW azW atW ⋆
        (CryptoRegionV2.byte sigPtr 64 sigB).asSep ⋆
        (CryptoRegionV2.rodata RODATA_BASEPOINT_L_OFF 36).asSep ⋆
        (CryptoRegionV2.rodata RODATA_FE2625_ONE_OFF 40).asSep ⋆
        (CryptoRegionV2.rodata RODATA_EDWARDS_D_OFF 40).asSep ⋆
        (CryptoRegionV2.rodata RODATA_SQRT_M1_OFF 40).asSep ⋆ frame) ∧
      (stF.mach.data.regs.get .a0 = 0#32 ∨ stF.mach.data.regs.get .a0 = 1#32) ∧
      (StrictMmioConsistent stEntry stF (rL ++ pkL ++ msg) →
        stF.mach.data.regs.get .a0 = 0#32 →
        decR.1 = true ∧ decR.2.Valid ∧ ¬edIsSmallOrder decR.2 ∧ ¬edIsSmallOrder A ∧
        (leBytesToNat rL % 2 ^ 255 < p25519 → edPointDecode rL = some decR.2) ∧
        VerifyRawRCalcSpec false pkL rL sL msg A rL) ∧
      (StrictMmioConsistent stEntry stF (rL ++ pkL ++ msg) →
        decR.1 = true → ¬edIsSmallOrder decR.2 → ¬edIsSmallOrder A → ∃ rCalcB : Nat → UInt8,
        VerifyRawRCalcSpec false pkL rL sL msg A ((List.range 32).map rCalcB) ∧
        (stF.mach.data.regs.get .a0 = 0#32 ↔ (List.range 32).map rCalcB = rL)) := by
  intro pkL rL sL decR
  obtain ⟨_, _, hcC1, hcC2, hcChk2, _, hBr3860⟩ := chk_st_top
  have hSpTotNW : spCal.toNat + 4 * (calWords + 104) < 2 ^ 32 :=
    Nat.lt_of_le_of_lt hSpSram.2 sram_top_lt_pow32_ow
  let spF : BitVec 32 := spCal + BitVec.ofNat 32 (4 * calWords)
  have hSpFTo : spF.toNat = spCal.toNat + 4 * calWords := bv32_add_ofNat_toNat_ow (by omega)
  have hSpFAl : spF.toNat % 4 = 0 := by rw [hSpFTo]; omega
  have hSpFSram : InSramSpan spF 416 := inSramSpan_sub hSpSram (by omega)
  have hSpFNW : spF.toNat + 416 < 2 ^ 32 := Nat.lt_of_le_of_lt hSpFSram.2 sram_top_lt_pow32_ow
  have hSp0Eq : spCal + BitVec.ofNat 32 (4 * (calWords + 104)) = spF + 416#32 := by
    dsimp only [spF]
    rw [BitVec.add_assoc, show (416#32 : BitVec 32) = BitVec.ofNat 32 416 from rfl,
        ← BitVec.ofNat_add, show 4 * (calWords + 104) = 4 * calWords + 416 by omega]
  have hVSv1 : (CryptoRegionV2.word (spF + 400#32) 4 svW1).Valid :=
    valid_off_word_st hSpFAl (by decide) hSpFNW (by decide)
  let pSig := (CryptoRegionV2.byte sigPtr 64 sigB).asSep
  let pRoL := (CryptoRegionV2.rodata RODATA_BASEPOINT_L_OFF 36).asSep
  let pRoOne := (CryptoRegionV2.rodata RODATA_FE2625_ONE_OFF 40).asSep
  let pRoD := (CryptoRegionV2.rodata RODATA_EDWARDS_D_OFF 40).asSep
  let pRoI := (CryptoRegionV2.rodata RODATA_SQRT_M1_OFF 40).asSep
  let pRest := VerifyingKeyRegion vkPtr pkB axW ayW azW atW ⋆ pSig ⋆ pRoL ⋆ pRoOne ⋆
    pRoD ⋆ pRoI ⋆ frame
  let pPad0 := (CryptoRegionV2.word spF 3 frmW).asSep
  let pRExt0 := (CryptoRegionV2.word (spF + 76#32) 40 (fun i => frmW (19 + i))).asSep
  let pScrHi24 := (CryptoRegionV2.word (spF + 304#32) 24 (fun i => frmW (76 + i))).asSep
  let pSv1 := (CryptoRegionV2.word (spF + 400#32) 4 svW1).asSep
  -- 1. Setup + ZERO-ASSUMPTION `memcpy(spF + 12, spF + 237, 64)`
  let r4 := mkCryptoRegsV2 st4.mach.data.regs [(.sp, .val spF)]
  have hAg4 : r4.agrees mEmpOw st4.mach.data.regs := by
    apply mkCryptoRegsV2_agrees; intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp
    exact ⟨by simp, hSp4, trivial⟩
  obtain ⟨cs5, st5, hT5, hB5, hL5, hPc5, hR5, hD5⟩ :=
    run_ow_alu tr_st_c1 hcC1 hPc4 hAg4 (pc1 := PC_MEMCPY) rfl
  have hEq5 := Option.some.inj hT5
  have hVCal2 : (CryptoRegionV2.word spCal calWords calW2).Valid := ⟨hSpAl, by omega⟩
  obtain ⟨_, hVHiM1, hSpM1, hCalM1⟩ :=
    carve_top_stack (by decide : 0 < 4) (calW := calW2) (by omega) hVCal2
  let spM1 := spCal + BitVec.ofNat 32 (4 * (calWords - 4))
  let frM1 := (CryptoRegionV2.word spCal (calWords - 4) calW2).asSep ⋆
    pPad0 ⋆ pRExt0 ⋆ pScrHi24 ⋆ pSv1 ⋆ pRest
  have hMM1 : st5.mach.data.dmem =⋆
      (CryptoRegionV2.word spM1 4 (fun i => calW2 (calWords - 4 + i))).asSep ⋆
      (CryptoRegionV2.byte (spF + 12#32) 64 (wordBytes (fun i => frmW (3 + i)))).asSep ⋆
      (CryptoRegionV2.byte (spF + 236#32) 68 sret68).asSep ⋆ frM1 := by
    rw [hD5]; dsimp only at hM4; rw [hCalM1] at hM4
    exact sep_ac (by
      dsimp only [frM1, spM1, pPad0, pRExt0, pScrHi24, pSv1, pRest, pSig,
        pRoL, pRoOne, pRoD, pRoI, spF]; ac_rfl) hM4
  obtain ⟨_, st6, m1W', hBM1, hLM1, hPc6, hSp6, hCal6, hM6⟩ :=
    bao1xBoot0_memcpy_unaligned_64_from1 env st5 frM1 spM1 (spF + 12#32) (spF + 236#32)
      0x60013852#32 (fun i => calW2 (calWords - 4 + i)) (wordBytes (fun i => frmW (3 + i))) sret68
      hPc5 ((evOw hR5 .sp (v := spF) (by rw [← hEq5]; try rfl)).trans hSpM1.symm)
      (evOw hR5 .a0 (v := spF + 12#32) (by rw [← hEq5]; try rfl))
      ((evOw hR5 .a1 (v := spF + 237#32) (by rw [← hEq5]; try rfl)).trans
        (by rw [BitVec.add_assoc spF]; rfl))
      (evOw hR5 .a2 (v := 64#32) (by rw [← hEq5]; try rfl))
      (evOw hR5 .ra (v := 0x60013852#32) (by rw [← hEq5]; try rfl)) (by decide)
      hVHiM1.1 (by dsimp only [spM1]; rw [bv32_add_ofNat_toNat_ow (by omega)]; omega)
      (add_c_mod4_st hSpFAl (by decide) hSpFNW (by decide)) (add_c_lt_st hSpFNW (by decide))
      (add_c_mod4_st hSpFAl (by decide) hSpFNW (by decide)) (add_c_lt_st hSpFNW (by decide)) hMM1
  let calW6 : Nat → BitVec 32 := fun i =>
    if i < calWords - 4 then calW2 i else m1W' (i - (calWords - 4))
  have hCalG6 := glue_top_stack (spCal := spCal) (N := calWords) (k := 4)
    calW2 m1W' (by omega) (by omega)
  have hSigCopyEq : (CryptoRegionV2.byte (spF + 12#32) 64 (fun j => sret68 (j + 1))).asSep =
      (CryptoRegionV2.byte (spF + 12#32) 64 sigB).asSep :=
    byteRegionV2_congr (spF + 12#32) 64 _ sigB hCopy68
  have hSp6' : st6.mach.data.regs.get .sp = spF := hSp6.trans hSpM1
  have hS0_6 : st6.mach.data.regs.get .s0 = vkPtr :=
    (hCal6 .s0 (by simp [rvCalleeSaved])).trans
      ((evOw hR5 .s0 (v := st4.mach.data.regs.get .s0) (by rw [← hEq5]; try rfl)).trans hS0_4)
  have hS1_6 : st6.mach.data.regs.get .s1 = msgPtr :=
    (hCal6 .s1 (by simp [rvCalleeSaved])).trans
      ((evOw hR5 .s1 (v := st4.mach.data.regs.get .s1) (by rw [← hEq5]; try rfl)).trans hS1_4)
  have hS2_6 : st6.mach.data.regs.get .s2 = BitVec.ofNat 32 msg.length :=
    (hCal6 .s2 (by simp [rvCalleeSaved])).trans
      ((evOw hR5 .s2 (v := st4.mach.data.regs.get .s2) (by rw [← hEq5]; try rfl)).trans hS2_4)
  -- 2. Setup + ZERO-ASSUMPTION `decompress(spF + 236, spF + 12)` (`0x6001_1232`)
  obtain ⟨scrW2, hScrG2⟩ := wordRegionV2_glue2 (spF + 236#32) 17 24
    (bytesWord sret68) (fun i => frmW (76 + i)) (by decide)
  rw [show (spF + 236#32) + BitVec.ofNat 32 (4 * 17) = spF + 304#32 by
      rw [BitVec.add_assoc]; rfl] at hScrG2
  let r6 := mkCryptoRegsV2 st6.mach.data.regs [(.sp, .val spF)]
  have hAg6 : r6.agrees mEmpOw st6.mach.data.regs := by
    apply mkCryptoRegsV2_agrees; intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp
    exact ⟨by simp, hSp6', trivial⟩
  obtain ⟨cs7, st7, hT7, hB7, hL7, hPc7, hR7, hD7⟩ :=
    run_ow_alu tr_st_c2 hcC2 hPc6 hAg6 (pc1 := PC_VERIFYING_KEY_NEW) rfl
  have hEq7 := Option.some.inj hT7
  have hVCal6 : (CryptoRegionV2.word spCal calWords calW6).Valid := ⟨hSpAl, by omega⟩
  obtain ⟨_, hVHiDec, hSpDec, hCalDec⟩ :=
    carve_top_stack (by decide : 0 < 612) (calW := calW6) hCal.1 hVCal6
  let spDec := spCal + BitVec.ofNat 32 (4 * (calWords - 612))
  let frDec := (CryptoRegionV2.word spCal (calWords - 612) calW6).asSep ⋆ pPad0 ⋆
    (CryptoRegionV2.byte (spF + 44#32) 32 (fun i => sigB (32 + i))).asSep ⋆ pRExt0 ⋆ pSv1 ⋆
    VerifyingKeyRegion vkPtr pkB axW ayW azW atW ⋆ pSig ⋆ pRoL ⋆ frame
  have hOut4 : (spF + 236#32) + 4#32 = spF + 240#32 := by rw [BitVec.add_assoc]; rfl
  have hMDec : st7.mach.data.dmem =⋆
      (CryptoRegionV2.word spDec 612 (fun i => calW6 (calWords - 612 + i))).asSep ⋆
      (CryptoRegionV2.word (spF + 236#32) 1 scrW2).asSep ⋆
      ExtPointRegion ((spF + 236#32) + 4#32) (fun i => scrW2 (1 + i))
        (fun i => scrW2 (1 + (10 + i))) (fun i => scrW2 (1 + (20 + i)))
        (fun i => scrW2 (1 + (30 + i))) ⋆
      (CryptoRegionV2.byte (spF + 12#32) 32 sigB).asSep ⋆
      pRoOne ⋆ pRoD ⋆ pRoI ⋆ frDec := by
    rw [hD7, hOut4]; rw [hSigCopyEq, byteRegionV2_eq_wordRegionV2 (spF + 236#32) 17 sret68] at hM6
    have hM6' : st6.mach.data.dmem =⋆
        ((CryptoRegionV2.word spCal (calWords - 4) calW2).asSep ⋆
         (CryptoRegionV2.word spM1 4 m1W').asSep) ⋆
        (CryptoRegionV2.byte (spF + 12#32) 64 sigB).asSep ⋆
        ((CryptoRegionV2.word (spF + 236#32) 17 (bytesWord sret68)).asSep ⋆ pScrHi24) ⋆
        (pPad0 ⋆ pRExt0 ⋆ pSv1 ⋆ pRest) :=
      sep_ac (by dsimp only [frM1]; ac_rfl) hM6
    rw [hCalG6, hCalDec, byteRegionV2_split_at (spF + 12#32) 32 32 sigB (by decide),
        show (spF + 12#32) + BitVec.ofNat 32 32 = spF + 44#32 by rw [BitVec.add_assoc]; rfl,
        hScrG2, wordRegionV2_split_at (spF + 236#32) 1 40 scrW2 (by decide),
        show (spF + 236#32) + BitVec.ofNat 32 (4 * 1) = spF + 240#32 by rw [BitVec.add_assoc]; rfl,
        word40_eq_extPointRegion (spF + 240#32) (fun i => scrW2 (1 + i))] at hM6'
    exact sep_ac (sep_ow_dec_in _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) hM6'
  have hSpDecNW : spDec.toNat + 2448 < 2 ^ 32 := by
    have hLt : spCal.toNat + 4 * (calWords - 612) < 2 ^ 32 := by
      have hSub : calWords - 612 ≤ calWords + 104 :=
        Nat.le_trans (Nat.sub_le calWords 612) (Nat.le_add_right calWords 104)
      exact Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_left 4 hSub) _) hSpTotNW
    have hT : spDec.toNat = spCal.toNat + 4 * (calWords - 612) := bv32_add_ofNat_toNat_ow hLt
    rw [hT]
    have hEq : 4 * (calWords - 612) + 2448 = 4 * calWords := by
      rw [Nat.mul_sub_left_distrib, show 4 * 612 = 2448 from rfl,
          Nat.sub_add_cancel (Nat.mul_le_mul_left 4 hCal.1)]
    have hLe : spCal.toNat + 4 * calWords ≤ spCal.toNat + 4 * (calWords + 104) :=
      Nat.add_le_add_left (Nat.mul_le_mul_left 4 (Nat.le_add_right calWords 104)) _
    rw [Nat.add_assoc, hEq]; exact Nat.lt_of_le_of_lt hLe hSpTotNW
  obtain ⟨_, st8, decW', rxW, ryW, rzW, rtW, hBDec, hLDec, hPc8, hSp8, hCal8, hM8,
          hDecOk, _, _, hDecDecode⟩ :=
    bao1xBoot0_decompress_correct env st7 frDec spDec (spF + 236#32) (spF + 12#32) 0x6001385e#32
      (fun i => calW6 (calWords - 612 + i)) scrW2 (fun i => scrW2 (1 + i))
      (fun i => scrW2 (1 + (10 + i))) (fun i => scrW2 (1 + (20 + i)))
      (fun i => scrW2 (1 + (30 + i))) sigB hPc7
      ((evOw hR7 .sp (v := spF) (by rw [← hEq7]; try rfl)).trans hSpDec.symm)
      (evOw hR7 .a0 (v := spF + 236#32) (by rw [← hEq7]; try rfl))
      (evOw hR7 .a1 (v := spF + 12#32) (by rw [← hEq7]; try rfl))
      (evOw hR7 .ra (v := 0x6001385e#32) (by rw [← hEq7]; try rfl)) (by decide)
      hVHiDec.1 hSpDecNW
      (add_c_mod4_st hSpFAl (by decide) hSpFNW (by decide)) (add_c_lt_st hSpFNW (by decide))
      (Nat.le_of_lt (add_c_lt_st hSpFNW (by decide))) hMDec
  let calW8 : Nat → BitVec 32 := fun i =>
    if i < calWords - 612 then calW6 i else decW' (i - (calWords - 612))
  have hCalG8 := glue_top_stack (spCal := spCal) (N := calWords) (k := 612)
    calW6 decW' hCal.1 (by omega)
  have hSp8' : st8.mach.data.regs.get .sp = spF := hSp8.trans hSpDec
  have hS0_8 : st8.mach.data.regs.get .s0 = vkPtr :=
    (hCal8 .s0 (by simp [rvCalleeSaved])).trans
      ((evOw hR7 .s0 (v := st6.mach.data.regs.get .s0) (by rw [← hEq7]; try rfl)).trans hS0_6)
  have hS1_8 : st8.mach.data.regs.get .s1 = msgPtr :=
    (hCal8 .s1 (by simp [rvCalleeSaved])).trans
      ((evOw hR7 .s1 (v := st6.mach.data.regs.get .s1) (by rw [← hEq7]; try rfl)).trans hS1_6)
  have hS2_8 : st8.mach.data.regs.get .s2 = BitVec.ofNat 32 msg.length :=
    (hCal8 .s2 (by simp [rvCalleeSaved])).trans
      ((evOw hR7 .s2 (v := st6.mach.data.regs.get .s2) (by rw [← hEq7]; try rfl)).trans hS2_6)
  -- 3. `LW a0, 236(sp)` + `BEQ a0, x0, +44`
  let tagV : BitVec 32 := if decR.1 then 1#32 else 0#32
  have hVTag : (CryptoRegionV2.word (spF + 236#32) 1 (fun _ => tagV)).Valid :=
    valid_off_word_st hSpFAl (by decide) hSpFNW (by decide)
  let mChk : CryptoMemV2 :=
    ⟨.word (spF + 236#32) 1 (fun _ => tagV), .empty, .empty, .empty, .empty, .empty⟩
  let r8 := mkCryptoRegsV2 st8.mach.data.regs [(.sp, .ptr 0 (spF + 236#32) (-236#32))]
  have hAg8 : r8.agrees mChk st8.mach.data.regs := by
    apply mkCryptoRegsV2_agrees; intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp
    exact ⟨by simp, hSp8'.trans (by dsimp only [RVal.eval]; rw [BitVec.add_assoc]; simp), rfl⟩
  let frChk := (CryptoRegionV2.word spCal calWords calW8).asSep ⋆ pPad0 ⋆
    (CryptoRegionV2.byte (spF + 12#32) 64 sigB).asSep ⋆ pRExt0 ⋆
    ExtPointRegion (spF + 240#32) rxW ryW rzW rtW ⋆ pSv1 ⋆ pRest
  have hMChk : mChk.Matches frChk st8.mach.data.dmem := by
    apply cryptoMemV2_mk1_matches hVTag
    have hM8' := sep_ac (sep_ow_dec_out _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) hM8
    rw [hOut4, hCalG8,
        show (CryptoRegionV2.byte (spF + 12#32) 32 sigB).asSep ⋆
          (CryptoRegionV2.byte (spF + 44#32) 32 (fun i => sigB (32 + i))).asSep =
          (CryptoRegionV2.byte (spF + 12#32) 64 sigB).asSep by
          rw [byteRegionV2_split_at (spF + 12#32) 32 32 sigB (by decide),
              show (spF + 12#32) + BitVec.ofNat 32 32 = spF + 44#32 by
                rw [BitVec.add_assoc]; rfl]] at hM8'
    exact hM8'
  obtain ⟨cs9, st9, hT9, hB9, hL9, hPc9, hR9, hM9⟩ :=
    run_ow_mem tr_st_chk2 hcChk2 hPc8 hAg8 hMChk (pc1 := 0x60013860#32) (m1 := mChk) rfl
  have hEq9 := Option.some.inj hT9
  have hA0_9 : st9.mach.data.regs.get .a0 = tagV :=
    evOw hR9 .a0 (v := tagV) (by rw [← hEq9]; try rfl)
  have hSp9 : st9.mach.data.regs.get .sp = spF :=
    (evOw hR9 .sp (v := (spF + 236#32) + (-236#32)) (by rw [← hEq9]; try rfl)).trans
      (by rw [BitVec.add_assoc]; simp)
  have hS0_9 : st9.mach.data.regs.get .s0 = vkPtr :=
    (evOw hR9 .s0 (v := st8.mach.data.regs.get .s0) (by rw [← hEq9]; try rfl)).trans hS0_8
  have hS1_9 : st9.mach.data.regs.get .s1 = msgPtr :=
    (evOw hR9 .s1 (v := st8.mach.data.regs.get .s1) (by rw [← hEq9]; try rfl)).trans hS1_8
  have hS2_9 : st9.mach.data.regs.get .s2 = BitVec.ofNat 32 msg.length :=
    (evOw hR9 .s2 (v := st8.mach.data.regs.get .s2) (by rw [← hEq9]; try rfl)).trans hS2_8
  obtain ⟨st10, hS10, hL10, hPc10, hR10, hD10⟩ := boot0Step_beq env hPc9 hBr3860 (by decide)
  cases hDecB : decR.1 with
  | false =>
    have hTag0 : tagV = 0#32 := by dsimp only [tagV]; rw [hDecB]; rfl
    have hBr10 : (st9.mach.data.regs.get .a0 == st9.mach.data.regs.get .x0) = true := by
      rw [hA0_9, hTag0]; rfl
    simp only [hBr10, ↓reduceIte] at hPc10
    obtain ⟨scrW9, hScrG9⟩ := wordRegionV2_glue2 (spF + 236#32) 1 40
      (fun _ => tagV) (extPack40 rxW ryW rzW rtW) (by decide)
    rw [show (spF + 236#32) + BitVec.ofNat 32 (4 * 1) = spF + 240#32 by
        rw [BitVec.add_assoc]; rfl] at hScrG9
    let frRej := (CryptoRegionV2.word spCal calWords calW8).asSep ⋆ pPad0 ⋆
      (CryptoRegionV2.byte (spF + 12#32) 64 sigB).asSep ⋆ pRExt0 ⋆
      (CryptoRegionV2.word (spF + 236#32) 41 scrW9).asSep ⋆ pRest
    obtain ⟨_, stF, hBRej, hLRej, hPcF, hSpF', hS0F, hS1F, hS2F, hA0F, hMF⟩ :=
      st_reject env st10 frRej spF ra s0Init s1Init s2Init svW1 hPc10 (by rw [hR10]; exact hSp9)
        hRaAl hVSv1 hSv0 hSv1 hSv2 hSv3 (by
          rw [hD10]; have hm := (cryptoMemV2_mk1_unmatch hM9).2
          change st9.mach.data.dmem =⋆
            (CryptoRegionV2.word (spF + 236#32) 1 (fun _ => tagV)).asSep ⋆ frChk at hm
          dsimp only [frChk] at hm
          rw [extPointRegion_eq_pack40 (spF + 240#32) rxW ryW rzW rtW] at hm
          have hm' : st9.mach.data.dmem =⋆
              ((CryptoRegionV2.word (spF + 236#32) 1 (fun _ => tagV)).asSep ⋆
               (CryptoRegionV2.word (spF + 240#32) 40 (extPack40 rxW ryW rzW rtW)).asSep) ⋆
              pSv1 ⋆ ((CryptoRegionV2.word spCal calWords calW8).asSep ⋆ pPad0 ⋆
               (CryptoRegionV2.byte (spF + 12#32) 64 sigB).asSep ⋆ pRExt0 ⋆ pRest) :=
            sep_ac (by ac_rfl) hm
          rw [hScrG9] at hm'; exact sep_ac (by dsimp only [frRej, pSv1]; ac_rfl) hm')
    obtain ⟨frmWF, hFrmGF⟩ := st_glue104 spF frmW sigB (fun i => frmW (19 + i)) scrW9 svW1
    refine ⟨_, stF, calW8, frmWF,
      ((hB5.trans hBM1).trans (hB7.trans hBDec)).trans ((hB9.trans (boot0Steps_one hS10)).trans
        hBRej),
      ⟨[], by rw [hLRej, hL10, hL9, hLDec, hL7, hLM1, hL5, hLPre4]; rfl, Or.inl rfl⟩,
      hPcF, hSpF'.trans hSp0Eq.symm, hS0F, hS1F, hS2F, ?_, Or.inr hA0F,
      fun _ h0 => absurd (hA0F.symm.trans h0) (by decide), fun _ h => Bool.noConfusion h⟩
    have hMF' : stF.mach.data.dmem =⋆
        (CryptoRegionV2.word spCal calWords calW8).asSep ⋆
        (pPad0 ⋆ (CryptoRegionV2.byte (spF + 12#32) 64 sigB).asSep ⋆ pRExt0 ⋆
         (CryptoRegionV2.word (spF + 236#32) 41 scrW9).asSep ⋆ pSv1) ⋆ pRest :=
      sep_ac (by dsimp only [frRej, pSv1]; ac_rfl) hMF
    rw [hFrmGF] at hMF'
    exact sep_ac (by dsimp only [pRest, pSig, pRoL, pRoOne, pRoD, pRoI, spF]; ac_rfl) hMF'
  | true =>
    have hTag1 : tagV = 1#32 := by dsimp only [tagV]; rw [hDecB]; rfl
    have hBr10 : (st9.mach.data.regs.get .a0 == st9.mach.data.regs.get .x0) = false := by
      rw [hA0_9, hTag1]; rfl
    simp only [hBr10, Bool.false_eq_true, ↓reduceIte] at hPc10
    obtain ⟨hRXT, hRYT, hRZT, _, hRXv, hRYv, hRZv, _, hRVld, hRZ1, _, _, _⟩ := hDecOk hDecB
    have hRXMod : feVal rxW % p25519 = decR.2.X % p25519 := by rw [← hRXv, Nat.mod_mod]
    have hRYMod : feVal ryW % p25519 = decR.2.Y % p25519 := by rw [← hRYv, Nat.mod_mod]
    have hRZMod : feVal rzW % p25519 = decR.2.Z % p25519 := by rw [hRZv, hRZ1]; decide
    have hM10 : st10.mach.data.dmem =⋆
        (CryptoRegionV2.word spCal calWords calW8).asSep ⋆ pPad0 ⋆
        (CryptoRegionV2.byte (spF + 12#32) 64 sigB).asSep ⋆ pRExt0 ⋆
        (CryptoRegionV2.word (spF + 236#32) 1 (fun _ => 1#32)).asSep ⋆
        ExtPointRegion (spF + 240#32) rxW ryW rzW rtW ⋆ pSv1 ⋆ pRest := by
      rw [hD10]; have hm := (cryptoMemV2_mk1_unmatch hM9).2
      change st9.mach.data.dmem =⋆
        (CryptoRegionV2.word (spF + 236#32) 1 (fun _ => tagV)).asSep ⋆ frChk at hm
      rw [hTag1] at hm; exact sep_ac (by dsimp only [frChk]; ac_rfl) hm
    have hLPre10 : st10.mmioLog = stEntry.mmioLog :=
      hL10.trans (hL9.trans (hLDec.trans (hL7.trans (hLM1.trans (hL5.trans hLPre4)))))
    obtain ⟨_, stF, calWF, frmWF, hBP2, hRdsAll, hPcF, hSpF', hS0F, hS1F, hS2F, hMF, hCases,
            hSnd2, hCmp2⟩ :=
      st_phase2_smallOrder_and_raw env ow calWords hCal stEntry st10 hLPre10 frame spCal vkPtr
        msgPtr sigPtr ra s0Init s1Init s2Init calW8 frmW axW ayW azW atW rxW ryW rzW rtW svW1 pkB
        sigB msg A decR.2 hPc10 (by rw [hR10]; exact hSp9) (by rw [hR10]; exact hS0_9)
        (by rw [hR10]; exact hS1_9) (by rw [hR10]; exact hS2_9)
        hRaAl hSpAl hSpSram hVkAl hVkWrap hVkDom hMsgLen hMsgWrap hRemAl hBX hBY hBZ hBT hAX hAY
        hAZ hAT (fe2625Bnd26_of_tight hRXT) (fe2625Bnd26_of_tight hRYT) (fe2625Bnd26_of_tight hRZT)
        hRXMod hRYMod hRZMod hSLt hSv0 hSv1 hSv2 hSv3 hLayF hMsgF
        (sep_ac (by
          dsimp only [pPad0, pRExt0, pSv1, pRest, pSig, pRoL, pRoOne, pRoD, pRoI, spF]
          ac_rfl) hM10)
    refine ⟨_, stF, calWF, frmWF,
      ((hB5.trans hBM1).trans (hB7.trans hBDec)).trans ((hB9.trans (boot0Steps_one hS10)).trans
        hBP2),
      hRdsAll, hPcF, hSpF', hS0F, hS1F, hS2F, hMF, hCases,
      fun hCh h0 => by
        obtain ⟨hNSR, hNSA, hSpec⟩ := hSnd2 hCh h0
        exact ⟨rfl, hRVld, hNSR, hNSA, fun hy => hDecDecode hTag1 hy hNSR, hSpec⟩,
      fun hCh _ hNSR hNSA => hCmp2 hCh hNSR hNSA⟩

public section

/-! ## 3. Headline Theorems for `VerifyingKey::verify_strict` (`0x6001_3816`) -/

/-- **Universal Machine-Code Correctness of `VerifyingKey::verify_strict` (`0x6001_3816`, 60
insns, stack `416` B) Directly over `Boot0Steps` on `bao1x-boot0.img`:**
Composes `tryFrom`, ZERO-ASSUMPTION `bao1xBoot0_memcpy_unaligned_64_from1`, ZERO-ASSUMPTION
`bao1xBoot0_decompress_correct`, ZERO-ASSUMPTION `bao1xBoot0_memcpy_aligned_correct` (`160` B),
ZERO-ASSUMPTION `bao1xBoot0_ed_is_small_order_correct` on `R` and `A` (`vkPtr + 32`), `verifyRaw`
(`prehashed = false`), and ZERO-ASSUMPTION `bao1xBoot0_memcmp_correct` (`32` B), proving
`a0 ∈ {0#32, 1#32}` and full strict RFC 8032 soundness & completeness! -/
theorem bao1xBoot0_verify_strict_correct (env : MmioEnv 32) (ow : OuterWrapperContracts env)
    (calWords : Nat)
    (hCal : 612 ≤ calWords ∧ ow.verifyRaw.stackWords ≤ calWords)
    (st : MmioState 32) (frame : Mem 32 → Prop)
    (spCal vkPtr msgPtr sigPtr ra : BitVec 32)
    (calW frmW axW ayW azW atW : Nat → BitVec 32) (pkB sigB : Nat → UInt8)
    (msg : List UInt8) (A : ExtPoint)
    (hPc : st.mach.pc = pc64 PC_VERIFY_STRICT)
    (hSp : st.mach.data.regs.get .sp = spCal + BitVec.ofNat 32 (4 * (calWords + 104)))
    (hA0 : st.mach.data.regs.get .a0 = vkPtr)
    (hA1 : st.mach.data.regs.get .a1 = msgPtr)
    (hA2 : st.mach.data.regs.get .a2 = BitVec.ofNat 32 msg.length)
    (hA3 : st.mach.data.regs.get .a3 = sigPtr)
    (hRa : st.mach.data.regs.get .ra = ra) (hRaAl : ra.toNat % 2 = 0)
    (hSpAl : spCal.toNat % 4 = 0) (hSpSram : InSramSpan spCal (4 * (calWords + 104)))
    (hVkAl : vkPtr.toNat % 4 = 0) (hVkWrap : vkPtr.toNat + 192 < 2 ^ 32)
    (hVkDom : vkPtr.toNat + 192 ≤ (BOOT0_START + BitVec.ofNat 32 RODATA_ED25519PH_DOM_OFF).toNat ∨
      (BOOT0_START + BitVec.ofNat 32 RODATA_ED25519PH_DOM_OFF).toNat + 32 ≤ vkPtr.toNat)
    (hMsgLen : msg.length < 2 ^ 32) (hMsgWrap : msgPtr.toNat + msg.length < 2 ^ 32)
    (hRemAl : 128 ≤ msg.length - 64 → (msgPtr + 64#32).toNat % 4 = 0)
    (hSigAl : sigPtr.toNat % 4 = 0) (hSigWrap : sigPtr.toNat + 64 < 2 ^ 32)
    (hBX : Fe2625Bnd (2 ^ 26) axW) (hBY : Fe2625Bnd (2 ^ 26) ayW)
    (hBZ : Fe2625Bnd (2 ^ 26) azW) (hBT : Fe2625Bnd (2 ^ 26) atW)
    (hAX : feVal axW % p25519 = A.X % p25519) (hAY : feVal ayW % p25519 = A.Y % p25519)
    (hAZ : feVal azW % p25519 = A.Z % p25519) (hAT : feVal atW % p25519 = A.T % p25519)
    (hLayF : LayoutPreservingFrame spCal (calWords + 104)
      (VerifyingKeyRegion vkPtr pkB axW ayW azW atW ⋆
       (CryptoRegionV2.byte sigPtr 64 sigB).asSep ⋆
       (CryptoRegionV2.rodata RODATA_BASEPOINT_L_OFF 36).asSep ⋆
       (CryptoRegionV2.rodata RODATA_FE2625_ONE_OFF 40).asSep ⋆
       (CryptoRegionV2.rodata RODATA_EDWARDS_D_OFF 40).asSep ⋆
       (CryptoRegionV2.rodata RODATA_SQRT_M1_OFF 40).asSep ⋆ frame))
    (hMsgF : MsgPreservingFrame spCal (calWords + 104) msgPtr msg
      (VerifyingKeyRegion vkPtr pkB axW ayW azW atW ⋆
       (CryptoRegionV2.byte sigPtr 64 sigB).asSep ⋆
       (CryptoRegionV2.rodata RODATA_BASEPOINT_L_OFF 36).asSep ⋆
       (CryptoRegionV2.rodata RODATA_FE2625_ONE_OFF 40).asSep ⋆
       (CryptoRegionV2.rodata RODATA_EDWARDS_D_OFF 40).asSep ⋆
       (CryptoRegionV2.rodata RODATA_SQRT_M1_OFF 40).asSep ⋆ frame))
    (hMem : st.mach.data.dmem =⋆
      (CryptoRegionV2.word spCal calWords calW).asSep ⋆
      (CryptoRegionV2.word (spCal + BitVec.ofNat 32 (4 * calWords)) 104 frmW).asSep ⋆
      VerifyingKeyRegion vkPtr pkB axW ayW azW atW ⋆
      (CryptoRegionV2.byte sigPtr 64 sigB).asSep ⋆
      (CryptoRegionV2.rodata RODATA_BASEPOINT_L_OFF 36).asSep ⋆
      (CryptoRegionV2.rodata RODATA_FE2625_ONE_OFF 40).asSep ⋆
      (CryptoRegionV2.rodata RODATA_EDWARDS_D_OFF 40).asSep ⋆
      (CryptoRegionV2.rodata RODATA_SQRT_M1_OFF 40).asSep ⋆ frame) :
    let pkL : List UInt8 := (List.range 32).map pkB
    let rL : List UInt8 := (List.range 32).map sigB
    let sL : List UInt8 := (List.range 32).map (fun i => sigB (32 + i))
    let decR := dalekDecompressSpec sigB
    ∃ (k : Nat) (st' : MmioState 32) (calW' frmW' : Nat → BitVec 32),
      Boot0Steps env k st st' ∧
      (∃ pfx, st'.mmioLog = pfx ++ st.mmioLog ∧
        (pfx = [] ∨ (countOpt2Ifstart pfx = 1 ∧ countDigestReads pfx = 16))) ∧
      st'.mach.pc = pc64 ra ∧
      st'.mach.data.regs.get .sp = spCal + BitVec.ofNat 32 (4 * (calWords + 104)) ∧
      st'.mach.data.regs.get .s0 = st.mach.data.regs.get .s0 ∧
      st'.mach.data.regs.get .s1 = st.mach.data.regs.get .s1 ∧
      st'.mach.data.regs.get .s2 = st.mach.data.regs.get .s2 ∧
      (st'.mach.data.dmem =⋆
        (CryptoRegionV2.word spCal calWords calW').asSep ⋆
        (CryptoRegionV2.word (spCal + BitVec.ofNat 32 (4 * calWords)) 104 frmW').asSep ⋆
        VerifyingKeyRegion vkPtr pkB axW ayW azW atW ⋆
        (CryptoRegionV2.byte sigPtr 64 sigB).asSep ⋆
        (CryptoRegionV2.rodata RODATA_BASEPOINT_L_OFF 36).asSep ⋆
        (CryptoRegionV2.rodata RODATA_FE2625_ONE_OFF 40).asSep ⋆
        (CryptoRegionV2.rodata RODATA_EDWARDS_D_OFF 40).asSep ⋆
        (CryptoRegionV2.rodata RODATA_SQRT_M1_OFF 40).asSep ⋆ frame) ∧
      (st'.mach.data.regs.get .a0 = 0#32 ∨ st'.mach.data.regs.get .a0 = 1#32) ∧
      (StrictMmioConsistent st st' (rL ++ pkL ++ msg) →
        st'.mach.data.regs.get .a0 = 0#32 →
        leBytesToNat sL < edL ∧ decR.1 = true ∧ decR.2.Valid ∧
        ¬edIsSmallOrder decR.2 ∧ ¬edIsSmallOrder A ∧
        (leBytesToNat rL % 2 ^ 255 < p25519 → edPointDecode rL = some decR.2) ∧
        VerifyRawRCalcSpec false pkL rL sL msg A rL) ∧
      (StrictMmioConsistent st st' (rL ++ pkL ++ msg) →
        leBytesToNat sL < edL → decR.1 = true → ¬edIsSmallOrder decR.2 → ¬edIsSmallOrder A →
        ∃ rCalcB : Nat → UInt8,
          VerifyRawRCalcSpec false pkL rL sL msg A ((List.range 32).map rCalcB) ∧
          (st'.mach.data.regs.get .a0 = 0#32 ↔ (List.range 32).map rCalcB = rL)) := by
  intro pkL rL sL decR
  obtain ⟨hcPro, hcChk1, _, _, _, hBr383e, _⟩ := chk_st_top
  have hSpTotNW : spCal.toNat + 4 * (calWords + 104) < 2 ^ 32 :=
    Nat.lt_of_le_of_lt hSpSram.2 sram_top_lt_pow32_ow
  let spF : BitVec 32 := spCal + BitVec.ofNat 32 (4 * calWords)
  have hSpFTo : spF.toNat = spCal.toNat + 4 * calWords := bv32_add_ofNat_toNat_ow (by omega)
  have hSpFAl : spF.toNat % 4 = 0 := by rw [hSpFTo]; omega
  have hSpFSram : InSramSpan spF 416 := inSramSpan_sub hSpSram (by omega)
  have hSpFNW : spF.toNat + 416 < 2 ^ 32 := Nat.lt_of_le_of_lt hSpFSram.2 sram_top_lt_pow32_ow
  have hSp0Eq : spCal + BitVec.ofNat 32 (4 * (calWords + 104)) = spF + 416#32 := by
    dsimp only [spF]
    rw [BitVec.add_assoc, show (416#32 : BitVec 32) = BitVec.ofNat 32 416 from rfl,
        ← BitVec.ofNat_add, show 4 * (calWords + 104) = 4 * calWords + 416 by omega]
  have hVCal : (CryptoRegionV2.word spCal calWords calW).Valid := ⟨hSpAl, by omega⟩
  have hVSv : (CryptoRegionV2.word (spF + 400#32) 4 (fun i => frmW (100 + i))).Valid :=
    valid_off_word_st hSpFAl (by decide) hSpFNW (by decide)
  let s0Init := st.mach.data.regs.get .s0
  let s1Init := st.mach.data.regs.get .s1
  let s2Init := st.mach.data.regs.get .s2
  let pSig := (CryptoRegionV2.byte sigPtr 64 sigB).asSep
  let pRoL := (CryptoRegionV2.rodata RODATA_BASEPOINT_L_OFF 36).asSep
  let pRoOne := (CryptoRegionV2.rodata RODATA_FE2625_ONE_OFF 40).asSep
  let pRoD := (CryptoRegionV2.rodata RODATA_EDWARDS_D_OFF 40).asSep
  let pRoI := (CryptoRegionV2.rodata RODATA_SQRT_M1_OFF 40).asSep
  let pRest := VerifyingKeyRegion vkPtr pkB axW ayW azW atW ⋆ pSig ⋆ pRoL ⋆ pRoOne ⋆
    pRoD ⋆ pRoI ⋆ frame
  let pCal := (CryptoRegionV2.word spCal calWords calW).asSep
  let pPad0 := (CryptoRegionV2.word spF 3 frmW).asSep
  let pSigInit := (CryptoRegionV2.byte (spF + 12#32) 64 (wordBytes (fun i => frmW (3 + i)))).asSep
  let pRExt0 := (CryptoRegionV2.word (spF + 76#32) 40 (fun i => frmW (19 + i))).asSep
  let pScrInit := (CryptoRegionV2.word (spF + 236#32) 41 (fun i => frmW (59 + i))).asSep
  let svW1 : Nat → BitVec 32 := fun i =>
    if i == 0 then s2Init else if i == 1 then s1Init
    else if i == 2 then s0Init else if i == 3 then ra else frmW (100 + i)
  let pSv1 := (CryptoRegionV2.word (spF + 400#32) 4 svW1).asSep
  have hVSv1 : (CryptoRegionV2.word (spF + 400#32) 4 svW1).Valid := ⟨hVSv.1, hVSv.2⟩
  -- 1. Prologue (`0x6001_3816..0x6001_383a`) -> `PC_SIG_TRY_FROM`
  let m0 : CryptoMemV2 :=
    ⟨.word (spF + 400#32) 4 (fun i => frmW (100 + i)), .empty, .empty, .empty, .empty, .empty⟩
  let m1 : CryptoMemV2 := ⟨.word (spF + 400#32) 4 svW1, .empty, .empty, .empty, .empty, .empty⟩
  let r0 := mkCryptoRegsV2 st.mach.data.regs
    [(.sp, .ptr 0 (spF + 400#32) 16#32), (.ra, .val ra), (.a0, .val vkPtr),
     (.a1, .val msgPtr), (.a2, .val (BitVec.ofNat 32 msg.length)), (.a3, .val sigPtr),
     (.s0, .val s0Init), (.s1, .val s1Init), (.s2, .val s2Init)]
  have hAg0 : r0.agrees m0 st.mach.data.regs := by
    apply mkCryptoRegsV2_agrees; intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · refine ⟨by simp, ?_, rfl⟩
      rw [hSp, hSp0Eq]; change spF + 416#32 = (spF + 400#32) + 16#32
      rw [BitVec.add_assoc spF]; rfl
    · exact ⟨by simp, hRa, trivial⟩
    · exact ⟨by simp, hA0, trivial⟩
    · exact ⟨by simp, hA1, trivial⟩
    · exact ⟨by simp, hA2, trivial⟩
    · exact ⟨by simp, hA3, trivial⟩
    · exact ⟨by simp, rfl, trivial⟩
    · exact ⟨by simp, rfl, trivial⟩
    · exact ⟨by simp, rfl, trivial⟩
  let frPro := pCal ⋆ pPad0 ⋆ pSigInit ⋆ pRExt0 ⋆ pScrInit ⋆ pRest
  have hM0 : m0.Matches frPro st.mach.data.dmem := by
    rw [st_split104 spF frmW] at hMem
    exact cryptoMemV2_mk1_matches hVSv (sep_ac (by
      dsimp only [frPro, pCal, pPad0, pSigInit, pRExt0, pScrInit, pRest, pSig,
        pRoL, pRoOne, pRoD, pRoI, spF]; ac_rfl) hMem)
  obtain ⟨cs1, st1, hT1, hB1, hL1, hPc1, hR1, hM1⟩ :=
    run_ow_mem tr_st_pro hcPro hPc hAg0 hM0 (pc1 := PC_SIG_TRY_FROM) (m1 := m1) rfl
  have hEq1 := Option.some.inj hT1
  have hSp1 : st1.mach.data.regs.get .sp = spF :=
    (evOw hR1 .sp (v := (spF + 400#32) + (16#32 + (-416#32))) (by rw [← hEq1]; try rfl)).trans
      (by rw [BitVec.add_assoc]; simp)
  have hA0_1 : st1.mach.data.regs.get .a0 = spF + 236#32 :=
    (evOw hR1 .a0 (v := (spF + 400#32) + (16#32 + (-416#32) + 236#32))
      (by rw [← hEq1]; try rfl)).trans (by rw [BitVec.add_assoc]; rfl)
  have hA1_1 : st1.mach.data.regs.get .a1 = sigPtr :=
    (evOw hR1 .a1 (v := 0#32 + sigPtr) (by rw [← hEq1]; try rfl)).trans (BitVec.zero_add _)
  have hRa1 : st1.mach.data.regs.get .ra = 0x6001383a#32 :=
    evOw hR1 .ra (v := 0x6001383a#32) (by rw [← hEq1]; try rfl)
  have hS0_1 : st1.mach.data.regs.get .s0 = vkPtr :=
    (evOw hR1 .s0 (v := 0#32 + vkPtr) (by rw [← hEq1]; try rfl)).trans (BitVec.zero_add _)
  have hS1_1 : st1.mach.data.regs.get .s1 = msgPtr :=
    (evOw hR1 .s1 (v := 0#32 + msgPtr) (by rw [← hEq1]; try rfl)).trans (BitVec.zero_add _)
  have hS2_1 : st1.mach.data.regs.get .s2 = BitVec.ofNat 32 msg.length :=
    (evOw hR1 .s2 (v := 0#32 + BitVec.ofNat 32 msg.length)
      (by rw [← hEq1]; try rfl)).trans (BitVec.zero_add _)
  -- 2. Call `InternalSignature::try_from(spF + 236, sigPtr)`
  let scrW0 := fun i => frmW (59 + i)
  let tail3B : Nat → UInt8 := fun i => wordBytes scrW0 (65 + i)
  have hScrSplit : pScrInit =
      (CryptoRegionV2.byte (spF + 236#32) 65 (wordBytes scrW0)).asSep ⋆
      (CryptoRegionV2.byte (spF + 301#32) 3 tail3B).asSep ⋆
      (CryptoRegionV2.word (spF + 304#32) 24 (fun i => frmW (76 + i))).asSep := by
    dsimp only [pScrInit, scrW0, tail3B]
    rw [wordRegionV2_split_at (spF + 236#32) 17 24 (fun i => frmW (59 + i)) (by decide),
        show (spF + 236#32) + BitVec.ofNat 32 (4 * 17) = spF + 304#32 by rw [BitVec.add_assoc]; rfl,
        wordRegionV2_eq_byteRegionV2 (spF + 236#32) 17 (fun i => frmW (59 + i)),
        byteRegionV2_split_at (spF + 236#32) 65 3 (wordBytes (fun i => frmW (59 + i))) (by decide),
        show (spF + 236#32) + BitVec.ofNat 32 65 = spF + 301#32 by rw [BitVec.add_assoc]; rfl,
        wordRegionV2_congr (spF + 304#32) 24 (fun i => frmW (59 + (17 + i)))
          (fun i => frmW (76 + i)) (fun i _ => by congr 1; omega)]
  obtain ⟨_, hVHiTF, hSpTF, hCalTF⟩ :=
    carve_top_stack (by decide : 0 < 168) (calW := calW) (by omega) hVCal
  let spTF := spCal + BitVec.ofNat 32 (4 * (calWords - 168))
  let pTail3 := (CryptoRegionV2.byte (spF + 301#32) 3 tail3B).asSep
  let pScrHi24 := (CryptoRegionV2.word (spF + 304#32) 24 (fun i => frmW (76 + i))).asSep
  let frTF := (CryptoRegionV2.word spCal (calWords - 168) calW).asSep ⋆
    pPad0 ⋆ pSigInit ⋆ pRExt0 ⋆ pTail3 ⋆ pScrHi24 ⋆ pSv1 ⋆
    VerifyingKeyRegion vkPtr pkB axW ayW azW atW ⋆ pRoOne ⋆ pRoD ⋆ pRoI ⋆ frame
  have hMTF : st1.mach.data.dmem =⋆
      (CryptoRegionV2.word spTF 168 (fun i => calW (calWords - 168 + i))).asSep ⋆
      (CryptoRegionV2.byte (spF + 236#32) 65 (wordBytes scrW0)).asSep ⋆
      pSig ⋆ pRoL ⋆ frTF := by
    have hm := (cryptoMemV2_mk1_unmatch hM1).2
    change st1.mach.data.dmem =⋆ pSv1 ⋆ frPro at hm
    dsimp only [frPro, pCal] at hm; rw [hCalTF, hScrSplit] at hm
    exact sep_ac (sep_ow_tf_in _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) hm
  have hSpTFNW : spTF.toNat + 672 < 2 ^ 32 := by
    have hLt : spCal.toNat + 4 * (calWords - 168) < 2 ^ 32 :=
      Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_left 4
        (Nat.le_trans (Nat.sub_le calWords 168) (Nat.le_add_right calWords 104))) _) hSpTotNW
    have hT : spTF.toNat = spCal.toNat + 4 * (calWords - 168) := bv32_add_ofNat_toNat_ow hLt
    rw [hT, Nat.add_assoc, show 4 * (calWords - 168) + 672 = 4 * calWords by
      rw [Nat.mul_sub_left_distrib, show 4 * 168 = 672 from rfl,
          Nat.sub_add_cancel (Nat.mul_le_mul_left 4 (by omega : 168 ≤ calWords))]]
    exact Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_left 4
      (Nat.le_add_right calWords 104)) _) hSpTotNW
  obtain ⟨_, st2, tfW', sretOut, hBTF, hLTF, hPc2, hSp2, hCal2, hM2, hDisc, hCopyOk⟩ :=
    bao1xBoot0_internalSignature_tryFrom_correct env st1 frTF spTF (spF + 236#32) sigPtr
      0x6001383a#32 (fun i => calW (calWords - 168 + i)) (wordBytes scrW0) sigB
      hPc1 (hSp1.trans hSpTF.symm) hA0_1 hA1_1 hRa1 (by decide) hVHiTF hSpTFNW
      (add_c_mod4_st hSpFAl (by decide) hSpFNW (by decide)) (add_c_lt_st hSpFNW (by decide))
      hSigAl hSigWrap hMTF
  let calW2 : Nat → BitVec 32 := fun i =>
    if i < calWords - 168 then calW i else tfW' (i - (calWords - 168))
  have hCalG2 := glue_top_stack (spCal := spCal) (N := calWords) (k := 168)
    calW tfW' (by omega) (by omega)
  have hSp2' : st2.mach.data.regs.get .sp = spF := hSp2.trans hSpTF
  have hS0_2 : st2.mach.data.regs.get .s0 = vkPtr :=
    (hCal2 .s0 (by simp [rvCalleeSaved])).trans hS0_1
  have hS1_2 : st2.mach.data.regs.get .s1 = msgPtr :=
    (hCal2 .s1 (by simp [rvCalleeSaved])).trans hS1_1
  have hS2_2 : st2.mach.data.regs.get .s2 = BitVec.ofNat 32 msg.length :=
    (hCal2 .s2 (by simp [rvCalleeSaved])).trans hS2_1
  -- 3. `LBU a0, 236(sp)` + `BNE a0, x0, +78`
  let mChk1 : CryptoMemV2 :=
    ⟨.byte (spF + 236#32) 65 sretOut, .empty, .empty, .empty, .empty, .empty⟩
  let r2 := mkCryptoRegsV2 st2.mach.data.regs [(.sp, .ptr 0 (spF + 236#32) (-236#32))]
  have hAg2 : r2.agrees mChk1 st2.mach.data.regs := by
    apply mkCryptoRegsV2_agrees; intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp
    exact ⟨by simp, hSp2'.trans (by dsimp only [RVal.eval]; rw [BitVec.add_assoc]; simp), rfl⟩
  have hVSret : (CryptoRegionV2.byte (spF + 236#32) 65 sretOut).Valid :=
    Nat.le_of_lt (add_c_lt_st hSpFNW (by decide))
  let frChk1 := (CryptoRegionV2.word spCal calWords calW2).asSep ⋆
    pPad0 ⋆ pSigInit ⋆ pRExt0 ⋆ pTail3 ⋆ pScrHi24 ⋆ pSv1 ⋆ pRest
  have hMChk1 : mChk1.Matches frChk1 st2.mach.data.dmem := by
    apply cryptoMemV2_mk1_matches hVSret
    have hM2' := sep_ac (sep_ow_tf_out _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) hM2
    rw [hCalG2] at hM2'; exact hM2'
  obtain ⟨cs3, st3, hT3, hB3, hL3, hPc3, hR3, hM3⟩ :=
    run_ow_mem tr_st_chk1 hcChk1 hPc2 hAg2 hMChk1 (pc1 := 0x6001383e#32) (m1 := mChk1) rfl
  have hEq3 := Option.some.inj hT3
  have hA0_3 : st3.mach.data.regs.get .a0 = (sretOut 0).toBitVec.zeroExtend 32 :=
    evOw hR3 .a0 (v := (sretOut 0).toBitVec.zeroExtend 32) (by rw [← hEq3]; try rfl)
  have hSp3 : st3.mach.data.regs.get .sp = spF :=
    (evOw hR3 .sp (v := (spF + 236#32) + (-236#32)) (by rw [← hEq3]; try rfl)).trans
      (by rw [BitVec.add_assoc]; simp)
  have hS0_3 : st3.mach.data.regs.get .s0 = vkPtr :=
    (evOw hR3 .s0 (v := st2.mach.data.regs.get .s0) (by rw [← hEq3]; try rfl)).trans hS0_2
  have hS1_3 : st3.mach.data.regs.get .s1 = msgPtr :=
    (evOw hR3 .s1 (v := st2.mach.data.regs.get .s1) (by rw [← hEq3]; try rfl)).trans hS1_2
  have hS2_3 : st3.mach.data.regs.get .s2 = BitVec.ofNat 32 msg.length :=
    (evOw hR3 .s2 (v := st2.mach.data.regs.get .s2) (by rw [← hEq3]; try rfl)).trans hS2_2
  obtain ⟨st4, hS4, hL4, hPc4, hR4, hD4⟩ := boot0Step_bne env hPc3 hBr383e (by decide)
  let sret68 : Nat → UInt8 := fun i => if i < 65 then sretOut i else tail3B (i - 65)
  have hMerge68 : (CryptoRegionV2.byte (spF + 236#32) 65 sretOut).asSep ⋆ pTail3 =
      (CryptoRegionV2.byte (spF + 236#32) 68 sret68).asSep := by
    rw [byteRegionV2_split_at (spF + 236#32) 65 3 sret68 (by decide),
        show (spF + 236#32) + BitVec.ofNat 32 65 = spF + 301#32 by rw [BitVec.add_assoc]; rfl,
        byteRegionV2_congr (spF + 236#32) 65 sret68 sretOut (fun i hi => by simp [sret68, hi]),
        byteRegionV2_congr (spF + 301#32) 3 (fun i => sret68 (65 + i)) tail3B
          (fun i _ => by simp [sret68, show ¬(65 + i < 65) by omega])]
  by_cases hSLt : leBytesToNat sL < edL
  · -- ACCEPT `S < edL`: `BNE` not taken -> `0x6001_3840` -> Phase 1 (`memcpy64` + `decompress`)
    have hD0 : sretOut 0 = 0 := by rw [hDisc]; exact ite_eq_left hSLt
    have hBr4 : (st3.mach.data.regs.get .a0 == st3.mach.data.regs.get .x0) = true := by
      rw [hA0_3, hD0]; rfl
    simp only [bne, hBr4, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hPc4
    have hM4 : st4.mach.data.dmem =⋆
        (CryptoRegionV2.word spCal calWords calW2).asSep ⋆ pPad0 ⋆ pSigInit ⋆ pRExt0 ⋆
        (CryptoRegionV2.byte (spF + 236#32) 68 sret68).asSep ⋆ pScrHi24 ⋆ pSv1 ⋆ pRest := by
      rw [hD4]; have hm := (cryptoMemV2_mk1_unmatch hM3).2
      change st3.mach.data.dmem =⋆
        (CryptoRegionV2.byte (spF + 236#32) 65 sretOut).asSep ⋆ frChk1 at hm
      have hm' : st3.mach.data.dmem =⋆
          ((CryptoRegionV2.byte (spF + 236#32) 65 sretOut).asSep ⋆ pTail3) ⋆
          (CryptoRegionV2.word spCal calWords calW2).asSep ⋆ pPad0 ⋆ pSigInit ⋆ pRExt0 ⋆
          pScrHi24 ⋆ pSv1 ⋆ pRest := sep_ac (by dsimp only [frChk1]; ac_rfl) hm
      rw [hMerge68] at hm'; exact sep_ac (by ac_rfl) hm'
    obtain ⟨_, stF, calWF, frmWF, hBTail, hRdsAll, hPcF, hSpF', hS0F, hS1F, hS2F, hMF, hCases,
            hSnd1, hCmp1⟩ :=
      st_phase1_decompress_tail env ow calWords hCal
        st st4 (hL4.trans (hL3.trans (hLTF.trans hL1)))
        frame spCal vkPtr msgPtr sigPtr ra s0Init s1Init s2Init calW2 frmW axW ayW azW atW
        svW1 pkB sigB sret68 msg A hPc4 (by rw [hR4]; exact hSp3) (by rw [hR4]; exact hS0_3)
        (by rw [hR4]; exact hS1_3) (by rw [hR4]; exact hS2_3) hRaAl hSpAl hSpSram hVkAl hVkWrap
        hVkDom hMsgLen hMsgWrap hRemAl hBX hBY hBZ hBT hAX hAY hAZ hAT hSLt
        (fun j hj => by
          simp only [sret68, show j + 1 < 65 by omega, ↓reduceIte]; exact hCopyOk hSLt j hj)
        rfl rfl rfl rfl hLayF hMsgF
        (sep_ac (by
          dsimp only [pPad0, pSigInit, pRExt0, pScrHi24, pSv1, pRest, pSig,
            pRoL, pRoOne, pRoD, pRoI, spF]; ac_rfl) hM4)
    refine ⟨_, stF, calWF, frmWF,
      (((hB1.trans hBTF).trans hB3).trans (boot0Steps_one hS4)).trans hBTail,
      hRdsAll, hPcF, hSpF', hS0F, hS1F, hS2F, hMF, hCases,
      fun hCh h0 => ⟨hSLt, hSnd1 hCh h0⟩, fun hCh _ hDec hNSR hNSA => hCmp1 hCh hDec hNSR hNSA⟩
  · -- REJECT `S ≥ edL`: `BNE` taken -> `0x6001_388c` -> `st_reject`
    have hD1 : sretOut 0 = 1 := by rw [hDisc]; exact ite_eq_right hSLt
    have hBr4 : (st3.mach.data.regs.get .a0 == st3.mach.data.regs.get .x0) = false := by
      rw [hA0_3, hD1]; rfl
    simp only [bne, hBr4, Bool.not_false, ↓reduceIte] at hPc4
    obtain ⟨scrW2, hScrG2⟩ := wordRegionV2_glue2 (spF + 236#32) 17 24
      (bytesWord sret68) (fun i => frmW (76 + i)) (by decide)
    rw [show (spF + 236#32) + BitVec.ofNat 32 (4 * 17) = spF + 304#32 by
        rw [BitVec.add_assoc]; rfl] at hScrG2
    let frRej := (CryptoRegionV2.word spCal calWords calW2).asSep ⋆ pPad0 ⋆ pSigInit ⋆ pRExt0 ⋆
      (CryptoRegionV2.word (spF + 236#32) 41 scrW2).asSep ⋆ pRest
    obtain ⟨_, stF, hBRej, hLRej, hPcF, hSpF', hS0F, hS1F, hS2F, hA0F, hMF⟩ :=
      st_reject env st4 frRej spF ra s0Init s1Init s2Init svW1 hPc4 (by rw [hR4]; exact hSp3)
        hRaAl hVSv1 rfl rfl rfl rfl (by
          rw [hD4]; have hm := (cryptoMemV2_mk1_unmatch hM3).2
          change st3.mach.data.dmem =⋆
            (CryptoRegionV2.byte (spF + 236#32) 65 sretOut).asSep ⋆ frChk1 at hm
          have hm' : st3.mach.data.dmem =⋆
              (((CryptoRegionV2.byte (spF + 236#32) 65 sretOut).asSep ⋆ pTail3) ⋆ pScrHi24) ⋆
              pSv1 ⋆ ((CryptoRegionV2.word spCal calWords calW2).asSep ⋆ pPad0 ⋆ pSigInit ⋆
                pRExt0 ⋆ pRest) := sep_ac (by dsimp only [frChk1]; ac_rfl) hm
          rw [hMerge68, byteRegionV2_eq_wordRegionV2 (spF + 236#32) 17 sret68, hScrG2] at hm'
          exact sep_ac (by dsimp only [frRej, pSv1]; ac_rfl) hm')
    obtain ⟨frmWF, hFrmGF⟩ := st_glue104 spF frmW (wordBytes (fun i => frmW (3 + i)))
      (fun i => frmW (19 + i)) scrW2 svW1
    refine ⟨_, stF, calW2, frmWF,
      (((hB1.trans hBTF).trans hB3).trans (boot0Steps_one hS4)).trans hBRej,
      ⟨[], by rw [hLRej, hL4, hL3, hLTF, hL1]; rfl, Or.inl rfl⟩,
      hPcF, hSpF'.trans hSp0Eq.symm, hS0F, hS1F, hS2F, ?_, Or.inr hA0F,
      fun _ h0 => absurd (hA0F.symm.trans h0) (by decide), fun _ h => absurd h hSLt⟩
    have hMF' : stF.mach.data.dmem =⋆
        (CryptoRegionV2.word spCal calWords calW2).asSep ⋆
        (pPad0 ⋆ pSigInit ⋆ pRExt0 ⋆ (CryptoRegionV2.word (spF + 236#32) 41 scrW2).asSep ⋆ pSv1) ⋆
        pRest := sep_ac (by dsimp only [frRej, pSv1]; ac_rfl) hMF
    rw [hFrmGF] at hMF'
    exact sep_ac (by dsimp only [pRest, pSig, pRoL, pRoOne, pRoD, pRoI, spF]; ac_rfl) hMF'

/-- **Soundness Corollary for `VerifyingKey::verify_strict` (`0x6001_3816`, Obligation 3 of
`sigCheckCallContract_mk_rfc8032`, closing Audit R92 `P0-2`, `P1-6`, `P1-7`, `P1-8`):**
Quantifies directly over any observed `FirstReturnSteps` return `(n, stObs)` (NO self-assumed
inner existential `FirstReturnSteps`): whenever `stObs` returns `a0 = 0#32` under
`StrictMmioConsistent`, guarantees canonical `S < edL`, valid non-small-order `R`, non-small-order
`A`, RFC 8032 `edPointDecode` equivalence, and `VerifyRawRCalcSpec false pkL rL sL msg A rL`! -/
theorem bao1xBoot0_verify_strict_sound (env : MmioEnv 32) (ow : OuterWrapperContracts env)
    (calWords : Nat) (hCal : 612 ≤ calWords ∧ ow.verifyRaw.stackWords ≤ calWords)
    (stCall : MmioState 32) (frame : Mem 32 → Prop)
    (spCal vkPtr msgPtr sigPtr retPc : BitVec 32)
    (calW frmW axW ayW azW atW : Nat → BitVec 32) (pkB sigB : Nat → UInt8)
    (msg : List UInt8) (A : ExtPoint)
    (hPc : stCall.mach.pc = pc64 PC_VERIFY_STRICT)
    (hSp : stCall.mach.data.regs.get .sp = spCal + BitVec.ofNat 32 (4 * (calWords + 104)))
    (hA0 : stCall.mach.data.regs.get .a0 = vkPtr)
    (hA1 : stCall.mach.data.regs.get .a1 = msgPtr)
    (hA2 : stCall.mach.data.regs.get .a2 = BitVec.ofNat 32 msg.length)
    (hA3 : stCall.mach.data.regs.get .a3 = sigPtr)
    (hRa : stCall.mach.data.regs.get .ra = retPc) (hRaAl : retPc.toNat % 2 = 0)
    (hSpAl : spCal.toNat % 4 = 0) (hSpSram : InSramSpan spCal (4 * (calWords + 104)))
    (hVkAl : vkPtr.toNat % 4 = 0) (hVkWrap : vkPtr.toNat + 192 < 2 ^ 32)
    (hVkDom : vkPtr.toNat + 192 ≤ (BOOT0_START + BitVec.ofNat 32 RODATA_ED25519PH_DOM_OFF).toNat ∨
      (BOOT0_START + BitVec.ofNat 32 RODATA_ED25519PH_DOM_OFF).toNat + 32 ≤ vkPtr.toNat)
    (hMsgLen : msg.length < 2 ^ 32) (hMsgWrap : msgPtr.toNat + msg.length < 2 ^ 32)
    (hRemAl : 128 ≤ msg.length - 64 → (msgPtr + 64#32).toNat % 4 = 0)
    (hSigAl : sigPtr.toNat % 4 = 0) (hSigWrap : sigPtr.toNat + 64 < 2 ^ 32)
    (hBX : Fe2625Bnd (2 ^ 26) axW) (hBY : Fe2625Bnd (2 ^ 26) ayW)
    (hBZ : Fe2625Bnd (2 ^ 26) azW) (hBT : Fe2625Bnd (2 ^ 26) atW)
    (hAX : feVal axW % p25519 = A.X % p25519) (hAY : feVal ayW % p25519 = A.Y % p25519)
    (hAZ : feVal azW % p25519 = A.Z % p25519) (hAT : feVal atW % p25519 = A.T % p25519)
    (hLayF : LayoutPreservingFrame spCal (calWords + 104)
      (VerifyingKeyRegion vkPtr pkB axW ayW azW atW ⋆
       (CryptoRegionV2.byte sigPtr 64 sigB).asSep ⋆
       (CryptoRegionV2.rodata RODATA_BASEPOINT_L_OFF 36).asSep ⋆
       (CryptoRegionV2.rodata RODATA_FE2625_ONE_OFF 40).asSep ⋆
       (CryptoRegionV2.rodata RODATA_EDWARDS_D_OFF 40).asSep ⋆
       (CryptoRegionV2.rodata RODATA_SQRT_M1_OFF 40).asSep ⋆ frame))
    (hMsgF : MsgPreservingFrame spCal (calWords + 104) msgPtr msg
      (VerifyingKeyRegion vkPtr pkB axW ayW azW atW ⋆
       (CryptoRegionV2.byte sigPtr 64 sigB).asSep ⋆
       (CryptoRegionV2.rodata RODATA_BASEPOINT_L_OFF 36).asSep ⋆
       (CryptoRegionV2.rodata RODATA_FE2625_ONE_OFF 40).asSep ⋆
       (CryptoRegionV2.rodata RODATA_EDWARDS_D_OFF 40).asSep ⋆
       (CryptoRegionV2.rodata RODATA_SQRT_M1_OFF 40).asSep ⋆ frame))
    (hMem : stCall.mach.data.dmem =⋆
      (CryptoRegionV2.word spCal calWords calW).asSep ⋆
      (CryptoRegionV2.word (spCal + BitVec.ofNat 32 (4 * calWords)) 104 frmW).asSep ⋆
      VerifyingKeyRegion vkPtr pkB axW ayW azW atW ⋆
      (CryptoRegionV2.byte sigPtr 64 sigB).asSep ⋆
      (CryptoRegionV2.rodata RODATA_BASEPOINT_L_OFF 36).asSep ⋆
      (CryptoRegionV2.rodata RODATA_FE2625_ONE_OFF 40).asSep ⋆
      (CryptoRegionV2.rodata RODATA_EDWARDS_D_OFF 40).asSep ⋆
      (CryptoRegionV2.rodata RODATA_SQRT_M1_OFF 40).asSep ⋆ frame)
    (n : Nat) (stObs : MmioState 32)
    (hFirst : FirstReturnSteps env n retPc stCall stObs)
    (hUniqueRet : ∀ k st', Boot0Steps env k stCall st' → st'.mach.pc = pc64 retPc →
      st'.mach.data.regs.get .sp = spCal + BitVec.ofNat 32 (4 * (calWords + 104)) →
      (∃ pfx, st'.mmioLog = pfx ++ stCall.mmioLog ∧
        (pfx = [] ∨ (countOpt2Ifstart pfx = 1 ∧ countDigestReads pfx = 16))) →
      FirstReturnSteps env k retPc stCall st')
    (hCh : StrictMmioConsistent stCall stObs
      ((List.range 32).map sigB ++ (List.range 32).map pkB ++ msg))
    (hRes0 : stObs.mach.data.regs.get .a0 = 0#32) :
    let pkL : List UInt8 := (List.range 32).map pkB
    let rL : List UInt8 := (List.range 32).map sigB
    let sL : List UInt8 := (List.range 32).map (fun i => sigB (32 + i))
    let decR := dalekDecompressSpec sigB
    leBytesToNat sL < edL ∧ decR.1 = true ∧ decR.2.Valid ∧
    ¬edIsSmallOrder decR.2 ∧ ¬edIsSmallOrder A ∧
    (leBytesToNat rL % 2 ^ 255 < p25519 → edPointDecode rL = some decR.2) ∧
    VerifyRawRCalcSpec false pkL rL sL msg A rL := by
  obtain ⟨k, stRet, _, _, hB, hRds, hPc', hSp', _, _, _, _, _, hSound, _⟩ :=
    bao1xBoot0_verify_strict_correct env ow calWords hCal stCall frame spCal vkPtr msgPtr sigPtr
      retPc calW frmW axW ayW azW atW pkB sigB msg A hPc hSp hA0 hA1 hA2 hA3 hRa hRaAl hSpAl
      hSpSram hVkAl hVkWrap hVkDom hMsgLen hMsgWrap hRemAl hSigAl hSigWrap hBX hBY hBZ hBT hAX
      hAY hAZ hAT hLayF hMsgF hMem
  have hEq := (firstReturnSteps_unique hFirst (hUniqueRet k stRet hB hPc' hSp' hRds)).2
  subst hEq
  exact hSound hCh hRes0

/-! ## 4. Direct RFC 8032 `ed25519phVerifySpec` & `ed25519VerifyStrictSpec` Corollaries -/

private theorem range64_take32 (f : Nat → UInt8) :
    ((List.range 64).map f).take 32 = (List.range 32).map f := by
  rw [← List.map_take, show (List.range 64).take 32 = List.range 32 by decide]

private theorem range64_drop32 (f : Nat → UInt8) :
    ((List.range 64).map f).drop 32 = (List.range 32).map (fun i => f (32 + i)) := by
  rw [← List.map_drop, show (List.range 64).drop 32 = (List.range 32).map (32 + ·) by decide,
      List.map_map]; rfl

private theorem verifyRawRCalcSpec_implies_straus
    {prehashed : Bool} {pkBytes rBytes sBytes msg : List UInt8} {A : ExtPoint}
    (hAV : A.Valid) (hSLt : leBytesToNat sBytes < edL)
    (hSpec : VerifyRawRCalcSpec prehashed pkBytes rBytes sBytes msg A rBytes) :
    let domPrefix : List UInt8 := if prehashed then ed25519phDom2 1 [] else []
    let S := leBytesToNat sBytes
    let h := leBytesToNat (sha512 (domPrefix ++ rBytes ++ pkBytes ++ msg)) % edL
    ∃ R' : ExtPoint,
      R'.Valid ∧
      edPointEncode R' = rBytes ∧
      R'.Equiv (edPointAdd (edScalarmult S edPointBase) (edScalarmult h (edPointNeg A))) := by
  intro domPrefix S h
  rcases hSpec with ⟨hNaf, sNaf, i0, hI0, hDh, hSumH, hDs, hSumS, hTails, hEnc⟩
  have hNegAV : (edPointNeg A).Valid := edPointNeg_valid hAV
  have hTailH : ∀ j, i0 < j → j < 256 → i8Val (hNaf j) = 0 := fun j hj1 hj2 => by
    rw [(hTails j hj1 hj2).1]; rfl
  have hTailS : ∀ j, i0 < j → j < 256 → i8Val (sNaf j) = 0 := fun j hj1 hj2 => by
    rw [(hTails j hj1 hj2).2]; rfl
  obtain ⟨hPV, hPEqT, _⟩ := edPointEncode_projAsExt_straus_eq_edZMul hNegAV edPointBase_valid
    hDh hDs hI0 hTailH hTailS
  let R' := projAsExt (strausLoopSpec hNaf sNaf (edPointNeg A) edPointBase i0 edPointNeutral)
  have hS256 : S < 2 ^ 256 := Nat.lt_trans hSLt (by decide +kernel)
  have hH256 : h < 2 ^ 256 := Nat.lt_trans (Nat.mod_lt _ edL_pos) (by decide +kernel)
  have hZ1 : edZMul (nafSum hNaf) (edPointNeg A) = edNMul h (edPointNeg A) := by
    rw [hSumH]; rfl
  have hZ2 : edZMul (nafSum sNaf) edPointBase = edNMul S edPointBase := by
    rw [hSumS]; rfl
  rw [hZ1, hZ2] at hPEqT
  have hAddComm : (edPointAdd (edNMul h (edPointNeg A)) (edNMul S edPointBase)).Equiv
      (edPointAdd (edScalarmult S edPointBase) (edScalarmult h (edPointNeg A))) :=
    extPointEquiv_trans (edPointAdd_valid (edNMul_valid edPointBase_valid S)
        (edNMul_valid hNegAV h))
      (edPointAdd_comm _ _)
      (edPointAdd_congr (edNMul_valid edPointBase_valid S)
        (edScalarmult_valid edPointBase_valid S)
        (edNMul_valid hNegAV h) (edScalarmult_valid hNegAV h)
        (extPointEquiv_symm (edScalarmult_equiv_edNMul edPointBase_valid hS256))
        (extPointEquiv_symm (edScalarmult_equiv_edNMul hNegAV hH256)))
  exact ⟨R', hPV, hEnc.symm,
    extPointEquiv_trans
      (edPointAdd_valid (edNMul_valid hNegAV h) (edNMul_valid edPointBase_valid S))
      hPEqT hAddComm⟩

/-- **Direct RFC 8032 Ed25519ph Finale for `VerifyingKey::verify_prehashed` (`0x6000_6c72`,
`<= std3`, closing Audit R92 `P0-2`, `P1-6`, `P1-7`):**
Quantifies directly over any observed `FirstReturnSteps` return `(n, stObs)`: returning `a0 = 0#32`
under `PrehashedMmioConsistent` guarantees `ed25519phVerifySpec pkL sigL [] payload`! -/
theorem bao1xBoot0_verify_prehashed_implies_rfc8032 (env : MmioEnv 32)
    (ow : OuterWrapperContracts env) (calWords : Nat)
    (hCal : 168 ≤ calWords ∧ ow.verifyRaw.stackWords ≤ calWords)
    (stCall : MmioState 32) (frame : Mem 32 → Prop)
    (spCal vkPtr hasherPtr sigPtr retPc : BitVec 32)
    (calW frmW axW ayW azW atW hasherW : Nat → BitVec 32) (pkB sigB : Nat → UInt8)
    (payload : List UInt8) (A : ExtPoint)
    (hDecA : edPointDecode ((List.range 32).map pkB) = some A)
    (hHasher : ∀ j < 42, hasherW j =
      CombohashDriver.bytesU32LEAt (CombohashDriver.sha512HasherStateBytes payload) (4 * j))
    (hPc : stCall.mach.pc = pc64 PC_VERIFY_PREHASHED)
    (hSp : stCall.mach.data.regs.get .sp = spCal + BitVec.ofNat 32 (4 * (calWords + 80)))
    (hA0 : stCall.mach.data.regs.get .a0 = vkPtr)
    (hA1 : stCall.mach.data.regs.get .a1 = hasherPtr)
    (hA2 : stCall.mach.data.regs.get .a2 = sigPtr)
    (hRa : stCall.mach.data.regs.get .ra = retPc) (hRaAl : retPc.toNat % 2 = 0)
    (hSpAl : spCal.toNat % 4 = 0) (hSpSram : InSramSpan spCal (4 * (calWords + 80)))
    (hVkAl : vkPtr.toNat % 4 = 0) (hVkWrap : vkPtr.toNat + 192 < 2 ^ 32)
    (hVkDom : vkPtr.toNat + 192 ≤ (BOOT0_START + BitVec.ofNat 32 RODATA_ED25519PH_DOM_OFF).toNat ∨
      (BOOT0_START + BitVec.ofNat 32 RODATA_ED25519PH_DOM_OFF).toNat + 32 ≤ vkPtr.toNat)
    (hHAl : hasherPtr.toNat % 4 = 0) (hHWrap : hasherPtr.toNat + 168 < 2 ^ 32)
    (hSigAl : sigPtr.toNat % 4 = 0) (hSigWrap : sigPtr.toNat + 64 < 2 ^ 32)
    (hBX : Fe2625Bnd (2 ^ 26) axW) (hBY : Fe2625Bnd (2 ^ 26) ayW)
    (hBZ : Fe2625Bnd (2 ^ 26) azW) (hBT : Fe2625Bnd (2 ^ 26) atW)
    (hAX : feVal axW % p25519 = A.X % p25519) (hAY : feVal ayW % p25519 = A.Y % p25519)
    (hAZ : feVal azW % p25519 = A.Z % p25519) (hAT : feVal atW % p25519 = A.T % p25519)
    (hLayF : LayoutPreservingFrame spCal (calWords + 80)
      (VerifyingKeyRegion vkPtr pkB axW ayW azW atW ⋆
       (CryptoRegionV2.word hasherPtr 42 hasherW).asSep ⋆
       (CryptoRegionV2.byte sigPtr 64 sigB).asSep ⋆
       (CryptoRegionV2.rodata RODATA_BASEPOINT_L_OFF 36).asSep ⋆ frame))
    (hMem : stCall.mach.data.dmem =⋆
      (CryptoRegionV2.word spCal calWords calW).asSep ⋆
      (CryptoRegionV2.word (spCal + BitVec.ofNat 32 (4 * calWords)) 80 frmW).asSep ⋆
      VerifyingKeyRegion vkPtr pkB axW ayW azW atW ⋆
      (CryptoRegionV2.word hasherPtr 42 hasherW).asSep ⋆
      (CryptoRegionV2.byte sigPtr 64 sigB).asSep ⋆
      (CryptoRegionV2.rodata RODATA_BASEPOINT_L_OFF 36).asSep ⋆ frame)
    (n : Nat) (stObs : MmioState 32)
    (hFirst : FirstReturnSteps env n retPc stCall stObs)
    (hUniqueRet : ∀ k st', Boot0Steps env k stCall st' → st'.mach.pc = pc64 retPc →
      st'.mach.data.regs.get .sp = spCal + BitVec.ofNat 32 (4 * (calWords + 80)) →
      (∃ pfx, st'.mmioLog = pfx ++ stCall.mmioLog ∧
        (pfx = [] ∨ (countOpt2Ifstart pfx = 1 ∧ countDigestReads pfx = 32))) →
      FirstReturnSteps env k retPc stCall st')
    (hCh : PrehashedMmioConsistent stCall stObs payload
      (ed25519phDom2 1 [] ++ (List.range 32).map sigB ++ (List.range 32).map pkB ++ sha512 payload))
    (hRes0 : stObs.mach.data.regs.get .a0 = 0#32) :
    ed25519phVerifySpec ((List.range 32).map pkB) ((List.range 64).map sigB) [] payload := by
  obtain ⟨hAV, _, _⟩ := edPointDecode_valid hDecA
  obtain ⟨hSLt, hSpec⟩ :=
    bao1xBoot0_verify_prehashed_sound env ow calWords hCal stCall frame spCal vkPtr hasherPtr
      sigPtr retPc calW frmW axW ayW azW atW hasherW pkB sigB payload A hHasher hPc hSp hA0 hA1 hA2
      hRa hRaAl hSpAl hSpSram hVkAl hVkWrap hVkDom hHAl hHWrap hSigAl hSigWrap hBX hBY hBZ hBT
      hAX hAY hAZ hAT hLayF hMem n stObs hFirst hUniqueRet hCh hRes0
  obtain ⟨R', hR'V, hEnc, hStraus⟩ := verifyRawRCalcSpec_implies_straus hAV hSLt hSpec
  refine ed25519_straus_implies_verify_prehashed ((List.range 32).map pkB)
    ((List.range 64).map sigB) [] payload A R'
    (by decide) (by simp) (by simp) hDecA ?_ hR'V ?_ ?_
  · rw [range64_drop32]; exact hSLt
  · rw [range64_take32, range64_drop32]; exact hStraus
  · rw [range64_take32]; exact hEnc

/-- **Direct RFC 8032 Strict Finale for `VerifyingKey::verify_strict` (`0x6001_3816`, `<= std3`,
closing Audit R92 `P0-2`, `P1-6`, `P1-7`, `P1-8`):**
Quantifies directly over any observed `FirstReturnSteps` return `(n, stObs)`: returning `a0 = 0#32`
under `StrictMmioConsistent` guarantees `ed25519VerifyStrictSpec pkL sigL msg`! -/
theorem bao1xBoot0_verify_strict_implies_rfc8032 (env : MmioEnv 32)
    (ow : OuterWrapperContracts env) (calWords : Nat)
    (hCal : 612 ≤ calWords ∧ ow.verifyRaw.stackWords ≤ calWords)
    (stCall : MmioState 32) (frame : Mem 32 → Prop)
    (spCal vkPtr msgPtr sigPtr retPc : BitVec 32)
    (calW frmW axW ayW azW atW : Nat → BitVec 32) (pkB sigB : Nat → UInt8)
    (msg : List UInt8) (A : ExtPoint)
    (hDecA : edPointDecode ((List.range 32).map pkB) = some A)
    (hPc : stCall.mach.pc = pc64 PC_VERIFY_STRICT)
    (hSp : stCall.mach.data.regs.get .sp = spCal + BitVec.ofNat 32 (4 * (calWords + 104)))
    (hA0 : stCall.mach.data.regs.get .a0 = vkPtr)
    (hA1 : stCall.mach.data.regs.get .a1 = msgPtr)
    (hA2 : stCall.mach.data.regs.get .a2 = BitVec.ofNat 32 msg.length)
    (hA3 : stCall.mach.data.regs.get .a3 = sigPtr)
    (hRa : stCall.mach.data.regs.get .ra = retPc) (hRaAl : retPc.toNat % 2 = 0)
    (hSpAl : spCal.toNat % 4 = 0) (hSpSram : InSramSpan spCal (4 * (calWords + 104)))
    (hVkAl : vkPtr.toNat % 4 = 0) (hVkWrap : vkPtr.toNat + 192 < 2 ^ 32)
    (hVkDom : vkPtr.toNat + 192 ≤ (BOOT0_START + BitVec.ofNat 32 RODATA_ED25519PH_DOM_OFF).toNat ∨
      (BOOT0_START + BitVec.ofNat 32 RODATA_ED25519PH_DOM_OFF).toNat + 32 ≤ vkPtr.toNat)
    (hMsgLen : msg.length < 2 ^ 32) (hMsgWrap : msgPtr.toNat + msg.length < 2 ^ 32)
    (hRemAl : 128 ≤ msg.length - 64 → (msgPtr + 64#32).toNat % 4 = 0)
    (hSigAl : sigPtr.toNat % 4 = 0) (hSigWrap : sigPtr.toNat + 64 < 2 ^ 32)
    (hBX : Fe2625Bnd (2 ^ 26) axW) (hBY : Fe2625Bnd (2 ^ 26) ayW)
    (hBZ : Fe2625Bnd (2 ^ 26) azW) (hBT : Fe2625Bnd (2 ^ 26) atW)
    (hAX : feVal axW % p25519 = A.X % p25519) (hAY : feVal ayW % p25519 = A.Y % p25519)
    (hAZ : feVal azW % p25519 = A.Z % p25519) (hAT : feVal atW % p25519 = A.T % p25519)
    (hLayF : LayoutPreservingFrame spCal (calWords + 104)
      (VerifyingKeyRegion vkPtr pkB axW ayW azW atW ⋆
       (CryptoRegionV2.byte sigPtr 64 sigB).asSep ⋆
       (CryptoRegionV2.rodata RODATA_BASEPOINT_L_OFF 36).asSep ⋆
       (CryptoRegionV2.rodata RODATA_FE2625_ONE_OFF 40).asSep ⋆
       (CryptoRegionV2.rodata RODATA_EDWARDS_D_OFF 40).asSep ⋆
       (CryptoRegionV2.rodata RODATA_SQRT_M1_OFF 40).asSep ⋆ frame))
    (hMsgF : MsgPreservingFrame spCal (calWords + 104) msgPtr msg
      (VerifyingKeyRegion vkPtr pkB axW ayW azW atW ⋆
       (CryptoRegionV2.byte sigPtr 64 sigB).asSep ⋆
       (CryptoRegionV2.rodata RODATA_BASEPOINT_L_OFF 36).asSep ⋆
       (CryptoRegionV2.rodata RODATA_FE2625_ONE_OFF 40).asSep ⋆
       (CryptoRegionV2.rodata RODATA_EDWARDS_D_OFF 40).asSep ⋆
       (CryptoRegionV2.rodata RODATA_SQRT_M1_OFF 40).asSep ⋆ frame))
    (hMem : stCall.mach.data.dmem =⋆
      (CryptoRegionV2.word spCal calWords calW).asSep ⋆
      (CryptoRegionV2.word (spCal + BitVec.ofNat 32 (4 * calWords)) 104 frmW).asSep ⋆
      VerifyingKeyRegion vkPtr pkB axW ayW azW atW ⋆
      (CryptoRegionV2.byte sigPtr 64 sigB).asSep ⋆
      (CryptoRegionV2.rodata RODATA_BASEPOINT_L_OFF 36).asSep ⋆
      (CryptoRegionV2.rodata RODATA_FE2625_ONE_OFF 40).asSep ⋆
      (CryptoRegionV2.rodata RODATA_EDWARDS_D_OFF 40).asSep ⋆
      (CryptoRegionV2.rodata RODATA_SQRT_M1_OFF 40).asSep ⋆ frame)
    (n : Nat) (stObs : MmioState 32)
    (hFirst : FirstReturnSteps env n retPc stCall stObs)
    (hUniqueRet : ∀ k st', Boot0Steps env k stCall st' → st'.mach.pc = pc64 retPc →
      st'.mach.data.regs.get .sp = spCal + BitVec.ofNat 32 (4 * (calWords + 104)) →
      (∃ pfx, st'.mmioLog = pfx ++ stCall.mmioLog ∧
        (pfx = [] ∨ (countOpt2Ifstart pfx = 1 ∧ countDigestReads pfx = 16))) →
      FirstReturnSteps env k retPc stCall st')
    (hCh : StrictMmioConsistent stCall stObs
      ((List.range 32).map sigB ++ (List.range 32).map pkB ++ msg))
    (hRes0 : stObs.mach.data.regs.get .a0 = 0#32) :
    ed25519VerifyStrictSpec ((List.range 32).map pkB) ((List.range 64).map sigB) msg := by
  obtain ⟨hAV, _, _⟩ := edPointDecode_valid hDecA
  obtain ⟨hSLt, _, _, hNSR, hNSA, hDecImp, hSpec⟩ :=
    bao1xBoot0_verify_strict_sound env ow calWords hCal stCall frame spCal vkPtr msgPtr sigPtr
      retPc calW frmW axW ayW azW atW pkB sigB msg A hPc hSp hA0 hA1 hA2 hA3 hRa hRaAl hSpAl
      hSpSram hVkAl hVkWrap hVkDom hMsgLen hMsgWrap hRemAl hSigAl hSigWrap hBX hBY hBZ hBT hAX
      hAY hAZ hAT hLayF hMsgF hMem n stObs hFirst hUniqueRet hCh hRes0
  obtain ⟨R', hR'V, hEnc, hStraus⟩ := verifyRawRCalcSpec_implies_straus hAV hSLt hSpec
  have hYLt : leBytesToNat ((List.range 32).map sigB) % 2 ^ 255 < p25519 := by
    rw [← hEnc]; dsimp only [edPointEncode]; rw [leBytesToNat_natToLEBytes]
    have hyLt : feMul R'.Y (feInv R'.Z) < p25519 := feMul_lt _ _
    have hy255 : feMul R'.Y (feInv R'.Z) < 2 ^ 255 := Nat.lt_trans hyLt (by decide +kernel)
    have hx2 : feMul R'.X (feInv R'.Z) % 2 < 2 := Nat.mod_lt _ (by decide)
    have h256 : 2 ^ (8 * 32) = 2 * 2 ^ 255 := by decide +kernel
    have hMod256 : (feMul R'.Y (feInv R'.Z) + feMul R'.X (feInv R'.Z) % 2 * 2 ^ 255) %
        2 ^ (8 * 32) = feMul R'.Y (feInv R'.Z) + feMul R'.X (feInv R'.Z) % 2 * 2 ^ 255 :=
      Nat.mod_eq_of_lt (by rw [h256]; omega)
    rw [hMod256, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hy255]
    exact hyLt
  have hDecR : edPointDecode (((List.range 64).map sigB).take 32) =
      some (dalekDecompressSpec sigB).2 := by
    rw [range64_take32]; exact hDecImp hYLt
  refine ed25519_straus_implies_verify_strict ((List.range 32).map pkB)
    ((List.range 64).map sigB) msg A (dalekDecompressSpec sigB).2 R'
    (by simp) (by simp) hDecA hDecR hNSA hNSR ?_ hR'V ?_ ?_
  · rw [range64_drop32]; exact hSLt
  · rw [range64_take32, range64_drop32]; simpa using hStraus
  · rw [range64_take32]; exact hEnc

/-- **Zero-Hypothesis Concrete Non-Vacuity Witness for `Sha512FinalizeContract`, Trace-Scoped
MMIO Predicates, & Multi-Call Event-Count Separation (`outerWrapperContracts_nonvacuous`,
closing Audit R92 `P0-2`, R94 `P2-1`, & R96 `P0-1`/`P2-2`):**
1. Concretely inhabits `CombohashDoneLiveness env` and `Sha512FinalizeContract env` (via
   `sha512FinalizeContract_concrete`),
2. Concretely inhabits BOTH `PrehashedMmioConsistent` and `StrictMmioConsistent` on log-level
   states, directly refuting write-blind `MmioEnv` vacuity on `[0x00]` vs `[0x01]`, and
3. Certifies universal multi-call `OPT2 := 4` / digest-read count separation
   (`multiCall_countOpt2_separation`): appending `validate_image`'s mandatory `OPT2 := 4` reset
   (`0x6000_af70` / `0x6000_b1d4`) strictly excludes Visit #2 from the single-call `(1, 32)` /
   `(1, 16)` predicates across all 4 multi-call scenarios (paranoid recheck, `self_check 1 → 2`,
   `boot_order` fallback, and intra-`validate_image` 4-key loop).
*(For full concrete inhabitation of `OuterWrapperContracts env` including `VerifyRawContract env`,
see `Boot0Ed25519Finale.outerWrapperContracts_concrete_nonvacuous`!)* -/
theorem outerWrapperContracts_nonvacuous :
    ∃ (env : MmioEnv 32),
      CombohashDriver.CombohashDoneLiveness env ∧
      Nonempty (Sha512FinalizeContract env) ∧
      (∃ stCall stObs : MmioState 32,
        PrehashedMmioConsistent stCall stObs [0x00] [0x01]) ∧
      (∃ stCall stObs : MmioState 32,
        StrictMmioConsistent stCall stObs [0x00]) ∧
      (∃ stCall stObs : MmioState 32,
        StrictMmioConsistent stCall stObs [0x01]) ∧
      (∀ pfxAfter pfx1 : List (MmioEvent 32),
        let pfx2 := pfxAfter ++ [MmioEvent.write CombohashDriver.COMBOHASH_SFR_OPT2 4#32 32] ++ pfx1
        ((1 ≤ countOpt2Ifstart pfx1 ∨ 1 ≤ countOpt2Ifstart pfxAfter) →
          2 ≤ countOpt2Ifstart pfx2 ∧
          ¬(pfx2 = [] ∨ (countOpt2Ifstart pfx2 = 1 ∧ countDigestReads pfx2 = 32)) ∧
          ¬(pfx2 = [] ∨ (countOpt2Ifstart pfx2 = 1 ∧ countDigestReads pfx2 = 16))) ∧
        ((countDigestReads pfx1 = 0 ∧
          (countDigestReads pfxAfter = 0 ∨ countDigestReads pfxAfter = 8)) →
          ¬(pfx2 = [] ∨ (countOpt2Ifstart pfx2 = 1 ∧ countDigestReads pfx2 = 32)) ∧
          ¬(pfx2 = [] ∨ (countOpt2Ifstart pfx2 = 1 ∧ countDigestReads pfx2 = 16)))) := by
  let env : MmioEnv 32 :=
    { mmioRead := fun _ addr w =>
        if addr == CombohashDriver.COMBOHASH_SFR_FR then BitVec.ofNat w 1 else BitVec.ofNat w 0
      extMip := fun _ => 0#32 }
  have hLive : CombohashDriver.CombohashDoneLiveness env := fun _ =>
    ⟨0, by simp [env, CombohashDriver.COMBOHASH_SFR_FR]⟩
  let st0 : MmioState 32 := { mach := ⟨⟨{}, ∅, {}⟩, pc64 0#32⟩, mmioLog := [], tick := 0 }
  let mkRd (m : List UInt8) : List (MmioEvent 32) :=
    (List.range 16).map fun j =>
      MmioEvent.read (HW_SEG_LKEY_MEM + 0x600#32 + BitVec.ofNat 32 (4 * j))
        (CombohashDriver.bytesU32LEAt (sha512 m) (4 * j)) 32
  have hMatchMk : ∀ m, CombohashReadsMatch (mkRd m) m := fun m j hj v hv => by
    simp only [mkRd, List.mem_map, List.mem_range] at hv
    rcases hv with ⟨k, hk, hEq⟩
    have hAddr := (MmioEvent.read.inj hEq).1
    have hVal := (MmioEvent.read.inj hEq).2.1
    have hN := congrArg BitVec.toNat hAddr
    have hB : (HW_SEG_LKEY_MEM + 0x600#32).toNat = 0x4002_0600 := by decide
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, hB] at hN
    have hJk : k = j := by omega
    rw [← hVal, hJk]
  have hMemMk : ∀ m k (hk : k < 16),
      MmioEvent.read (HW_SEG_LKEY_MEM + 0x600#32 + BitVec.ofNat 32 (4 * k))
        (CombohashDriver.bytesU32LEAt (sha512 m) (4 * k)) 32 ∈ mkRd m := fun m k hk =>
    List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩
  refine ⟨env, hLive, ⟨sha512FinalizeContract_concrete env hLive⟩,
    ⟨st0, { st0 with mmioLog := mkRd [0x01] ++ mkRd [0x00] },
      mkRd [0x00], mkRd [0x01], rfl, hMemMk [0x00] 14 (by decide), hMatchMk [0x00],
      hMemMk [0x01] 0 (by decide), hMemMk [0x01] 14 (by decide), hMatchMk [0x01]⟩,
    ⟨st0, { st0 with mmioLog := mkRd [0x00] }, mkRd [0x00], rfl, hMatchMk [0x00]⟩,
    ⟨st0, { st0 with mmioLog := mkRd [0x01] }, mkRd [0x01], rfl, hMatchMk [0x01]⟩,
    fun pfxAfter pfx1 =>
      let h := multiCall_countOpt2_separation pfxAfter pfx1
      ⟨h.2.2.2.1, h.2.2.2.2⟩⟩

end

/-! ## 5. Axiom Purity Guards (`<= std3`, All Outer-Wrapper Theorems & Non-Vacuity Witness) -/

/--
info: 'LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.bao1xBoot0_verify_prehashed_correct'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms bao1xBoot0_verify_prehashed_correct

/--
info: 'LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.bao1xBoot0_verify_prehashed_sound'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms bao1xBoot0_verify_prehashed_sound

/--
info: 'LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.bao1xBoot0_verify_strict_correct'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms bao1xBoot0_verify_strict_correct

/--
info: 'LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.bao1xBoot0_verify_strict_sound'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms bao1xBoot0_verify_strict_sound

/--
info: 'LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.bao1xBoot0_verify_prehashed_implies_rfc8032'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms bao1xBoot0_verify_prehashed_implies_rfc8032

/--
info: 'LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.bao1xBoot0_verify_strict_implies_rfc8032'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms bao1xBoot0_verify_strict_implies_rfc8032

/--
info: 'LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.outerWrapperContracts_nonvacuous'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms outerWrapperContracts_nonvacuous

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0
