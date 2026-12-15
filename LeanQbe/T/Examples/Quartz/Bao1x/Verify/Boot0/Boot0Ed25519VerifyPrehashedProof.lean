/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0Ed25519OuterBase
import LeanQbe.T.Logic.FrameCalc.Lemmas
meta import LeanQbe.T.Logic.FrameCalc.Tactic

/-!
# Machine-Code Verification of `VerifyingKey::verify_prehashed` (`0x6000_6c72..0x6000_6d02`)
(`LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0Ed25519VerifyPrehashedProof`)

Strictly `<= std3` (`[propext, Classical.choice, Quot.sound]`), zero-`sorry`, zero-`native_decide`,
zero-`bv_decide` machine-code proof of ALL 47 instructions of `VerifyingKey::verify_prehashed`
directly over `Boot0Steps` on `bao1x-boot0.img`:
- Composes clean contracts for `InternalSignature::try_from` (`0x6001_1c42`), `Sha512::finalize`
  (`0x6000_6d02`), and `VerifyingKey::verify_raw` (`0x6001_2cfe`, `prehashed = 1`, `msgLen = 64`),
  with **ZERO-ASSUMPTION** `bao1xBoot0_memcpy_unaligned_64_from1`,
  `bao1xBoot0_memcpy_aligned_correct` (`168` B), and `bao1xBoot0_memcmp_correct` (`32` B).
- Exports `bao1xBoot0_verify_prehashed_correct` (forward biconditional) and
  `bao1xBoot0_verify_prehashed_sound` (Obligation 2 of `sigCheckCallContract_mk_rfc8032`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0

open Kraken.RISCV
open LeanQbe.T.Examples.Crypto.Ed25519
open LeanQbe.T.Examples.Crypto.Sha512.Spec

/-! ## 1. Private Certified Traces & Symbolic Execution Helpers -/

public section
abbrev PhTrace := List (BitVec 32 × Nat × Operation)
end

private noncomputable def tr_ph_pro : PhTrace := [
  (0x60006c72#32, 2, .ADDI .sp .sp (.int64 (-320))),
  (0x60006c74#32, 4, .SW .ra ⟨.sp, (.int64 316)⟩), (0x60006c78#32, 4, .SW .s0 ⟨.sp, (.int64 312)⟩),
  (0x60006c7c#32, 4, .SW .s1 ⟨.sp, (.int64 308)⟩), (0x60006c80#32, 2, .ADD .s1 .x0 .a1),
  (0x60006c82#32, 2, .ADD .s0 .x0 .a0), (0x60006c84#32, 2, .ADDI .a0 .sp (.int64 136)),
  (0x60006c86#32, 2, .ADD .a1 .x0 .a2), (0x60006c88#32, 4, .AUIPC .ra (.int64 0xb)),
  (0x60006c8c#32, 4, .JALR .ra .ra (.int64 (-70)))]
private noncomputable def tr_ph_chk : PhTrace := [(0x60006c90#32, 4, .LBU .a0 ⟨.sp, (.int64 136)⟩)]
private noncomputable def tr_ph_rej : PhTrace := [
  (0x60006c96#32, 2, .ADDI .a0 .x0 (.int64 1)), (0x60006c98#32, 2, .JAL .x0 (.int64 90))]
private noncomputable def tr_ph_c1 : PhTrace := [
  (0x60006c9a#32, 4, .ADDI .a1 .sp (.int64 137)), (0x60006c9e#32, 2, .ADDI .a0 .sp (.int64 8)),
  (0x60006ca0#32, 4, .ADDI .a2 .x0 (.int64 64)), (0x60006ca4#32, 4, .AUIPC .ra (.int64 0xd)),
  (0x60006ca8#32, 4, .JALR .ra .ra (.int64 336))]
private noncomputable def tr_ph_c2 : PhTrace := [
  (0x60006cac#32, 2, .ADDI .a0 .sp (.int64 136)), (0x60006cae#32, 4, .ADDI .a2 .x0 (.int64 168)),
  (0x60006cb2#32, 2, .ADD .a1 .x0 .s1), (0x60006cb4#32, 4, .AUIPC .ra (.int64 0xd)),
  (0x60006cb8#32, 4, .JALR .ra .ra (.int64 320))]
private noncomputable def tr_ph_c3 : PhTrace := [
  (0x60006cbc#32, 2, .ADDI .a0 .sp (.int64 72)), (0x60006cbe#32, 2, .ADDI .a1 .sp (.int64 136)),
  (0x60006cc0#32, 4, .AUIPC .ra (.int64 0x0)), (0x60006cc4#32, 4, .JALR .ra .ra (.int64 66))]
private noncomputable def tr_ph_c4 : PhTrace := [
  (0x60006cc8#32, 2, .ADDI .a0 .sp (.int64 136)), (0x60006cca#32, 2, .ADDI .a2 .sp (.int64 8)),
  (0x60006ccc#32, 2, .ADDI .a3 .x0 (.int64 1)), (0x60006cce#32, 2, .ADDI .a4 .sp (.int64 72)),
  (0x60006cd0#32, 4, .ADDI .a5 .x0 (.int64 64)), (0x60006cd4#32, 2, .ADD .a1 .x0 .s0),
  (0x60006cd6#32, 4, .AUIPC .ra (.int64 0xc)), (0x60006cda#32, 4, .JALR .ra .ra (.int64 40))]
private noncomputable def tr_ph_c5 : PhTrace := [
  (0x60006cde#32, 2, .ADDI .a0 .sp (.int64 136)), (0x60006ce0#32, 2, .ADDI .a1 .sp (.int64 8)),
  (0x60006ce2#32, 4, .ADDI .a2 .x0 (.int64 32)), (0x60006ce6#32, 4, .AUIPC .ra (.int64 0xd)),
  (0x60006cea#32, 4, .JALR .ra .ra (.int64 238))]
private noncomputable def tr_ph_sltu : PhTrace := [(0x60006cee#32, 4, .SLTU .a0 .x0 .a0)]
private noncomputable def tr_ph_epi : PhTrace := [
  (0x60006cf2#32, 4, .LW .ra ⟨.sp, (.int64 316)⟩), (0x60006cf6#32, 4, .LW .s0 ⟨.sp, (.int64 312)⟩),
  (0x60006cfa#32, 4, .LW .s1 ⟨.sp, (.int64 308)⟩), (0x60006cfe#32, 2, .ADDI .sp .sp (.int64 320))]

private theorem chk_ph_all :
    boot0CheckTrace tr_ph_pro ∧ boot0CheckTrace tr_ph_chk ∧ boot0CheckTrace tr_ph_rej ∧
    boot0CheckTrace tr_ph_c1 ∧ boot0CheckTrace tr_ph_c2 ∧ boot0CheckTrace tr_ph_c3 ∧
    boot0CheckTrace tr_ph_c4 ∧ boot0CheckTrace tr_ph_c5 ∧ boot0CheckTrace tr_ph_sltu ∧
    boot0CheckTrace tr_ph_epi ∧
    boot0FetchDecode 0x60006c94#32 = some (2, ⟨.BEQ .a0 .x0 (.int64 6)⟩) ∧
    boot0FetchDecode 0x60006d00#32 = some (2, ⟨.JALR .x0 .ra (.int64 0)⟩) := by decide

public section

@[expose] def mEmpPh : CryptoMemV2 := ⟨.empty, .empty, .empty, .empty, .empty, .empty⟩

private theorem emp_matches_ph (dmem : Mem 32) : mEmpPh.Matches (fun d => d = dmem) dmem := by
  refine ⟨trivial, trivial, trivial, trivial, trivial, trivial, ?_⟩
  unfold mEmpPh CryptoMemV2.asSep CryptoRegionV2.asSep; simp only [Std.ExtHashMap.emp_sep]

private theorem emp_unmatch_ph {dmem dmem' : Mem 32}
    (h : mEmpPh.Matches (fun d => d = dmem) dmem') : dmem' = dmem := by
  rcases h with ⟨_, _, _, _, _, _, hS⟩
  unfold mEmpPh CryptoMemV2.asSep CryptoRegionV2.asSep at hS
  simp only [Std.ExtHashMap.emp_sep] at hS; exact hS

theorem run_ph_mem {env : MmioEnv 32} (tr : PhTrace) (hChk : boot0CheckTrace tr)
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

theorem run_ph_alu {env : MmioEnv 32} (tr : PhTrace) (hChk : boot0CheckTrace tr)
    {pc0 pc1 : BitVec 32} {cr0 : CryptoRegsV2} {st : MmioState 32}
    (hPc : st.mach.pc = pc64 pc0) (hAg : cr0.agrees mEmpPh st.mach.data.regs)
    (hRun : (cryptoSymTraceV2 tr ⟨pc0, cr0, mEmpPh⟩).map (fun s => (s.pc, s.mem)) =
      some (pc1, mEmpPh)) :
    ∃ (cs' : CryptoSymStateV2) (st' : MmioState 32),
      cryptoSymTraceV2 tr ⟨pc0, cr0, mEmpPh⟩ = some cs' ∧ Boot0Steps env tr.length st st' ∧
      st'.mmioLog = st.mmioLog ∧ st'.mach.pc = pc64 pc1 ∧
      cs'.regs.agrees mEmpPh st'.mach.data.regs ∧ st'.mach.data.dmem = st.mach.data.dmem := by
  obtain ⟨cs', st', hT, hB, hL, hPc', hR', hM'⟩ :=
    run_ph_mem tr hChk hPc hAg (emp_matches_ph st.mach.data.dmem) hRun
  exact ⟨cs', st', hT, hB, hL, hPc', hR', emp_unmatch_ph hM'⟩

theorem evPh {m : CryptoMemV2} {cr : CryptoRegsV2} {rf : RegFile 32}
    (h : cr.agrees m rf) (r : Reg) {v : BitVec 32} (hv : (cr.get r).eval = v) :
    rf.get r = v := (h r).1.trans hv

private theorem bv32_add_toNat_of_lt {a c : BitVec 32} (h : a.toNat + c.toNat < 2 ^ 32) :
    (a + c).toNat = a.toNat + c.toNat := by
  rw [BitVec.toNat_add, Nat.mod_eq_of_lt h]

theorem valid_off_word {p c : BitVec 32} {n m : Nat} {w : Nat → BitVec 32}
    (hAl : p.toNat % 4 = 0) (hc4 : c.toNat % 4 = 0) (hNW : p.toNat + m < 2 ^ 32)
    (hFit : c.toNat + 4 * n ≤ m) : (CryptoRegionV2.word (p + c) n w).Valid :=
  ⟨by rw [bv32_add_toNat_of_lt (by omega)]; omega,
   by rw [bv32_add_toNat_of_lt (by omega)]; omega⟩

theorem add_c_lt {p c : BitVec 32} {len m : Nat} (hNW : p.toNat + m < 2 ^ 32)
    (hFit : c.toNat + len ≤ m) : (p + c).toNat + len < 2 ^ 32 := by
  rw [bv32_add_toNat_of_lt (by omega)]; omega

theorem add_c_mod4 {p c : BitVec 32} {m : Nat} (hAl : p.toNat % 4 = 0)
    (hc4 : c.toNat % 4 = 0) (hNW : p.toNat + m < 2 ^ 32) (hFit : c.toNat ≤ m) :
    (p + c).toNat % 4 = 0 := by
  rw [bv32_add_toNat_of_lt (by omega)]; omega

end

private theorem ph_split80 (spF : BitVec 32) (w : Nat → BitVec 32) :
    (CryptoRegionV2.word spF 80 w).asSep =
      (CryptoRegionV2.word spF 2 w).asSep ⋆
      (CryptoRegionV2.byte (spF + 8#32) 64 (wordBytes (fun i => w (2 + i)))).asSep ⋆
      (CryptoRegionV2.word (spF + 72#32) 16 (fun i => w (18 + i))).asSep ⋆
      (CryptoRegionV2.word (spF + 136#32) 42 (fun i => w (34 + i))).asSep ⋆
      (CryptoRegionV2.word (spF + 304#32) 1 (fun i => w (76 + i))).asSep ⋆
      (CryptoRegionV2.word (spF + 308#32) 3 (fun i => w (77 + i))).asSep := by
  rw [wordRegionV2_split_at spF 2 78 w (by decide),
      show BitVec.ofNat 32 (4 * 2) = 8#32 from rfl,
      wordRegionV2_split_at (spF + 8#32) 16 62 (fun i => w (2 + i)) (by decide),
      show (spF + 8#32) + BitVec.ofNat 32 (4 * 16) = spF + 72#32 by rw [BitVec.add_assoc]; rfl,
      wordRegionV2_eq_byteRegionV2 (spF + 8#32) 16 (fun i => w (2 + i)),
      wordRegionV2_congr (spF + 72#32) 62 (fun i => w (2 + (16 + i))) (fun i => w (18 + i))
        (fun i _ => by congr 1; omega),
      wordRegionV2_split_at (spF + 72#32) 16 46 (fun i => w (18 + i)) (by decide),
      show (spF + 72#32) + BitVec.ofNat 32 (4 * 16) = spF + 136#32 by rw [BitVec.add_assoc]; rfl,
      wordRegionV2_congr (spF + 136#32) 46 (fun i => w (18 + (16 + i))) (fun i => w (34 + i))
        (fun i _ => by congr 1; omega),
      wordRegionV2_split_at (spF + 136#32) 42 4 (fun i => w (34 + i)) (by decide),
      show (spF + 136#32) + BitVec.ofNat 32 (4 * 42) = spF + 304#32 by rw [BitVec.add_assoc]; rfl,
      wordRegionV2_congr (spF + 304#32) 4 (fun i => w (34 + (42 + i))) (fun i => w (76 + i))
        (fun i _ => by congr 1; omega),
      wordRegionV2_split_at (spF + 304#32) 1 3 (fun i => w (76 + i)) (by decide),
      show (spF + 304#32) + BitVec.ofNat 32 (4 * 1) = spF + 308#32 by rw [BitVec.add_assoc]; rfl,
      wordRegionV2_congr (spF + 308#32) 3 (fun i => w (76 + (1 + i))) (fun i => w (77 + i))
        (fun i _ => by congr 1; omega)]
  sep_perm

private theorem ph_glue80 (spF : BitVec 32)
    (w0 : Nat → BitVec 32) (bSig : Nat → UInt8)
    (wDig wScr wPad wSv : Nat → BitVec 32) :
    ∃ w : Nat → BitVec 32,
      (CryptoRegionV2.word spF 2 w0).asSep ⋆
      (CryptoRegionV2.byte (spF + 8#32) 64 bSig).asSep ⋆
      (CryptoRegionV2.word (spF + 72#32) 16 wDig).asSep ⋆
      (CryptoRegionV2.word (spF + 136#32) 42 wScr).asSep ⋆
      (CryptoRegionV2.word (spF + 304#32) 1 wPad).asSep ⋆
      (CryptoRegionV2.word (spF + 308#32) 3 wSv).asSep =
      (CryptoRegionV2.word spF 80 w).asSep := by
  rw [byteRegionV2_eq_wordRegionV2 (spF + 8#32) 16 bSig]
  obtain ⟨u1, h1⟩ := wordRegionV2_glue2 (spF + 304#32) 1 3 wPad wSv (by decide)
  rw [show (spF + 304#32) + BitVec.ofNat 32 (4 * 1) = spF + 308#32 by
      rw [BitVec.add_assoc]; rfl] at h1
  obtain ⟨u2, h2⟩ := wordRegionV2_glue2 (spF + 136#32) 42 4 wScr u1 (by decide)
  rw [show (spF + 136#32) + BitVec.ofNat 32 (4 * 42) = spF + 304#32 by
      rw [BitVec.add_assoc]; rfl] at h2
  obtain ⟨u3, h3⟩ := wordRegionV2_glue2 (spF + 72#32) 16 46 wDig u2 (by decide)
  rw [show (spF + 72#32) + BitVec.ofNat 32 (4 * 16) = spF + 136#32 by
      rw [BitVec.add_assoc]; rfl] at h3
  obtain ⟨u4, h4⟩ := wordRegionV2_glue2 (spF + 8#32) 16 62 (bytesWord bSig) u3 (by decide)
  rw [show (spF + 8#32) + BitVec.ofNat 32 (4 * 16) = spF + 72#32 by
      rw [BitVec.add_assoc]; rfl] at h4
  obtain ⟨u5, h5⟩ := wordRegionV2_glue2 spF 2 78 w0 u4 (by decide)
  rw [show BitVec.ofNat 32 (4 * 2) = 8#32 from rfl] at h5
  refine ⟨u5, ?_⟩
  rw [← h5, ← h4, ← h3, ← h2, ← h1]; sep_perm

private theorem ph_epilogue (env : MmioEnv 32) (st : MmioState 32) (fr : Mem 32 → Prop)
    (spF ra s0Init s1Init a0Val : BitVec 32) (svW : Nat → BitVec 32)
    (hPc : st.mach.pc = pc64 0x60006cf2#32)
    (hSp : st.mach.data.regs.get .sp = spF)
    (hA0 : st.mach.data.regs.get .a0 = a0Val)
    (hRaAl : ra.toNat % 2 = 0)
    (hVSv : (CryptoRegionV2.word (spF + 308#32) 3 svW).Valid)
    (hSv0 : svW 0 = s1Init) (hSv1 : svW 1 = s0Init) (hSv2 : svW 2 = ra)
    (hMem : st.mach.data.dmem =⋆ (CryptoRegionV2.word (spF + 308#32) 3 svW).asSep ⋆ fr) :
    ∃ (k : Nat) (st' : MmioState 32),
      Boot0Steps env k st st' ∧ st'.mmioLog = st.mmioLog ∧ st'.mach.pc = pc64 ra ∧
      st'.mach.data.regs.get .sp = spF + 320#32 ∧
      st'.mach.data.regs.get .s0 = s0Init ∧ st'.mach.data.regs.get .s1 = s1Init ∧
      st'.mach.data.regs.get .a0 = a0Val ∧
      (st'.mach.data.dmem =⋆ (CryptoRegionV2.word (spF + 308#32) 3 svW).asSep ⋆ fr) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, hcEpi, _, hRet⟩ := chk_ph_all
  let m0 : CryptoMemV2 := ⟨.word (spF + 308#32) 3 svW, .empty, .empty, .empty, .empty, .empty⟩
  let r0 := mkCryptoRegsV2 st.mach.data.regs
    [(.sp, .ptr 0 (spF + 308#32) (-308#32)), (.a0, .val a0Val)]
  have hAg0 : r0.agrees m0 st.mach.data.regs := by
    apply mkCryptoRegsV2_agrees; intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact ⟨by simp, hSp.trans (by dsimp only [RVal.eval]; rw [BitVec.add_assoc]; simp), rfl⟩
    · exact ⟨by simp, hA0, trivial⟩
  obtain ⟨cs1, st1, hT1, hB1, hL1, hPc1, hR1, hM1⟩ :=
    run_ph_mem tr_ph_epi hcEpi hPc hAg0 (cryptoMemV2_mk1_matches hVSv hMem) rfl
  have hEq1 := Option.some.inj hT1
  have hRa1 : st1.mach.data.regs.get .ra = ra :=
    (evPh hR1 .ra (v := svW 2) (by rw [← hEq1]; try rfl)).trans hSv2
  obtain ⟨st2, hS2, hL2, hPc2, hR2, hD2⟩ := boot0Step_ret env hPc1 hRa1 hRaAl hRet
  refine ⟨_, st2, hB1.trans (boot0Steps_one hS2), by rw [hL2, hL1], hPc2,
    by rw [hR2, evPh hR1 .sp (v := (spF + 308#32) + ((-308#32) + 320#32))
        (by rw [← hEq1]; try rfl), BitVec.add_assoc]; rfl,
    by rw [hR2]; exact (evPh hR1 .s0 (v := svW 1) (by rw [← hEq1]; try rfl)).trans hSv1,
    by rw [hR2]; exact (evPh hR1 .s1 (v := svW 0) (by rw [← hEq1]; try rfl)).trans hSv0,
    by rw [hR2]; exact evPh hR1 .a0 (v := a0Val) (by rw [← hEq1]; try rfl),
    by rw [hD2]; exact (cryptoMemV2_mk1_unmatch hM1).2⟩

private theorem ph_finish_cmp_epilogue (env : MmioEnv 32) (calWords : Nat)
    (st13 : MmioState 32) (pRest : Mem 32 → Prop)
    (spCal spF ra s0Init s1Init : BitVec 32)
    (calW12 frmW hCopyW' svW1 : Nat → BitVec 32)
    (sigB rCalcB : Nat → UInt8) (dBytes : List UInt8)
    (hPc13 : st13.mach.pc = pc64 PC_MEMCMP)
    (hSp13 : st13.mach.data.regs.get .sp = spF)
    (hA0_13 : st13.mach.data.regs.get .a0 = spF + 136#32)
    (hA1_13 : st13.mach.data.regs.get .a1 = spF + 8#32)
    (hA2_13 : st13.mach.data.regs.get .a2 = 32#32)
    (hRa_13 : st13.mach.data.regs.get .ra = 0x60006cee#32)
    (hRaAl : ra.toNat % 2 = 0) (hSpFNW : spF.toNat + 320 < 2 ^ 32)
    (hVSv1 : (CryptoRegionV2.word (spF + 308#32) 3 svW1).Valid)
    (hSv0 : svW1 0 = s1Init) (hSv1 : svW1 1 = s0Init) (hSv2 : svW1 2 = ra)
    (hMCmp : st13.mach.data.dmem =⋆
      (CryptoRegionV2.byte (spF + 136#32) 32 rCalcB).asSep ⋆
      (CryptoRegionV2.byte (spF + 8#32) 32 sigB).asSep ⋆
      ((CryptoRegionV2.word spCal calWords calW12).asSep ⋆
       (CryptoRegionV2.word spF 2 frmW).asSep ⋆
       (CryptoRegionV2.byte (spF + 40#32) 32 (fun i => sigB (32 + i))).asSep ⋆
       (CryptoRegionV2.byte (spF + 72#32) 64 (fun i => dBytes.getD i 0)).asSep ⋆
       (CryptoRegionV2.word (spF + 168#32) 34 (fun i => hCopyW' (8 + i))).asSep ⋆
       (CryptoRegionV2.word (spF + 304#32) 1 (fun i => frmW (76 + i))).asSep ⋆
       (CryptoRegionV2.word (spF + 308#32) 3 svW1).asSep ⋆ pRest)) :
    ∃ (k : Nat) (stF : MmioState 32) (frmWF : Nat → BitVec 32),
      Boot0Steps env k st13 stF ∧ stF.mmioLog = st13.mmioLog ∧
      stF.mach.pc = pc64 ra ∧ stF.mach.data.regs.get .sp = spF + 320#32 ∧
      stF.mach.data.regs.get .s0 = s0Init ∧ stF.mach.data.regs.get .s1 = s1Init ∧
      (stF.mach.data.dmem =⋆
        (CryptoRegionV2.word spCal calWords calW12).asSep ⋆
        (CryptoRegionV2.word spF 80 frmWF).asSep ⋆ pRest) ∧
      (stF.mach.data.regs.get .a0 = 0#32 ∨ stF.mach.data.regs.get .a0 = 1#32) ∧
      (stF.mach.data.regs.get .a0 = 0#32 ↔
        (List.range 32).map rCalcB = (List.range 32).map sigB) := by
  have hcSltu := chk_ph_all.2.2.2.2.2.2.2.2.1
  let pPad0 := (CryptoRegionV2.word spF 2 frmW).asSep
  let pHCopyHi34 := (CryptoRegionV2.word (spF + 168#32) 34 (fun i => hCopyW' (8 + i))).asSep
  let pPad1 := (CryptoRegionV2.word (spF + 304#32) 1 (fun i => frmW (76 + i))).asSep
  let pSv1 := (CryptoRegionV2.word (spF + 308#32) 3 svW1).asSep
  let frCmp := (CryptoRegionV2.word spCal calWords calW12).asSep ⋆
    pPad0 ⋆ (CryptoRegionV2.byte (spF + 40#32) 32 (fun i => sigB (32 + i))).asSep ⋆
    (CryptoRegionV2.byte (spF + 72#32) 64 (fun i => dBytes.getD i 0)).asSep ⋆
    pHCopyHi34 ⋆ pPad1 ⋆ pSv1 ⋆ pRest
  obtain ⟨_, st14, hBCmp, hLCmp, hPc14, hSp14, hM14, hCmpIff⟩ :=
    stepMemcmp32_v2 env st13 frCmp (spF + 136#32) (spF + 8#32) 0x60006cee#32 rCalcB sigB
      hPc13 hA0_13 hA1_13 hA2_13 hRa_13 (by decide)
      (by rw [bv32_add_ofNat_toNat_ow (i := 136) (by omega)]; omega)
      (by rw [bv32_add_ofNat_toNat_ow (i := 8) (by omega)]; omega) hMCmp
  let cmpRes := st14.mach.data.regs.get .a0
  have hSp14' : st14.mach.data.regs.get .sp = spF := hSp14.trans hSp13
  let r14 := mkCryptoRegsV2 st14.mach.data.regs [(.sp, .val spF), (.a0, .val cmpRes)]
  have hAg14 : r14.agrees mEmpPh st14.mach.data.regs := by
    apply mkCryptoRegsV2_agrees; intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact ⟨by simp, hSp14', trivial⟩
    · exact ⟨by simp, rfl, trivial⟩
  obtain ⟨cs15, st15, hT15, hB15, hL15, hPc15, hR15, hD15⟩ :=
    run_ph_alu tr_ph_sltu hcSltu hPc14 hAg14 (pc1 := 0x60006cf2#32) rfl
  have hEq15 := Option.some.inj hT15
  let a0Out := if (0#32 : BitVec 32).ult cmpRes then 1#32 else 0#32
  let frEpi := (CryptoRegionV2.word spCal calWords calW12).asSep ⋆
    pPad0 ⋆ (CryptoRegionV2.byte (spF + 8#32) 32 sigB).asSep ⋆
    (CryptoRegionV2.byte (spF + 40#32) 32 (fun i => sigB (32 + i))).asSep ⋆
    (CryptoRegionV2.byte (spF + 72#32) 64 (fun i => dBytes.getD i 0)).asSep ⋆
    (CryptoRegionV2.byte (spF + 136#32) 32 rCalcB).asSep ⋆ pHCopyHi34 ⋆ pPad1 ⋆ pRest
  obtain ⟨_, stF, hBEpi, hLEpi, hPcF, hSpF', hS0F, hS1F, hA0F, hMF⟩ :=
    ph_epilogue env st15 frEpi spF ra s0Init s1Init a0Out svW1 hPc15
      (evPh hR15 .sp (v := spF) (by rw [← hEq15]; try rfl))
      (evPh hR15 .a0 (v := a0Out) (by rw [← hEq15]; try rfl))
      hRaAl hVSv1 hSv0 hSv1 hSv2
      (by rw [hD15]; dsimp -failIfUnchanged only [frCmp, frEpi, pSv1] at hM14 ⊢; fperm hM14)
  obtain ⟨scrWF, hScrGF⟩ := wordRegionV2_glue2 (spF + 136#32) 8 34
    (bytesWord rCalcB) (fun i => hCopyW' (8 + i)) (by decide)
  rw [show (spF + 136#32) + BitVec.ofNat 32 (4 * 8) = spF + 168#32 by
      rw [BitVec.add_assoc]; rfl] at hScrGF
  obtain ⟨frmWF, hFrmGF⟩ := ph_glue80 spF frmW sigB
    (bytesWord (fun i => dBytes.getD i 0)) scrWF (fun i => frmW (76 + i)) svW1
  refine ⟨_, stF, frmWF, (hBCmp.trans hB15).trans hBEpi, by rw [hLEpi, hL15, hLCmp],
    hPcF, hSpF', hS0F, hS1F, ?_, by rw [hA0F]; exact bv32_sltu_zero_cases cmpRes,
    by rw [hA0F, bv32_sltu_zero_eq_zero_iff, hCmpIff, list_range_map_eq_iff]⟩
  dsimp only [frEpi] at hMF
  rw [byteRegionV2_eq_wordRegionV2 (spF + 72#32) 16 (fun i => dBytes.getD i 0),
      byteRegionV2_eq_wordRegionV2 (spF + 136#32) 8 rCalcB] at hMF
  have hSigG : (CryptoRegionV2.byte (spF + 8#32) 32 sigB).asSep ⋆
      (CryptoRegionV2.byte (spF + 40#32) 32 (fun i => sigB (32 + i))).asSep =
      (CryptoRegionV2.byte (spF + 8#32) 64 sigB).asSep := by
    rw [byteRegionV2_split_at (spF + 8#32) 32 32 sigB (by decide),
        show (spF + 8#32) + BitVec.ofNat 32 32 = spF + 40#32 by rw [BitVec.add_assoc]; rfl]
  have hMF' : stF.mach.data.dmem =⋆
      (CryptoRegionV2.word spCal calWords calW12).asSep ⋆
      (pPad0 ⋆ ((CryptoRegionV2.byte (spF + 8#32) 32 sigB).asSep ⋆
        (CryptoRegionV2.byte (spF + 40#32) 32 (fun i => sigB (32 + i))).asSep) ⋆
       (CryptoRegionV2.word (spF + 72#32) 16
         (bytesWord (fun i => dBytes.getD i 0))).asSep ⋆
       ((CryptoRegionV2.word (spF + 136#32) 8 (bytesWord rCalcB)).asSep ⋆ pHCopyHi34) ⋆
       pPad1 ⋆ pSv1) ⋆ pRest := by dsimp -failIfUnchanged only [pSv1] at hMF ⊢; fperm hMF
  rw [hSigG, hScrGF, hFrmGF] at hMF'
  exact hMF'

private theorem ph_accept_tail (env : MmioEnv 32) (ow : OuterWrapperContracts env)
    (calWords : Nat)
    (hCal : 76 ≤ calWords ∧ ow.verifyRaw.stackWords ≤ calWords)
    (stEntry st4 : MmioState 32) (hLPre4 : st4.mmioLog = stEntry.mmioLog)
    (frame : Mem 32 → Prop)
    (spCal vkPtr hasherPtr sigPtr ra s0Init s1Init : BitVec 32)
    (calW2 frmW axW ayW azW atW hasherW svW1 : Nat → BitVec 32)
    (pkB sigB sret68 : Nat → UInt8) (payload : List UInt8) (A : ExtPoint)
    (hHasher : ∃ pad1 pad2 : List UInt8, pad1.length = 4 ∧ pad2.length = 7 ∧
      ∀ j < 42, hasherW j =
        CombohashDriver.bytesU32LEAt
          (CombohashDriver.sha512HasherStateBytesWithPad payload pad1 pad2) (4 * j))
    (hPc4 : st4.mach.pc = pc64 0x60006c9a#32)
    (hSp4 : st4.mach.data.regs.get .sp = spCal + BitVec.ofNat 32 (4 * calWords))
    (hS0_4 : st4.mach.data.regs.get .s0 = vkPtr)
    (hS1_4 : st4.mach.data.regs.get .s1 = hasherPtr)
    (hRaAl : ra.toNat % 2 = 0)
    (hSpAl : spCal.toNat % 4 = 0) (hSpSram : InSramSpan spCal (4 * (calWords + 80)))
    (hVkAl : vkPtr.toNat % 4 = 0) (hVkWrap : vkPtr.toNat + 192 < 2 ^ 32)
    (hVkDom : vkPtr.toNat + 192 ≤ (BOOT0_START + BitVec.ofNat 32 RODATA_ED25519PH_DOM_OFF).toNat ∨
      (BOOT0_START + BitVec.ofNat 32 RODATA_ED25519PH_DOM_OFF).toNat + 32 ≤ vkPtr.toNat)
    (hHAl : hasherPtr.toNat % 4 = 0) (hHWrap : hasherPtr.toNat + 168 < 2 ^ 32)
    (hBX : Fe2625Bnd (2 ^ 26) axW) (hBY : Fe2625Bnd (2 ^ 26) ayW)
    (hBZ : Fe2625Bnd (2 ^ 26) azW) (hBT : Fe2625Bnd (2 ^ 26) atW)
    (hAX : feVal axW % p25519 = A.X % p25519) (hAY : feVal ayW % p25519 = A.Y % p25519)
    (hAZ : feVal azW % p25519 = A.Z % p25519) (hAT : feVal atW % p25519 = A.T % p25519)
    (hSLt : leBytesToNat ((List.range 32).map (fun i => sigB (32 + i))) < edL)
    (hCopy68 : ∀ j < 64, sret68 (j + 1) = sigB j)
    (hSv0 : svW1 0 = s1Init) (hSv1 : svW1 1 = s0Init) (hSv2 : svW1 2 = ra)
    (hLayF : LayoutPreservingFrame spCal (calWords + 80)
      (VerifyingKeyRegion vkPtr pkB axW ayW azW atW ⋆
       (CryptoRegionV2.word hasherPtr 42 hasherW).asSep ⋆
       (CryptoRegionV2.byte sigPtr 64 sigB).asSep ⋆
       (CryptoRegionV2.rodata RODATA_BASEPOINT_L_OFF 36).asSep ⋆ frame))
    (hM4 : let spF := spCal + BitVec.ofNat 32 (4 * calWords)
      st4.mach.data.dmem =⋆
        (CryptoRegionV2.word spCal calWords calW2).asSep ⋆
        (CryptoRegionV2.word spF 2 frmW).asSep ⋆
        (CryptoRegionV2.byte (spF + 8#32) 64 (wordBytes (fun i => frmW (2 + i)))).asSep ⋆
        (CryptoRegionV2.word (spF + 72#32) 16 (fun i => frmW (18 + i))).asSep ⋆
        (CryptoRegionV2.byte (spF + 136#32) 68 sret68).asSep ⋆
        (CryptoRegionV2.word (spF + 204#32) 25 (fun i => frmW (51 + i))).asSep ⋆
        (CryptoRegionV2.word (spF + 304#32) 1 (fun i => frmW (76 + i))).asSep ⋆
        (CryptoRegionV2.word (spF + 308#32) 3 svW1).asSep ⋆
        VerifyingKeyRegion vkPtr pkB axW ayW azW atW ⋆
        (CryptoRegionV2.word hasherPtr 42 hasherW).asSep ⋆
        (CryptoRegionV2.byte sigPtr 64 sigB).asSep ⋆
        (CryptoRegionV2.rodata RODATA_BASEPOINT_L_OFF 36).asSep ⋆ frame) :
    let pkL : List UInt8 := (List.range 32).map pkB
    let rL : List UInt8 := (List.range 32).map sigB
    let sL : List UInt8 := (List.range 32).map (fun i => sigB (32 + i))
    let hMsg : List UInt8 := ed25519phDom2 1 [] ++ rL ++ pkL ++ sha512 payload
    ∃ (k : Nat) (stF : MmioState 32) (calW' frmW' : Nat → BitVec 32) (rCalcB : Nat → UInt8),
      Boot0Steps env k st4 stF ∧
      (∃ pfx, stF.mmioLog = pfx ++ stEntry.mmioLog ∧
        (pfx = [] ∨ (countOpt2Ifstart pfx = 1 ∧ countDigestReads pfx = 32))) ∧
      stF.mach.pc = pc64 ra ∧
      stF.mach.data.regs.get .sp = spCal + BitVec.ofNat 32 (4 * (calWords + 80)) ∧
      stF.mach.data.regs.get .s0 = s0Init ∧ stF.mach.data.regs.get .s1 = s1Init ∧
      (stF.mach.data.dmem =⋆
        (CryptoRegionV2.word spCal calWords calW').asSep ⋆
        (CryptoRegionV2.word (spCal + BitVec.ofNat 32 (4 * calWords)) 80 frmW').asSep ⋆
        VerifyingKeyRegion vkPtr pkB axW ayW azW atW ⋆
        (CryptoRegionV2.word hasherPtr 42 hasherW).asSep ⋆
        (CryptoRegionV2.byte sigPtr 64 sigB).asSep ⋆
        (CryptoRegionV2.rodata RODATA_BASEPOINT_L_OFF 36).asSep ⋆ frame) ∧
      (stF.mach.data.regs.get .a0 = 0#32 ∨ stF.mach.data.regs.get .a0 = 1#32) ∧
      (PrehashedMmioConsistent stEntry stF payload hMsg →
        VerifyRawRCalcSpec true pkL rL sL (sha512 payload) A ((List.range 32).map rCalcB)) ∧
      (stF.mach.data.regs.get .a0 = 0#32 ↔ (List.range 32).map rCalcB = rL) := by
  intro pkL rL sL hMsg
  obtain ⟨_, _, _, hcC1, hcC2, hcC3, hcC4, hcC5, hcSltu, _, _, _⟩ := chk_ph_all
  have hSpTotNW : spCal.toNat + 4 * (calWords + 80) < 2 ^ 32 :=
    Nat.lt_of_le_of_lt hSpSram.2 sram_top_lt_pow32_ow
  let spF : BitVec 32 := spCal + BitVec.ofNat 32 (4 * calWords)
  have hSpFTo : spF.toNat = spCal.toNat + 4 * calWords :=
    bv32_add_ofNat_toNat_ow (by omega)
  have hSpFAl : spF.toNat % 4 = 0 := by rw [hSpFTo]; omega
  have hSpFSram : InSramSpan spF 320 := inSramSpan_sub hSpSram (by omega)
  have hSpFNW : spF.toNat + 320 < 2 ^ 32 := Nat.lt_of_le_of_lt hSpFSram.2 sram_top_lt_pow32_ow
  have hSp0Eq : spCal + BitVec.ofNat 32 (4 * (calWords + 80)) = spF + 320#32 := by
    dsimp only [spF]
    rw [BitVec.add_assoc, show (320#32 : BitVec 32) = BitVec.ofNat 32 320 from rfl,
        ← BitVec.ofNat_add, show 4 * (calWords + 80) = 4 * calWords + 320 by omega]
  have hVSv1 : (CryptoRegionV2.word (spF + 308#32) 3 svW1).Valid :=
    valid_off_word hSpFAl (by decide) hSpFNW (by decide)
  let pRest := VerifyingKeyRegion vkPtr pkB axW ayW azW atW ⋆
    (CryptoRegionV2.word hasherPtr 42 hasherW).asSep ⋆
    (CryptoRegionV2.byte sigPtr 64 sigB).asSep ⋆
    (CryptoRegionV2.rodata RODATA_BASEPOINT_L_OFF 36).asSep ⋆ frame
  let pPad0 := (CryptoRegionV2.word spF 2 frmW).asSep
  let pDigInit := (CryptoRegionV2.word (spF + 72#32) 16 (fun i => frmW (18 + i))).asSep
  let pScrHi25 := (CryptoRegionV2.word (spF + 204#32) 25 (fun i => frmW (51 + i))).asSep
  let pPad1 := (CryptoRegionV2.word (spF + 304#32) 1 (fun i => frmW (76 + i))).asSep
  let pSv1 := (CryptoRegionV2.word (spF + 308#32) 3 svW1).asSep
  -- 1. Setup + ZERO-ASSUMPTION `memcpy(spF + 8, spF + 137, 64)`
  let r4 := mkCryptoRegsV2 st4.mach.data.regs [(.sp, .val spF)]
  have hAg4 : r4.agrees mEmpPh st4.mach.data.regs := by
    apply mkCryptoRegsV2_agrees; intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp
    exact ⟨by simp, hSp4, trivial⟩
  obtain ⟨cs5, st5, hT5, hB5, hL5, hPc5, hR5, hD5⟩ :=
    run_ph_alu tr_ph_c1 hcC1 hPc4 hAg4 (pc1 := PC_MEMCPY) rfl
  have hEq5 := Option.some.inj hT5
  have hVCal2 : (CryptoRegionV2.word spCal calWords calW2).Valid := ⟨hSpAl, by omega⟩
  obtain ⟨_, hVHiM1, hSpM1, hCalM1⟩ :=
    carve_top_stack (by decide : 0 < 4) (calW := calW2) (by omega : 4 ≤ calWords) hVCal2
  let spM1 := spCal + BitVec.ofNat 32 (4 * (calWords - 4))
  let frM1 := (CryptoRegionV2.word spCal (calWords - 4) calW2).asSep ⋆
    pPad0 ⋆ pDigInit ⋆ pScrHi25 ⋆ pPad1 ⋆ pSv1 ⋆ pRest
  have hMM1 : st5.mach.data.dmem =⋆
      (CryptoRegionV2.word spM1 4 (fun i => calW2 (calWords - 4 + i))).asSep ⋆
      (CryptoRegionV2.byte (spF + 8#32) 64 (wordBytes (fun i => frmW (2 + i)))).asSep ⋆
      (CryptoRegionV2.byte (spF + 136#32) 68 sret68).asSep ⋆ frM1 := by
    rw [hD5]; dsimp only at hM4; rw [hCalM1] at hM4
    dsimp -failIfUnchanged only [frM1, spM1, pPad0, pDigInit, pScrHi25, pPad1, pSv1, pRest,
      spF] at hM4 ⊢
    fperm hM4
  obtain ⟨_, st6, m1W', hBM1, hLM1, hPc6, hSp6, hCal6, hM6⟩ :=
    bao1xBoot0_memcpy_unaligned_64_from1 env st5 frM1 spM1 (spF + 8#32) (spF + 136#32)
      0x60006cac#32 (fun i => calW2 (calWords - 4 + i)) (wordBytes (fun i => frmW (2 + i))) sret68
      hPc5 ((evPh hR5 .sp (v := spF) (by rw [← hEq5]; try rfl)).trans hSpM1.symm)
      (evPh hR5 .a0 (v := spF + 8#32) (by rw [← hEq5]; try rfl))
      ((evPh hR5 .a1 (v := spF + 137#32) (by rw [← hEq5]; try rfl)).trans
        (by rw [BitVec.add_assoc spF]; rfl))
      (evPh hR5 .a2 (v := 64#32) (by rw [← hEq5]; try rfl))
      (evPh hR5 .ra (v := 0x60006cac#32) (by rw [← hEq5]; try rfl)) (by decide)
      hVHiM1.1 (by dsimp only [spM1]; rw [bv32_add_ofNat_toNat_ow (by omega)]; omega)
      (add_mod4_of_mod4 (off := 8) hSpFAl (by decide) (by omega))
      (by rw [bv32_add_ofNat_toNat_ow (i := 8) (by omega)]; omega)
      (add_mod4_of_mod4 (off := 136) hSpFAl (by decide) (by omega))
      (by rw [bv32_add_ofNat_toNat_ow (i := 136) (by omega)]; omega) hMM1
  have hSigCopyEq : (CryptoRegionV2.byte (spF + 8#32) 64 (fun j => sret68 (j + 1))).asSep =
      (CryptoRegionV2.byte (spF + 8#32) 64 sigB).asSep :=
    byteRegionV2_congr (spF + 8#32) 64 _ sigB hCopy68
  have hSp6' : st6.mach.data.regs.get .sp = spF := hSp6.trans hSpM1
  have hS0_6 : st6.mach.data.regs.get .s0 = vkPtr :=
    (hCal6 .s0 (by simp [rvCalleeSaved])).trans
      ((evPh hR5 .s0 (v := st4.mach.data.regs.get .s0) (by rw [← hEq5]; try rfl)).trans hS0_4)
  have hS1_6 : st6.mach.data.regs.get .s1 = hasherPtr :=
    (hCal6 .s1 (by simp [rvCalleeSaved])).trans
      ((evPh hR5 .s1 (v := st4.mach.data.regs.get .s1) (by rw [← hEq5]; try rfl)).trans hS1_4)
  -- 2. Setup + ZERO-ASSUMPTION `memcpy(spF + 136, hasherPtr, 168)`
  obtain ⟨scrW2, hScrGlue2⟩ := wordRegionV2_glue2 (spF + 136#32) 17 25
    (bytesWord sret68) (fun i => frmW (51 + i)) (by decide)
  rw [show (spF + 136#32) + BitVec.ofNat 32 (4 * 17) = spF + 204#32 by
      rw [BitVec.add_assoc]; rfl] at hScrGlue2
  let r6 := mkCryptoRegsV2 st6.mach.data.regs [(.sp, .val spF), (.s1, .val hasherPtr)]
  have hAg6 : r6.agrees mEmpPh st6.mach.data.regs := by
    apply mkCryptoRegsV2_agrees; intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact ⟨by simp, hSp6', trivial⟩
    · exact ⟨by simp, hS1_6, trivial⟩
  obtain ⟨cs7, st7, hT7, hB7, hL7, hPc7, hR7, hD7⟩ :=
    run_ph_alu tr_ph_c2 hcC2 hPc6 hAg6 (pc1 := PC_MEMCPY) rfl
  have hEq7 := Option.some.inj hT7
  let pSigCopy := (CryptoRegionV2.byte (spF + 8#32) 64 sigB).asSep
  let frM2 := (CryptoRegionV2.word spCal (calWords - 4) calW2).asSep ⋆
    pPad0 ⋆ pSigCopy ⋆ pDigInit ⋆ pPad1 ⋆ pSv1 ⋆
    VerifyingKeyRegion vkPtr pkB axW ayW azW atW ⋆
    (CryptoRegionV2.byte sigPtr 64 sigB).asSep ⋆
    (CryptoRegionV2.rodata RODATA_BASEPOINT_L_OFF 36).asSep ⋆ frame
  have hMM2 : st7.mach.data.dmem =⋆
      (CryptoRegionV2.word spM1 4 m1W').asSep ⋆
      (CryptoRegionV2.word (spF + 136#32) 42 scrW2).asSep ⋆
      (CryptoRegionV2.word hasherPtr 42 hasherW).asSep ⋆ frM2 := by
    rw [hD7]; rw [hSigCopyEq, byteRegionV2_eq_wordRegionV2 (spF + 136#32) 17 sret68] at hM6
    have hM6' : st6.mach.data.dmem =⋆
        (CryptoRegionV2.word spM1 4 m1W').asSep ⋆
        ((CryptoRegionV2.word (spF + 136#32) 17 (bytesWord sret68)).asSep ⋆ pScrHi25) ⋆
        (CryptoRegionV2.word hasherPtr 42 hasherW).asSep ⋆ frM2 := by
      dsimp -failIfUnchanged only [frM1, frM2, pRest, pSigCopy] at hM6 ⊢; fperm hM6
    rw [hScrGlue2] at hM6'; exact hM6'
  obtain ⟨_, st8, m2W', hBM2, hLM2, hPc8, _, hSp8, hCal8, hM8⟩ :=
    bao1xBoot0_memcpy_aligned_correct env st7 frM2 spM1 (spF + 136#32) hasherPtr 0x60006cbc#32
      42 m1W' scrW2 hasherW hPc7
      ((evPh hR7 .sp (v := spF) (by rw [← hEq7]; try rfl)).trans hSpM1.symm)
      (evPh hR7 .a0 (v := spF + 136#32) (by rw [← hEq7]; try rfl))
      ((evPh hR7 .a1 (v := 0#32 + hasherPtr) (by rw [← hEq7]; try rfl)).trans (BitVec.zero_add _))
      (evPh hR7 .a2 (v := 168#32) (by rw [← hEq7]; try rfl))
      (evPh hR7 .ra (v := 0x60006cbc#32) (by rw [← hEq7]; try rfl))
      (by decide) (by decide) hVHiM1.1
      (by dsimp only [spM1]; rw [bv32_add_ofNat_toNat_ow (by omega)]; omega)
      (add_c_mod4 hSpFAl (by decide) hSpFNW (by decide)) (add_c_lt hSpFNW (by decide))
      hHAl hHWrap hMM2
  let calW8 : Nat → BitVec 32 := fun i =>
    if i < calWords - 4 then calW2 i else m2W' (i - (calWords - 4))
  have hCalG8 := glue_top_stack (spCal := spCal) calW2 m2W' (by omega : 4 ≤ calWords) (by omega)
  have hSp8' : st8.mach.data.regs.get .sp = spF := hSp8.trans hSpM1
  have hS0_8 : st8.mach.data.regs.get .s0 = vkPtr :=
    (hCal8 .s0 (by simp [rvCalleeSaved])).trans
      ((evPh hR7 .s0 (v := st6.mach.data.regs.get .s0) (by rw [← hEq7]; try rfl)).trans hS0_6)
  -- 3. Setup + `Sha512::finalize(spF + 72, spF + 136)`
  let r8 := mkCryptoRegsV2 st8.mach.data.regs [(.sp, .val spF)]
  have hAg8 : r8.agrees mEmpPh st8.mach.data.regs := by
    apply mkCryptoRegsV2_agrees; intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp
    exact ⟨by simp, hSp8', trivial⟩
  obtain ⟨cs9, st9, hT9, hB9, hL9, hPc9, hR9, hD9⟩ :=
    run_ph_alu tr_ph_c3 hcC3 hPc8 hAg8 (pc1 := 0x6000_6d02#32) rfl
  have hEq9 := Option.some.inj hT9
  have hLay9 : Bao1xMmioMemLayout st9.mach.data.dmem := by
    obtain ⟨f8W, hf8W⟩ := ph_glue80 spF frmW sigB (fun i => frmW (18 + i)) hasherW
      (fun i => frmW (76 + i)) svW1
    obtain ⟨totW, hTotW⟩ := wordRegionV2_glue2 spCal calWords 80 calW8 f8W (by omega)
    apply hLayF totW st9.mach.data.dmem
    rw [hD9, ← hTotW]
    change st8.mach.data.dmem =⋆
      ((CryptoRegionV2.word spCal calWords calW8).asSep ⋆
       (CryptoRegionV2.word spF 80 f8W).asSep) ⋆ pRest
    rw [← hf8W, ← hCalG8]
    dsimp -failIfUnchanged only [frM2, pRest, pPad0, pSigCopy, pDigInit, pPad1, pSv1, spM1] at hM8 ⊢
    fperm hM8
  have hVCal8 : (CryptoRegionV2.word spCal calWords calW8).Valid := ⟨hSpAl, by omega⟩
  obtain ⟨_, hVHiFin, hSpFin, hCalFin⟩ :=
    carve_top_stack (by decide : 0 < 76) (calW := calW8) hCal.1 hVCal8
  let spFin := spCal + BitVec.ofNat 32 (4 * (calWords - 76))
  let frFin := (CryptoRegionV2.word spCal (calWords - 76) calW8).asSep ⋆
    pPad0 ⋆ pSigCopy ⋆ pPad1 ⋆ pSv1 ⋆ pRest
  rcases hHasher with ⟨pad1, pad2, hp1, hp2, hHasher⟩
  have hHLen : (CombohashDriver.sha512HasherStateBytesWithPad payload pad1 pad2).length = 168 :=
    CombohashDriver.sha512HasherStateBytesWithPad_length payload pad1 pad2 hp1 hp2
  have hMFin : ((CryptoRegionV2.word spFin 76 (fun i => calW8 (calWords - 76 + i))).asSep ⋆
      Eq ((CombohashDriver.sha512HasherStateBytesWithPad payload pad1 pad2).At (spF + 136#32)) ⋆
      (CryptoRegionV2.word (spF + 72#32) 16 (fun i => frmW (18 + i))).asSep ⋆ frFin)
      st9.mach.data.dmem := by
    rw [hD9]
    have hHAt : (CryptoRegionV2.word (spF + 136#32) 42 hasherW).asSep =
        Eq ((CombohashDriver.sha512HasherStateBytesWithPad payload pad1 pad2).At
          (spF + 136#32)) := by
      rw [wordRegionV2_congr (spF + 136#32) 42 hasherW _ hHasher]
      exact wordRegionV2_bytesU32LEAt (spF + 136#32) 42 _ hHLen
    have hM8' : st8.mach.data.dmem =⋆
        ((CryptoRegionV2.word spCal (calWords - 4) calW2).asSep ⋆
         (CryptoRegionV2.word spM1 4 m2W').asSep) ⋆
        (CryptoRegionV2.word (spF + 136#32) 42 hasherW).asSep ⋆ pDigInit ⋆
        (pPad0 ⋆ pSigCopy ⋆ pPad1 ⋆ pSv1 ⋆ pRest) := by
      dsimp -failIfUnchanged only [frM2, pRest] at hM8 ⊢; fperm hM8
    rw [hCalG8, hCalFin, hHAt] at hM8'
    dsimp -failIfUnchanged only [frFin, spFin, pDigInit] at hM8' ⊢; fperm hM8'
  have hLPre9 : st9.mmioLog = stEntry.mmioLog :=
    hL9.trans (hLM2.trans (hL7.trans (hLM1.trans (hL5.trans hLPre4))))
  obtain ⟨_, st10, pfxFinR, pfxFinPad, finW', hCopyW', rHi, rLo, dBytes, hBFin, hLFin, hDBytesLen,
      hM10, _, hFinREq, hFinPadRds, hFinPadNoO, hFinDig, hPc10, hSp10, hCal10, hLay10⟩ :=
    bao1xBoot0_sha512_finalize_framed_withPad env st9 frFin spFin (spF + 136#32) (spF + 72#32)
      0x60006cc8#32 (fun i => calW8 (calWords - 76 + i)) (fun i => frmW (18 + i))
      payload pad1 pad2 hp1 hp2
      hLay9 ow.hLive hPc9
      ((evPh hR9 .sp (v := spF) (by rw [← hEq9]; try rfl)).trans hSpFin.symm)
      (evPh hR9 .a0 (v := spF + 72#32) (by rw [← hEq9]; try rfl))
      (evPh hR9 .a1 (v := spF + 136#32) (by rw [← hEq9]; try rfl))
      (evPh hR9 .ra (v := 0x60006cc8#32) (by rw [← hEq9]; try rfl)) (by decide)
      hVHiFin.1 (inSramSpan_sub hSpSram (by omega))
      (add_c_mod4 hSpFAl (by decide) hSpFNW (by decide)) (inSramSpan_sub hSpFSram (by omega))
      (add_c_mod4 hSpFAl (by decide) hSpFNW (by decide)) (inSramSpan_sub hSpFSram (by omega)) hMFin
  let calW10 : Nat → BitVec 32 := fun i =>
    if i < calWords - 76 then calW8 i else finW' (i - (calWords - 76))
  have hCalG10 := glue_top_stack (spCal := spCal) calW8 finW' hCal.1 (by omega)
  have hSp10' : st10.mach.data.regs.get .sp = spF := hSp10.trans hSpFin
  have hS0_10 : st10.mach.data.regs.get .s0 = vkPtr :=
    (hCal10 .s0 (by simp [rvCalleeSaved])).trans
      ((evPh hR9 .s0 (v := st8.mach.data.regs.get .s0) (by rw [← hEq9]; try rfl)).trans hS0_8)
  -- 4. Setup + `VerifyingKey::verify_raw(spF+136, vkPtr, spF+8, 1, spF+72, 64)`
  let r10 := mkCryptoRegsV2 st10.mach.data.regs [(.sp, .val spF), (.s0, .val vkPtr)]
  have hAg10 : r10.agrees mEmpPh st10.mach.data.regs := by
    apply mkCryptoRegsV2_agrees; intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact ⟨by simp, hSp10', trivial⟩
    · exact ⟨by simp, hS0_10, trivial⟩
  obtain ⟨cs11, st11, hT11, hB11, hL11, hPc11, hR11, hD11⟩ :=
    run_ph_alu tr_ph_c4 hcC4 hPc10 hAg10 (pc1 := PC_VERIFY_RAW) rfl
  have hEq11 := Option.some.inj hT11
  have hVCal10 : (CryptoRegionV2.word spCal calWords calW10).Valid := ⟨hSpAl, by omega⟩
  obtain ⟨_, hVHiVR, hSpVR, hCalVR⟩ :=
    carve_top_stack ow.verifyRaw.hStackPos (calW := calW10) hCal.2 hVCal10
  let spVR := spCal + BitVec.ofNat 32 (4 * (calWords - ow.verifyRaw.stackWords))
  let pHCopyHi34 := (CryptoRegionV2.word (spF + 168#32) 34 (fun i => hCopyW' (8 + i))).asSep
  let frVR := (CryptoRegionV2.word spCal (calWords - ow.verifyRaw.stackWords) calW10).asSep ⋆
    pPad0 ⋆ (CryptoRegionV2.byte (spF + 72#32) 64 (fun i => dBytes.getD i 0)).asSep ⋆
    pHCopyHi34 ⋆ pPad1 ⋆ pSv1 ⋆
    (CryptoRegionV2.word hasherPtr 42 hasherW).asSep ⋆
    (CryptoRegionV2.byte sigPtr 64 sigB).asSep ⋆
    (CryptoRegionV2.rodata RODATA_BASEPOINT_L_OFF 36).asSep ⋆ frame
  have hMVR : st11.mach.data.dmem =⋆
      (CryptoRegionV2.word spVR ow.verifyRaw.stackWords
        (fun i => calW10 (calWords - ow.verifyRaw.stackWords + i))).asSep ⋆
      (CryptoRegionV2.word (spF + 136#32) 8 hCopyW').asSep ⋆
      VerifyingKeyRegion vkPtr pkB axW ayW azW atW ⋆
      (CryptoRegionV2.byte (spF + 8#32) 64 sigB).asSep ⋆ frVR := by
    rw [hD11]
    rw [wordRegionV2_split_at (spF + 136#32) 8 34 hCopyW' (by decide),
        show (spF + 136#32) + BitVec.ofNat 32 (4 * 8) = spF + 168#32 by
          rw [BitVec.add_assoc]; rfl] at hM10
    have hM10' : st10.mach.data.dmem =⋆
        ((CryptoRegionV2.word spCal (calWords - 76) calW8).asSep ⋆
         (CryptoRegionV2.word spFin 76 finW').asSep) ⋆
        (CryptoRegionV2.word (spF + 136#32) 8 hCopyW').asSep ⋆
        VerifyingKeyRegion vkPtr pkB axW ayW azW atW ⋆ pSigCopy ⋆
        (pPad0 ⋆ (CryptoRegionV2.byte (spF + 72#32) 64 (fun i => dBytes.getD i 0)).asSep ⋆
         pHCopyHi34 ⋆ pPad1 ⋆ pSv1 ⋆
         (CryptoRegionV2.word hasherPtr 42 hasherW).asSep ⋆
         (CryptoRegionV2.byte sigPtr 64 sigB).asSep ⋆
         (CryptoRegionV2.rodata RODATA_BASEPOINT_L_OFF 36).asSep ⋆ frame) := by
      dsimp -failIfUnchanged only [frFin, pRest, pHCopyHi34, spF] at hM10 ⊢; fperm hM10
    rw [hCalG10, hCalVR] at hM10'
    dsimp -failIfUnchanged only [frVR, spVR, pSigCopy] at hM10' ⊢; fperm hM10'
  have hMsg11 : MemReadsBytes st11.mach.data.dmem (spF + 72#32) dBytes := by
    have hSepD : (Eq (dBytes.At (spF + 72#32)) ⋆
        ((CryptoRegionV2.word spVR ow.verifyRaw.stackWords
            (fun i => calW10 (calWords - ow.verifyRaw.stackWords + i))).asSep ⋆
         (CryptoRegionV2.word (spF + 136#32) 8 hCopyW').asSep ⋆
         VerifyingKeyRegion vkPtr pkB axW ayW azW atW ⋆
         (CryptoRegionV2.byte (spF + 8#32) 64 sigB).asSep ⋆
         (CryptoRegionV2.word spCal (calWords - ow.verifyRaw.stackWords) calW10).asSep ⋆
         pPad0 ⋆ pHCopyHi34 ⋆ pPad1 ⋆ pSv1 ⋆
         (CryptoRegionV2.word hasherPtr 42 hasherW).asSep ⋆
         (CryptoRegionV2.byte sigPtr 64 sigB).asSep ⋆
         (CryptoRegionV2.rodata RODATA_BASEPOINT_L_OFF 36).asSep ⋆ frame)) st11.mach.data.dmem := by
      have hBL : (CryptoRegionV2.byte (spF + 72#32) 64 (fun i => dBytes.getD i 0)).asSep =
          Eq (dBytes.At (spF + 72#32)) := by
        rw [← hDBytesLen]; exact byteRegionV2_eq_list (spF + 72#32) dBytes
      dsimp only [frVR] at hMVR; rw [hBL] at hMVR; fperm hMVR
    exact memBytesAt_of_sep (spF + 72#32) dBytes _ _ (by omega) hSepD
  obtain ⟨_, st12, pfxVRd, pfxVWr, rWords, vrW', rCalcB, hBVR, hLVR, hVRdEq, hVWrRds, hVWrOpt2,
      hPc12, hSp12, _, _, hM12, hRCalcSpec⟩ :=
    ow.verifyRaw.run st11 frVR spVR (spF + 136#32) vkPtr (spF + 8#32) (spF + 72#32)
      0x60006cde#32 true (fun i => calW10 (calWords - ow.verifyRaw.stackWords + i))
      hCopyW' axW ayW azW atW pkB sigB dBytes A (by rw [hD11]; exact hLay10) hMsg11 hPc11
      ((evPh hR11 .sp (v := spF) (by rw [← hEq11]; try rfl)).trans hSpVR.symm)
      (evPh hR11 .a0 (v := spF + 136#32) (by rw [← hEq11]; try rfl))
      ((evPh hR11 .a1 (v := 0#32 + vkPtr) (by rw [← hEq11]; try rfl)).trans (BitVec.zero_add _))
      (evPh hR11 .a2 (v := spF + 8#32) (by rw [← hEq11]; try rfl))
      (evPh hR11 .a3 (v := 1#32) (by rw [← hEq11]; try rfl))
      (evPh hR11 .a4 (v := spF + 72#32) (by rw [← hEq11]; try rfl))
      (by rw [hDBytesLen]; exact evPh hR11 .a5 (v := 64#32) (by rw [← hEq11]; try rfl))
      (evPh hR11 .ra (v := 0x60006cde#32) (by rw [← hEq11]; try rfl)) (by decide)
      hVHiVR.1 (inSramSpan_sub hSpSram (by omega))
      (add_c_mod4 hSpFAl (by decide) hSpFNW (by decide)) (inSramSpan_sub hSpFSram (by omega))
      hVkAl hVkWrap hVkDom
      (add_c_mod4 hSpFAl (by decide) hSpFNW (by decide)) (inSramSpan_sub hSpFSram (by omega))
      (by omega) (by rw [hDBytesLen]; exact add_c_lt hSpFNW (by decide))
      (Or.inr (Or.inl (by
        have h1 : spVR.toNat = spCal.toNat + 4 * (calWords - ow.verifyRaw.stackWords) :=
          bv32_add_ofNat_toNat_ow (by omega)
        have h2 : (spF + 72#32).toNat = spF.toNat + 72 := bv32_add_ofNat_toNat_ow (by omega)
        omega)))
      (by intro h; omega)
      hBX hBY hBZ hBT hAX hAY hAZ hAT hSLt hMVR
  let calW12 : Nat → BitVec 32 := fun i =>
    if i < calWords - ow.verifyRaw.stackWords then calW10 i
    else vrW' (i - (calWords - ow.verifyRaw.stackWords))
  have hCalG12 := glue_top_stack (spCal := spCal) calW10 vrW' hCal.2 (by omega)
  have hSp12' : st12.mach.data.regs.get .sp = spF := hSp12.trans hSpVR
  -- 5. Setup + ZERO-ASSUMPTION `memcmp(spF + 136, spF + 8, 32)` + `SLTU` + epilogue
  let r12 := mkCryptoRegsV2 st12.mach.data.regs [(.sp, .val spF)]
  have hAg12 : r12.agrees mEmpPh st12.mach.data.regs := by
    apply mkCryptoRegsV2_agrees; intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp
    exact ⟨by simp, hSp12', trivial⟩
  obtain ⟨cs13, st13, hT13, hB13, hL13, hPc13, hR13, hD13⟩ :=
    run_ph_alu tr_ph_c5 hcC5 hPc12 hAg12 (pc1 := PC_MEMCMP) rfl
  have hEq13 := Option.some.inj hT13
  let frCmp := (CryptoRegionV2.word spCal calWords calW12).asSep ⋆
    pPad0 ⋆ (CryptoRegionV2.byte (spF + 40#32) 32 (fun i => sigB (32 + i))).asSep ⋆
    (CryptoRegionV2.byte (spF + 72#32) 64 (fun i => dBytes.getD i 0)).asSep ⋆
    pHCopyHi34 ⋆ pPad1 ⋆ pSv1 ⋆ pRest
  have hMCmp : st13.mach.data.dmem =⋆
      (CryptoRegionV2.byte (spF + 136#32) 32 rCalcB).asSep ⋆
      (CryptoRegionV2.byte (spF + 8#32) 32 sigB).asSep ⋆ frCmp := by
    rw [hD13]; rw [byteRegionV2_split_at (spF + 8#32) 32 32 sigB (by decide),
      show (spF + 8#32) + BitVec.ofNat 32 32 = spF + 40#32 by rw [BitVec.add_assoc]; rfl] at hM12
    have hM12' : st12.mach.data.dmem =⋆
        (CryptoRegionV2.byte (spF + 136#32) 32 rCalcB).asSep ⋆
        (CryptoRegionV2.byte (spF + 8#32) 32 sigB).asSep ⋆
        ((CryptoRegionV2.word spCal (calWords - ow.verifyRaw.stackWords) calW10).asSep ⋆
         (CryptoRegionV2.word spVR ow.verifyRaw.stackWords vrW').asSep) ⋆
        (pPad0 ⋆ (CryptoRegionV2.byte (spF + 40#32) 32 (fun i => sigB (32 + i))).asSep ⋆
         (CryptoRegionV2.byte (spF + 72#32) 64 (fun i => dBytes.getD i 0)).asSep ⋆
         pHCopyHi34 ⋆ pPad1 ⋆ pSv1 ⋆ pRest) := by
      dsimp -failIfUnchanged only [frVR, pRest] at hM12 ⊢; fperm hM12
    rw [hCalG12] at hM12'
    dsimp -failIfUnchanged only [frCmp] at hM12' ⊢; fperm hM12'
  obtain ⟨_, stF, frmWF, hBEnd, hLEnd, hPcF, hSpF', hS0F, hS1F, hMF, hA0C, hA0Iff⟩ :=
    ph_finish_cmp_epilogue env calWords st13 pRest spCal spF ra s0Init s1Init calW12 frmW
      hCopyW' svW1 sigB rCalcB dBytes hPc13
      (evPh hR13 .sp (v := spF) (by rw [← hEq13]; try rfl))
      (evPh hR13 .a0 (v := spF + 136#32) (by rw [← hEq13]; try rfl))
      (evPh hR13 .a1 (v := spF + 8#32) (by rw [← hEq13]; try rfl))
      (evPh hR13 .a2 (v := 32#32) (by rw [← hEq13]; try rfl))
      (evPh hR13 .ra (v := 0x60006cee#32) (by rw [← hEq13]; try rfl))
      hRaAl hSpFNW hVSv1 hSv0 hSv1 hSv2 hMCmp
  have hLogAll : stF.mmioLog = (pfxVRd ++ pfxVWr) ++ (pfxFinR ++ pfxFinPad) ++ stEntry.mmioLog := by
    rw [hLEnd, hL13, hLVR, hL11, hLFin, hLPre9]; simp only [List.append_assoc]
  have hSpecOfCh : PrehashedMmioConsistent stEntry stF payload hMsg →
      VerifyRawRCalcSpec true pkL rL sL (sha512 payload) A ((List.range 32).map rCalcB) := by
    intro hCh
    obtain ⟨hMatchFin, hMatchVR⟩ := prehashedMmioConsistent_split_reads
      hLogAll hFinREq hFinPadRds hVRdEq hVWrRds hCh
    have hDEq : dBytes = sha512 payload := (hFinDig hMatchFin).1
    rw [hDEq] at hRCalcSpec
    exact hRCalcSpec hMatchVR
  have hRdsAll : ∃ pfx, stF.mmioLog = pfx ++ stEntry.mmioLog ∧
      (pfx = [] ∨ (countOpt2Ifstart pfx = 1 ∧ countDigestReads pfx = 32)) := by
    refine ⟨(pfxVRd ++ pfxVWr) ++ (pfxFinR ++ pfxFinPad), hLogAll, Or.inr ⟨?_, ?_⟩⟩
    · rw [countOpt2Ifstart_append, countOpt2Ifstart_append, countOpt2Ifstart_append,
          hVRdEq, countOpt2Ifstart_vRd, hVWrOpt2, hFinREq, countOpt2Ifstart_finR,
          countOpt2Ifstart_eq_zero_of_not_mem hFinPadNoO]
    · rw [countDigestReads_append, countDigestReads_append, countDigestReads_append,
          hVRdEq, countDigestReads_vRd, countDigestReads_eq_zero_of_sfr hVWrRds,
          hFinREq, countDigestReads_finR, countDigestReads_eq_zero_of_sfr hFinPadRds]
  exact ⟨_, stF, calW12, frmWF, rCalcB,
    ((((((hB5.trans hBM1).trans hB7).trans hBM2).trans hB9).trans hBFin).trans
      (((hB11.trans hBVR).trans hB13).trans hBEnd)),
    hRdsAll, hPcF, hSpF'.trans hSp0Eq.symm, hS0F, hS1F,
    (by dsimp -failIfUnchanged only [pRest, spF] at hMF ⊢; fperm hMF), hA0C, hSpecOfCh, hA0Iff⟩

public section

/-! ## 2. Headline Theorems for `VerifyingKey::verify_prehashed` (`0x6000_6c72`) -/

/-- **Universal Machine-Code Correctness of `VerifyingKey::verify_prehashed` (`0x6000_6c72`, 47
insns, stack `320` B) Directly over `Boot0Steps` on `bao1x-boot0.img`:**
Composes ZERO-ASSUMPTION `bao1xBoot0_internalSignature_tryFrom_correct`, ZERO-ASSUMPTION
`bao1xBoot0_memcpy_unaligned_64_from1`, ZERO-ASSUMPTION `bao1xBoot0_memcpy_aligned_correct`
(`168` B), ZERO-ASSUMPTION `bao1xBoot0_sha512_finalize_framed` (via `ow.hLive`), trace-scoped
`ow.verifyRaw` (`prehashed = true`), and ZERO-ASSUMPTION `bao1xBoot0_memcmp_correct` (`32` B),
proving `a0 ∈ {0#32, 1#32}` and full trace-scoped accept soundness & completeness under
`PrehashedMmioConsistent` (closing Audit R92 `P0-2` and `P1-7`). -/
theorem bao1xBoot0_verify_prehashed_correct (env : MmioEnv 32) (ow : OuterWrapperContracts env)
    (calWords : Nat)
    (hCal : 168 ≤ calWords ∧ ow.verifyRaw.stackWords ≤ calWords)
    (st : MmioState 32) (frame : Mem 32 → Prop)
    (spCal vkPtr hasherPtr sigPtr ra : BitVec 32)
    (calW frmW axW ayW azW atW hasherW : Nat → BitVec 32) (pkB sigB : Nat → UInt8)
    (payload : List UInt8) (A : ExtPoint)
    (hHasher : ∃ pad1 pad2 : List UInt8, pad1.length = 4 ∧ pad2.length = 7 ∧
      ∀ j < 42, hasherW j =
        CombohashDriver.bytesU32LEAt
          (CombohashDriver.sha512HasherStateBytesWithPad payload pad1 pad2) (4 * j))
    (hPc : st.mach.pc = pc64 PC_VERIFY_PREHASHED)
    (hSp : st.mach.data.regs.get .sp = spCal + BitVec.ofNat 32 (4 * (calWords + 80)))
    (hA0 : st.mach.data.regs.get .a0 = vkPtr)
    (hA1 : st.mach.data.regs.get .a1 = hasherPtr)
    (hA2 : st.mach.data.regs.get .a2 = sigPtr)
    (hRa : st.mach.data.regs.get .ra = ra) (hRaAl : ra.toNat % 2 = 0)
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
    (hMem : st.mach.data.dmem =⋆
      (CryptoRegionV2.word spCal calWords calW).asSep ⋆
      (CryptoRegionV2.word (spCal + BitVec.ofNat 32 (4 * calWords)) 80 frmW).asSep ⋆
      VerifyingKeyRegion vkPtr pkB axW ayW azW atW ⋆
      (CryptoRegionV2.word hasherPtr 42 hasherW).asSep ⋆
      (CryptoRegionV2.byte sigPtr 64 sigB).asSep ⋆
      (CryptoRegionV2.rodata RODATA_BASEPOINT_L_OFF 36).asSep ⋆ frame) :
    let pkL : List UInt8 := (List.range 32).map pkB
    let rL : List UInt8 := (List.range 32).map sigB
    let sL : List UInt8 := (List.range 32).map (fun i => sigB (32 + i))
    let hMsg : List UInt8 := ed25519phDom2 1 [] ++ rL ++ pkL ++ sha512 payload
    ∃ (k : Nat) (st' : MmioState 32) (calW' frmW' : Nat → BitVec 32),
      Boot0Steps env k st st' ∧
      (∃ pfx, st'.mmioLog = pfx ++ st.mmioLog ∧
        (pfx = [] ∨ (countOpt2Ifstart pfx = 1 ∧ countDigestReads pfx = 32))) ∧
      st'.mach.pc = pc64 ra ∧
      st'.mach.data.regs.get .sp = spCal + BitVec.ofNat 32 (4 * (calWords + 80)) ∧
      st'.mach.data.regs.get .s0 = st.mach.data.regs.get .s0 ∧
      st'.mach.data.regs.get .s1 = st.mach.data.regs.get .s1 ∧
      (st'.mach.data.dmem =⋆
        (CryptoRegionV2.word spCal calWords calW').asSep ⋆
        (CryptoRegionV2.word (spCal + BitVec.ofNat 32 (4 * calWords)) 80 frmW').asSep ⋆
        VerifyingKeyRegion vkPtr pkB axW ayW azW atW ⋆
        (CryptoRegionV2.word hasherPtr 42 hasherW).asSep ⋆
        (CryptoRegionV2.byte sigPtr 64 sigB).asSep ⋆
        (CryptoRegionV2.rodata RODATA_BASEPOINT_L_OFF 36).asSep ⋆ frame) ∧
      (st'.mach.data.regs.get .a0 = 0#32 ∨ st'.mach.data.regs.get .a0 = 1#32) ∧
      (PrehashedMmioConsistent st st' payload hMsg →
        st'.mach.data.regs.get .a0 = 0#32 →
        leBytesToNat sL < edL ∧ VerifyRawRCalcSpec true pkL rL sL (sha512 payload) A rL) ∧
      (PrehashedMmioConsistent st st' payload hMsg → leBytesToNat sL < edL →
        ∃ rCalcB : Nat → UInt8,
          VerifyRawRCalcSpec true pkL rL sL (sha512 payload) A ((List.range 32).map rCalcB) ∧
          (st'.mach.data.regs.get .a0 = 0#32 ↔ (List.range 32).map rCalcB = rL)) := by
  intro pkL rL sL hMsg
  obtain ⟨hcPro, hcChk, hcRej, _, _, _, _, _, _, _, hBr6c94, _⟩ := chk_ph_all
  have hSpTotNW : spCal.toNat + 4 * (calWords + 80) < 2 ^ 32 :=
    Nat.lt_of_le_of_lt hSpSram.2 sram_top_lt_pow32_ow
  let spF : BitVec 32 := spCal + BitVec.ofNat 32 (4 * calWords)
  have hSpFTo : spF.toNat = spCal.toNat + 4 * calWords :=
    bv32_add_ofNat_toNat_ow (by omega)
  have hSpFAl : spF.toNat % 4 = 0 := by rw [hSpFTo]; omega
  have hSpFSram : InSramSpan spF 320 := inSramSpan_sub hSpSram (by omega)
  have hSpFNW : spF.toNat + 320 < 2 ^ 32 := Nat.lt_of_le_of_lt hSpFSram.2 sram_top_lt_pow32_ow
  have hSp0Eq : spCal + BitVec.ofNat 32 (4 * (calWords + 80)) = spF + 320#32 := by
    dsimp only [spF]
    rw [BitVec.add_assoc, show (320#32 : BitVec 32) = BitVec.ofNat 32 320 from rfl,
        ← BitVec.ofNat_add, show 4 * (calWords + 80) = 4 * calWords + 320 by omega]
  have hVCal : (CryptoRegionV2.word spCal calWords calW).Valid := ⟨hSpAl, by omega⟩
  have hVSv : (CryptoRegionV2.word (spF + 308#32) 3 (fun i => frmW (77 + i))).Valid :=
    valid_off_word hSpFAl (by decide) hSpFNW (by decide)
  let s0Init := st.mach.data.regs.get .s0
  let s1Init := st.mach.data.regs.get .s1
  let pRest := VerifyingKeyRegion vkPtr pkB axW ayW azW atW ⋆
    (CryptoRegionV2.word hasherPtr 42 hasherW).asSep ⋆
    (CryptoRegionV2.byte sigPtr 64 sigB).asSep ⋆
    (CryptoRegionV2.rodata RODATA_BASEPOINT_L_OFF 36).asSep ⋆ frame
  let pCal := (CryptoRegionV2.word spCal calWords calW).asSep
  let pPad0 := (CryptoRegionV2.word spF 2 frmW).asSep
  let pSigInit := (CryptoRegionV2.byte (spF + 8#32) 64 (wordBytes (fun i => frmW (2 + i)))).asSep
  let pDigInit := (CryptoRegionV2.word (spF + 72#32) 16 (fun i => frmW (18 + i))).asSep
  let pScrInit := (CryptoRegionV2.word (spF + 136#32) 42 (fun i => frmW (34 + i))).asSep
  let pPad1 := (CryptoRegionV2.word (spF + 304#32) 1 (fun i => frmW (76 + i))).asSep
  let svW1 : Nat → BitVec 32 := fun i =>
    if i == 0 then s1Init else if i == 1 then s0Init else if i == 2 then ra else frmW (77 + i)
  let pSv1 := (CryptoRegionV2.word (spF + 308#32) 3 svW1).asSep
  have hVSv1 : (CryptoRegionV2.word (spF + 308#32) 3 svW1).Valid := ⟨hVSv.1, hVSv.2⟩
  -- 1. Prologue (`0x6000_6c72..0x6000_6c90`) -> `PC_SIG_TRY_FROM`
  let m0 : CryptoMemV2 :=
    ⟨.word (spF + 308#32) 3 (fun i => frmW (77 + i)), .empty, .empty, .empty, .empty, .empty⟩
  let m1 : CryptoMemV2 := ⟨.word (spF + 308#32) 3 svW1, .empty, .empty, .empty, .empty, .empty⟩
  let r0 := mkCryptoRegsV2 st.mach.data.regs
    [(.sp, .ptr 0 (spF + 308#32) 12#32), (.ra, .val ra), (.a0, .val vkPtr),
     (.a1, .val hasherPtr), (.a2, .val sigPtr), (.s0, .val s0Init), (.s1, .val s1Init)]
  have hAg0 : r0.agrees m0 st.mach.data.regs := by
    apply mkCryptoRegsV2_agrees; intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · refine ⟨by simp, ?_, rfl⟩
      rw [hSp, hSp0Eq]; change spF + 320#32 = (spF + 308#32) + 12#32
      rw [BitVec.add_assoc spF]; rfl
    · exact ⟨by simp, hRa, trivial⟩
    · exact ⟨by simp, hA0, trivial⟩
    · exact ⟨by simp, hA1, trivial⟩
    · exact ⟨by simp, hA2, trivial⟩
    · exact ⟨by simp, rfl, trivial⟩
    · exact ⟨by simp, rfl, trivial⟩
  let frPro := pCal ⋆ pPad0 ⋆ pSigInit ⋆ pDigInit ⋆ pScrInit ⋆ pPad1 ⋆ pRest
  have hM0 : m0.Matches frPro st.mach.data.dmem := by
    rw [ph_split80 spF frmW] at hMem
    exact cryptoMemV2_mk1_matches hVSv (by dsimp -failIfUnchanged only [frPro, pCal, pPad0,
                                             pSigInit, pDigInit, pScrInit, pPad1, pRest] at hMem ⊢
                                           fperm hMem)
  obtain ⟨cs1, st1, hT1, hB1, hL1, hPc1, hR1, hM1⟩ :=
    run_ph_mem tr_ph_pro hcPro hPc hAg0 hM0 (pc1 := PC_SIG_TRY_FROM) (m1 := m1) rfl
  have hEq1 := Option.some.inj hT1
  have hSp1 : st1.mach.data.regs.get .sp = spF :=
    (evPh hR1 .sp (v := (spF + 308#32) + (12#32 + (-320#32))) (by rw [← hEq1]; try rfl)).trans
      (by rw [BitVec.add_assoc]; simp)
  have hA0_1 : st1.mach.data.regs.get .a0 = spF + 136#32 :=
    (evPh hR1 .a0 (v := (spF + 308#32) + (12#32 + (-320#32) + 136#32))
      (by rw [← hEq1]; try rfl)).trans (by rw [BitVec.add_assoc]; rfl)
  have hA1_1 : st1.mach.data.regs.get .a1 = sigPtr :=
    (evPh hR1 .a1 (v := 0#32 + sigPtr) (by rw [← hEq1]; try rfl)).trans (BitVec.zero_add _)
  have hRa1 : st1.mach.data.regs.get .ra = 0x60006c90#32 :=
    evPh hR1 .ra (v := 0x60006c90#32) (by rw [← hEq1]; try rfl)
  have hS0_1 : st1.mach.data.regs.get .s0 = vkPtr :=
    (evPh hR1 .s0 (v := 0#32 + vkPtr) (by rw [← hEq1]; try rfl)).trans (BitVec.zero_add _)
  have hS1_1 : st1.mach.data.regs.get .s1 = hasherPtr :=
    (evPh hR1 .s1 (v := 0#32 + hasherPtr) (by rw [← hEq1]; try rfl)).trans (BitVec.zero_add _)
  -- 2. Call `InternalSignature::try_from(spF + 136, sigPtr)`
  let scrW0 := fun i => frmW (34 + i)
  let tail3B : Nat → UInt8 := fun i => wordBytes scrW0 (65 + i)
  have hScrSplit : pScrInit =
      (CryptoRegionV2.byte (spF + 136#32) 65 (wordBytes scrW0)).asSep ⋆
      (CryptoRegionV2.byte (spF + 201#32) 3 tail3B).asSep ⋆
      (CryptoRegionV2.word (spF + 204#32) 25 (fun i => frmW (51 + i))).asSep := by
    dsimp only [pScrInit, scrW0, tail3B]
    rw [wordRegionV2_split_at (spF + 136#32) 17 25 (fun i => frmW (34 + i)) (by decide),
        show (spF + 136#32) + BitVec.ofNat 32 (4 * 17) = spF + 204#32 by rw [BitVec.add_assoc]; rfl,
        wordRegionV2_eq_byteRegionV2 (spF + 136#32) 17 (fun i => frmW (34 + i)),
        byteRegionV2_split_at (spF + 136#32) 65 3 (wordBytes (fun i => frmW (34 + i))) (by decide),
        show (spF + 136#32) + BitVec.ofNat 32 65 = spF + 201#32 by rw [BitVec.add_assoc]; rfl,
        wordRegionV2_congr (spF + 204#32) 25 (fun i => frmW (34 + (17 + i)))
          (fun i => frmW (51 + i)) (fun i _ => by congr 1; omega)]
  obtain ⟨_, hVHiTF, hSpTF, hCalTF⟩ :=
    carve_top_stack (by decide : 0 < 168) (calW := calW) hCal.1 hVCal
  let spTF := spCal + BitVec.ofNat 32 (4 * (calWords - 168))
  let pTail3 := (CryptoRegionV2.byte (spF + 201#32) 3 tail3B).asSep
  let pScrHi25 := (CryptoRegionV2.word (spF + 204#32) 25 (fun i => frmW (51 + i))).asSep
  let frTF := (CryptoRegionV2.word spCal (calWords - 168) calW).asSep ⋆
    pPad0 ⋆ pSigInit ⋆ pDigInit ⋆ pTail3 ⋆ pScrHi25 ⋆ pPad1 ⋆ pSv1 ⋆
    VerifyingKeyRegion vkPtr pkB axW ayW azW atW ⋆
    (CryptoRegionV2.word hasherPtr 42 hasherW).asSep ⋆ frame
  have hMTF : st1.mach.data.dmem =⋆
      (CryptoRegionV2.word spTF 168 (fun i => calW (calWords - 168 + i))).asSep ⋆
      (CryptoRegionV2.byte (spF + 136#32) 65 (wordBytes scrW0)).asSep ⋆
      (CryptoRegionV2.byte sigPtr 64 sigB).asSep ⋆
      (CryptoRegionV2.rodata RODATA_BASEPOINT_L_OFF 36).asSep ⋆ frTF := by
    have hm := (cryptoMemV2_mk1_unmatch hM1).2
    change st1.mach.data.dmem =⋆ pSv1 ⋆ frPro at hm
    dsimp only [frPro, pCal, frTF] at hm ⊢; rw [hCalTF, hScrSplit] at hm
    fperm hm
  have hSpTFNW : spTF.toNat + 672 < 2 ^ 32 := by
    have hLt : spCal.toNat + 4 * (calWords - 168) < 2 ^ 32 :=
      Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_left 4
        (Nat.le_trans (Nat.sub_le calWords 168) (Nat.le_add_right calWords 80))) _) hSpTotNW
    have hT : spTF.toNat = spCal.toNat + 4 * (calWords - 168) := bv32_add_ofNat_toNat_ow hLt
    rw [hT, Nat.add_assoc, show 4 * (calWords - 168) + 672 = 4 * calWords by
      rw [Nat.mul_sub_left_distrib, show 4 * 168 = 672 from rfl,
          Nat.sub_add_cancel (Nat.mul_le_mul_left 4 hCal.1)]]
    exact Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_left 4
      (Nat.le_add_right calWords 80)) _) hSpTotNW
  obtain ⟨_, st2, tfW', sretOut, hBTF, hLTF, hPc2, hSp2, hCal2, hM2, hDisc, hCopyOk⟩ :=
    bao1xBoot0_internalSignature_tryFrom_correct env st1 frTF spTF (spF + 136#32) sigPtr
      0x60006c90#32 (fun i => calW (calWords - 168 + i)) (wordBytes scrW0) sigB
      hPc1 (hSp1.trans hSpTF.symm) hA0_1 hA1_1 hRa1 (by decide) hVHiTF hSpTFNW
      (add_mod4_of_mod4 (off := 136) hSpFAl (by decide) (by omega))
      (by rw [bv32_add_ofNat_toNat_ow (i := 136) (by omega)]; omega) hSigAl hSigWrap hMTF
  let calW2 : Nat → BitVec 32 := fun i =>
    if i < calWords - 168 then calW i else tfW' (i - (calWords - 168))
  have hCalG2 := glue_top_stack (spCal := spCal) calW tfW' hCal.1 (by omega)
  have hSp2' : st2.mach.data.regs.get .sp = spF := hSp2.trans hSpTF
  have hS0_2 : st2.mach.data.regs.get .s0 = vkPtr :=
    (hCal2 .s0 (by simp [rvCalleeSaved])).trans hS0_1
  have hS1_2 : st2.mach.data.regs.get .s1 = hasherPtr :=
    (hCal2 .s1 (by simp [rvCalleeSaved])).trans hS1_1
  -- 3. `LBU a0, 136(sp)` + `BEQ a0, x0, +6`
  let mChk : CryptoMemV2 :=
    ⟨.byte (spF + 136#32) 65 sretOut, .empty, .empty, .empty, .empty, .empty⟩
  let r2 := mkCryptoRegsV2 st2.mach.data.regs [(.sp, .ptr 0 (spF + 136#32) (-136#32))]
  have hAg2 : r2.agrees mChk st2.mach.data.regs := by
    apply mkCryptoRegsV2_agrees; intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp
    exact ⟨by simp, hSp2'.trans (by dsimp only [RVal.eval]; rw [BitVec.add_assoc]; simp), rfl⟩
  have hVSret : (CryptoRegionV2.byte (spF + 136#32) 65 sretOut).Valid := by
    dsimp only [CryptoRegionV2.Valid]; rw [bv32_add_ofNat_toNat_ow (i := 136) (by omega)]; omega
  let frChk := (CryptoRegionV2.word spCal calWords calW2).asSep ⋆
    pPad0 ⋆ pSigInit ⋆ pDigInit ⋆ pTail3 ⋆ pScrHi25 ⋆ pPad1 ⋆ pSv1 ⋆ pRest
  have hMChk : mChk.Matches frChk st2.mach.data.dmem := by
    apply cryptoMemV2_mk1_matches hVSret
    have hM2' : st2.mach.data.dmem =⋆
        (CryptoRegionV2.byte (spF + 136#32) 65 sretOut).asSep ⋆
        ((CryptoRegionV2.word spCal (calWords - 168) calW).asSep ⋆
         (CryptoRegionV2.word spTF 168 tfW').asSep) ⋆
        (pPad0 ⋆ pSigInit ⋆ pDigInit ⋆ pTail3 ⋆ pScrHi25 ⋆ pPad1 ⋆ pSv1 ⋆ pRest) := by
      dsimp -failIfUnchanged only [frTF, pRest] at hM2 ⊢; fperm hM2
    rw [hCalG2] at hM2'; dsimp -failIfUnchanged only [frChk] at hM2' ⊢; fperm hM2'
  obtain ⟨cs3, st3, hT3, hB3, hL3, hPc3, hR3, hM3⟩ :=
    run_ph_mem tr_ph_chk hcChk hPc2 hAg2 hMChk (pc1 := 0x60006c94#32) (m1 := mChk) rfl
  have hEq3 := Option.some.inj hT3
  have hA0_3 : st3.mach.data.regs.get .a0 = (sretOut 0).toBitVec.zeroExtend 32 :=
    evPh hR3 .a0 (v := (sretOut 0).toBitVec.zeroExtend 32) (by rw [← hEq3]; try rfl)
  have hSp3 : st3.mach.data.regs.get .sp = spF :=
    (evPh hR3 .sp (v := (spF + 136#32) + (-136#32)) (by rw [← hEq3]; try rfl)).trans
      (by rw [BitVec.add_assoc]; simp)
  have hS0_3 : st3.mach.data.regs.get .s0 = vkPtr :=
    (evPh hR3 .s0 (v := st2.mach.data.regs.get .s0) (by rw [← hEq3]; try rfl)).trans hS0_2
  have hS1_3 : st3.mach.data.regs.get .s1 = hasherPtr :=
    (evPh hR3 .s1 (v := st2.mach.data.regs.get .s1) (by rw [← hEq3]; try rfl)).trans hS1_2
  obtain ⟨st4, hS4, hL4, hPc4, hR4, hD4⟩ := boot0Step_beq env hPc3 hBr6c94 (by decide)
  let sret68 : Nat → UInt8 := fun i => if i < 65 then sretOut i else tail3B (i - 65)
  have hMerge68 : (CryptoRegionV2.byte (spF + 136#32) 65 sretOut).asSep ⋆ pTail3 =
      (CryptoRegionV2.byte (spF + 136#32) 68 sret68).asSep := by
    rw [byteRegionV2_split_at (spF + 136#32) 65 3 sret68 (by decide),
        show (spF + 136#32) + BitVec.ofNat 32 65 = spF + 201#32 by rw [BitVec.add_assoc]; rfl,
        byteRegionV2_congr (spF + 136#32) 65 sret68 sretOut (fun i hi => by simp [sret68, hi]),
        byteRegionV2_congr (spF + 201#32) 3 (fun i => sret68 (65 + i)) tail3B
          (fun i _ => by simp [sret68, show ¬(65 + i < 65) by omega])]
  by_cases hSLt : leBytesToNat sL < edL
  · -- ACCEPT PATH (`sretOut 0 = 0`, `BEQ` taken -> `0x6000_6c9a`)
    have hD0 : sretOut 0 = 0 := by rw [hDisc]; exact ite_eq_left hSLt
    have hBr4 : (st3.mach.data.regs.get .a0 == st3.mach.data.regs.get .x0) = true := by
      rw [hA0_3, hD0]; rfl
    simp only [hBr4, ↓reduceIte] at hPc4
    have hM4 : st4.mach.data.dmem =⋆
        (CryptoRegionV2.word spCal calWords calW2).asSep ⋆ pPad0 ⋆ pSigInit ⋆ pDigInit ⋆
        (CryptoRegionV2.byte (spF + 136#32) 68 sret68).asSep ⋆ pScrHi25 ⋆ pPad1 ⋆ pSv1 ⋆ pRest := by
      rw [hD4]; have hm := (cryptoMemV2_mk1_unmatch hM3).2
      change st3.mach.data.dmem =⋆
        (CryptoRegionV2.byte (spF + 136#32) 65 sretOut).asSep ⋆ frChk at hm
      have hm' : st3.mach.data.dmem =⋆
          ((CryptoRegionV2.byte (spF + 136#32) 65 sretOut).asSep ⋆ pTail3) ⋆
          (CryptoRegionV2.word spCal calWords calW2).asSep ⋆ pPad0 ⋆ pSigInit ⋆ pDigInit ⋆
          pScrHi25 ⋆ pPad1 ⋆ pSv1 ⋆ pRest := by
            dsimp -failIfUnchanged only [frChk] at hm ⊢; fperm hm
      rw [hMerge68] at hm'; fperm hm'
    obtain ⟨_, stF, calWF, frmWF, rCalcB, hBTail, hRdsAll, hPcF, hSpF', hS0F, hS1F, hMF, hCases,
            hSpec, hIff⟩ :=
      ph_accept_tail env ow calWords ⟨by omega, hCal.2⟩
        st st4 (hL4.trans (hL3.trans (hLTF.trans hL1)))
        frame spCal vkPtr hasherPtr sigPtr ra s0Init s1Init calW2 frmW axW ayW azW atW hasherW svW1
        pkB sigB sret68 payload A hHasher hPc4 (by rw [hR4]; exact hSp3) (by rw [hR4]; exact hS0_3)
        (by rw [hR4]; exact hS1_3) hRaAl hSpAl hSpSram hVkAl hVkWrap hVkDom hHAl hHWrap
        hBX hBY hBZ hBT hAX hAY hAZ hAT hSLt
        (fun j hj => by
          simp only [sret68, show j + 1 < 65 by omega, ↓reduceIte]; exact hCopyOk hSLt j hj)
        rfl rfl rfl hLayF
        (by dsimp -failIfUnchanged only [pPad0, pSigInit, pDigInit, pScrHi25, pPad1, pSv1, pRest,
              spF] at hM4 ⊢
            fperm hM4)
    refine ⟨_, stF, calWF, frmWF,
      (((hB1.trans hBTF).trans hB3).trans (boot0Steps_one hS4)).trans hBTail,
      hRdsAll, hPcF, hSpF', hS0F, hS1F, hMF, hCases,
      fun hCh h0 => ⟨hSLt, Eq.subst
        (motive := fun x => VerifyRawRCalcSpec true pkL rL sL (sha512 payload) A x)
        (hIff.mp h0) (hSpec hCh)⟩,
      fun hCh _ => ⟨rCalcB, hSpec hCh, hIff⟩⟩
  · -- REJECT PATH (`sretOut 0 = 1`, `BEQ` not taken -> `0x6000_6c96` -> `a0 := 1` -> epilogue)
    have hD1 : sretOut 0 = 1 := by rw [hDisc]; exact ite_eq_right hSLt
    have hBr4 : (st3.mach.data.regs.get .a0 == st3.mach.data.regs.get .x0) = false := by
      rw [hA0_3, hD1]; rfl
    simp only [hBr4, Bool.false_eq_true, ↓reduceIte] at hPc4
    let r4 := mkCryptoRegsV2 st4.mach.data.regs [(.sp, .val spF)]
    have hAg4 : r4.agrees mEmpPh st4.mach.data.regs := by
      apply mkCryptoRegsV2_agrees; intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp
      exact ⟨by simp, by rw [hR4]; exact hSp3, trivial⟩
    obtain ⟨cs5, st5, hT5, hB5, hL5, hPc5, hR5, hD5⟩ :=
      run_ph_alu tr_ph_rej hcRej hPc4 hAg4 (pc1 := 0x60006cf2#32) rfl
    have hEq5 := Option.some.inj hT5
    let frEpi := (CryptoRegionV2.word spCal calWords calW2).asSep ⋆
      pPad0 ⋆ pSigInit ⋆ pDigInit ⋆ (CryptoRegionV2.byte (spF + 136#32) 65 sretOut).asSep ⋆
      pTail3 ⋆ pScrHi25 ⋆ pPad1 ⋆ pRest
    obtain ⟨_, stF, hBEpi, hLEpi, hPcF, hSpF', hS0F, hS1F, hA0F, hMF⟩ :=
      ph_epilogue env st5 frEpi spF ra s0Init s1Init 1#32 svW1 hPc5
        (evPh hR5 .sp (v := spF) (by rw [← hEq5]; try rfl))
        (evPh hR5 .a0 (v := 1#32) (by rw [← hEq5]; try rfl))
        hRaAl hVSv1 rfl rfl rfl
        (by rw [hD5, hD4]; have hm := (cryptoMemV2_mk1_unmatch hM3).2
            change st3.mach.data.dmem =⋆
              (CryptoRegionV2.byte (spF + 136#32) 65 sretOut).asSep ⋆ frChk at hm
            dsimp -failIfUnchanged only [frChk, frEpi, pSv1] at hm ⊢; fperm hm)
    obtain ⟨scrW2, hScrGlue2⟩ := wordRegionV2_glue2 (spF + 136#32) 17 25
      (bytesWord sret68) (fun i => frmW (51 + i)) (by decide)
    rw [show (spF + 136#32) + BitVec.ofNat 32 (4 * 17) = spF + 204#32 by
        rw [BitVec.add_assoc]; rfl] at hScrGlue2
    obtain ⟨frmWF, hFrmGF⟩ := ph_glue80 spF frmW (wordBytes (fun i => frmW (2 + i)))
      (fun i => frmW (18 + i)) scrW2 (fun i => frmW (76 + i)) svW1
    refine ⟨_, stF, calW2, frmWF,
      (((hB1.trans hBTF).trans hB3).trans (boot0Steps_one hS4)).trans (hB5.trans hBEpi),
      ⟨[], by rw [hLEpi, hL5, hL4, hL3, hLTF, hL1]; rfl, Or.inl rfl⟩,
      hPcF, hSpF'.trans hSp0Eq.symm, hS0F, hS1F, ?_,
      Or.inr hA0F, fun _ h0 => absurd (hA0F.symm.trans h0) (by decide), fun _ h => absurd h hSLt⟩
    have hMF' : stF.mach.data.dmem =⋆
        (CryptoRegionV2.word spCal calWords calW2).asSep ⋆
        (pPad0 ⋆ pSigInit ⋆ pDigInit ⋆
         (((CryptoRegionV2.byte (spF + 136#32) 65 sretOut).asSep ⋆ pTail3) ⋆ pScrHi25) ⋆
         pPad1 ⋆ pSv1) ⋆ pRest := by dsimp -failIfUnchanged only [frEpi, pSv1] at hMF ⊢; fperm hMF
    rw [hMerge68, byteRegionV2_eq_wordRegionV2 (spF + 136#32) 17 sret68, hScrGlue2, hFrmGF] at hMF'
    dsimp -failIfUnchanged only [pRest, spF] at hMF' ⊢; fperm hMF'

/-- **Soundness Corollary for `VerifyingKey::verify_prehashed` (`0x6000_6c72`, Obligation 2 of
`sigCheckCallContract_mk_rfc8032`, closing Audit R92 `P0-2`, `P1-6`, `P1-7`):**
Quantifies directly over any observed `FirstReturnSteps` return `(n, stObs)` (NO self-assumed
inner existential `FirstReturnSteps`): whenever `stObs` returns `a0 = 0#32` under
`PrehashedMmioConsistent`, proves canonical `S < edL` and
`VerifyRawRCalcSpec true pkL rL sL (sha512 payload) A rL`! -/
theorem bao1xBoot0_verify_prehashed_sound (env : MmioEnv 32) (ow : OuterWrapperContracts env)
    (calWords : Nat) (hCal : 168 ≤ calWords ∧ ow.verifyRaw.stackWords ≤ calWords)
    (stCall : MmioState 32) (frame : Mem 32 → Prop)
    (spCal vkPtr hasherPtr sigPtr retPc : BitVec 32)
    (calW frmW axW ayW azW atW hasherW : Nat → BitVec 32) (pkB sigB : Nat → UInt8)
    (payload : List UInt8) (A : ExtPoint)
    (hHasher : ∃ pad1 pad2 : List UInt8, pad1.length = 4 ∧ pad2.length = 7 ∧
      ∀ j < 42, hasherW j =
        CombohashDriver.bytesU32LEAt
          (CombohashDriver.sha512HasherStateBytesWithPad payload pad1 pad2) (4 * j))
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
    let pkL : List UInt8 := (List.range 32).map pkB
    let rL : List UInt8 := (List.range 32).map sigB
    let sL : List UInt8 := (List.range 32).map (fun i => sigB (32 + i))
    leBytesToNat sL < edL ∧ VerifyRawRCalcSpec true pkL rL sL (sha512 payload) A rL := by
  obtain ⟨k, stRet, _, _, hB, hRds, hPc', hSp', _, _, _, _, hSound, _⟩ :=
    bao1xBoot0_verify_prehashed_correct env ow calWords hCal stCall frame spCal vkPtr hasherPtr
      sigPtr retPc calW frmW axW ayW azW atW hasherW pkB sigB payload A hHasher hPc hSp hA0 hA1 hA2
      hRa hRaAl hSpAl hSpSram hVkAl hVkWrap hVkDom hHAl hHWrap hSigAl hSigWrap hBX hBY hBZ hBT
      hAX hAY hAZ hAT hLayF hMem
  have hEq := (firstReturnSteps_unique hFirst (hUniqueRet k stRet hB hPc' hSp' hRds)).2
  subst hEq
  exact hSound hCh hRes0

end

/-! ## 3. Axiom Purity Guards (`<= std3`) -/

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

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0
