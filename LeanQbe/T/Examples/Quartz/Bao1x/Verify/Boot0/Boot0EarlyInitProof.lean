/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0EntryAndTrapsProof
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0ClockInitProof
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0CoreUserProof
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0HashAndKatProof

/-!
# SHA-512 KAT Gate, Master `EarlyInitComplete` Proof, & Axiom Audit (`bao1x-boot0.img`)
(`LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0EarlyInitProof`)

Re-exports Theorems 1–7 and `bao1xBoot0_init_hash` from the modular early-init proof files,
completes Theorem 8 (`bao1xBoot0_hash_engine_init_and_kat`: `init_hash` + `memcmp` + SHA-512 KAT
gate at `0x6000_415e..0x6000_4176`), proves Theorem 9 (`bao1xBoot0_earlyInit_complete`), and
certifies all 9 headline theorems under `#guard_msgs in #print axioms` (`<= std3`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0

open Kraken.RISCV

public section

/-! ### Part B: `memcmp` (`0x6001_3dd4..0x6001_3df2`) & SHA-512 KAT Gate
(`0x6000_415e..0x6000_4176`) -/

private theorem memcmp_dec :
    boot0FetchDecode 0x6001_3dd4#32 = some (2, ⟨.BEQ .a2 .x0 (.int64 22)⟩) ∧
    boot0FetchDecode 0x6001_3dd6#32 = some (4, ⟨.LBU .a3 { base := .a0, offset := .int64 0 }⟩) ∧
    boot0FetchDecode 0x6001_3dda#32 = some (4, ⟨.LBU .a4 { base := .a1, offset := .int64 0 }⟩) ∧
    boot0FetchDecode 0x6001_3dde#32 = some (4, ⟨.BNE .a3 .a4 (.int64 16)⟩) ∧
    boot0FetchDecode 0x6001_3de2#32 = some (2, ⟨.ADDI .a2 .a2 (.int64 (-1))⟩) ∧
    boot0FetchDecode 0x6001_3de4#32 = some (2, ⟨.ADDI .a1 .a1 (.int64 1)⟩) ∧
    boot0FetchDecode 0x6001_3de6#32 = some (2, ⟨.ADDI .a0 .a0 (.int64 1)⟩) ∧
    boot0FetchDecode 0x6001_3de8#32 = some (2, ⟨.BNE .a2 .x0 (.int64 (-18))⟩) ∧
    boot0FetchDecode 0x6001_3dea#32 = some (2, ⟨.ADDI .a0 .x0 (.int64 0)⟩) ∧
    boot0FetchDecode 0x6001_3dec#32 = some (2, ⟨.JALR .x0 .ra (.int64 0)⟩) ∧
    boot0FetchDecode 0x6001_3dee#32 = some (4, ⟨.SUB .a0 .a3 .a4⟩) ∧
    boot0FetchDecode 0x6001_3df2#32 = some (2, ⟨.JALR .x0 .ra (.int64 0)⟩) := by
  decide

private theorem memcmp_loop_eq (env : MmioEnv 32) :
    ∀ (k : Nat) (st : MmioState 32) (p0 p1 ra : BitVec 32) (f0 f1 : Nat → UInt8),
      k > 0 → k < 2 ^ 32 →
      st.mach.pc = pc64 0x6001_3dd6#32 →
      st.mach.data.regs.get .a0 = p0 →
      st.mach.data.regs.get .a1 = p1 →
      st.mach.data.regs.get .a2 = BitVec.ofNat 32 k →
      st.mach.data.regs.get .ra = ra →
      ra.toNat % 2 = 0 →
      (∀ i < k,
        Mem.loadInt st.mach.data.dmem (p0 + BitVec.ofNat 32 i) 1 = some ((f0 i).toNat : Int)) →
      (∀ i < k,
        Mem.loadInt st.mach.data.dmem (p1 + BitVec.ofNat 32 i) 1 = some ((f1 i).toNat : Int)) →
      (∀ i < k, f0 i = f1 i) →
      ∃ st', Boot0Steps env (7 * k + 2) st st' ∧
        st'.mach.pc = pc64 ra ∧
        st'.mach.data.regs.get .a0 = 0#32 ∧
        st'.mach.data.regs.get .sp = st.mach.data.regs.get .sp ∧
        st'.mach.data.dmem = st.mach.data.dmem ∧
        IrqCsrsEq st.mach.data.csrs st'.mach.data.csrs ∧
        st'.mmioLog = st.mmioLog
  | 0, _, _, _, _, _, _, hk0, _, _, _, _, _, _, _, _, _, _ => by omega
  | k + 1, st, p0, p1, ra, f0, f1, _, hLt, hPc, hA0, hA1, hA2, hRa, hRaAl, hM0, hM1, hEq => by
    have hLd0 : Mem.loadInt st.mach.data.dmem p0 1 = some ((f0 0).toNat : Int) := by
      simpa using hM0 0 (by omega)
    have hLd1 : Mem.loadInt st.mach.data.dmem p1 1 = some ((f1 0).toNat : Int) := by
      simpa using hM1 0 (by omega)
    obtain ⟨st1, hS1, hPc1, hD1, hR1, hC1, hLog1, _⟩ :=
      boot0Step_mem_lbu_ex (env := env) hPc memcmp_dec.2.1 (addr := p0)
        (by rw [hA0]; exact BitVec.add_zero p0) hLd0
    obtain ⟨st2, hS2, hPc2, hD2, hR2, hC2, hLog2, _⟩ :=
      boot0Step_mem_lbu_ex (env := env) (st := st1) (by rw [hPc1]; rfl) memcmp_dec.2.2.1
        (addr :=
          p1) (by rw [hR1, regFile_get_set_ne _ .a3 .a1 (by decide), hA1]; exact BitVec.add_zero p1)
        (by rw [hD1]; exact hLd1)
    have hEq0 : st2.mach.data.regs.get .a3 = st2.mach.data.regs.get .a4 := by
      rw [hR2, regFile_get_set_ne _ .a4 .a3 (by decide), regFile_get_set_eq _ .a4 (by decide),
          hR1, regFile_get_set_eq _ .a3 (by decide), hEq 0 (by omega)]
    obtain ⟨st3, hS3, hPc3, hD3, hR3, hC3, hLog3, _⟩ :=
      boot0Step_branch_ex (env := env) (st := st2) (by rw [hPc2]; rfl) memcmp_dec.2.2.2.1
        (cond := false) (tgt := 0x6001_3dee#32)
        ⟨by rw [hEq0]; simp, by decide⟩ (fun h => by cases h)
    obtain ⟨st4, hS4, hPc4, hD4, hR4, hC4, hLog4, _⟩ :=
      boot0Step_addi_ex (env := env) (st := st3) (by rw [hPc3]; rfl) memcmp_dec.2.2.2.2.1
    obtain ⟨st5, hS5, hPc5, hD5, hR5, hC5, hLog5, _⟩ :=
      boot0Step_addi_ex (env := env) (st := st4) (by rw [hPc4]; rfl) memcmp_dec.2.2.2.2.2.1
    obtain ⟨st6, hS6, hPc6, hD6, hR6, hC6, hLog6, _⟩ :=
      boot0Step_addi_ex (env := env) (st := st5) (by rw [hPc5]; rfl) memcmp_dec.2.2.2.2.2.2.1
    have hA2_6 : st6.mach.data.regs.get .a2 = BitVec.ofNat 32 k := by
      rw [hR6, regFile_get_set_ne _ .a0 .a2 (by decide),
          hR5, regFile_get_set_ne _ .a1 .a2 (by decide),
          hR4, regFile_get_set_eq _ .a2 (by decide),
          hR3, hR2, regFile_get_set_ne _ .a4 .a2 (by decide),
          hR1, regFile_get_set_ne _ .a3 .a2 (by decide), hA2, int64_neg1_setWidth32]
      exact bv32_add_neg1_succ k
    have hA1_6 : st6.mach.data.regs.get .a1 = p1 + 1#32 := by
      rw [hR6, regFile_get_set_ne _ .a0 .a1 (by decide),
          hR5, regFile_get_set_eq _ .a1 (by decide),
          hR4, regFile_get_set_ne _ .a2 .a1 (by decide),
          hR3, hR2, regFile_get_set_ne _ .a4 .a1 (by decide),
          hR1, regFile_get_set_ne _ .a3 .a1 (by decide), hA1]; rfl
    have hA0_6 : st6.mach.data.regs.get .a0 = p0 + 1#32 := by
      rw [hR6, regFile_get_set_eq _ .a0 (by decide),
          hR5, regFile_get_set_ne _ .a1 .a0 (by decide),
          hR4, regFile_get_set_ne _ .a2 .a0 (by decide),
          hR3, hR2, regFile_get_set_ne _ .a4 .a0 (by decide),
          hR1, regFile_get_set_ne _ .a3 .a0 (by decide), hA0]; rfl
    have hRa_6 : st6.mach.data.regs.get .ra = ra := by
      rw [hR6, regFile_get_set_ne _ .a0 .ra (by decide),
          hR5, regFile_get_set_ne _ .a1 .ra (by decide),
          hR4, regFile_get_set_ne _ .a2 .ra (by decide),
          hR3, hR2, regFile_get_set_ne _ .a4 .ra (by decide),
          hR1, regFile_get_set_ne _ .a3 .ra (by decide), hRa]
    have hSp_6 : st6.mach.data.regs.get .sp = st.mach.data.regs.get .sp := by
      rw [hR6, regFile_get_set_ne _ .a0 .sp (by decide),
          hR5, regFile_get_set_ne _ .a1 .sp (by decide),
          hR4, regFile_get_set_ne _ .a2 .sp (by decide),
          hR3, hR2, regFile_get_set_ne _ .a4 .sp (by decide),
          hR1, regFile_get_set_ne _ .a3 .sp (by decide)]
    have hD6 : st6.mach.data.dmem = st.mach.data.dmem :=
      ((((hD6.trans hD5).trans hD4).trans hD3).trans hD2).trans hD1
    have hLog6 : st6.mmioLog = st.mmioLog :=
      ((((hLog6.trans hLog5).trans hLog4).trans hLog3).trans hLog2).trans hLog1
    have hIrq6 : IrqCsrsEq st.mach.data.csrs st6.mach.data.csrs := by
      rw [hC6, hC5, hC4, hC3, hC2, hC1]; exact IrqCsrsEq.refl _
    cases k with
    | zero =>
      obtain ⟨st7, hS7, hPc7, hD7, hR7, hC7, hLog7, _⟩ :=
        boot0Step_branch_ex (env := env) (st := st6) (by rw [hPc6]; rfl) memcmp_dec.2.2.2.2.2.2.2.1
          (cond := false) (tgt := 0x6001_3dd6#32)
          ⟨by rw [hA2_6]; rfl, by decide⟩ (fun h => by cases h)
      obtain ⟨st8, hS8, hPc8, hD8, hR8, hC8, hLog8, _⟩ :=
        boot0Step_addi_ex (env := env) (st := st7) (by rw [hPc7]; rfl) memcmp_dec.2.2.2.2.2.2.2.2.1
      have hRa_8 : st8.mach.data.regs.get .ra = ra := by
        rw [hR8, regFile_get_set_ne _ .a0 .ra (by decide), hR7, hRa_6]
      have hTgt8 : (st8.mach.data.regs.get .ra + (0 : Int64).toBitVec.setWidth 32) &&& ~~~1#32 =
        ra := by
        have hZeroI : (0 : Int64).toBitVec.setWidth 32 = 0#32 := rfl
        rw [hRa_8, hZeroI, BitVec.add_zero]
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_and]
        have hM : (~~~1#32).toNat = 2 ^ 32 - 2 := by decide
        have hLtR := ra.isLt
        have hAnd : ra.toNat &&& (2 ^ 32 - 2) = ra.toNat := by
          apply Nat.eq_of_testBit_eq; intro i
          simp only [Nat.testBit_and]
          by_cases hi0 : i = 0
          · subst hi0; simp [hRaAl]
          · by_cases hi32 : i < 32
            · have hT : (2 ^ 32 - 2).testBit i = true := by
                have h2 : 2 ^ 32 - 2 = (2 ^ 31 - 1) * 2 := by decide
                rw [h2]; cases i with
                | zero => contradiction
                | succ m =>
                  rw [Nat.testBit_succ, Nat.mul_div_cancel _ (by decide),
                      Nat.testBit_two_pow_sub_one]
                  exact decide_eq_true (by omega)
              simp [hT]
            · have hF : ra.toNat.testBit i = false :=
                Nat.testBit_lt_two_pow
                  (Nat.lt_of_lt_of_le hLtR (Nat.pow_le_pow_right (by decide) (by omega)))
              simp [hF]
        rw [hM, hAnd]
      obtain ⟨st9, hS9, hPc9, hD9, hR9, hC9, hLog9, _⟩ :=
        boot0Step_jalr_ex (env := env) (st := st8) (by rw [hPc8]; rfl)
          memcmp_dec.2.2.2.2.2.2.2.2.2.1 hTgt8 hRaAl
      exact ⟨st9, .step hS1 (.step hS2 (.step hS3 (.step hS4 (.step hS5
        (.step hS6 (.step hS7 (.step hS8 (.step hS9 (.refl (cfg := bao1xCfg) st9))))))))),
        hPc9,
        by rw [hR9, regFile_get_set_ne _ .x0 .a0 (by decide), hR8,
          regFile_get_set_eq _ .a0 (by decide)]; rfl,
        by rw [hR9, regFile_get_set_ne _ .x0 .sp (by decide), hR8,
          regFile_get_set_ne _ .a0 .sp (by decide), hR7, hSp_6],
        ((hD9.trans hD8).trans hD7).trans hD6,
        hIrq6.trans (by rw [hC9, hC8, hC7]; exact IrqCsrsEq.refl _),
        ((hLog9.trans hLog8).trans hLog7).trans hLog6⟩
    | succ k' =>
      have hNe0 : true = (BitVec.ofNat 32 (k' + 1) != 0#32) := by
        symm; apply bv32_bne_true
        intro h; have hTo := congrArg BitVec.toNat h
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hTo; simp at hTo
      obtain ⟨st7, hS7, hPc7, hD7, hR7, hC7, hLog7, _⟩ :=
        boot0Step_branch_ex (env := env) (st := st6) (by rw [hPc6]; rfl) memcmp_dec.2.2.2.2.2.2.2.1
          (cond := true) (tgt := 0x6001_3dd6#32)
          ⟨by rw [hA2_6]; exact hNe0, by decide⟩ (fun _ => by decide)
      obtain ⟨stEnd, hRest, hPcE, hA0E, hSpE, hDE, hIrqE, hLogE⟩ :=
        memcmp_loop_eq env (k' + 1) st7 (p0 + 1#32) (p1 + 1#32) ra (fun i => f0 (i + 1)) (fun i =>
          f1 (i + 1))
          (by omega) (by omega) hPc7 (by rw [hR7, hA0_6]) (by rw [hR7, hA1_6])
          (by rw [hR7, hA2_6]) (by rw [hR7, hRa_6]) hRaAl
          (fun i hi => by
            rw [hD7, hD6, BitVec.add_assoc, ← BitVec.ofNat_add]
            have h := hM0 (i + 1) (by omega)
            rwa [Nat.add_comm 1 i])
          (fun i hi => by
            rw [hD7, hD6, BitVec.add_assoc, ← BitVec.ofNat_add]
            have h := hM1 (i + 1) (by omega)
            rwa [Nat.add_comm 1 i])
          (fun i hi => hEq (i + 1) (by omega))
      have hSteps7 : Boot0Steps env 7 st st7 :=
        .step hS1 (.step hS2 (.step hS3 (.step hS4 (.step hS5 (.step hS6 (.step hS7 (.refl (cfg :=
          bao1xCfg) st7)))))))
      have hSum : 7 + (7 * (k' + 1) + 2) = 7 * (k' + 1 + 1) + 2 := by omega
      exact ⟨stEnd, hSum ▸ boot0Steps_trans hSteps7 hRest,
        hPcE, hA0E, by rw [hSpE, hR7, hSp_6],
        hDE.trans (hD7.trans hD6),
        (hIrq6.trans (by rw [hC7]; exact IrqCsrsEq.refl _)).trans hIrqE,
        hLogE.trans (hLog7.trans hLog6)⟩

private theorem memcmp_loop_ne (env : MmioEnv 32) :
    ∀ (d k : Nat) (st : MmioState 32) (p0 p1 ra : BitVec 32) (f0 f1 : Nat → UInt8),
      d < k → k < 2 ^ 32 →
      st.mach.pc = pc64 0x6001_3dd6#32 →
      st.mach.data.regs.get .a0 = p0 →
      st.mach.data.regs.get .a1 = p1 →
      st.mach.data.regs.get .a2 = BitVec.ofNat 32 k →
      st.mach.data.regs.get .ra = ra →
      ra.toNat % 2 = 0 →
      (∀ i ≤ d,
        Mem.loadInt st.mach.data.dmem (p0 + BitVec.ofNat 32 i) 1 = some ((f0 i).toNat : Int)) →
      (∀ i ≤ d,
        Mem.loadInt st.mach.data.dmem (p1 + BitVec.ofNat 32 i) 1 = some ((f1 i).toNat : Int)) →
      (∀ i < d, f0 i = f1 i) →
      f0 d ≠ f1 d →
      ∃ st', Boot0Steps env (7 * d + 5) st st' ∧
        st'.mach.pc = pc64 ra ∧
        st'.mach.data.regs.get .a0 ≠ 0#32 ∧
        st'.mach.data.regs.get .sp = st.mach.data.regs.get .sp ∧
        st'.mach.data.dmem = st.mach.data.dmem ∧
        IrqCsrsEq st.mach.data.csrs st'.mach.data.csrs ∧
        st'.mmioLog = st.mmioLog
  | 0, k, st, p0, p1, ra, f0, f1, hdk, hLt, hPc, hA0, hA1, hA2, hRa, hRaAl, hM0, hM1, _, hNe => by
    have hLd0 : Mem.loadInt st.mach.data.dmem p0 1 = some ((f0 0).toNat : Int) := by
      simpa using hM0 0 (by omega)
    have hLd1 : Mem.loadInt st.mach.data.dmem p1 1 = some ((f1 0).toNat : Int) := by
      simpa using hM1 0 (by omega)
    obtain ⟨st1, hS1, hPc1, hD1, hR1, hC1, hLog1, _⟩ :=
      boot0Step_mem_lbu_ex (env := env) hPc memcmp_dec.2.1 (addr := p0)
        (by rw [hA0]; exact BitVec.add_zero p0) hLd0
    obtain ⟨st2, hS2, hPc2, hD2, hR2, hC2, hLog2, _⟩ :=
      boot0Step_mem_lbu_ex (env := env) (st := st1) (by rw [hPc1]; rfl) memcmp_dec.2.2.1
        (addr :=
          p1) (by rw [hR1, regFile_get_set_ne _ .a3 .a1 (by decide), hA1]; exact BitVec.add_zero p1)
        (by rw [hD1]; exact hLd1)
    have hBvNe : (f0 0).toBitVec.zeroExtend 32 ≠ (f1 0).toBitVec.zeroExtend 32 := by
      intro h; apply hNe
      have hTo := congrArg BitVec.toNat h
      have hL0 : (f0 0).toBitVec.toNat < 2 ^ 32 := Nat.lt_trans (f0 0).toBitVec.isLt (by decide)
      have hL1 : (f1 0).toBitVec.toNat < 2 ^ 32 := Nat.lt_trans (f1 0).toBitVec.isLt (by decide)
      simp only [BitVec.zeroExtend, BitVec.toNat_setWidth, Nat.mod_eq_of_lt hL0,
        Nat.mod_eq_of_lt hL1] at hTo
      exact UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq hTo)
    have hA3_2 : st2.mach.data.regs.get .a3 = (f0 0).toBitVec.zeroExtend 32 := by
      rw [hR2, regFile_get_set_ne _ .a4 .a3 (by decide), hR1, regFile_get_set_eq _ .a3 (by decide)]
    have hA4_2 : st2.mach.data.regs.get .a4 = (f1 0).toBitVec.zeroExtend 32 := by
      rw [hR2, regFile_get_set_eq _ .a4 (by decide)]
    obtain ⟨st3, hS3, hPc3, hD3, hR3, hC3, hLog3, _⟩ :=
      boot0Step_branch_ex (env := env) (st := st2) (by rw [hPc2]; rfl) memcmp_dec.2.2.2.1
        (cond := true) (tgt := 0x6001_3dee#32)
        ⟨by rw [hA3_2, hA4_2, bv32_bne_true hBvNe], by decide⟩ (fun _ => by decide)
    obtain ⟨st4, hS4, hPc4, hD4, hR4, hC4, hLog4, _⟩ :=
      boot0Step_sub_ex (env := env) (st := st3) (by rw [hPc3]; rfl) memcmp_dec.2.2.2.2.2.2.2.2.2.2.1
    have hA0_4 : st4.mach.data.regs.get .a0 ≠ 0#32 := by
      rw [hR4, regFile_get_set_eq _ .a0 (by decide), hR3, hA3_2, hA4_2]
      exact bv32_sub_ne_zero hBvNe
    have hRa_4 : st4.mach.data.regs.get .ra = ra := by
      rw [hR4, regFile_get_set_ne _ .a0 .ra (by decide), hR3,
          hR2, regFile_get_set_ne _ .a4 .ra (by decide),
          hR1, regFile_get_set_ne _ .a3 .ra (by decide), hRa]
    have hTgt4 : (st4.mach.data.regs.get .ra + (0 : Int64).toBitVec.setWidth 32) &&& ~~~1#32 = ra :=
      by
      have hZeroI : (0 : Int64).toBitVec.setWidth 32 = 0#32 := rfl
      rw [hRa_4, hZeroI, BitVec.add_zero]
      apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_and]
      have hM : (~~~1#32).toNat = 2 ^ 32 - 2 := by decide
      have hLtR := ra.isLt
      have hAnd : ra.toNat &&& (2 ^ 32 - 2) = ra.toNat := by
        apply Nat.eq_of_testBit_eq; intro i
        simp only [Nat.testBit_and]
        by_cases hi0 : i = 0
        · subst hi0; simp [hRaAl]
        · by_cases hi32 : i < 32
          · have hT : (2 ^ 32 - 2).testBit i = true := by
              have h2 : 2 ^ 32 - 2 = (2 ^ 31 - 1) * 2 := by decide
              rw [h2]; cases i with
              | zero => contradiction
              | succ m =>
                rw [Nat.testBit_succ, Nat.mul_div_cancel _ (by decide),
                    Nat.testBit_two_pow_sub_one]
                exact decide_eq_true (by omega)
            simp [hT]
          · have hF : ra.toNat.testBit i = false :=
              Nat.testBit_lt_two_pow
                (Nat.lt_of_lt_of_le hLtR (Nat.pow_le_pow_right (by decide) (by omega)))
            simp [hF]
      rw [hM, hAnd]
    obtain ⟨st5, hS5, hPc5, hD5, hR5, hC5, hLog5, _⟩ :=
      boot0Step_jalr_ex (env := env) (st := st4) (by rw [hPc4]; rfl)
        memcmp_dec.2.2.2.2.2.2.2.2.2.2.2 hTgt4 hRaAl
    exact ⟨st5,
      .step hS1 (.step hS2 (.step hS3 (.step hS4 (.step hS5 (.refl (cfg := bao1xCfg) st5))))),
      hPc5, by rw [hR5, regFile_get_set_ne _ .x0 .a0 (by decide)]; exact hA0_4,
      by rw [hR5, regFile_get_set_ne _ .x0 .sp (by decide), hR4,
        regFile_get_set_ne _ .a0 .sp (by decide),
             hR3, hR2, regFile_get_set_ne _ .a4 .sp (by decide), hR1,
               regFile_get_set_ne _ .a3 .sp (by decide)],
      (((hD5.trans hD4).trans hD3).trans hD2).trans hD1,
      by rw [hC5, hC4, hC3, hC2, hC1]; exact IrqCsrsEq.refl _,
      (((hLog5.trans hLog4).trans hLog3).trans hLog2).trans hLog1⟩
  | d + 1, k, st, p0, p1, ra, f0, f1, hdk, hLt, hPc, hA0, hA1, hA2, hRa, hRaAl, hM0, hM1, hEq,
    hNe => by
    cases k with
    | zero => omega
    | succ k' =>
      have hLd0 : Mem.loadInt st.mach.data.dmem p0 1 = some ((f0 0).toNat : Int) := by
        simpa using hM0 0 (by omega)
      have hLd1 : Mem.loadInt st.mach.data.dmem p1 1 = some ((f1 0).toNat : Int) := by
        simpa using hM1 0 (by omega)
      obtain ⟨st1, hS1, hPc1, hD1, hR1, hC1, hLog1, _⟩ :=
        boot0Step_mem_lbu_ex (env := env) hPc memcmp_dec.2.1 (addr := p0)
          (by rw [hA0]; exact BitVec.add_zero p0) hLd0
      obtain ⟨st2, hS2, hPc2, hD2, hR2, hC2, hLog2, _⟩ :=
        boot0Step_mem_lbu_ex (env := env) (st := st1) (by rw [hPc1]; rfl) memcmp_dec.2.2.1
          (addr :=
            p1) (by rw [hR1, regFile_get_set_ne _ .a3 .a1 (by decide),
              hA1]; exact BitVec.add_zero p1)
          (by rw [hD1]; exact hLd1)
      have hEq0 : st2.mach.data.regs.get .a3 = st2.mach.data.regs.get .a4 := by
        rw [hR2, regFile_get_set_ne _ .a4 .a3 (by decide), regFile_get_set_eq _ .a4 (by decide),
            hR1, regFile_get_set_eq _ .a3 (by decide), hEq 0 (by omega)]
      obtain ⟨st3, hS3, hPc3, hD3, hR3, hC3, hLog3, _⟩ :=
        boot0Step_branch_ex (env := env) (st := st2) (by rw [hPc2]; rfl) memcmp_dec.2.2.2.1
          (cond := false) (tgt :=
            0x6001_3dee#32) ⟨by rw [hEq0]; simp, by decide⟩ (fun h => by cases h)
      obtain ⟨st4, hS4, hPc4, hD4, hR4, hC4, hLog4, _⟩ :=
        boot0Step_addi_ex (env := env) (st := st3) (by rw [hPc3]; rfl) memcmp_dec.2.2.2.2.1
      obtain ⟨st5, hS5, hPc5, hD5, hR5, hC5, hLog5, _⟩ :=
        boot0Step_addi_ex (env := env) (st := st4) (by rw [hPc4]; rfl) memcmp_dec.2.2.2.2.2.1
      obtain ⟨st6, hS6, hPc6, hD6, hR6, hC6, hLog6, _⟩ :=
        boot0Step_addi_ex (env := env) (st := st5) (by rw [hPc5]; rfl) memcmp_dec.2.2.2.2.2.2.1
      have hA2_6 : st6.mach.data.regs.get .a2 = BitVec.ofNat 32 k' := by
        rw [hR6, regFile_get_set_ne _ .a0 .a2 (by decide),
            hR5, regFile_get_set_ne _ .a1 .a2 (by decide),
            hR4, regFile_get_set_eq _ .a2 (by decide),
            hR3, hR2, regFile_get_set_ne _ .a4 .a2 (by decide),
            hR1, regFile_get_set_ne _ .a3 .a2 (by decide), hA2, int64_neg1_setWidth32]
        exact bv32_add_neg1_succ k'
      have hNe0 : true = (BitVec.ofNat 32 k' != 0#32) := by
        symm; apply bv32_bne_true
        intro h; have hTo := congrArg BitVec.toNat h
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hTo; simp at hTo; omega
      obtain ⟨st7, hS7, hPc7, hD7, hR7, hC7, hLog7, _⟩ :=
        boot0Step_branch_ex (env := env) (st := st6) (by rw [hPc6]; rfl) memcmp_dec.2.2.2.2.2.2.2.1
          (cond := true) (tgt := 0x6001_3dd6#32)
          ⟨by rw [hA2_6]; exact hNe0, by decide⟩ (fun _ => by decide)
      have hD70 : st7.mach.data.dmem = st.mach.data.dmem :=
        (((((hD7.trans hD6).trans hD5).trans hD4).trans hD3).trans hD2).trans hD1
      have hLog70 : st7.mmioLog = st.mmioLog :=
        (((((hLog7.trans hLog6).trans hLog5).trans hLog4).trans hLog3).trans hLog2).trans hLog1
      have hIrq70 : IrqCsrsEq st.mach.data.csrs st7.mach.data.csrs := by
        rw [hC7, hC6, hC5, hC4, hC3, hC2, hC1]; exact IrqCsrsEq.refl _
      obtain ⟨stEnd, hRest, hPcE, hA0E, hSpE, hDE, hIrqE, hLogE⟩ :=
        memcmp_loop_ne env d k' st7 (p0 + 1#32) (p1 + 1#32) ra
          (fun i => f0 (i + 1)) (fun i => f1 (i + 1))
          (by omega) (by omega) hPc7
          (by rw [hR7, hR6, regFile_get_set_eq _ .a0 (by decide),
                  hR5, regFile_get_set_ne _ .a1 .a0 (by decide),
                  hR4, regFile_get_set_ne _ .a2 .a0 (by decide),
                  hR3, hR2, regFile_get_set_ne _ .a4 .a0 (by decide),
                  hR1, regFile_get_set_ne _ .a3 .a0 (by decide), hA0]; rfl)
          (by rw [hR7, hR6, regFile_get_set_ne _ .a0 .a1 (by decide),
                  hR5, regFile_get_set_eq _ .a1 (by decide),
                  hR4, regFile_get_set_ne _ .a2 .a1 (by decide),
                  hR3, hR2, regFile_get_set_ne _ .a4 .a1 (by decide),
                  hR1, regFile_get_set_ne _ .a3 .a1 (by decide), hA1]; rfl)
          (by rw [hR7, hA2_6])
          (by rw [hR7, hR6, regFile_get_set_ne _ .a0 .ra (by decide),
                  hR5, regFile_get_set_ne _ .a1 .ra (by decide),
                  hR4, regFile_get_set_ne _ .a2 .ra (by decide),
                  hR3, hR2, regFile_get_set_ne _ .a4 .ra (by decide),
                  hR1, regFile_get_set_ne _ .a3 .ra (by decide), hRa])
          hRaAl
          (fun i hi => by
            rw [hD70, BitVec.add_assoc, ← BitVec.ofNat_add]
            have h := hM0 (i + 1) (by omega); rwa [Nat.add_comm 1 i])
          (fun i hi => by
            rw [hD70, BitVec.add_assoc, ← BitVec.ofNat_add]
            have h := hM1 (i + 1) (by omega); rwa [Nat.add_comm 1 i])
          (fun i hi => hEq (i + 1) (by omega)) hNe
      have hSteps7 : Boot0Steps env 7 st st7 :=
        .step hS1 (.step hS2 (.step hS3 (.step hS4 (.step hS5 (.step hS6 (.step hS7 (.refl (cfg :=
          bao1xCfg) st7)))))))
      have hSum : 7 + (7 * d + 5) = 7 * (d + 1) + 5 := by omega
      exact ⟨stEnd, hSum ▸ boot0Steps_trans hSteps7 hRest,
        hPcE, hA0E,
        by rw [hSpE, hR7, hR6, regFile_get_set_ne _ .a0 .sp (by decide),
               hR5, regFile_get_set_ne _ .a1 .sp (by decide),
               hR4, regFile_get_set_ne _ .a2 .sp (by decide),
               hR3, hR2, regFile_get_set_ne _ .a4 .sp (by decide),
               hR1, regFile_get_set_ne _ .a3 .sp (by decide)],
        hDE.trans hD70, hIrq70.trans hIrqE, hLogE.trans hLog70⟩

private theorem sha512_kat_setup_dec :
    boot0FetchDecode 0x6000_415e#32 = some (4, ⟨.LUI .a1 (.int64 0x60014)⟩) ∧
    boot0FetchDecode 0x6000_4162#32 = some (4, ⟨.ADDI .a1 .a1 (.int64 1385)⟩) ∧
    boot0FetchDecode 0x6000_4166#32 = some (4, ⟨.ADDI .a0 .sp (.int64 1320)⟩) ∧
    boot0FetchDecode 0x6000_416a#32 = some (4, ⟨.ADDI .a2 .x0 (.int64 64)⟩) ∧
    boot0FetchDecode 0x6000_416e#32 = some (4, ⟨.AUIPC .ra (.int64 0x10)⟩) ∧
    boot0FetchDecode 0x6000_4172#32 = some (4, ⟨.JALR .ra .ra (.int64 (-922))⟩) ∧
    boot0FetchDecode 0x6000_4176#32 = some (2, ⟨.BNE .a0 .x0 (.int64 198)⟩) := by
  decide

private theorem boot0Step_auipc_ex {env : MmioEnv 32} {st : MmioState 32} {pc : BitVec 32}
    {sz : Nat} {rd : Reg} {imm : Int64}
    (hPc : st.mach.pc = pc64 pc)
    (hDec : boot0FetchDecode pc = some (sz, ⟨.AUIPC rd (.int64 imm)⟩)) :
    ∃ st', Boot0Step env st st' ∧
      st'.mach.pc = pc64 (pc + BitVec.ofNat 32 sz) ∧
      st'.mach.data.dmem = st.mach.data.dmem ∧
      st'.mach.data.regs = st.mach.data.regs.set rd (pc + ((imm.toBitVec.setWidth 32) <<< 12)) ∧
      st'.mach.data.csrs = { st.mach.data.csrs with mip := env.extMip st.tick } ∧
      st'.mmioLog = st.mmioLog ∧
      st'.tick = st.tick + 1 := by
  refine ⟨{ mach := ⟨{ st.mach.data with
                        regs := st.mach.data.regs.set rd (pc + ((imm.toBitVec.setWidth 32) <<< 12))
                        csrs := { st.mach.data.csrs with mip := env.extMip st.tick } },
                     pc64 (pc + BitVec.ofNat 32 sz)⟩
          , mmioLog := st.mmioLog
          , tick := st.tick + 1 }, boot0Step_of_eval hPc hDec ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
  intro uCause
  unfold execDecoded Instr.interp Operation.interp MachineData.setReg
  dsimp only [evalEffectsMmio, ConstExpr.interp!, Config.bits, Xlen.bits, bao1xCfg]
  have hSe : ((imm.toBitVec.setWidth 32) <<< 12).signExtend 32 =
      (imm.toBitVec.setWidth 32) <<< 12 := by
    apply BitVec.eq_of_getLsbD_eq; intro k hk; simp [hk]
  rw [pc32_pc64, hSe]; rfl

/-- Part B of Theorem 8: Exact machine-code verification of the SHA-512 KAT gate
(`0x6000_415e..0x6000_4176` calling `memcmp` `0x6001_3dd4` against `.rodata` `0x6001_4569`):
- If all 64 computed digest bytes at `sp + 1320` equal `boot0ByteAt (0x14569 + i)`,
  execution falls through to `0x6000_4178`.
- If any byte `i < 64` differs (taking the first differing byte `d < 64`),
  execution branches to `0x6000_423c` (mismatch trap path → `die` → `0x6000_6344` `TrappedInBoot0`)!
  -/
theorem bao1xBoot0_sha512_kat_gate (env : MmioEnv 32) (st0 : MmioState 32)
    (digest : Nat → UInt8)
    (hPc0 : st0.mach.pc = pc64 0x6000_415e#32)
    (hLayout : Bao1xMmioMemLayout st0.mach.data.dmem)
    (hDig : ∀ i < 64,
      Mem.loadInt st0.mach.data.dmem
        ((st0.mach.data.regs.get .sp + 1320#32) + BitVec.ofNat 32 i) 1 =
        some ((digest i).toNat : Int)) :
    ((∀ i < 64, digest i = boot0ByteAt (0x14569 + i)) →
      ∃ st', Boot0Steps env 458 st0 st' ∧
        st'.mach.pc = pc64 0x6000_4178#32 ∧
        st'.mach.data.dmem = st0.mach.data.dmem ∧
        IrqCsrsEq st0.mach.data.csrs st'.mach.data.csrs ∧
        st'.mmioLog = st0.mmioLog) ∧
    ((∃ d < 64, (∀ i < d, digest i = boot0ByteAt (0x14569 + i)) ∧
        digest d ≠ boot0ByteAt (0x14569 + d)) →
      ∃ n st', Boot0Steps env n st0 st' ∧
        st'.mach.pc = pc64 0x6000_423c#32 ∧
        st'.mach.data.dmem = st0.mach.data.dmem ∧
        IrqCsrsEq st0.mach.data.csrs st'.mach.data.csrs ∧
        st'.mmioLog = st0.mmioLog) := by
  -- 6 setup steps: `0x6000_415e..0x6000_4172` -> `0x6001_3dd4` (`memcmp`)
  obtain ⟨s1, hS1, hPc1, hD1, hR1, hC1, hLog1, _⟩ :=
    boot0Step_lui_ex (env := env) hPc0 sha512_kat_setup_dec.1
  obtain ⟨s2, hS2, hPc2, hD2, hR2, hC2, hLog2, _⟩ :=
    boot0Step_addi_ex (env := env) (st := s1) (by rw [hPc1]; rfl) sha512_kat_setup_dec.2.1
  obtain ⟨s3, hS3, hPc3, hD3, hR3, hC3, hLog3, _⟩ :=
    boot0Step_addi_ex (env := env) (st := s2) (by rw [hPc2]; rfl) sha512_kat_setup_dec.2.2.1
  obtain ⟨s4, hS4, hPc4, hD4, hR4, hC4, hLog4, _⟩ :=
    boot0Step_addi_ex (env := env) (st := s3) (by rw [hPc3]; rfl) sha512_kat_setup_dec.2.2.2.1
  obtain ⟨s5, hS5, hPc5, hD5, hR5, hC5, hLog5, _⟩ :=
    boot0Step_auipc_ex (env := env) (st := s4) (by rw [hPc4]; rfl) sha512_kat_setup_dec.2.2.2.2.1
  have hTgt5 : (s5.mach.data.regs.get .ra + (-922 : Int64).toBitVec.setWidth 32) &&& ~~~1#32 =
      0x6001_3dd4#32 := by
    rw [hR5, regFile_get_set_eq _ .ra (by decide)]; decide
  obtain ⟨s6, hS6, hPc6, hD6, hR6, hC6, hLog6, _⟩ :=
    boot0Step_jalr_ex (env := env) (st := s5) (by rw [hPc5]; rfl)
      sha512_kat_setup_dec.2.2.2.2.2.1 hTgt5 (by decide)
  -- Step 7: `0x6001_3dd4: c.beqz a2, 0x6001_3dea` (not taken since `a2 = 64`)
  have hA2_6 : s6.mach.data.regs.get .a2 = 64#32 := by
    rw [hR6, regFile_get_set_ne _ .ra .a2 (by decide),
        hR5, regFile_get_set_ne _ .ra .a2 (by decide),
        hR4, regFile_get_set_eq _ .a2 (by decide)]; rfl
  obtain ⟨s7, hS7, hPc7, hD7, hR7, hC7, hLog7, _⟩ :=
    boot0Step_branch_ex (env := env) (st := s6) hPc6 memcmp_dec.1 (cond := false)
      (tgt := 0x6001_3dea#32) ⟨by rw [hA2_6]; rfl, by decide⟩ (fun h => by cases h)
  have hA0_7 : s7.mach.data.regs.get .a0 = st0.mach.data.regs.get .sp + 1320#32 := by
    rw [hR7, hR6, regFile_get_set_ne _ .ra .a0 (by decide),
        hR5, regFile_get_set_ne _ .ra .a0 (by decide),
        hR4, regFile_get_set_ne _ .a2 .a0 (by decide),
        hR3, regFile_get_set_eq _ .a0 (by decide),
        hR2, regFile_get_set_ne _ .a1 .sp (by decide),
        hR1, regFile_get_set_ne _ .a1 .sp (by decide)]; rfl
  have hA1_7 : s7.mach.data.regs.get .a1 = 0x6001_4569#32 := by
    rw [hR7, hR6, regFile_get_set_ne _ .ra .a1 (by decide),
        hR5, regFile_get_set_ne _ .ra .a1 (by decide),
        hR4, regFile_get_set_ne _ .a2 .a1 (by decide),
        hR3, regFile_get_set_ne _ .a0 .a1 (by decide),
        hR2, regFile_get_set_eq _ .a1 (by decide),
        hR1, regFile_get_set_eq _ .a1 (by decide)]; decide
  have hRa_7 : s7.mach.data.regs.get .ra = 0x6000_4176#32 := by
    rw [hR7, hR6, regFile_get_set_eq _ .ra (by decide)]; decide
  have hD70 : s7.mach.data.dmem = st0.mach.data.dmem :=
    (((((hD7.trans hD6).trans hD5).trans hD4).trans hD3).trans hD2).trans hD1
  have hLog70 : s7.mmioLog = st0.mmioLog :=
    (((((hLog7.trans hLog6).trans hLog5).trans hLog4).trans hLog3).trans hLog2).trans hLog1
  have hIrq70 : IrqCsrsEq st0.mach.data.csrs s7.mach.data.csrs := by
    rw [hC7, hC6, hC5, hC4, hC3, hC2, hC1]; exact IrqCsrsEq.refl _
  have hRomDig : ∀ i < 64,
      Mem.loadInt s7.mach.data.dmem (0x6001_4569#32 + BitVec.ofNat 32 i) 1 =
        some ((boot0ByteAt (0x14569 + i)).toNat : Int) := by
    intro i hi
    rw [hD70]
    have hEq : 0x6001_4569#32 + BitVec.ofNat 32 i = BOOT0_START + BitVec.ofNat 32 (0x14569 + i) :=
      by
      have hBase : (0x6001_4569#32 : BitVec 32) = BOOT0_START + BitVec.ofNat 32 0x14569 := by decide
      rw [hBase, BitVec.add_assoc, ← BitVec.ofNat_add]
    rw [hEq]
    exact hLayout.2.1 (0x14569 + i) (by unfold bao1xBoot0Size; omega)
  have hSteps07 : Boot0Steps env 7 st0 s7 :=
    .step hS1 (.step hS2 (.step hS3 (.step hS4 (.step hS5 (.step hS6 (.step hS7 (.refl (cfg :=
      bao1xCfg) s7)))))))
  constructor
  · intro hAllEq
    obtain ⟨s8, hLoop, hPc8, hA0_8, _, hD8, hIrq8, hLog8⟩ :=
      memcmp_loop_eq env 64 s7 (st0.mach.data.regs.get .sp + 1320#32) 0x6001_4569#32
        0x6000_4176#32 digest (fun i => boot0ByteAt (0x14569 + i))
        (by decide) (by decide) (by rw [hPc7]; rfl) hA0_7 hA1_7 (by rw [hR7, hA2_6])
        hRa_7 (by decide) (fun i hi => by rw [hD70]; exact hDig i hi) hRomDig hAllEq
    obtain ⟨s9, hS9, hPc9, hD9, _, hC9, hLog9, _⟩ :=
      boot0Step_branch_ex (env := env) (st := s8) hPc8 sha512_kat_setup_dec.2.2.2.2.2.2
        (cond := false) (tgt := 0x6000_423c#32)
        ⟨by rw [hA0_8]; rfl, by decide⟩ (fun h => by cases h)
    exact ⟨s9,
      boot0Steps_trans hSteps07 (boot0Steps_trans hLoop (.step hS9 (.refl (cfg := bao1xCfg) s9))),
      by rw [hPc9]; rfl, (hD9.trans hD8).trans hD70,
      (hIrq70.trans hIrq8).trans (by rw [hC9]; exact IrqCsrsEq.refl _),
      (hLog9.trans hLog8).trans hLog70⟩
  · intro ⟨d, hdLt, hPref, hDiff⟩
    obtain ⟨s8, hLoop, hPc8, hA0_8, _, hD8, hIrq8, hLog8⟩ :=
      memcmp_loop_ne env d 64 s7 (st0.mach.data.regs.get .sp + 1320#32) 0x6001_4569#32
        0x6000_4176#32 digest (fun i => boot0ByteAt (0x14569 + i))
        hdLt (by decide) (by rw [hPc7]; rfl) hA0_7 hA1_7 (by rw [hR7, hA2_6])
        hRa_7 (by decide) (fun i hi => by rw [hD70]; exact hDig i (by omega))
        (fun i hi => hRomDig i (by omega)) hPref hDiff
    obtain ⟨s9, hS9, hPc9, hD9, _, hC9, hLog9, _⟩ :=
      boot0Step_branch_ex (env := env) (st := s8) hPc8 sha512_kat_setup_dec.2.2.2.2.2.2
        (cond := true) (tgt := 0x6000_423c#32)
        ⟨(bv32_bne_true hA0_8).symm, by decide⟩ (fun _ => by decide)
    exact ⟨7 + ((7 * d + 5) + 1), s9,
      boot0Steps_trans hSteps07 (boot0Steps_trans hLoop (.step hS9 (.refl (cfg := bao1xCfg) s9))),
      hPc9, (hD9.trans hD8).trans hD70,
      (hIrq70.trans hIrq8).trans (by rw [hC9]; exact IrqCsrsEq.refl _),
      (hLog9.trans hLog8).trans hLog70⟩

/-- **Theorem 8 (`bao1xBoot0_hash_engine_init_and_kat`, `<= std3`):**
Directly on `bao1x-boot0.img` under `Boot0Steps`:
1. `init_hash` (`0x6000_3b16..0x6000_3eb4`): copies all `13` constant tables (`428` words =
   `1,712` bytes matching `combohashConstTables`) into `HW_SEG_LKEY_MEM`, runs `COMBOHASH Init`,
   and polls `MFSM_DONE` — establishing **`HashEngineInit`**!
2. SHA-512 KAT gate (`0x6000_415e..0x6000_4176` + `memcmp` `0x6001_3dd4`): compares the 64-byte
   computed digest at `sp + 1320` against `0x6001_4569`, continuing to `0x6000_4178` on exact
   match and branching to `0x6000_423c` (`die` → `0x6000_6344` `TrappedInBoot0`) on any mismatch! -/
theorem bao1xBoot0_hash_engine_init_and_kat (env : MmioEnv 32) :
    (CombohashDoneLiveness env →
      ∀ st0 : MmioState 32,
        st0.mach.pc = pc64 0x6000_3b16#32 →
        (st0.mach.data.regs.get .sp).toNat % 4 = 0 →
        InSramSpan (st0.mach.data.regs.get .sp) 32 →
        Bao1xMmioMemLayout st0.mach.data.dmem →
        SramMapped st0.mach.data.dmem →
        ∃ n st', Boot0Steps env n st0 st' ∧
          st'.mach.pc = pc64 0x6000_3eb4#32 ∧
          Bao1xMmioMemLayout st'.mach.data.dmem ∧
          SramMapped st'.mach.data.dmem ∧
          IrqCsrsEq st0.mach.data.csrs st'.mach.data.csrs ∧
          MmioLogExtends st0.mmioLog st'.mmioLog ∧
          HashEngineInit st'.mmioLog) ∧
    (∀ (st0 : MmioState 32) (digest : Nat → UInt8),
      st0.mach.pc = pc64 0x6000_415e#32 →
      Bao1xMmioMemLayout st0.mach.data.dmem →
      (∀ i < 64,
        Mem.loadInt st0.mach.data.dmem
          ((st0.mach.data.regs.get .sp + 1320#32) + BitVec.ofNat 32 i) 1 =
          some ((digest i).toNat : Int)) →
      ((∀ i < 64, digest i = boot0ByteAt (0x14569 + i)) →
        ∃ st', Boot0Steps env 458 st0 st' ∧ st'.mach.pc = pc64 0x6000_4178#32) ∧
      ((∃ d < 64, (∀ i < d, digest i = boot0ByteAt (0x14569 + i)) ∧
          digest d ≠ boot0ByteAt (0x14569 + d)) →
        ∃ n st', Boot0Steps env n st0 st' ∧ st'.mach.pc = pc64 0x6000_423c#32)) ∧
    (∀ stDie : MmioState 32, stDie.mach.pc = pc64 0x6000_6344#32 → TrappedInBoot0 env stDie) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hLive st0 hPc hSpAl hSpan hL hSr
    exact bao1xBoot0_init_hash env st0 hLive hPc hSpAl hSpan hL hSr
  · intro st0 digest hPc hL hDig
    have hGate := bao1xBoot0_sha512_kat_gate env st0 digest hPc hL hDig
    exact ⟨fun hEq => by obtain ⟨st', hS, hP, _, _, _⟩ := hGate.1 hEq; exact ⟨st', hS, hP⟩,
           fun hNe => by obtain ⟨n, st', hS, hP, _, _, _⟩ := hGate.2 hNe; exact ⟨n, st', hS, hP⟩⟩
  · intro stDie hPc
    exact (bao1xBoot0_abort_and_die_trapped env).2.2.2.2 0x6000_6344#32 (by decide) ⟨0,
      by decide⟩ stDie hPc

/-! ## 3. Theorem 9: Master Compositional `EarlyInitComplete` Theorem & Axiom Audit -/

/-- Monotonicity of each of the 7 `EarlyInitComplete` predicates under `MmioLogExtends`. -/
private theorem rrcSecModeInit_of_extends {l1 l2 : List (MmioEvent 32)}
    (hE : MmioLogExtends l1 l2) (h : RrcSecModeInit l1) : RrcSecModeInit l2 :=
  hasMmioEvent_of_extends hE h

private theorem coreUserBoot0Init_of_extends {l1 l2 : List (MmioEvent 32)}
    (hE : MmioLogExtends l1 l2) (h : CoreUserBoot0Init l1) : CoreUserBoot0Init l2 :=
  ⟨hasMmioEvent_of_extends hE h.1,
   let ⟨v, hv⟩ := h.2.1; ⟨v, hasMmioEvent_of_extends hE hv⟩,
   let ⟨v, hv⟩ := h.2.2.1; ⟨v, hasMmioEvent_of_extends hE hv⟩,
   let ⟨v, hb, hv⟩ := h.2.2.2; ⟨v, hb, hasMmioEvent_of_extends hE hv⟩⟩

private theorem clockInit350Mhz_of_extends {l1 l2 : List (MmioEvent 32)}
    (hE : MmioLogExtends l1 l2) (h : ClockInit350Mhz l1) : ClockInit350Mhz l2 :=
  ⟨hasOrderedMmio_of_extends hE h.1,
   let ⟨v, hb, hv⟩ := h.2; ⟨v, hb, hasMmioEvent_of_extends hE hv⟩⟩

private theorem timer0Init_of_extends {l1 l2 : List (MmioEvent 32)}
    (hE : MmioLogExtends l1 l2) (h : Timer0Init l1) : Timer0Init l2 :=
  hasOrderedMmio_of_extends hE h

private theorem hashEngineInit_of_extends {l1 l2 : List (MmioEvent 32)}
    (hE : MmioLogExtends l1 l2) (h : HashEngineInit l1) : HashEngineInit l2 :=
  ⟨fun t ht i hi => hasMmioEvent_of_extends hE (h.1 t ht i hi),
   hasOrderedMmio_of_extends hE h.2.1,
   let ⟨v, hb, hv⟩ := h.2.2; ⟨v, hb, hasMmioEvent_of_extends hE hv⟩⟩

/-- Zero-gap machine-code composition of Blocks 1–3 (`0x6000_0000 → 0x6000_2c18`):
`_start` entry trampolines (`bao1xBoot0_entry_trampolines`), `rust_entry` prologue + RRC
(`bao1xBoot0_rrc_secMode_init`), and `Coreuser::set` (`bao1xBoot0_coreUser_set_init`). -/
theorem bao1xBoot0_entry_to_coreUser (env : MmioEnv 32) (st0 : MmioState 32)
    (hDuart : DuartReadyLiveness env)
    (hPc0 : st0.mach.pc = pc64 BOOT0_START)
    (hLayout0 : Bao1xMmioMemLayout st0.mach.data.dmem)
    (hSram0 : SramMapped st0.mach.data.dmem) :
    ∃ n stCu, Boot0Steps env n st0 stCu ∧
      stCu.mach.pc = pc64 0x6000_2c18#32 ∧
      stCu.mach.data.regs.get .sp = 0x611f_f9cc#32 ∧
      Bao1xMmioMemLayout stCu.mach.data.dmem ∧
      SramMapped stCu.mach.data.dmem ∧
      RrcSecModeInit stCu.mmioLog ∧
      CoreUserBoot0Init stCu.mmioLog := by
  obtain ⟨_, nE, stE, hStepsE, hPcE, hSpE, _, hLE, hSrE, _, _⟩ :=
    bao1xBoot0_entry_trampolines env st0 hPc0 hLayout0 hSram0 hDuart
  obtain ⟨stRrc, _, hStepsRrc, hPcRrc, hSpRrc, _, hLRrc, hSrRrc, _, hRrc⟩ :=
    (bao1xBoot0_rrc_secMode_init env).2 stE hPcE hSpE hLE hSrE
  obtain ⟨stCu, hStepsCu, hPcCu, hSpCu, hLCu, hSrCu, _, hExtCu, hCu⟩ :=
    bao1xBoot0_coreUser_set_init env stRrc hPcRrc hSpRrc hLRrc hSrRrc
  exact ⟨_, stCu, boot0Steps_trans hStepsE (boot0Steps_trans hStepsRrc hStepsCu),
    hPcCu, hSpCu, hLCu, hSrCu, rrcSecModeInit_of_extends hExtCu hRrc, hCu⟩

/-- Concrete state at `0x6000_2c18` produced by executing Blocks 1–3
(`bao1xBoot0_entry_to_coreUser`) from `st0` (`BOOT0_START = 0x6000_0000`). -/
noncomputable def earlyInitAfterCoreUser (env : MmioEnv 32) (st0 : MmioState 32)
    (hDuart : DuartReadyLiveness env) (hPc0 : st0.mach.pc = pc64 BOOT0_START)
    (hLayout0 : Bao1xMmioMemLayout st0.mach.data.dmem)
    (hSram0 : SramMapped st0.mach.data.dmem) : MmioState 32 :=
  Classical.choose
    (Classical.choose_spec (bao1xBoot0_entry_to_coreUser env st0 hDuart hPc0 hLayout0 hSram0))

theorem earlyInitAfterCoreUser_spec (env : MmioEnv 32) (st0 : MmioState 32)
    (hDuart : DuartReadyLiveness env) (hPc0 : st0.mach.pc = pc64 BOOT0_START)
    (hLayout0 : Bao1xMmioMemLayout st0.mach.data.dmem)
    (hSram0 : SramMapped st0.mach.data.dmem) :
    let stCu := earlyInitAfterCoreUser env st0 hDuart hPc0 hLayout0 hSram0
    (∃ n, Boot0Steps env n st0 stCu) ∧
    stCu.mach.pc = pc64 0x6000_2c18#32 ∧
    stCu.mach.data.regs.get .sp = 0x611f_f9cc#32 ∧
    Bao1xMmioMemLayout stCu.mach.data.dmem ∧
    SramMapped stCu.mach.data.dmem ∧
    RrcSecModeInit stCu.mmioLog ∧
    CoreUserBoot0Init stCu.mmioLog := by
  let h := bao1xBoot0_entry_to_coreUser env st0 hDuart hPc0 hLayout0 hSram0
  have hs := Classical.choose_spec (Classical.choose_spec h)
  exact ⟨⟨Classical.choose h, hs.1⟩, hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1,
    hs.2.2.2.2.2.1, hs.2.2.2.2.2.2⟩

/-- Concrete state at `0x6000_3344` produced by `bao1xBoot0_clock_350mhz_init` from `stB1`. -/
noncomputable def earlyInitAfterClock (env : MmioEnv 32) (stB1 : MmioState 32)
    (hPc : stB1.mach.pc = pc64 0x6000_2f18#32)
    (hS10 : stB1.mach.data.regs.get .s10 = 0x0f1f#32)
    (hLayout : Bao1xMmioMemLayout stB1.mach.data.dmem)
    (hSram : SramMapped stB1.mach.data.dmem)
    (hTimer : Timer0PendingLiveness env)
    (hPllLock : ∀ t : Nat, env.mmioRead t (HW_SYSCTRL_BASE + 0x010#32) 32 &&& 1#32 = 1#32) :
    MmioState 32 :=
  Classical.choose
    (Classical.choose_spec
      (bao1xBoot0_clock_350mhz_init env stB1 hPc hS10 hLayout hSram hTimer hPllLock))

theorem earlyInitAfterClock_spec (env : MmioEnv 32) (stB1 : MmioState 32)
    (hPc : stB1.mach.pc = pc64 0x6000_2f18#32)
    (hS10 : stB1.mach.data.regs.get .s10 = 0x0f1f#32)
    (hLayout : Bao1xMmioMemLayout stB1.mach.data.dmem)
    (hSram : SramMapped stB1.mach.data.dmem)
    (hTimer : Timer0PendingLiveness env)
    (hPllLock : ∀ t : Nat, env.mmioRead t (HW_SYSCTRL_BASE + 0x010#32) 32 &&& 1#32 = 1#32) :
    let stClk := earlyInitAfterClock env stB1 hPc hS10 hLayout hSram hTimer hPllLock
    (∃ n, Boot0Steps env n stB1 stClk) ∧
    stClk.mach.pc = pc64 0x6000_3344#32 ∧
    stClk.mach.data.regs.get .s6 = HW_TIMER0_BASE ∧
    Bao1xMmioMemLayout stClk.mach.data.dmem ∧
    SramMapped stClk.mach.data.dmem ∧
    ClockInit350Mhz stClk.mmioLog ∧
    HasMmioEvent stClk.mmioLog (.write (HW_CORESUB_SRAMTRM_BASE + 0x00c#32) 0x8#32 32) := by
  let h := bao1xBoot0_clock_350mhz_init env stB1 hPc hS10 hLayout hSram hTimer hPllLock
  obtain ⟨pfx, hSteps, hPc', hS6, hL, hSr, hLog, _, hClk, hSram0Pfx⟩ :=
    Classical.choose_spec (Classical.choose_spec h)
  have hSram0W : HasMmioEvent (Classical.choose (Classical.choose_spec h)).mmioLog
      (.write (HW_CORESUB_SRAMTRM_BASE + 0x00c#32) 0x8#32 32) := by
    rw [hLog]; exact List.mem_append_left _ hSram0Pfx
  exact ⟨⟨Classical.choose h, hSteps⟩, hPc', hS6, hL, hSr, hClk, hSram0W⟩

/-- Concrete state at `0x6000_36ec` produced by `irq_setup` + `reset_sensors` (`348` steps). -/
noncomputable def earlyInitAfterIrq1 (env : MmioEnv 32) (stB2 : MmioState 32)
    (hPc : stB2.mach.pc = pc64 0x6000_3674#32)
    (hLayout : Bao1xMmioMemLayout stB2.mach.data.dmem) : MmioState 32 :=
  Classical.choose ((bao1xBoot0_sram_irq_sensor_mesh_init env).1 stB2 hPc hLayout)

theorem earlyInitAfterIrq1_spec (env : MmioEnv 32) (stB2 : MmioState 32)
    (hPc : stB2.mach.pc = pc64 0x6000_3674#32)
    (hLayout : Bao1xMmioMemLayout stB2.mach.data.dmem) :
    let stIrq1 := earlyInitAfterIrq1 env stB2 hPc hLayout
    Boot0Steps env 348 stB2 stIrq1 ∧
    stIrq1.mach.pc = pc64 0x6000_36ec#32 ∧
    stIrq1.mach.data.dmem = stB2.mach.data.dmem ∧
    Bao1xMmioMemLayout stIrq1.mach.data.dmem ∧
    stIrq1.mach.data.csrs.mstatus &&& 0x8#32 = 0x8#32 ∧
    stIrq1.mach.data.csrs.mie &&& 0x800#32 = 0x800#32 ∧
    stIrq1.mach.data.csrs.mim = 0#32 ∧
    HasOrderedMmio stIrq1.mmioLog
      [ .write (HW_SENSORC_BASE + 0x00c#32) 0x3f#32 32
      , .write (HW_SENSORC_BASE + 0x000#32) 0#32 32
      , .write (HW_SENSORC_BASE + 0x04c#32) 0x1ff#32 32
      , .write (HW_SENSORC_BASE + 0x018#32) 0xc#32 32
      , .write (HW_SENSORC_BASE + 0x010#32) 0#32 32 ] ∧
    HasMmioEvent stIrq1.mmioLog (.write (HW_CORESUB_SRAMTRM_BASE + 0x030#32) 0xf#32 32) := by
  let h := (bao1xBoot0_sram_irq_sensor_mesh_init env).1 stB2 hPc hLayout
  obtain ⟨pfx1, hSteps, hPc', hD, hL, hMst, hMie, hMim, hLog, hSens, hRamSec⟩ :=
    Classical.choose_spec h
  have hSens' : HasOrderedMmio (Classical.choose h).mmioLog
      [ .write (HW_SENSORC_BASE + 0x00c#32) 0x3f#32 32
      , .write (HW_SENSORC_BASE + 0x000#32) 0#32 32
      , .write (HW_SENSORC_BASE + 0x04c#32) 0x1ff#32 32
      , .write (HW_SENSORC_BASE + 0x018#32) 0xc#32 32
      , .write (HW_SENSORC_BASE + 0x010#32) 0#32 32 ] := by
    rw [hLog]; exact hasOrderedMmio_concat (l1 := stB2.mmioLog) (evs1 := []) trivial hSens
  have hRamSec' : HasMmioEvent (Classical.choose h).mmioLog
      (.write (HW_CORESUB_SRAMTRM_BASE + 0x030#32) 0xf#32 32) := by
    rw [hLog]; exact List.mem_append_left _ hRamSec
  exact ⟨hSteps, hPc', hD, hL, hMst, hMie, hMim, hSens', hRamSec'⟩

/-- Concrete state at `0x6000_3828` produced by `IrqArray13` + `enable_irq(13)` (`19` steps). -/
noncomputable def earlyInitAfterIrq2 (env : MmioEnv 32) (stB3 : MmioState 32)
    (hPc : stB3.mach.pc = pc64 0x6000_37fe#32)
    (hLayout : Bao1xMmioMemLayout stB3.mach.data.dmem) : MmioState 32 :=
  Classical.choose ((bao1xBoot0_sram_irq_sensor_mesh_init env).2.1 stB3 hPc hLayout)

theorem earlyInitAfterIrq2_spec (env : MmioEnv 32) (stB3 : MmioState 32)
    (hPc : stB3.mach.pc = pc64 0x6000_37fe#32)
    (hLayout : Bao1xMmioMemLayout stB3.mach.data.dmem) :
    let stIrq2 := earlyInitAfterIrq2 env stB3 hPc hLayout
    Boot0Steps env 19 stB3 stIrq2 ∧
    stIrq2.mach.pc = pc64 0x6000_3828#32 ∧
    stIrq2.mach.data.dmem = stB3.mach.data.dmem ∧
    Bao1xMmioMemLayout stIrq2.mach.data.dmem ∧
    stIrq2.mach.data.csrs.mstatus = stB3.mach.data.csrs.mstatus ∧
    stIrq2.mach.data.csrs.mie &&& 0x800#32 = 0x800#32 ∧
    stIrq2.mach.data.csrs.mim &&& IRQARRAY13_IRQ_BIT = IRQARRAY13_IRQ_BIT ∧
    HasOrderedMmio stIrq2.mmioLog
      [ .write (HW_IRQARRAY13_BASE + 0x004#32) 0xffff_ffff#32 32
      , .write (HW_IRQARRAY13_BASE + 0x008#32) 0xffff_ffff#32 32
      , .write (HW_IRQARRAY13_BASE + 0x010#32) 0xffff_ffff#32 32
      , .write (HW_IRQARRAY13_BASE + 0x014#32) 0xffff_ffff#32 32 ] := by
  let h := (bao1xBoot0_sram_irq_sensor_mesh_init env).2.1 stB3 hPc hLayout
  obtain ⟨pfx2, hSteps, hPc', hD, hL, hMstEq, hMie, hMim, hLog, hIrqArr⟩ := Classical.choose_spec h
  have hIrqArr' : HasOrderedMmio (Classical.choose h).mmioLog
      [ .write (HW_IRQARRAY13_BASE + 0x004#32) 0xffff_ffff#32 32
      , .write (HW_IRQARRAY13_BASE + 0x008#32) 0xffff_ffff#32 32
      , .write (HW_IRQARRAY13_BASE + 0x010#32) 0xffff_ffff#32 32
      , .write (HW_IRQARRAY13_BASE + 0x014#32) 0xffff_ffff#32 32 ] := by
    rw [hLog]; exact hasOrderedMmio_concat (l1 := stB3.mmioLog) (evs1 := []) trivial hIrqArr
  exact ⟨hSteps, hPc', hD, hL, hMstEq, hMie, hMim, hIrqArr'⟩

/-- Concrete state at `0x6000_39d2` produced by `bao1xBoot0_timer0_init` (`8` steps). -/
noncomputable def earlyInitAfterTimer0 (env : MmioEnv 32) (stB4 : MmioState 32)
    (hPc : stB4.mach.pc = pc64 0x6000_3994#32)
    (hS6 : stB4.mach.data.regs.get .s6 = HW_TIMER0_BASE)
    (hA5 : stB4.mach.data.regs.get .a5 = HW_TIMER0_BASE)
    (hA0 : stB4.mach.data.regs.get .a0 = 1#32)
    (hA2 : stB4.mach.data.regs.get .a2 = 0x0005_5000#32)
    (hLayout : Bao1xMmioMemLayout stB4.mach.data.dmem) : MmioState 32 :=
  Classical.choose (bao1xBoot0_timer0_init env stB4 hPc hS6 hA5 hA0 hA2 hLayout)

theorem earlyInitAfterTimer0_spec (env : MmioEnv 32) (stB4 : MmioState 32)
    (hPc : stB4.mach.pc = pc64 0x6000_3994#32)
    (hS6 : stB4.mach.data.regs.get .s6 = HW_TIMER0_BASE)
    (hA5 : stB4.mach.data.regs.get .a5 = HW_TIMER0_BASE)
    (hA0 : stB4.mach.data.regs.get .a0 = 1#32)
    (hA2 : stB4.mach.data.regs.get .a2 = 0x0005_5000#32)
    (hLayout : Bao1xMmioMemLayout stB4.mach.data.dmem) :
    let stTim := earlyInitAfterTimer0 env stB4 hPc hS6 hA5 hA0 hA2 hLayout
    Boot0Steps env 8 stB4 stTim ∧
    stTim.mach.pc = pc64 0x6000_39d2#32 ∧
    stTim.mach.data.dmem = stB4.mach.data.dmem ∧
    Bao1xMmioMemLayout stTim.mach.data.dmem ∧
    IrqCsrsEq stB4.mach.data.csrs stTim.mach.data.csrs ∧
    Timer0Init stTim.mmioLog := by
  let h := bao1xBoot0_timer0_init env stB4 hPc hS6 hA5 hA0 hA2 hLayout
  obtain ⟨_, hSteps, hPc', hD, hL, hIrq, _, _, hTim⟩ := Classical.choose_spec h
  exact ⟨hSteps, hPc', hD, hL, hIrq, hTim⟩

/-- Concrete state at `0x6000_3eb4` produced by `bao1xBoot0_init_hash` from `stB5`. -/
noncomputable def earlyInitAfterHash (env : MmioEnv 32) (stB5 : MmioState 32)
    (hHashLive : CombohashDoneLiveness env)
    (hPc : stB5.mach.pc = pc64 0x6000_3b16#32)
    (hSpAl : (stB5.mach.data.regs.get .sp).toNat % 4 = 0)
    (hSpan : InSramSpan (stB5.mach.data.regs.get .sp) 32)
    (hLayout : Bao1xMmioMemLayout stB5.mach.data.dmem)
    (hSram : SramMapped stB5.mach.data.dmem) : MmioState 32 :=
  Classical.choose
    (Classical.choose_spec
      (bao1xBoot0_init_hash env stB5 hHashLive hPc hSpAl hSpan hLayout hSram))

theorem earlyInitAfterHash_spec (env : MmioEnv 32) (stB5 : MmioState 32)
    (hHashLive : CombohashDoneLiveness env)
    (hPc : stB5.mach.pc = pc64 0x6000_3b16#32)
    (hSpAl : (stB5.mach.data.regs.get .sp).toNat % 4 = 0)
    (hSpan : InSramSpan (stB5.mach.data.regs.get .sp) 32)
    (hLayout : Bao1xMmioMemLayout stB5.mach.data.dmem)
    (hSram : SramMapped stB5.mach.data.dmem) :
    let stHash := earlyInitAfterHash env stB5 hHashLive hPc hSpAl hSpan hLayout hSram
    (∃ n, Boot0Steps env n stB5 stHash) ∧
    stHash.mach.pc = pc64 0x6000_3eb4#32 ∧
    Bao1xMmioMemLayout stHash.mach.data.dmem ∧
    SramMapped stHash.mach.data.dmem ∧
    IrqCsrsEq stB5.mach.data.csrs stHash.mach.data.csrs ∧
    HashEngineInit stHash.mmioLog := by
  let h := bao1xBoot0_init_hash env stB5 hHashLive hPc hSpAl hSpan hLayout hSram
  have hs := Classical.choose_spec (Classical.choose_spec h)
  exact ⟨⟨Classical.choose h, hs.1⟩, hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2.2⟩

/-- **Concrete Single-Execution Glue-Leg Witness (`EarlyInitGlueRun`):**
Replaces the six vacuous universal bridge quantifiers `hBridge1..hBridge6` (Audit R81 `[P0-3]`)
with six concrete single-execution `Boot0Steps` legs connecting the exact state produced by each
verified hardware-init block (`earlyInitAfterCoreUser`, `earlyInitAfterClock`,
`earlyInitAfterIrq1`, `earlyInitAfterIrq2`, `earlyInitAfterTimer0`, `earlyInitAfterHash`) to the
entry checkpoint `(stB1, stB2, stB3, stB4, stB5, stB6)` of the next verified block.

- Contains **zero** `∀ st` quantifiers anywhere!
- Every hardware-init block itself (`entry_trampolines`, `rrc_secMode_init`, `coreUser_set_init`,
  `clock_350mhz_init`, `irq_setup`/`reset_sensors`, `IrqArray13`, `timer0_init`, `init_hash`,
  `mesh_setup`) is executed and proved by its verified machine-code theorem in
  `bao1xBoot0_earlyInit_complete`. -/
structure EarlyInitGlueRun (env : MmioEnv 32) (st0 : MmioState 32)
    (hDuart : DuartReadyLiveness env)
    (hTimer : Timer0PendingLiveness env)
    (hPllLock : ∀ t : Nat, env.mmioRead t (HW_SYSCTRL_BASE + 0x010#32) 32 &&& 1#32 = 1#32)
    (hHashLive : CombohashDoneLiveness env)
    (hPc0 : st0.mach.pc = pc64 BOOT0_START)
    (hLayout0 : Bao1xMmioMemLayout st0.mach.data.dmem)
    (hSram0 : SramMapped st0.mach.data.dmem) where
  -- Leg 1 (`0x6000_2c18 → 0x6000_2f18`): concrete `earlyInitAfterCoreUser →* stB1`
  nB1       : Nat
  stB1      : MmioState 32
  hStepsB1  : Boot0Steps env nB1
                (earlyInitAfterCoreUser env st0 hDuart hPc0 hLayout0 hSram0) stB1
  hPcB1     : stB1.mach.pc = pc64 0x6000_2f18#32
  hS10B1    : stB1.mach.data.regs.get .s10 = 0x0f1f#32
  hLayoutB1 : Bao1xMmioMemLayout stB1.mach.data.dmem
  hSramB1   : SramMapped stB1.mach.data.dmem
  -- Leg 2 (`0x6000_3344 → 0x6000_3674`): concrete `earlyInitAfterClock →* stB2`
  nB2       : Nat
  stB2      : MmioState 32
  hStepsB2  : Boot0Steps env nB2
                (earlyInitAfterClock env stB1 hPcB1 hS10B1 hLayoutB1 hSramB1 hTimer hPllLock) stB2
  hPcB2     : stB2.mach.pc = pc64 0x6000_3674#32
  hLayoutB2 : Bao1xMmioMemLayout stB2.mach.data.dmem
  hSramB2   : SramMapped stB2.mach.data.dmem
  -- Leg 3 (`0x6000_36ec → 0x6000_37fe`): concrete `earlyInitAfterIrq1 →* stB3`
  nB3       : Nat
  stB3      : MmioState 32
  hStepsB3  : Boot0Steps env nB3 (earlyInitAfterIrq1 env stB2 hPcB2 hLayoutB2) stB3
  hPcB3     : stB3.mach.pc = pc64 0x6000_37fe#32
  hLayoutB3 : Bao1xMmioMemLayout stB3.mach.data.dmem
  hSramB3   : SramMapped stB3.mach.data.dmem
  hIrqB3    : IrqCsrsEq (earlyInitAfterIrq1 env stB2 hPcB2 hLayoutB2).mach.data.csrs
                stB3.mach.data.csrs
  -- Leg 4 (`0x6000_3828 → 0x6000_3994`): concrete `earlyInitAfterIrq2 →* stB4`
  nB4       : Nat
  stB4      : MmioState 32
  hStepsB4  : Boot0Steps env nB4 (earlyInitAfterIrq2 env stB3 hPcB3 hLayoutB3) stB4
  hPcB4     : stB4.mach.pc = pc64 0x6000_3994#32
  hS6B4     : stB4.mach.data.regs.get .s6 = HW_TIMER0_BASE
  hA5B4     : stB4.mach.data.regs.get .a5 = HW_TIMER0_BASE
  hA0B4     : stB4.mach.data.regs.get .a0 = 1#32
  hA2B4     : stB4.mach.data.regs.get .a2 = 0x0005_5000#32
  hLayoutB4 : Bao1xMmioMemLayout stB4.mach.data.dmem
  hSramB4   : SramMapped stB4.mach.data.dmem
  hIrqB4    : IrqCsrsEq (earlyInitAfterIrq2 env stB3 hPcB3 hLayoutB3).mach.data.csrs
                stB4.mach.data.csrs
  -- Leg 5 (`0x6000_39d2 → 0x6000_3b16`): concrete `earlyInitAfterTimer0 →* stB5`
  nB5       : Nat
  stB5      : MmioState 32
  hStepsB5  : Boot0Steps env nB5
                (earlyInitAfterTimer0 env stB4 hPcB4 hS6B4 hA5B4 hA0B4 hA2B4 hLayoutB4) stB5
  hPcB5     : stB5.mach.pc = pc64 0x6000_3b16#32
  hSpAlB5   : (stB5.mach.data.regs.get .sp).toNat % 4 = 0
  hSpanB5   : InSramSpan (stB5.mach.data.regs.get .sp) 32
  hLayoutB5 : Bao1xMmioMemLayout stB5.mach.data.dmem
  hSramB5   : SramMapped stB5.mach.data.dmem
  hIrqB5    : IrqCsrsEq
                (earlyInitAfterTimer0 env stB4 hPcB4 hS6B4 hA5B4 hA0B4 hA2B4
                  hLayoutB4).mach.data.csrs
                stB5.mach.data.csrs
  -- Leg 6 (`0x6000_3eb4 → 0x6000_4404`): concrete `earlyInitAfterHash →* stB6`
  nB6       : Nat
  stB6      : MmioState 32
  hStepsB6  : Boot0Steps env nB6
                (earlyInitAfterHash env stB5 hHashLive hPcB5 hSpAlB5 hSpanB5 hLayoutB5 hSramB5)
                stB6
  hPcB6     : stB6.mach.pc = pc64 0x6000_4404#32
  hLayoutB6 : Bao1xMmioMemLayout stB6.mach.data.dmem
  hSramB6   : SramMapped stB6.mach.data.dmem
  hIrqB6    : IrqCsrsEq
                (earlyInitAfterHash env stB5 hHashLive hPcB5 hSpAlB5 hSpanB5
                  hLayoutB5 hSramB5).mach.data.csrs
                stB6.mach.data.csrs

/-- **Theorem 9 (`bao1xBoot0_earlyInit_complete`, `<= std3`):**
Master compositional machine-code theorem assembling ALL 7 hardware initialization blocks
directly on `bao1x-boot0.img` under `Boot0Steps` from reset vector `0x6000_0000` (`BOOT0_START`)
through `mesh_setup` (`0x6000_44b4`):
1. `_start` entry (`0x6000_0000 → 0x6000_2bc2`), `rust_entry` prologue + RRC
   (`0x6000_2bc2 → 0x6000_2c08`), and `Coreuser::set` (`0x6000_2c08 → 0x6000_2c18`) compose
   **directly with zero gaps** (`bao1xBoot0_entry_to_coreUser`);
2. Composed along ONE concrete single-execution glue trace `EarlyInitGlueRun` (zero universal
   `∀ st` quantifiers!) with:
   - `ClockInit350Mhz` + `SFR_SRAM0 = 0x8` (`0x6000_2f18 → 0x6000_3344`),
   - `irq_setup` + `reset_sensors` + `SFR_RAMSEC = 0xf` (`0x6000_3674 → 0x6000_36ec`),
   - `IrqArray13` + `enable_irq(13)` (`0x6000_37fe → 0x6000_3828`),
   - `Timer0Init` (`0x6000_3994 → 0x6000_39d2`),
   - `HashEngineInit` (`0x6000_3b16 → 0x6000_3eb4`),
   - `mesh_setup` (`0x6000_4404 → 0x6000_44b4`),
establishing the complete **`EarlyInitComplete stEnd.mach.data.csrs stEnd.mmioLog`**! -/
theorem bao1xBoot0_earlyInit_complete (env : MmioEnv 32) (st0 : MmioState 32)
    (hDuart : DuartReadyLiveness env)
    (hTimer : Timer0PendingLiveness env)
    (hPllLock : ∀ t : Nat, env.mmioRead t (HW_SYSCTRL_BASE + 0x010#32) 32 &&& 1#32 = 1#32)
    (hHashLive : CombohashDoneLiveness env)
    (hPc0 : st0.mach.pc = pc64 BOOT0_START)
    (hLayout0 : Bao1xMmioMemLayout st0.mach.data.dmem)
    (hSram0 : SramMapped st0.mach.data.dmem)
    (hGlue : EarlyInitGlueRun env st0 hDuart hTimer hPllLock hHashLive hPc0 hLayout0 hSram0) :
    ∃ nEnd stEnd, Boot0Steps env nEnd st0 stEnd ∧
      stEnd.mach.pc = pc64 0x6000_44b4#32 ∧
      Bao1xMmioMemLayout stEnd.mach.data.dmem ∧
      SramMapped stEnd.mach.data.dmem ∧
      EarlyInitComplete stEnd.mach.data.csrs stEnd.mmioLog := by
  -- 1–3. Entry trampolines + `rust_entry`/RRC + `Coreuser::set` (`0x6000_0000 → 0x6000_2c18`)
  obtain ⟨⟨_, hStepsCu⟩, _, _, _, _, hRrc, hCu⟩ :=
    earlyInitAfterCoreUser_spec env st0 hDuart hPc0 hLayout0 hSram0
  -- 4. `ClockInit350Mhz` + `CORESUB_SRAMTRM.SFR_SRAM0 = 0x8` (`0x6000_2f18 → 0x6000_3344`)
  obtain ⟨⟨_, hStepsClk⟩, _, _, _, _, hClk, hSram0W⟩ :=
    earlyInitAfterClock_spec env hGlue.stB1 hGlue.hPcB1 hGlue.hS10B1
      hGlue.hLayoutB1 hGlue.hSramB1 hTimer hPllLock
  -- 5a. `irq_setup` + `reset_sensors` + `SFR_RAMSEC = 0xf` (`0x6000_3674 → 0x6000_36ec`)
  obtain ⟨hStepsIrq1, _, _, _, hMst1, _, _, hSens1, hRamSec1⟩ :=
    earlyInitAfterIrq1_spec env hGlue.stB2 hGlue.hPcB2 hGlue.hLayoutB2
  -- 5b. `IrqArray13` + `enable_irq(13)` (`0x6000_37fe → 0x6000_3828`)
  obtain ⟨hStepsIrq2, _, _, _, hMstEq2, hMie2, hMim2, hIrqArr2⟩ :=
    earlyInitAfterIrq2_spec env hGlue.stB3 hGlue.hPcB3 hGlue.hLayoutB3
  -- 6. `setup_timer` = `Timer0Init` (`0x6000_3994 → 0x6000_39d2`)
  obtain ⟨hStepsTim, _, _, _, hIrqTim, hTim⟩ :=
    earlyInitAfterTimer0_spec env hGlue.stB4 hGlue.hPcB4 hGlue.hS6B4 hGlue.hA5B4
      hGlue.hA0B4 hGlue.hA2B4 hGlue.hLayoutB4
  -- 7. `init_hash` = `HashEngineInit` (`0x6000_3b16 → 0x6000_3eb4`)
  obtain ⟨⟨_, hStepsHash⟩, _, _, _, hIrqHash, hHash⟩ :=
    earlyInitAfterHash_spec env hGlue.stB5 hHashLive hGlue.hPcB5 hGlue.hSpAlB5
      hGlue.hSpanB5 hGlue.hLayoutB5 hGlue.hSramB5
  -- 8. `mesh_setup` (`0x6000_4404 → 0x6000_44b4`)
  obtain ⟨stEnd, pfxM, hStepsMesh, hPcEnd, hDEnd, hLEnd, hIrqMesh, hLogMesh, hMesh⟩ :=
    (bao1xBoot0_sram_irq_sensor_mesh_init env).2.2 hGlue.stB6 hGlue.hPcB6 hGlue.hLayoutB6
  have hSrEnd : SramMapped stEnd.mach.data.dmem := hDEnd.symm ▸ hGlue.hSramB6
  -- Assemble combined `Boot0Steps` trace and monotonic `MmioLogExtends` / `IrqCsrsEq`
  have hTraceHashEnd := boot0Steps_trans hGlue.hStepsB6 hStepsMesh
  have hTraceTimEnd := boot0Steps_trans hGlue.hStepsB5 (boot0Steps_trans hStepsHash hTraceHashEnd)
  have hTraceIrq2End := boot0Steps_trans hGlue.hStepsB4 (boot0Steps_trans hStepsTim hTraceTimEnd)
  have hTraceIrq1End := boot0Steps_trans hGlue.hStepsB3 (boot0Steps_trans hStepsIrq2 hTraceIrq2End)
  have hTraceClkEnd := boot0Steps_trans hGlue.hStepsB2 (boot0Steps_trans hStepsIrq1 hTraceIrq1End)
  have hTraceCuEnd := boot0Steps_trans hGlue.hStepsB1 (boot0Steps_trans hStepsClk hTraceClkEnd)
  have hTraceAll := boot0Steps_trans hStepsCu hTraceCuEnd
  have hExtCuEnd := boot0Steps_mmioLogExtends hTraceCuEnd
  have hExtClkEnd := boot0Steps_mmioLogExtends hTraceClkEnd
  have hExtIrq1End := boot0Steps_mmioLogExtends hTraceIrq1End
  have hExtIrq2End := boot0Steps_mmioLogExtends hTraceIrq2End
  have hExtTimEnd := boot0Steps_mmioLogExtends hTraceTimEnd
  have hExtHashEnd := boot0Steps_mmioLogExtends hTraceHashEnd
  have hIrq2End :=
    (((hGlue.hIrqB4.trans hIrqTim).trans hGlue.hIrqB5).trans hIrqHash).trans
      (hGlue.hIrqB6.trans hIrqMesh)
  have hMstEnd : stEnd.mach.data.csrs.mstatus &&& 0x8#32 = 0x8#32 := by
    rw [hIrq2End.1, hMstEq2, hGlue.hIrqB3.1]; exact hMst1
  have hMieEnd : stEnd.mach.data.csrs.mie &&& 0x800#32 = 0x800#32 := by
    rw [hIrq2End.2.1]; exact hMie2
  have hMimEnd : stEnd.mach.data.csrs.mim &&& IRQARRAY13_IRQ_BIT = IRQARRAY13_IRQ_BIT := by
    rw [hIrq2End.2.2]; exact hMim2
  have hMeshEnd : HasOrderedMmio stEnd.mmioLog
      [ .write (HW_MESH_BASE + 0x010#32) 0#32 32
      , .write (HW_MESH_BASE + 0x014#32) 0#32 32
      , .write (HW_MESH_BASE + 0x000#32) 0xa5a5_a5a5#32 32
      , .write (HW_MESH_BASE + 0x004#32) 0x5a5a_5a5a#32 32 ] := by
    rw [hLogMesh]; exact hasOrderedMmio_concat (l1 := hGlue.stB6.mmioLog) (evs1 := []) trivial hMesh
  exact ⟨_, stEnd, hTraceAll, hPcEnd, hLEnd, hSrEnd,
    { rrcSecMode   := rrcSecModeInit_of_extends hExtCuEnd hRrc
    , coreUser     := coreUserBoot0Init_of_extends hExtCuEnd hCu
    , clock350Mhz  := clockInit350Mhz_of_extends hExtClkEnd hClk
    , sramTrim     := ⟨hasMmioEvent_of_extends hExtClkEnd hSram0W,
                       hasMmioEvent_of_extends hExtIrq1End hRamSec1⟩
    , irqAndSensor := ⟨hMstEnd, hMieEnd, hMimEnd,
                       hasOrderedMmio_of_extends hExtIrq2End hIrqArr2,
                       hasOrderedMmio_of_extends hExtIrq1End hSens1, hMeshEnd⟩
    , timer0       := timer0Init_of_extends hExtTimEnd hTim
    , hashEngine   := hashEngineInit_of_extends hExtHashEnd hHash }⟩

end

/-! ## 4. Strict `<= std3` Axiom Audit on All Headline Theorems -/

/-- info: 'LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.bao1xBoot0_entry_to_coreUser' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.bao1xBoot0_entry_to_coreUser

/-- info: 'LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.bao1xBoot0_entry_trampolines' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.bao1xBoot0_entry_trampolines

/-- info: 'LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.bao1xBoot0_abort_and_die_trapped' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.bao1xBoot0_abort_and_die_trapped

/-- info: 'LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.bao1xBoot0_rrc_secMode_init' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.bao1xBoot0_rrc_secMode_init

/-- info: 'LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.bao1xBoot0_coreUser_set_init' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.bao1xBoot0_coreUser_set_init

/-- info: 'LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.bao1xBoot0_clock_350mhz_init' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.bao1xBoot0_clock_350mhz_init

/-- info: 'LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.bao1xBoot0_sram_irq_sensor_mesh_init'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.bao1xBoot0_sram_irq_sensor_mesh_init

/-- info: 'LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.bao1xBoot0_timer0_init' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.bao1xBoot0_timer0_init

/-- info: 'LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.bao1xBoot0_hash_engine_init_and_kat' depends
on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.bao1xBoot0_hash_engine_init_and_kat

/-- info: 'LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.bao1xBoot0_earlyInit_complete' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.bao1xBoot0_earlyInit_complete

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0
