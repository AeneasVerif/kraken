/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0EarlyInitKit

/-!
# 350 MHz Clock & PLL Initialization Proof (`ClockInit350Mhz`) on `bao1x-boot0.img`
(`LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0ClockInitProof`)

Strictly `<= std3`, zero-`sorry` machine-code verification of Theorem 5
(`bao1xBoot0_clock_350mhz_init`): conservative clocks, `StaticsInRom` clear,
`init_clock_asic_350mhz`, and `check_pll` (`37` ordered M0 writes + read check).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0

open Kraken.RISCV

@[expose] public section

/-! ## 5. Theorem 5: Conservative Clocks, `StaticsInRom`, 350 MHz PLL, & `check_pll`
(`ClockInit350Mhz`) -/

/-- External hardware liveness for `timer0` `EV_PENDING_ZERO` (`HW_TIMER0_BASE + 0x18`, bit 0
eventually `1`).
In each poll iteration (`lw a1, 24(s6); c.andi a1, 1; c.beqz a1, poll`), `tick` advances by `3`. -/
def Timer0PendingLiveness (env : MmioEnv 32) : Prop :=
  ∀ t : Nat, ∃ k : Nat, env.mmioRead (t + 3 * k) (HW_TIMER0_BASE + 0x18#32) 32 &&& 1#32 = 1#32

private def clk5A_emitted : List (MmioEvent 32) :=
  [ .write (HW_SYSCTRL_BASE + 0x014#32) 0x7f7f#32 32
  , .write (HW_SYSCTRL_BASE + 0x018#32) 0x7f7f#32 32
  , .write (HW_SYSCTRL_BASE + 0x01c#32) 0x3f7f#32 32
  , .write (HW_SYSCTRL_BASE + 0x020#32) 0x1f3f#32 32
  , .write (HW_SYSCTRL_BASE + 0x024#32) 0x0f1f#32 32
  , .write (HW_SYSCTRL_BASE + 0x060#32) 0x00ff#32 32
  , .write (HW_SYSCTRL_BASE + 0x064#32) 0x00ff#32 32
  , .write (HW_SYSCTRL_BASE + 0x068#32) 0x00ff#32 32
  , .write (HW_SYSCTRL_BASE + 0x06c#32) 0x00ff#32 32
  , .write (HW_SYSCTRL_BASE + 0x02c#32) 0x0032#32 32
  , .write (HW_DUART_BASE + 0x04#32) 0#32 32
  , .write (HW_DUART_BASE + 0x0c#32) 34#32 32
  , .write (HW_DUART_BASE + 0x04#32) 1#32 32
  , .write (HW_CORESUB_SRAMTRM_BASE + 0x00c#32) 0x8#32 32 ]

private def clk5A_spec : List (MmioEvent 32) := clk5A_emitted.take 10

private theorem clk5A_exec :
    (symExecSteps 29 { pc := 0x6000_2f18#32, regs := SymRegs.empty.set .s10 (some 0x0f1f#32) }).map
      (fun s => (s.pc, s.regs.get .a0, s.regs.get .a4, s.regs.get .t0, s.regs.get .t1,
                 s.regs.get .a7, s.regs.get .s10, s.regs.get .a6, s.emitted)) =
      some (0x6000_2f80#32, some 0x6000_0000#32, some 1#32, some 0x3f7f#32, some HW_SYSCTRL_BASE,
            some 0x1f3f#32, some 0x0f1f#32, some HW_DUART_BASE, clk5A_emitted) := by
  rfl

private theorem statics_pre1_exec :
    (symExecSteps 1 { pc := 0x6000_2f80#32, regs :=
      SymRegs.empty.set .a0 (some 0x6000_0000#32) }).map
      (fun s => (s.pc, s.regs.get .a5, s.emitted)) =
      some (0x6000_2f84#32, some 1#32, []) := by
  rfl

private theorem statics_pre2_exec :
    (symExecSteps 3 { pc := 0x6000_2f8c#32, regs :=
      SymRegs.empty.set .a0 (some 0x6000_0000#32) }).map
      (fun s => (s.pc, s.regs.get .a4, s.regs.get .s1, s.emitted)) =
      some (0x6000_2f96#32, some 0x1400#32, some SRAM_BASE, []) := by
  rfl

private theorem statics_pre3_exec :
    (symExecSteps 3 { pc := 0x6000_2f98#32,
                      regs :=
                        (SymRegs.empty.set .a4 (some 0x1400#32)).set .s1 (some SRAM_BASE) }).map
      (fun s => (s.pc, s.regs.get .a4, s.regs.get .a5, s.emitted)) =
      some (0x6000_2fa0#32, some 0x6100_0000#32, some 0x6100_5000#32, []) := by
  rfl

private theorem statics_post_exec :
    (symExecSteps 2 { pc := 0x6000_2faa#32, regs :=
      SymRegs.empty.set .a0 (some 0x6000_0000#32) }).map
      (fun s => (s.pc, s.regs.get .a0, s.regs.get .a4, s.emitted)) =
      some (0x6000_2fb2#32, some 0#32, some 41#32, []) := by
  rfl

private theorem statics_branches_dec :
    boot0FetchDecode 0x6000_2f84#32 = some (4, ⟨.BEQ .a5 .a4 (.int64 8)⟩) ∧
    boot0FetchDecode 0x6000_2f96#32 = some (2, ⟨.BEQ .a4 .x0 (.int64 20)⟩) ∧
    boot0FetchDecode 0x6000_2fa0#32 = some (4, ⟨.SW .x0 { base := .a4, offset := .int64 0 }⟩) ∧
    boot0FetchDecode 0x6000_2fa4#32 = some (2, ⟨.ADDI .a4 .a4 (.int64 4)⟩) ∧
    boot0FetchDecode 0x6000_2fa6#32 = some (4, ⟨.BNE .a4 .a5 (.int64 (-6))⟩) ∧
    boot0FetchDecode 0x6000_2fb2#32 = some (4, ⟨.BLTU .a0 .a4 (.int64 8)⟩) ∧
    boot0FetchDecode 0x6000_2fba#32 = some (2, ⟨.BEQ .a0 .x0 (.int64 74)⟩) := by
  decide

private theorem statics_sram_zero_loop (env : MmioEnv 32) :
    ∀ (k : Nat) (st : MmioState 32),
      0 < k → k ≤ 0x1400 →
      st.mach.pc = pc64 0x6000_2fa0#32 →
      Bao1xMmioMemLayout st.mach.data.dmem →
      SramMapped st.mach.data.dmem →
      st.mach.data.regs.get .a4 = BitVec.ofNat 32 (0x6100_5000 - 4 * k) →
      st.mach.data.regs.get .a5 = 0x6100_5000#32 →
      ∃ st', Boot0Steps env (3 * k) st st' ∧
        st'.mach.pc = pc64 0x6000_2faa#32 ∧
        Bao1xMmioMemLayout st'.mach.data.dmem ∧
        SramMapped st'.mach.data.dmem ∧
        (∀ r : Reg, r ≠ .a4 → st'.mach.data.regs.get r = st.mach.data.regs.get r) ∧
        st'.mmioLog = st.mmioLog := by
  intro k
  induction k with
  | zero => intro _ h0; omega
  | succ m ih =>
    intro st _ hle hPc hLayout hSram ha4 ha5
    let addr : BitVec 32 := BitVec.ofNat 32 (0x6100_5000 - 4 * (m + 1))
    have hAddrNat : addr.toNat = 0x6100_5000 - 4 * (m + 1) := by
      dsimp only [addr]; rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
    have hSpan : InSramSpan addr 4 := by
      have hBase : SRAM_BASE.toNat = 0x6100_0000 := by decide
      have hTop : SRAM_TOP.toNat = 0x6120_0000 := by decide
      exact ⟨by omega, by omega⟩
    have hAl : isAligned .W32 addr = true := by
      unfold isAligned; rw [beq_iff_eq]; apply BitVec.eq_of_toNat_eq
      rw [BitVec.extractLsb'_toNat, hAddrNat]
      change (0x6100_5000 - 4 * (m + 1)) % 4 = 0; omega
    obtain ⟨st1, hS0, hPc1, hD1, hR1, _, hLog1, _⟩ :=
      boot0Step_sram_sw_ex (env := env) hSram hPc statics_branches_dec.2.2.1
        (addr := addr) (val := 0#32) (by rw [ha4]; simp [addr]) rfl hAl hSpan
    obtain ⟨st2, hS1, hPc2, hD2, hR2, _, hLog2, _⟩ :=
      boot0Step_addi_ex (env := env) (st := st1) (by rw [hPc1]; rfl) statics_branches_dec.2.2.2.1
    have hL2 : Bao1xMmioMemLayout st2.mach.data.dmem :=
      hD2.symm ▸ hD1.symm ▸ sram_storeInt_preserves_layout hLayout hSpan _
    have hSr2 : SramMapped st2.mach.data.dmem :=
      hD2.symm ▸ hD1.symm ▸ sram_storeInt_preserves_sramMapped hSram addr 4 (by decide) _
    have hNextA4 : st2.mach.data.regs.get .a4 = BitVec.ofNat 32 (0x6100_5000 - 4 * m) := by
      rw [hR2, regFile_get_set_eq _ .a4 (by decide), hR1, ha4]
      apply BitVec.eq_of_toNat_eq
      have h4 : ((4 : Int64).toBitVec.setWidth 32).toNat = 4 := by decide
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat, h4]; omega
    have hPres2 : ∀ r : Reg, r ≠ .a4 → st2.mach.data.regs.get r = st.mach.data.regs.get r := by
      intro r hr; rw [hR2, regFile_get_set_ne _ .a4 r hr.symm, hR1]
    have hA5_2 : st2.mach.data.regs.get .a5 = 0x6100_5000#32 := (hPres2 .a5 (by decide)).trans ha5
    cases m with
    | zero =>
      have hCond : (st2.mach.data.regs.get .a4 != st2.mach.data.regs.get .a5) = false := by
        rw [hNextA4, hA5_2]; decide
      obtain ⟨st3, hS2, hPc3, hD3, hR3, _, hLog3, _⟩ :=
        boot0Step_branch_ex (env := env) (st := st2) (pc := 0x6000_2fa6#32)
          (cond := false) (tgt := 0x6000_2fa0#32) (by rw [hPc2]; rfl) statics_branches_dec.2.2.2.2.1
          ⟨hCond.symm, by decide⟩ (fun h => by cases h)
      exact ⟨st3, .step hS0 (.step hS1 (.step hS2 (.refl (cfg := bao1xCfg) st3))),
        by rw [hPc3]; rfl, hD3.symm ▸ hL2, hD3.symm ▸ hSr2,
        fun r hr => by rw [hR3]; exact hPres2 r hr, (hLog3.trans hLog2).trans hLog1⟩
    | succ m' =>
      have hCond : (st2.mach.data.regs.get .a4 != st2.mach.data.regs.get .a5) = true := by
        rw [hNextA4, hA5_2]; apply bne_iff_ne.mpr
        intro heq; have := congrArg BitVec.toNat heq
        have h1 : (0x6100_5000#32).toNat = 0x6100_5000 := by decide
        rw [BitVec.toNat_ofNat, h1] at this; omega
      obtain ⟨st3, hS2, hPc3, hD3, hR3, _, hLog3, _⟩ :=
        boot0Step_branch_ex (env := env) (st := st2) (pc := 0x6000_2fa6#32)
          (cond := true) (tgt := 0x6000_2fa0#32) (by rw [hPc2]; rfl) statics_branches_dec.2.2.2.2.1
          ⟨hCond.symm, by decide⟩ (fun _ => by decide)
      obtain ⟨stEnd, hRest, hPcE, hLE, hSE, hPresE, hLogE⟩ :=
        ih st3 (Nat.succ_pos m') (by omega) (by rw [hPc3]; rfl) (hD3.symm ▸ hL2) (hD3.symm ▸ hSr2)
          (by rw [hR3]; exact hNextA4) (by rw [hR3]; exact hA5_2)
      exact ⟨stEnd, .step hS0 (.step hS1 (.step hS2 hRest)),
        hPcE, hLE, hSE, fun r hr => (hPresE r hr).trans (by rw [hR3]; exact hPres2 r hr),
        hLogE.trans ((hLog3.trans hLog2).trans hLog1)⟩

private def clk5B_emitted : List (MmioEvent 32) :=
  [ .write (HW_SYSCTRL_BASE + 0x014#32) 0x3f7f#32 32
  , .write (HW_SYSCTRL_BASE + 0x018#32) 0x3f7f#32 32
  , .write (HW_SYSCTRL_BASE + 0x01c#32) 0x1f3f#32 32
  , .write (HW_SYSCTRL_BASE + 0x020#32) 0x0f1f#32 32
  , .write (HW_SYSCTRL_BASE + 0x024#32) 0x070f#32 32
  , .write (HW_SYSCTRL_BASE + 0x03c#32) 0x0000_9191#32 32
  , .write (HW_SYSCTRL_BASE + 0x060#32) 0x0000#32 32
  , .write (HW_SYSCTRL_BASE + 0x064#32) 0x0002#32 32
  , .write (HW_SYSCTRL_BASE + 0x068#32) 0x0090#32 32
  , .write (HW_SYSCTRL_BASE + 0x06c#32) 0x0080#32 32
  , .write (HW_SYSCTRL_BASE + 0x02c#32) 0x0032#32 32
  , .write (HW_AO_SYSCTRL_BASE + 0x020#32) 0x0842_0420#32 32
  , .write (HW_AO_SYSCTRL_BASE + 0x024#32) 0x0000_0002#32 32
  , .write (HW_SYSCTRL_BASE + 0x090#32) 0x0057#32 32
  , .write (HW_TIMER0_BASE + 0x008#32) 0#32 32
  , .write (HW_TIMER0_BASE + 0x000#32) 0#32 32
  , .write (HW_TIMER0_BASE + 0x004#32) 48000#32 32
  , .write (HW_TIMER0_BASE + 0x008#32) 1#32 32
  , .write (HW_TIMER0_BASE + 0x018#32) 1#32 32 ]

private def clk5B_spec : List (MmioEvent 32) := clk5B_emitted.take 14

private theorem clk5B_exec :
    (symExecSteps 36
      { pc := 0x6000_3004#32
      , regs := ((((SymRegs.empty.set .t0 (some 0x3f7f#32)).set .t1 (some HW_SYSCTRL_BASE)).set
                    .a7 (some 0x1f3f#32)).set .s10 (some 0x0f1f#32)).set .a6
                      (some HW_DUART_BASE) }).map
      (fun s => (s.pc, s.regs.get .a0, s.regs.get .a2, s.regs.get .a3, s.regs.get .s6,
                 s.regs.get .t1, s.regs.get .a6, s.emitted)) =
      some (0x6000_3084#32, some 0#32, some 1#32, some 20#32, some HW_TIMER0_BASE,
            some HW_SYSCTRL_BASE, some HW_DUART_BASE, clk5B_emitted) := by
  rfl

private theorem clk_timer_dec :
    boot0FetchDecode 0x6000_3084#32 = some (4, ⟨.LW .a1 { base := .s6, offset := .int64 24 }⟩) ∧
    boot0FetchDecode 0x6000_3088#32 = some (2, ⟨.ANDI .a1 .a1 (.int64 1)⟩) ∧
    boot0FetchDecode 0x6000_308a#32 = some (2, ⟨.BEQ .a1 .x0 (.int64 (-6))⟩) ∧
    boot0FetchDecode 0x6000_308c#32 = some (2, ⟨.ADDI .a0 .a0 (.int64 1)⟩) ∧
    boot0FetchDecode 0x6000_308e#32 = some (4, ⟨.SW .a2 { base := .s6, offset := .int64 24 }⟩) ∧
    boot0FetchDecode 0x6000_3092#32 = some (4, ⟨.BNE .a0 .a3 (.int64 (-14))⟩) := by
  decide

private theorem clk_timer_poll_inner (env : MmioEnv 32) :
    ∀ (k : Nat) (st : MmioState 32),
      env.mmioRead (st.tick + 3 * k) (HW_TIMER0_BASE + 0x18#32) 32 &&& 1#32 = 1#32 →
      st.mach.pc = pc64 0x6000_3084#32 →
      Bao1xMmioMemLayout st.mach.data.dmem →
      st.mach.data.regs.get .s6 = HW_TIMER0_BASE →
      ∃ n st', Boot0Steps env n st st' ∧
        st'.mach.pc = pc64 0x6000_308c#32 ∧
        st'.mach.data.dmem = st.mach.data.dmem ∧
        (∀ r : Reg, r ≠ .a1 → st'.mach.data.regs.get r = st.mach.data.regs.get r) ∧
        MmioLogExtends st.mmioLog st'.mmioLog := by
  intro k
  induction k with
  | zero =>
    intro st h0 hPc hLayout hs6
    obtain ⟨st1, hS0, hPc1, hD1, hR1, _, hLog1, _⟩ :=
      boot0Step_mmio_lw_ex (env := env) hLayout hPc clk_timer_dec.1
        (addr := HW_TIMER0_BASE + 0x18#32) (by rw [hs6]; decide) (by decide) (Or.inr (by decide))
    obtain ⟨st2, hS1, hPc2, hD2, hR2, _, hLog2, _⟩ :=
      boot0Step_andi_ex (env := env) (st := st1) (by rw [hPc1]; rfl) clk_timer_dec.2.1
    have hA1 : st2.mach.data.regs.get .a1 = 1#32 := by
      rw [hR2, regFile_get_set_eq _ .a1 (by decide), hR1, regFile_get_set_eq _ .a1 (by decide)]
      simpa using h0
    have hCond : (st2.mach.data.regs.get .a1 == 0#32) = false := by rw [hA1]; decide
    obtain ⟨st3, hS2, hPc3, hD3, hR3, _, hLog3, _⟩ :=
      boot0Step_branch_ex (env := env) (st := st2) (pc := 0x6000_308a#32)
        (cond := false) (tgt := 0x6000_3084#32) (by rw [hPc2]; rfl) clk_timer_dec.2.2.1
        ⟨hCond.symm, by decide⟩ (fun h => by cases h)
    exact ⟨3, st3, .step hS0 (.step hS1 (.step hS2 (.refl (cfg := bao1xCfg) st3))),
      by rw [hPc3]; rfl, (hD3.trans hD2).trans hD1,
      fun r hr =>
        by rw [hR3, hR2, regFile_get_set_ne _ .a1 r hr.symm, hR1,
          regFile_get_set_ne _ .a1 r hr.symm],
      ⟨[_], by rw [hLog3, hLog2, hLog1]; rfl⟩⟩
  | succ k' ih =>
    intro st hk hPc hLayout hs6
    obtain ⟨st1, hS0, hPc1, hD1, hR1, _, hLog1, hT1⟩ :=
      boot0Step_mmio_lw_ex (env := env) hLayout hPc clk_timer_dec.1
        (addr := HW_TIMER0_BASE + 0x18#32) (by rw [hs6]; decide) (by decide) (Or.inr (by decide))
    obtain ⟨st2, hS1, hPc2, hD2, hR2, _, hLog2, hT2⟩ :=
      boot0Step_andi_ex (env := env) (st := st1) (by rw [hPc1]; rfl) clk_timer_dec.2.1
    have hA1Val : st2.mach.data.regs.get .a1 =
      env.mmioRead st.tick (HW_TIMER0_BASE + 0x18#32) 32 &&& 1#32 := by
      rw [hR2, regFile_get_set_eq _ .a1 (by decide), hR1, regFile_get_set_eq _ .a1 (by decide)]; rfl
    by_cases hZero : (env.mmioRead st.tick (HW_TIMER0_BASE + 0x18#32) 32 &&& 1#32) = 0#32
    · have hCond : (st2.mach.data.regs.get .a1 == 0#32) = true := by rw [hA1Val, hZero]; decide
      obtain ⟨st3, hS2, hPc3, hD3, hR3, _, hLog3, hT3⟩ :=
        boot0Step_branch_ex (env := env) (st := st2) (pc := 0x6000_308a#32)
          (cond := true) (tgt := 0x6000_3084#32) (by rw [hPc2]; rfl) clk_timer_dec.2.2.1
          ⟨hCond.symm, by decide⟩ (fun _ => by decide)
      have hk' : env.mmioRead (st3.tick + 3 * k') (HW_TIMER0_BASE + 0x18#32) 32 &&& 1#32 = 1#32 :=
        by
        have ht : st3.tick + 3 * k' = st.tick + 3 * (k' + 1) := by rw [hT3, hT2, hT1]; omega
        rw [ht]; exact hk
      have hPres3 : ∀ r : Reg, r ≠ .a1 → st3.mach.data.regs.get r = st.mach.data.regs.get r :=
        fun r hr => by
        rw [hR3, hR2, regFile_get_set_ne _ .a1 r hr.symm, hR1, regFile_get_set_ne _ .a1 r hr.symm]
      obtain ⟨nR, stE, hRest, hPcE, hDE, hPresE, hExtE⟩ :=
        ih st3 hk' (by rw [hPc3]; rfl) (((hD3.trans hD2).trans hD1).symm ▸ hLayout)
          ((hPres3 .s6 (by decide)).trans hs6)
      exact ⟨nR + 3, stE, .step hS0 (.step hS1 (.step hS2 hRest)),
        hPcE, hDE.trans ((hD3.trans hD2).trans hD1),
        fun r hr => (hPresE r hr).trans (hPres3 r hr),
        MmioLogExtends.trans ⟨[_], by rw [hLog3, hLog2, hLog1]; rfl⟩ hExtE⟩
    · have hCond : (st2.mach.data.regs.get .a1 == 0#32) = false := by
        rw [hA1Val]; exact beq_false_of_ne hZero
      obtain ⟨st3, hS2, hPc3, hD3, hR3, _, hLog3, _⟩ :=
        boot0Step_branch_ex (env := env) (st := st2) (pc := 0x6000_308a#32)
          (cond := false) (tgt := 0x6000_3084#32) (by rw [hPc2]; rfl) clk_timer_dec.2.2.1
          ⟨hCond.symm, by decide⟩ (fun h => by cases h)
      exact ⟨3, st3, .step hS0 (.step hS1 (.step hS2 (.refl (cfg := bao1xCfg) st3))),
        by rw [hPc3]; rfl, (hD3.trans hD2).trans hD1,
        fun r hr =>
          by rw [hR3, hR2, regFile_get_set_ne _ .a1 r hr.symm, hR1,
            regFile_get_set_ne _ .a1 r hr.symm],
        ⟨[_], by rw [hLog3, hLog2, hLog1]; rfl⟩⟩

private theorem clk_timer_delay_loop (env : MmioEnv 32) (hLive : Timer0PendingLiveness env) :
    ∀ (rem : Nat) (st : MmioState 32),
      0 < rem → rem ≤ 20 →
      st.mach.pc = pc64 0x6000_3084#32 →
      Bao1xMmioMemLayout st.mach.data.dmem →
      st.mach.data.regs.get .a0 = BitVec.ofNat 32 (20 - rem) →
      st.mach.data.regs.get .a2 = 1#32 →
      st.mach.data.regs.get .a3 = 20#32 →
      st.mach.data.regs.get .s6 = HW_TIMER0_BASE →
      ∃ n st', Boot0Steps env n st st' ∧
        st'.mach.pc = pc64 0x6000_3096#32 ∧
        st'.mach.data.dmem = st.mach.data.dmem ∧
        (∀ r : Reg, r ≠ .a0 → r ≠ .a1 → st'.mach.data.regs.get r = st.mach.data.regs.get r) ∧
        MmioLogExtends st.mmioLog st'.mmioLog := by
  intro rem
  induction rem with
  | zero => intro _ h0; omega
  | succ r ih =>
    intro st _ hle hPc hLayout ha0 ha2 ha3 hs6
    obtain ⟨kP, hkP⟩ := hLive st.tick
    obtain ⟨nP, st1, hPoll, hPc1, hD1, hPres1, hExt1⟩ :=
      clk_timer_poll_inner env kP st hkP hPc hLayout hs6
    obtain ⟨st2, hS2, hPc2, hD2, hR2, _, hLog2, _⟩ :=
      boot0Step_addi_ex (env := env) (st := st1) hPc1 clk_timer_dec.2.2.2.1
    have hA0_2 : st2.mach.data.regs.get .a0 = BitVec.ofNat 32 (20 - r) := by
      rw [hR2, regFile_get_set_eq _ .a0 (by decide), hPres1 .a0 (by decide), ha0]
      apply BitVec.eq_of_toNat_eq
      have h1 : ((1 : Int64).toBitVec.setWidth 32).toNat = 1 := rfl
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat, h1]; omega
    have hPres2 : ∀ reg : Reg, reg ≠ .a0 → reg ≠ .a1 →
      st2.mach.data.regs.get reg = st.mach.data.regs.get reg := by
      intro reg hr0 hr1; rw [hR2, regFile_get_set_ne _ .a0 reg hr0.symm, hPres1 reg hr1]
    obtain ⟨st3, hS3, hPc3, hD3, hR3, _, hLog3, _⟩ :=
      boot0Step_mmio_sw_ex (env := env) (hD2.symm ▸ hD1.symm ▸ hLayout) (by rw [hPc2]; rfl)
        clk_timer_dec.2.2.2.2.1 (addr := HW_TIMER0_BASE + 0x18#32) (val := 1#32)
        (by rw [hPres2 .s6 (by decide) (by decide), hs6]; decide)
        (by rw [hPres2 .a2 (by decide) (by decide), ha2]) (by decide) (Or.inr (by decide))
    have hExt03 : MmioLogExtends st.mmioLog st3.mmioLog :=
      hExt1.trans (by rw [hLog3, hLog2]; exact ⟨[_], rfl⟩)
    cases r with
    | zero =>
      have hCond : (st3.mach.data.regs.get .a0 != st3.mach.data.regs.get .a3) = false := by
        rw [hR3, hA0_2, hPres2 .a3 (by decide) (by decide), ha3]; decide
      obtain ⟨st4, hS4, hPc4, hD4, hR4, _, hLog4, _⟩ :=
        boot0Step_branch_ex (env := env) (st := st3) (pc := 0x6000_3092#32)
          (cond := false) (tgt := 0x6000_3084#32) (by rw [hPc3]; rfl) clk_timer_dec.2.2.2.2.2
          ⟨hCond.symm, by decide⟩ (fun h => by cases h)
      exact ⟨_, st4,
        boot0Steps_trans hPoll (.step hS2 (.step hS3 (.step hS4 (.refl (cfg := bao1xCfg) st4)))),
        by rw [hPc4]; rfl, ((hD4.trans hD3).trans hD2).trans hD1,
        fun reg hr0 hr1 => by rw [hR4, hR3]; exact hPres2 reg hr0 hr1,
        by rw [hLog4]; exact hExt03⟩
    | succ r' =>
      have hCond : (st3.mach.data.regs.get .a0 != st3.mach.data.regs.get .a3) = true := by
        rw [hR3, hA0_2, hPres2 .a3 (by decide) (by decide), ha3]
        apply bne_iff_ne.mpr; intro heq; have := congrArg BitVec.toNat heq
        have h20 : (20#32).toNat = 20 := rfl
        rw [BitVec.toNat_ofNat, h20] at this; omega
      obtain ⟨st4, hS4, hPc4, hD4, hR4, _, hLog4, _⟩ :=
        boot0Step_branch_ex (env := env) (st := st3) (pc := 0x6000_3092#32)
          (cond := true) (tgt := 0x6000_3084#32) (by rw [hPc3]; rfl) clk_timer_dec.2.2.2.2.2
          ⟨hCond.symm, by decide⟩ (fun _ => by decide)
      have hD40 : st4.mach.data.dmem = st.mach.data.dmem := ((hD4.trans hD3).trans hD2).trans hD1
      obtain ⟨nR, stE, hRest, hPcE, hDE, hPresE, hExtE⟩ :=
        ih st4 (Nat.succ_pos r') (by omega) (by rw [hPc4]; rfl) (hD40.symm ▸ hLayout)
          (by rw [hR4, hR3]; exact hA0_2)
          (by rw [hR4, hR3, hPres2 .a2 (by decide) (by decide), ha2])
          (by rw [hR4, hR3, hPres2 .a3 (by decide) (by decide), ha3])
          (by rw [hR4, hR3, hPres2 .s6 (by decide) (by decide), hs6])
      exact ⟨_, stE, boot0Steps_trans hPoll (.step hS2 (.step hS3 (.step hS4 hRest))),
        hPcE, hDE.trans hD40,
        fun reg hr0 hr1 => (hPresE reg hr0 hr1).trans (by rw [hR4, hR3]; exact hPres2 reg hr0 hr1),
        hExt03.trans (by rw [← hLog4]; exact hExtE)⟩

private def clk5C1_emitted : List (MmioEvent 32) :=
  [ .write (HW_SYSCTRL_BASE + 0x030#32) 0x0001#32 32
  , .write (HW_SYSCTRL_BASE + 0x054#32) 48#32 32
  , .write (HW_SYSCTRL_BASE + 0x02c#32) 0x0032#32 32
  , .write (HW_DUART_BASE + 0x04#32) 0#32 32
  , .write (HW_DUART_BASE + 0x0c#32) 48#32 32
  , .write (HW_DUART_BASE + 0x04#32) 1#32 32
  , .write (HW_SYSCTRL_BASE + 0x010#32) 0x0000#32 32
  , .write (HW_SYSCTRL_BASE + 0x02c#32) 0x0032#32 32
  , .write (HW_SYSCTRL_BASE + 0x090#32) 0x0032#32 32 ]

private def clk5C1_spec : List (MmioEvent 32) :=
  [ .write (HW_SYSCTRL_BASE + 0x030#32) 0x0001#32 32
  , .write (HW_SYSCTRL_BASE + 0x054#32) 48#32 32
  , .write (HW_SYSCTRL_BASE + 0x02c#32) 0x0032#32 32
  , .write (HW_SYSCTRL_BASE + 0x010#32) 0x0000#32 32
  , .write (HW_SYSCTRL_BASE + 0x02c#32) 0x0032#32 32 ]

private theorem clk5C1_exec :
    (symExecSteps 16
      { pc := 0x6000_3096#32
      , regs := ((SymRegs.empty.set .t1 (some HW_SYSCTRL_BASE)).set .a6 (some HW_DUART_BASE)).set
                  .s6 (some HW_TIMER0_BASE) }).map
      (fun s => (s.pc, s.regs.get .a0, s.regs.get .t1, s.regs.get .s6, s.emitted)) =
      some (0x6000_30d2#32, some 4096#32, some HW_SYSCTRL_BASE, some HW_TIMER0_BASE,
        clk5C1_emitted) := by
  rfl

private def clk5C2_emitted : List (MmioEvent 32) :=
  [ .write (HW_SYSCTRL_BASE + 0x0a0#32) 0x3057#32 32
  , .write (HW_SYSCTRL_BASE + 0x0a4#32) 0x0080_0000#32 32
  , .write (HW_SYSCTRL_BASE + 0x0a8#32) 0x3311#32 32
  , .write (HW_SYSCTRL_BASE + 0x0ac#32) 0x0053#32 32
  , .write (HW_SYSCTRL_BASE + 0x0a0#32) 0x3057#32 32
  , .write (HW_SYSCTRL_BASE + 0x0a4#32) 0x0080_0000#32 32
  , .write (HW_SYSCTRL_BASE + 0x0a8#32) 0x3311#32 32
  , .write (HW_SYSCTRL_BASE + 0x0ac#32) 0x0053#32 32
  , .write (HW_SYSCTRL_BASE + 0x090#32) 0x0032#32 32
  , .write (HW_SYSCTRL_BASE + 0x090#32) 0x0032#32 32 ]

private def clk5C2_spec : List (MmioEvent 32) :=
  [ .write (HW_SYSCTRL_BASE + 0x0a0#32) 0x3057#32 32
  , .write (HW_SYSCTRL_BASE + 0x0a4#32) 0x0080_0000#32 32
  , .write (HW_SYSCTRL_BASE + 0x0a8#32) 0x3311#32 32
  , .write (HW_SYSCTRL_BASE + 0x0ac#32) 0x0053#32 32
  , .write (HW_SYSCTRL_BASE + 0x090#32) 0x0032#32 32 ]

private theorem clk5C2_exec :
    (symExecSteps 21
      { pc := 0x6000_30e8#32
      , regs := (SymRegs.empty.set .t1 (some HW_SYSCTRL_BASE)).set .s6 (some HW_TIMER0_BASE) }).map
      (fun s => (s.pc, s.regs.get .a0, s.regs.get .t1, s.regs.get .s6, s.emitted)) =
      some (0x6000_314c#32, some 4096#32, some HW_SYSCTRL_BASE, some HW_TIMER0_BASE,
        clk5C2_emitted) := by
  rfl

private def clk5C3_emitted : List (MmioEvent 32) :=
  [ .write (HW_SYSCTRL_BASE + 0x010#32) 0x0001#32 32
  , .write (HW_SYSCTRL_BASE + 0x02c#32) 0x0032#32 32
  , .write HW_UDMA_CTRL_BASE 0#32 32 ]

private theorem clk5C3_exec :
    (symExecSteps 8
      { pc := 0x6000_3162#32
      , regs := (SymRegs.empty.set .t1 (some HW_SYSCTRL_BASE)).set .s6 (some HW_TIMER0_BASE) }).map
      (fun s => (s.pc, s.regs.get .t1, s.regs.get .s6, s.emitted)) =
      some (0x6000_31ac#32, some HW_SYSCTRL_BASE, some HW_TIMER0_BASE, clk5C3_emitted) := by
  rfl

private theorem pll_delay_loop (env : MmioEnv 32) (pcHead pcJmp pcBr pcExit : BitVec 32)
    (hPc1 : pcHead + 2#32 = pcJmp)
    (hPc2 : pcJmp + 18#32 = pcBr)
    (hPc3 : pcBr + 2#32 = pcExit)
    (hAlH : pcHead.toNat % 2 = 0)
    (hAlB : pcBr.toNat % 2 = 0)
    (hDec0 : boot0FetchDecode pcHead = some (2, ⟨.ADDI .a0 .a0 (.int64 (-1))⟩))
    (hDec1 : boot0FetchDecode pcJmp = some (2, ⟨.JAL .x0 (.int64 18)⟩))
    (hDec2 : boot0FetchDecode pcBr = some (2, ⟨.BNE .a0 .x0 (.int64 (-20))⟩))
    (hBack : pcBr + (-20 : Int64).toBitVec.setWidth 32 = pcHead) :
    ∀ (d : Nat) (st : MmioState 32),
      0 < d → d ≤ 4096 →
      st.mach.pc = pc64 pcHead →
      st.mach.data.regs.get .a0 = BitVec.ofNat 32 d →
      ∃ st', Boot0Steps env (3 * d) st st' ∧
        st'.mach.pc = pc64 pcExit ∧
        st'.mach.data.dmem = st.mach.data.dmem ∧
        (∀ r : Reg, r ≠ .a0 → st'.mach.data.regs.get r = st.mach.data.regs.get r) ∧
        st'.mmioLog = st.mmioLog := by
  intro d
  induction d with
  | zero => intro _ h0; omega
  | succ r ih =>
    intro st _ hle hPc ha0
    obtain ⟨st1, hS0, hPc1', hD1, hR1, _, hLog1, _⟩ := boot0Step_addi_ex (env := env) hPc hDec0
    have hNextA0 : st1.mach.data.regs.get .a0 = BitVec.ofNat 32 r := by
      rw [hR1, regFile_get_set_eq _ .a0 (by decide), ha0]; exact bv32_add_neg1_succ r
    obtain ⟨st2, hS1, hPc2', hD2, hR2, _, hLog2, _⟩ :=
      boot0Step_jal_ex (env := env) (st := st1) (by rw [hPc1', hPc1]) hDec1 (tgt :=
        pcBr) (by simpa using hPc2) hAlB
    have hA0_2 : st2.mach.data.regs.get .a0 = BitVec.ofNat 32 r := by
      rw [hR2, regFile_get_set_ne _ .x0 .a0 (by decide)]; exact hNextA0
    have hPres2 : ∀ reg : Reg, reg ≠ .a0 → st2.mach.data.regs.get reg = st.mach.data.regs.get reg :=
      by
      intro reg hr
      by_cases hx0 : reg = .x0
      · subst hx0; rfl
      · rw [hR2, regFile_get_set_ne _ .x0 reg (Ne.symm hx0), hR1,
          regFile_get_set_ne _ .a0 reg hr.symm]
    cases r with
    | zero =>
      have hCond : (st2.mach.data.regs.get .a0 != 0#32) = false := by rw [hA0_2]; decide
      obtain ⟨st3, hS2, hPc3', hD3, hR3, _, hLog3, _⟩ :=
        boot0Step_branch_ex (env := env) (st := st2) (pc := pcBr) (cond := false) (tgt := pcHead)
          hPc2' hDec2 ⟨hCond.symm, hBack.symm⟩ (fun h => by cases h)
      exact ⟨st3, .step hS0 (.step hS1 (.step hS2 (.refl (cfg := bao1xCfg) st3))),
        by rw [hPc3']; simpa using congrArg pc64 hPc3, (hD3.trans hD2).trans hD1,
        fun reg hr => by rw [hR3]; exact hPres2 reg hr, (hLog3.trans hLog2).trans hLog1⟩
    | succ r' =>
      have hCond : (st2.mach.data.regs.get .a0 != 0#32) = true := by
        rw [hA0_2]; apply bne_iff_ne.mpr; intro heq; have := congrArg BitVec.toNat heq
        rw [BitVec.toNat_ofNat] at this; simp at this; omega
      obtain ⟨st3, hS2, hPc3', hD3, hR3, _, hLog3, _⟩ :=
        boot0Step_branch_ex (env := env) (st := st2) (pc := pcBr) (cond := true) (tgt := pcHead)
          hPc2' hDec2 ⟨hCond.symm, hBack.symm⟩ (fun _ => hAlH)
      obtain ⟨stEnd, hRest, hPcE, hDE, hPresE, hLogE⟩ :=
        ih st3 (Nat.succ_pos r') (by omega) hPc3' (by rw [hR3]; exact hA0_2)
      exact ⟨stEnd, .step hS0 (.step hS1 (.step hS2 hRest)),
        hPcE, hDE.trans ((hD3.trans hD2).trans hD1),
        fun reg hr => (hPresE reg hr).trans (by rw [hR3]; exact hPres2 reg hr),
        hLogE.trans ((hLog3.trans hLog2).trans hLog1)⟩

private theorem pll_delay_and_check_dec :
    boot0FetchDecode 0x6000_30d2#32 = some (2, ⟨.ADDI .a0 .a0 (.int64 (-1))⟩) ∧
    boot0FetchDecode 0x6000_30d4#32 = some (2, ⟨.JAL .x0 (.int64 18)⟩) ∧
    boot0FetchDecode 0x6000_30e6#32 = some (2, ⟨.BNE .a0 .x0 (.int64 (-20))⟩) ∧
    boot0FetchDecode 0x6000_314c#32 = some (2, ⟨.ADDI .a0 .a0 (.int64 (-1))⟩) ∧
    boot0FetchDecode 0x6000_314e#32 = some (2, ⟨.JAL .x0 (.int64 18)⟩) ∧
    boot0FetchDecode 0x6000_3160#32 = some (2, ⟨.BNE .a0 .x0 (.int64 (-20))⟩) ∧
    boot0FetchDecode 0x6000_31ac#32 = some (4, ⟨.LW .a0 { base := .t1, offset := .int64 16 }⟩) ∧
    boot0FetchDecode 0x6000_31b0#32 = some (2, ⟨.ANDI .a0 .a0 (.int64 1)⟩) ∧
    boot0FetchDecode 0x6000_31b2#32 = some (4, ⟨.BNE .a0 .x0 (.int64 402)⟩) := by
  decide

private theorem pll_back_20 (a : BitVec 32) :
    (a + 20#32) + (-20 : Int64).toBitVec.setWidth 32 = a := by
  have hm20 : (-20 : Int64).toBitVec.setWidth 32 = -(20#32) := by
    have hSum : (-20 : Int64).toBitVec + (20 : Int64).toBitVec = 0#64 := by
      rw [Int64.toBitVec_neg, BitVec.add_comm, ← BitVec.sub_eq_add_neg, BitVec.sub_self]
    have hTrunc : ((-20 : Int64).toBitVec + (20 : Int64).toBitVec).setWidth 32 = 0#32 := by
      rw [hSum]; rfl
    have hDist : ((-20 : Int64).toBitVec + (20 : Int64).toBitVec).setWidth 32 =
        (-20 : Int64).toBitVec.setWidth 32 + 20#32 := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_setWidth]
      have h1 : (20 : Int64).toBitVec.toNat = 20 := rfl
      have h1' : (20#32).toNat = 20 := rfl
      have hm : 20 % 2 ^ 32 = 20 := by decide
      rw [h1, h1', Nat.mod_mod_of_dvd _ (by decide : 2 ^ 32 ∣ 2 ^ 64), Nat.add_mod, hm]
    rw [hDist] at hTrunc
    calc (-20 : Int64).toBitVec.setWidth 32
        = ((-20 : Int64).toBitVec.setWidth 32 + 20#32) + -(20#32) := by
            rw [BitVec.add_assoc, ← BitVec.sub_eq_add_neg, BitVec.sub_self, BitVec.add_zero]
      _ = 0#32 + -(20#32) := by rw [hTrunc]
      _ = -(20#32) := BitVec.zero_add _
  rw [hm20, BitVec.add_assoc, ← BitVec.sub_eq_add_neg, BitVec.sub_self, BitVec.add_zero]

private theorem sublist_take {α : Type} : ∀ (n : Nat) (l : List α), List.Sublist (l.take n) l
  | 0, _ => List.nil_sublist _
  | _ + 1, [] => List.Sublist.slnil
  | n + 1, x :: xs => List.Sublist.cons_cons x (sublist_take n xs)

private theorem clk5C1_sublist : List.Sublist clk5C1_spec clk5C1_emitted := by
  unfold clk5C1_spec clk5C1_emitted
  exact .cons_cons _
    (.cons_cons _
      (.cons_cons _ (.cons _ (.cons _ (.cons _ (.cons_cons _ (.cons_cons _ (.cons _ .slnil))))))))

private theorem clk5C2_sublist : List.Sublist clk5C2_spec clk5C2_emitted := by
  unfold clk5C2_spec clk5C2_emitted
  exact .cons_cons _
    (.cons_cons _
      (.cons_cons _
        (.cons_cons _ (.cons _ (.cons _ (.cons _ (.cons _ (.cons_cons _ (.cons _ .slnil)))))))))

/-- **Theorem 5 (`bao1xBoot0_clock_350mhz_init`, `<= std3`):**
Directly on `bao1x-boot0.img` under `Boot0Steps`:
Starting at `0x6000_2f18` with `s10 = 0x0f1f` (set at `0x6000_2c28..0x6000_2c2e`), executes:
1. Conservative clocks + DUART + `CORESUB_SRAMTRM.SFR_SRAM0 = 0x8` (`0x6000_2f18..0x6000_2f80`),
2. `StaticsInRom` version check (`1 == 1`), 20 KiB `.data/.bss` zeroing
(`0x6100_0000..0x6100_5000`),
   and `valid_pokes == 0` check (`0x6000_2f80..0x6000_3004`),
3. `init_clock_asic_350mhz`: 350 MHz dividers/gates/AO PMU trims, 20 ms `delay_at_sysfreq`,
   XOSC switch, 4096-iter delay, double PLL programming, 4096-iter delay, PLL switch, UDMA CG,
4. `check_pll`: reads `SFR_CGUSEL0` (`HW_SYSCTRL_BASE + 0x010`); when `SFR_CGUSEL0 & 1 == 1`,
   branches to `0x6000_3344` establishing **`ClockInit350Mhz st'.mmioLog`** (all `37` ordered M0
   writes + `SFR_CGUSEL0` read check!) AND `CORESUB_SRAMTRM.SFR_SRAM0 = 0x8`! -/
theorem bao1xBoot0_clock_350mhz_init (env : MmioEnv 32) (st0 : MmioState 32)
    (hPc0 : st0.mach.pc = pc64 0x6000_2f18#32)
    (hS10 : st0.mach.data.regs.get .s10 = 0x0f1f#32)
    (hLayout : Bao1xMmioMemLayout st0.mach.data.dmem)
    (hSram : SramMapped st0.mach.data.dmem)
    (hTimer : Timer0PendingLiveness env)
    (hPllLock : ∀ t : Nat, env.mmioRead t (HW_SYSCTRL_BASE + 0x010#32) 32 &&& 1#32 = 1#32) :
    ∃ n st' pfx, Boot0Steps env n st0 st' ∧
      st'.mach.pc = pc64 0x6000_3344#32 ∧
      st'.mach.data.regs.get .s6 = HW_TIMER0_BASE ∧
      Bao1xMmioMemLayout st'.mach.data.dmem ∧
      SramMapped st'.mach.data.dmem ∧
      st'.mmioLog = pfx ++ st0.mmioLog ∧
      ClockInit350Mhz pfx ∧
      ClockInit350Mhz st'.mmioLog ∧
      HasMmioEvent pfx (.write (HW_CORESUB_SRAMTRM_BASE + 0x00c#32) 0x8#32 32) := by
  -- 5A: 0x6000_2f18..0x6000_2f80 (29 steps)
  let sym5AIn : SymBlockState :=
    { pc := 0x6000_2f18#32, regs := SymRegs.empty.set .s10 (some 0x0f1f#32) }
  have hM5AIn : sym5AIn.matches st0 :=
    ⟨hPc0, SymRegs.set_agrees (SymRegs.empty_agrees _) .s10 _ _
      (fun _ h => by injection h with he; exact he.symm.trans hS10.symm), fun _ h => by cases h⟩
  obtain ⟨sym5A, st5A, pfx5A, _, hObs5A, hSteps5A, hL5A, hD5A, hM5A, hLog5A, hOrd5A⟩ :=
    symRun_pfx env 29 sym5AIn
      (fun s => (s.pc, s.regs.get .a0, s.regs.get .a4, s.regs.get .t0, s.regs.get .t1,
                 s.regs.get .a7, s.regs.get .s10, s.regs.get .a6, s.emitted))
      (0x6000_2f80#32, some 0x6000_0000#32, some 1#32, some 0x3f7f#32, some HW_SYSCTRL_BASE,
       some 0x1f3f#32, some 0x0f1f#32, some HW_DUART_BASE, clk5A_emitted)
      rfl hLayout (fun _ h => by cases h) hM5AIn clk5A_exec
  have hPc5A : st5A.mach.pc = pc64 0x6000_2f80#32 := by
    have hp : sym5A.pc = 0x6000_2f80#32 := congrArg Prod.fst hObs5A; rw [hM5A.1, hp]
  have hEm5A : sym5A.emitted = clk5A_emitted := congrArg (fun x => x.2.2.2.2.2.2.2.2) hObs5A
  rw [hEm5A] at hOrd5A
  have hOrd5ASpec : HasOrderedMmio pfx5A clk5A_spec :=
    hasOrderedMmio_subseq (sublist_take 10 clk5A_emitted) hOrd5A
  have hSramTrm0 : HasMmioEvent pfx5A (.write (HW_CORESUB_SRAMTRM_BASE + 0x00c#32) 0x8#32 32) :=
    hasMmioEvent_of_hasOrderedMmio hOrd5A (by unfold clk5A_emitted; simp)
  have hS5A : SramMapped st5A.mach.data.dmem := hD5A ▸ hSram
  -- Register values live across StaticsInRom (a0=0x6000_0000, a4=1, t0=0x3f7f, t1=SYSCTRL,
  -- a7=0x1f3f, s10=0x0f1f, a6=DUART)
  have ha0_5A  : st5A.mach.data.regs.get .a0 = 0x6000_0000#32 :=
    symRegs_get_eq hM5A (congrArg (fun x => x.2.1) hObs5A)
  have ha4_5A  : st5A.mach.data.regs.get .a4 = 1#32 :=
    symRegs_get_eq hM5A (congrArg (fun x => x.2.2.1) hObs5A)
  have ht0_5A  : st5A.mach.data.regs.get .t0 = 0x3f7f#32 :=
    symRegs_get_eq hM5A (congrArg (fun x => x.2.2.2.1) hObs5A)
  have ht1_5A  : st5A.mach.data.regs.get .t1 = HW_SYSCTRL_BASE :=
    symRegs_get_eq hM5A (congrArg (fun x => x.2.2.2.2.1) hObs5A)
  have ha7_5A  : st5A.mach.data.regs.get .a7 = 0x1f3f#32 :=
    symRegs_get_eq hM5A (congrArg (fun x => x.2.2.2.2.2.1) hObs5A)
  have hs10_5A : st5A.mach.data.regs.get .s10 = 0x0f1f#32 :=
    symRegs_get_eq hM5A (congrArg (fun x => x.2.2.2.2.2.2.1) hObs5A)
  have ha6_5A  : st5A.mach.data.regs.get .a6 = HW_DUART_BASE :=
    symRegs_get_eq hM5A (congrArg (fun x => x.2.2.2.2.2.2.2.1) hObs5A)
  -- StaticsInRom: 0x6000_2f80..0x6000_3004 (preserve t0, t1, a7, s10, a6!)
  let symSt1In : SymBlockState :=
    { pc := 0x6000_2f80#32
    , regs := ((((((SymRegs.empty.set .a0 (some 0x6000_0000#32)).set .a4 (some 1#32)).set
                    .t0 (some 0x3f7f#32)).set .t1 (some HW_SYSCTRL_BASE)).set
                    .a7 (some 0x1f3f#32)).set .s10 (some 0x0f1f#32)).set .a6 (some HW_DUART_BASE) }
  have hSt1Exec : (symExecSteps 1 symSt1In).map
      (fun s => (s.pc, s.regs.get .a0, s.regs.get .a4, s.regs.get .a5, s.regs.get .t0,
                 s.regs.get .t1, s.regs.get .a7, s.regs.get .s10, s.regs.get .a6, s.emitted)) =
      some (0x6000_2f84#32, some 0x6000_0000#32, some 1#32, some 1#32, some 0x3f7f#32,
            some HW_SYSCTRL_BASE, some 0x1f3f#32, some 0x0f1f#32, some HW_DUART_BASE, []) := by
    dsimp only [symSt1In]; rfl
  have hSetSame : ∀ {sr : SymRegs} {rf : RegFile 32} (r : Reg) (v : BitVec 32),
      sr.agrees rf → rf.get r = v → (sr.set r (some v)).agrees rf := by
    intro sr rf r v hA hrv r' x hx
    by_cases h0 : r' = .x0
    · subst h0; unfold SymRegs.get at hx; simp only [↓reduceIte, Option.some.injEq] at hx; subst hx
      rfl
    · by_cases he : r' = r
      · subst he; unfold SymRegs.get SymRegs.set at hx; simp only [h0, ↓reduceIte] at hx
        injection hx with hxv; exact hrv.trans hxv
      · unfold SymRegs.get SymRegs.set at hx
        by_cases hr0 : r = .x0
        · simp only [hr0, ↓reduceIte, h0] at hx
          exact hA r' x (by unfold SymRegs.get; simp [h0, hx])
        · simp only [hr0, ↓reduceIte, h0, he] at hx
          exact hA r' x (by unfold SymRegs.get; simp [h0, hx])
  have hMSt1In' : symSt1In.matches st5A :=
    ⟨hPc5A, hSetSame .a6 _ (hSetSame .s10 _ (hSetSame .a7 _ (hSetSame .t1 _ (hSetSame .t0 _
      (hSetSame .a4 _ (hSetSame .a0 _ (SymRegs.empty_agrees _) ha0_5A) ha4_5A) ht0_5A) ht1_5A)
        ha7_5A) hs10_5A) ha6_5A,
     fun _ h => by cases h⟩
  obtain ⟨symSt1, stS1, pfxS1, _, hObsS1, hStepsS1, hLS1, hDS1, hMS1, hLogS1, _⟩ :=
    symRun_pfx env 1 symSt1In _ _ rfl hL5A (fun _ h => by cases h) hMSt1In' hSt1Exec
  have hPcS1 : stS1.mach.pc = pc64 0x6000_2f84#32 := by
    have hp : symSt1.pc = 0x6000_2f84#32 := congrArg Prod.fst hObsS1; rw [hMS1.1, hp]
  have hCondS1 : (stS1.mach.data.regs.get .a5 == stS1.mach.data.regs.get .a4) = true := by
    rw [symRegs_get_eq hMS1 (congrArg (fun x => x.2.2.2.1) hObsS1),
        symRegs_get_eq hMS1 (congrArg (fun x => x.2.2.1) hObsS1)]; decide
  obtain ⟨stS2, hBrS1, hPcS2, hDS2, hRS2, _, hLogS2, _⟩ :=
    boot0Step_branch_ex (env := env) (st := stS1) (pc := 0x6000_2f84#32)
      (cond := true) (tgt :=
        0x6000_2f8c#32) hPcS1 statics_branches_dec.1 ⟨hCondS1.symm, by decide⟩ (fun _ => by decide)
  -- 0x6000_2f8c..0x6000_2f96 (3 steps)
  let symSt2In : SymBlockState :=
    { pc := 0x6000_2f8c#32
    , regs := (((((SymRegs.empty.set .a0 (some 0x6000_0000#32)).set .t0 (some 0x3f7f#32)).set
                   .t1 (some HW_SYSCTRL_BASE)).set .a7 (some 0x1f3f#32)).set
                   .s10 (some 0x0f1f#32)).set .a6 (some HW_DUART_BASE) }
  have hSt2Exec : (symExecSteps 3 symSt2In).map
      (fun s => (s.pc, s.regs.get .a0, s.regs.get .a4, s.regs.get .s1, s.regs.get .t0,
                 s.regs.get .t1, s.regs.get .a7, s.regs.get .s10, s.regs.get .a6, s.emitted)) =
      some (0x6000_2f96#32, some 0x6000_0000#32, some 0x1400#32, some SRAM_BASE, some 0x3f7f#32,
            some HW_SYSCTRL_BASE, some 0x1f3f#32, some 0x0f1f#32, some HW_DUART_BASE, []) := by
    dsimp only [symSt2In]; rfl
  have hMSt2In : symSt2In.matches stS2 :=
    ⟨by rw [hPcS2]; rfl,
     hSetSame .a6 _ (hSetSame .s10 _ (hSetSame .a7 _ (hSetSame .t1 _ (hSetSame .t0 _
       (hSetSame .a0 _ (SymRegs.empty_agrees _)
         (by rw [hRS2]; exact symRegs_get_eq hMS1 (congrArg (fun x => x.2.1) hObsS1)))
         (by rw [hRS2]; exact symRegs_get_eq hMS1 (congrArg (fun x => x.2.2.2.2.1) hObsS1)))
         (by rw [hRS2]; exact symRegs_get_eq hMS1 (congrArg (fun x => x.2.2.2.2.2.1) hObsS1)))
         (by rw [hRS2]; exact symRegs_get_eq hMS1 (congrArg (fun x => x.2.2.2.2.2.2.1) hObsS1)))
         (by rw [hRS2]; exact symRegs_get_eq hMS1 (congrArg (fun x => x.2.2.2.2.2.2.2.1) hObsS1)))
         (by rw [hRS2]; exact symRegs_get_eq hMS1 (congrArg (fun x => x.2.2.2.2.2.2.2.2.1) hObsS1)),
     fun _ h => by cases h⟩
  obtain ⟨symSt2, stS3, pfxS3, _, hObsS3, hStepsS3, hLS3, hDS3, hMS3, hLogS3, _⟩ :=
    symRun_pfx env 3 symSt2In _ _ rfl (hDS2.symm ▸ hLS1) (fun _ h =>
      by cases h) hMSt2In hSt2Exec
  have hPcS3 : stS3.mach.pc = pc64 0x6000_2f96#32 := by
    have hp : symSt2.pc = 0x6000_2f96#32 := congrArg Prod.fst hObsS3; rw [hMS3.1, hp]
  have hCondS3 : (stS3.mach.data.regs.get .a4 == 0#32) = false := by
    rw [symRegs_get_eq hMS3 (congrArg (fun x => x.2.2.1) hObsS3)]; decide
  obtain ⟨stS4, hBrS3, hPcS4, hDS4, hRS4, _, hLogS4, _⟩ :=
    boot0Step_branch_ex (env := env) (st := stS3) (pc := 0x6000_2f96#32)
      (cond := false) (tgt :=
        0x6000_2faa#32) hPcS3 statics_branches_dec.2.1 ⟨hCondS3.symm, by decide⟩ (fun h =>
          by cases h)
  -- 0x6000_2f98..0x6000_2fa0 (3 steps)
  let symSt3In : SymBlockState :=
    { pc := 0x6000_2f98#32
    , regs := (((((((SymRegs.empty.set .a0 (some 0x6000_0000#32)).set .a4 (some 0x1400#32)).set
                      .s1 (some SRAM_BASE)).set .t0 (some 0x3f7f#32)).set
                      .t1 (some HW_SYSCTRL_BASE)).set .a7 (some 0x1f3f#32)).set
                      .s10 (some 0x0f1f#32)).set .a6 (some HW_DUART_BASE) }
  have hSt3Exec : (symExecSteps 3 symSt3In).map
      (fun s => (s.pc, s.regs.get .a0, s.regs.get .a4, s.regs.get .a5, s.regs.get .t0,
                 s.regs.get .t1, s.regs.get .a7, s.regs.get .s10, s.regs.get .a6, s.emitted)) =
      some (0x6000_2fa0#32, some 0x6000_0000#32, some 0x6100_0000#32, some 0x6100_5000#32,
            some 0x3f7f#32, some HW_SYSCTRL_BASE, some 0x1f3f#32, some 0x0f1f#32,
              some HW_DUART_BASE, []) := by
    dsimp only [symSt3In]; rfl
  have hMSt3In : symSt3In.matches stS4 :=
    ⟨by rw [hPcS4]; rfl,
     hSetSame .a6 _ (hSetSame .s10 _ (hSetSame .a7 _ (hSetSame .t1 _ (hSetSame .t0 _
       (hSetSame .s1 _ (hSetSame .a4 _ (hSetSame .a0 _ (SymRegs.empty_agrees _)
         (by rw [hRS4]; exact symRegs_get_eq hMS3 (congrArg (fun x => x.2.1) hObsS3)))
         (by rw [hRS4]; exact symRegs_get_eq hMS3 (congrArg (fun x => x.2.2.1) hObsS3)))
         (by rw [hRS4]; exact symRegs_get_eq hMS3 (congrArg (fun x => x.2.2.2.1) hObsS3)))
         (by rw [hRS4]; exact symRegs_get_eq hMS3 (congrArg (fun x => x.2.2.2.2.1) hObsS3)))
         (by rw [hRS4]; exact symRegs_get_eq hMS3 (congrArg (fun x => x.2.2.2.2.2.1) hObsS3)))
         (by rw [hRS4]; exact symRegs_get_eq hMS3 (congrArg (fun x => x.2.2.2.2.2.2.1) hObsS3)))
         (by rw [hRS4]; exact symRegs_get_eq hMS3 (congrArg (fun x => x.2.2.2.2.2.2.2.1) hObsS3)))
         (by rw [hRS4]; exact symRegs_get_eq hMS3 (congrArg (fun x => x.2.2.2.2.2.2.2.2.1) hObsS3)),
     fun _ h => by cases h⟩
  obtain ⟨symSt3, stS5, pfxS5, _, hObsS5, hStepsS5, hLS5, hDS5, hMS5, hLogS5, _⟩ :=
    symRun_pfx env 3 symSt3In _ _ rfl (hDS4.symm ▸ hLS3) (fun _ h =>
      by cases h) hMSt3In hSt3Exec
  have hPcS5 : stS5.mach.pc = pc64 0x6000_2fa0#32 := by
    have hp : symSt3.pc = 0x6000_2fa0#32 := congrArg Prod.fst hObsS5; rw [hMS5.1, hp]
  have hSramS5 : SramMapped stS5.mach.data.dmem :=
    hDS5.symm ▸ hDS4.symm ▸ hDS3.symm ▸ hDS2.symm ▸ hDS1.symm ▸ hS5A
  -- SRAM zero loop: 0x1400 iterations (0x6000_2fa0..0x6000_2faa)
  obtain ⟨stS6, hStepsZero, hPcS6, hLS6, hSS6, hPresZero, hLogS6⟩ :=
    statics_sram_zero_loop env 0x1400 stS5 (by decide) (Nat.le_refl _) hPcS5 hLS5 hSramS5
      (symRegs_get_eq hMS5 (congrArg (fun x => x.2.2.1) hObsS5))
      (symRegs_get_eq hMS5 (congrArg (fun x => x.2.2.2.1) hObsS5))
  -- 0x6000_2faa..0x6000_2fb2 (2 steps) + 2 branches -> 0x6000_3004
  let symSt4In : SymBlockState :=
    { pc := 0x6000_2faa#32
    , regs := (((((SymRegs.empty.set .a0 (some 0x6000_0000#32)).set .t0 (some 0x3f7f#32)).set
                   .t1 (some HW_SYSCTRL_BASE)).set .a7 (some 0x1f3f#32)).set
                   .s10 (some 0x0f1f#32)).set .a6 (some HW_DUART_BASE) }
  have hSt4Exec : (symExecSteps 2 symSt4In).map
      (fun s => (s.pc, s.regs.get .a0, s.regs.get .a4, s.regs.get .t0, s.regs.get .t1,
                 s.regs.get .a7, s.regs.get .s10, s.regs.get .a6, s.emitted)) =
      some (0x6000_2fb2#32, some 0#32, some 41#32, some 0x3f7f#32, some HW_SYSCTRL_BASE,
            some 0x1f3f#32, some 0x0f1f#32, some HW_DUART_BASE, []) := by
    dsimp only [symSt4In]; rfl
  have hMSt4In : symSt4In.matches stS6 :=
    ⟨hPcS6,
     hSetSame .a6 _ (hSetSame .s10 _ (hSetSame .a7 _ (hSetSame .t1 _ (hSetSame .t0 _
       (hSetSame .a0 _ (SymRegs.empty_agrees _)
         ((hPresZero .a0 (by decide)).trans (symRegs_get_eq hMS5 (congrArg (fun x =>
           x.2.1) hObsS5))))
         ((hPresZero .t0 (by decide)).trans (symRegs_get_eq hMS5 (congrArg (fun x =>
           x.2.2.2.2.1) hObsS5))))
         ((hPresZero .t1 (by decide)).trans (symRegs_get_eq hMS5 (congrArg (fun x =>
           x.2.2.2.2.2.1) hObsS5))))
         ((hPresZero .a7 (by decide)).trans (symRegs_get_eq hMS5 (congrArg (fun x =>
           x.2.2.2.2.2.2.1) hObsS5))))
         ((hPresZero .s10 (by decide)).trans (symRegs_get_eq hMS5 (congrArg (fun x =>
           x.2.2.2.2.2.2.2.1) hObsS5))))
         ((hPresZero .a6 (by decide)).trans (symRegs_get_eq hMS5 (congrArg (fun x =>
           x.2.2.2.2.2.2.2.2.1) hObsS5))),
     fun _ h => by cases h⟩
  obtain ⟨symSt4, stS7, pfxS7, _, hObsS7, hStepsS7, hLS7, hDS7, hMS7, hLogS7, _⟩ :=
    symRun_pfx env 2 symSt4In _ _ rfl hLS6 (fun _ h => by cases h) hMSt4In hSt4Exec
  have hPcS7 : stS7.mach.pc = pc64 0x6000_2fb2#32 := by
    have hp : symSt4.pc = 0x6000_2fb2#32 := congrArg Prod.fst hObsS7; rw [hMS7.1, hp]
  have hCondS7 : (stS7.mach.data.regs.get .a0).ult (stS7.mach.data.regs.get .a4) = true := by
    rw [symRegs_get_eq hMS7 (congrArg (fun x => x.2.1) hObsS7),
        symRegs_get_eq hMS7 (congrArg (fun x => x.2.2.1) hObsS7)]; decide
  obtain ⟨stS8, hBrS7, hPcS8, hDS8, hRS8, _, hLogS8, _⟩ :=
    boot0Step_branch_ex (env := env) (st := stS7) (pc := 0x6000_2fb2#32)
      (cond := true) (tgt :=
        0x6000_2fba#32) hPcS7 statics_branches_dec.2.2.2.2.2.1 ⟨hCondS7.symm, by decide⟩ (fun _ =>
          by decide)
  have hCondS8 : (stS8.mach.data.regs.get .a0 == 0#32) = true := by
    rw [hRS8, symRegs_get_eq hMS7 (congrArg (fun x => x.2.1) hObsS7)]; decide
  obtain ⟨stS9, hBrS8, hPcS9, hDS9, hRS9, _, hLogS9, _⟩ :=
    boot0Step_branch_ex (env := env) (st := stS8) (pc := 0x6000_2fba#32)
      (cond := true) (tgt :=
        0x6000_3004#32) (by rw [hPcS8]; rfl) statics_branches_dec.2.2.2.2.2.2 ⟨hCondS8.symm,
          by decide⟩ (fun _ => by decide)
  -- 5B: 0x6000_3004..0x6000_3084 (36 steps)
  let sym5BIn : SymBlockState :=
    { pc := 0x6000_3004#32
    , regs := ((((SymRegs.empty.set .t0 (some 0x3f7f#32)).set .t1 (some HW_SYSCTRL_BASE)).set
                  .a7 (some 0x1f3f#32)).set .s10 (some 0x0f1f#32)).set .a6 (some HW_DUART_BASE) }
  have hM5BIn : sym5BIn.matches stS9 :=
    ⟨by rw [hPcS9]; rfl,
     hSetSame .a6 _ (hSetSame .s10 _ (hSetSame .a7 _ (hSetSame .t1 _ (hSetSame .t0 _
       (SymRegs.empty_agrees _)
         (by rw [hRS9, hRS8]; exact symRegs_get_eq hMS7 (congrArg (fun x => x.2.2.2.1) hObsS7)))
         (by rw [hRS9, hRS8]; exact symRegs_get_eq hMS7 (congrArg (fun x => x.2.2.2.2.1) hObsS7)))
         (by rw [hRS9, hRS8]; exact symRegs_get_eq hMS7 (congrArg (fun x => x.2.2.2.2.2.1) hObsS7)))
         (by rw [hRS9,
           hRS8]; exact symRegs_get_eq hMS7 (congrArg (fun x => x.2.2.2.2.2.2.1) hObsS7)))
         (by rw [hRS9,
           hRS8]; exact symRegs_get_eq hMS7 (congrArg (fun x => x.2.2.2.2.2.2.2.1) hObsS7)),
     fun _ h => by cases h⟩
  obtain ⟨sym5B, st5B, pfx5B, _, hObs5B, hSteps5B, hL5B, hD5B, hM5B, hLog5B, hOrd5B⟩ :=
    symRun_pfx env 36 sym5BIn _ _ rfl (hDS9.symm ▸ hDS8.symm ▸ hLS7) (fun _ h =>
      by cases h) hM5BIn clk5B_exec
  have hPc5B : st5B.mach.pc = pc64 0x6000_3084#32 := by
    have hp : sym5B.pc = 0x6000_3084#32 := congrArg Prod.fst hObs5B; rw [hM5B.1, hp]
  have hEm5B : sym5B.emitted = clk5B_emitted := congrArg (fun x => x.2.2.2.2.2.2.2) hObs5B
  rw [hEm5B] at hOrd5B
  have hOrd5BSpec : HasOrderedMmio pfx5B clk5B_spec :=
    hasOrderedMmio_subseq (sublist_take 14 clk5B_emitted) hOrd5B
  -- 20ms timer0 delay loop (0x6000_3084..0x6000_3096)
  obtain ⟨nT, stT, hStepsT, hPcT, hDT, hPresT, hExtT⟩ :=
    clk_timer_delay_loop env hTimer 20 st5B (by decide) (Nat.le_refl _) hPc5B hL5B
      (symRegs_get_eq hM5B (congrArg (fun x => x.2.1) hObs5B))
      (symRegs_get_eq hM5B (congrArg (fun x => x.2.2.1) hObs5B))
      (symRegs_get_eq hM5B (congrArg (fun x => x.2.2.2.1) hObs5B))
      (symRegs_get_eq hM5B (congrArg (fun x => x.2.2.2.2.1) hObs5B))
  -- 5C1: 0x6000_3096..0x6000_30d2 (16 steps)
  let sym5C1In : SymBlockState :=
    { pc := 0x6000_3096#32
    , regs := ((SymRegs.empty.set .t1 (some HW_SYSCTRL_BASE)).set .a6 (some HW_DUART_BASE)).set
                .s6 (some HW_TIMER0_BASE) }
  have hM5C1In : sym5C1In.matches stT :=
    ⟨hPcT,
     hSetSame .s6 _ (hSetSame .a6 _ (hSetSame .t1 _ (SymRegs.empty_agrees _)
       ((hPresT .t1 (by decide) (by decide)).trans (symRegs_get_eq hM5B (congrArg (fun x =>
         x.2.2.2.2.2.1) hObs5B))))
       ((hPresT .a6 (by decide) (by decide)).trans (symRegs_get_eq hM5B (congrArg (fun x =>
         x.2.2.2.2.2.2.1) hObs5B))))
       ((hPresT .s6 (by decide) (by decide)).trans (symRegs_get_eq hM5B (congrArg (fun x =>
         x.2.2.2.2.1) hObs5B))),
     fun _ h => by cases h⟩
  obtain ⟨sym5C1, st5C1, pfx5C1, _, hObs5C1, hSteps5C1, hL5C1, hD5C1, hM5C1, hLog5C1, hOrd5C1⟩ :=
    symRun_pfx env 16 sym5C1In _ _ rfl (hDT.symm ▸ hL5B) (fun _ h =>
      by cases h) hM5C1In clk5C1_exec
  have hPc5C1 : st5C1.mach.pc = pc64 0x6000_30d2#32 := by
    have hp : sym5C1.pc = 0x6000_30d2#32 := congrArg Prod.fst hObs5C1; rw [hM5C1.1, hp]
  have hEm5C1 : sym5C1.emitted = clk5C1_emitted := congrArg (fun x => x.2.2.2.2) hObs5C1
  rw [hEm5C1] at hOrd5C1
  have hOrd5C1Spec : HasOrderedMmio pfx5C1 clk5C1_spec :=
    hasOrderedMmio_subseq clk5C1_sublist hOrd5C1
  -- PLL Delay Loop 1: 4096 iters (0x6000_30d2..0x6000_30e8)
  obtain ⟨stD1, hStepsD1, hPcD1, hDD1, hPresD1, hLogD1⟩ :=
    pll_delay_loop env 0x6000_30d2#32 0x6000_30d4#32 0x6000_30e6#32 0x6000_30e8#32
      (by decide) (by decide) (by decide) (by decide) (by decide)
      pll_delay_and_check_dec.1 pll_delay_and_check_dec.2.1 pll_delay_and_check_dec.2.2.1
      (pll_back_20 0x6000_30d2#32)
      4096 st5C1 (by decide) (Nat.le_refl _) hPc5C1
      (symRegs_get_eq hM5C1 (congrArg (fun x => x.2.1) hObs5C1))
  -- 5C2: 0x6000_30e8..0x6000_314c (21 steps)
  let sym5C2In : SymBlockState :=
    { pc := 0x6000_30e8#32
    , regs := (SymRegs.empty.set .t1 (some HW_SYSCTRL_BASE)).set .s6 (some HW_TIMER0_BASE) }
  have hM5C2In : sym5C2In.matches stD1 :=
    ⟨hPcD1,
     hSetSame .s6 _ (hSetSame .t1 _ (SymRegs.empty_agrees _)
       ((hPresD1 .t1 (by decide)).trans (symRegs_get_eq hM5C1 (congrArg (fun x =>
         x.2.2.1) hObs5C1))))
       ((hPresD1 .s6 (by decide)).trans (symRegs_get_eq hM5C1 (congrArg (fun x =>
         x.2.2.2.1) hObs5C1))),
     fun _ h => by cases h⟩
  obtain ⟨sym5C2, st5C2, pfx5C2, _, hObs5C2, hSteps5C2, hL5C2, hD5C2, hM5C2, hLog5C2, hOrd5C2⟩ :=
    symRun_pfx env 21 sym5C2In _ _ rfl (hDD1.symm ▸ hL5C1) (fun _ h =>
      by cases h) hM5C2In clk5C2_exec
  have hPc5C2 : st5C2.mach.pc = pc64 0x6000_314c#32 := by
    have hp : sym5C2.pc = 0x6000_314c#32 := congrArg Prod.fst hObs5C2; rw [hM5C2.1, hp]
  have hEm5C2 : sym5C2.emitted = clk5C2_emitted := congrArg (fun x => x.2.2.2.2) hObs5C2
  rw [hEm5C2] at hOrd5C2
  have hOrd5C2Spec : HasOrderedMmio pfx5C2 clk5C2_spec :=
    hasOrderedMmio_subseq clk5C2_sublist hOrd5C2
  -- PLL Delay Loop 2: 4096 iters (0x6000_314c..0x6000_3162)
  obtain ⟨stD2, hStepsD2, hPcD2, hDD2, hPresD2, hLogD2⟩ :=
    pll_delay_loop env 0x6000_314c#32 0x6000_314e#32 0x6000_3160#32 0x6000_3162#32
      (by decide) (by decide) (by decide) (by decide) (by decide)
      pll_delay_and_check_dec.2.2.2.1 pll_delay_and_check_dec.2.2.2.2.1
        pll_delay_and_check_dec.2.2.2.2.2.1
      (pll_back_20 0x6000_314c#32)
      4096 st5C2 (by decide) (Nat.le_refl _) hPc5C2
      (symRegs_get_eq hM5C2 (congrArg (fun x => x.2.1) hObs5C2))
  -- 5C3: 0x6000_3162..0x6000_31ac (8 steps)
  let sym5C3In : SymBlockState :=
    { pc := 0x6000_3162#32
    , regs := (SymRegs.empty.set .t1 (some HW_SYSCTRL_BASE)).set .s6 (some HW_TIMER0_BASE) }
  have hM5C3In : sym5C3In.matches stD2 :=
    ⟨hPcD2,
     hSetSame .s6 _ (hSetSame .t1 _ (SymRegs.empty_agrees _)
       ((hPresD2 .t1 (by decide)).trans (symRegs_get_eq hM5C2 (congrArg (fun x =>
         x.2.2.1) hObs5C2))))
       ((hPresD2 .s6 (by decide)).trans (symRegs_get_eq hM5C2 (congrArg (fun x =>
         x.2.2.2.1) hObs5C2))),
     fun _ h => by cases h⟩
  obtain ⟨sym5C3, st5C3, pfx5C3, _, hObs5C3, hSteps5C3, hL5C3, hD5C3, hM5C3, hLog5C3, hOrd5C3⟩ :=
    symRun_pfx env 8 sym5C3In _ _ rfl (hDD2.symm ▸ hL5C2) (fun _ h =>
      by cases h) hM5C3In clk5C3_exec
  have hPc5C3 : st5C3.mach.pc = pc64 0x6000_31ac#32 := by
    have hp : sym5C3.pc = 0x6000_31ac#32 := congrArg Prod.fst hObs5C3; rw [hM5C3.1, hp]
  have hEm5C3 : sym5C3.emitted = clk5C3_emitted := congrArg (fun x => x.2.2.2) hObs5C3
  rw [hEm5C3] at hOrd5C3
  -- check_pll: 0x6000_31ac..0x6000_31b2 (3 steps) -> branches to 0x6000_3344
  obtain ⟨stP1, hSP1, hPcP1, hDP1, hRP1, _, hLogP1, _⟩ :=
    boot0Step_mmio_lw_ex (env := env) hL5C3 hPc5C3 pll_delay_and_check_dec.2.2.2.2.2.2.1
      (addr := HW_SYSCTRL_BASE + 0x010#32)
      (by rw [symRegs_get_eq hM5C3 (congrArg (fun x => x.2.1) hObs5C3)]; decide)
      (by decide) (Or.inl (by decide))
  obtain ⟨stP2, hSP2, hPcP2, hDP2, hRP2, _, hLogP2, _⟩ :=
    boot0Step_andi_ex (env := env) (st :=
      stP1) (by rw [hPcP1]; rfl) pll_delay_and_check_dec.2.2.2.2.2.2.2.1
  have hPllVal : stP2.mach.data.regs.get .a0 = 1#32 := by
    rw [hRP2, regFile_get_set_eq _ .a0 (by decide), hRP1, regFile_get_set_eq _ .a0 (by decide)]
    exact hPllLock st5C3.tick
  have hCondPll : (stP2.mach.data.regs.get .a0 != 0#32) = true := by rw [hPllVal]; decide
  obtain ⟨stEnd, hSP3, hPcEnd, hDEnd, hREnd, _, hLogEnd, _⟩ :=
    boot0Step_branch_ex (env := env) (st := stP2) (pc := 0x6000_31b2#32)
      (cond := true) (tgt :=
        0x6000_3344#32) (by rw [hPcP2]; rfl) pll_delay_and_check_dec.2.2.2.2.2.2.2.2
      ⟨hCondPll.symm, by decide⟩ (fun _ => by decide)
  -- Assemble all 37 ordered writes + read event inside `pfxTotal`!
  rcases hExtT with ⟨pfxT, hPfxT⟩
  let rvPll := env.mmioRead st5C3.tick (HW_SYSCTRL_BASE + 0x010#32) 32
  let pfxTotal : List (MmioEvent 32) :=
    (.read (HW_SYSCTRL_BASE + 0x010#32) rvPll 32) ::
      (pfx5C3 ++ pfx5C2 ++ pfx5C1 ++ pfxT ++ pfx5B ++ pfxS7 ++ pfxS5 ++ pfxS3 ++ pfxS1 ++ pfx5A)
  have hLogEndEq : stEnd.mmioLog = pfxTotal ++ st0.mmioLog := by
    dsimp only [pfxTotal, rvPll]
    rw [hLogEnd, hLogP2, hLogP1, hLog5C3, hLogD2, hLog5C2, hLogD1, hLog5C1, hPfxT,
        hLog5B, hLogS9, hLogS8, hLogS7, hLogS6, hLogS5, hLogS4, hLogS3, hLogS2, hLogS1, hLog5A]
    simp [List.append_assoc]
  have hOrdAll : HasOrderedMmio pfxTotal
      (clk5A_spec ++ clk5B_spec ++ clk5C1_spec ++ clk5C2_spec ++ clk5C3_emitted) := by
    have h1 : HasOrderedMmio (pfxS7 ++ pfxS5 ++ pfxS3 ++ pfxS1 ++ pfx5A) clk5A_spec :=
      hasOrderedMmio_of_extends ⟨pfxS7 ++ pfxS5 ++ pfxS3 ++ pfxS1,
        by simp [List.append_assoc]⟩ hOrd5ASpec
    have h2 : HasOrderedMmio (pfx5B ++ (pfxS7 ++ pfxS5 ++ pfxS3 ++ pfxS1 ++ pfx5A)) (clk5A_spec ++
      clk5B_spec) :=
      hasOrderedMmio_concat h1 hOrd5BSpec
    have h3 : HasOrderedMmio (pfxT ++
      (pfx5B ++ (pfxS7 ++ pfxS5 ++ pfxS3 ++ pfxS1 ++ pfx5A))) (clk5A_spec ++ clk5B_spec) :=
      hasOrderedMmio_of_extends ⟨pfxT, rfl⟩ h2
    have h4 : HasOrderedMmio (pfx5C1 ++
      (pfxT ++ (pfx5B ++ (pfxS7 ++ pfxS5 ++ pfxS3 ++ pfxS1 ++ pfx5A))))
        ((clk5A_spec ++ clk5B_spec) ++ clk5C1_spec) :=
      hasOrderedMmio_concat h3 hOrd5C1Spec
    have h5 : HasOrderedMmio (pfx5C2 ++
      (pfx5C1 ++ (pfxT ++ (pfx5B ++ (pfxS7 ++ pfxS5 ++ pfxS3 ++ pfxS1 ++ pfx5A)))))
        (((clk5A_spec ++ clk5B_spec) ++ clk5C1_spec) ++ clk5C2_spec) :=
      hasOrderedMmio_concat h4 hOrd5C2Spec
    have h6 : HasOrderedMmio (pfx5C3 ++
      (pfx5C2 ++ (pfx5C1 ++ (pfxT ++ (pfx5B ++ (pfxS7 ++ pfxS5 ++ pfxS3 ++ pfxS1 ++ pfx5A))))))
        ((((clk5A_spec ++ clk5B_spec) ++ clk5C1_spec) ++ clk5C2_spec) ++ clk5C3_emitted) :=
      hasOrderedMmio_concat h5 hOrd5C3
    have h7 := hasOrderedMmio_cons_head (.read (HW_SYSCTRL_BASE + 0x010#32) rvPll 32) h6
    simpa [pfxTotal, List.append_assoc] using h7
  have hClkPfx : ClockInit350Mhz pfxTotal :=
    ⟨hOrdAll, ⟨rvPll, hPllLock st5C3.tick, List.mem_cons_self ..⟩⟩
  have hClkLog : ClockInit350Mhz stEnd.mmioLog := by
    rw [hLogEndEq]
    exact ⟨hasOrderedMmio_of_extends (l1 := pfxTotal) ⟨[], rfl⟩ hClkPfx.1 |> fun _ =>
            (by
              have hOrdCat :=
                hasOrderedMmio_concat (l1 := st0.mmioLog) (evs1 := []) trivial hClkPfx.1
              simpa using hOrdCat),
           ⟨rvPll, hPllLock st5C3.tick, List.mem_append_left st0.mmioLog (List.mem_cons_self ..)⟩⟩
  have hSramTrmPfx : HasMmioEvent pfxTotal (.write (HW_CORESUB_SRAMTRM_BASE +
    0x00c#32) 0x8#32 32) := by
    refine List.mem_cons_of_mem _ ?_
    have : pfx5C3 ++ pfx5C2 ++ pfx5C1 ++ pfxT ++ pfx5B ++ pfxS7 ++ pfxS5 ++ pfxS3 ++ pfxS1 ++
      pfx5A =
        (pfx5C3 ++ pfx5C2 ++ pfx5C1 ++ pfxT ++ pfx5B ++ pfxS7 ++ pfxS5 ++ pfxS3 ++ pfxS1) ++
          pfx5A := by
      simp [List.append_assoc]
    rw [this]; exact List.mem_append_right _ hSramTrm0
  have hDmemEnd : stEnd.mach.data.dmem = stS6.mach.data.dmem :=
    ((((((((hDEnd.trans hDP2).trans hDP1).trans hD5C3).trans hDD2).trans hD5C2).trans hDD1).trans
      hD5C1).trans hDT).trans
      (((hD5B.trans hDS9).trans hDS8).trans hDS7)
  have hStepsAll :=
    boot0Steps_trans hSteps5A
      (boot0Steps_trans hStepsS1
        (.step hBrS1
          (boot0Steps_trans hStepsS3
            (.step hBrS3
              (boot0Steps_trans hStepsS5
                (boot0Steps_trans hStepsZero
                  (boot0Steps_trans hStepsS7
                    (.step hBrS7
                      (.step hBrS8
                        (boot0Steps_trans hSteps5B
                          (boot0Steps_trans hStepsT
                            (boot0Steps_trans hSteps5C1
                              (boot0Steps_trans hStepsD1
                                (boot0Steps_trans hSteps5C2
                                  (boot0Steps_trans hStepsD2
                                    (boot0Steps_trans hSteps5C3
                                      (.step hSP1 (.step hSP2 (.step hSP3 (.refl (cfg :=
                                        bao1xCfg) stEnd))))))))))))))))))))
  have hS6End : stEnd.mach.data.regs.get .s6 = HW_TIMER0_BASE := by
    rw [hREnd, hRP2, regFile_get_set_ne _ .a0 .s6 (by decide), hRP1,
      regFile_get_set_ne _ .a0 .s6 (by decide)]
    exact symRegs_get_eq hM5C3 (congrArg (fun x => x.2.2.1) hObs5C3)
  exact ⟨_, stEnd, pfxTotal, hStepsAll, by rw [hPcEnd]; rfl, hS6End,
    hDmemEnd.symm ▸ hLS6, hDmemEnd.symm ▸ hSS6, hLogEndEq, hClkPfx, hClkLog, hSramTrmPfx⟩


end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0
