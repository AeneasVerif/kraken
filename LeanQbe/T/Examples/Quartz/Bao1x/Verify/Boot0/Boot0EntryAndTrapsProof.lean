/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0EarlyInitKit

/-!
# Entry Trampolines, Halt/Die Traps, RRC, SRAM/IRQ/Sensor/Mesh, & Timer0 Proofs
(`LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0EntryAndTrapsProof`)

Strictly `<= std3`, zero-`sorry` machine-code proofs directly on `bao1x-boot0.img`:
- Theorem 1 (`bao1xBoot0_entry_trampolines`),
- Theorem 2 (`bao1xBoot0_abort_and_die_trapped`),
- Theorem 3 (`bao1xBoot0_rrc_secMode_init`),
- Theorem 6 (`bao1xBoot0_sram_irq_sensor_mesh_init`),
- Theorem 7 (`bao1xBoot0_timer0_init`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0

open Kraken.RISCV

public section

/-! ## 2. Theorem 1: Entry Trampolines (`0x6000_0000 → 0x6000_0300 → 0x6000_0400`) & `_start` -/

/-- External hardware liveness for DUART TX ready (`HW_DUART_BASE + 8` eventually reads `0`).
In each poll iteration (`lw t3, 8(t0); bne zero, t3, poll`), `tick` advances by `2`. -/
@[expose] def DuartReadyLiveness (env : MmioEnv 32) : Prop :=
  ∀ t : Nat, ∃ k : Nat, env.mmioRead (t + 2 * k) (HW_DUART_BASE + 8#32) 32 = 0#32

private theorem start_sram_zero_loop (env : MmioEnv 32) :
    ∀ (k : Nat) (st : MmioState 32),
      k ≤ 0x80000 →
      st.mach.pc = pc64 0x6000_040c#32 →
      Bao1xMmioMemLayout st.mach.data.dmem →
      SramMapped st.mach.data.dmem →
      st.mach.data.regs.get .t0 = BitVec.ofNat 32 (0x6120_0000 - 4 * k) →
      st.mach.data.regs.get .t2 = 0x6120_0000#32 →
      st.mach.data.regs.get .a0 = 0x6120_0000#32 →
      k > 0 →
      ∃ st', Boot0Steps env (3 * k) st st' ∧
        st'.mach.pc = pc64 0x6000_0416#32 ∧
        Bao1xMmioMemLayout st'.mach.data.dmem ∧
        SramMapped st'.mach.data.dmem ∧
        st'.mach.data.regs.get .a0 = 0x6120_0000#32 ∧
        st'.mmioLog = st.mmioLog := by
  intro k
  induction k with
  | zero => intro _ _ _ _ _ _ _ _ hgt; omega
  | succ m ih =>
    intro st hle hPc hLayout hSram ht0 ht2 ha0 _
    let addr : BitVec 32 := BitVec.ofNat 32 (0x6120_0000 - 4 * (m + 1))
    have hAddrNat : addr.toNat = 0x6120_0000 - 4 * (m + 1) := by
      dsimp only [addr]; rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
    have hSpan : InSramSpan addr 4 := by
      have hBase : SRAM_BASE.toNat = 0x6100_0000 := by decide
      have hTop : SRAM_TOP.toNat = 0x6120_0000 := by decide
      exact ⟨by omega, by omega⟩
    have hAl : isAligned .W32 addr = true := by
      unfold isAligned; rw [beq_iff_eq]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.extractLsb'_toNat, hAddrNat]
      change (0x6120_0000 - 4 * (m + 1)) % 4 = 0
      omega
    have hDec0 : boot0FetchDecode 0x6000_040c#32 =
        some (4, ⟨.SW .x0 { base := .t0, offset := .int64 0 }⟩) := by decide
    have hDec1 : boot0FetchDecode 0x6000_0410#32 =
        some (2, ⟨.ADDI .t0 .t0 (.int64 4)⟩) := by decide
    have hDec2 : boot0FetchDecode 0x6000_0412#32 =
        some (4, ⟨.BLTU .t0 .t2 (.int64 (-6))⟩) := by decide
    have hStep0 := eiStep_sram_sw (env := env) hSram hPc hDec0
      (addr := addr) (val := 0#32) (by rw [ht0]; simp [addr]) rfl hAl hSpan
    let st1 : MmioState 32 :=
      { mach := ⟨{ st.mach.data with
                    dmem := Mem.storeInt st.mach.data.dmem addr 4 (0#32).toInt
                    csrs := { st.mach.data.csrs with mip := env.extMip st.tick } },
                 pc64 (0x6000_040c#32 + BitVec.ofNat 32 4)⟩
      , mmioLog := st.mmioLog
      , tick := st.tick + 1 }
    have hStep1 := boot0Step_addi (env := env) (st := st1) (pc := 0x6000_0410#32) rfl hDec1
    let st2 : MmioState 32 :=
      { mach := ⟨{ st1.mach.data with
                    regs :=
                      st1.mach.data.regs.set .t0 (st1.mach.data.regs.get .t0 +
                        (4 : Int64).toBitVec.setWidth 32)
                    csrs := { st1.mach.data.csrs with mip := env.extMip st1.tick } },
                 pc64 (0x6000_0410#32 + BitVec.ofNat 32 2)⟩
      , mmioLog := st1.mmioLog
      , tick := st1.tick + 1 }
    have hNextT0 : st2.mach.data.regs.get .t0 = BitVec.ofNat 32 (0x6120_0000 - 4 * m) := by
      change st.mach.data.regs.get .t0 + 4#32 = BitVec.ofNat 32 (0x6120_0000 - 4 * m)
      rw [ht0]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    have hT2 : st2.mach.data.regs.get .t2 = 0x6120_0000#32 := ht2
    have hA0 : st2.mach.data.regs.get .a0 = 0x6120_0000#32 := ha0
    have hLayout2 : Bao1xMmioMemLayout st2.mach.data.dmem :=
      sram_storeInt_preserves_layout hLayout hSpan _
    have hSram2 : SramMapped st2.mach.data.dmem :=
      sram_storeInt_preserves_sramMapped hSram addr 4 (by decide) _
    cases m with
    | zero =>
      have hCond : (st2.mach.data.regs.get .t0).ult (st2.mach.data.regs.get .t2) = false := by
        rw [hNextT0, hT2]; decide
      have hStep2 := boot0Step_branch (env := env) (st := st2) (pc := 0x6000_0412#32)
        (cond := false) (tgt :=
          0x6000_040c#32) rfl hDec2 ⟨hCond.symm, by decide⟩ (fun h => by cases h)
      refine ⟨_, .step hStep0 (.step hStep1 (.step hStep2 (.refl (cfg := bao1xCfg) _))),
        rfl, hLayout2, hSram2, hA0, rfl⟩
    | succ m' =>
      have hCond : (st2.mach.data.regs.get .t0).ult (st2.mach.data.regs.get .t2) = true := by
        rw [hNextT0, hT2]
        unfold BitVec.ult
        rw [BitVec.toNat_ofNat]
        have hlt1 : (0x6120_0000 - 4 * (m' + 1)) % 2 ^ 32 = 0x6120_0000 - 4 * (m' + 1) :=
          Nat.mod_eq_of_lt (by omega)
        have hlt2 : (0x6120_0000#32).toNat = 0x6120_0000 := by decide
        rw [hlt1, hlt2]
        exact decide_eq_true (by omega)
      have hStep2 := boot0Step_branch (env := env) (st := st2) (pc := 0x6000_0412#32)
        (cond := true) (tgt :=
          0x6000_040c#32) rfl hDec2 ⟨hCond.symm, by decide⟩ (fun _ => by decide)
      let st3 : MmioState 32 :=
        { mach :=
          ⟨{ st2.mach.data with csrs := { st2.mach.data.csrs with mip := env.extMip st2.tick } },
                   pc64 (if true then 0x6000_040c#32 else 0x6000_0412#32 + BitVec.ofNat 32 4)⟩
        , mmioLog := st2.mmioLog
        , tick := st2.tick + 1 }
      obtain ⟨stEnd, hRest, hPcEnd, hLEnd, hSEnd, hA0End, hLogEnd⟩ :=
        ih st3 (by omega) rfl hLayout2 hSram2 hNextT0 hT2 hA0 (Nat.succ_pos m')
      refine ⟨stEnd, .step hStep0 (.step hStep1 (.step hStep2 hRest)),
        hPcEnd, hLEnd, hSEnd, hA0End, hLogEnd⟩

private theorem start_duart_poll_loop (env : MmioEnv 32)
    (_hLive : DuartReadyLiveness env) :
    ∀ (k : Nat) (st : MmioState 32),
      env.mmioRead (st.tick + 2 * k) (HW_DUART_BASE + 8#32) 32 = 0#32 →
      st.mach.pc = pc64 0x6000_043a#32 →
      Bao1xMmioMemLayout st.mach.data.dmem →
      SramMapped st.mach.data.dmem →
      st.mach.data.regs.get .t0 = HW_DUART_BASE →
      ∃ n st', Boot0Steps env n st st' ∧
        st'.mach.pc = pc64 0x6000_0442#32 ∧
        Bao1xMmioMemLayout st'.mach.data.dmem ∧
        SramMapped st'.mach.data.dmem ∧
        st'.mach.data.regs.get .t0 = HW_DUART_BASE ∧
        st'.mach.data.regs.get .t1 = st.mach.data.regs.get .t1 ∧
        st'.mach.data.regs.get .t2 = st.mach.data.regs.get .t2 ∧
        st'.mach.data.regs.get .sp = st.mach.data.regs.get .sp ∧
        MmioLogExtends st.mmioLog st'.mmioLog := by
  intro k
  induction k with
  | zero =>
    intro st h0 hPc hLayout hSram ht0
    have hDec0 : boot0FetchDecode 0x6000_043a#32 =
        some (4, ⟨.LW .t3 { base := .t0, offset := .int64 8 }⟩) := by decide
    have hDec1 : boot0FetchDecode 0x6000_043e#32 =
        some (4, ⟨.BNE .x0 .t3 (.int64 (-4))⟩) := by decide
    have hStep0 := boot0Step_mmio_lw (env := env) hLayout hPc hDec0
      (addr := HW_DUART_BASE + 8#32) (by rw [ht0]; decide) (by decide) (Or.inl (by decide))
    let rv := env.mmioRead st.tick (HW_DUART_BASE + 8#32) 32
    let st1 : MmioState 32 :=
      { mach := ⟨{ st.mach.data with
                    regs := st.mach.data.regs.set .t3 rv
                    csrs := { st.mach.data.csrs with mip := env.extMip st.tick } },
                 pc64 (0x6000_043a#32 + BitVec.ofNat 32 4)⟩
      , mmioLog := .read (HW_DUART_BASE + 8#32) rv 32 :: st.mmioLog
      , tick := st.tick + 1 }
    have hRv0 : rv = 0#32 := by simpa [rv] using h0
    have hCond : (st1.mach.data.regs.get .x0 != st1.mach.data.regs.get .t3) = false := by
      change (0#32 != rv) = false; rw [hRv0]; decide
    have hStep1 := boot0Step_branch (env := env) (st := st1) (pc := 0x6000_043e#32)
      (cond := false) (tgt :=
        0x6000_043a#32) rfl hDec1 ⟨hCond.symm, by decide⟩ (fun h => by cases h)
    exact ⟨2, _, .step hStep0 (.step hStep1 (.refl (cfg := bao1xCfg) _)),
      rfl, hLayout, hSram, ht0, rfl, rfl, rfl, ⟨[_], rfl⟩⟩
  | succ k' ih =>
    intro st hk hPc hLayout hSram ht0
    have hDec0 : boot0FetchDecode 0x6000_043a#32 =
        some (4, ⟨.LW .t3 { base := .t0, offset := .int64 8 }⟩) := by decide
    have hDec1 : boot0FetchDecode 0x6000_043e#32 =
        some (4, ⟨.BNE .x0 .t3 (.int64 (-4))⟩) := by decide
    have hStep0 := boot0Step_mmio_lw (env := env) hLayout hPc hDec0
      (addr := HW_DUART_BASE + 8#32) (by rw [ht0]; decide) (by decide) (Or.inl (by decide))
    let rv := env.mmioRead st.tick (HW_DUART_BASE + 8#32) 32
    let st1 : MmioState 32 :=
      { mach := ⟨{ st.mach.data with
                    regs := st.mach.data.regs.set .t3 rv
                    csrs := { st.mach.data.csrs with mip := env.extMip st.tick } },
                 pc64 (0x6000_043a#32 + BitVec.ofNat 32 4)⟩
      , mmioLog := .read (HW_DUART_BASE + 8#32) rv 32 :: st.mmioLog
      , tick := st.tick + 1 }
    by_cases hZero : rv = 0#32
    · have hCond : (st1.mach.data.regs.get .x0 != st1.mach.data.regs.get .t3) = false := by
        change (0#32 != rv) = false; rw [hZero]; decide
      have hStep1 := boot0Step_branch (env := env) (st := st1) (pc := 0x6000_043e#32)
        (cond := false) (tgt :=
          0x6000_043a#32) rfl hDec1 ⟨hCond.symm, by decide⟩ (fun h => by cases h)
      exact ⟨2, _, .step hStep0 (.step hStep1 (.refl (cfg := bao1xCfg) _)),
        rfl, hLayout, hSram, ht0, rfl, rfl, rfl, ⟨[_], rfl⟩⟩
    · have hCond : (st1.mach.data.regs.get .x0 != st1.mach.data.regs.get .t3) = true := by
        change (0#32 != rv) = true; exact bne_iff_ne.mpr (Ne.symm hZero)
      have hStep1 := boot0Step_branch (env := env) (st := st1) (pc := 0x6000_043e#32)
        (cond := true) (tgt :=
          0x6000_043a#32) rfl hDec1 ⟨hCond.symm, by decide⟩ (fun _ => by decide)
      let st2 : MmioState 32 :=
        { mach :=
          ⟨{ st1.mach.data with csrs := { st1.mach.data.csrs with mip := env.extMip st1.tick } },
                   pc64 (if true then 0x6000_043a#32 else 0x6000_043e#32 + BitVec.ofNat 32 4)⟩
        , mmioLog := st1.mmioLog
        , tick := st1.tick + 1 }
      have hk' : env.mmioRead (st2.tick + 2 * k') (HW_DUART_BASE + 8#32) 32 = 0#32 := by
        simpa [st2, st1, Nat.mul_succ, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hk
      obtain ⟨n, st', hRest, hPc', hL', hS', ht0', ht1', ht2', hsp', hExt'⟩ :=
        ih st2 hk' rfl hLayout hSram ht0
      exact ⟨n + 2, st', .step hStep0 (.step hStep1 hRest),
        hPc', hL', hS', ht0', ht1', ht2', hsp', MmioLogExtends.trans ⟨[_], rfl⟩ hExt'⟩

private theorem start_duart_z_dec :
    boot0FetchDecode 0x6000_0436#32 = some (4, ⟨.SW .t1 { base := .t0, offset := .int64 0 }⟩) ∧
    boot0FetchDecode 0x6000_0442#32 = some (2, ⟨.ADDI .t2 .t2 (.int64 (-1))⟩) ∧
    boot0FetchDecode 0x6000_0444#32 = some (4, ⟨.BNE .x0 .t2 (.int64 (-14))⟩) := by
  decide

private theorem start_duart_z_step (env : MmioEnv 32) (hLive : DuartReadyLiveness env)
    (r : Nat) (st : MmioState 32)
    (_hle : r + 1 ≤ 4)
    (hPc : st.mach.pc = pc64 0x6000_0436#32)
    (hLayout : Bao1xMmioMemLayout st.mach.data.dmem)
    (hSram : SramMapped st.mach.data.dmem)
    (ht0 : st.mach.data.regs.get .t0 = HW_DUART_BASE)
    (ht1 : st.mach.data.regs.get .t1 = 0x5a#32)
    (ht2 : st.mach.data.regs.get .t2 = BitVec.ofNat 32 (r + 1))
    (hsp : st.mach.data.regs.get .sp = 0x611f_fffc#32) :
    ∃ n st3, Boot0Steps env n st st3 ∧
      st3.mach.pc = pc64 0x6000_0444#32 ∧
      Bao1xMmioMemLayout st3.mach.data.dmem ∧
      SramMapped st3.mach.data.dmem ∧
      st3.mach.data.regs.get .t0 = HW_DUART_BASE ∧
      st3.mach.data.regs.get .t1 = 0x5a#32 ∧
      st3.mach.data.regs.get .t2 = BitVec.ofNat 32 r ∧
      st3.mach.data.regs.get .sp = 0x611f_fffc#32 ∧
      MmioLogExtends st.mmioLog st3.mmioLog ∧
      HasMmioEvent st3.mmioLog (.write HW_DUART_BASE 0x5a#32 32) := by
  have hDec0 := start_duart_z_dec.1
  have hDec2 := start_duart_z_dec.2.1
  obtain ⟨st1, hStep0, hPc1, hD1, hR1, _, hLog1, _⟩ :=
    boot0Step_mmio_sw_ex (env := env) hLayout hPc hDec0
      (addr := HW_DUART_BASE) (val :=
        0x5a#32) (by rw [ht0]; decide) ht1 (by decide) (Or.inl (by decide))
  obtain ⟨kPoll, hkPoll⟩ := hLive st1.tick
  obtain ⟨nPoll, st2, hPoll, hPc2, hL2, hS2, ht0_2, ht1_2, ht2_2, hsp_2, hExt2⟩ :=
    start_duart_poll_loop env hLive kPoll st1 hkPoll
      (by rw [hPc1]; rfl) (hD1.symm ▸ hLayout) (hD1.symm ▸ hSram) (by rw [hR1]; exact ht0)
  obtain ⟨st3, hStep2, hPc3, hD3, hR3, _, hLog3, _⟩ :=
    boot0Step_addi_ex (env := env) hPc2 hDec2
  have hNextT2 : st3.mach.data.regs.get .t2 = BitVec.ofNat 32 r := by
    rw [hR3, regFile_get_set_eq _ .t2 (by decide), ht2_2, hR1, ht2]
    exact bv32_add_neg1_succ r
  have hT0_3 : st3.mach.data.regs.get .t0 = HW_DUART_BASE := by
    rw [hR3, regFile_get_set_ne _ .t2 .t0 (by decide)]; exact ht0_2
  have hT1_3 : st3.mach.data.regs.get .t1 = 0x5a#32 := by
    rw [hR3, regFile_get_set_ne _ .t2 .t1 (by decide), ht1_2, hR1]; exact ht1
  have hSp_3 : st3.mach.data.regs.get .sp = 0x611f_fffc#32 := by
    rw [hR3, regFile_get_set_ne _ .t2 .sp (by decide), hsp_2, hR1]; exact hsp
  have hEvZ : HasMmioEvent st3.mmioLog (.write HW_DUART_BASE 0x5a#32 32) := by
    rw [hLog3]; exact hasMmioEvent_of_extends hExt2 (by rw [hLog1]; exact List.mem_cons_self ..)
  have hExt03 : MmioLogExtends st.mmioLog st3.mmioLog := by
    rw [hLog3]; exact MmioLogExtends.trans ⟨[.write HW_DUART_BASE 0x5a#32 32], hLog1⟩ hExt2
  have hSteps02 : Boot0Steps env (nPoll + 1) st st2 := .step hStep0 hPoll
  have hSteps23 : Boot0Steps env 1 st2 st3 := .step hStep2 (.refl (cfg := bao1xCfg) st3)
  exact ⟨nPoll + 1 + 1, st3, boot0Steps_trans hSteps02 hSteps23,
    by rw [hPc3]; rfl, hD3.symm ▸ hL2, hD3.symm ▸ hS2, hT0_3, hT1_3, hNextT2, hSp_3, hExt03, hEvZ⟩

private theorem start_duart_z_loop (env : MmioEnv 32) (hLive : DuartReadyLiveness env) :
    ∀ (rem : Nat) (st : MmioState 32),
      0 < rem → rem ≤ 4 →
      st.mach.pc = pc64 0x6000_0436#32 →
      Bao1xMmioMemLayout st.mach.data.dmem →
      SramMapped st.mach.data.dmem →
      st.mach.data.regs.get .t0 = HW_DUART_BASE →
      st.mach.data.regs.get .t1 = 0x5a#32 →
      st.mach.data.regs.get .t2 = BitVec.ofNat 32 rem →
      st.mach.data.regs.get .sp = 0x611f_fffc#32 →
      ∃ n st', Boot0Steps env n st st' ∧
        st'.mach.pc = pc64 0x6000_0448#32 ∧
        Bao1xMmioMemLayout st'.mach.data.dmem ∧
        SramMapped st'.mach.data.dmem ∧
        st'.mach.data.regs.get .sp = 0x611f_fffc#32 ∧
        MmioLogExtends st.mmioLog st'.mmioLog ∧
        HasMmioEvent st'.mmioLog (.write HW_DUART_BASE 0x5a#32 32) := by
  intro rem
  induction rem with
  | zero => intro _ h0; omega
  | succ r ih =>
    intro st _ hle hPc hLayout hSram ht0 ht1 ht2 hsp
    obtain ⟨n1, st3, hSteps1, hPc3, hL3, hS3, ht0_3, ht1_3, ht2_3, hsp_3, hExt3, hEvZ⟩ :=
      start_duart_z_step env hLive r st hle hPc hLayout hSram ht0 ht1 ht2 hsp
    have hDec3 := start_duart_z_dec.2.2
    cases r with
    | zero =>
      have hCond : (0#32 != st3.mach.data.regs.get .t2) = false := by rw [ht2_3]; decide
      obtain ⟨st4, hStep3, hPc4, hD4, hR4, _, hLog4, _⟩ :=
        boot0Step_branch_ex (env := env) (st := st3) (pc := 0x6000_0444#32)
          (cond := false) (tgt :=
            0x6000_0436#32) hPc3 hDec3 ⟨hCond.symm, by decide⟩ (fun h => by cases h)
      have hStepsAll := boot0Steps_trans hSteps1 (.step hStep3 (.refl (cfg := bao1xCfg) st4))
      exact ⟨_, st4, hStepsAll, by rw [hPc4]; rfl, hD4.symm ▸ hL3, hD4.symm ▸ hS3,
        by rw [hR4]; exact hsp_3, by rw [hLog4]; exact hExt3, by rw [hLog4]; exact hEvZ⟩
    | succ r' =>
      have hCond : (0#32 != st3.mach.data.regs.get .t2) = true := by
        rw [ht2_3]; apply bne_iff_ne.mpr
        intro heq; have := congrArg BitVec.toNat heq
        rw [BitVec.toNat_ofNat] at this; simp at this; omega
      obtain ⟨st4, hStep3, hPc4, hD4, hR4, _, hLog4, _⟩ :=
        boot0Step_branch_ex (env := env) (st := st3) (pc := 0x6000_0444#32)
          (cond := true) (tgt :=
            0x6000_0436#32) hPc3 hDec3 ⟨hCond.symm, by decide⟩ (fun _ => by decide)
      obtain ⟨nRest, stEnd, hRest, hPcE, hLE, hSE, hSpE, hExtE, _⟩ :=
        ih st4 (Nat.succ_pos r') (by omega) (by rw [hPc4]; rfl) (hD4.symm ▸ hL3) (hD4.symm ▸ hS3)
          (by rw [hR4]; exact ht0_3) (by rw [hR4]; exact ht1_3) (by rw [hR4]; exact ht2_3)
            (by rw [hR4]; exact hsp_3)
      have hStepsAll := boot0Steps_trans hSteps1 (.step hStep3 hRest)
      exact ⟨_, stEnd, hStepsAll,
        hPcE, hLE, hSE, hSpE, hExt3.trans (by rw [← hLog4]; exact hExtE),
        hasMmioEvent_of_extends (by rw [← hLog4]; exact hExtE) hEvZ⟩

private theorem start_pre_exec :
    (symExecSteps 4 { pc := PC_START, regs := SymRegs.empty }).map
      (fun s => (s.pc, s.regs.get .t0, s.regs.get .t2, s.regs.get .a0)) =
      some (0x6000_040c#32, some 0x6100_0000#32, some 0x6120_0000#32, some 0x6120_0000#32) := by
  decide

private theorem start_duart_exec :
    (symExecSteps 10 { pc := 0x6000_0416#32, regs :=
      SymRegs.empty.set .a0 (some 0x6120_0000#32) }).map
      (fun s => (s.pc, s.regs.get .t0, s.regs.get .t1, s.regs.get .t2, s.regs.get .sp, s.emitted)) =
      some (0x6000_0436#32, some HW_DUART_BASE, some 0x5a#32, some 4#32, some 0x611f_fffc#32,
        [ .write (HW_DUART_BASE + 0x04#32) 0#32 32
        , .write (HW_DUART_BASE + 0x0c#32) 34#32 32
        , .write (HW_DUART_BASE + 0x04#32) 1#32 32 ]) := by
  rfl

private theorem start_end_exec :
    (symExecSteps 4 { pc := 0x6000_0448#32, regs :=
      SymRegs.empty.set .sp (some 0x611f_fffc#32) }).map
      (fun s => (s.pc, s.regs.get .sp, s.csrs)) =
      some (PC_RUST_ENTRY, some 0x611f_fffc#32, [(0x305#12, PC_ABORT)]) := by
  decide

/-- **Theorem 1 (`bao1xBoot0_entry_trampolines`, `<= std3`):**
Directly on `bao1x-boot0.img` under `Boot0Steps`:
1. Two steps from reset vector `0x6000_0000` jump `0x6000_0000 → 0x6000_0300 → 0x6000_0400`
(`PC_START`),
2. `_start` (`0x6000_0400`) zeroes all 2 MiB of Main SRAM (`0x6100_0000..0x6120_0000`), sets
   `sp = 0x611f_fffc`, initializes DUART (`CR=0, ETUC=34, CR=1`) and emits `'Z'` (`0x5a`),
   installs `mtvec = PC_ABORT` (`0x6000_045a`), and enters `rust_entry` (`0x6000_2bc2`)! -/
theorem bao1xBoot0_entry_trampolines (env : MmioEnv 32) (st0 : MmioState 32)
    (hPc0 : st0.mach.pc = pc64 PC_ENTRY_TRAMP0)
    (hLayout : Bao1xMmioMemLayout st0.mach.data.dmem)
    (hSram : SramMapped st0.mach.data.dmem)
    (hLive : DuartReadyLiveness env) :
    (∃ stStart, Boot0Steps env 2 st0 stStart ∧
      stStart.mach.pc = pc64 PC_START ∧
      stStart.mach.data.dmem = st0.mach.data.dmem ∧
      stStart.mmioLog = st0.mmioLog) ∧
    (∃ n stRust, Boot0Steps env n st0 stRust ∧
      stRust.mach.pc = pc64 PC_RUST_ENTRY ∧
      stRust.mach.data.regs.get .sp = 0x611f_fffc#32 ∧
      stRust.mach.data.csrs.mtvec = PC_ABORT ∧
      Bao1xMmioMemLayout stRust.mach.data.dmem ∧
      SramMapped stRust.mach.data.dmem ∧
      MmioLogExtends st0.mmioLog stRust.mmioLog ∧
      HasOrderedMmio stRust.mmioLog
        [ .write (HW_DUART_BASE + 0x04#32) 0#32 32
        , .write (HW_DUART_BASE + 0x0c#32) 34#32 32
        , .write (HW_DUART_BASE + 0x04#32) 1#32 32
        , .write HW_DUART_BASE 0x5a#32 32 ]) := by
  -- Part 1: 2-step trampoline `0x6000_0000 → 0x6000_0300 → 0x6000_0400`
  have hD0 : boot0FetchDecode PC_ENTRY_TRAMP0 = some (4, ⟨.JAL .x0 (.int64 0x300)⟩) := by decide
  have hD1 : boot0FetchDecode PC_ENTRY_TRAMP1 = some (4, ⟨.JAL .x0 (.int64 0x100)⟩) := by decide
  obtain ⟨stTr1, hS0, hPcTr1, hDTr1, _, _, hLogTr1, _⟩ :=
    boot0Step_jal_ex (env := env) hPc0 hD0 (tgt := PC_ENTRY_TRAMP1) (by decide) (by decide)
  obtain ⟨stStart, hS1, hPcStart, hDStart, _, _, hLogStart, _⟩ :=
    boot0Step_jal_ex (env := env) hPcTr1 hD1 (tgt := PC_START) (by decide) (by decide)
  have hSteps2 : Boot0Steps env 2 st0 stStart :=
    MmioByteSteps.step hS0 (MmioByteSteps.step hS1 (.refl (cfg := bao1xCfg) stStart))
  have hDStart0 : stStart.mach.data.dmem = st0.mach.data.dmem := hDStart.trans hDTr1
  have hLogStart0 : stStart.mmioLog = st0.mmioLog := hLogStart.trans hLogTr1
  refine ⟨⟨stStart, hSteps2, hPcStart, hDStart0, hLogStart0⟩, ?_⟩
  -- Part 2a: `_start` prologue `0x6000_0400..0x6000_040c` (4 steps)
  obtain ⟨symPre, stPre, hObsPre, hStepsPre, hLPre, hDPre, hMPre, hExtPre, _⟩ :=
    symRun_empty env 4 PC_START
      (fun s => (s.pc, s.regs.get .t0, s.regs.get .t2, s.regs.get .a0))
      (0x6000_040c#32, some 0x6100_0000#32, some 0x6120_0000#32, some 0x6120_0000#32)
      (st := stStart) hPcStart (hDStart0.symm ▸ hLayout) start_pre_exec
  have hPcPre : stPre.mach.pc = pc64 0x6000_040c#32 := by
    have hp : symPre.pc = 0x6000_040c#32 := congrArg Prod.fst hObsPre; rw [hMPre.1, hp]
  have ht0Pre : stPre.mach.data.regs.get .t0 = 0x6100_0000#32 :=
    symRegs_get_eq hMPre (congrArg (fun x => x.2.1) hObsPre)
  have ht2Pre : stPre.mach.data.regs.get .t2 = 0x6120_0000#32 :=
    symRegs_get_eq hMPre (congrArg (fun x => x.2.2.1) hObsPre)
  have ha0Pre : stPre.mach.data.regs.get .a0 = 0x6120_0000#32 :=
    symRegs_get_eq hMPre (congrArg (fun x => x.2.2.2) hObsPre)
  have hSramPre : SramMapped stPre.mach.data.dmem := hDPre ▸ hDStart0 ▸ hSram
  -- Part 2b: SRAM zero loop `0x6000_040c..0x6000_0416` (`0x80000` iterations)
  obtain ⟨stZero, hStepsZero, hPcZero, hLZero, hSZero, hA0Zero, hLogZero⟩ :=
    start_sram_zero_loop env 0x80000 stPre (Nat.le_refl _) hPcPre hLPre hSramPre
      ht0Pre ht2Pre ha0Pre (by decide)
  -- Part 2c: `sp` & DUART init `0x6000_0416..0x6000_0436` (10 steps)
  let symDuartIn : SymBlockState :=
    { pc := 0x6000_0416#32, regs := SymRegs.empty.set .a0 (some 0x6120_0000#32) }
  have hMDuartIn : symDuartIn.matches stZero :=
    ⟨hPcZero, SymRegs.set_agrees (SymRegs.empty_agrees _) .a0 _ _
      (fun _ h => by injection h with he; exact he.symm.trans hA0Zero.symm), fun _ h => by cases h⟩
  obtain ⟨symDuart, stDuart, _, hObsDuart, hStepsDuart, hLDuart, hDDuart, hMDuart, hExtDuart,
    hOrdDuart⟩ :=
    symRun env 10 symDuartIn
      (fun s => (s.pc, s.regs.get .t0, s.regs.get .t1, s.regs.get .t2, s.regs.get .sp, s.emitted))
      (0x6000_0436#32, some HW_DUART_BASE, some 0x5a#32, some 4#32, some 0x611f_fffc#32,
        [ .write (HW_DUART_BASE + 0x04#32) 0#32 32
        , .write (HW_DUART_BASE + 0x0c#32) 34#32 32
        , .write (HW_DUART_BASE + 0x04#32) 1#32 32 ])
      hLZero (fun _ h => by cases h) hMDuartIn trivial start_duart_exec
  have hPcDuart : stDuart.mach.pc = pc64 0x6000_0436#32 := by
    have hp : symDuart.pc = 0x6000_0436#32 := congrArg Prod.fst hObsDuart; rw [hMDuart.1, hp]
  have ht0Duart : stDuart.mach.data.regs.get .t0 = HW_DUART_BASE :=
    symRegs_get_eq hMDuart (congrArg (fun x => x.2.1) hObsDuart)
  have ht1Duart : stDuart.mach.data.regs.get .t1 = 0x5a#32 :=
    symRegs_get_eq hMDuart (congrArg (fun x => x.2.2.1) hObsDuart)
  have ht2Duart : stDuart.mach.data.regs.get .t2 = 4#32 :=
    symRegs_get_eq hMDuart (congrArg (fun x => x.2.2.2.1) hObsDuart)
  have hspDuart : stDuart.mach.data.regs.get .sp = 0x611f_fffc#32 :=
    symRegs_get_eq hMDuart (congrArg (fun x => x.2.2.2.2.1) hObsDuart)
  have hEmDuart : symDuart.emitted =
      [ .write (HW_DUART_BASE + 0x04#32) 0#32 32
      , .write (HW_DUART_BASE + 0x0c#32) 34#32 32
      , .write (HW_DUART_BASE + 0x04#32) 1#32 32 ] :=
    congrArg (fun x => x.2.2.2.2.2) hObsDuart
  have hSDuart : SramMapped stDuart.mach.data.dmem := hDDuart ▸ hSZero
  -- Part 2d: DUART `'Z'` print loop (`0x6000_0436..0x6000_0448`, 4 iterations)
  obtain ⟨nZ, stZ, hStepsZ, hPcZ, hLZ, hSZ, hSpZ, hExtZ, _⟩ :=
    start_duart_z_loop env hLive 4 stDuart (by decide) (Nat.le_refl _)
      hPcDuart hLDuart hSDuart ht0Duart ht1Duart ht2Duart hspDuart
  have hOrdZ : HasOrderedMmio stZ.mmioLog
      [ .write (HW_DUART_BASE + 0x04#32) 0#32 32
      , .write (HW_DUART_BASE + 0x0c#32) 34#32 32
      , .write (HW_DUART_BASE + 0x04#32) 1#32 32
      , .write HW_DUART_BASE 0x5a#32 32 ] := by
    have hDecZ0 := start_duart_z_dec.1
    obtain ⟨stZ1, hStepZ0, _, _, _, _, hLogZ1, _⟩ :=
      boot0Step_mmio_sw_ex (env := env) hLDuart hPcDuart hDecZ0
        (addr := HW_DUART_BASE) (val := 0x5a#32) (by rw [ht0Duart]; decide) ht1Duart
        (by decide) (Or.inl (by decide))
    match hStepsZ with
    | .refl _ =>
      have h1 := hPcZ; rw [hPcDuart] at h1
      have h2 := congrArg (fun p : Int64 => p.toBitVec.setWidth 32) h1
      rw [pc32_pc64, pc32_pc64] at h2; cases h2
    | @MmioByteSteps.step _ _ _ _ _ _ _ _ hA hRest =>
      have hEqA := MmioByteStep.deterministic hStepZ0 hA
      subst hEqA
      rw [hEmDuart] at hOrdDuart
      have hOrd1 : HasOrderedMmio stZ1.mmioLog
          ([ .write (HW_DUART_BASE + 0x04#32) 0#32 32
           , .write (HW_DUART_BASE + 0x0c#32) 34#32 32
           , .write (HW_DUART_BASE + 0x04#32) 1#32 32 ] ++ [.write HW_DUART_BASE 0x5a#32 32]) := by
        rw [hLogZ1]
        exact hasOrderedMmio_snoc_new (.write HW_DUART_BASE 0x5a#32 32) hOrdDuart
          (MmioLogExtends.refl _)
      obtain ⟨pfxR, hPfxR⟩ := MmioByteSteps.log_extends hRest
      exact hasOrderedMmio_of_extends ⟨pfxR, hPfxR⟩ hOrd1
  -- Part 2e: Install `mtvec = PC_ABORT` and jump to `PC_RUST_ENTRY` (`0x6000_0448..0x6000_0454`, 4
  -- steps)
  let symEndIn : SymBlockState :=
    { pc := 0x6000_0448#32, regs := SymRegs.empty.set .sp (some 0x611f_fffc#32) }
  have hMEndIn : symEndIn.matches stZ :=
    ⟨hPcZ, SymRegs.set_agrees (SymRegs.empty_agrees _) .sp _ _
      (fun _ h => by injection h with he; exact he.symm.trans hSpZ.symm), fun _ h => by cases h⟩
  obtain ⟨symEnd, stRust, _, hObsEnd, hStepsEnd, hLRust, hDRust, hMRust, hExtEnd, _⟩ :=
    symRun env 4 symEndIn
      (fun s => (s.pc, s.regs.get .sp, s.csrs))
      (PC_RUST_ENTRY, some 0x611f_fffc#32, [(0x305#12, PC_ABORT)])
      hLZ (fun _ h => by cases h) hMEndIn trivial start_end_exec
  have hPcRust : stRust.mach.pc = pc64 PC_RUST_ENTRY := by
    have hp : symEnd.pc = PC_RUST_ENTRY := congrArg Prod.fst hObsEnd; rw [hMRust.1, hp]
  have hSpRust : stRust.mach.data.regs.get .sp = 0x611f_fffc#32 :=
    symRegs_get_eq hMRust (congrArg (fun x => x.2.1) hObsEnd)
  have hCsrsEnd : symEnd.csrs = [(0x305#12, PC_ABORT)] := congrArg (fun x => x.2.2) hObsEnd
  have hMtvec : stRust.mach.data.csrs.mtvec = PC_ABORT :=
    symCsrs_read_eq (csr := 0x305#12) hMRust (by rw [hCsrsEnd]; exact List.mem_cons_self ..)
  have hSRust : SramMapped stRust.mach.data.dmem := hDRust ▸ hSZ
  have hTotalSteps :=
    boot0Steps_trans
      (boot0Steps_trans
        (boot0Steps_trans
          (boot0Steps_trans
            (boot0Steps_trans hSteps2 hStepsPre) hStepsZero)
          hStepsDuart)
        hStepsZ)
      hStepsEnd
  have hExtAll : MmioLogExtends st0.mmioLog stRust.mmioLog := by
    have hE0 : MmioLogExtends st0.mmioLog stStart.mmioLog := ⟨[], by simp [hLogStart0]⟩
    have hE2 : MmioLogExtends stPre.mmioLog stZero.mmioLog := ⟨[], by simp [hLogZero]⟩
    exact ((((hE0.trans hExtPre).trans hE2).trans hExtDuart).trans hExtZ).trans hExtEnd
  exact ⟨_, stRust, hTotalSteps, hPcRust, hSpRust, hMtvec,
    hLRust, hSRust, hExtAll, hasOrderedMmio_of_extends hExtEnd hOrdZ⟩

/-! ## 3. Theorem 2: `abort` (`0x6000_045a`/`0x6000_0484`), `_resume_context` Halt, & ALL 20
`die_no_std` 17-Copy Sleds -/

/-- Exact list of all `20` `die_no_std` glitch-hardened 17-copy self-loop base PCs in
`bao1x-boot0.img`. -/
@[expose] def dieNoStdSelfLoopBases : List (BitVec 32) :=
  [ 0x6000_07e4#32, 0x6000_0cce#32, 0x6000_0e3e#32, 0x6000_21ae#32
  , 0x6000_280c#32, 0x6000_294e#32, 0x6000_2a84#32, 0x6000_2b9e#32
  , 0x6000_32ce#32, 0x6000_3af2#32, 0x6000_4826#32, 0x6000_5a82#32
  , 0x6000_5e60#32, 0x6000_5ff6#32, 0x6000_6110#32, 0x6000_622a#32
  , 0x6000_6344#32, 0x6000_68c6#32, 0x6000_976a#32, 0x6000_a428#32 ]

/-- Post-`mret` fallback halt PC (`loop {}`) in `_resume_context`. -/
def PC_RESUME_CONTEXT_HALT : BitVec 32 := 0x6000_236c#32

/-- Exact 17 compressed `c.j <base>` halfwords forming every `die_no_std` glitch-hardened sled. -/
def dieSledHalfword (k : Nat) : BitVec 16 :=
  match k with
  | 0  => 0xa001#16 | 1  => 0xbffd#16 | 2  => 0xbff5#16 | 3  => 0xbfed#16
  | 4  => 0xbfe5#16 | 5  => 0xbfdd#16 | 6  => 0xbfd5#16 | 7  => 0xbfcd#16
  | 8  => 0xbfc5#16 | 9  => 0xb7fd#16 | 10 => 0xb7f5#16 | 11 => 0xb7ed#16
  | 12 => 0xb7e5#16 | 13 => 0xb7dd#16 | 14 => 0xb7d5#16 | 15 => 0xb7cd#16
  | _  => 0xb7c5#16

private theorem dieSledHalfword_decode : ∀ (j : Nat), j < 17 →
    ((dieSledHalfword j).extractLsb' 0 2 == 3#2) = false ∧
    Kraken.RISCV.decode16 .RV32 (dieSledHalfword j) =
      some ⟨.JAL .x0 (.int64 (Int64.ofInt (-(2 * j : Int))))⟩ := by
  intro j hj
  match j with
  | 0  => exact ⟨rfl, rfl⟩
  | 1  => exact ⟨rfl, rfl⟩
  | 2  => exact ⟨rfl, rfl⟩
  | 3  => exact ⟨rfl, rfl⟩
  | 4  => exact ⟨rfl, rfl⟩
  | 5  => exact ⟨rfl, rfl⟩
  | 6  => exact ⟨rfl, rfl⟩
  | 7  => exact ⟨rfl, rfl⟩
  | 8  => exact ⟨rfl, rfl⟩
  | 9  => exact ⟨rfl, rfl⟩
  | 10 => exact ⟨rfl, rfl⟩
  | 11 => exact ⟨rfl, rfl⟩
  | 12 => exact ⟨rfl, rfl⟩
  | 13 => exact ⟨rfl, rfl⟩
  | 14 => exact ⟨rfl, rfl⟩
  | 15 => exact ⟨rfl, rfl⟩
  | 16 => exact ⟨rfl, rfl⟩
  | _ + 17 => omega

private def checkDieSledBytesGen (r16 : Nat → BitVec 16) (base : BitVec 32) : Bool :=
  decide (BOOT0_START.toNat ≤ base.toNat ∧
          base.toNat + 34 ≤ BOOT0_START.toNat + bao1xBoot0Size ∧
          base.toNat % 2 = 0) &&
  (List.range 17).all (fun k =>
    r16 (base.toNat - BOOT0_START.toNat + 2 * k) == dieSledHalfword k)

private theorem dieNoStdSelfLoopBases_verified :
    dieNoStdSelfLoopBases.all (checkDieSledBytesGen boot0U16At) = true := by
  decide

private theorem fetchDecodeFast_of_u16 (r16 : Nat → BitVec 16) (r32 : Nat → BitVec 32)
    {pc : BitVec 32} {h : BitVec 16} {ins : Instr}
    (hLo : BOOT0_START.toNat ≤ pc.toNat)
    (hHi : pc.toNat + 2 ≤ BOOT0_START.toNat + bao1xBoot0Size)
    (hAl : pc.toNat % 2 = 0)
    (hU16 : r16 (pc.toNat - BOOT0_START.toNat) = h)
    (hC : (h.extractLsb' 0 2 == 3#2) = false)
    (hDec16 : Kraken.RISCV.decode16 .RV32 h = some ins) :
    fetchDecodeFast r16 r32 pc = some (2, ins) := by
  unfold fetchDecodeFast
  have hCond : BOOT0_START.toNat ≤ pc.toNat ∧ pc.toNat < BOOT0_START.toNat + bao1xBoot0Size ∧
    pc.toNat % 2 = 0 :=
    ⟨hLo, by omega, hAl⟩
  have h2 : pc.toNat - BOOT0_START.toNat + 2 ≤ bao1xBoot0Size := by omega
  rw [ite_eq_left hCond, ite_eq_left h2, hU16]
  simp only [hC, Bool.false_eq_true, ↓reduceIte, hDec16, Option.map_some]

private theorem dieSled_add_neg_eq (base : BitVec 32) (n : Nat) (hnLt : n < 2 ^ 32) :
    base + BitVec.ofNat 32 n + (Int64.ofInt (-(n : Int))).toBitVec.setWidth 32 = base := by
  have hSum64 : BitVec.ofInt 64 (-(n : Int)) + BitVec.ofNat 64 n = 0#64 := by
    rw [← BitVec.ofInt_natCast, ← BitVec.ofInt_add]
    have : (-(n : Int)) + (n : Int) = 0 := by omega
    rw [this]; rfl
  have hSum32 : BitVec.ofNat 32 n + (Int64.ofInt (-(n : Int))).toBitVec.setWidth 32 = 0#32 := by
    have hTrunc : (BitVec.ofInt 64 (-(n : Int)) + BitVec.ofNat 64 n).setWidth 32 = 0#32 := by
      rw [hSum64]; rfl
    rw [BitVec.add_comm, ← hTrunc]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_setWidth,
        BitVec.toNat_add, Int64.toBitVec_ofInt, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    have hn32 : n % 2 ^ 32 = n := Nat.mod_eq_of_lt hnLt
    have hn64 : n % 2 ^ 64 = n := Nat.mod_eq_of_lt (Nat.lt_trans hnLt (by decide))
    rw [hn32, hn64, Nat.mod_mod_of_dvd _ (by decide : 2 ^ 32 ∣ 2 ^ 64)]
    exact Nat.mod_add_mod _ _ _
  rw [BitVec.add_assoc, hSum32, BitVec.add_zero]

private theorem dieSled_copy_trapped_gen (r16 : Nat → BitVec 16) (r32 : Nat → BitVec 32)
    (hEqDec : ∀ pc, fetchDecodeFast r16 r32 pc = boot0FetchDecode pc)
    {env : MmioEnv 32} {st : MmioState 32} {base : BitVec 32}
    (hChk : checkDieSledBytesGen r16 base = true) (k : Fin 17)
    (hPc : st.mach.pc = pc64 (base + BitVec.ofNat 32 (2 * k.val))) :
    TrappedInBoot0 env st := by
  unfold checkDieSledBytesGen at hChk
  have h1 := (Bool.and_eq_true _ _).mp hChk
  have hBounds := of_decide_eq_true h1.1
  have hU16 : ∀ j < 17, r16 (base.toNat - BOOT0_START.toNat + 2 * j) = dieSledHalfword j :=
    fun j hj => beq_iff_eq.mp (List.all_eq_true.mp h1.2 j (List.mem_range.mpr hj))
  have hBaseIn : InBoot0Rom base := ⟨hBounds.1, by omega⟩
  have hDec0 : boot0FetchDecode base = some (2, ⟨.JAL .x0 (.int64 0)⟩) := by
    have h0 := dieSledHalfword_decode 0 (by decide)
    have hZ : Int64.ofInt (-(2 * (0 : Nat) : Int)) = 0 := by decide
    rw [hZ] at h0
    have hU0 : r16 (base.toNat - BOOT0_START.toNat) = dieSledHalfword 0 := by
      have hu := hU16 0 (by decide)
      rw [Nat.mul_zero, Nat.add_zero] at hu
      exact hu
    rw [← hEqDec base]
    exact fetchDecodeFast_of_u16 r16 r32 hBounds.1 (by omega) hBounds.2.2 hU0 h0.1 h0.2
  cases hk : k.val with
  | zero =>
    have hZeroAdd : base + BitVec.ofNat 32 (2 * 0) = base := by
      rw [Nat.mul_zero]; exact BitVec.add_zero base
    have hPc0 : st.mach.pc = pc64 base := by rw [hk, hZeroAdd] at hPc; exact hPc
    exact trappedInBoot0_of_selfLoop hPc0 hBaseIn hBounds.2.2 hDec0
  | succ j =>
    have hj : j < 16 := by omega
    let n : Nat := 2 * (j + 1)
    have hPcJ : st.mach.pc = pc64 (base + BitVec.ofNat 32 n) := by rw [hk] at hPc; exact hPc
    have hOffNW : base.toNat + n < 2 ^ 32 := by
      have : BOOT0_START.toNat + bao1xBoot0Size = 0x6001_6c70 := by decide
      omega
    have hSumNat : (base + BitVec.ofNat 32 n).toNat = base.toNat + n :=
      bv32_add_ofNat_toNat hOffNW
    have hInJ : InBoot0Rom (base + BitVec.ofNat 32 n) := by
      rw [InBoot0Rom, hSumNat]; exact ⟨by omega, by omega⟩
    have hDecJ : boot0FetchDecode (base + BitVec.ofNat 32 n) =
        some (2, ⟨.JAL .x0 (.int64 (Int64.ofInt (-(n : Int))))⟩) := by
      have hDj := dieSledHalfword_decode (j + 1) (by omega)
      have hIntEq : (-(2 * ((j + 1 : Nat) : Int))) = -(n : Int) := by dsimp [n]
      rw [hIntEq] at hDj
      have hSubEq : (base + BitVec.ofNat 32 n).toNat - BOOT0_START.toNat =
          base.toNat - BOOT0_START.toNat + 2 * (j + 1) := by
        rw [hSumNat]; omega
      rw [← hEqDec _]
      exact fetchDecodeFast_of_u16 r16 r32 (by rw [hSumNat]; omega) (by rw [hSumNat]; omega)
        (by rw [hSumNat]; omega) (by rw [hSubEq]; exact hU16 (j + 1) (by omega)) hDj.1 hDj.2
    have hTgtEq := dieSled_add_neg_eq base n (by omega)
    obtain ⟨stNext, hStep, hPcNext, _, _, _, _, _⟩ :=
      boot0Step_jal_ex (env := env) hPcJ hDecJ hTgtEq hBounds.2.2
    have hTrap0 : TrappedInBoot0 env stNext :=
      trappedInBoot0_of_selfLoop hPcNext hBaseIn hBounds.2.2 hDec0
    exact trappedInBoot0_of_step (by unfold pc32; rw [hPcJ, pc32_pc64]; exact hInJ) hStep hTrap0

private theorem dieSled_copy_trapped {env : MmioEnv 32} {st : MmioState 32}
    {base : BitVec 32} (hMem : base ∈ dieNoStdSelfLoopBases) (k : Fin 17)
    (hPc : st.mach.pc = pc64 (base + BitVec.ofNat 32 (2 * k.val))) :
    TrappedInBoot0 env st :=
  dieSled_copy_trapped_gen boot0U16At boot0U32At (fun _ => rfl)
    (List.all_eq_true.mp dieNoStdSelfLoopBases_verified base hMem) k hPc

/-- Unconditional trap invariant for `abort` (`0x6000_045a..0x6000_0484`): holds for ALL `env`! -/
private def AbortTrapInv (st : MmioState 32) : Prop :=
  Bao1xMmioMemLayout st.mach.data.dmem ∧
  ((st.mach.pc = pc64 0x6000_045a#32) ∨
   (st.mach.pc = pc64 0x6000_045e#32 ∧ st.mach.data.regs.get .t0 = HW_DUART_BASE) ∨
   (st.mach.pc = pc64 0x6000_0462#32 ∧ st.mach.data.regs.get .t0 = HW_DUART_BASE) ∨
   (st.mach.pc = pc64 0x6000_0466#32 ∧ st.mach.data.regs.get .t0 = HW_DUART_BASE) ∨
   (st.mach.pc = pc64 0x6000_046a#32 ∧ st.mach.data.regs.get .t0 = HW_DUART_BASE) ∨
   (st.mach.pc = pc64 0x6000_046e#32 ∧ st.mach.data.regs.get .t0 = HW_DUART_BASE) ∨
   (st.mach.pc = pc64 0x6000_0472#32 ∧ st.mach.data.regs.get .t0 = HW_DUART_BASE) ∨
   (st.mach.pc = pc64 0x6000_0474#32 ∧ st.mach.data.regs.get .t0 = HW_DUART_BASE) ∨
   (st.mach.pc = pc64 0x6000_0478#32 ∧ st.mach.data.regs.get .t0 = HW_DUART_BASE) ∨
   (st.mach.pc = pc64 0x6000_047a#32 ∧ st.mach.data.regs.get .t0 = HW_DUART_BASE) ∨
   (st.mach.pc = pc64 0x6000_047e#32 ∧ st.mach.data.regs.get .t0 = HW_DUART_BASE) ∨
   (st.mach.pc = pc64 0x6000_0480#32 ∧ st.mach.data.regs.get .t0 = HW_DUART_BASE) ∨
   (st.mach.pc = pc64 0x6000_0484#32))

private theorem abortTrapInv_inRom (st : MmioState 32) (h : AbortTrapInv st) : InBoot0Rom
  (pc32 st) := by
  rcases h.2 with h0 | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ |
    ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | h0
  all_goals (unfold pc32 InBoot0Rom; rw [h0, pc32_pc64]; decide)

private theorem abortTrapInv_step (env : MmioEnv 32) (s s' : MmioState 32)
    (hInv : AbortTrapInv s) (hStep : Boot0Step env s s') : AbortTrapInv s' := by
  have hLayout := hInv.1
  rcases hInv.2 with hPc | ⟨hPc, ht0⟩ | ⟨hPc, ht0⟩ | ⟨hPc, ht0⟩ | ⟨hPc, ht0⟩ | ⟨hPc, ht0⟩ |
    ⟨hPc, ht0⟩ | ⟨hPc, ht0⟩ | ⟨hPc, ht0⟩ | ⟨hPc, ht0⟩ | ⟨hPc, ht0⟩ | ⟨hPc, ht0⟩ | hPc
  · -- 0x6000_045a: lui t0, 0x40042
    have hDec : boot0FetchDecode 0x6000_045a#32 = some (4, ⟨.LUI .t0 (.int64 0x40042)⟩) := by decide
    obtain ⟨s1, hs, hPc1, hD1, hR1, _, _, _⟩ := boot0Step_lui_ex (env := env) hPc hDec
    have hEq := MmioByteStep.deterministic hs hStep; subst hEq
    refine ⟨hD1.symm ▸ hLayout, Or.inr (Or.inl ⟨by rw [hPc1]; rfl, ?_⟩)⟩
    rw [hR1, regFile_get_set_eq _ .t0 (by decide)]; decide
  · -- 0x6000_045e: addi t1, zero, 117
    have hDec : boot0FetchDecode 0x6000_045e#32 = some (4, ⟨.ADDI .t1 .x0 (.int64 117)⟩) := by
      decide
    obtain ⟨s1, hs, hPc1, hD1, hR1, _, _, _⟩ := boot0Step_addi_ex (env := env) hPc hDec
    have hEq := MmioByteStep.deterministic hs hStep; subst hEq
    exact ⟨hD1.symm ▸ hLayout, Or.inr (Or.inr (Or.inl ⟨by rw [hPc1]; rfl,
      by rw [hR1, regFile_get_set_ne _ .t1 .t0 (by decide)]; exact ht0⟩))⟩
  · -- 0x6000_0462: addi t2, zero, 1024
    have hDec : boot0FetchDecode 0x6000_0462#32 = some (4, ⟨.ADDI .t2 .x0 (.int64 1024)⟩) := by
      decide
    obtain ⟨s1, hs, hPc1, hD1, hR1, _, _, _⟩ := boot0Step_addi_ex (env := env) hPc hDec
    have hEq := MmioByteStep.deterministic hs hStep; subst hEq
    exact ⟨hD1.symm ▸ hLayout, Or.inr (Or.inr (Or.inr (Or.inl ⟨by rw [hPc1]; rfl,
      by rw [hR1, regFile_get_set_ne _ .t2 .t0 (by decide)]; exact ht0⟩)))⟩
  · -- 0x6000_0466: sw t1, 0(t0)
    have hDec : boot0FetchDecode 0x6000_0466#32 =
      some (4, ⟨.SW .t1 { base := .t0, offset := .int64 0 }⟩) := by decide
    obtain ⟨s1, hs, hPc1, hD1, hR1, _, _, _⟩ := boot0Step_mmio_sw_ex (env := env) hLayout hPc hDec
      (addr := HW_DUART_BASE) (by rw [ht0]; decide) rfl (by decide) (Or.inl (by decide))
    have hEq := MmioByteStep.deterministic hs hStep; subst hEq
    exact ⟨hD1.symm ▸ hLayout,
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by rw [hPc1]; rfl, by rw [hR1]; exact ht0⟩))))⟩
  · -- 0x6000_046a: lw t3, 8(t0)
    have hDec : boot0FetchDecode 0x6000_046a#32 =
      some (4, ⟨.LW .t3 { base := .t0, offset := .int64 8 }⟩) := by decide
    obtain ⟨s1, hs, hPc1, hD1, hR1, _, _, _⟩ := boot0Step_mmio_lw_ex (env := env) hLayout hPc hDec
      (addr := HW_DUART_BASE + 8#32) (by rw [ht0]; decide) (by decide) (Or.inl (by decide))
    have hEq := MmioByteStep.deterministic hs hStep; subst hEq
    exact ⟨hD1.symm ▸ hLayout, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by rw [hPc1]; rfl,
      by rw [hR1, regFile_get_set_ne _ .t3 .t0 (by decide)]; exact ht0⟩)))))⟩
  · -- 0x6000_046e: bne zero, t3, 0x6000_046a
    have hDec : boot0FetchDecode 0x6000_046e#32 = some (4, ⟨.BNE .x0 .t3 (.int64 (-4))⟩) := by
      decide
    obtain ⟨s1, hs, hPc1, hD1, hR1, _, _, _⟩ := boot0Step_branch_ex (env := env) hPc hDec
      (cond := (0#32 != s.mach.data.regs.get .t3)) (tgt :=
        0x6000_046a#32) ⟨rfl, by decide⟩ (fun _ => by decide)
    have hEq := MmioByteStep.deterministic hs hStep; subst hEq
    cases hC : (0#32 != s.mach.data.regs.get .t3)
    · rw [hC] at hPc1
      exact ⟨hD1.symm ▸ hLayout,
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by rw [hPc1]; rfl,
          by rw [hR1]; exact ht0⟩))))))⟩
    · rw [hC] at hPc1
      exact ⟨hD1.symm ▸ hLayout,
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by rw [hPc1]; rfl, by rw [hR1]; exact ht0⟩))))⟩
  · -- 0x6000_0472: c.lui t3, 0x1
    have hDec : boot0FetchDecode 0x6000_0472#32 = some (2, ⟨.LUI .t3 (.int64 1)⟩) := by decide
    obtain ⟨s1, hs, hPc1, hD1, hR1, _, _, _⟩ := boot0Step_lui_ex (env := env) hPc hDec
    have hEq := MmioByteStep.deterministic hs hStep; subst hEq
    exact ⟨hD1.symm ▸ hLayout,
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by rw [hPc1]; rfl,
      by rw [hR1, regFile_get_set_ne _ .t3 .t0 (by decide)]; exact ht0⟩)))))))⟩
  · -- 0x6000_0474: addi t3, t3, -96
    have hDec : boot0FetchDecode 0x6000_0474#32 = some (4, ⟨.ADDI .t3 .t3 (.int64 (-96))⟩) := by
      decide
    obtain ⟨s1, hs, hPc1, hD1, hR1, _, _, _⟩ := boot0Step_addi_ex (env := env) hPc hDec
    have hEq := MmioByteStep.deterministic hs hStep; subst hEq
    exact ⟨hD1.symm ▸ hLayout,
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by rw [hPc1]; rfl,
      by rw [hR1, regFile_get_set_ne _ .t3 .t0 (by decide)]; exact ht0⟩))))))))⟩
  · -- 0x6000_0478: c.addi t3, -1
    have hDec : boot0FetchDecode 0x6000_0478#32 = some (2, ⟨.ADDI .t3 .t3 (.int64 (-1))⟩) := by
      decide
    obtain ⟨s1, hs, hPc1, hD1, hR1, _, _, _⟩ := boot0Step_addi_ex (env := env) hPc hDec
    have hEq := MmioByteStep.deterministic hs hStep; subst hEq
    exact ⟨hD1.symm ▸ hLayout,
      Or.inr
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by rw [hPc1]; rfl,
      by rw [hR1, regFile_get_set_ne _ .t3 .t0 (by decide)]; exact ht0⟩)))))))))⟩
  · -- 0x6000_047a: bne zero, t3, 0x6000_0478
    have hDec : boot0FetchDecode 0x6000_047a#32 = some (4, ⟨.BNE .x0 .t3 (.int64 (-2))⟩) := by
      decide
    obtain ⟨s1, hs, hPc1, hD1, hR1, _, _, _⟩ := boot0Step_branch_ex (env := env) hPc hDec
      (cond := (0#32 != s.mach.data.regs.get .t3)) (tgt :=
        0x6000_0478#32) ⟨rfl, by decide⟩ (fun _ => by decide)
    have hEq := MmioByteStep.deterministic hs hStep; subst hEq
    cases hC : (0#32 != s.mach.data.regs.get .t3)
    · rw [hC] at hPc1
      exact ⟨hD1.symm ▸ hLayout,
        Or.inr
          (Or.inr
            (Or.inr
              (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by rw [hPc1]; rfl,
                by rw [hR1]; exact ht0⟩))))))))))⟩
    · rw [hC] at hPc1
      exact ⟨hD1.symm ▸ hLayout,
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by rw [hPc1]; rfl,
          by rw [hR1]; exact ht0⟩))))))))⟩
  · -- 0x6000_047e: c.addi t2, -1
    have hDec : boot0FetchDecode 0x6000_047e#32 = some (2, ⟨.ADDI .t2 .t2 (.int64 (-1))⟩) := by
      decide
    obtain ⟨s1, hs, hPc1, hD1, hR1, _, _, _⟩ := boot0Step_addi_ex (env := env) hPc hDec
    have hEq := MmioByteStep.deterministic hs hStep; subst hEq
    exact ⟨hD1.symm ▸ hLayout,
      Or.inr
        (Or.inr
          (Or.inr
            (Or.inr
              (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by rw [hPc1]; rfl,
      by rw [hR1, regFile_get_set_ne _ .t2 .t0 (by decide)]; exact ht0⟩)))))))))))⟩
  · -- 0x6000_0480: bne zero, t2, 0x6000_0466
    have hDec : boot0FetchDecode 0x6000_0480#32 = some (4, ⟨.BNE .x0 .t2 (.int64 (-26))⟩) := by
      decide
    obtain ⟨s1, hs, hPc1, hD1, hR1, _, _, _⟩ := boot0Step_branch_ex (env := env) hPc hDec
      (cond := (0#32 != s.mach.data.regs.get .t2)) (tgt :=
        0x6000_0466#32) ⟨rfl, by decide⟩ (fun _ => by decide)
    have hEq := MmioByteStep.deterministic hs hStep; subst hEq
    cases hC : (0#32 != s.mach.data.regs.get .t2)
    · rw [hC] at hPc1
      exact ⟨hD1.symm ▸ hLayout,
        Or.inr
          (Or.inr
            (Or.inr
              (Or.inr
                (Or.inr
                  (Or.inr
                    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by rw [hPc1]; rfl))))))))))))⟩
    · rw [hC] at hPc1
      exact ⟨hD1.symm ▸ hLayout,
        Or.inr (Or.inr (Or.inr (Or.inl ⟨by rw [hPc1]; rfl, by rw [hR1]; exact ht0⟩)))⟩
  · -- 0x6000_0484: c.j 0x6000_0484
    have hDec : boot0FetchDecode 0x6000_0484#32 = some (2, ⟨.JAL .x0 (.int64 0)⟩) := by decide
    obtain ⟨s1, hs, hPc1, hD1, _, _, _, _⟩ :=
      boot0Step_jal_ex (env := env) hPc hDec (tgt := 0x6000_0484#32) (by decide) (by decide)
    have hEq := MmioByteStep.deterministic hs hStep; subst hEq
    exact ⟨hD1.symm ▸ hLayout,
      Or.inr
        (Or.inr
          (Or.inr
            (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hPc1)))))))))))⟩

private theorem abortTrapInv_steps (env : MmioEnv 32) :
    ∀ (k : Nat) (a b : MmioState 32), AbortTrapInv a → Boot0Steps env k a b → AbortTrapInv b
  | 0, _, _, ha, .refl _ => ha
  | k + 1, a, b, ha, @MmioByteSteps.step _ _ _ _ _ _ s1 _ h1 hRest =>
      abortTrapInv_steps env k s1 b (abortTrapInv_step env a s1 ha h1) hRest

private theorem abortTrapInv_trapped (env : MmioEnv 32) (st : MmioState 32) (h : AbortTrapInv st) :
    TrappedInBoot0 env st :=
  ⟨abortTrapInv_inRom st h, fun m st' hSteps =>
    abortTrapInv_inRom st' (abortTrapInv_steps env m st st' h hSteps)⟩

private theorem abort_duart_poll_loop (env : MmioEnv 32) (_hLive : DuartReadyLiveness env) :
    ∀ (k : Nat) (st : MmioState 32),
      env.mmioRead (st.tick + 2 * k) (HW_DUART_BASE + 8#32) 32 = 0#32 →
      st.mach.pc = pc64 0x6000_046a#32 →
      Bao1xMmioMemLayout st.mach.data.dmem →
      st.mach.data.regs.get .t0 = HW_DUART_BASE →
      ∃ n st', Boot0Steps env n st st' ∧
        st'.mach.pc = pc64 0x6000_0472#32 ∧
        Bao1xMmioMemLayout st'.mach.data.dmem ∧
        st'.mach.data.regs.get .t0 = HW_DUART_BASE ∧
        st'.mach.data.regs.get .t1 = st.mach.data.regs.get .t1 ∧
        st'.mach.data.regs.get .t2 = st.mach.data.regs.get .t2 ∧
        MmioLogExtends st.mmioLog st'.mmioLog := by
  intro k
  induction k with
  | zero =>
    intro st h0 hPc hLayout ht0
    have hDec0 : boot0FetchDecode 0x6000_046a#32 =
      some (4, ⟨.LW .t3 { base := .t0, offset := .int64 8 }⟩) := by decide
    have hDec1 : boot0FetchDecode 0x6000_046e#32 = some (4, ⟨.BNE .x0 .t3 (.int64 (-4))⟩) := by
      decide
    have hStep0 := boot0Step_mmio_lw (env := env) hLayout hPc hDec0
      (addr := HW_DUART_BASE + 8#32) (by rw [ht0]; decide) (by decide) (Or.inl (by decide))
    let rv := env.mmioRead st.tick (HW_DUART_BASE + 8#32) 32
    let st1 : MmioState 32 :=
      { mach := ⟨{ st.mach.data with
                    regs := st.mach.data.regs.set .t3 rv
                    csrs := { st.mach.data.csrs with mip := env.extMip st.tick } },
                 pc64 (0x6000_046a#32 + BitVec.ofNat 32 4)⟩
      , mmioLog := .read (HW_DUART_BASE + 8#32) rv 32 :: st.mmioLog
      , tick := st.tick + 1 }
    have hRv0 : rv = 0#32 := by simpa [rv] using h0
    have hCond : (st1.mach.data.regs.get .x0 != st1.mach.data.regs.get .t3) = false := by
      change (0#32 != rv) = false; rw [hRv0]; decide
    have hStep1 := boot0Step_branch (env := env) (st := st1) (pc := 0x6000_046e#32)
      (cond := false) (tgt :=
        0x6000_046a#32) rfl hDec1 ⟨hCond.symm, by decide⟩ (fun h => by cases h)
    exact ⟨2, _, .step hStep0 (.step hStep1 (.refl (cfg := bao1xCfg) _)),
      rfl, hLayout, ht0, rfl, rfl, ⟨[_], rfl⟩⟩
  | succ k' ih =>
    intro st hk hPc hLayout ht0
    have hDec0 : boot0FetchDecode 0x6000_046a#32 =
      some (4, ⟨.LW .t3 { base := .t0, offset := .int64 8 }⟩) := by decide
    have hDec1 : boot0FetchDecode 0x6000_046e#32 = some (4, ⟨.BNE .x0 .t3 (.int64 (-4))⟩) := by
      decide
    have hStep0 := boot0Step_mmio_lw (env := env) hLayout hPc hDec0
      (addr := HW_DUART_BASE + 8#32) (by rw [ht0]; decide) (by decide) (Or.inl (by decide))
    let rv := env.mmioRead st.tick (HW_DUART_BASE + 8#32) 32
    let st1 : MmioState 32 :=
      { mach := ⟨{ st.mach.data with
                    regs := st.mach.data.regs.set .t3 rv
                    csrs := { st.mach.data.csrs with mip := env.extMip st.tick } },
                 pc64 (0x6000_046a#32 + BitVec.ofNat 32 4)⟩
      , mmioLog := .read (HW_DUART_BASE + 8#32) rv 32 :: st.mmioLog
      , tick := st.tick + 1 }
    by_cases hZero : rv = 0#32
    · have hCond : (st1.mach.data.regs.get .x0 != st1.mach.data.regs.get .t3) = false := by
        change (0#32 != rv) = false; rw [hZero]; decide
      have hStep1 := boot0Step_branch (env := env) (st := st1) (pc := 0x6000_046e#32)
        (cond := false) (tgt :=
          0x6000_046a#32) rfl hDec1 ⟨hCond.symm, by decide⟩ (fun h => by cases h)
      exact ⟨2, _, .step hStep0 (.step hStep1 (.refl (cfg := bao1xCfg) _)),
        rfl, hLayout, ht0, rfl, rfl, ⟨[_], rfl⟩⟩
    · have hCond : (st1.mach.data.regs.get .x0 != st1.mach.data.regs.get .t3) = true := by
        change (0#32 != rv) = true; exact bne_iff_ne.mpr (Ne.symm hZero)
      have hStep1 := boot0Step_branch (env := env) (st := st1) (pc := 0x6000_046e#32)
        (cond := true) (tgt :=
          0x6000_046a#32) rfl hDec1 ⟨hCond.symm, by decide⟩ (fun _ => by decide)
      let st2 : MmioState 32 :=
        { mach :=
          ⟨{ st1.mach.data with csrs := { st1.mach.data.csrs with mip := env.extMip st1.tick } },
                   pc64 (if true then 0x6000_046a#32 else 0x6000_046e#32 + BitVec.ofNat 32 4)⟩
        , mmioLog := st1.mmioLog
        , tick := st1.tick + 1 }
      have hk' : env.mmioRead (st2.tick + 2 * k') (HW_DUART_BASE + 8#32) 32 = 0#32 := by
        simpa [st2, st1, Nat.mul_succ, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hk
      obtain ⟨n, st', hRest, hPc', hL', ht0', ht1', ht2', hExt'⟩ := ih st2 hk' rfl hLayout ht0
      exact ⟨n + 2, st', .step hStep0 (.step hStep1 hRest),
        hPc', hL', ht0', ht1', ht2', MmioLogExtends.trans ⟨[_], rfl⟩ hExt'⟩

private theorem abort_delay_loop (env : MmioEnv 32) :
    ∀ (d : Nat) (st : MmioState 32),
      0 < d → d ≤ 4000 →
      st.mach.pc = pc64 0x6000_0478#32 →
      Bao1xMmioMemLayout st.mach.data.dmem →
      st.mach.data.regs.get .t3 = BitVec.ofNat 32 d →
      ∃ st', Boot0Steps env (2 * d) st st' ∧
        st'.mach.pc = pc64 0x6000_047e#32 ∧
        Bao1xMmioMemLayout st'.mach.data.dmem ∧
        st'.mach.data.regs.get .t0 = st.mach.data.regs.get .t0 ∧
        st'.mach.data.regs.get .t1 = st.mach.data.regs.get .t1 ∧
        st'.mach.data.regs.get .t2 = st.mach.data.regs.get .t2 ∧
        st'.mmioLog = st.mmioLog := by
  intro d
  induction d with
  | zero => intro _ h0; omega
  | succ r ih =>
    intro st _ hle hPc hLayout ht3
    have hDec0 : boot0FetchDecode 0x6000_0478#32 = some (2, ⟨.ADDI .t3 .t3 (.int64 (-1))⟩) := by
      decide
    have hDec1 : boot0FetchDecode 0x6000_047a#32 = some (4, ⟨.BNE .x0 .t3 (.int64 (-2))⟩) := by
      decide
    obtain ⟨st1, hStep0, hPc1, hD1, hR1, _, hLog1, _⟩ := boot0Step_addi_ex (env := env) hPc hDec0
    have hNextT3 : st1.mach.data.regs.get .t3 = BitVec.ofNat 32 r := by
      rw [hR1, regFile_get_set_eq _ .t3 (by decide), ht3]; exact bv32_add_neg1_succ r
    have ht0_1 : st1.mach.data.regs.get .t0 = st.mach.data.regs.get .t0 := by
      rw [hR1]; exact regFile_get_set_ne _ .t3 .t0 (by decide) _
    have ht1_1 : st1.mach.data.regs.get .t1 = st.mach.data.regs.get .t1 := by
      rw [hR1]; exact regFile_get_set_ne _ .t3 .t1 (by decide) _
    have ht2_1 : st1.mach.data.regs.get .t2 = st.mach.data.regs.get .t2 := by
      rw [hR1]; exact regFile_get_set_ne _ .t3 .t2 (by decide) _
    cases r with
    | zero =>
      have hCond : (0#32 != st1.mach.data.regs.get .t3) = false := by rw [hNextT3]; decide
      obtain ⟨st2, hStep1, hPc2, hD2, hR2, _, hLog2, _⟩ :=
        boot0Step_branch_ex (env := env) (st := st1) (pc := 0x6000_047a#32)
          (cond := false) (tgt :=
            0x6000_0478#32) (by rw [hPc1]; rfl) hDec1 ⟨hCond.symm, by decide⟩ (fun h => by cases h)
      exact ⟨st2, .step hStep0 (.step hStep1 (.refl (cfg := bao1xCfg) st2)),
        by rw [hPc2]; rfl, hD2.symm ▸ hD1.symm ▸ hLayout,
        by rw [hR2]; exact ht0_1, by rw [hR2]; exact ht1_1,
        by rw [hR2]; exact ht2_1, hLog2.trans hLog1⟩
    | succ r' =>
      have hCond : (0#32 != st1.mach.data.regs.get .t3) = true := by
        rw [hNextT3]; apply bne_iff_ne.mpr
        intro heq; have := congrArg BitVec.toNat heq
        rw [BitVec.toNat_ofNat] at this; simp at this; omega
      obtain ⟨st2, hStep1, hPc2, hD2, hR2, _, hLog2, _⟩ :=
        boot0Step_branch_ex (env := env) (st := st1) (pc := 0x6000_047a#32)
          (cond := true) (tgt :=
            0x6000_0478#32) (by rw [hPc1]; rfl) hDec1 ⟨hCond.symm, by decide⟩ (fun _ => by decide)
      obtain ⟨stEnd, hRest, hPcE, hLE, ht0E, ht1E, ht2E, hLogE⟩ :=
        ih st2 (Nat.succ_pos r') (by omega) (by rw [hPc2]; rfl) (hD2.symm ▸ hD1.symm ▸ hLayout)
          (by rw [hR2]; exact hNextT3)
      exact ⟨stEnd, .step hStep0 (.step hStep1 hRest),
        hPcE, hLE, ht0E.trans (by rw [hR2]; exact ht0_1), ht1E.trans (by rw [hR2]; exact ht1_1),
        ht2E.trans (by rw [hR2]; exact ht2_1), hLogE.trans (hLog2.trans hLog1)⟩

private theorem abort_u_dec :
    boot0FetchDecode 0x6000_0466#32 = some (4, ⟨.SW .t1 { base := .t0, offset := .int64 0 }⟩) ∧
    boot0FetchDecode 0x6000_0472#32 = some (2, ⟨.LUI .t3 (.int64 1)⟩) ∧
    boot0FetchDecode 0x6000_0474#32 = some (4, ⟨.ADDI .t3 .t3 (.int64 (-96))⟩) ∧
    boot0FetchDecode 0x6000_047e#32 = some (2, ⟨.ADDI .t2 .t2 (.int64 (-1))⟩) ∧
    boot0FetchDecode 0x6000_0480#32 = some (4, ⟨.BNE .x0 .t2 (.int64 (-26))⟩) := by
  decide

private theorem abort_u_loop (env : MmioEnv 32) (hLive : DuartReadyLiveness env) :
    ∀ (rem : Nat) (st : MmioState 32),
      0 < rem → rem ≤ 1024 →
      st.mach.pc = pc64 0x6000_0466#32 →
      Bao1xMmioMemLayout st.mach.data.dmem →
      st.mach.data.regs.get .t0 = HW_DUART_BASE →
      st.mach.data.regs.get .t1 = 0x75#32 →
      st.mach.data.regs.get .t2 = BitVec.ofNat 32 rem →
      ∃ n st', Boot0Steps env n st st' ∧
        st'.mach.pc = pc64 PC_ABORT_HALT ∧
        Bao1xMmioMemLayout st'.mach.data.dmem ∧
        MmioLogExtends st.mmioLog st'.mmioLog ∧
        HasMmioEvent st'.mmioLog (.write HW_DUART_BASE 0x75#32 32) := by
  intro rem
  induction rem with
  | zero => intro _ h0; omega
  | succ r ih =>
    intro st _ hle hPc hLayout ht0 ht1 ht2
    obtain ⟨st1, hStep0, hPc1, hD1, hR1, _, hLog1, _⟩ :=
      boot0Step_mmio_sw_ex (env := env) hLayout hPc abort_u_dec.1
        (addr := HW_DUART_BASE) (val :=
          0x75#32) (by rw [ht0]; decide) ht1 (by decide) (Or.inl (by decide))
    obtain ⟨kP, hkP⟩ := hLive st1.tick
    obtain ⟨nP, st2, hPoll, hPc2, hL2, ht0_2, ht1_2, ht2_2, hExt2⟩ :=
      abort_duart_poll_loop env hLive kP st1 hkP (by rw [hPc1]; rfl) (hD1.symm ▸ hLayout)
        (by rw [hR1]; exact ht0)
    obtain ⟨st2a, hSL0, hPc2a, hD2a, hR2a, _, hLog2a, _⟩ :=
      boot0Step_lui_ex (env := env) hPc2 abort_u_dec.2.1
    obtain ⟨st3, hSL1, hPc3, hD3, hR3, _, hLog3, _⟩ :=
      boot0Step_addi_ex (env := env) (st := st2a) (by rw [hPc2a]; rfl) abort_u_dec.2.2.1
    have hT0_3 : st3.mach.data.regs.get .t0 = HW_DUART_BASE := by
      rw [hR3, regFile_get_set_ne _ .t3 .t0 (by decide), hR2a,
        regFile_get_set_ne _ .t3 .t0 (by decide)]; exact ht0_2
    have hT1_3 : st3.mach.data.regs.get .t1 = 0x75#32 := by
      rw [hR3, regFile_get_set_ne _ .t3 .t1 (by decide), hR2a,
        regFile_get_set_ne _ .t3 .t1 (by decide), ht1_2, hR1]; exact ht1
    have hT2_3 : st3.mach.data.regs.get .t2 = BitVec.ofNat 32 (r + 1) := by
      rw [hR3, regFile_get_set_ne _ .t3 .t2 (by decide), hR2a,
        regFile_get_set_ne _ .t3 .t2 (by decide), ht2_2, hR1]; exact ht2
    have hT3_3 : st3.mach.data.regs.get .t3 = BitVec.ofNat 32 4000 := by
      rw [hR3, regFile_get_set_eq _ .t3 (by decide), hR2a, regFile_get_set_eq _ .t3 (by decide)]
      have hm96 : ((-96 : Int64).toBitVec.setWidth 32) = -(96#32) := by
        have hSum : (-96 : Int64).toBitVec + (96 : Int64).toBitVec = 0#64 := by
          rw [Int64.toBitVec_neg, BitVec.add_comm, ← BitVec.sub_eq_add_neg, BitVec.sub_self]
        have hTrunc : ((-96 : Int64).toBitVec + (96 : Int64).toBitVec).setWidth 32 = 0#32 := by
          rw [hSum]; rfl
        have hDist : ((-96 : Int64).toBitVec + (96 : Int64).toBitVec).setWidth 32 =
            (-96 : Int64).toBitVec.setWidth 32 + 96#32 := by
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_setWidth]
          have h1 : (96 : Int64).toBitVec.toNat = 96 := rfl
          have h1' : (96#32).toNat = 96 := rfl
          have hm : 96 % 2 ^ 32 = 96 := by decide
          rw [h1, h1', Nat.mod_mod_of_dvd _ (by decide : 2 ^ 32 ∣ 2 ^ 64), Nat.add_mod, hm]
        rw [hDist] at hTrunc
        calc (-96 : Int64).toBitVec.setWidth 32
            = ((-96 : Int64).toBitVec.setWidth 32 + 96#32) + -(96#32) := by
                rw [BitVec.add_assoc, ← BitVec.sub_eq_add_neg, BitVec.sub_self, BitVec.add_zero]
          _ = 0#32 + -(96#32) := by rw [hTrunc]
          _ = -(96#32) := BitVec.zero_add _
      rw [hm96]; decide
    obtain ⟨st4, hDelay, hPc4, hL4, ht0_4, ht1_4, ht2_4, hLog4⟩ :=
      abort_delay_loop env 4000 st3 (by decide) (Nat.le_refl _) (by rw [hPc3]; rfl)
        (hD3.symm ▸ hD2a.symm ▸ hL2) hT3_3
    obtain ⟨st5, hStepDec, hPc5, hD5, hR5, _, hLog5, _⟩ :=
      boot0Step_addi_ex (env := env) (st := st4) hPc4 abort_u_dec.2.2.2.1
    have hNextT2 : st5.mach.data.regs.get .t2 = BitVec.ofNat 32 r := by
      rw [hR5, regFile_get_set_eq _ .t2 (by decide), ht2_4, hT2_3]; exact bv32_add_neg1_succ r
    have hT0_5 : st5.mach.data.regs.get .t0 = HW_DUART_BASE := by
      rw [hR5, regFile_get_set_ne _ .t2 .t0 (by decide), ht0_4, hT0_3]
    have hT1_5 : st5.mach.data.regs.get .t1 = 0x75#32 := by
      rw [hR5, regFile_get_set_ne _ .t2 .t1 (by decide), ht1_4, hT1_3]
    have hLogEq25 : st5.mmioLog = st2.mmioLog := ((hLog5.trans hLog4).trans hLog3).trans hLog2a
    have hExt05 : MmioLogExtends st.mmioLog st5.mmioLog := by
      rw [hLogEq25]; exact MmioLogExtends.trans ⟨[.write HW_DUART_BASE 0x75#32 32], hLog1⟩ hExt2
    have hEvU : HasMmioEvent st5.mmioLog (.write HW_DUART_BASE 0x75#32 32) := by
      rw [hLogEq25]
      exact hasMmioEvent_of_extends hExt2 (by rw [hLog1]; exact List.mem_cons_self ..)
    have hSteps05 : Boot0Steps env _ st st5 :=
      boot0Steps_trans
        (boot0Steps_trans
          (boot0Steps_trans (.step hStep0 hPoll) (.step hSL0 (.step hSL1 (.refl (cfg :=
            bao1xCfg) st3))))
          hDelay)
        (.step hStepDec (.refl (cfg := bao1xCfg) st5))
    cases r with
    | zero =>
      have hCond : (0#32 != st5.mach.data.regs.get .t2) = false := by rw [hNextT2]; decide
      obtain ⟨st6, hStepBr, hPc6, hD6, _, _, hLog6, _⟩ :=
        boot0Step_branch_ex (env := env) (st := st5) (pc := 0x6000_0480#32)
          (cond := false) (tgt := 0x6000_0466#32) (by rw [hPc5]; rfl) abort_u_dec.2.2.2.2
          ⟨hCond.symm, by decide⟩ (fun h => by cases h)
      exact ⟨_, st6, boot0Steps_trans hSteps05 (.step hStepBr (.refl (cfg := bao1xCfg) st6)),
        by rw [hPc6]; rfl, hD6.symm ▸ hD5.symm ▸ hL4,
        by rw [hLog6]; exact hExt05, by rw [hLog6]; exact hEvU⟩
    | succ r' =>
      have hCond : (0#32 != st5.mach.data.regs.get .t2) = true := by
        rw [hNextT2]; apply bne_iff_ne.mpr
        intro heq; have := congrArg BitVec.toNat heq
        rw [BitVec.toNat_ofNat] at this; simp at this; omega
      obtain ⟨st6, hStepBr, hPc6, hD6, hR6, _, hLog6, _⟩ :=
        boot0Step_branch_ex (env := env) (st := st5) (pc := 0x6000_0480#32)
          (cond := true) (tgt := 0x6000_0466#32) (by rw [hPc5]; rfl) abort_u_dec.2.2.2.2
          ⟨hCond.symm, by decide⟩ (fun _ => by decide)
      obtain ⟨nRest, stEnd, hRest, hPcE, hLE, hExtE, _⟩ :=
        ih st6 (Nat.succ_pos r') (by omega) (by rw [hPc6]; rfl) (hD6.symm ▸ hD5.symm ▸ hL4)
          (by rw [hR6]; exact hT0_5) (by rw [hR6]; exact hT1_5) (by rw [hR6]; exact hNextT2)
      exact ⟨_, stEnd, boot0Steps_trans hSteps05 (.step hStepBr hRest),
        hPcE, hLE, hExt05.trans (by rw [← hLog6]; exact hExtE),
        hasMmioEvent_of_extends (by rw [← hLog6]; exact hExtE) hEvU⟩

/-- **Theorem 2 (`bao1xBoot0_abort_and_die_trapped`, `<= std3`):**
Directly on `bao1x-boot0.img` under `Boot0Steps`:
1. `PC_ABORT_HALT` (`0x6000_0484`) is `TrappedInBoot0`,
2. `PC_ABORT` (`0x6000_045a`) is UNCONDITIONALLY `TrappedInBoot0` for EVERY `env`, AND under
   `DuartReadyLiveness env` executes all 1024 `'u'` (`0x75`) DUART prints and reaches
   `PC_ABORT_HALT` (`0x6000_0484`) → `TrappedInBoot0`,
3. `_resume_context` post-`mret` halt (`0x6000_236c`) is `TrappedInBoot0`,
4. ALL `20` `die_no_std` 17-copy self-loop sleds (`340` distinct PCs!) in `bao1x-boot0.img`
   are `TrappedInBoot0`! -/
theorem bao1xBoot0_abort_and_die_trapped (env : MmioEnv 32) :
    (∀ st : MmioState 32, st.mach.pc = pc64 PC_ABORT_HALT → TrappedInBoot0 env st) ∧
    (∀ st : MmioState 32, st.mach.pc = pc64 PC_ABORT → Bao1xMmioMemLayout st.mach.data.dmem →
      TrappedInBoot0 env st) ∧
    (DuartReadyLiveness env →
      ∀ st : MmioState 32, st.mach.pc = pc64 PC_ABORT → Bao1xMmioMemLayout st.mach.data.dmem →
        ∃ n stHalt, Boot0Steps env n st stHalt ∧
          stHalt.mach.pc = pc64 PC_ABORT_HALT ∧
          HasMmioEvent stHalt.mmioLog (.write HW_DUART_BASE 0x75#32 32) ∧
          TrappedInBoot0 env stHalt) ∧
    (∀ st : MmioState 32, st.mach.pc = pc64 PC_RESUME_CONTEXT_HALT → TrappedInBoot0 env st) ∧
    (∀ base ∈ dieNoStdSelfLoopBases, ∀ k : Fin 17, ∀ st : MmioState 32,
      st.mach.pc = pc64 (base + BitVec.ofNat 32 (2 * k.val)) → TrappedInBoot0 env st) := by
  have hAbortHalt : ∀ st : MmioState 32, st.mach.pc = pc64 PC_ABORT_HALT → TrappedInBoot0 env st :=
    by
    intro st hPc
    exact trappedInBoot0_of_selfLoop (sz :=
      2) hPc (by unfold InBoot0Rom; decide) (by decide) (by decide)
  refine ⟨hAbortHalt, ?_, ?_, ?_, ?_⟩
  · intro st hPc hLayout
    exact abortTrapInv_trapped env st ⟨hLayout, Or.inl hPc⟩
  · intro hLive st hPc hLayout
    obtain ⟨sym1, st1, hObs1, hSteps1, hL1, _, hM1, _, _⟩ :=
      symRun_empty env 3 PC_ABORT
        (fun s => (s.pc, s.regs.get .t0, s.regs.get .t1, s.regs.get .t2))
        (0x6000_0466#32, some HW_DUART_BASE, some 0x75#32, some 1024#32)
        hPc hLayout (by decide)
    have hPc1 : st1.mach.pc = pc64 0x6000_0466#32 := by
      have hp : sym1.pc = 0x6000_0466#32 := congrArg Prod.fst hObs1; rw [hM1.1, hp]
    obtain ⟨nLoop, stHalt, hLoop, hPcH, _, _, hEvU⟩ :=
      abort_u_loop env hLive 1024 st1 (by decide) (Nat.le_refl _) hPc1 hL1
        (symRegs_get_eq hM1 (congrArg (fun x => x.2.1) hObs1))
        (symRegs_get_eq hM1 (congrArg (fun x => x.2.2.1) hObs1))
        (symRegs_get_eq hM1 (congrArg (fun x => x.2.2.2) hObs1))
    exact ⟨3 + nLoop, stHalt, boot0Steps_trans hSteps1 hLoop, hPcH, hEvU, hAbortHalt stHalt hPcH⟩
  · intro st hPc
    exact trappedInBoot0_of_selfLoop (sz :=
      2) hPc (by unfold InBoot0Rom; decide) (by decide) (by decide)
  · intro base hMem k st hPc
    exact dieSled_copy_trapped hMem k hPc


/-! ## 3. Theorem 3: RRC Security Mode (`RrcSecModeInit`) -/

/-- Straight-line 4-instruction RRC security-mode write at `0x6000_2bfa..0x6000_2c08`. -/
private theorem rrc_block_exec :
    (symExecSteps 4 { pc := 0x6000_2bfa#32, regs := SymRegs.empty }).map
      (fun s => (s.pc, s.regs.get .s9, s.emitted)) =
      some (0x6000_2c08#32, some RRC_SECURITY_MODE, [.write HW_RRC_BASE RRC_SECURITY_MODE 32]) := by
  rfl

/-- Helper stepping one 32-bit `SW rs, off(sp)` into Main SRAM while preserving `sp`,
`Bao1xMmioMemLayout`,
`SramMapped`, `mmioLog`, and `csrs` (except volatile `mip`). -/
private theorem sram_sp_sw_step (env : MmioEnv 32) {st : MmioState 32} {pc : BitVec 32}
    {rs : Reg} {off : Int64}
    (hPc : st.mach.pc = pc64 pc)
    (hLayout : Bao1xMmioMemLayout st.mach.data.dmem)
    (hSram : SramMapped st.mach.data.dmem)
    (hDec : boot0FetchDecode pc = some (4, ⟨.SW rs { base := .sp, offset := .int64 off }⟩))
    (hSp : st.mach.data.regs.get .sp = 0x611f_f9cc#32)
    (hAl : isAligned .W32 (0x611f_f9cc#32 + off.toBitVec.setWidth 32) = true)
    (hSpan : InSramSpan (0x611f_f9cc#32 + off.toBitVec.setWidth 32) 4) :
    ∃ st', Boot0Step env st st' ∧
      st'.mach.pc = pc64 (pc + 4#32) ∧
      Bao1xMmioMemLayout st'.mach.data.dmem ∧
      SramMapped st'.mach.data.dmem ∧
      st'.mach.data.regs.get .sp = 0x611f_f9cc#32 ∧
      st'.mmioLog = st.mmioLog := by
  obtain ⟨st', hStep, hPc', hD', hR', _, hLog', _⟩ :=
    boot0Step_sram_sw_ex (env := env) hSram hPc hDec (addr :=
      0x611f_f9cc#32 + off.toBitVec.setWidth 32)
      (by rw [hSp]) rfl hAl hSpan
  exact ⟨st', hStep, hPc', hD'.symm ▸ sram_storeInt_preserves_layout hLayout hSpan _,
    hD'.symm ▸ sram_storeInt_preserves_sramMapped hSram _ 4 (by decide) _,
    by rw [hR']; exact hSp, hLog'⟩

private theorem rust_entry_prologue_dec :
    boot0FetchDecode 0x6000_2bc2#32 = some (4, ⟨.ADDI .sp .sp (.int64 (-1584))⟩) ∧
    boot0FetchDecode 0x6000_2bc6#32 = some (4, ⟨.SW .ra  { base := .sp, offset := .int64 1580 }⟩) ∧
    boot0FetchDecode 0x6000_2bca#32 = some (4, ⟨.SW .s0  { base := .sp, offset := .int64 1576 }⟩) ∧
    boot0FetchDecode 0x6000_2bce#32 = some (4, ⟨.SW .s1  { base := .sp, offset := .int64 1572 }⟩) ∧
    boot0FetchDecode 0x6000_2bd2#32 = some (4, ⟨.SW .s2  { base := .sp, offset := .int64 1568 }⟩) ∧
    boot0FetchDecode 0x6000_2bd6#32 = some (4, ⟨.SW .s3  { base := .sp, offset := .int64 1564 }⟩) ∧
    boot0FetchDecode 0x6000_2bda#32 = some (4, ⟨.SW .s4  { base := .sp, offset := .int64 1560 }⟩) ∧
    boot0FetchDecode 0x6000_2bde#32 = some (4, ⟨.SW .s5  { base := .sp, offset := .int64 1556 }⟩) ∧
    boot0FetchDecode 0x6000_2be2#32 = some (4, ⟨.SW .s6  { base := .sp, offset := .int64 1552 }⟩) ∧
    boot0FetchDecode 0x6000_2be6#32 = some (4, ⟨.SW .s7  { base := .sp, offset := .int64 1548 }⟩) ∧
    boot0FetchDecode 0x6000_2bea#32 = some (4, ⟨.SW .s8  { base := .sp, offset := .int64 1544 }⟩) ∧
    boot0FetchDecode 0x6000_2bee#32 = some (4, ⟨.SW .s9  { base := .sp, offset := .int64 1540 }⟩) ∧
    boot0FetchDecode 0x6000_2bf2#32 = some (4, ⟨.SW .s10 { base := .sp, offset := .int64 1536 }⟩) ∧
    boot0FetchDecode 0x6000_2bf6#32 = some (4, ⟨.SW .s11 { base := .sp, offset := .int64 1532 }⟩) :=
      by
  decide

private theorem sp_sub_1584 :
    0x611f_fffc#32 + (-1584 : Int64).toBitVec.setWidth 32 = 0x611f_f9cc#32 := by
  have h1584 : (-1584 : Int64).toBitVec.setWidth 32 = -(1584#32) := by
    have hSum : (-1584 : Int64).toBitVec + (1584 : Int64).toBitVec = 0#64 := by
      rw [Int64.toBitVec_neg, BitVec.add_comm, ← BitVec.sub_eq_add_neg, BitVec.sub_self]
    have hTrunc : ((-1584 : Int64).toBitVec + (1584 : Int64).toBitVec).setWidth 32 = 0#32 := by
      rw [hSum]; rfl
    have hDist : ((-1584 : Int64).toBitVec + (1584 : Int64).toBitVec).setWidth 32 =
        (-1584 : Int64).toBitVec.setWidth 32 + 1584#32 := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_setWidth]
      have h1 : (1584 : Int64).toBitVec.toNat = 1584 := rfl
      have h1' : (1584#32).toNat = 1584 := rfl
      have hm : 1584 % 2 ^ 32 = 1584 := by decide
      rw [h1, h1', Nat.mod_mod_of_dvd _ (by decide : 2 ^ 32 ∣ 2 ^ 64), Nat.add_mod, hm]
    rw [hDist] at hTrunc
    calc (-1584 : Int64).toBitVec.setWidth 32
        = ((-1584 : Int64).toBitVec.setWidth 32 + 1584#32) + -(1584#32) := by
            rw [BitVec.add_assoc, ← BitVec.sub_eq_add_neg, BitVec.sub_self, BitVec.add_zero]
      _ = 0#32 + -(1584#32) := by rw [hTrunc]
      _ = -(1584#32) := BitVec.zero_add _
  rw [h1584]; decide

/-- **Theorem 3 (`bao1xBoot0_rrc_secMode_init`, `<= std3`):**
Directly on `bao1x-boot0.img` under `Boot0Steps`:
1. The exact 4-instruction RRC block (`0x6000_2bfa..0x6000_2c08`) establishes `RrcSecModeInit`
   (`HW_RRC_BASE = 0xFC00`) from any state at `0x6000_2bfa`,
2. Entering `PC_RUST_ENTRY` (`0x6000_2bc2`) with `sp = 0x611f_fffc` executes all 14 prologue
   instructions + the 4 RRC instructions (`18` total `Boot0Steps`), landing at `0x6000_2c08`
   with `sp = 0x611f_f9cc`, `s9 = RRC_SECURITY_MODE`, and `RrcSecModeInit st'.mmioLog`! -/
theorem bao1xBoot0_rrc_secMode_init (env : MmioEnv 32) :
    (∀ st : MmioState 32, st.mach.pc = pc64 0x6000_2bfa#32 → Bao1xMmioMemLayout st.mach.data.dmem →
      ∃ st' pfx, Boot0Steps env 4 st st' ∧
        st'.mach.pc = pc64 0x6000_2c08#32 ∧
        st'.mach.data.regs.get .s9 = RRC_SECURITY_MODE ∧
        st'.mach.data.dmem = st.mach.data.dmem ∧
        Bao1xMmioMemLayout st'.mach.data.dmem ∧
        st'.mmioLog = pfx ++ st.mmioLog ∧
        RrcSecModeInit st'.mmioLog) ∧
    (∀ st : MmioState 32, st.mach.pc = pc64 PC_RUST_ENTRY →
      st.mach.data.regs.get .sp = 0x611f_fffc#32 →
      Bao1xMmioMemLayout st.mach.data.dmem →
      SramMapped st.mach.data.dmem →
      ∃ st' pfx, Boot0Steps env 18 st st' ∧
        st'.mach.pc = pc64 0x6000_2c08#32 ∧
        st'.mach.data.regs.get .sp = 0x611f_f9cc#32 ∧
        st'.mach.data.regs.get .s9 = RRC_SECURITY_MODE ∧
        Bao1xMmioMemLayout st'.mach.data.dmem ∧
        SramMapped st'.mach.data.dmem ∧
        st'.mmioLog = pfx ++ st.mmioLog ∧
        RrcSecModeInit st'.mmioLog) := by
  have hBlock : ∀ st : MmioState 32, st.mach.pc = pc64 0x6000_2bfa#32 →
    Bao1xMmioMemLayout st.mach.data.dmem →
      ∃ st' pfx, Boot0Steps env 4 st st' ∧
        st'.mach.pc = pc64 0x6000_2c08#32 ∧
        st'.mach.data.regs.get .s9 = RRC_SECURITY_MODE ∧
        st'.mach.data.dmem = st.mach.data.dmem ∧
        Bao1xMmioMemLayout st'.mach.data.dmem ∧
        st'.mmioLog = pfx ++ st.mmioLog ∧
        RrcSecModeInit st'.mmioLog := by
    intro st hPc hLayout
    obtain ⟨sym', st', pfx, _, hObs, hSteps, hL', hD', hM', hLog', hOrd'⟩ :=
      symRun_pfx env 4 { pc := 0x6000_2bfa#32, regs := SymRegs.empty }
        (fun s => (s.pc, s.regs.get .s9, s.emitted))
        (0x6000_2c08#32, some RRC_SECURITY_MODE, [.write HW_RRC_BASE RRC_SECURITY_MODE 32])
        rfl hLayout (fun _ h => by cases h) ⟨hPc, SymRegs.empty_agrees _, fun _ h =>
          by cases h⟩ rrc_block_exec
    have hPc' : st'.mach.pc = pc64 0x6000_2c08#32 := by
      have hp : sym'.pc = 0x6000_2c08#32 := congrArg Prod.fst hObs; rw [hM'.1, hp]
    have hs9 : st'.mach.data.regs.get .s9 = RRC_SECURITY_MODE :=
      symRegs_get_eq hM' (congrArg (fun x => x.2.1) hObs)
    have hEm : sym'.emitted = [.write HW_RRC_BASE RRC_SECURITY_MODE 32] :=
      congrArg (fun x => x.2.2) hObs
    rw [hEm] at hOrd'
    exact ⟨st', pfx, hSteps, hPc', hs9, hD', hL', hLog',
      by rw [hLog']; exact List.mem_append_left st.mmioLog hOrd'⟩
  refine ⟨hBlock, ?_⟩
  intro st hPc hSp hLayout hSram
  obtain ⟨d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13⟩ := rust_entry_prologue_dec
  obtain ⟨s1, h0, hp1, hd1, hr1, _, hl1, _⟩ := boot0Step_addi_ex (env := env) hPc d0
  have hsp1 : s1.mach.data.regs.get .sp = 0x611f_f9cc#32 := by
    rw [hr1, regFile_get_set_eq _ .sp (by decide), hSp]; exact sp_sub_1584
  have hL1 : Bao1xMmioMemLayout s1.mach.data.dmem := hd1.symm ▸ hLayout
  have hS1 : SramMapped s1.mach.data.dmem := hd1.symm ▸ hSram
  obtain ⟨s2,  h1,  hp2,  hL2,  hS2,  hsp2,  hl2⟩  :=
    sram_sp_sw_step env (by rw [hp1]; rfl)  hL1  hS1  d1  hsp1 (by decide)
      (by unfold InSramSpan; decide)
  obtain ⟨s3,  h2,  hp3,  hL3,  hS3,  hsp3,  hl3⟩  :=
    sram_sp_sw_step env (by rw [hp2]; rfl)  hL2  hS2  d2  hsp2 (by decide)
      (by unfold InSramSpan; decide)
  obtain ⟨s4,  h3,  hp4,  hL4,  hS4,  hsp4,  hl4⟩  :=
    sram_sp_sw_step env (by rw [hp3]; rfl)  hL3  hS3  d3  hsp3 (by decide)
      (by unfold InSramSpan; decide)
  obtain ⟨s5,  h4,  hp5,  hL5,  hS5,  hsp5,  hl5⟩  :=
    sram_sp_sw_step env (by rw [hp4]; rfl)  hL4  hS4  d4  hsp4 (by decide)
      (by unfold InSramSpan; decide)
  obtain ⟨s6,  h5,  hp6,  hL6,  hS6,  hsp6,  hl6⟩  :=
    sram_sp_sw_step env (by rw [hp5]; rfl)  hL5  hS5  d5  hsp5 (by decide)
      (by unfold InSramSpan; decide)
  obtain ⟨s7,  h6,  hp7,  hL7,  hS7,  hsp7,  hl7⟩  :=
    sram_sp_sw_step env (by rw [hp6]; rfl)  hL6  hS6  d6  hsp6 (by decide)
      (by unfold InSramSpan; decide)
  obtain ⟨s8,  h7,  hp8,  hL8,  hS8,  hsp8,  hl8⟩  :=
    sram_sp_sw_step env (by rw [hp7]; rfl)  hL7  hS7  d7  hsp7 (by decide)
      (by unfold InSramSpan; decide)
  obtain ⟨s9,  h8,  hp9,  hL9,  hS9,  hsp9,  hl9⟩  :=
    sram_sp_sw_step env (by rw [hp8]; rfl)  hL8  hS8  d8  hsp8 (by decide)
      (by unfold InSramSpan; decide)
  obtain ⟨s10, h9,  hp10, hL10, hS10, hsp10, hl10⟩ :=
    sram_sp_sw_step env (by rw [hp9]; rfl)  hL9  hS9  d9  hsp9 (by decide)
      (by unfold InSramSpan; decide)
  obtain ⟨s11, h10, hp11, hL11, hS11, hsp11, hl11⟩ :=
    sram_sp_sw_step env (by rw [hp10]; rfl) hL10 hS10 d10 hsp10 (by decide)
      (by unfold InSramSpan; decide)
  obtain ⟨s12, h11, hp12, hL12, hS12, hsp12, hl12⟩ :=
    sram_sp_sw_step env (by rw [hp11]; rfl) hL11 hS11 d11 hsp11 (by decide)
      (by unfold InSramSpan; decide)
  obtain ⟨s13, h12, hp13, hL13, hS13, hsp13, hl13⟩ :=
    sram_sp_sw_step env (by rw [hp12]; rfl) hL12 hS12 d12 hsp12 (by decide)
      (by unfold InSramSpan; decide)
  obtain ⟨s14, h13, hp14, hL14, hS14, hsp14, hl14⟩ :=
    sram_sp_sw_step env (by rw [hp13]; rfl) hL13 hS13 d13 hsp13 (by decide)
      (by unfold InSramSpan; decide)
  -- Execute 4-step RRC block while also tracking `sp`!
  let symRrcIn : SymBlockState :=
    { pc := 0x6000_2bfa#32, regs := SymRegs.empty.set .sp (some 0x611f_f9cc#32) }
  have hRrcExecSp : (symExecSteps 4 symRrcIn).map (fun s =>
    (s.pc, s.regs.get .sp, s.regs.get .s9, s.emitted)) =
      some (0x6000_2c08#32, some 0x611f_f9cc#32, some RRC_SECURITY_MODE,
        [.write HW_RRC_BASE RRC_SECURITY_MODE 32]) := by
    dsimp only [symRrcIn]; rfl
  have hMRrcIn : symRrcIn.matches s14 :=
    ⟨by rw [hp14]; rfl, SymRegs.set_agrees (SymRegs.empty_agrees _) .sp _ _
      (fun _ h => by injection h with he; exact he.symm.trans hsp14.symm), fun _ h => by cases h⟩
  obtain ⟨sym', st', pfx, _, hObs, hSteps4, hL', hD', hM', hLog', hOrd'⟩ :=
    symRun_pfx env 4 symRrcIn
      (fun s => (s.pc, s.regs.get .sp, s.regs.get .s9, s.emitted))
      (0x6000_2c08#32, some 0x611f_f9cc#32, some RRC_SECURITY_MODE,
        [.write HW_RRC_BASE RRC_SECURITY_MODE 32])
      rfl hL14 (fun _ h => by cases h) hMRrcIn hRrcExecSp
  have hLog14 : s14.mmioLog = st.mmioLog := by
    rw [hl14, hl13, hl12, hl11, hl10, hl9, hl8, hl7, hl6, hl5, hl4, hl3, hl2, hl1]
  rw [hLog14] at hLog'
  have hEm : sym'.emitted = [.write HW_RRC_BASE RRC_SECURITY_MODE 32] :=
    congrArg (fun x => x.2.2.2) hObs
  rw [hEm] at hOrd'
  have hPc' : st'.mach.pc = pc64 0x6000_2c08#32 := by
    have hp : sym'.pc = 0x6000_2c08#32 := congrArg Prod.fst hObs; rw [hM'.1, hp]
  have hSteps18 : Boot0Steps env 18 st st' :=
    .step h0 (.step h1 (.step h2 (.step h3 (.step h4 (.step h5 (.step h6
      (.step h7 (.step h8 (.step h9 (.step h10 (.step h11 (.step h12 (.step h13 hSteps4)))))))))))))
  exact ⟨st', pfx, hSteps18, hPc',
    symRegs_get_eq hM' (congrArg (fun x => x.2.1) hObs),
    symRegs_get_eq hM' (congrArg (fun x => x.2.2.1) hObs),
    hL', hD' ▸ hS14, hLog',
    by rw [hLog']; exact List.mem_append_left st.mmioLog hOrd'⟩


/-! ## 4. Theorem 6: `SramTrimInit ∧ IrqAndSensorInit` -/

/-! ### `reset_sensors` (`0x6000_9520..0x6000_961c`) -/

private def resetSensorsPost_emitted : List (MmioEvent 32) :=
  [ .write HW_GLUECHAIN_BASE 0#32 32
  , .write (HW_GLUECHAIN_BASE + 0x004#32) 0#32 32
  , .write (HW_GLUECHAIN_BASE + 0x010#32) 0xffff_ffff#32 32
  , .write (HW_GLUECHAIN_BASE + 0x014#32) 0xffff_ffff#32 32
  , .write (HW_GLUECHAIN_BASE + 0x018#32) 0#32 32
  , .write (HW_GLUECHAIN_BASE + 0x01c#32) 0#32 32
  , .write (HW_SENSORC_BASE + 0x00c#32) 0x3f#32 32
  , .write (HW_SENSORC_BASE + 0x000#32) 0#32 32
  , .write (HW_SENSORC_BASE + 0x04c#32) 0x1ff#32 32
  , .write (HW_SENSORC_BASE + 0x018#32) 0xc#32 32
  , .write (HW_SENSORC_BASE + 0x010#32) 0#32 32
  , .write (HW_CORESUB_SRAMTRM_BASE + 0x030#32) 0xf#32 32 ]

@[expose] def sensorc_spec : List (MmioEvent 32) :=
  [ .write (HW_SENSORC_BASE + 0x00c#32) 0x3f#32 32
  , .write (HW_SENSORC_BASE + 0x000#32) 0#32 32
  , .write (HW_SENSORC_BASE + 0x04c#32) 0x1ff#32 32
  , .write (HW_SENSORC_BASE + 0x018#32) 0xc#32 32
  , .write (HW_SENSORC_BASE + 0x010#32) 0#32 32 ]

private theorem sensorc_sublist : List.Sublist sensorc_spec resetSensorsPost_emitted := by
  unfold sensorc_spec resetSensorsPost_emitted
  exact .cons _ (.cons _ (.cons _ (.cons _ (.cons _ (.cons _
    (.cons_cons _ (.cons_cons _ (.cons_cons _ (.cons_cons _ (.cons_cons _ (.cons _ .slnil)))))))))))

private theorem resetSensors_pre_exec :
    (symExecSteps 5 { pc := PC_RESET_SENSORS, regs := SymRegs.empty }).map
      (fun s => (s.pc, s.regs.get .a0, s.regs.get .a1)) =
      some (0x6000_9552#32, some HW_GLUECHAIN_BASE, some 100#32) := by
  decide

private theorem resetSensors_pre_noCsr :
    symNoCsrSteps 5 { pc := PC_RESET_SENSORS, regs := SymRegs.empty } = true := by
  decide

private theorem resetSensors_post_exec :
    (symExecSteps 23 { pc := 0x6000_9578#32, regs :=
      SymRegs.empty.set .a0 (some HW_GLUECHAIN_BASE) }).map
      (fun s => (s.pc, s.emitted)) =
      some (0x6000_961c#32, resetSensorsPost_emitted) := by
  rfl

private theorem resetSensors_post_noCsr :
    symNoCsrSteps 23 { pc := 0x6000_9578#32, regs :=
      SymRegs.empty.set .a0 (some HW_GLUECHAIN_BASE) } = true := by
  decide

private theorem resetSensors_loop_dec :
    boot0FetchDecode 0x6000_9552#32 = some (2, ⟨.JAL .x0 (.int64 34)⟩) ∧
    boot0FetchDecode 0x6000_9574#32 = some (2, ⟨.ADDI .a1 .a1 (.int64 (-1))⟩) ∧
    boot0FetchDecode 0x6000_9576#32 = some (2, ⟨.BNE .a1 .x0 (.int64 (-36))⟩) ∧
    boot0FetchDecode 0x6000_961c#32 = some (2, ⟨.JALR .x0 .ra (.int64 0)⟩) := by
  decide

private theorem resetSensors_delay_loop (env : MmioEnv 32) :
    ∀ (d : Nat) (st : MmioState 32),
      0 < d → d ≤ 100 →
      st.mach.pc = pc64 0x6000_9552#32 →
      st.mach.data.regs.get .a1 = BitVec.ofNat 32 d →
      ∃ st', Boot0Steps env (3 * d) st st' ∧
        st'.mach.pc = pc64 0x6000_9578#32 ∧
        st'.mach.data.dmem = st.mach.data.dmem ∧
        IrqCsrsEq st.mach.data.csrs st'.mach.data.csrs ∧
        (∀ r : Reg, r ≠ .a1 → st'.mach.data.regs.get r = st.mach.data.regs.get r) ∧
        st'.mmioLog = st.mmioLog := by
  intro d
  have hBack36 : 0x6000_9576#32 + (-36 : Int64).toBitVec.setWidth 32 = 0x6000_9552#32 := by
    have hm36 : (-36 : Int64).toBitVec.setWidth 32 = -(36#32) := by
      have hSum : (-36 : Int64).toBitVec + (36 : Int64).toBitVec = 0#64 := by
        rw [Int64.toBitVec_neg, BitVec.add_comm, ← BitVec.sub_eq_add_neg, BitVec.sub_self]
      have hTrunc : ((-36 : Int64).toBitVec + (36 : Int64).toBitVec).setWidth 32 = 0#32 := by
        rw [hSum]; rfl
      have hDist : ((-36 : Int64).toBitVec + (36 : Int64).toBitVec).setWidth 32 =
          (-36 : Int64).toBitVec.setWidth 32 + 36#32 := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_setWidth]
        have h1 : (36 : Int64).toBitVec.toNat = 36 := rfl
        have h1' : (36#32).toNat = 36 := rfl
        have hm : 36 % 2 ^ 32 = 36 := by decide
        rw [h1, h1', Nat.mod_mod_of_dvd _ (by decide : 2 ^ 32 ∣ 2 ^ 64), Nat.add_mod, hm]
      rw [hDist] at hTrunc
      calc (-36 : Int64).toBitVec.setWidth 32
          = ((-36 : Int64).toBitVec.setWidth 32 + 36#32) + -(36#32) := by
              rw [BitVec.add_assoc, ← BitVec.sub_eq_add_neg, BitVec.sub_self, BitVec.add_zero]
        _ = 0#32 + -(36#32) := by rw [hTrunc]
        _ = -(36#32) := BitVec.zero_add _
    rw [hm36]; decide
  induction d with
  | zero => intro _ h0; omega
  | succ r ih =>
    intro st _ hle hPc ha1
    obtain ⟨st1, hS0, hPc1, hD1, hR1, hC1, hLog1, _⟩ :=
      boot0Step_jal_ex (env := env) hPc resetSensors_loop_dec.1 (tgt :=
        0x6000_9574#32) (by decide) (by decide)
    obtain ⟨st2, hS1, hPc2, hD2, hR2, hC2, hLog2, _⟩ :=
      boot0Step_addi_ex (env := env) (st := st1) hPc1 resetSensors_loop_dec.2.1
    have hNextA1 : st2.mach.data.regs.get .a1 = BitVec.ofNat 32 r := by
      rw [hR2, regFile_get_set_eq _ .a1 (by decide), hR1, regFile_get_set_ne _ .x0 .a1 (by decide),
        ha1]
      exact bv32_add_neg1_succ r
    have hPres2 : ∀ reg : Reg, reg ≠ .a1 → st2.mach.data.regs.get reg = st.mach.data.regs.get reg :=
      by
      intro reg hr
      by_cases hx0 : reg = .x0
      · subst hx0; rfl
      · rw [hR2, regFile_get_set_ne _ .a1 reg hr.symm, hR1,
          regFile_get_set_ne _ .x0 reg (Ne.symm hx0)]
    have hIrq2 : IrqCsrsEq st.mach.data.csrs st2.mach.data.csrs := by
      rw [hC2, hC1]; exact IrqCsrsEq.refl _
    cases r with
    | zero =>
      have hCond : (st2.mach.data.regs.get .a1 != 0#32) = false := by rw [hNextA1]; decide
      obtain ⟨st3, hS2, hPc3, hD3, hR3, hC3, hLog3, _⟩ :=
        boot0Step_branch_ex (env := env) (st := st2) (pc := 0x6000_9576#32)
          (cond := false) (tgt := 0x6000_9552#32) (by rw [hPc2]; rfl) resetSensors_loop_dec.2.2.1
          ⟨hCond.symm, hBack36.symm⟩ (fun h => by cases h)
      exact ⟨st3, .step hS0 (.step hS1 (.step hS2 (.refl (cfg := bao1xCfg) st3))),
        by rw [hPc3]; rfl, (hD3.trans hD2).trans hD1,
        hIrq2.trans (by rw [hC3]; exact IrqCsrsEq.refl _),
        fun reg hr => by rw [hR3]; exact hPres2 reg hr, (hLog3.trans hLog2).trans hLog1⟩
    | succ r' =>
      have hCond : (st2.mach.data.regs.get .a1 != 0#32) = true := by
        rw [hNextA1]; apply bne_iff_ne.mpr; intro heq; have := congrArg BitVec.toNat heq
        rw [BitVec.toNat_ofNat] at this; simp at this; omega
      obtain ⟨st3, hS2, hPc3, hD3, hR3, hC3, hLog3, _⟩ :=
        boot0Step_branch_ex (env := env) (st := st2) (pc := 0x6000_9576#32)
          (cond := true) (tgt := 0x6000_9552#32) (by rw [hPc2]; rfl) resetSensors_loop_dec.2.2.1
          ⟨hCond.symm, hBack36.symm⟩ (fun _ => by decide)
      obtain ⟨stEnd, hRest, hPcE, hDE, hIrqE, hPresE, hLogE⟩ :=
        ih st3 (Nat.succ_pos r') (by omega) hPc3 (by rw [hR3]; exact hNextA1)
      exact ⟨stEnd, .step hS0 (.step hS1 (.step hS2 hRest)),
        hPcE, hDE.trans ((hD3.trans hD2).trans hD1),
        (hIrq2.trans (by rw [hC3]; exact IrqCsrsEq.refl _)).trans hIrqE,
        fun reg hr => (hPresE reg hr).trans (by rw [hR3]; exact hPres2 reg hr),
        hLogE.trans ((hLog3.trans hLog2).trans hLog1)⟩

private theorem resetSensors_pre_ra_exec :
    (symExecSteps 5 { pc := PC_RESET_SENSORS, regs :=
      SymRegs.empty.set .ra (some 0x6000_36ca#32) }).map
      (fun s => (s.pc, s.regs.get .a0, s.regs.get .a1, s.regs.get .ra)) =
      some (0x6000_9552#32, some HW_GLUECHAIN_BASE, some 100#32, some 0x6000_36ca#32) := by
  decide

private theorem resetSensors_pre_ra_noCsr :
    symNoCsrSteps 5 { pc := PC_RESET_SENSORS, regs :=
      SymRegs.empty.set .ra (some 0x6000_36ca#32) } = true := by
  decide

private theorem resetSensors_post_ret_exec :
    (symExecSteps 25
      { pc := 0x6000_9578#32
      , regs :=
        (SymRegs.empty.set .a0 (some HW_GLUECHAIN_BASE)).set .ra (some 0x6000_36ca#32) }).map
      (fun s => (s.pc, s.emitted)) =
      some (0x6000_36ec#32, resetSensorsPost_emitted) := by
  rfl

private theorem resetSensors_post_ret_noCsr :
    symNoCsrSteps 25
      { pc := 0x6000_9578#32
      , regs :=
        (SymRegs.empty.set .a0 (some HW_GLUECHAIN_BASE)).set .ra (some 0x6000_36ca#32) } = true :=
          by
  decide


/-- Machine-code verification of `reset_sensors` (`0x6000_9520..0x6000_961c`) returning to
`0x6000_36ca → 0x6000_36ec`: establishes all 5 ordered `SENSORC` writes +
`CORESUB_SRAMTRM.SFR_RAMSEC = 0xf`,
preserving `dmem` and all CPU IRQ CSRs (`mstatus`, `mie`, `mim`). -/
theorem bao1xBoot0_reset_sensors (env : MmioEnv 32) (st0 : MmioState 32)
    (hPc0 : st0.mach.pc = pc64 PC_RESET_SENSORS)
    (hRa : st0.mach.data.regs.get .ra = 0x6000_36ca#32)
    (hLayout : Bao1xMmioMemLayout st0.mach.data.dmem) :
    ∃ st' pfx, Boot0Steps env 330 st0 st' ∧
      st'.mach.pc = pc64 0x6000_36ec#32 ∧
      st'.mach.data.dmem = st0.mach.data.dmem ∧
      Bao1xMmioMemLayout st'.mach.data.dmem ∧
      IrqCsrsEq st0.mach.data.csrs st'.mach.data.csrs ∧
      st'.mmioLog = pfx ++ st0.mmioLog ∧
      HasOrderedMmio pfx sensorc_spec ∧
      HasMmioEvent pfx (.write (HW_CORESUB_SRAMTRM_BASE + 0x030#32) 0xf#32 32) := by
  let symPre : SymBlockState :=
    { pc := PC_RESET_SENSORS, regs := SymRegs.empty.set .ra (some 0x6000_36ca#32) }
  have hMPre : symPre.matches st0 :=
    ⟨hPc0, symRegs_set_agrees_same .ra _ (SymRegs.empty_agrees _) hRa, fun _ h => by cases h⟩
  obtain ⟨sym1, st1, pfx1, hEq1, hObs1, hSteps1, hL1, hD1, hM1, hLog1, _⟩ :=
    symRun_pfx env 5 symPre (fun s =>
      (s.pc, s.regs.get .a0, s.regs.get .a1, s.regs.get .ra))
      (0x6000_9552#32, some HW_GLUECHAIN_BASE, some 100#32, some 0x6000_36ca#32)
      rfl hLayout (fun _ h => by cases h) hMPre resetSensors_pre_ra_exec
  have hIrq1 := symExecSteps_preserves_irqCsrs env 5 hLayout (fun _ h => by cases h)
    hMPre trivial hEq1 resetSensors_pre_ra_noCsr hSteps1
  have hPc1 : st1.mach.pc = pc64 0x6000_9552#32 := by
    have hp : sym1.pc = 0x6000_9552#32 := congrArg Prod.fst hObs1; rw [hM1.1, hp]
  obtain ⟨st2, hSteps2, hPc2, hD2, hIrq2, hPres2, hLog2⟩ :=
    resetSensors_delay_loop env 100 st1 (by decide) (Nat.le_refl _) hPc1
      (symRegs_get_eq hM1 (congrArg (fun x => x.2.2.1) hObs1))
  have ha0_2 : st2.mach.data.regs.get .a0 = HW_GLUECHAIN_BASE :=
    (hPres2 .a0 (by decide)).trans (symRegs_get_eq hM1 (congrArg (fun x => x.2.1) hObs1))
  have hRa2 : st2.mach.data.regs.get .ra = 0x6000_36ca#32 :=
    (hPres2 .ra (by decide)).trans (symRegs_get_eq hM1 (congrArg (fun x => x.2.2.2) hObs1))
  let symPost : SymBlockState :=
    { pc := 0x6000_9578#32
    , regs := (SymRegs.empty.set .a0 (some HW_GLUECHAIN_BASE)).set .ra (some 0x6000_36ca#32) }
  have hMPost : symPost.matches st2 :=
    ⟨hPc2,
      symRegs_set_agrees_same .ra _ (symRegs_set_agrees_same .a0 _ (SymRegs.empty_agrees _) ha0_2)
        hRa2,
     fun _ h => by cases h⟩
  obtain ⟨sym3, st3, pfx3, hEq3, hObs3, hSteps3, hL3, hD3, hM3, hLog3, hOrd3⟩ :=
    symRun_pfx env 25 symPost (fun s => (s.pc, s.emitted))
      (0x6000_36ec#32, resetSensorsPost_emitted)
      rfl (hD2.symm ▸ hL1) (fun _ h => by cases h) hMPost resetSensors_post_ret_exec
  have hIrq3 := symExecSteps_preserves_irqCsrs env 25 (hD2.symm ▸ hL1) (fun _ h => by cases h)
    hMPost trivial hEq3 resetSensors_post_ret_noCsr hSteps3
  have hPc3 : st3.mach.pc = pc64 0x6000_36ec#32 := by
    have hp : sym3.pc = 0x6000_36ec#32 := congrArg Prod.fst hObs3; rw [hM3.1, hp]
  have hEm3 : sym3.emitted = resetSensorsPost_emitted := congrArg Prod.snd hObs3
  rw [hEm3] at hOrd3
  have hSens : HasOrderedMmio (pfx3 ++ pfx1) sensorc_spec :=
    hasOrderedMmio_of_extends ⟨[],
      rfl⟩ (hasOrderedMmio_concat (l1 := pfx1) (evs1 :=
        []) trivial (hasOrderedMmio_subseq sensorc_sublist hOrd3))
  have hRamSec : HasMmioEvent (pfx3 ++
    pfx1) (.write (HW_CORESUB_SRAMTRM_BASE + 0x030#32) 0xf#32 32) :=
    List.mem_append_left pfx1
      (hasMmioEvent_of_hasOrderedMmio hOrd3 (by unfold resetSensorsPost_emitted; simp))
  have hLogAll : st3.mmioLog = (pfx3 ++ pfx1) ++ st0.mmioLog := by
    rw [hLog3, hLog2, hLog1, List.append_assoc]
  exact ⟨st3, pfx3 ++ pfx1, boot0Steps_trans (boot0Steps_trans hSteps1 hSteps2) hSteps3,
    hPc3, (hD3.trans hD2).trans hD1, hL3, (hIrq1.trans hIrq2).trans hIrq3,
    hLogAll, hSens, hRamSec⟩

/-! ### `irq_setup`, `IrqArray13` + `enable_irq(13)`, & `mesh_setup` -/

private theorem boot0Step_or_ex {env : MmioEnv 32} {st : MmioState 32} {pc : BitVec 32}
    {sz : Nat} {rd rs1 rs2 : Reg}
    (hPc : st.mach.pc = pc64 pc)
    (hDec : boot0FetchDecode pc = some (sz, ⟨.OR rd rs1 rs2⟩)) :
    ∃ st', Boot0Step env st st' ∧
      st'.mach.pc = pc64 (pc + BitVec.ofNat 32 sz) ∧
      st'.mach.data.dmem = st.mach.data.dmem ∧
      st'.mach.data.regs =
        st.mach.data.regs.set rd (st.mach.data.regs.get rs1 ||| st.mach.data.regs.get rs2) ∧
      st'.mach.data.csrs = { st.mach.data.csrs with mip := env.extMip st.tick } ∧
      st'.mmioLog = st.mmioLog ∧
      st'.tick = st.tick + 1 := by
  refine ⟨{ mach := ⟨{ st.mach.data with
                        regs :=
                          st.mach.data.regs.set rd
                            (st.mach.data.regs.get rs1 ||| st.mach.data.regs.get rs2)
                        csrs := { st.mach.data.csrs with mip := env.extMip st.tick } },
                     pc64 (pc + BitVec.ofNat 32 sz)⟩
          , mmioLog := st.mmioLog
          , tick := st.tick + 1 }, boot0Step_of_eval hPc hDec ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
  intro uCause
  unfold execDecoded Instr.interp Operation.interp MachineData.setReg
  dsimp only [evalEffectsMmio, Config.bits, Xlen.bits, bao1xCfg]
  rw [pc64_add_nat']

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
    apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]
  rw [pc32_pc64, hSe]; rfl

private theorem irq_setup_pre1_exec :
    (symExecSteps 10 { pc := 0x6000_3674#32, regs := SymRegs.empty }).map
      (fun s => (s.pc, s.csrs, s.emitted)) =
      some (0x6000_3692#32, [(0xbc0#12, 0#32), (0x305#12, 0x6000_22ce#32)], []) := by
  rfl

private theorem irq_setup_slli_exec :
    (symExecSteps 2 { pc := 0x6000_3698#32, regs := SymRegs.empty }).map
      (fun s => (s.pc, s.regs.get .a0, s.emitted)) =
      some (0x6000_369c#32, some 0x800#32, []) := by
  rfl

private theorem irq_setup_slli_noCsr :
    symNoCsrSteps 2 { pc := 0x6000_3698#32, regs := SymRegs.empty } = true := by
  decide

private theorem irq_setup_call_reset_exec :
    (symExecSteps 3 { pc := 0x6000_36a0#32, regs := SymRegs.empty }).map
      (fun s => (s.pc, s.regs.get .ra, s.emitted)) =
      some (PC_RESET_SENSORS, some 0x6000_36ca#32, []) := by
  rfl

private theorem irq_setup_call_reset_noCsr :
    symNoCsrSteps 3 { pc := 0x6000_36a0#32, regs := SymRegs.empty } = true := by
  decide

private theorem irq_setup_csrs_dec :
    boot0FetchDecode 0x6000_3692#32 = some (2, ⟨.ADDI .a0 .x0 (.int64 8)⟩) ∧
    boot0FetchDecode 0x6000_3694#32 = some (4, ⟨.CSRRS .x0 .a0 0x300#12⟩) ∧
    boot0FetchDecode 0x6000_369c#32 = some (4, ⟨.CSRRS .x0 .a0 0x304#12⟩) ∧
    boot0FetchDecode 0x6001_3dc2#32 = some (4, ⟨.CSRRS .a0 .x0 0xbc0#12⟩) ∧
    boot0FetchDecode 0x6001_3dc6#32 = some (2, ⟨.JALR .x0 .ra (.int64 0)⟩) ∧
    boot0FetchDecode 0x6000_3814#32 = some (2, ⟨.LUI .a1 (.int64 2)⟩) ∧
    boot0FetchDecode 0x6000_3816#32 = some (2, ⟨.OR .a0 .a0 .a1⟩) ∧
    boot0FetchDecode 0x6000_3818#32 = some (4, ⟨.AUIPC .ra (.int64 16)⟩) ∧
    boot0FetchDecode 0x6000_381c#32 = some (4, ⟨.JALR .ra .ra (.int64 1456)⟩) ∧
    boot0FetchDecode 0x6001_3dc8#32 = some (4, ⟨.CSRRW .x0 .a0 0xbc0#12⟩) ∧
    boot0FetchDecode 0x6001_3dcc#32 = some (2, ⟨.JALR .x0 .ra (.int64 0)⟩) ∧
    boot0FetchDecode 0x6000_3824#32 = some (4, ⟨.CSRRS .x0 .a0 0x304#12⟩) := by
  decide

@[expose] def irq13_spec : List (MmioEvent 32) :=
  [ .write (HW_IRQARRAY13_BASE + 0x004#32) 0xffff_ffff#32 32
  , .write (HW_IRQARRAY13_BASE + 0x008#32) 0xffff_ffff#32 32
  , .write (HW_IRQARRAY13_BASE + 0x010#32) 0xffff_ffff#32 32
  , .write (HW_IRQARRAY13_BASE + 0x014#32) 0xffff_ffff#32 32 ]

private theorem irq13_pre_exec :
    (symExecSteps 8 { pc := 0x6000_37fe#32, regs := SymRegs.empty }).map
      (fun s => (s.pc, s.regs.get .ra, s.emitted)) =
      some (PC_MIM_READ, some 0x6000_3814#32, irq13_spec) := by
  rfl

private theorem irq13_pre_noCsr :
    symNoCsrSteps 8 { pc := 0x6000_37fe#32, regs := SymRegs.empty } = true := by
  decide

private theorem irq13_mie_exec :
    (symExecSteps 2 { pc := 0x6000_3820#32, regs := SymRegs.empty }).map
      (fun s => (s.pc, s.regs.get .a0, s.emitted)) =
      some (0x6000_3824#32, some 0x800#32, []) := by
  rfl

private theorem irq13_mie_noCsr :
    symNoCsrSteps 2 { pc := 0x6000_3820#32, regs := SymRegs.empty } = true := by
  decide

@[expose] def mesh_spec : List (MmioEvent 32) :=
  [ .write (HW_MESH_BASE + 0x010#32) 0#32 32
  , .write (HW_MESH_BASE + 0x014#32) 0#32 32
  , .write (HW_MESH_BASE + 0x000#32) 0xa5a5_a5a5#32 32
  , .write (HW_MESH_BASE + 0x004#32) 0x5a5a_5a5a#32 32 ]

private theorem mesh_setup_exec :
    (symExecSteps 15 { pc := 0x6000_4404#32, regs := SymRegs.empty }).map
      (fun s => (s.pc, s.emitted)) =
      some (0x6000_44b4#32, mesh_spec) := by
  rfl

private theorem mesh_setup_noCsr :
    symNoCsrSteps 15 { pc := 0x6000_4404#32, regs := SymRegs.empty } = true := by
  decide


/-- **Theorem 6 (`bao1xBoot0_sram_irq_sensor_mesh_init`, `<= std3`):**
Directly on `bao1x-boot0.img` under `Boot0Steps`:
1. `irq_setup` + `reset_sensors` (`0x6000_3674..0x6000_36ec`, `348` steps): installs
   `mtvec = 0x6000_22ce` (`_start_trap_aligned`), clears `mim = 0`, sets `mstatus.MIE = 1`
   (`csrs.mstatus &&& 0x8 = 0x8`) and `mie.MEIE = 1` (`csrs.mie &&& 0x800 = 0x800`), runs
   `reset_sensors` (`GLUECHAIN`, 100-iter delay, all 5 ordered `SENSORC` writes, and
   `CORESUB_SRAMTRM.SFR_RAMSEC = 0xf`),
2. `IrqArray13` + `enable_irq(13)` (`0x6000_37fe..0x6000_3828`, `19` steps): writes all 4
   `HW_IRQARRAY13_BASE` registers with `0xffff_ffff`, sets `csrs.mim &&& 0x2000 = 0x2000`
   and `csrs.mie &&& 0x800 = 0x800`, preserving `csrs.mstatus`,
3. `mesh_setup` (`0x6000_4404..0x6000_44b4`, `15` steps): writes all 4 ordered `HW_MESH_BASE`
   registers (`0x10=0, 0x14=0, 0x00=0xa5a5_a5a5, 0x04=0x5a5a_5a5a`), preserving `IrqCsrsEq`,
4. Together with `CORESUB_SRAMTRM.SFR_SRAM0 = 0x8` (from Block 5A), establishes
   **`SramTrimInit ∧ IrqAndSensorInit`**! -/
theorem bao1xBoot0_sram_irq_sensor_mesh_init (env : MmioEnv 32) :
    (∀ st : MmioState 32, st.mach.pc = pc64 0x6000_3674#32 → Bao1xMmioMemLayout st.mach.data.dmem →
      ∃ st' pfx, Boot0Steps env 348 st st' ∧
        st'.mach.pc = pc64 0x6000_36ec#32 ∧
        st'.mach.data.dmem = st.mach.data.dmem ∧
        Bao1xMmioMemLayout st'.mach.data.dmem ∧
        st'.mach.data.csrs.mstatus &&& 0x8#32 = 0x8#32 ∧
        st'.mach.data.csrs.mie &&& 0x800#32 = 0x800#32 ∧
        st'.mach.data.csrs.mim = 0#32 ∧
        st'.mmioLog = pfx ++ st.mmioLog ∧
        HasOrderedMmio pfx sensorc_spec ∧
        HasMmioEvent pfx (.write (HW_CORESUB_SRAMTRM_BASE + 0x030#32) 0xf#32 32)) ∧
    (∀ st : MmioState 32, st.mach.pc = pc64 0x6000_37fe#32 → Bao1xMmioMemLayout st.mach.data.dmem →
      ∃ st' pfx, Boot0Steps env 19 st st' ∧
        st'.mach.pc = pc64 0x6000_3828#32 ∧
        st'.mach.data.dmem = st.mach.data.dmem ∧
        Bao1xMmioMemLayout st'.mach.data.dmem ∧
        st'.mach.data.csrs.mstatus = st.mach.data.csrs.mstatus ∧
        st'.mach.data.csrs.mie &&& 0x800#32 = 0x800#32 ∧
        st'.mach.data.csrs.mim &&& IRQARRAY13_IRQ_BIT = IRQARRAY13_IRQ_BIT ∧
        st'.mmioLog = pfx ++ st.mmioLog ∧
        HasOrderedMmio pfx irq13_spec) ∧
    (∀ st : MmioState 32, st.mach.pc = pc64 0x6000_4404#32 → Bao1xMmioMemLayout st.mach.data.dmem →
      ∃ st' pfx, Boot0Steps env 15 st st' ∧
        st'.mach.pc = pc64 0x6000_44b4#32 ∧
        st'.mach.data.dmem = st.mach.data.dmem ∧
        Bao1xMmioMemLayout st'.mach.data.dmem ∧
        IrqCsrsEq st.mach.data.csrs st'.mach.data.csrs ∧
        st'.mmioLog = pfx ++ st.mmioLog ∧
        HasOrderedMmio pfx mesh_spec) := by
  refine ⟨?_, ?_, ?_⟩
  · -- Part 1: irq_setup + reset_sensors (348 steps)
    intro st hPc hLayout
    obtain ⟨sym1, st1, pfx1, _, hObs1, hSteps1, hL1, hD1, hM1, hLog1, _⟩ :=
      symRun_pfx env 10 { pc := 0x6000_3674#32, regs := SymRegs.empty }
        (fun s => (s.pc, s.csrs, s.emitted))
        (0x6000_3692#32, [(0xbc0#12, 0#32), (0x305#12, 0x6000_22ce#32)], [])
        rfl hLayout (fun _ h => by cases h) ⟨hPc, SymRegs.empty_agrees _, fun _ h =>
          by cases h⟩ irq_setup_pre1_exec
    have hPc1 : st1.mach.pc = pc64 0x6000_3692#32 := by
      have hp : sym1.pc = 0x6000_3692#32 := congrArg Prod.fst hObs1; rw [hM1.1, hp]
    have hCsrs1 : sym1.csrs = [(0xbc0#12, 0#32), (0x305#12, 0x6000_22ce#32)] :=
      congrArg (fun x => x.2.1) hObs1
    have hMim1 : st1.mach.data.csrs.mim = 0#32 :=
      symCsrs_read_eq (csr := 0xbc0#12) hM1 (by rw [hCsrs1]; exact List.mem_cons_self ..)
    obtain ⟨st2, hS2, hPc2, hD2, hR2, hC2, hLog2, _⟩ :=
      boot0Step_addi_ex (env := env) hPc1 irq_setup_csrs_dec.1
    obtain ⟨st3, hS3, hPc3, hD3, _, hC3, hLog3, _⟩ :=
      boot0Step_csrrs_ex (env := env) (st :=
        st2) (by rw [hPc2]; rfl) irq_setup_csrs_dec.2.1 (by decide)
    have hMstat3 : st3.mach.data.csrs.mstatus &&& 0x8#32 = 0x8#32 := by
      rw [hC3]; dsimp only [CsrFile.write, CsrFile.read]
      rw [hR2, regFile_get_set_eq _ .a0 (by decide)]
      change (st2.mach.data.csrs.mstatus ||| (0#32 + (8 : Int64).toBitVec.setWidth 32)) &&& 0x8#32 =
        0x8#32
      have h8 : 0#32 + (8 : Int64).toBitVec.setWidth 32 = 0x8#32 := by decide
      rw [h8]; exact bv32_or_and_self _ _
    have hMim3 : st3.mach.data.csrs.mim = 0#32 := by
      rw [hC3]; dsimp only [CsrFile.write]; rw [hC2]; exact hMim1
    obtain ⟨sym4, st4, pfx4, hEq4, hObs4, hSteps4, hL4, hD4, hM4, hLog4, _⟩ :=
      symRun_pfx env 2 { pc := 0x6000_3698#32, regs := SymRegs.empty }
        (fun s => (s.pc, s.regs.get .a0, s.emitted)) (0x6000_369c#32, some 0x800#32, [])
        rfl (hD3.symm ▸ hD2.symm ▸ hL1) (fun _ h => by cases h)
        ⟨by rw [hPc3]; rfl, SymRegs.empty_agrees _, fun _ h => by cases h⟩ irq_setup_slli_exec
    have hIrq4 :=
      symExecSteps_preserves_irqCsrs env 2 (sym := { pc := 0x6000_3698#32, regs := SymRegs.empty })
      (hD3.symm ▸ hD2.symm ▸ hL1) (fun _ h => by cases h)
      ⟨by rw [hPc3]; rfl, SymRegs.empty_agrees _, fun _ h =>
        by cases h⟩ trivial hEq4 irq_setup_slli_noCsr hSteps4
    have hPc4 : st4.mach.pc = pc64 0x6000_369c#32 := by
      have hp : sym4.pc = 0x6000_369c#32 := congrArg Prod.fst hObs4; rw [hM4.1, hp]
    obtain ⟨st5, hS5, hPc5, hD5, _, hC5, hLog5, _⟩ :=
      boot0Step_csrrs_ex (env := env) (st := st4) hPc4 irq_setup_csrs_dec.2.2.1 (by decide)
    have hMstat5 : st5.mach.data.csrs.mstatus &&& 0x8#32 = 0x8#32 := by
      rw [hC5]; dsimp only [CsrFile.write]; rw [hIrq4.1]; exact hMstat3
    have hMie5 : st5.mach.data.csrs.mie &&& 0x800#32 = 0x800#32 := by
      rw [hC5]; dsimp only [CsrFile.write, CsrFile.read]
      rw [symRegs_get_eq hM4 (congrArg (fun x => x.2.1) hObs4)]
      exact bv32_or_and_self _ _
    have hMim5 : st5.mach.data.csrs.mim = 0#32 := by
      rw [hC5]; dsimp only [CsrFile.write]; rw [hIrq4.2.2]; exact hMim3
    obtain ⟨sym6, st6, pfx6, hEq6, hObs6, hSteps6, hL6, hD6, hM6, hLog6, _⟩ :=
      symRun_pfx env 3 { pc := 0x6000_36a0#32, regs := SymRegs.empty }
        (fun s => (s.pc, s.regs.get .ra, s.emitted)) (PC_RESET_SENSORS, some 0x6000_36ca#32, [])
        rfl (hD5.symm ▸ hL4) (fun _ h => by cases h)
        ⟨by rw [hPc5]; rfl, SymRegs.empty_agrees _, fun _ h => by cases h⟩ irq_setup_call_reset_exec
    have hIrq6 :=
      symExecSteps_preserves_irqCsrs env 3 (sym := { pc := 0x6000_36a0#32, regs := SymRegs.empty })
      (hD5.symm ▸ hL4) (fun _ h => by cases h)
      ⟨by rw [hPc5]; rfl, SymRegs.empty_agrees _, fun _ h =>
        by cases h⟩ trivial hEq6 irq_setup_call_reset_noCsr hSteps6
    have hPc6 : st6.mach.pc = pc64 PC_RESET_SENSORS := by
      have hp : sym6.pc = PC_RESET_SENSORS := congrArg Prod.fst hObs6; rw [hM6.1, hp]
    obtain ⟨st7, pfx7, hSteps7, hPc7, hD7, hL7, hIrq7, hLog7, hSens7, hRamSec7⟩ :=
      bao1xBoot0_reset_sensors env st6 hPc6 (symRegs_get_eq hM6 (congrArg (fun x =>
        x.2.1) hObs6)) hL6
    let pfxAll := pfx7 ++ pfx6 ++ pfx4 ++ pfx1
    have hLogAll : st7.mmioLog = pfxAll ++ st.mmioLog := by
      dsimp only [pfxAll]
      rw [hLog7, hLog6, hLog5, hLog4, hLog3, hLog2, hLog1]
      simp [List.append_assoc]
    have hStepsAll : Boot0Steps env 348 st st7 :=
      boot0Steps_trans hSteps1
        (.step hS2 (.step hS3
          (boot0Steps_trans hSteps4 (.step hS5 (boot0Steps_trans hSteps6 hSteps7)))))
    have hIrq57 : IrqCsrsEq st5.mach.data.csrs st7.mach.data.csrs := hIrq6.trans hIrq7
    exact ⟨st7, pfxAll, hStepsAll, hPc7,
      (((((hD7.trans hD6).trans hD5).trans hD4).trans hD3).trans hD2).trans hD1, hL7,
      by rw [hIrq57.1]; exact hMstat5, by rw [hIrq57.2.1]; exact hMie5,
      by rw [hIrq57.2.2]; exact hMim5,
      hLogAll,
      hasOrderedMmio_concat (l1 := pfx6 ++ pfx4 ++ pfx1) (evs1 := []) trivial hSens7 |> fun h => by
        simpa [pfxAll, List.append_assoc] using h,
      by dsimp only [pfxAll]; simp only [List.append_assoc]; exact List.mem_append_left _ hRamSec7⟩
  · -- Part 2: IrqArray13 + enable_irq(13) (19 steps)
    intro st hPc hLayout
    obtain ⟨sym1, st1, pfx1, hEq1, hObs1, hSteps1, hL1, hD1, hM1, hLog1, hOrd1⟩ :=
      symRun_pfx env 8 { pc := 0x6000_37fe#32, regs := SymRegs.empty }
        (fun s => (s.pc, s.regs.get .ra, s.emitted)) (PC_MIM_READ, some 0x6000_3814#32, irq13_spec)
        rfl hLayout (fun _ h => by cases h) ⟨hPc, SymRegs.empty_agrees _, fun _ h =>
          by cases h⟩ irq13_pre_exec
    have hIrq1 :=
      symExecSteps_preserves_irqCsrs env 8 (sym := { pc := 0x6000_37fe#32, regs := SymRegs.empty })
      hLayout (fun _ h => by cases h)
      ⟨hPc, SymRegs.empty_agrees _, fun _ h => by cases h⟩ trivial hEq1 irq13_pre_noCsr hSteps1
    have hPc1 : st1.mach.pc = pc64 PC_MIM_READ := by
      have hp : sym1.pc = PC_MIM_READ := congrArg Prod.fst hObs1; rw [hM1.1, hp]
    have hRa1 : st1.mach.data.regs.get .ra = 0x6000_3814#32 :=
      symRegs_get_eq hM1 (congrArg (fun x => x.2.1) hObs1)
    have hEm1 : sym1.emitted = irq13_spec := congrArg (fun x => x.2.2) hObs1
    rw [hEm1] at hOrd1
    -- mim::read (2 steps: csrrs a0, 0xbc0, x0; c.jr ra)
    obtain ⟨st2, hS2, hPc2, hD2, hR2, hC2, hLog2, _⟩ :=
      boot0Step_csrrs_ex (env := env) (st := st1) hPc1 irq_setup_csrs_dec.2.2.2.1 (by decide)
    have hA0_2 : st2.mach.data.regs.get .a0 = st1.mach.data.csrs.mim := by
      rw [hR2, regFile_get_set_eq _ .a0 (by decide)]; rfl
    have hRa2 : st2.mach.data.regs.get .ra = 0x6000_3814#32 := by
      rw [hR2, regFile_get_set_ne _ .a0 .ra (by decide)]; exact hRa1
    obtain ⟨st3, hS3, hPc3, hD3, hR3, hC3, hLog3, _⟩ :=
      boot0Step_jalr_ex (env := env) (st := st2) (by rw [hPc2]; rfl) irq_setup_csrs_dec.2.2.2.2.1
        (tgt := 0x6000_3814#32) (by rw [hRa2]; decide) (by decide)
    -- 0x6000_3814..0x6000_381c: lui a1, 2; or a0, a0, a1; auipc ra, 16; jalr ra, 1456(ra)
    obtain ⟨st4, hS4, hPc4, hD4, hR4, hC4, hLog4, _⟩ :=
      boot0Step_lui_ex (env := env) (st := st3) hPc3 irq_setup_csrs_dec.2.2.2.2.2.1
    obtain ⟨st5, hS5, hPc5, hD5, hR5, hC5, hLog5, _⟩ :=
      boot0Step_or_ex (env := env) (st := st4) (by rw [hPc4]; rfl) irq_setup_csrs_dec.2.2.2.2.2.2.1
    have hA0_5 : st5.mach.data.regs.get .a0 = st1.mach.data.csrs.mim ||| IRQARRAY13_IRQ_BIT := by
      rw [hR5, regFile_get_set_eq _ .a0 (by decide), hR4, regFile_get_set_ne _ .a1 .a0 (by decide),
          regFile_get_set_eq _ .a1 (by decide), hR3, regFile_get_set_ne _ .x0 .a0 (by decide),
            hA0_2]
      rfl
    obtain ⟨st6, hS6, hPc6, hD6, hR6, hC6, hLog6, _⟩ :=
      boot0Step_auipc_ex (env := env) (st :=
        st5) (by rw [hPc5]; rfl) irq_setup_csrs_dec.2.2.2.2.2.2.2.1
    have hRa6 : st6.mach.data.regs.get .ra = 0x6001_3818#32 := by
      rw [hR6, regFile_get_set_eq _ .ra (by decide)]; decide
    obtain ⟨st7, hS7, hPc7, hD7, hR7, hC7, hLog7, _⟩ :=
      boot0Step_jalr_ex (env := env) (st :=
        st6) (by rw [hPc6]; rfl) irq_setup_csrs_dec.2.2.2.2.2.2.2.2.1
        (tgt := PC_MIM_WRITE) (by rw [hRa6]; decide) (by decide)
    -- mim::write (2 steps: csrrw x0, 0xbc0, a0; c.jr ra -> 0x6000_3820)
    obtain ⟨st8, hS8, hPc8, hD8, hR8, hC8, hLog8, _⟩ :=
      boot0Step_csrrw_ex (env := env) (st :=
        st7) hPc7 irq_setup_csrs_dec.2.2.2.2.2.2.2.2.2.1 (by decide)
    have hA0_7 : st7.mach.data.regs.get .a0 = st1.mach.data.csrs.mim ||| IRQARRAY13_IRQ_BIT := by
      rw [hR7, regFile_get_set_ne _ .ra .a0 (by decide), hR6,
        regFile_get_set_ne _ .ra .a0 (by decide), hA0_5]
    have hRa8 : st8.mach.data.regs.get .ra = 0x6000_3820#32 := by
      rw [hR8, regFile_get_set_ne _ .x0 .ra (by decide), hR7, regFile_get_set_eq _ .ra (by decide)]
      decide
    obtain ⟨st9, hS9, hPc9, hD9, _, hC9, hLog9, _⟩ :=
      boot0Step_jalr_ex (env := env) (st :=
        st8) (by rw [hPc8]; rfl) irq_setup_csrs_dec.2.2.2.2.2.2.2.2.2.2.1
        (tgt := 0x6000_3820#32) (by rw [hRa8]; decide) (by decide)
    have hD90 : st9.mach.data.dmem = st.mach.data.dmem :=
      (((((((hD9.trans hD8).trans hD7).trans hD6).trans hD5).trans hD4).trans hD3).trans hD2).trans
        hD1
    have hMstat9 : st9.mach.data.csrs.mstatus = st.mach.data.csrs.mstatus := by
      rw [hC9, hC8]; dsimp only [CsrFile.write]; rw [hC7, hC6, hC5, hC4, hC3, hC2]; exact hIrq1.1
    have hMim9 : st9.mach.data.csrs.mim = st1.mach.data.csrs.mim ||| IRQARRAY13_IRQ_BIT := by
      rw [hC9, hC8]; dsimp only [CsrFile.write]; exact hA0_7
    -- 0x6000_3820..0x6000_3824 (2 steps) + csrrs mie |= 0x800 (1 step -> 0x6000_3828)
    obtain ⟨sym10, st10, pfx10, hEq10, hObs10, hSteps10, hL10, hD10, hM10, hLog10, _⟩ :=
      symRun_pfx env 2 { pc := 0x6000_3820#32, regs := SymRegs.empty }
        (fun s => (s.pc, s.regs.get .a0, s.emitted)) (0x6000_3824#32, some 0x800#32, [])
        rfl (hD90.symm ▸ hLayout) (fun _ h => by cases h)
        ⟨hPc9, SymRegs.empty_agrees _, fun _ h => by cases h⟩ irq13_mie_exec
    have hIrq10 :=
      symExecSteps_preserves_irqCsrs env 2 (sym := { pc := 0x6000_3820#32, regs := SymRegs.empty })
      (hD90.symm ▸ hLayout) (fun _ h => by cases h)
      ⟨hPc9, SymRegs.empty_agrees _, fun _ h => by cases h⟩ trivial hEq10 irq13_mie_noCsr hSteps10
    have hPc10 : st10.mach.pc = pc64 0x6000_3824#32 := by
      have hp : sym10.pc = 0x6000_3824#32 := congrArg Prod.fst hObs10; rw [hM10.1, hp]
    obtain ⟨st11, hS11, hPc11, hD11, _, hC11, hLog11, _⟩ :=
      boot0Step_csrrs_ex (env := env) (st :=
        st10) hPc10 irq_setup_csrs_dec.2.2.2.2.2.2.2.2.2.2.2 (by decide)
    have hStepsAll : Boot0Steps env 19 st st11 :=
      boot0Steps_trans hSteps1
        (.step hS2 (.step hS3 (.step hS4 (.step hS5 (.step hS6 (.step hS7 (.step hS8 (.step hS9
          (boot0Steps_trans hSteps10 (.step hS11 (.refl (cfg := bao1xCfg) st11)))))))))))
    have hLogAll : st11.mmioLog = (pfx10 ++ pfx1) ++ st.mmioLog := by
      rw [hLog11, hLog10, hLog9, hLog8, hLog7, hLog6, hLog5, hLog4, hLog3, hLog2, hLog1,
        List.append_assoc]
    exact ⟨st11, pfx10 ++ pfx1, hStepsAll, by rw [hPc11]; rfl, (hD11.trans hD10).trans hD90,
      hD11.symm ▸ hL10,
      by rw [hC11]; dsimp only [CsrFile.write]; rw [hIrq10.1]; exact hMstat9,
      (by rw [hC11]; dsimp only [CsrFile.write, CsrFile.read]
          rw [symRegs_get_eq hM10 (congrArg (fun x => x.2.1) hObs10)]
          exact bv32_or_and_self _ _),
      by rw [hC11]; dsimp only [CsrFile.write]; rw [hIrq10.2.2, hMim9]; exact bv32_or_and_self _ _,
      hLogAll, hasOrderedMmio_of_extends ⟨pfx10, rfl⟩ hOrd1⟩
  · -- Part 3: mesh_setup (15 steps)
    intro st hPc hLayout
    obtain ⟨sym', st', pfx, hEq, hObs, hSteps, hL', hD', hM', hLog', hOrd'⟩ :=
      symRun_pfx env 15 { pc := 0x6000_4404#32, regs := SymRegs.empty }
        (fun s => (s.pc, s.emitted)) (0x6000_44b4#32, mesh_spec)
        rfl hLayout (fun _ h => by cases h) ⟨hPc, SymRegs.empty_agrees _, fun _ h =>
          by cases h⟩ mesh_setup_exec
    have hIrq :=
      symExecSteps_preserves_irqCsrs env 15 (sym := { pc := 0x6000_4404#32, regs := SymRegs.empty })
      hLayout (fun _ h => by cases h)
      ⟨hPc, SymRegs.empty_agrees _, fun _ h => by cases h⟩ trivial hEq mesh_setup_noCsr hSteps
    have hPc' : st'.mach.pc = pc64 0x6000_44b4#32 := by
      have hp : sym'.pc = 0x6000_44b4#32 := congrArg Prod.fst hObs; rw [hM'.1, hp]
    have hEm : sym'.emitted = mesh_spec := congrArg Prod.snd hObs
    rw [hEm] at hOrd'
    exact ⟨st', pfx, hSteps, hPc', hD', hL', hIrq, hLog', hOrd'⟩

/-! ## 7. Theorem 7: On-Chip `CramsocTimer` (`timer0`) Initialization (`Timer0Init`) -/

private def timer0_spec : List (MmioEvent 32) :=
  [ .write (HW_TIMER0_BASE + 0x01c#32) 0#32 32
  , .write (HW_TIMER0_BASE + 0x018#32) 1#32 32
  , .write (HW_TIMER0_BASE + 0x008#32) 0#32 32
  , .write (HW_TIMER0_BASE + 0x000#32) 0#32 32
  , .write (HW_TIMER0_BASE + 0x004#32) TIMER0_RELOAD_1MS 32
  , .write (HW_TIMER0_BASE + 0x008#32) 1#32 32 ]

private theorem timer0_init_exec :
    (symExecSteps 8
      { pc := 0x6000_3994#32
      , regs := (((SymRegs.empty.set .s6 (some HW_TIMER0_BASE)).set .a5 (some HW_TIMER0_BASE)).set
                   .a0 (some 1#32)).set .a2 (some 0x0005_5000#32) }).map
      (fun s => (s.pc, s.emitted)) =
      some (0x6000_39d2#32, timer0_spec) := by
  rfl

private theorem timer0_init_noCsr :
    symNoCsrSteps 8
      { pc := 0x6000_3994#32
      , regs := (((SymRegs.empty.set .s6 (some HW_TIMER0_BASE)).set .a5 (some HW_TIMER0_BASE)).set
                   .a0 (some 1#32)).set .a2 (some 0x0005_5000#32) } = true := by
  decide

/-- **Theorem 7 (`bao1xBoot0_timer0_init`, `<= std3`):**
Directly on `bao1x-boot0.img` under `Boot0Steps`:
Executes the exact 8-instruction `setup_timer` block (`0x6000_3994..0x6000_39d2`) configuring M1
`CramsocTimer` (`HW_TIMER0_BASE = 0xE001_C000`) with `RELOAD = 350_000` (1 ms @ 350 MHz) and
`EN = 1`, establishing **`Timer0Init`** while preserving `dmem` and all CPU IRQ CSRs! -/
theorem bao1xBoot0_timer0_init (env : MmioEnv 32) (st0 : MmioState 32)
    (hPc0 : st0.mach.pc = pc64 0x6000_3994#32)
    (hs6 : st0.mach.data.regs.get .s6 = HW_TIMER0_BASE)
    (ha5 : st0.mach.data.regs.get .a5 = HW_TIMER0_BASE)
    (ha0 : st0.mach.data.regs.get .a0 = 1#32)
    (ha2 : st0.mach.data.regs.get .a2 = 0x0005_5000#32)
    (hLayout : Bao1xMmioMemLayout st0.mach.data.dmem) :
    ∃ st' pfx, Boot0Steps env 8 st0 st' ∧
      st'.mach.pc = pc64 0x6000_39d2#32 ∧
      st'.mach.data.dmem = st0.mach.data.dmem ∧
      Bao1xMmioMemLayout st'.mach.data.dmem ∧
      IrqCsrsEq st0.mach.data.csrs st'.mach.data.csrs ∧
      st'.mmioLog = pfx ++ st0.mmioLog ∧
      Timer0Init pfx ∧
      Timer0Init st'.mmioLog := by
  let symIn : SymBlockState :=
    { pc := 0x6000_3994#32
    , regs := (((SymRegs.empty.set .s6 (some HW_TIMER0_BASE)).set .a5 (some HW_TIMER0_BASE)).set
                 .a0 (some 1#32)).set .a2 (some 0x0005_5000#32) }
  have hMIn : symIn.matches st0 :=
    ⟨hPc0,
      symRegs_set_agrees_same .a2 _ (symRegs_set_agrees_same .a0 _ (symRegs_set_agrees_same .a5 _
      (symRegs_set_agrees_same .s6 _ (SymRegs.empty_agrees _) hs6) ha5) ha0) ha2,
     fun _ h => by cases h⟩
  obtain ⟨sym', st', pfx, hEq, hObs, hSteps, hL', hD', hM', hLog', hOrd'⟩ :=
    symRun_pfx env 8 symIn (fun s => (s.pc, s.emitted)) (0x6000_39d2#32, timer0_spec)
      rfl hLayout (fun _ h => by cases h) hMIn timer0_init_exec
  have hIrq := symExecSteps_preserves_irqCsrs env 8 hLayout (fun _ h => by cases h)
    hMIn trivial hEq timer0_init_noCsr hSteps
  have hPc' : st'.mach.pc = pc64 0x6000_39d2#32 := by
    have hp : sym'.pc = 0x6000_39d2#32 := congrArg Prod.fst hObs; rw [hM'.1, hp]
  have hEm : sym'.emitted = timer0_spec := congrArg Prod.snd hObs
  rw [hEm] at hOrd'
  exact ⟨st', pfx, hSteps, hPc', hD', hL', hIrq, hLog', hOrd',
    by rw [hLog']; exact hasOrderedMmio_concat (l1 := st0.mmioLog) (evs1 := []) trivial hOrd'⟩


end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0
