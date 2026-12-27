/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.BaoWeb2k1p.Core2Harness
import Kraken.RISCV.Regs
import LeanQbe.T.Logic.FrameCalc.WnfTactics
meta import LeanQbe.T.Logic.FrameCalc.WnfTactics

/-!
# Core 2 Command-Loop Dispatcher, `GET_CYC` & Register-Scrubbing `HALT` (`Core2Dispatch`)

Verified `Core2Exec` specifications for `.Lcmd_get_cyc` (`0x09c → 0x020`), `.L_cmd_halt`
(`0x0b0 → 0x0c8` trapped, zeroizing `x5..x15` and `x26`), and `.Lcmd_loop` + `.Lcmd_jtbl`
dispatch (`0x020 → core2CmdEntryPc op`) across all 16 opcodes of `baoweb_2k1p_768_c2`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.BaoWeb2k1p

open Kraken.RISCV
open Kraken.RISCV.CT
open LeanQbe.T.Examples.Quartz.Bao1x.Bio
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit

@[expose] public section

/-! ## 4. `.Lcmd_get_cyc` (`0x09c → 0x020`) & `.L_cmd_halt` (`0x0b0 → 0x0c8` Trapped) -/

/-- Exact PC trace of `.Lcmd_get_cyc` (`0x09c → 0x020`). -/
def c2CmdGetCycPcs (resetTot : Bool) : List (BitVec 32) :=
  [0x09c#32, 0x0a0#32, 0x0a2#32, 0x0a4#32, 0x0a6#32, 0x0a8#32, 0x0aa#32] ++
  (if resetTot then [0x0ac#32, 0x0ae#32] else []) ++ c2WaitEmptyPcs

/-- **`.Lcmd_get_cyc` (`0x09c → 0x020`) `Core2Exec` Spec:** outputs `[st[1], st[2], 2#2 ++ clk]`
to `FIFO2` (drained by host), resets `st[2] := 0` when `arg ≠ 0`, waits on `ev[28]`, and
restores `Core2LoopInv`. -/
theorem core2_cmd_get_cyc_exec {c₀ : BioCoreState} {sh₀ : BioSharedState}
    {st : Fin 392 → BitVec 32} {arg : BitVec 32} (clk : BitVec 30)
    (hnt : c₀.trapped = false) (hnp : c₀.pendingWb = none) (hpc : c₀.pc = 0x09c#32)
    (hx2 : c₀.regs.get .x2 = 0x09e0#32) (hx3 : c₀.regs.get .x3 = 3329#32)
    (hx12 : c₀.regs.get .x12 = arg)
    (hst4 : st ⟨4, by decide⟩ = 0x0758#32)
    (him : Core2ImemLoaded sh₀.imems)
    (hst : readBioWords 2 sh₀ 0x09e0#32 392 = List.ofFn st)
    (hemp : ∀ f : Fin 3, (sh₀.fifos.get ⟨f.val, by omega⟩).entries = [])
    (hcfg : Core2Fifo2EmptyEvCfg sh₀.fifoEvents) :
    let resetTot := arg != 0#32
    let st' := if resetTot then c2StackSet st ⟨2, by decide⟩ 0#32 else st
    let outWs := [st ⟨1, by decide⟩, st ⟨2, by decide⟩, 2#2 ++ clk]
    ∃ c₁ sh₁ ops,
      Core2Exec c₀ sh₀ c₁ sh₁ [] outWs ops (c2CmdGetCycPcs resetTot) ∧
      Core2LoopInv st' c₁ sh₁ ∧
      (∀ f' : FifoId, f' ≠ ⟨2, by decide⟩ → sh₁.fifos.get f' = sh₀.fifos.get f') ∧
      sh₁.eventBits = sh₀.eventBits ∧ sh₁.fifoEvents = sh₀.fifoEvents := by
  intro resetTot st' outWs
  have l0 := c2_step_lw_stack (regs := c₀.toScratchRegFile) (st := st) (csrs := {})
    (idx := ⟨1, by decide⟩) (by decide)
    (c2_fd 0x09c 4 ⟨.LW .x10 { base := .x2, offset := .int64 4 }⟩ (by decide +kernel))
    (by rw [c₀.toScratchRegFile_get_lt16 (by decide), hx2]; decide)
  let rl1 := c₀.toScratchRegFile.set .x10 (st ⟨1, by decide⟩)
  have l1 := c2_step_lw_stack (regs := rl1) (st := st) (csrs := {})
    (idx := ⟨2, by decide⟩) (by decide)
    (c2_fd 0x0a0 2 ⟨.LW .x11 { base := .x2, offset := .int64 8 }⟩ (by decide +kernel))
    (by dsimp only [rl1]; rw [RegFile.get_set_of_ne _ (by decide),
      c₀.toScratchRegFile_get_lt16 (by decide), hx2]; decide)
  let rl2 := rl1.set .x11 (st ⟨2, by decide⟩)
  obtain ⟨cA, shA, hExA, hntA, hnpA, hpcA, hregA, _, _, himA, hstA, hfifA, hevA, hfevA⟩ :=
    c2Reach_to_coreIoExec (by decide) (by decide) (by decide) hnt hnp hpc him hst
      (l0.trans l1) (c2LeakSafe_check_events _ (by decide +kernel))
  have hClk := core2_io_clkRead (c := cA) (sh := shA) (pc := 0x0a2) (sz := 2) (rd := .x13)
    (ins := ⟨.ADD .x13 .x0 .x31⟩) clk hntA hnpA hpcA himA
    (by decide +kernel) (Or.inr rfl) (by decide) (by decide)
  let cB : BioCoreState :=
    { cA with pc := ((0x0a2#32 &&& ~~~1#32) + 2#32) &&& ~~~1#32,
              regs := cA.regs.set .x13 (2#2 ++ clk) }
  have hpcB : cB.pc = 0x0a4#32 := by dsimp only [cB]; decide
  have hB10 : cB.regs.get .x10 = st ⟨1, by decide⟩ := by
    dsimp only [cB]; rw [BioRegs.get_set_of_ne _ (by decide), hregA .x10 (by decide)]
    dsimp only [rl2, rl1]
    rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_same _ (by decide)]
  have hB11 : cB.regs.get .x11 = st ⟨2, by decide⟩ := by
    dsimp only [cB]
    rw [BioRegs.get_set_of_ne _ (by decide), hregA .x11 (by decide)]
    exact RegFile.get_set_same _ (by decide) _
  have hB13 : cB.regs.get .x13 = 2#2 ++ clk := by
    dsimp only [cB]; exact BioRegs.get_set_same _ (by decide) (by decide) _
  -- Push 3 words on FIFO2, draining after each push (depth ≤ 1 < 9)
  have hEmp2A : (shA.fifos.get ⟨2, by decide⟩).entries = [] := by
    rw [hfifA]; exact hemp ⟨2, by decide⟩
  have hP0 := core2_io_fifoPush2 (c := cB) (sh := shA) (pc := 0x0a4) (sz := 2) (rs := .x10)
    (es := []) (ins := ⟨.ADD .x18 .x0 .x10⟩) 0#30 hntA hnpA hpcB himA
    (by decide +kernel) (Or.inr rfl) (by decide) hEmp2A (by decide)
  let cC := { cB with pc := ((0x0a4#32 &&& ~~~1#32) + 2#32) &&& ~~~1#32 }
  let shP0 : BioSharedState :=
    { shA with
      fifos := shA.fifos.set ⟨2, by decide⟩ ((shA.fifos.get ⟨2, by decide⟩).push (st ⟨1,
                                      by decide⟩)) }
  have hEnt0 : (shP0.fifos.get ⟨2, by decide⟩).entries = [st ⟨1, by decide⟩] := by
    simpa only [shP0, hB10, List.nil_append] using hP0.2.2.1
  let shD0 : BioSharedState :=
    { shP0 with fifos := shP0.fifos.set ⟨2, by decide⟩ (shP0.fifos.get ⟨2, by decide⟩).pop.2 }
  have hEmpD0 : (shD0.fifos.get ⟨2, by decide⟩).entries = [] := by
    dsimp only [shD0]; rw [Vec4.get_set_same, BioFifo.pop, hEnt0]
  have hpcC : cC.pc = 0x0a6#32 := by dsimp only [cC]; decide
  have hP1 := core2_io_fifoPush2 (c := cC) (sh := shD0) (pc := 0x0a6) (sz := 2) (rs := .x11)
    (es := []) (ins := ⟨.ADD .x18 .x0 .x11⟩) 0#30 hntA hnpA hpcC himA
    (by decide +kernel) (Or.inr rfl) (by decide) hEmpD0 (by decide)
  let cD := { cC with pc := ((0x0a6#32 &&& ~~~1#32) + 2#32) &&& ~~~1#32 }
  let shP1 : BioSharedState :=
    { shD0 with
      fifos := shD0.fifos.set ⟨2, by decide⟩ ((shD0.fifos.get ⟨2, by decide⟩).push (st ⟨2,
                                       by decide⟩)) }
  have hEnt1 : (shP1.fifos.get ⟨2, by decide⟩).entries = [st ⟨2, by decide⟩] := by
    simpa only [shP1, cC, hB11, List.nil_append] using hP1.2.2.1
  let shD1 : BioSharedState :=
    { shP1 with fifos := shP1.fifos.set ⟨2, by decide⟩ (shP1.fifos.get ⟨2, by decide⟩).pop.2 }
  have hEmpD1 : (shD1.fifos.get ⟨2, by decide⟩).entries = [] := by
    dsimp only [shD1]; rw [Vec4.get_set_same, BioFifo.pop, hEnt1]
  have hpcD : cD.pc = 0x0a8#32 := by dsimp only [cD]; decide
  have hP2 := core2_io_fifoPush2 (c := cD) (sh := shD1) (pc := 0x0a8) (sz := 2) (rs := .x13)
    (es := []) (ins := ⟨.ADD .x18 .x0 .x13⟩) 0#30 hntA hnpA hpcD himA
    (by decide +kernel) (Or.inr rfl) (by decide) hEmpD1 (by decide)
  let cE := { cD with pc := ((0x0a8#32 &&& ~~~1#32) + 2#32) &&& ~~~1#32 }
  let shP2 : BioSharedState :=
    { shD1 with
      fifos := shD1.fifos.set ⟨2, by decide⟩ ((shD1.fifos.get ⟨2, by decide⟩).push (2#2 ++ clk)) }
  have hEnt2 : (shP2.fifos.get ⟨2, by decide⟩).entries = [2#2 ++ clk] := by
    simpa only [shP2, cD, cC, hB13, List.nil_append] using hP2.2.2.1
  let shD2 : BioSharedState :=
    { shP2 with fifos := shP2.fifos.set ⟨2, by decide⟩ (shP2.fifos.get ⟨2, by decide⟩).pop.2 }
  have hEmpD2 : (shD2.fifos.get ⟨2, by decide⟩).entries = [] := by
    dsimp only [shD2]; rw [Vec4.get_set_same, BioFifo.pop, hEnt2]
  have hOthD2 : ∀ f' : FifoId, f' ≠ ⟨2, by decide⟩ → shD2.fifos.get f' = sh₀.fifos.get f' := by
    intro f' hf'
    dsimp only [shD2, shP2, shD1, shP1, shD0, shP0]
    repeat rw [Vec4.get_set_of_ne _ hf'.symm]
    rw [hfifA]
  have hpcE : cE.pc = 0x0aa#32 := by dsimp only [cE]; decide
  have hE2 : cE.regs.get .x2 = 0x09e0#32 := by
    dsimp only [cE, cD, cC, cB]; rw [BioRegs.get_set_of_ne _ (by decide), hregA .x2 (by decide)]
    dsimp only [rl2, rl1]
    rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
      c₀.toScratchRegFile_get_lt16 (by decide), hx2]
  have hE3 : cE.regs.get .x3 = 3329#32 := by
    dsimp only [cE, cD, cC, cB]; rw [BioRegs.get_set_of_ne _ (by decide), hregA .x3 (by decide)]
    dsimp only [rl2, rl1]
    rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
      c₀.toScratchRegFile_get_lt16 (by decide), hx3]
  have hE12 : cE.regs.get .x12 = arg := by
    dsimp only [cE, cD, cC, cB]; rw [BioRegs.get_set_of_ne _ (by decide), hregA .x12 (by decide)]
    dsimp only [rl2, rl1]
    rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
      c₀.toScratchRegFile_get_lt16 (by decide), hx12]
  -- Branch `0x0aa` + optional reset `0x0ac..0x0ae` → `0x088`
  have hbeq : (cE.toScratchRegFile.get .x12 == cE.toScratchRegFile.get .x0) = !resetTot := by
    rw [cE.toScratchRegFile_get_lt16 (by decide), hE12, RegFile.get_x0]
    dsimp only [resetTot]
    cases h : (arg == 0#32) <;> simp [bne, h]
  have b0 := c2_step_branch (d := ⟨cE.toScratchRegFile, mkCore2Mem st, {}⟩) (tgt := 0x088)
    (taken := !resetTot) (by decide) (by decide) (by decide)
    (c2_fd 0x0aa 2 ⟨.BEQ .x12 .x0 (.int64 (-34))⟩ (by decide +kernel))
    (Or.inl ⟨.x12, .x0, rfl, hbeq⟩) (by decide)
  have hTail : ∃ lkT,
      C2Reach ⟨⟨cE.toScratchRegFile, mkCore2Mem st, {}⟩, Int64.ofNat 0x0aa⟩
        ⟨⟨cE.toScratchRegFile, mkCore2Mem st', {}⟩, Int64.ofNat 0x088⟩ lkT ∧
      C2LeakSafe lkT ∧
      fetchPcsOfLeak lkT = [0x0aa#32] ++ (if resetTot then [0x0ac#32, 0x0ae#32] else []) := by
    cases hR : resetTot
    · simp only [hR, Bool.not_false, Bool.false_eq_true, ↓reduceIte, st'] at b0 ⊢
      exact ⟨_, b0, c2LeakSafe_check_events _ (by decide +kernel), by decide⟩
    · simp only [hR, Bool.not_true, Bool.false_eq_true, ↓reduceIte, st'] at b0 ⊢
      have s0 := c2_step_sw_stack (regs := cE.toScratchRegFile) (st := st) (csrs := {})
        (idx := ⟨2, by decide⟩) (by decide)
        (c2_fd 0x0ac 2 ⟨.SW .x0 { base := .x2, offset := .int64 8 }⟩ (by decide +kernel))
        (by rw [cE.toScratchRegFile_get_lt16 (by decide), hE2]; decide)
      rw [show cE.toScratchRegFile.get .x0 = 0#32 from rfl] at s0
      have s1 := c2_step_jal (d := ⟨cE.toScratchRegFile,
          mkCore2Mem (c2StackSet st ⟨2, by decide⟩ 0#32), {}⟩) (tgt := 0x088)
        (by decide) (by decide) (by decide)
        (c2_fd 0x0ae 2 ⟨.JAL .x0 (.int64 (-38))⟩ (by decide +kernel)) (by decide)
      rw [RegFile.set_x0] at s1
      exact ⟨_, (b0.trans s0).trans s1, c2LeakSafe_check_events _ (by decide +kernel), by decide⟩
  obtain ⟨lkT, hTR, hTS, hTPcs⟩ := hTail
  obtain ⟨cF, shF, hExF, hntF, hnpF, hpcF, hregF, _, _, himF, hstF, hfifF, hevF, hfevF⟩ :=
    c2Reach_to_coreIoExec (core₀ := cE) (sh₀ := shD2) (by decide) (by decide) (by decide)
      hntA hnpA hpcE himA hstA hTR hTS
  have hst'4 : st' ⟨4, by decide⟩ = 0x0758#32 := by
    dsimp only [st']; cases resetTot
    · exact hst4
    · simp only [↓reduceIte]; rw [c2StackSet_ne _ (by decide)]; exact hst4
  have hEmpF : ∀ f : Fin 3, (shF.fifos.get ⟨f.val, by omega⟩).entries = [] := by
    intro f
    rw [hfifF]
    by_cases h2 : f.val = 2
    · have : (⟨f.val, by omega⟩ : FifoId) = ⟨2, by decide⟩ := Fin.ext h2
      rw [this]; exact hEmpD2
    · rw [hOthD2 _ (fun h => h2 (congrArg Fin.val h))]; exact hemp f
  obtain ⟨c1, sh1, opsW, hExW, hInv1, hfif1, hev1, hfev1⟩ :=
    core2_wait_own_empty_exec hntF hnpF hpcF
      (by rw [hregF .x2 (by decide), cE.toScratchRegFile_get_lt16 (by decide), hE2])
      (by rw [hregF .x3 (by decide), cE.toScratchRegFile_get_lt16 (by decide), hE3])
      hst'4 himF hstF hEmpF (by rw [hfevF]; exact hfevA.symm ▸ hcfg)
  have hC11 : cC.regs.get .x11 = st ⟨2, by decide⟩ := hB11
  have hD13 : cD.regs.get .x13 = 2#2 ++ clk := hB13
  have hExec0 :=
    (Core2Exec.coreBurst (hExA (List.replicate _ 0#30) List.length_replicate)
      core2SafeOps_nil).trans
    (Core2Exec.coreBurst (by simpa only [hpcA] using hClk.1) hClk.2)
  have hPush0 :=
    (Core2Exec.coreBurst (by simpa only [hpcB, hB10] using hP0.1)
      (by simpa only [hB10] using hP0.2.1)).trans
    (Core2Exec.hostDrain2 hEnt0)
  have hPush1 :=
    (Core2Exec.coreBurst (by simpa only [hpcC, hC11] using hP1.1)
      (by simpa only [hC11] using hP1.2.1)).trans
    (Core2Exec.hostDrain2 hEnt1)
  have hPush2 :=
    (Core2Exec.coreBurst (by simpa only [hpcD, hD13] using hP2.1)
      (by simpa only [hD13] using hP2.2.1)).trans
    (Core2Exec.hostDrain2 hEnt2)
  have hTot := ((((hExec0.trans hPush0).trans hPush1).trans hPush2).trans
    (Core2Exec.coreBurst (hExF (List.replicate _ 0#30) List.length_replicate)
      core2SafeOps_nil)).trans
    hExW
  exact ⟨c1, sh1, _,
    by simpa only [c2CmdGetCycPcs, outWs, hTPcs, fetchPcsOfLeak_append, fetchPcsOfLeak,
      show BitVec.ofNat 32 (0x0a0 + 2) = 0x0a2#32 by decide,
      List.nil_append, List.append_nil, List.cons_append, List.append_assoc] using hTot,
    hInv1,
    fun f' hf' => by rw [hfif1, hfifF, hOthD2 f' hf'],
    hev1.trans (hevF.trans hevA), hfev1.trans (hfevF.trans hfevA)⟩

/-- Exact PC trace of `.L_cmd_halt` (`0x0b0 → 0x0c8` trapped). -/
noncomputable def c2CmdHaltPcs : List (BitVec 32) :=
  fetchPcsOfLeak c2HaltScrubLeak ++ [0x0c8#32]

/-- **`.L_cmd_halt` (`0x0b0 → 0x0c8` Trapped) `Core2Exec` Spec:** scrubs all 12 working registers
`x5..x15` and `x26` (`gpioMask = 0`) to zero and cleanly traps at `0x0c8`. -/
theorem core2_cmd_halt_exec {c₀ : BioCoreState} {sh₀ : BioSharedState}
    {st : Fin 392 → BitVec 32}
    (hnt : c₀.trapped = false) (hnp : c₀.pendingWb = none) (hpc : c₀.pc = 0x0b0#32)
    (him : Core2ImemLoaded sh₀.imems)
    (hst : readBioWords 2 sh₀ 0x09e0#32 392 = List.ofFn st) :
    ∃ c₁ sh₁,
      Core2Exec c₀ sh₀ c₁ sh₁ [] [] [.halt] c2CmdHaltPcs ∧
      c₁.trapped = true ∧ c₁.pc = 0x0c8#32 ∧
      (∀ r ∈ ([Reg.x5, .x6, .x7, .x8, .x9, .x10, .x11, .x12, .x13, .x14, .x15] : List Reg),
        c₁.regs.get r = 0#32) ∧
      c₁.gpioMask = 0#32 ∧
      readBioWords 2 sh₁ 0x09e0#32 392 = List.ofFn st ∧
      sh₁.fifos = sh₀.fifos ∧ sh₁.eventBits = sh₀.eventBits ∧
      sh₁.fifoEvents = sh₀.fifoEvents := by
  obtain ⟨rS, hR, hZero⟩ := c2_halt_scrub_spec c₀.toScratchRegFile st {}
  obtain ⟨cA, shA, hExA, hntA, hnpA, hpcA, hregA, h26A, _, himA, hstA, hfifA, hevA, hfevA⟩ :=
    c2Reach_to_coreIoExec (by decide) (by decide) (by decide) hnt hnp hpc him hst hR
      c2HaltScrubLeak_safe
  have hHalt := core2_io_halt_0xc8 (c := cA) (sh := shA) 0#30 hntA hnpA hpcA himA
  have hTot :=
    (Core2Exec.coreBurst (hExA (List.replicate _ 0#30) List.length_replicate)
      core2SafeOps_nil).trans
    (Core2Exec.coreBurst hHalt.1 hHalt.2)
  refine ⟨{ cA with trapped := true }, shA,
    by simpa only [c2CmdHaltPcs, List.nil_append, List.append_nil] using hTot,
    rfl, hpcA, fun r hr => ?_, ?_, hstA, hfifA, hevA, hfevA⟩
  · have hlt : r.toNat < 16 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have hr' : r ∈ ([Reg.x5, .x6, .x7, .x8, .x9, .x10, .x11, .x12, .x13, .x14, .x15, .x26] :
        List Reg) := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    exact (hregA r hlt).trans (hZero r hr')
  · exact h26A.trans (hZero .x26 (by simp))

/-! ## 5. `.Lcmd_loop` + `.Lcmd_jtbl` Dispatcher (`0x020 → entryPc`) -/

/-- Exact entry PC reached from `.Lcmd_jtbl` for every 4-bit opcode `op : Fin 16`. -/
def core2CmdEntryPc (op : Fin 16) : Nat :=
  match op.val with
  | 0 => 0x13c
  | 1 => 0x160
  | 2 => 0x4f0
  | 4 => 0x17c
  | 5 => 0x224
  | 6 => 0x374
  | 7 => 0x598
  | 8 => 0x63c
  | 9 => 0x708
  | 11 => 0x09c
  | _ => 0x0b0

/-- Exact PC trace of `.Lcmd_loop` dispatch (`0x020 → core2CmdEntryPc op`). -/
def c2CmdLoopDispatchPcs (op : Fin 16) : List (BitVec 32) :=
  if op.val = 15 then [0x020#32, 0x022#32, 0x024#32, 0x028#32]
  else if op.val = 11 then [0x020#32, 0x022#32, 0x024#32, 0x028#32, 0x02c#32, 0x030#32, 0x034#32]
  else
    [0x020#32, 0x022#32, 0x024#32, 0x028#32, 0x02c#32, 0x030#32, 0x034#32, 0x038#32,
     0x03a#32, 0x03c#32, 0x03e#32, 0x040#32, 0x044#32, 0x048#32, 0x04a#32,
     BitVec.ofNat 32 (0x04c + 2 * op.val)]

private theorem core2_jtbl_step (op : Fin 16) (hne15 : op.val ≠ 15) (hne11 : op.val ≠ 11)
    (rf : RegFile 32) (st : Fin 392 → BitVec 32) :
    C2Reach ⟨⟨rf, mkCore2Mem st, {}⟩, Int64.ofNat (0x04c + 2 * op.val)⟩
      ⟨⟨rf, mkCore2Mem st, {}⟩, Int64.ofNat (core2CmdEntryPc op)⟩
      [.fetch (BitVec.ofNat 32 (0x04c + 2 * op.val)) 2, .jump] ∧
    C2LeakSafe [.fetch (BitVec.ofNat 32 (0x04c + 2 * op.val)) 2, .jump] := by
  have mkJ : ∀ (pc tgt : Nat) (imm : Int64),
      pc + 2 < 2 ^ 32 → tgt < 2 ^ 32 → tgt % 2 = 0 →
      checkCore2InstrAt pc 2 ⟨.JAL .x0 (.int64 imm)⟩ = true →
      BitVec.setWidth 32 (Int64.ofNat pc + imm).toBitVec = BitVec.ofNat 32 tgt →
      checkCore2PurePcNat pc = true →
      C2Reach ⟨⟨rf, mkCore2Mem st, {}⟩, Int64.ofNat pc⟩
        ⟨⟨rf, mkCore2Mem st, {}⟩, Int64.ofNat tgt⟩ [.fetch (BitVec.ofNat 32 pc) 2, .jump] ∧
      C2LeakSafe [.fetch (BitVec.ofNat 32 pc) 2, .jump] :=
    fun pc tgt imm h1 h2 h3 hfd hadd hp => by
      have hj := c2_step_jal (d := ⟨rf, mkCore2Mem st, {}⟩) (tgt := tgt) h1 h2 h3
        (c2_fd pc 2 _ hfd) hadd
      rw [RegFile.set_x0] at hj
      exact ⟨hj, c2LeakSafe_cons (e := .fetch (BitVec.ofNat 32 pc) 2)
        (isCore2PurePc_of_check hp) (c2LeakSafe_cons (e := .jump) trivial c2LeakSafe_nil)⟩
  have hcases : op.val = 0 ∨ op.val = 1 ∨ op.val = 2 ∨ op.val = 3 ∨ op.val = 4 ∨
      op.val = 5 ∨ op.val = 6 ∨ op.val = 7 ∨ op.val = 8 ∨ op.val = 9 ∨ op.val = 10 ∨
      op.val = 12 ∨ op.val = 13 ∨ op.val = 14 := by omega
  rcases op with ⟨v, hv⟩
  dsimp only at hcases
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl
  · exact mkJ 0x04c 0x13c 240 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide) (by decide +kernel)
  · exact mkJ 0x04e 0x160 274 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide) (by decide +kernel)
  · exact mkJ 0x050 0x4f0 1184 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide) (by decide +kernel)
  · exact mkJ 0x052 0x0b0 94 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide) (by decide +kernel)
  · exact mkJ 0x054 0x17c 296 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide) (by decide +kernel)
  · exact mkJ 0x056 0x224 462 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide) (by decide +kernel)
  · exact mkJ 0x058 0x374 796 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide) (by decide +kernel)
  · exact mkJ 0x05a 0x598 1342 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide) (by decide +kernel)
  · exact mkJ 0x05c 0x63c 1504 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide) (by decide +kernel)
  · exact mkJ 0x05e 0x708 1706 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide) (by decide +kernel)
  · exact mkJ 0x060 0x0b0 80 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide) (by decide +kernel)
  · exact mkJ 0x064 0x0b0 76 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide) (by decide +kernel)
  · exact mkJ 0x066 0x0b0 74 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide) (by decide +kernel)
  · exact mkJ 0x068 0x0b0 72 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide) (by decide +kernel)

/-- **`.Lcmd_loop` Dispatch (`0x020 → core2CmdEntryPc op`) `Core2Exec` Spec:**
Pops `cmd` from `FIFO2`, decodes `op = cmd & 15` and `arg = cmd >>> 4`, and routes cleanly to
`core2CmdEntryPc op` (preserving `x2`, `x3`, `FIFO{0,1,2}` empty, `FIFO3`, and `eventBits`,
with `x12 = arg` for `op ≠ 15` and `st[7] = arg`, `st[0] = 2#2 ++ clk0` for `op ∉ {11, 15}`). -/
theorem core2_dispatch_exec {c₀ : BioCoreState} {sh₀ : BioSharedState}
    {st : Fin 392 → BitVec 32} (cmd : BitVec 32) (clk0 : BitVec 30)
    (hInv : Core2LoopInv st c₀ sh₀) :
    let op : Fin 16 := ⟨(cmd &&& 15#32).toNat, by wnf_omega⟩
    let arg : BitVec 32 := cmd.ushiftRight 4
    let st' := if op.val = 15 ∨ op.val = 11 then st
      else c2StackSet (c2StackSet st ⟨7, by decide⟩ arg) ⟨0, by decide⟩ (2#2 ++ clk0)
    ∃ c₁ sh₁ ops,
      Core2Exec c₀ sh₀ c₁ sh₁ [(⟨2, by decide⟩, cmd)] [] ops (c2CmdLoopDispatchPcs op) ∧
      c₁.trapped = false ∧ c₁.pendingWb = none ∧
      c₁.pc = BitVec.ofNat 32 (core2CmdEntryPc op) ∧
      c₁.regs.get .x2 = 0x09e0#32 ∧ c₁.regs.get .x3 = 3329#32 ∧
      (op.val ≠ 15 → c₁.regs.get .x12 = arg) ∧
      Core2ImemLoaded sh₁.imems ∧
      readBioWords 2 sh₁ 0x09e0#32 392 = List.ofFn st' ∧
      (∀ f : Fin 3, (sh₁.fifos.get ⟨f.val, by omega⟩).entries = []) ∧
      (∀ f' : FifoId, f' ≠ ⟨2, by decide⟩ → sh₁.fifos.get f' = sh₀.fifos.get f') ∧
      sh₁.eventBits = sh₀.eventBits ∧ sh₁.fifoEvents = sh₀.fifoEvents := by
  intro op arg st'
  rcases hInv with ⟨hnt, hnp, hpc, hx2, hx3, hst4, him, hst, hemp, hcfg⟩
  -- 1. Peer pushes `cmd` to `FIFO2`, Core 2 pops `cmd` at `0x020`
  let shP : BioSharedState :=
    { sh₀ with fifos := sh₀.fifos.set ⟨2, by decide⟩ ((sh₀.fifos.get ⟨2, by decide⟩).push cmd) }
  have hEmp2 : (sh₀.fifos.get ⟨2, by decide⟩).entries = [] := hemp ⟨2, by decide⟩
  have hPush : Core2Exec c₀ sh₀ c₀ shP [(⟨2, by decide⟩, cmd)] [] [] [] :=
    Core2Exec.peerPush (by decide) (by rw [hEmp2]; decide)
  have hEntP : (shP.fifos.get ⟨2, by decide⟩).entries = [cmd] := by
    dsimp only [shP]; rw [Vec4.get_set_same]; unfold BioFifo.push BioFifo.writable
    rw [hEmp2]
    simp only [List.length_nil, bioFifoDepth, show 0 < 9 by decide, decide_true,
      ↓reduceIte, List.nil_append]
  have hPop := core2_io_fifoPop (c := c₀) (sh := shP) (pc := 0x020) (sz := 2)
    (fid := ⟨2, by decide⟩) (rd := .x10) (v := cmd) (rest := [])
    (ins := ⟨.ADD .x10 .x0 .x18⟩) 0#30 hnt hnp hpc him
    (by decide +kernel) (Or.inr rfl) (by decide) (by decide) (by decide) hEntP
  let cA : BioCoreState :=
    { c₀ with pc := ((0x020#32 &&& ~~~1#32) + 2#32) &&& ~~~1#32, regs := c₀.regs.set .x10 cmd }
  let shA : BioSharedState :=
    { shP with fifos := shP.fifos.set ⟨2, by decide⟩ (shP.fifos.get ⟨2, by decide⟩).pop.2 }
  have hpcA : cA.pc = 0x022#32 := by dsimp only [cA]; decide
  have hEmpA : ∀ f : Fin 3, (shA.fifos.get ⟨f.val, by omega⟩).entries = [] := by
    intro f
    by_cases h2 : f.val = 2
    · have : (⟨f.val, by omega⟩ : FifoId) = ⟨2, by decide⟩ := Fin.ext h2
      rw [this]; dsimp only [shA]; rw [Vec4.get_set_same, BioFifo.pop, hEntP]
    · dsimp only [shA, shP]
      rw [Vec4.get_set_of_ne _ (fun h => h2 (congrArg Fin.val h).symm),
        Vec4.get_set_of_ne _ (fun h => h2 (congrArg Fin.val h).symm)]
      exact hemp f
  have hOthA : ∀ f' : FifoId, f' ≠ ⟨2, by decide⟩ → shA.fifos.get f' = sh₀.fifos.get f' := by
    intro f' hf'; dsimp only [shA, shP]
    rw [Vec4.get_set_of_ne _ hf'.symm, Vec4.get_set_of_ne _ hf'.symm]
  have hA2 : cA.regs.get .x2 = 0x09e0#32 := by
    dsimp only [cA]; rw [BioRegs.get_set_of_ne _ (by decide), hx2]
  have hA3 : cA.regs.get .x3 = 3329#32 := by
    dsimp only [cA]; rw [BioRegs.get_set_of_ne _ (by decide), hx3]
  have hA10 : cA.regs.get .x10 = cmd := by
    dsimp only [cA]; exact BioRegs.get_set_same _ (by decide) (by decide) _
  have hRunPop := hPush.trans (Core2Exec.coreBurst (by simpa only [hpc] using hPop.1) hPop.2.1)
  -- 2. `0x022..0x028`: `c.li x12, 15; andi x11, x10, 15; beq x11, x12, .L_cmd_halt`
  have d0 := c2_step_imm (d := ⟨cA.toScratchRegFile, mkCore2Mem st, {}⟩) (rd := .x12) (v := 15#32)
    (by decide) (c2_fd 0x022 2 ⟨.ADDI .x12 .x0 (.int64 15)⟩ (by decide +kernel))
    (Or.inl ⟨.x0, 15, rfl, by rw [RegFile.get_x0]; decide⟩)
  let rd1 := cA.toScratchRegFile.set .x12 15#32
  have d1 := c2_step_imm (d := ⟨rd1, mkCore2Mem st, {}⟩) (rd := .x11) (v := BitVec.ofNat 32 op.val)
    (by decide) (c2_fd 0x024 4 ⟨.ANDI .x11 .x10 (.int64 15)⟩ (by decide +kernel))
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨.x10, 15, rfl, by
      dsimp only [rd1, op]
      rw [RegFile.get_set_of_ne _ (by decide), cA.toScratchRegFile_get_lt16 (by decide), hA10]
      apply BitVec.eq_of_toNat_eq; wnf_omega⟩)))))
  let rd2 := rd1.set .x11 (BitVec.ofNat 32 op.val)
  have hbeq15 : (rd2.get .x11 == rd2.get .x12) = decide (op.val = 15) := by
    dsimp only [rd2, rd1]
    rw [RegFile.get_set_same _ (by decide), RegFile.get_set_of_ne _ (by decide),
      RegFile.get_set_same _ (by decide)]
    have hlt := op.isLt
    by_cases h15 : op.val = 15
    · rw [h15]; decide
    · have hne : BitVec.ofNat 32 op.val ≠ 15#32 := fun h => h15 (by
        have := congrArg BitVec.toNat h
        rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat] at this; omega)
      simp [hne, h15]
  have d2 := c2_step_branch (d := ⟨rd2, mkCore2Mem st, {}⟩) (tgt := 0x0b0)
    (taken := decide (op.val = 15)) (by decide) (by decide) (by decide)
    (c2_fd 0x028 4 ⟨.BEQ .x11 .x12 (.int64 136)⟩ (by decide +kernel))
    (Or.inl ⟨.x11, .x12, rfl, hbeq15⟩) (by decide)
  by_cases h15 : op.val = 15
  · simp only [h15, decide_true, ↓reduceIte] at d2
    obtain ⟨c1, sh1, hEx1, hnt1, hnp1, hpc1, hreg1, _, _, him1, hst1, hfif1, hev1, hfev1⟩ :=
      c2Reach_to_coreIoExec (core₀ := cA) (sh₀ := shA) (by decide) (by decide) (by decide)
        hnt hnp hpcA him hst ((d0.trans d1).trans d2)
        (c2LeakSafe_check_events _ (by decide +kernel))
    have hst'Eq : st' = st := by dsimp only [st']; simp [h15]
    have hPcEq : core2CmdEntryPc op = 0x0b0 := by unfold core2CmdEntryPc; rw [h15]; rfl
    exact ⟨c1, sh1, _,
      by simpa only [c2CmdLoopDispatchPcs, h15, ↓reduceIte, fetchPcsOfLeak_append, fetchPcsOfLeak,
        List.nil_append, List.append_nil, List.cons_append, List.append_assoc] using
        hRunPop.trans (Core2Exec.coreBurst (hEx1 (List.replicate _ 0#30) List.length_replicate)
          core2SafeOps_nil),
      hnt1, hnp1, by rw [hpc1, hPcEq],
      by rw [hreg1 .x2 (by decide)]; dsimp only [rd2, rd1]
         rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
           cA.toScratchRegFile_get_lt16 (by decide), hA2],
      by rw [hreg1 .x3 (by decide)]; dsimp only [rd2, rd1]
         rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
           cA.toScratchRegFile_get_lt16 (by decide), hA3],
      fun h => absurd h15 h, him1, by rw [hst'Eq]; exact hst1,
      fun f => by rw [hfif1]; exact hEmpA f, fun f' hf' => by rw [hfif1]; exact hOthA f' hf',
      hev1, hfev1⟩
  · simp only [h15, decide_false, Bool.false_eq_true, ↓reduceIte] at d2
    -- 3. `0x02c..0x034`: `srli x12, x10, 4; addi x13, x0, 11; beq x11, x13, .Lcmd_get_cyc`
    have d3 := c2_step_imm (d := ⟨rd2, mkCore2Mem st, {}⟩) (rd := .x12) (v := arg) (by decide)
      (c2_fd 0x02c 4 ⟨.SRLI .x12 .x10 4⟩ (by decide +kernel))
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨.x10, 4, rfl, by decide, by
        dsimp only [rd2, rd1, arg]
        rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
          cA.toScratchRegFile_get_lt16 (by decide), hA10]⟩))))))
    let rd3 := rd2.set .x12 arg
    have d4 := c2_step_imm (d := ⟨rd3, mkCore2Mem st, {}⟩) (rd := .x13) (v := 11#32) (by decide)
      (c2_fd 0x030 4 ⟨.ADDI .x13 .x0 (.int64 11)⟩ (by decide +kernel))
      (Or.inl ⟨.x0, 11, rfl, by rw [RegFile.get_x0]; decide⟩)
    let rd4 := rd3.set .x13 11#32
    have hbeq11 : (rd4.get .x11 == rd4.get .x13) = decide (op.val = 11) := by
      dsimp only [rd4, rd3, rd2]
      rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
        RegFile.get_set_same _ (by decide), RegFile.get_set_same _ (by decide)]
      have hlt := op.isLt
      by_cases h11 : op.val = 11
      · rw [h11]; decide
      · have hne : BitVec.ofNat 32 op.val ≠ 11#32 := fun h => h11 (by
          have := congrArg BitVec.toNat h
          rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat] at this; omega)
        simp [hne, h11]
    have d5 := c2_step_branch (d := ⟨rd4, mkCore2Mem st, {}⟩) (tgt := 0x09c)
      (taken := decide (op.val = 11)) (by decide) (by decide) (by decide)
      (c2_fd 0x034 4 ⟨.BEQ .x11 .x13 (.int64 104)⟩ (by decide +kernel))
      (Or.inl ⟨.x11, .x13, rfl, hbeq11⟩) (by decide)
    have hrd4Pres : ∀ r, r ≠ .x11 → r ≠ .x12 → r ≠ .x13 → rd4.get r = cA.toScratchRegFile.get r :=
      by
      intro r h11 h12 h13
      dsimp only [rd4, rd3, rd2, rd1]
      rw [RegFile.get_set_of_ne _ h13.symm, RegFile.get_set_of_ne _ h12.symm,
        RegFile.get_set_of_ne _ h11.symm, RegFile.get_set_of_ne _ h12.symm]
    by_cases h11 : op.val = 11
    · simp only [h11, decide_true, ↓reduceIte] at d5
      obtain ⟨c1, sh1, hEx1, hnt1, hnp1, hpc1, hreg1, _, _, him1, hst1, hfif1, hev1, hfev1⟩ :=
        c2Reach_to_coreIoExec (core₀ := cA) (sh₀ := shA) (by decide) (by decide) (by decide)
          hnt hnp hpcA him hst (((((d0.trans d1).trans d2).trans d3).trans d4).trans d5)
          (c2LeakSafe_check_events _ (by decide +kernel))
      have hst'Eq : st' = st := by dsimp only [st']; simp [h11]
      have hPcEq : core2CmdEntryPc op = 0x09c := by unfold core2CmdEntryPc; rw [h11]; rfl
      exact ⟨c1, sh1, _,
        by simpa only [c2CmdLoopDispatchPcs, h15, h11, show (11 : Nat) ≠ 15 by decide, ↓reduceIte,
          fetchPcsOfLeak_append, fetchPcsOfLeak, List.nil_append, List.append_nil,
          List.cons_append, List.append_assoc] using
          hRunPop.trans (Core2Exec.coreBurst (hEx1 (List.replicate _ 0#30) List.length_replicate)
            core2SafeOps_nil),
        hnt1, hnp1, by rw [hpc1, hPcEq],
        by rw [hreg1 .x2 (by decide), hrd4Pres .x2 (by decide) (by decide) (by decide),
          cA.toScratchRegFile_get_lt16 (by decide), hA2],
        by rw [hreg1 .x3 (by decide), hrd4Pres .x3 (by decide) (by decide) (by decide),
          cA.toScratchRegFile_get_lt16 (by decide), hA3],
        fun _ => by rw [hreg1 .x12 (by decide)]; dsimp only [rd4, rd3]
                    rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_same _ (by decide)],
        him1, by rw [hst'Eq]; exact hst1,
        fun f => by rw [hfif1]; exact hEmpA f, fun f' hf' => by rw [hfif1]; exact hOthA f' hf',
        hev1, hfev1⟩
    · simp only [h11, decide_false, Bool.false_eq_true, ↓reduceIte] at d5
      -- 4. `0x038: c.swsp x12, 28(sp)` + `0x03a: c.mv x13, x31` + `0x03c..0x04a` + `.Lcmd_jtbl`
      have d6 := c2_step_sw_stack (regs := rd4) (st := st) (csrs := {}) (idx := ⟨7, by decide⟩)
        (by decide)
        (c2_fd 0x038 2 ⟨.SW .x12 { base := .x2, offset := .int64 28 }⟩ (by decide +kernel))
        (by rw [hrd4Pres .x2 (by decide) (by decide) (by decide),
          cA.toScratchRegFile_get_lt16 (by decide), hA2]; decide)
      have hrd4_12 : rd4.get .x12 = arg := by
        dsimp only [rd4, rd3]
        rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_same _ (by decide)]
      rw [hrd4_12] at d6
      let st7 := c2StackSet st ⟨7, by decide⟩ arg
      obtain ⟨cB, shB, hExB, hntB, hnpB, hpcB, hregB, _, _, himB, hstB, hfifB, hevB, hfevB⟩ :=
        c2Reach_to_coreIoExec (core₀ := cA) (sh₀ := shA) (by decide) (by decide) (by decide)
          hnt hnp hpcA him hst
          ((((((d0.trans d1).trans d2).trans d3).trans d4).trans d5).trans d6)
          (c2LeakSafe_check_events _ (by decide +kernel))
      have hClk := core2_io_clkRead (c := cB) (sh := shB) (pc := 0x03a) (sz := 2) (rd := .x13)
        (ins := ⟨.ADD .x13 .x0 .x31⟩) clk0 hntB hnpB hpcB himB
        (by decide +kernel) (Or.inr rfl) (by decide) (by decide)
      let cC : BioCoreState :=
        { cB with pc := ((0x03a#32 &&& ~~~1#32) + 2#32) &&& ~~~1#32,
                  regs := cB.regs.set .x13 (2#2 ++ clk0) }
      have hpcC : cC.pc = 0x03c#32 := by dsimp only [cC]; decide
      have hC2 : cC.regs.get .x2 = 0x09e0#32 := by
        dsimp only [cC]; rw [BioRegs.get_set_of_ne _ (by decide), hregB .x2 (by decide),
          hrd4Pres .x2 (by decide) (by decide) (by decide),
          cA.toScratchRegFile_get_lt16 (by decide), hA2]
      have hC3 : cC.regs.get .x3 = 3329#32 := by
        dsimp only [cC]; rw [BioRegs.get_set_of_ne _ (by decide), hregB .x3 (by decide),
          hrd4Pres .x3 (by decide) (by decide) (by decide),
          cA.toScratchRegFile_get_lt16 (by decide), hA3]
      have hC11 : cC.regs.get .x11 = BitVec.ofNat 32 op.val := by
        dsimp only [cC]; rw [BioRegs.get_set_of_ne _ (by decide), hregB .x11 (by decide)]
        dsimp only [rd4, rd3, rd2]
        rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
          RegFile.get_set_same _ (by decide)]
      have hC12 : cC.regs.get .x12 = arg := by
        dsimp only [cC]; rw [BioRegs.get_set_of_ne _ (by decide), hregB .x12 (by decide), hrd4_12]
      have hC13 : cC.regs.get .x13 = 2#2 ++ clk0 := by
        dsimp only [cC]; exact BioRegs.get_set_same _ (by decide) (by decide) _
      have j0 := c2_step_sw_stack (regs := cC.toScratchRegFile) (st := st7) (csrs := {})
        (idx := ⟨0, by decide⟩) (by decide)
        (c2_fd 0x03c 2 ⟨.SW .x13 { base := .x2, offset := .int64 0 }⟩ (by decide +kernel))
        (by rw [cC.toScratchRegFile_get_lt16 (by decide), hC2]; decide)
      rw [cC.toScratchRegFile_get_lt16 (by decide), hC13] at j0
      let st0 := c2StackSet st7 ⟨0, by decide⟩ (2#2 ++ clk0)
      have j1 := c2_step_imm (d := ⟨cC.toScratchRegFile, mkCore2Mem st0, {}⟩) (rd := .x11)
        (v := BitVec.ofNat 32 (2 * op.val)) (by decide)
        (c2_fd 0x03e 2 ⟨.SLLI .x11 .x11 1⟩ (by decide +kernel))
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨.x11, 1, rfl, by decide, by
          rw [cC.toScratchRegFile_get_lt16 (by decide), hC11]
          have hlt := op.isLt
          apply BitVec.eq_of_toNat_eq; wnf_omega⟩))))))
      let rj1 := cC.toScratchRegFile.set .x11 (BitVec.ofNat 32 (2 * op.val))
      have j2 := c2_step_imm (d := ⟨rj1, mkCore2Mem st0, {}⟩) (rd := .x13) (v := 0x040#32)
        (by decide) (c2_fd 0x040 4 ⟨.AUIPC .x13 (.int64 0)⟩ (by decide +kernel))
        (Or.inr (Or.inr (Or.inl ⟨0, rfl, by decide⟩)))
      let rj2 := rj1.set .x13 0x040#32
      have j3 := c2_step_imm (d := ⟨rj2, mkCore2Mem st0, {}⟩) (rd := .x13) (v := 0x04c#32)
        (by decide) (c2_fd 0x044 4 ⟨.ADDI .x13 .x13 (.int64 12)⟩ (by decide +kernel))
        (Or.inl ⟨.x13, 12, rfl, by dsimp only [rj2]; rw [RegFile.get_set_same _ (by decide)]
                                   decide⟩)
      let rj3 := rj2.set .x13 0x04c#32
      have j4 := c2_step_alu3 (d := ⟨rj3, mkCore2Mem st0, {}⟩) (rd := .x13)
        (v := BitVec.ofNat 32 (0x04c + 2 * op.val)) (by decide)
        (c2_fd 0x048 2 ⟨.ADD .x13 .x13 .x11⟩ (by decide +kernel))
        (Or.inl ⟨.x13, .x11, rfl, by
          dsimp only [rj3, rj2, rj1]
          rw [RegFile.get_set_same _ (by decide), RegFile.get_set_of_ne _ (by decide),
            RegFile.get_set_of_ne _ (by decide), RegFile.get_set_same _ (by decide)]
          have hlt := op.isLt; apply BitVec.eq_of_toNat_eq; wnf_omega⟩)
      let rj4 := rj3.set .x13 (BitVec.ofNat 32 (0x04c + 2 * op.val))
      have hJtblEven : (BitVec.ofNat 32 (0x04c + 2 * op.val)).toNat % 2 = 0 := by
        have hlt := op.isLt; rw [BitVec.toNat_ofNat]; omega
      have j5 := c2_step_jr (d := ⟨rj4, mkCore2Mem st0, {}⟩)
        (ra := BitVec.ofNat 32 (0x04c + 2 * op.val)) (by decide) hJtblEven
        (c2_fd 0x04a 2 ⟨.JALR .x0 .x13 (.int64 0)⟩ (by decide +kernel))
        (by dsimp only [rj4]; exact RegFile.get_set_same _ (by decide) _)
      have hCast : Int64.ofBitVec ((BitVec.ofNat 32 (0x04c + 2 * op.val)).zeroExtend 64) =
          Int64.ofNat (0x04c + 2 * op.val) := by
        have hlt := op.isLt
        apply Int64.toBitVec_inj.mp
        change BitVec.zeroExtend 64 (BitVec.ofNat 32 (0x04c + 2 * op.val)) =
          BitVec.ofNat 64 (0x04c + 2 * op.val)
        apply BitVec.eq_of_toNat_eq; wnf_omega
      rw [hCast] at j5
      obtain ⟨j6, hJ6S⟩ := core2_jtbl_step op h15 h11 rj4 st0
      have hEntryLt : core2CmdEntryPc op < 2 ^ 32 := by
        rcases op with ⟨v, hv⟩; unfold core2CmdEntryPc; dsimp only; split <;> decide
      obtain ⟨c1, sh1, hEx1, hnt1, hnp1, hpc1, hreg1, _, _, him1, hst1, hfif1, hev1, hfev1⟩ :=
        c2Reach_to_coreIoExec (core₀ := cC) (by decide) (by decide) hEntryLt hntB hnpB hpcC
          himB hstB ((((((j0.trans j1).trans j2).trans j3).trans j4).trans j5).trans j6)
          (c2LeakSafe_append
            (c2LeakSafe_append (c2LeakSafe_check_events _ (by decide +kernel))
              (c2LeakSafe_cons (isCore2PurePc_of_check (by decide +kernel))
                (c2LeakSafe_cons trivial c2LeakSafe_nil)))
            hJ6S)
      have hst'Eq : st' = st0 := by dsimp only [st', st0, st7]; simp [h15, h11]
      have hTot := ((hRunPop.trans
        (Core2Exec.coreBurst (hExB (List.replicate _ 0#30) List.length_replicate)
          core2SafeOps_nil)).trans
        (Core2Exec.coreBurst (by simpa only [hpcB] using hClk.1) hClk.2)).trans
        (Core2Exec.coreBurst (hEx1 (List.replicate _ 0#30) List.length_replicate) core2SafeOps_nil)
      have hrj4Pres : ∀ r, r ≠ .x11 → r ≠ .x13 → rj4.get r = cC.toScratchRegFile.get r := by
        intro r h11r h13r; dsimp only [rj4, rj3, rj2, rj1]
        rw [RegFile.get_set_of_ne _ h13r.symm, RegFile.get_set_of_ne _ h13r.symm,
          RegFile.get_set_of_ne _ h13r.symm, RegFile.get_set_of_ne _ h11r.symm]
      exact ⟨c1, sh1, _,
        by simpa only [c2CmdLoopDispatchPcs, h15, h11, ↓reduceIte, fetchPcsOfLeak_append,
             fetchPcsOfLeak,
          List.nil_append, List.append_nil, List.cons_append, List.append_assoc] using hTot,
        hnt1, hnp1, hpc1,
        by rw [hreg1 .x2 (by decide), hrj4Pres .x2 (by decide) (by decide),
          cC.toScratchRegFile_get_lt16 (by decide), hC2],
        by rw [hreg1 .x3 (by decide), hrj4Pres .x3 (by decide) (by decide),
          cC.toScratchRegFile_get_lt16 (by decide), hC3],
        fun _ => by rw [hreg1 .x12 (by decide), hrj4Pres .x12 (by decide) (by decide),
          cC.toScratchRegFile_get_lt16 (by decide), hC12],
        him1, by rw [hst'Eq]; exact hst1,
        fun f => by rw [hfif1, hfifB]; exact hEmpA f,
        fun f' hf' => by rw [hfif1, hfifB]; exact hOthA f' hf',
        hev1.trans hevB, hfev1.trans hfevB⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.BaoWeb2k1p
