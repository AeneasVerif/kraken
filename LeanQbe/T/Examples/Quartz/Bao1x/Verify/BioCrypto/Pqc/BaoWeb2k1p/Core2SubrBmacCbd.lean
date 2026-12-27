/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.BaoWeb2k1p.Core2SubrNtt
import Kraken.RISCV.Regs
import LeanQbe.T.Logic.FrameCalc.WnfTactics
meta import LeanQbe.T.Logic.FrameCalc.WnfTactics

/-!
# Core 2 Streaming I/O, `CBD_2`, & `BMAC` Subroutines (`Core2SubrBmacCbd`)

Kraken `CTByteSem` (`CtProfile.bao1x`) + `CoreIoExec 2` proofs for Core 2's FIFO-streaming
commands in `baoweb_2k1p_768_c2`:
1. `read_fifo_sel` (`0x0cc..0x0e2`): pops 1 word from `FIFO{0,1,2}` (`src ∈ {0, 1, 2}`),
  NEVER `FIFO3`!
2. `.Lcmd_load` (`0x13c..0x15c` → `0x070`): streams 128 words from `FIFO{0,1,2}` into `POLY{0,1}`.
3. `.Lcmd_store` (`0x160..0x178` → `0x06c`): streams 128 words from `POLY{0,1}` to `FIFO2`.
4. `.Lcmd_cbd` (`0x4f0..0x594` → `0x070`): 32-word SWAR `CBD_2` (store or `add_biased`) matching
   `BoringSsl.Ref.MlKem768.samplePolyCBD2` mod `3329`.
5. `.Lbmac_core` (`0x4b0..0x4ee`), `.Lrd12_reg` (`0x450..0x484`), `.Lbmac_red` (`0x408..0x434`),
   and `.Lcmd_bmac` (`0x374..0x44e` → `0x070`): BaseMul-Accumulate matching `multiplyNTTs`!
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.BaoWeb2k1p

open Kraken.RISCV
open Kraken.RISCV.CT
open LeanQbe.T.Examples.BoringSsl.Ref.MlKem768
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.Math

@[expose] public section

/-! ## 1. `read_fifo_sel` (`0x0cc → ra`, `src ∈ {0, 1, 2}`, Strict `0 x19` Isolation) -/

/-- Map Core 2's 2-bit FIFO selector (`0=K0, 1=K1, 2=Host`) to its `FifoId` (strictly `≠ 3`). -/
def core2SrcFifoId (src : Fin 3) : FifoId := ⟨src.val, by omega⟩

theorem core2SrcFifoId_ne_3 (src : Fin 3) : core2SrcFifoId src ≠ ⟨3, by decide⟩ := by
  intro h; have := congrArg Fin.val h; dsimp only [core2SrcFifoId] at this; omega

/-- Exact secret-independent PC trace of `read_fifo_sel` (`0x0cc → ra`) for `src : Fin 3`. -/
def c2ReadFifoSelPcs (src : Fin 3) : List (BitVec 32) :=
  match src.val with
  | 0 => [0x0cc#32, 0x0d0#32, 0x0d4#32, 0x0dc#32, 0x0de#32]
  | 1 => [0x0cc#32, 0x0d0#32, 0x0d4#32, 0x0d8#32, 0x0da#32]
  | _ => [0x0cc#32, 0x0d0#32, 0x0e0#32, 0x0e2#32]

/-- **`read_fifo_sel` (`0x0cc → ra`) `CoreIoExec 2` Spec:**
Pops 1 word `v` from `FIFO[src]` (`src ∈ {0, 1, 2}`, strictly `≠ FIFO3`) into `x15` and returns
to `x26 = ra`, preserving all other registers, stack, `Core2ImemLoaded`, `FIFO3`,
  and `eventBits`. -/
theorem core2_read_fifo_sel_exec {c₀ : BioCoreState} {sh₀ : BioSharedState}
    {st : Fin 392 → BitVec 32} {src : Fin 3} {v : BitVec 32} {rest : List (BitVec 32)}
    {ra : Nat}
    (hnt : c₀.trapped = false) (hnp : c₀.pendingWb = none) (hpc : c₀.pc = 0x0cc#32)
    (hx7 : c₀.regs.get .x7 = BitVec.ofNat 32 src.val)
    (hx26 : c₀.gpioMask = BitVec.ofNat 32 ra) (hraLt : ra < 2 ^ 32) (hraEven : ra % 2 = 0)
    (him : Core2ImemLoaded sh₀.imems)
    (hst : readBioWords 2 sh₀ 0x09e0#32 392 = List.ofFn st)
    (hent : (sh₀.fifos.get (core2SrcFifoId src)).entries = v :: rest) :
    ∃ c₁ sh₁,
      (∀ clks : List (BitVec 30), clks.length = (c2ReadFifoSelPcs src).length →
        CoreIoExec 2 c₀ sh₀ clks c₁ sh₁ [.fifoPop (core2SrcFifoId src) v] (c2ReadFifoSelPcs src)) ∧
      Core2SafeOps [.fifoPop (core2SrcFifoId src) v] ∧
      c₁.trapped = false ∧ c₁.pendingWb = none ∧ c₁.pc = BitVec.ofNat 32 ra ∧
      c₁.regs.get .x15 = v ∧
      (∀ r : Reg, r.toNat < 16 → r ≠ .x15 → c₁.regs.get r = c₀.regs.get r) ∧
      c₁.gpioMask = c₀.gpioMask ∧ c₁.eventMask = c₀.eventMask ∧
      Core2ImemLoaded sh₁.imems ∧
      readBioWords 2 sh₁ 0x09e0#32 392 = List.ofFn st ∧
      (sh₁.fifos.get (core2SrcFifoId src)).entries = rest ∧
      (∀ f' : FifoId, f' ≠ core2SrcFifoId src → sh₁.fifos.get f' = sh₀.fifos.get f') ∧
      sh₁.eventBits = sh₀.eventBits ∧ sh₁.fifoEvents = sh₀.fifoEvents := by
  have hrun : ∀ (midPc jrPc : Nat) (v15 : BitVec 32) (preLeak : LeakTrace 32) (ins : Instr),
      midPc < 2 ^ 32 → midPc % 2 = 0 → jrPc = midPc + 2 → jrPc + 2 < 2 ^ 32 →
      C2Reach ⟨⟨c₀.toScratchRegFile, mkCore2Mem st, {}⟩, Int64.ofNat 0x0cc⟩
        ⟨⟨c₀.toScratchRegFile.set .x15 v15, mkCore2Mem st, {}⟩, Int64.ofNat midPc⟩ preLeak →
      C2LeakSafe preLeak →
      checkCore2BioWf midPc 2 ins = true →
      ins.op = .ADD .x15 .x0 (fifoReg (core2SrcFifoId src)) →
      checkCore2InstrAt jrPc 2 ⟨.JALR .x0 .x26 (.int64 0)⟩ = true →
      checkCore2PurePcNat jrPc = true →
      fetchPcsOfLeak preLeak ++ [BitVec.ofNat 32 midPc,
        BitVec.ofNat 32 jrPc] = c2ReadFifoSelPcs src →
      ∃ c₁ sh₁,
        (∀ clks : List (BitVec 30), clks.length = (c2ReadFifoSelPcs src).length →
          CoreIoExec 2 c₀ sh₀ clks c₁ sh₁ [.fifoPop (core2SrcFifoId src) v]
            (c2ReadFifoSelPcs src)) ∧
        Core2SafeOps [.fifoPop (core2SrcFifoId src) v] ∧
        c₁.trapped = false ∧ c₁.pendingWb = none ∧ c₁.pc = BitVec.ofNat 32 ra ∧
        c₁.regs.get .x15 = v ∧
        (∀ r : Reg, r.toNat < 16 → r ≠ .x15 → c₁.regs.get r = c₀.regs.get r) ∧
        c₁.gpioMask = c₀.gpioMask ∧ c₁.eventMask = c₀.eventMask ∧
        Core2ImemLoaded sh₁.imems ∧
        readBioWords 2 sh₁ 0x09e0#32 392 = List.ofFn st ∧
        (sh₁.fifos.get (core2SrcFifoId src)).entries = rest ∧
        (∀ f' : FifoId, f' ≠ core2SrcFifoId src → sh₁.fifos.get f' = sh₀.fifos.get f') ∧
        sh₁.eventBits = sh₀.eventBits ∧ sh₁.fifoEvents = sh₀.fifoEvents := by
    intro midPc jrPc v15 preLeak ins hmidLt hmidEven hjrEq hjrLt hPre hPreS hPopChk hPopOp hJrChk
      hJrPure hPcsEq
    obtain ⟨cA, shA, hExA, hntA, hnpA, hpcA, hregA, h26A, h27A, himA, hstA, hfifA, hevA, hfevA⟩ :=
      c2Reach_to_coreIoExec (by decide) (by decide) hmidLt hnt hnp hpc him hst hPre hPreS
    have hPop := fun clk => core2_io_fifoPop (c := cA) (sh := shA) (pc := midPc) (sz := 2)
      (fid := core2SrcFifoId src) (rd := .x15) (v := v) (rest := rest) (ins := ins) clk
      hntA hnpA hpcA himA hPopChk (Or.inr hPopOp) (by decide) (by decide)
      (core2SrcFifoId_ne_3 src) (hfifA ▸ hent)
    let cB : BioCoreState :=
      { cA with pc := ((BitVec.ofNat 32 midPc &&& ~~~1#32) + 2#32) &&& ~~~1#32,
                regs := cA.regs.set .x15 v }
    let shB : BioSharedState :=
      { shA with fifos := shA.fifos.set (core2SrcFifoId src) (shA.fifos.get
        (core2SrcFifoId src)).pop.2 }
    have hpcB : cB.pc = BitVec.ofNat 32 jrPc := by
      dsimp only [cB]; rw [hjrEq]; wnf_omega
    have h26B : cB.toScratchRegFile.get .x26 = BitVec.ofNat 32 ra := by
      rw [BioCoreState.toScratchRegFile_get_x26]; dsimp only [cB]; rw [h26A,
        RegFile.get_set_of_ne _ (by decide), BioCoreState.toScratchRegFile_get_x26, hx26]
    have hJrReach : C2Reach ⟨⟨cB.toScratchRegFile, mkCore2Mem st, {}⟩, Int64.ofNat jrPc⟩
        ⟨⟨cB.toScratchRegFile, mkCore2Mem st, {}⟩, Int64.ofNat ra⟩
        [.fetch (BitVec.ofNat 32 jrPc) 2, .jalr (BitVec.ofNat 32 ra)] := by
      have hraBvEven : (BitVec.ofNat 32 ra).toNat % 2 = 0 := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hraLt]; exact hraEven
      have h1 := c2_step_jr (d := ⟨cB.toScratchRegFile, mkCore2Mem st,
        {}⟩) (ra := BitVec.ofNat 32 ra)
        (by omega) hraBvEven (c2_fd jrPc 2 _ hJrChk) h26B
      have hze : Int64.ofBitVec ((BitVec.ofNat 32 ra).zeroExtend 64) = Int64.ofNat ra := by
        apply Int64.toBitVec_inj.mp
        have h1' : (Int64.ofNat ra).toBitVec = BitVec.ofNat 64 ra := rfl
        have h2' : (BitVec.ofNat 32 ra).toNat = ra := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hraLt]
        rw [h1', Int64.toBitVec_ofBitVec]; apply BitVec.eq_of_toNat_eq
        simp only [BitVec.zeroExtend, BitVec.toNat_setWidth, h2', BitVec.toNat_ofNat]
      rwa [hze] at h1
    have hJrSafe : C2LeakSafe [.fetch (BitVec.ofNat 32 jrPc) 2, .jalr (BitVec.ofNat 32 ra)] :=
      c2LeakSafe_cons (isCore2PurePc_of_check hJrPure) (c2LeakSafe_cons trivial c2LeakSafe_nil)
    obtain ⟨cC, shC, hExC, hntC, hnpC, hpcC, hregC, h26C, h27C, himC, hstC, hfifC, hevC, hfevC⟩ :=
      c2Reach_to_coreIoExec (core₀ := cB) (sh₀ := shB) (by omega) (by omega) hraLt
        hntA hnpA hpcB himA hstA hJrReach hJrSafe
    refine ⟨cC, shC, fun clks hcl => ?_, (hPop 0#30).2.1, hntC, hnpC, hpcC, ?_, ?_, ?_, ?_,
      himC, hstC, ?_, ?_, ?_, ?_⟩
    · have hlenP : (fetchPcsOfLeak preLeak).length + 2 = (c2ReadFifoSelPcs src).length := by
        rw [← hPcsEq, List.length_append]; rfl
      have hsplit : clks = clks.take (fetchPcsOfLeak preLeak).length ++
          [clks[(fetchPcsOfLeak preLeak).length]'(by omega),
           clks[(fetchPcsOfLeak preLeak).length + 1]'(by omega)] := by
        have h1 := List.take_append_drop (fetchPcsOfLeak preLeak).length clks
        have hdrop : clks.drop (fetchPcsOfLeak preLeak).length =
            [clks[(fetchPcsOfLeak preLeak).length]'(by omega),
             clks[(fetchPcsOfLeak preLeak).length + 1]'(by omega)] := by
          apply List.ext_getElem (by simp; omega)
          intro i hi _; simp only [List.length_drop] at hi
          rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> simp
        rw [← hdrop, h1]
      let p1 := clks.take (fetchPcsOfLeak preLeak).length
      let kMid := clks[(fetchPcsOfLeak preLeak).length]'(by omega)
      let kJr := clks[(fetchPcsOfLeak preLeak).length + 1]'(by omega)
      have hA := hExA p1 (by simp [p1]; omega)
      have hB := (hPop kMid).1
      have hC := hExC [kJr] (by simp [fetchPcsOfLeak])
      have hAll := (hA.trans hB).trans hC
      have hClksEq : p1 ++ [kMid] ++ [kJr] = clks := by rw [List.append_assoc]; exact hsplit.symm
      rw [hClksEq] at hAll
      have hPcsAll : fetchPcsOfLeak preLeak ++ [cA.pc] ++
        fetchPcsOfLeak [.fetch (BitVec.ofNat 32 jrPc) 2, .jalr (BitVec.ofNat 32 ra)] =
          c2ReadFifoSelPcs src := by
        rw [hpcA]; simpa [fetchPcsOfLeak, List.append_assoc] using hPcsEq
      simpa [hPcsAll] using hAll
    · rw [hregC .x15 (by decide), BioCoreState.toScratchRegFile_get_lt16 _ (by decide)]
      dsimp only [cB]; rw [BioRegs.get_set_same _ (by decide) (by decide)]
    · intro r hr16 hr15
      rw [hregC r hr16, BioCoreState.toScratchRegFile_get_lt16 _ hr16]
      dsimp only [cB]; rw [BioRegs.get_set_of_ne _ hr15.symm, hregA r hr16,
        RegFile.get_set_of_ne _ hr15.symm, BioCoreState.toScratchRegFile_get_lt16 _ hr16]
    · rw [h26C, BioCoreState.toScratchRegFile_get_x26]; dsimp only [cB]
      rw [h26A, RegFile.get_set_of_ne _ (by decide), BioCoreState.toScratchRegFile_get_x26]
    · rw [h27C, BioCoreState.toScratchRegFile_get_x27]; dsimp only [cB]
      rw [h27A, RegFile.get_set_of_ne _ (by decide), BioCoreState.toScratchRegFile_get_x27]
    · rw [hfifC]; exact (hPop 0#30).2.2.1
    · intro f' hf'; rw [hfifC, (hPop 0#30).2.2.2.1 f' hf', hfifA]
    · rw [hevC, hevA]
    · rw [hfevC, hfevA]
  -- Dispatch the 3 concrete cases `src ∈ {0, 1, 2}`
  have hx7' : c₀.toScratchRegFile.get .x7 = BitVec.ofNat 32 src.val := by
    rw [BioCoreState.toScratchRegFile_get_lt16 _ (by decide)]; exact hx7
  rcases src with ⟨s, hs⟩
  have h3 : s = 0 ∨ s = 1 ∨ s = 2 := by omega
  rcases h3 with rfl | rfl | rfl
  · have hx7v : c₀.toScratchRegFile.get .x7 = 0#32 := hx7'
    have a0 := c2_step_imm (d := ⟨c₀.toScratchRegFile, mkCore2Mem st, {}⟩) (rd := .x15) (v := 2#32)
      (by decide) (c2_fd 0x0cc 4 ⟨.XORI .x15 .x7 (.int64 2)⟩ (by decide))
      (Or.inr (Or.inr (Or.inr (Or.inl ⟨.x7, 2, rfl, by rw [hx7v]; decide⟩))))
    let r1 := c₀.toScratchRegFile.set .x15 2#32
    have a1 := c2_step_branch (d := ⟨r1, mkCore2Mem st, {}⟩) (tgt := 0x0e0) (taken := false)
      (by decide) (by decide) (by decide) (c2_fd 0x0d0 4 ⟨.BEQ .x15 .x0 (.int64 16)⟩ (by decide))
      (Or.inl ⟨.x15, .x0, rfl, by
        rw [RegFile.get_set_same _ (by decide), RegFile.get_x0]; decide⟩) (by decide)
    have a2 := c2_step_branch (d := ⟨r1, mkCore2Mem st, {}⟩) (tgt := 0x0dc) (taken := true)
      (by decide) (by decide) (by decide) (c2_fd 0x0d4 4 ⟨.BEQ .x7 .x0 (.int64 8)⟩ (by decide))
      (Or.inl ⟨.x7, .x0, rfl, by
        rw [RegFile.get_set_of_ne _ (by decide), hx7v, RegFile.get_x0]; decide⟩) (by decide)
    exact hrun 0x0dc 0x0de 2#32 _ ⟨.ADD .x15 .x0 .x16⟩ (by decide) (by decide) rfl (by decide)
      ((a0.trans a1).trans a2) (c2LeakSafe_check_events _ (by decide)) (by decide) rfl
      (by decide) (by decide) rfl
  · have hx7v : c₀.toScratchRegFile.get .x7 = 1#32 := hx7'
    have a0 := c2_step_imm (d := ⟨c₀.toScratchRegFile, mkCore2Mem st, {}⟩) (rd := .x15) (v := 3#32)
      (by decide) (c2_fd 0x0cc 4 ⟨.XORI .x15 .x7 (.int64 2)⟩ (by decide))
      (Or.inr (Or.inr (Or.inr (Or.inl ⟨.x7, 2, rfl, by rw [hx7v]; decide⟩))))
    let r1 := c₀.toScratchRegFile.set .x15 3#32
    have a1 := c2_step_branch (d := ⟨r1, mkCore2Mem st, {}⟩) (tgt := 0x0e0) (taken := false)
      (by decide) (by decide) (by decide) (c2_fd 0x0d0 4 ⟨.BEQ .x15 .x0 (.int64 16)⟩ (by decide))
      (Or.inl ⟨.x15, .x0, rfl, by
        rw [RegFile.get_set_same _ (by decide), RegFile.get_x0]; decide⟩) (by decide)
    have a2 := c2_step_branch (d := ⟨r1, mkCore2Mem st, {}⟩) (tgt := 0x0dc) (taken := false)
      (by decide) (by decide) (by decide) (c2_fd 0x0d4 4 ⟨.BEQ .x7 .x0 (.int64 8)⟩ (by decide))
      (Or.inl ⟨.x7, .x0, rfl, by
        rw [RegFile.get_set_of_ne _ (by decide), hx7v, RegFile.get_x0]; decide⟩) (by decide)
    exact hrun 0x0d8 0x0da 3#32 _ ⟨.ADD .x15 .x0 .x17⟩ (by decide) (by decide) rfl (by decide)
      ((a0.trans a1).trans a2) (c2LeakSafe_check_events _ (by decide)) (by decide) rfl
      (by decide) (by decide) rfl
  · have hx7v : c₀.toScratchRegFile.get .x7 = 2#32 := hx7'
    have a0 := c2_step_imm (d := ⟨c₀.toScratchRegFile, mkCore2Mem st, {}⟩) (rd := .x15) (v := 0#32)
      (by decide) (c2_fd 0x0cc 4 ⟨.XORI .x15 .x7 (.int64 2)⟩ (by decide))
      (Or.inr (Or.inr (Or.inr (Or.inl ⟨.x7, 2, rfl, by rw [hx7v]; decide⟩))))
    let r1 := c₀.toScratchRegFile.set .x15 0#32
    have a1 := c2_step_branch (d := ⟨r1, mkCore2Mem st, {}⟩) (tgt := 0x0e0) (taken := true)
      (by decide) (by decide) (by decide) (c2_fd 0x0d0 4 ⟨.BEQ .x15 .x0 (.int64 16)⟩ (by decide))
      (Or.inl ⟨.x15, .x0, rfl, by
        rw [RegFile.get_set_same _ (by decide), RegFile.get_x0]; decide⟩) (by decide)
    exact hrun 0x0e0 0x0e2 0#32 _ ⟨.ADD .x15 .x0 .x18⟩ (by decide) (by decide) rfl (by decide)
      (a0.trans a1) (c2LeakSafe_check_events _ (by decide)) (by decide) rfl
      (by decide) (by decide) rfl

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.BaoWeb2k1p
