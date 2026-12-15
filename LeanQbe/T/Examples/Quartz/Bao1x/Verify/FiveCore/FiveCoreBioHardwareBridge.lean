/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.FiveCoreBioImemLoadHw
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.FiveCoreBioSliceLift
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.CoreRefines.CoreSliceBridge
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.Top.TopCoreGpioBridge
import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.Programs.ProgCommon

/-!
# FiveCore Real BIO Hardware Execution Bridge (`11,849`-FF Load + 4× `qPicoRv32` / `CoreSlice`)
(`LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.FiveCoreBioHardwareBridge`)

Composes Part 1 (`FiveCoreBioImemLoadHw`: `100`-cycle `11,849`-FF `runBioBdmaClosedLoop` loading
all `25` instruction words across all `4` BIO cores from arbitrary power-on `initRams : BioRams4`,
plus `5`-cycle APB readback) directly with Part 2 (all `4` real `1,202`-FF `qPicoRv32` hardware
cores and all `4` real `1,426`-FF `stepCoreSliceFn ⊗ bioram1kx32Step` core slices executing the
loaded `ramsLoaded[0..3]` under arbitrary `BusLive readys` including silicon `REGISTER_RAM`
`t % 2 == 1` wait states and arbitrary varying `envs : Nat → BioCoreEnv` with advancing `clkCount`):

1. `qPicoRv32_exec_fiveCore_core0`: from reset (`resetn = 0#1`), Core 0 retires `addi x28, x0, 2`
   setting `event[1] = 1` (`READY`), then after host pushes `x` to FIFO 0, pops `x`, computes
   `bioCore0Spec x = 3 * x + 1` on real `133`-FF `PicoFastMul`, and pushes to FIFO 1.
2. `qPicoRv32_exec_fiveCore_core1`: from reset, Core 1 pops `y0` from FIFO 1, computes
   `bioCore1Spec y0 = y0 ^^^ 0x4A`, and pushes to FIFO 2.
3. `qPicoRv32_exec_fiveCore_core2`: from reset, Core 2 pops `y1` from FIFO 2, computes
   `bioCore2Spec y1 = 5 * y1 + 7` on real `133`-FF `PicoFastMul`, and pushes to FIFO 3.
4. `qPicoRv32_exec_fiveCore_core3`: from reset, Core 3 pops `y2` from FIFO 3, extracts hardware
   `core_id = 3` from `x31[31:30]` (independent of varying `clkCount`!), computes
   `bioCore3Spec y2 = y2 + 3`, pushes to FIFO 0, sets `event[0] = 1` (`DONE`), and sets
   `gpio.out[0] = 1`.
5. `fiveCore_hw_imemLoad_and_all4_qPicoRv32_pipeline` &
   `fiveCore_hw_imemLoad_and_all4_coreSlice_pipeline`: single end-to-end composed theorems chaining
   Part 1's `100`-cycle `11,849`-FF `runBioBdmaClosedLoop` directly into all 4 hardware cores
   (`qPicoRv32` and `CoreSlice`), concluding `event[1] = 1`, `event[0] = 1`, `gpio.out[0] = 1`, and
   `(shFinal.fifos.get 0).pop.1 = fiveCoreSpec x`.
6. `fiveCore_bioHw_nonvacuous`: unified constructive non-vacuity witness instantiating `100`-cycle
   `11,849`-FF closed-loop IMEM load + `5`-cycle APB readback + BOTH `1,202`-FF `qPicoRv32` 4-core
   pipeline (`fiveCore_hw_imemLoad_and_all4_qPicoRv32_pipeline`) AND `1,426`-FF `CoreSlice` 4-core
   pipeline (`fiveCore_hw_imemLoad_and_all4_coreSlice_pipeline`) on `x = 10#32 → 435#32` from
   non-zero `0xDEAD_BEEF#32` power-on SRAM under `BioClockTicks.allActive`, `witnessSiliconReadys`,
   and `witnessSiliconEnvs`.

Strictly Tier-0 (`<= std3`, zero `sorry`/`native_decide`/`bv_decide`/`axiom`/`unsafe`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore

open Kraken.RISCV
open LeanQbe.T.Examples.Quartz
open LeanQbe.T.Examples.Quartz.Bao1x.Verify
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.ImemRam
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Glue.PerCoreGlue
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRegsBio
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRv32
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRv32.Alu
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRv32.Core
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.BioBdmaClosedLoop
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.CoreRefines
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.Programs
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.Top

public section

/-! ## 1. Low-Level `stepCoreCleanOp` & `BioMachine` Stepping Helpers (`<= std3`) -/

private theorem hw_pc_next_roundtrip (pc32 : BitVec 32) (sz : Nat) :
    (Int64.ofBitVec (((pc32 + BitVec.ofNat 32 sz) &&& ~~~1#32).zeroExtend 64)).toBitVec.setWidth 32
      &&& ~~~1#32 = (pc32 + BitVec.ofNat 32 sz) &&& ~~~1#32 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [Int64.toBitVec_ofBitVec, BitVec.zeroExtend, hi]

private theorem hw_stepClean_addi_deviceWrite (cid : CoreId) (core : BioCoreState)
    (shared : BioSharedState) (env : BioCoreEnv) (rd : Reg) (imm : Int64) (sz : Nat)
    (hrd0 : rd ≠ .x0) (hnb : checkWriteBlock shared env rd = none) :
    let nextPc := ((core.pc &&& ~~~1#32) + BitVec.ofNat 32 sz) &&& ~~~1#32
    let (core1, shared1) := applyDeviceWrite core shared rd (imm.toBitVec.setWidth 32)
    stepCoreCleanOp cid core shared env (.ADDI rd .x0 (.int64 imm)) sz =
      ({ core1 with pc := nextPc }, shared1, .stepped) := by
  have hrdne : (rd == .x0) = false := by cases rd <;> first | exact absurd rfl hrd0 | rfl
  have hrb : checkArchReadBlock core shared (.ADDI rd .x0 (.int64 imm)) = none := by
    unfold checkArchReadBlock archFifoRdMask archEventRd; dsimp only [opSrcRegs]; rfl
  unfold stepCoreCleanOp
  rw [hrb, show archFifoRdMask (.ADDI rd .x0 (.int64 imm)) = 0#4 from rfl,
      show popMaskedFifos shared 0#4 = shared from rfl,
      show archEvalRegs cid core shared env (.ADDI rd .x0 (.int64 imm)) = core.regs.toRegFile
        from rfl]
  unfold execBioDatapathOp
  dsimp only [Operation.interp, MachineData.setReg, evalBioEffects, ConstExpr.interp!,
    opArchRd, bioDestReg]
  simp only [hrdne, Bool.false_eq_true, ↓reduceIte, Option.map_some,
    show isFenceOp (.ADDI rd .x0 (.int64 imm)) = false from rfl, RegFile.get_set_same _ hrd0 _,
    BioRegs.toRegFile_get_lt16 _ (by decide : Reg.x0.toNat < 16), BioRegs.get_x0,
    BitVec.zero_add, hnb, hw_pc_next_roundtrip]

private theorem hw_stepClean_addi_lt16 (cid : CoreId) (core : BioCoreState)
    (shared : BioSharedState) (env : BioCoreEnv) (rd rs1 : Reg) (imm : Int64) (sz : Nat)
    (hrd0 : rd ≠ .x0) (hrd16 : rd.toNat < 16) (hrs1 : rs1.toNat < 16) :
    let nextPc := ((core.pc &&& ~~~1#32) + BitVec.ofNat 32 sz) &&& ~~~1#32
    let v := core.regs.get rs1 + imm.toBitVec.setWidth 32
    stepCoreCleanOp cid core shared env (.ADDI rd rs1 (.int64 imm)) sz =
      ({ core with pc := nextPc, regs := core.regs.set rd v }, shared, .stepped) := by
  have hm1 : fifoMaskOfReg rs1 = 0#4 := by cases rs1 <;> first | rfl | exact absurd hrs1 (by decide)
  have he1 : (some rs1 == some .x30) = false := by
    cases rs1 <;> first | rfl | exact absurd hrs1 (by decide)
  have hrdne : (rd == .x0) = false := by cases rd <;> first | exact absurd rfl hrd0 | rfl
  have hcw : checkWriteBlock shared env rd = none := by
    cases rd <;> first | rfl | exact absurd hrd16 (by decide)
  have hdw : ∀ w, applyDeviceWrite core shared rd w =
      ({ core with regs := core.regs.set rd w }, shared) := fun w => by
    cases rd <;> first | exact absurd rfl hrd0 | rfl | exact absurd hrd16 (by decide)
  have hrb : checkArchReadBlock core shared (.ADDI rd rs1 (.int64 imm)) = none := by
    unfold checkArchReadBlock archFifoRdMask archEventRd
    dsimp only [opSrcRegs]; simp only [hm1, he1]; rfl
  have ham : archFifoRdMask (.ADDI rd rs1 (.int64 imm)) = 0#4 := by
    unfold archFifoRdMask; dsimp only [opSrcRegs]; rw [hm1]; rfl
  have hev :
      archEvalRegs cid core shared env (.ADDI rd rs1 (.int64 imm)) = core.regs.toRegFile := by
    unfold archEvalRegs; dsimp only [opSrcRegs]
    simp only [show ¬(rs1.toNat ≥ 16) by omega, ↓reduceIte]
  unfold stepCoreCleanOp
  rw [hrb, ham, show popMaskedFifos shared 0#4 = shared from rfl, hev]
  unfold execBioDatapathOp
  dsimp only [Operation.interp, MachineData.setReg, evalBioEffects, ConstExpr.interp!,
    opArchRd, bioDestReg]
  simp only [hrdne, Bool.false_eq_true, ↓reduceIte, Option.map_some,
    show isFenceOp (.ADDI rd rs1 (.int64 imm)) = false from rfl, RegFile.get_set_same _ hrd0 _,
    BioRegs.toRegFile_get_lt16 _ hrs1, hcw, hdw, hw_pc_next_roundtrip]

private theorem hw_stepClean_xori_lt16 (cid : CoreId) (core : BioCoreState)
    (shared : BioSharedState) (env : BioCoreEnv) (rd rs1 : Reg) (imm : Int64) (sz : Nat)
    (hrd0 : rd ≠ .x0) (hrd16 : rd.toNat < 16) (hrs1 : rs1.toNat < 16) :
    let nextPc := ((core.pc &&& ~~~1#32) + BitVec.ofNat 32 sz) &&& ~~~1#32
    let v := core.regs.get rs1 ^^^ imm.toBitVec.setWidth 32
    stepCoreCleanOp cid core shared env (.XORI rd rs1 (.int64 imm)) sz =
      ({ core with pc := nextPc, regs := core.regs.set rd v }, shared, .stepped) := by
  have hm1 : fifoMaskOfReg rs1 = 0#4 := by cases rs1 <;> first | rfl | exact absurd hrs1 (by decide)
  have he1 : (some rs1 == some .x30) = false := by
    cases rs1 <;> first | rfl | exact absurd hrs1 (by decide)
  have hrdne : (rd == .x0) = false := by cases rd <;> first | exact absurd rfl hrd0 | rfl
  have hcw : checkWriteBlock shared env rd = none := by
    cases rd <;> first | rfl | exact absurd hrd16 (by decide)
  have hdw : ∀ w, applyDeviceWrite core shared rd w =
      ({ core with regs := core.regs.set rd w }, shared) := fun w => by
    cases rd <;> first | exact absurd rfl hrd0 | rfl | exact absurd hrd16 (by decide)
  have hrb : checkArchReadBlock core shared (.XORI rd rs1 (.int64 imm)) = none := by
    unfold checkArchReadBlock archFifoRdMask archEventRd
    dsimp only [opSrcRegs]; simp only [hm1, he1]; rfl
  have ham : archFifoRdMask (.XORI rd rs1 (.int64 imm)) = 0#4 := by
    unfold archFifoRdMask; dsimp only [opSrcRegs]; rw [hm1]; rfl
  have hev :
      archEvalRegs cid core shared env (.XORI rd rs1 (.int64 imm)) = core.regs.toRegFile := by
    unfold archEvalRegs; dsimp only [opSrcRegs]
    simp only [show ¬(rs1.toNat ≥ 16) by omega, ↓reduceIte]
  unfold stepCoreCleanOp
  rw [hrb, ham, show popMaskedFifos shared 0#4 = shared from rfl, hev]
  unfold execBioDatapathOp
  dsimp only [Operation.interp, MachineData.setReg, evalBioEffects, ConstExpr.interp!,
    opArchRd, bioDestReg]
  simp only [hrdne, Bool.false_eq_true, ↓reduceIte, Option.map_some,
    show isFenceOp (.XORI rd rs1 (.int64 imm)) = false from rfl, RegFile.get_set_same _ hrd0 _,
    BioRegs.toRegFile_get_lt16 _ hrs1, hcw, hdw, hw_pc_next_roundtrip]

private theorem hw_stepClean_mul_lt16 (cid : CoreId) (core : BioCoreState)
    (shared : BioSharedState) (env : BioCoreEnv) (rd rs1 rs2 : Reg) (sz : Nat)
    (hrd0 : rd ≠ .x0) (hrd16 : rd.toNat < 16) (h1 : rs1.toNat < 16) (h2 : rs2.toNat < 16) :
    let nextPc := ((core.pc &&& ~~~1#32) + BitVec.ofNat 32 sz) &&& ~~~1#32
    let v := core.regs.get rs1 * core.regs.get rs2
    stepCoreCleanOp cid core shared env (.MUL rd rs1 rs2) sz =
      ({ core with pc := nextPc, regs := core.regs.set rd v }, shared, .stepped) := by
  have hm1 : fifoMaskOfReg rs1 = 0#4 := by cases rs1 <;> first | rfl | exact absurd h1 (by decide)
  have hm2 : fifoMaskOfReg rs2 = 0#4 := by cases rs2 <;> first | rfl | exact absurd h2 (by decide)
  have he1 : (some rs1 == some .x30) = false := by
    cases rs1 <;> first | rfl | exact absurd h1 (by decide)
  have he2 : (some rs2 == some .x30) = false := by
    cases rs2 <;> first | rfl | exact absurd h2 (by decide)
  have hrdne : (rd == .x0) = false := by cases rd <;> first | exact absurd rfl hrd0 | rfl
  have hcw : checkWriteBlock shared env rd = none := by
    cases rd <;> first | rfl | exact absurd hrd16 (by decide)
  have hdw : ∀ w, applyDeviceWrite core shared rd w =
      ({ core with regs := core.regs.set rd w }, shared) := fun w => by
    cases rd <;> first | exact absurd rfl hrd0 | rfl | exact absurd hrd16 (by decide)
  have hrb : checkArchReadBlock core shared (.MUL rd rs1 rs2) = none := by
    unfold checkArchReadBlock archFifoRdMask archEventRd
    dsimp only [opSrcRegs]; simp only [hm1, hm2, he1, he2]; rfl
  have ham : archFifoRdMask (.MUL rd rs1 rs2) = 0#4 := by
    unfold archFifoRdMask; dsimp only [opSrcRegs]; rw [hm1, hm2]; rfl
  have hev : archEvalRegs cid core shared env (.MUL rd rs1 rs2) = core.regs.toRegFile := by
    unfold archEvalRegs; dsimp only [opSrcRegs]
    simp only [show ¬(rs1.toNat ≥ 16) by omega, show ¬(rs2.toNat ≥ 16) by omega, ↓reduceIte]
  unfold stepCoreCleanOp
  rw [hrb, ham, show popMaskedFifos shared 0#4 = shared from rfl, hev]
  unfold execBioDatapathOp
  dsimp only [Operation.interp, MachineData.setReg, evalBioEffects, opArchRd, bioDestReg]
  simp only [hrdne, Bool.false_eq_true, ↓reduceIte, Option.map_some,
    show isFenceOp (.MUL rd rs1 rs2) = false from rfl, RegFile.get_set_same _ hrd0 _,
    BioRegs.toRegFile_get_lt16 _ h1, BioRegs.toRegFile_get_lt16 _ h2, hcw, hdw,
    hw_pc_next_roundtrip]

private theorem hw_stepClean_add_lt16 (cid : CoreId) (core : BioCoreState)
    (shared : BioSharedState) (env : BioCoreEnv) (rd rs1 rs2 : Reg) (sz : Nat)
    (hrd0 : rd ≠ .x0) (hrd16 : rd.toNat < 16) (h1 : rs1.toNat < 16) (h2 : rs2.toNat < 16) :
    let nextPc := ((core.pc &&& ~~~1#32) + BitVec.ofNat 32 sz) &&& ~~~1#32
    let v := core.regs.get rs1 + core.regs.get rs2
    stepCoreCleanOp cid core shared env (.ADD rd rs1 rs2) sz =
      ({ core with pc := nextPc, regs := core.regs.set rd v }, shared, .stepped) := by
  have hm1 : fifoMaskOfReg rs1 = 0#4 := by cases rs1 <;> first | rfl | exact absurd h1 (by decide)
  have hm2 : fifoMaskOfReg rs2 = 0#4 := by cases rs2 <;> first | rfl | exact absurd h2 (by decide)
  have he1 : (some rs1 == some .x30) = false := by
    cases rs1 <;> first | rfl | exact absurd h1 (by decide)
  have he2 : (some rs2 == some .x30) = false := by
    cases rs2 <;> first | rfl | exact absurd h2 (by decide)
  have hrdne : (rd == .x0) = false := by cases rd <;> first | exact absurd rfl hrd0 | rfl
  have hcw : checkWriteBlock shared env rd = none := by
    cases rd <;> first | rfl | exact absurd hrd16 (by decide)
  have hdw : ∀ w, applyDeviceWrite core shared rd w =
      ({ core with regs := core.regs.set rd w }, shared) := fun w => by
    cases rd <;> first | exact absurd rfl hrd0 | rfl | exact absurd hrd16 (by decide)
  have hrb : checkArchReadBlock core shared (.ADD rd rs1 rs2) = none := by
    unfold checkArchReadBlock archFifoRdMask archEventRd
    dsimp only [opSrcRegs]; simp only [hm1, hm2, he1, he2]; rfl
  have ham : archFifoRdMask (.ADD rd rs1 rs2) = 0#4 := by
    unfold archFifoRdMask; dsimp only [opSrcRegs]; rw [hm1, hm2]; rfl
  have hev : archEvalRegs cid core shared env (.ADD rd rs1 rs2) = core.regs.toRegFile := by
    unfold archEvalRegs; dsimp only [opSrcRegs]
    simp only [show ¬(rs1.toNat ≥ 16) by omega, show ¬(rs2.toNat ≥ 16) by omega, ↓reduceIte]
  unfold stepCoreCleanOp
  rw [hrb, ham, show popMaskedFifos shared 0#4 = shared from rfl, hev]
  unfold execBioDatapathOp
  dsimp only [Operation.interp, MachineData.setReg, evalBioEffects, opArchRd, bioDestReg]
  simp only [hrdne, Bool.false_eq_true, ↓reduceIte, Option.map_some,
    show isFenceOp (.ADD rd rs1 rs2) = false from rfl, RegFile.get_set_same _ hrd0 _,
    BioRegs.toRegFile_get_lt16 _ h1, BioRegs.toRegFile_get_lt16 _ h2, hcw, hdw,
    hw_pc_next_roundtrip]

private theorem hw_stepClean_srli_x31 (cid : CoreId) (core : BioCoreState)
    (shared : BioSharedState) (env : BioCoreEnv) (rd : Reg) (sh sz : Nat)
    (hrd0 : rd ≠ .x0) (hrd16 : rd.toNat < 16) (hsh : sh < 32) :
    let nextPc := ((core.pc &&& ~~~1#32) + BitVec.ofNat 32 sz) &&& ~~~1#32
    let clkId : BitVec 32 := (BitVec.ofNat 2 cid.val) ++ env.clkCount
    stepCoreCleanOp cid core shared env (.SRLI rd .x31 sh) sz =
      ({ core with pc := nextPc, regs := core.regs.set rd (clkId >>> sh) },
       shared, .stepped) := by
  have hrdne : (rd == .x0) = false := by cases rd <;> first | exact absurd rfl hrd0 | rfl
  have hcw : checkWriteBlock shared env rd = none := by
    cases rd <;> first | rfl | exact absurd hrd16 (by decide)
  have hdw : ∀ w, applyDeviceWrite core shared rd w =
      ({ core with regs := core.regs.set rd w }, shared) := fun w => by
    cases rd <;> first | exact absurd rfl hrd0 | rfl | exact absurd hrd16 (by decide)
  have hrb : checkArchReadBlock core shared (.SRLI rd .x31 sh) = none := by
    unfold checkArchReadBlock archFifoRdMask archEventRd; dsimp only [opSrcRegs]; rfl
  have hget31 : (archEvalRegs cid core shared env (.SRLI rd .x31 sh)).get .x31 =
      (BitVec.ofNat 2 cid.val) ++ env.clkCount := by
    dsimp only [archEvalRegs, opSrcRegs]
    simp only [show Reg.toNat .x31 ≥ 16 from by decide, ↓reduceIte]
    rw [RegFile.get_set_same _ (by decide)]; rfl
  unfold stepCoreCleanOp
  rw [hrb, show archFifoRdMask (.SRLI rd .x31 sh) = 0#4 from rfl,
      show popMaskedFifos shared 0#4 = shared from rfl]
  unfold execBioDatapathOp
  dsimp only [Operation.interp, MachineData.setReg, evalBioEffects, opArchRd, bioDestReg,
    Config.bits, Xlen.bits]
  simp only [hrdne, hsh, decide_true, Bool.false_eq_true, ↓reduceIte,
    show isFenceOp (.SRLI rd .x31 sh) = false from rfl, evalBioEffects, Option.map_some,
    RegFile.get_set_same _ hrd0 _, hget31, hcw, hdw, hw_pc_next_roundtrip]
  rfl

private theorem hw_stepClean_srli_lt16 (cid : CoreId) (core : BioCoreState)
    (shared : BioSharedState) (env : BioCoreEnv) (rd rs1 : Reg) (sh sz : Nat)
    (hrd0 : rd ≠ .x0) (hrd16 : rd.toNat < 16) (hrs1 : rs1.toNat < 16) (hsh : sh < 32) :
    let nextPc := ((core.pc &&& ~~~1#32) + BitVec.ofNat 32 sz) &&& ~~~1#32
    let v := core.regs.get rs1 >>> sh
    stepCoreCleanOp cid core shared env (.SRLI rd rs1 sh) sz =
      ({ core with pc := nextPc, regs := core.regs.set rd v }, shared, .stepped) := by
  have hm1 : fifoMaskOfReg rs1 = 0#4 := by cases rs1 <;> first | rfl | exact absurd hrs1 (by decide)
  have he1 : (some rs1 == some .x30) = false := by
    cases rs1 <;> first | rfl | exact absurd hrs1 (by decide)
  have hrdne : (rd == .x0) = false := by cases rd <;> first | exact absurd rfl hrd0 | rfl
  have hcw : checkWriteBlock shared env rd = none := by
    cases rd <;> first | rfl | exact absurd hrd16 (by decide)
  have hdw : ∀ w, applyDeviceWrite core shared rd w =
      ({ core with regs := core.regs.set rd w }, shared) := fun w => by
    cases rd <;> first | exact absurd rfl hrd0 | rfl | exact absurd hrd16 (by decide)
  have hrb : checkArchReadBlock core shared (.SRLI rd rs1 sh) = none := by
    unfold checkArchReadBlock archFifoRdMask archEventRd
    dsimp only [opSrcRegs]; simp only [hm1, he1]; rfl
  have ham : archFifoRdMask (.SRLI rd rs1 sh) = 0#4 := by
    unfold archFifoRdMask; dsimp only [opSrcRegs]; rw [hm1]; rfl
  have hev : archEvalRegs cid core shared env (.SRLI rd rs1 sh) = core.regs.toRegFile := by
    unfold archEvalRegs; dsimp only [opSrcRegs]
    simp only [show ¬(rs1.toNat ≥ 16) by omega, ↓reduceIte]
  unfold stepCoreCleanOp
  rw [hrb, ham, show popMaskedFifos shared 0#4 = shared from rfl, hev]
  unfold execBioDatapathOp
  dsimp only [Operation.interp, MachineData.setReg, evalBioEffects, opArchRd, bioDestReg,
    Config.bits, Xlen.bits]
  simp only [hrdne, hsh, decide_true, Bool.false_eq_true, ↓reduceIte,
    show isFenceOp (.SRLI rd rs1 sh) = false from rfl, evalBioEffects, Option.map_some,
    RegFile.get_set_same _ hrd0 _, BioRegs.toRegFile_get_lt16 _ hrs1, hcw, hdw,
    hw_pc_next_roundtrip]
  rfl

/-- Hardware `core_id = 3` extraction from `x31 = {3#2, clkCount}` via two `srli 15` instructions
is identically `3#32` for EVERY arbitrary `clkCount : BitVec 30`! -/
private theorem hw_core3_id_extract (clk : BitVec 30) :
    (((BitVec.ofNat 2 3 ++ clk : BitVec 32) >>> 15) >>> 15) = 3#32 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_append]
  by_cases h0 : i = 0
  · subst h0
    simp only [show ¬(15 + (15 + 0) < 30) by omega, ↓reduceIte,
      show 15 + (15 + 0) - 30 = 0 from rfl]; decide
  · by_cases h1 : i = 1
    · subst h1
      simp only [show ¬(15 + (15 + 1) < 30) by omega, ↓reduceIte,
        show 15 + (15 + 1) - 30 = 1 from rfl]; decide
    · have h32 : (3#32 : BitVec 32).getLsbD i = false := by
        have hpow : 4 ≤ 2 ^ i := by
          have := Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : 2 ≤ i); omega
        simp only [BitVec.getLsbD, BitVec.toNat_ofNat, Nat.testBit, Nat.shiftRight_eq_div_pow,
          show 3 % 2 ^ 32 = 3 from rfl, Nat.div_eq_of_lt (by omega : 3 < 2 ^ i)]; rfl
      rw [h32]
      simp only [show ¬(15 + (15 + i) < 30) by omega, ↓reduceIte,
        BitVec.getLsbD_ofNat, show ¬(15 + (15 + i) - 30 < 2) by omega, decide_false,
        Bool.false_and]

private theorem hw_readWord32_eq_of_mem_eq (cid : CoreId) (sh1 sh2 : BioSharedState)
    (him : sh2.imems = sh1.imems) (hfl : sh2.filter = sh1.filter) (hex : sh2.extMem = sh1.extMem) :
    ∀ a, bioReadWord32 cid sh2 a = bioReadWord32 cid sh1 a := fun a => by
  unfold bioReadWord32; rw [him, hfl, hex]

private theorem bioProgWord_noQuantaRd_dec :
    ∀ (c : CoreId) (i : Fin (bioProgWords c).length),
      (picoDecodeAll ((bioProgWords c)[i])).decoded_rs1 ≠ 20#5 ∧
      (picoDecodeAll ((bioProgWords c)[i])).decoded_rs2 ≠ 20#5 := by
  decide

private theorem bioProgWord_noQuantaRd (c : CoreId) (sh : BioSharedState)
    (him : FiveCoreProgLoaded c (sh.imems.get c)) (i : Nat) (hi : i < (bioProgWords c).length) :
    NoQuantaRdAt c sh (BitVec.ofNat 32 (4 * i)) := by
  have hlt : i < 1024 := by
    rcases c with ⟨nc, hnc⟩
    match nc, hnc with
    | 0, _ | 1, _ | 2, _ | 3, _ => simp only [bioProgWords, bioProg0Words, bioProg1Words,
        bioProg2Words, bioProg3Words, List.length_cons, List.length_nil] at hi; omega
  have hDec := bioProgWord_noQuantaRd_dec c ⟨i, hi⟩
  exact noQuantaRdAt_of_local_word c sh i _ hlt (him i hi) hDec.1 hDec.2

/-! ## 2. Per-Core Architectural `BioMachine` Invariants & Exact Deterministic Specs -/

-- ### Core 0: Phase 0a (`addi x28, x0, 2` → READY) and Phase 0b (`pop x; 3*x+1; push y0`)

private theorem core0_step_pc0 (c : BioCoreState) (sh : BioSharedState) (env : BioCoreEnv)
    (him : FiveCoreProgLoaded 0 (sh.imems.get 0))
    (hnt : c.trapped = false) (hnp : c.pendingWb = none) (hpc : c.pc = 0#32) :
    stepCore 0 c sh env =
      ({ c with pc := 4#32 }, { sh with eventBits := sh.eventBits ||| 2#24 }, .stepped) ∧
    StepPrecondStream 0 c sh env := by
  have hdec : bioDecode ((bioProg0Words[0]'(by decide)).extractLsb' 0 16)
      (bioProg0Words[0]'(by decide)) =
      some ⟨⟨.ADDI .x28 .x0 (.int64 2)⟩, 4, .x0, .x2, true, false, some .x28⟩ := rfl
  refine ⟨?_, stepPrecondStream_of_nonStoreNonBranch_local_word 0 c sh env 0 _ _ (by omega)
    hnt hnp hpc (him 0 (by decide)) hdec rfl (bioProgWord_noQuantaRd 0 sh him 1 (by decide))
    (fun k _ _ _ h => by cases k <;> cases h) (fun k _ _ _ h => by cases k <;> cases h)⟩
  rw [stepCore_eq_clean_of_word 0 c sh env 0 _ _ (by omega) hnt hnp hpc (him 0 (by decide))
    hdec rfl]
  rw [hw_stepClean_addi_deviceWrite 0 c sh env .x28 2 4 (by decide) rfl]
  simp only [hpc]; rfl

private theorem core0_step_pc4 (x : BitVec 32) (c : BioCoreState) (sh : BioSharedState)
    (env : BioCoreEnv) (him : FiveCoreProgLoaded 0 (sh.imems.get 0))
    (hnt : c.trapped = false) (hnp : c.pendingWb = none) (hpc : c.pc = 4#32)
    (hF0Rd : (sh.fifos.get 0).readable = true) (hF0Head : (sh.fifos.get 0).pop.1 = x) :
    stepCore 0 c sh env =
      ({ c with pc := 8#32, regs := c.regs.set .x10 x },
       { sh with fifos := sh.fifos.set 0 (sh.fifos.get 0).pop.2 }, .stepped) ∧
    StepPrecondStream 0 c sh env := by
  have hdec : bioDecode ((bioProg0Words[1]'(by decide)).extractLsb' 0 16)
      (bioProg0Words[1]'(by decide)) =
      some ⟨⟨.ADDI .x10 .x16 (.int64 0)⟩, 4, .x16, .x0, true, false, some .x10⟩ := rfl
  refine ⟨?_, stepPrecondStream_of_nonStoreNonBranch_local_word 0 c sh env 1 _ _ (by omega)
    hnt hnp hpc (him 1 (by decide)) hdec rfl (bioProgWord_noQuantaRd 0 sh him 2 (by decide))
    (fun k _ _ _ h => by cases k <;> cases h) (fun k _ _ _ h => by cases k <;> cases h)⟩
  rw [stepCore_eq_clean_of_word 0 c sh env 1 _ _ (by omega) hnt hnp hpc (him 1 (by decide))
    hdec rfl]
  have hok : stepCoreCleanOp 0 c sh env (.ADDI .x10 .x16 (.int64 0)) 4 = _ :=
    stepCoreCleanOp_mv_popFifo_ok 0 c sh env 0 .x10 4 (by decide) (by decide) hF0Rd
  rw [hok]
  cases hEnt : (sh.fifos.get 0).entries with
  | nil => simp [BioFifo.readable, hEnt] at hF0Rd
  | cons hd tl =>
    simp only [BioFifo.pop, hEnt] at hF0Head ⊢
    subst hF0Head; simp only [hpc]; rfl

private theorem core0_step_pc8 (c : BioCoreState) (sh : BioSharedState) (env : BioCoreEnv)
    (him : FiveCoreProgLoaded 0 (sh.imems.get 0))
    (hnt : c.trapped = false) (hnp : c.pendingWb = none) (hpc : c.pc = 8#32) :
    stepCore 0 c sh env =
      ({ c with pc := 12#32, regs := c.regs.set .x11 3#32 }, sh, .stepped) ∧
    StepPrecondStream 0 c sh env := by
  have hdec : bioDecode ((bioProg0Words[2]'(by decide)).extractLsb' 0 16)
      (bioProg0Words[2]'(by decide)) =
      some ⟨⟨.ADDI .x11 .x0 (.int64 3)⟩, 4, .x0, .x3, true, false, some .x11⟩ := rfl
  refine ⟨?_, stepPrecondStream_of_nonStoreNonBranch_local_word 0 c sh env 2 _ _ (by omega)
    hnt hnp hpc (him 2 (by decide)) hdec rfl (bioProgWord_noQuantaRd 0 sh him 3 (by decide))
    (fun k _ _ _ h => by cases k <;> cases h) (fun k _ _ _ h => by cases k <;> cases h)⟩
  rw [stepCore_eq_clean_of_word 0 c sh env 2 _ _ (by omega) hnt hnp hpc (him 2 (by decide))
    hdec rfl]
  rw [hw_stepClean_addi_lt16 0 c sh env .x11 .x0 3 4 (by decide) (by decide) (by decide)]
  simp only [hpc, BioRegs.get_x0, BitVec.zero_add]; rfl

private theorem core0_step_pc12 (x : BitVec 32) (c : BioCoreState) (sh : BioSharedState)
    (env : BioCoreEnv) (him : FiveCoreProgLoaded 0 (sh.imems.get 0))
    (hnt : c.trapped = false) (hnp : c.pendingWb = none) (hpc : c.pc = 12#32)
    (hx10 : c.regs.X10 = x) (hx11 : c.regs.X11 = 3#32) :
    stepCore 0 c sh env =
      ({ c with pc := 16#32, regs := c.regs.set .x10 (3#32 * x) }, sh, .stepped) ∧
    StepPrecondStream 0 c sh env := by
  have hdec : bioDecode ((bioProg0Words[3]'(by decide)).extractLsb' 0 16)
      (bioProg0Words[3]'(by decide)) =
      some ⟨⟨.MUL .x10 .x10 .x11⟩, 4, .x10, .x11, true, true, some .x10⟩ := rfl
  refine ⟨?_, stepPrecondStream_of_nonStoreNonBranch_local_word 0 c sh env 3 _ _ (by omega)
    hnt hnp hpc (him 3 (by decide)) hdec rfl (bioProgWord_noQuantaRd 0 sh him 4 (by decide))
    (fun k _ _ _ h => by cases k <;> cases h) (fun k _ _ _ h => by cases k <;> cases h)⟩
  rw [stepCore_eq_clean_of_word 0 c sh env 3 _ _ (by omega) hnt hnp hpc (him 3 (by decide))
    hdec rfl]
  rw [hw_stepClean_mul_lt16 0 c sh env .x10 .x10 .x11 4
    (by decide) (by decide) (by decide) (by decide)]
  have hmul : x * 3#32 = 3#32 * x := BitVec.mul_comm x 3#32
  change ({ c with pc := ((c.pc &&& ~~~1#32) + 4#32) &&& ~~~1#32,
                   regs := c.regs.set .x10 (c.regs.X10 * c.regs.X11) }, sh, StepStatus.stepped) = _
  rw [hpc, hx10, hx11, hmul]; rfl

private theorem core0_step_pc16 (x : BitVec 32) (c : BioCoreState) (sh : BioSharedState)
    (env : BioCoreEnv) (him : FiveCoreProgLoaded 0 (sh.imems.get 0))
    (hnt : c.trapped = false) (hnp : c.pendingWb = none) (hpc : c.pc = 16#32)
    (hx10 : c.regs.X10 = 3#32 * x) :
    stepCore 0 c sh env =
      ({ c with pc := 20#32, regs := c.regs.set .x10 (bioCore0Spec x) }, sh, .stepped) ∧
    StepPrecondStream 0 c sh env := by
  have hdec : bioDecode ((bioProg0Words[4]'(by decide)).extractLsb' 0 16)
      (bioProg0Words[4]'(by decide)) =
      some ⟨⟨.ADDI .x10 .x10 (.int64 1)⟩, 4, .x10, .x1, true, false, some .x10⟩ := rfl
  refine ⟨?_, stepPrecondStream_of_nonStoreNonBranch_local_word 0 c sh env 4 _ _ (by omega)
    hnt hnp hpc (him 4 (by decide)) hdec rfl (bioProgWord_noQuantaRd 0 sh him 5 (by decide))
    (fun k _ _ _ h => by cases k <;> cases h) (fun k _ _ _ h => by cases k <;> cases h)⟩
  rw [stepCore_eq_clean_of_word 0 c sh env 4 _ _ (by omega) hnt hnp hpc (him 4 (by decide))
    hdec rfl]
  rw [hw_stepClean_addi_lt16 0 c sh env .x10 .x10 1 4 (by decide) (by decide) (by decide)]
  change ({ c with pc := ((c.pc &&& ~~~1#32) + 4#32) &&& ~~~1#32,
                   regs := c.regs.set .x10 (c.regs.X10 + 1#32) }, sh, StepStatus.stepped) = _
  rw [hpc, hx10]; rfl

private theorem core0_step_pc20 (y0 : BitVec 32) (c : BioCoreState) (sh : BioSharedState)
    (env : BioCoreEnv) (him : FiveCoreProgLoaded 0 (sh.imems.get 0))
    (hnt : c.trapped = false) (hnp : c.pendingWb = none) (hpc : c.pc = 20#32)
    (hx10 : c.regs.X10 = y0) (hF1Wr : (sh.fifos.get 1).writable = true) :
    stepCore 0 c sh env =
      ({ c with pc := 24#32 },
       { sh with fifos := sh.fifos.set 1 ((sh.fifos.get 1).push y0) }, .stepped) ∧
    StepPrecondStream 0 c sh env := by
  have hdec : bioDecode ((bioProg0Words[5]'(by decide)).extractLsb' 0 16)
      (bioProg0Words[5]'(by decide)) =
      some ⟨⟨.ADDI .x17 .x10 (.int64 0)⟩, 4, .x10, .x0, true, false, some .x17⟩ := rfl
  refine ⟨?_, stepPrecondStream_of_nonStoreNonBranch_local_word 0 c sh env 5 _ _ (by omega)
    hnt hnp hpc (him 5 (by decide)) hdec rfl (bioProgWord_noQuantaRd 0 sh him 6 (by decide))
    (fun k _ _ _ h => by cases k <;> cases h) (fun k _ _ _ h => by cases k <;> cases h)⟩
  rw [stepCore_eq_clean_of_word 0 c sh env 5 _ _ (by omega) hnt hnp hpc (him 5 (by decide))
    hdec rfl]
  have hok : stepCoreCleanOp 0 c sh env (.ADDI .x17 .x10 (.int64 0)) 4 = _ :=
    stepCoreCleanOp_mv_pushFifo_ok 0 c sh env 1 .x10 4 (by decide) hF1Wr
  rw [hok]
  change ({ c with pc := ((c.pc &&& ~~~1#32) + 4#32) &&& ~~~1#32 },
          { sh with fifos := sh.fifos.set 1 ((sh.fifos.get 1).push c.regs.X10) },
          StepStatus.stepped) = _
  rw [hpc, hx10]; rfl

-- ### Core 1 (`pop y0; xori 0x4A; push y1`)

private theorem core1_step_pc0 (y0 : BitVec 32) (c : BioCoreState) (sh : BioSharedState)
    (env : BioCoreEnv) (him : FiveCoreProgLoaded 1 (sh.imems.get 1))
    (hnt : c.trapped = false) (hnp : c.pendingWb = none) (hpc : c.pc = 0#32)
    (hF1Rd : (sh.fifos.get 1).readable = true) (hF1Head : (sh.fifos.get 1).pop.1 = y0) :
    stepCore 1 c sh env =
      ({ c with pc := 4#32, regs := c.regs.set .x10 y0 },
       { sh with fifos := sh.fifos.set 1 (sh.fifos.get 1).pop.2 }, .stepped) ∧
    StepPrecondStream 1 c sh env := by
  have hdec : bioDecode ((bioProg1Words[0]'(by decide)).extractLsb' 0 16)
      (bioProg1Words[0]'(by decide)) =
      some ⟨⟨.ADDI .x10 .x17 (.int64 0)⟩, 4, .x17, .x0, true, false, some .x10⟩ := rfl
  refine ⟨?_, stepPrecondStream_of_nonStoreNonBranch_local_word 1 c sh env 0 _ _ (by omega)
    hnt hnp hpc (him 0 (by decide)) hdec rfl (bioProgWord_noQuantaRd 1 sh him 1 (by decide))
    (fun k _ _ _ h => by cases k <;> cases h) (fun k _ _ _ h => by cases k <;> cases h)⟩
  rw [stepCore_eq_clean_of_word 1 c sh env 0 _ _ (by omega) hnt hnp hpc (him 0 (by decide))
    hdec rfl]
  have hok : stepCoreCleanOp 1 c sh env (.ADDI .x10 .x17 (.int64 0)) 4 = _ :=
    stepCoreCleanOp_mv_popFifo_ok 1 c sh env 1 .x10 4 (by decide) (by decide) hF1Rd
  rw [hok]
  cases hEnt : (sh.fifos.get 1).entries with
  | nil => simp [BioFifo.readable, hEnt] at hF1Rd
  | cons hd tl =>
    simp only [BioFifo.pop, hEnt] at hF1Head ⊢
    subst hF1Head; simp only [hpc]; rfl

private theorem core1_step_pc4 (y0 : BitVec 32) (c : BioCoreState) (sh : BioSharedState)
    (env : BioCoreEnv) (him : FiveCoreProgLoaded 1 (sh.imems.get 1))
    (hnt : c.trapped = false) (hnp : c.pendingWb = none) (hpc : c.pc = 4#32)
    (hx10 : c.regs.X10 = y0) :
    stepCore 1 c sh env =
      ({ c with pc := 8#32, regs := c.regs.set .x10 (bioCore1Spec y0) }, sh, .stepped) ∧
    StepPrecondStream 1 c sh env := by
  have hdec : bioDecode ((bioProg1Words[1]'(by decide)).extractLsb' 0 16)
      (bioProg1Words[1]'(by decide)) =
      some ⟨⟨.XORI .x10 .x10 (.int64 0x4A)⟩, 4, .x10, .x10, true, false, some .x10⟩ := rfl
  refine ⟨?_, stepPrecondStream_of_nonStoreNonBranch_local_word 1 c sh env 1 _ _ (by omega)
    hnt hnp hpc (him 1 (by decide)) hdec rfl (bioProgWord_noQuantaRd 1 sh him 2 (by decide))
    (fun k _ _ _ h => by cases k <;> cases h) (fun k _ _ _ h => by cases k <;> cases h)⟩
  rw [stepCore_eq_clean_of_word 1 c sh env 1 _ _ (by omega) hnt hnp hpc (him 1 (by decide))
    hdec rfl]
  rw [hw_stepClean_xori_lt16 1 c sh env .x10 .x10 0x4A 4 (by decide) (by decide) (by decide)]
  change ({ c with pc := ((c.pc &&& ~~~1#32) + 4#32) &&& ~~~1#32,
                   regs := c.regs.set .x10 (c.regs.X10 ^^^ 0x4A#32) }, sh, StepStatus.stepped) = _
  rw [hpc, hx10]; rfl

private theorem core1_step_pc8 (y1 : BitVec 32) (c : BioCoreState) (sh : BioSharedState)
    (env : BioCoreEnv) (him : FiveCoreProgLoaded 1 (sh.imems.get 1))
    (hnt : c.trapped = false) (hnp : c.pendingWb = none) (hpc : c.pc = 8#32)
    (hx10 : c.regs.X10 = y1) (hF2Wr : (sh.fifos.get 2).writable = true) :
    stepCore 1 c sh env =
      ({ c with pc := 12#32 },
       { sh with fifos := sh.fifos.set 2 ((sh.fifos.get 2).push y1) }, .stepped) ∧
    StepPrecondStream 1 c sh env := by
  have hdec : bioDecode ((bioProg1Words[2]'(by decide)).extractLsb' 0 16)
      (bioProg1Words[2]'(by decide)) =
      some ⟨⟨.ADDI .x18 .x10 (.int64 0)⟩, 4, .x10, .x0, true, false, some .x18⟩ := rfl
  refine ⟨?_, stepPrecondStream_of_nonStoreNonBranch_local_word 1 c sh env 2 _ _ (by omega)
    hnt hnp hpc (him 2 (by decide)) hdec rfl (bioProgWord_noQuantaRd 1 sh him 3 (by decide))
    (fun k _ _ _ h => by cases k <;> cases h) (fun k _ _ _ h => by cases k <;> cases h)⟩
  rw [stepCore_eq_clean_of_word 1 c sh env 2 _ _ (by omega) hnt hnp hpc (him 2 (by decide))
    hdec rfl]
  have hok : stepCoreCleanOp 1 c sh env (.ADDI .x18 .x10 (.int64 0)) 4 = _ :=
    stepCoreCleanOp_mv_pushFifo_ok 1 c sh env 2 .x10 4 (by decide) hF2Wr
  rw [hok]
  change ({ c with pc := ((c.pc &&& ~~~1#32) + 4#32) &&& ~~~1#32 },
          { sh with fifos := sh.fifos.set 2 ((sh.fifos.get 2).push c.regs.X10) },
          StepStatus.stepped) = _
  rw [hpc, hx10]; rfl

-- ### Core 2 (`pop y1; 5*y1+7; push y2`)

private theorem core2_step_pc0 (y1 : BitVec 32) (c : BioCoreState) (sh : BioSharedState)
    (env : BioCoreEnv) (him : FiveCoreProgLoaded 2 (sh.imems.get 2))
    (hnt : c.trapped = false) (hnp : c.pendingWb = none) (hpc : c.pc = 0#32)
    (hF2Rd : (sh.fifos.get 2).readable = true) (hF2Head : (sh.fifos.get 2).pop.1 = y1) :
    stepCore 2 c sh env =
      ({ c with pc := 4#32, regs := c.regs.set .x10 y1 },
       { sh with fifos := sh.fifos.set 2 (sh.fifos.get 2).pop.2 }, .stepped) ∧
    StepPrecondStream 2 c sh env := by
  have hdec : bioDecode ((bioProg2Words[0]'(by decide)).extractLsb' 0 16)
      (bioProg2Words[0]'(by decide)) =
      some ⟨⟨.ADDI .x10 .x18 (.int64 0)⟩, 4, .x18, .x0, true, false, some .x10⟩ := rfl
  refine ⟨?_, stepPrecondStream_of_nonStoreNonBranch_local_word 2 c sh env 0 _ _ (by omega)
    hnt hnp hpc (him 0 (by decide)) hdec rfl (bioProgWord_noQuantaRd 2 sh him 1 (by decide))
    (fun k _ _ _ h => by cases k <;> cases h) (fun k _ _ _ h => by cases k <;> cases h)⟩
  rw [stepCore_eq_clean_of_word 2 c sh env 0 _ _ (by omega) hnt hnp hpc (him 0 (by decide))
    hdec rfl]
  have hok : stepCoreCleanOp 2 c sh env (.ADDI .x10 .x18 (.int64 0)) 4 = _ :=
    stepCoreCleanOp_mv_popFifo_ok 2 c sh env 2 .x10 4 (by decide) (by decide) hF2Rd
  rw [hok]
  cases hEnt : (sh.fifos.get 2).entries with
  | nil => simp [BioFifo.readable, hEnt] at hF2Rd
  | cons hd tl =>
    simp only [BioFifo.pop, hEnt] at hF2Head ⊢
    subst hF2Head; simp only [hpc]; rfl

private theorem core2_step_pc4 (c : BioCoreState) (sh : BioSharedState) (env : BioCoreEnv)
    (him : FiveCoreProgLoaded 2 (sh.imems.get 2))
    (hnt : c.trapped = false) (hnp : c.pendingWb = none) (hpc : c.pc = 4#32) :
    stepCore 2 c sh env =
      ({ c with pc := 8#32, regs := c.regs.set .x11 5#32 }, sh, .stepped) ∧
    StepPrecondStream 2 c sh env := by
  have hdec : bioDecode ((bioProg2Words[1]'(by decide)).extractLsb' 0 16)
      (bioProg2Words[1]'(by decide)) =
      some ⟨⟨.ADDI .x11 .x0 (.int64 5)⟩, 4, .x0, .x5, true, false, some .x11⟩ := rfl
  refine ⟨?_, stepPrecondStream_of_nonStoreNonBranch_local_word 2 c sh env 1 _ _ (by omega)
    hnt hnp hpc (him 1 (by decide)) hdec rfl (bioProgWord_noQuantaRd 2 sh him 2 (by decide))
    (fun k _ _ _ h => by cases k <;> cases h) (fun k _ _ _ h => by cases k <;> cases h)⟩
  rw [stepCore_eq_clean_of_word 2 c sh env 1 _ _ (by omega) hnt hnp hpc (him 1 (by decide))
    hdec rfl]
  rw [hw_stepClean_addi_lt16 2 c sh env .x11 .x0 5 4 (by decide) (by decide) (by decide)]
  simp only [hpc, BioRegs.get_x0, BitVec.zero_add]; rfl

private theorem core2_step_pc8 (y1 : BitVec 32) (c : BioCoreState) (sh : BioSharedState)
    (env : BioCoreEnv) (him : FiveCoreProgLoaded 2 (sh.imems.get 2))
    (hnt : c.trapped = false) (hnp : c.pendingWb = none) (hpc : c.pc = 8#32)
    (hx10 : c.regs.X10 = y1) (hx11 : c.regs.X11 = 5#32) :
    stepCore 2 c sh env =
      ({ c with pc := 12#32, regs := c.regs.set .x10 (5#32 * y1) }, sh, .stepped) ∧
    StepPrecondStream 2 c sh env := by
  have hdec : bioDecode ((bioProg2Words[2]'(by decide)).extractLsb' 0 16)
      (bioProg2Words[2]'(by decide)) =
      some ⟨⟨.MUL .x10 .x10 .x11⟩, 4, .x10, .x11, true, true, some .x10⟩ := rfl
  refine ⟨?_, stepPrecondStream_of_nonStoreNonBranch_local_word 2 c sh env 2 _ _ (by omega)
    hnt hnp hpc (him 2 (by decide)) hdec rfl (bioProgWord_noQuantaRd 2 sh him 3 (by decide))
    (fun k _ _ _ h => by cases k <;> cases h) (fun k _ _ _ h => by cases k <;> cases h)⟩
  rw [stepCore_eq_clean_of_word 2 c sh env 2 _ _ (by omega) hnt hnp hpc (him 2 (by decide))
    hdec rfl]
  rw [hw_stepClean_mul_lt16 2 c sh env .x10 .x10 .x11 4
    (by decide) (by decide) (by decide) (by decide)]
  have hmul : y1 * 5#32 = 5#32 * y1 := BitVec.mul_comm y1 5#32
  change ({ c with pc := ((c.pc &&& ~~~1#32) + 4#32) &&& ~~~1#32,
                   regs := c.regs.set .x10 (c.regs.X10 * c.regs.X11) }, sh, StepStatus.stepped) = _
  rw [hpc, hx10, hx11, hmul]; rfl

private theorem core2_step_pc12 (y1 : BitVec 32) (c : BioCoreState) (sh : BioSharedState)
    (env : BioCoreEnv) (him : FiveCoreProgLoaded 2 (sh.imems.get 2))
    (hnt : c.trapped = false) (hnp : c.pendingWb = none) (hpc : c.pc = 12#32)
    (hx10 : c.regs.X10 = 5#32 * y1) :
    stepCore 2 c sh env =
      ({ c with pc := 16#32, regs := c.regs.set .x10 (bioCore2Spec y1) }, sh, .stepped) ∧
    StepPrecondStream 2 c sh env := by
  have hdec : bioDecode ((bioProg2Words[3]'(by decide)).extractLsb' 0 16)
      (bioProg2Words[3]'(by decide)) =
      some ⟨⟨.ADDI .x10 .x10 (.int64 7)⟩, 4, .x10, .x7, true, false, some .x10⟩ := rfl
  refine ⟨?_, stepPrecondStream_of_nonStoreNonBranch_local_word 2 c sh env 3 _ _ (by omega)
    hnt hnp hpc (him 3 (by decide)) hdec rfl (bioProgWord_noQuantaRd 2 sh him 4 (by decide))
    (fun k _ _ _ h => by cases k <;> cases h) (fun k _ _ _ h => by cases k <;> cases h)⟩
  rw [stepCore_eq_clean_of_word 2 c sh env 3 _ _ (by omega) hnt hnp hpc (him 3 (by decide))
    hdec rfl]
  rw [hw_stepClean_addi_lt16 2 c sh env .x10 .x10 7 4 (by decide) (by decide) (by decide)]
  change ({ c with pc := ((c.pc &&& ~~~1#32) + 4#32) &&& ~~~1#32,
                   regs := c.regs.set .x10 (c.regs.X10 + 7#32) }, sh, StepStatus.stepped) = _
  rw [hpc, hx10]; rfl

private theorem core2_step_pc16 (y2 : BitVec 32) (c : BioCoreState) (sh : BioSharedState)
    (env : BioCoreEnv) (him : FiveCoreProgLoaded 2 (sh.imems.get 2))
    (hnt : c.trapped = false) (hnp : c.pendingWb = none) (hpc : c.pc = 16#32)
    (hx10 : c.regs.X10 = y2) (hF3Wr : (sh.fifos.get 3).writable = true) :
    stepCore 2 c sh env =
      ({ c with pc := 20#32 },
       { sh with fifos := sh.fifos.set 3 ((sh.fifos.get 3).push y2) }, .stepped) ∧
    StepPrecondStream 2 c sh env := by
  have hdec : bioDecode ((bioProg2Words[4]'(by decide)).extractLsb' 0 16)
      (bioProg2Words[4]'(by decide)) =
      some ⟨⟨.ADDI .x19 .x10 (.int64 0)⟩, 4, .x10, .x0, true, false, some .x19⟩ := rfl
  refine ⟨?_, stepPrecondStream_of_nonStoreNonBranch_local_word 2 c sh env 4 _ _ (by omega)
    hnt hnp hpc (him 4 (by decide)) hdec rfl (bioProgWord_noQuantaRd 2 sh him 5 (by decide))
    (fun k _ _ _ h => by cases k <;> cases h) (fun k _ _ _ h => by cases k <;> cases h)⟩
  rw [stepCore_eq_clean_of_word 2 c sh env 4 _ _ (by omega) hnt hnp hpc (him 4 (by decide))
    hdec rfl]
  have hok : stepCoreCleanOp 2 c sh env (.ADDI .x19 .x10 (.int64 0)) 4 = _ :=
    stepCoreCleanOp_mv_pushFifo_ok 2 c sh env 3 .x10 4 (by decide) hF3Wr
  rw [hok]
  change ({ c with pc := ((c.pc &&& ~~~1#32) + 4#32) &&& ~~~1#32 },
          { sh with fifos := sh.fifos.set 3 ((sh.fifos.get 3).push c.regs.X10) },
          StepStatus.stepped) = _
  rw [hpc, hx10]; rfl

-- ### Core 3 (`pop y2; srli x31 15; srli 15; add; push y3; event[0]; gpio[0]`)

private theorem core3_step_pc0 (y2 : BitVec 32) (c : BioCoreState) (sh : BioSharedState)
    (env : BioCoreEnv) (him : FiveCoreProgLoaded 3 (sh.imems.get 3))
    (hnt : c.trapped = false) (hnp : c.pendingWb = none) (hpc : c.pc = 0#32)
    (hF3Rd : (sh.fifos.get 3).readable = true) (hF3Head : (sh.fifos.get 3).pop.1 = y2) :
    stepCore 3 c sh env =
      ({ c with pc := 4#32, regs := c.regs.set .x10 y2 },
       { sh with fifos := sh.fifos.set 3 (sh.fifos.get 3).pop.2 }, .stepped) ∧
    StepPrecondStream 3 c sh env := by
  have hdec : bioDecode ((bioProg3Words[0]'(by decide)).extractLsb' 0 16)
      (bioProg3Words[0]'(by decide)) =
      some ⟨⟨.ADDI .x10 .x19 (.int64 0)⟩, 4, .x19, .x0, true, false, some .x10⟩ := rfl
  refine ⟨?_, stepPrecondStream_of_nonStoreNonBranch_local_word 3 c sh env 0 _ _ (by omega)
    hnt hnp hpc (him 0 (by decide)) hdec rfl (bioProgWord_noQuantaRd 3 sh him 1 (by decide))
    (fun k _ _ _ h => by cases k <;> cases h) (fun k _ _ _ h => by cases k <;> cases h)⟩
  rw [stepCore_eq_clean_of_word 3 c sh env 0 _ _ (by omega) hnt hnp hpc (him 0 (by decide))
    hdec rfl]
  have hok : stepCoreCleanOp 3 c sh env (.ADDI .x10 .x19 (.int64 0)) 4 = _ :=
    stepCoreCleanOp_mv_popFifo_ok 3 c sh env 3 .x10 4 (by decide) (by decide) hF3Rd
  rw [hok]
  cases hEnt : (sh.fifos.get 3).entries with
  | nil => simp [BioFifo.readable, hEnt] at hF3Rd
  | cons hd tl =>
    simp only [BioFifo.pop, hEnt] at hF3Head ⊢
    subst hF3Head; simp only [hpc]; rfl

private theorem core3_step_pc4 (c : BioCoreState) (sh : BioSharedState) (env : BioCoreEnv)
    (him : FiveCoreProgLoaded 3 (sh.imems.get 3))
    (hnt : c.trapped = false) (hnp : c.pendingWb = none) (hpc : c.pc = 4#32) :
    stepCore 3 c sh env =
      ({ c with pc := 8#32,
                regs := c.regs.set .x11 ((BitVec.ofNat 2 3 ++ env.clkCount) >>> 15) },
       sh, .stepped) ∧
    StepPrecondStream 3 c sh env := by
  have hdec : bioDecode ((bioProg3Words[1]'(by decide)).extractLsb' 0 16)
      (bioProg3Words[1]'(by decide)) =
      some ⟨⟨.SRLI .x11 .x31 15⟩, 4, .x31, .x15, true, false, some .x11⟩ := rfl
  refine ⟨?_, stepPrecondStream_of_nonStoreNonBranch_local_word 3 c sh env 1 _ _ (by omega)
    hnt hnp hpc (him 1 (by decide)) hdec rfl (bioProgWord_noQuantaRd 3 sh him 2 (by decide))
    (fun k _ _ _ h => by cases k <;> cases h) (fun k _ _ _ h => by cases k <;> cases h)⟩
  rw [stepCore_eq_clean_of_word 3 c sh env 1 _ _ (by omega) hnt hnp hpc (him 1 (by decide))
    hdec rfl]
  rw [hw_stepClean_srli_x31 3 c sh env .x11 15 4 (by decide) (by decide) (by decide)]
  simp only [hpc]; rfl

private theorem core3_step_pc8 (c : BioCoreState) (sh : BioSharedState) (env : BioCoreEnv)
    (him : FiveCoreProgLoaded 3 (sh.imems.get 3))
    (hnt : c.trapped = false) (hnp : c.pendingWb = none) (hpc : c.pc = 8#32)
    (hsh15 : c.regs.X11 >>> 15 = 3#32) :
    stepCore 3 c sh env =
      ({ c with pc := 12#32, regs := c.regs.set .x11 3#32 }, sh, .stepped) ∧
    StepPrecondStream 3 c sh env := by
  have hdec : bioDecode ((bioProg3Words[2]'(by decide)).extractLsb' 0 16)
      (bioProg3Words[2]'(by decide)) =
      some ⟨⟨.SRLI .x11 .x11 15⟩, 4, .x11, .x15, true, false, some .x11⟩ := rfl
  refine ⟨?_, stepPrecondStream_of_nonStoreNonBranch_local_word 3 c sh env 2 _ _ (by omega)
    hnt hnp hpc (him 2 (by decide)) hdec rfl (bioProgWord_noQuantaRd 3 sh him 3 (by decide))
    (fun k _ _ _ h => by cases k <;> cases h) (fun k _ _ _ h => by cases k <;> cases h)⟩
  rw [stepCore_eq_clean_of_word 3 c sh env 2 _ _ (by omega) hnt hnp hpc (him 2 (by decide))
    hdec rfl]
  rw [hw_stepClean_srli_lt16 3 c sh env .x11 .x11 15 4
    (by decide) (by decide) (by decide) (by decide)]
  change ({ c with pc := ((c.pc &&& ~~~1#32) + 4#32) &&& ~~~1#32,
                   regs := c.regs.set .x11 (c.regs.X11 >>> 15) }, sh, StepStatus.stepped) = _
  rw [hpc, hsh15]; rfl

private theorem core3_step_pc12 (y2 : BitVec 32) (c : BioCoreState) (sh : BioSharedState)
    (env : BioCoreEnv) (him : FiveCoreProgLoaded 3 (sh.imems.get 3))
    (hnt : c.trapped = false) (hnp : c.pendingWb = none) (hpc : c.pc = 12#32)
    (hx10 : c.regs.X10 = y2) (hx11 : c.regs.X11 = 3#32) :
    stepCore 3 c sh env =
      ({ c with pc := 16#32, regs := c.regs.set .x10 (bioCore3Spec y2) }, sh, .stepped) ∧
    StepPrecondStream 3 c sh env := by
  have hdec : bioDecode ((bioProg3Words[3]'(by decide)).extractLsb' 0 16)
      (bioProg3Words[3]'(by decide)) =
      some ⟨⟨.ADD .x10 .x10 .x11⟩, 4, .x10, .x11, true, true, some .x10⟩ := rfl
  refine ⟨?_, stepPrecondStream_of_nonStoreNonBranch_local_word 3 c sh env 3 _ _ (by omega)
    hnt hnp hpc (him 3 (by decide)) hdec rfl (bioProgWord_noQuantaRd 3 sh him 4 (by decide))
    (fun k _ _ _ h => by cases k <;> cases h) (fun k _ _ _ h => by cases k <;> cases h)⟩
  rw [stepCore_eq_clean_of_word 3 c sh env 3 _ _ (by omega) hnt hnp hpc (him 3 (by decide))
    hdec rfl]
  rw [hw_stepClean_add_lt16 3 c sh env .x10 .x10 .x11 4
    (by decide) (by decide) (by decide) (by decide)]
  change ({ c with pc := ((c.pc &&& ~~~1#32) + 4#32) &&& ~~~1#32,
                   regs := c.regs.set .x10 (c.regs.X10 + c.regs.X11) }, sh, StepStatus.stepped) = _
  rw [hpc, hx10, hx11]; rfl

private theorem core3_step_pc16 (y3 : BitVec 32) (c : BioCoreState) (sh : BioSharedState)
    (env : BioCoreEnv) (him : FiveCoreProgLoaded 3 (sh.imems.get 3))
    (hnt : c.trapped = false) (hnp : c.pendingWb = none) (hpc : c.pc = 16#32)
    (hx10 : c.regs.X10 = y3) (hF0Wr : (sh.fifos.get 0).writable = true) :
    stepCore 3 c sh env =
      ({ c with pc := 20#32 },
       { sh with fifos := sh.fifos.set 0 ((sh.fifos.get 0).push y3) }, .stepped) ∧
    StepPrecondStream 3 c sh env := by
  have hdec : bioDecode ((bioProg3Words[4]'(by decide)).extractLsb' 0 16)
      (bioProg3Words[4]'(by decide)) =
      some ⟨⟨.ADDI .x16 .x10 (.int64 0)⟩, 4, .x10, .x0, true, false, some .x16⟩ := rfl
  refine ⟨?_, stepPrecondStream_of_nonStoreNonBranch_local_word 3 c sh env 4 _ _ (by omega)
    hnt hnp hpc (him 4 (by decide)) hdec rfl (bioProgWord_noQuantaRd 3 sh him 5 (by decide))
    (fun k _ _ _ h => by cases k <;> cases h) (fun k _ _ _ h => by cases k <;> cases h)⟩
  rw [stepCore_eq_clean_of_word 3 c sh env 4 _ _ (by omega) hnt hnp hpc (him 4 (by decide))
    hdec rfl]
  have hok : stepCoreCleanOp 3 c sh env (.ADDI .x16 .x10 (.int64 0)) 4 = _ :=
    stepCoreCleanOp_mv_pushFifo_ok 3 c sh env 0 .x10 4 (by decide) hF0Wr
  rw [hok]
  change ({ c with pc := ((c.pc &&& ~~~1#32) + 4#32) &&& ~~~1#32 },
          { sh with fifos := sh.fifos.set 0 ((sh.fifos.get 0).push c.regs.X10) },
          StepStatus.stepped) = _
  rw [hpc, hx10]; rfl

private theorem core3_step_pc20 (c : BioCoreState) (sh : BioSharedState) (env : BioCoreEnv)
    (him : FiveCoreProgLoaded 3 (sh.imems.get 3))
    (hnt : c.trapped = false) (hnp : c.pendingWb = none) (hpc : c.pc = 20#32) :
    stepCore 3 c sh env =
      ({ c with pc := 24#32 }, { sh with eventBits := sh.eventBits ||| 1#24 }, .stepped) ∧
    StepPrecondStream 3 c sh env := by
  have hdec : bioDecode ((bioProg3Words[5]'(by decide)).extractLsb' 0 16)
      (bioProg3Words[5]'(by decide)) =
      some ⟨⟨.ADDI .x28 .x0 (.int64 1)⟩, 4, .x0, .x1, true, false, some .x28⟩ := rfl
  refine ⟨?_, stepPrecondStream_of_nonStoreNonBranch_local_word 3 c sh env 5 _ _ (by omega)
    hnt hnp hpc (him 5 (by decide)) hdec rfl (bioProgWord_noQuantaRd 3 sh him 6 (by decide))
    (fun k _ _ _ h => by cases k <;> cases h) (fun k _ _ _ h => by cases k <;> cases h)⟩
  rw [stepCore_eq_clean_of_word 3 c sh env 5 _ _ (by omega) hnt hnp hpc (him 5 (by decide))
    hdec rfl]
  rw [hw_stepClean_addi_deviceWrite 3 c sh env .x28 1 4 (by decide) rfl]
  simp only [hpc]; rfl

private theorem core3_step_pc24 (c : BioCoreState) (sh : BioSharedState) (env : BioCoreEnv)
    (him : FiveCoreProgLoaded 3 (sh.imems.get 3))
    (hnt : c.trapped = false) (hnp : c.pendingWb = none) (hpc : c.pc = 24#32)
    (hgm : c.gpioMask = bioGpioMaskReset) :
    stepCore 3 c sh env =
      ({ c with pc := 28#32 },
       { sh with gpio := sh.gpio.withOut (sh.gpio.out ||| 1#32) }, .stepped) ∧
    StepPrecondStream 3 c sh env := by
  have hdec : bioDecode ((bioProg3Words[6]'(by decide)).extractLsb' 0 16)
      (bioProg3Words[6]'(by decide)) =
      some ⟨⟨.ADDI .x22 .x0 (.int64 1)⟩, 4, .x0, .x1, true, false, some .x22⟩ := rfl
  refine ⟨?_, stepPrecondStream_of_nonStoreNonBranch_local_word 3 c sh env 6 _ _ (by omega)
    hnt hnp hpc (him 6 (by decide)) hdec rfl (bioProgWord_noQuantaRd 3 sh him 7 (by decide))
    (fun k _ _ _ h => by cases k <;> cases h) (fun k _ _ _ h => by cases k <;> cases h)⟩
  rw [stepCore_eq_clean_of_word 3 c sh env 6 _ _ (by omega) hnt hnp hpc (him 6 (by decide))
    hdec rfl]
  rw [hw_stepClean_addi_deviceWrite 3 c sh env .x22 1 4 (by decide) rfl]
  simp only [hpc, hgm, bioGpioMaskReset]
  have h1 : (0xFFFF_FFFF#32 &&& (1 : Int64).toBitVec.setWidth 32) = 1#32 := by decide
  rw [h1]; rfl

private theorem gpio_withOut_out_bit0 (g : GpioState) :
    (g.withOut (g.out ||| 1#32)).out.getLsbD 0 = true := by
  unfold GpioState.withOut
  cases g.snapOut <;> simp

private theorem ev24_or_bit (ev : BitVec 24) (b : Nat) (m : BitVec 24)
    (hm : m.getLsbD b = true) : (ev ||| m).getLsbD b = true := by
  simp [BitVec.getLsbD_or, hm]

/-! ## 3. All 4 Real `1,202`-FF `qPicoRv32` Hardware Cores Executing from Reset (`<= std3`) -/

/-- **Core 0 Hardware Execution (`qPicoRv32_exec_fiveCore_core0`, `<= std3`):**
Starting from hardware reset (`resetn = 0#1`) on `1,202`-FF `qPicoRv32` with `imems[0]` matching
loaded `bioProg0Words`, under ANY `BusLive readys` (including silicon `REGISTER_RAM` `t % 2 == 1`)
and ANY varying `envs : Nat → BioCoreEnv`:
1. **Phase 0a (`READY`):** Core 0 retires `addi x28, x0, 2`, asserting `event[1] = 1` (`READY`).
2. **Host Seed Push:** Host pushes symbolic `x : BitVec 32` into FIFO 0
   (`coreBoundaryRel_frame_imem` carries Core 0's `CoreBoundaryRel` across the FIFO 0 write).
3. **Phase 0b (`3*x + 1` on real `133`-FF `PicoFastMul`):** Core 0 pops `x` from FIFO 0, computes
   `y0 = bioCore0Spec x = 3 * x + 1`, pushes `y0` to FIFO 1, and lands at `pc = 24#32`. -/
theorem qPicoRv32_exec_fiveCore_core0 (x : BitVec 32)
    (q0 : PicoRv32State) (core0 : BioCoreState) (sh0 : BioSharedState) (rstInp : PicoRv32In)
    (envs : Nat → BioCoreEnv) (readys : Nat → Bool) (t0 : Nat)
    (hlive : BusLive readys)
    (hregs0 : absBioRegs q0.cpuregs.regs = core0.regs)
    (hnqr0Dec : FetchNoQuantaRd q0.core.dec)
    (hrst : rstInp.resetn = 0#1)
    (him0 : FiveCoreProgLoaded 0 (sh0.imems.get 0))
    (hF0Empty : (sh0.fifos.get 0).entries = [])
    (hF1Wr : (sh0.fifos.get 1).writable = true) :
    let qRst := PicoRv32State.ofQ (qPicoRv32.stepFn q0.toQ rstInp.toQ).1
    let shReady : BioSharedState := { sh0 with eventBits := sh0.eventBits ||| 2#24 }
    let shSeed : BioSharedState :=
      { shReady with fifos := shReady.fifos.set 0 ((shReady.fifos.get 0).push x) }
    ∃ (K0a K0b : Nat) (envsA envsB : List BioCoreEnv)
      (qReady qDone : PicoRv32State) (cReady cDone : BioCoreState) (shDone : BioSharedState),
      K0a ≥ 1 ∧ envsA.length = 1 ∧ StreamSampleAligned envs (t0 + 1) K0a envsA ∧
      runPicoCoreStream 0 qRst sh0 envs readys t0 (1 + K0a) = (qReady, shReady) ∧
      CoreBoundaryRel 0 qReady cReady shReady ∧
      cReady.pc = 4#32 ∧ shReady.eventBits.getLsbD 1 = true ∧
      K0b ≥ 5 ∧ envsB.length = 5 ∧ StreamSampleAligned envs (t0 + 1 + K0a) K0b envsB ∧
      runPicoCoreStream 0 qReady shSeed envs readys (t0 + 1 + K0a) K0b = (qDone, shDone) ∧
      CoreBoundaryRel 0 qDone cDone shDone ∧
      cDone.pc = 24#32 ∧ cDone.trapped = false ∧
      cDone.regs.get .a0 = bioCore0Spec x ∧
      (shDone.fifos.get 0).entries = [] ∧
      shDone.fifos.get 1 = (sh0.fifos.get 1).push (bioCore0Spec x) ∧
      shDone.fifos.get 2 = sh0.fifos.get 2 ∧
      shDone.fifos.get 3 = sh0.fifos.get 3 ∧
      shDone.eventBits = sh0.eventBits ||| 2#24 ∧
      shDone.gpio = sh0.gpio ∧
      shDone.imems = sh0.imems ∧
      shDone.extMem = sh0.extMem ∧
      shDone.filter = sh0.filter ∧
      shDone.irqCfg = sh0.irqCfg ∧
      shDone.fifoEvents = sh0.fifoEvents := by
  let qRst := PicoRv32State.ofQ (qPicoRv32.stepFn q0.toQ rstInp.toQ).1
  let cRst := BioCoreState.reset core0
  let shReady : BioSharedState := { sh0 with eventBits := sh0.eventBits ||| 2#24 }
  let shSeed : BioSharedState :=
    { shReady with fifos := shReady.fifos.set 0 ((shReady.fifos.get 0).push x) }
  obtain ⟨qPost, hPost, hRelPost⟩ :=
    qPicoRv32_reset_establishes_rel_any_mr 0 q0 core0 sh0 (envs t0) (readys t0) rstInp
      hregs0 hnqr0Dec hrst (bioProgWord_noQuantaRd 0 sh0 him0 0 (by decide))
  -- Phase 0a: `addi x28, x0, 2` (`READY`)
  obtain ⟨k0, tRd0, tWb0, qReady, hk0, hLo0, hMid0, hHi0, hpair0⟩ :=
    qPicoRv32_refines_stepCore_stream 0 qPost cRst sh0 envs readys (t0 + 1) hlive hRelPost
      (fun t => (core0_step_pc0 cRst sh0 (envs t) him0 rfl rfl rfl).2)
  let e0 : BioCoreEnv := { clkCount := (envs tRd0).clkCount, quantum := (envs tWb0).quantum }
  dsimp only at hpair0
  rw [(core0_step_pc0 cRst sh0 e0 him0 rfl rfl rfl).1] at hpair0
  rcases hpair0 with ⟨hRun0, hRelReady⟩
  let cReady : BioCoreState := { cRst with pc := 4#32 }
  have hRunA : runPicoCoreStream 0 qRst sh0 envs readys t0 (1 + k0) = (qReady, shReady) := by
    rw [runPicoCoreStream_add, runPicoCoreStream_one, hPost]; exact hRun0
  -- Frame `CoreBoundaryRel` across host FIFO 0 push `shReady → shSeed`
  have hRelSeed : CoreBoundaryRel 0 qReady cReady shSeed :=
    coreBoundaryRel_frame_imem 0 qReady cReady shReady shSeed
      (hw_readWord32_eq_of_mem_eq 0 shReady shSeed rfl rfl rfl) hRelReady
  -- Phase 0b: 5 instructions (`pop x; addi 3; mul; addi 1; push y0`)
  have hF0SeedEnt : (shSeed.fifos.get 0).entries = [x] := by
    dsimp only [shSeed, shReady]
    rw [Vec4.get_set_same]; unfold BioFifo.push BioFifo.writable; rw [hF0Empty]; rfl
  have hF0SeedRd : (shSeed.fifos.get 0).readable = true := by
    unfold BioFifo.readable; rw [hF0SeedEnt]; rfl
  have hF0SeedHead : (shSeed.fifos.get 0).pop.1 = x := by
    unfold BioFifo.pop; rw [hF0SeedEnt]
  have hF0PoppedEnt : ((shSeed.fifos.get 0).pop.2).entries = [] := by
    unfold BioFifo.pop; rw [hF0SeedEnt]
  let c1 : BioCoreState := { cReady with pc := 8#32, regs := cReady.regs.set .x10 x }
  let sh1 : BioSharedState := { shSeed with fifos := shSeed.fifos.set 0 (shSeed.fifos.get 0).pop.2 }
  obtain ⟨k1, tRd1, tWb1, q1, hk1, hLo1, hMid1, hHi1, hpair1⟩ :=
    qPicoRv32_refines_stepCore_stream 0 qReady cReady shSeed envs readys (t0 + 1 + k0) hlive
      hRelSeed (fun t => (core0_step_pc4 x cReady shSeed (envs t) him0 rfl rfl rfl
        hF0SeedRd hF0SeedHead).2)
  let e1 : BioCoreEnv := { clkCount := (envs tRd1).clkCount, quantum := (envs tWb1).quantum }
  dsimp only at hpair1
  rw [(core0_step_pc4 x cReady shSeed e1 him0 rfl rfl rfl hF0SeedRd hF0SeedHead).1] at hpair1
  rcases hpair1 with ⟨hRun1, hRel1⟩
  let c2 : BioCoreState := { c1 with pc := 12#32, regs := c1.regs.set .x11 3#32 }
  obtain ⟨k2, tRd2, tWb2, q2, hk2, hLo2, hMid2, hHi2, hpair2⟩ :=
    qPicoRv32_refines_stepCore_stream 0 q1 c1 sh1 envs readys (t0 + 1 + k0 + k1) hlive hRel1
      (fun t => (core0_step_pc8 c1 sh1 (envs t) him0 rfl rfl rfl).2)
  let e2 : BioCoreEnv := { clkCount := (envs tRd2).clkCount, quantum := (envs tWb2).quantum }
  dsimp only at hpair2
  rw [(core0_step_pc8 c1 sh1 e2 him0 rfl rfl rfl).1] at hpair2
  rcases hpair2 with ⟨hRun2, hRel2⟩
  let c3 : BioCoreState := { c2 with pc := 16#32, regs := c2.regs.set .x10 (3#32 * x) }
  obtain ⟨k3, tRd3, tWb3, q3, hk3, hLo3, hMid3, hHi3, hpair3⟩ :=
    qPicoRv32_refines_stepCore_stream 0 q2 c2 sh1 envs readys (t0 + 1 + k0 + k1 + k2) hlive hRel2
      (fun t => (core0_step_pc12 x c2 sh1 (envs t) him0 rfl rfl rfl rfl rfl).2)
  let e3 : BioCoreEnv := { clkCount := (envs tRd3).clkCount, quantum := (envs tWb3).quantum }
  dsimp only at hpair3
  rw [(core0_step_pc12 x c2 sh1 e3 him0 rfl rfl rfl rfl rfl).1] at hpair3
  rcases hpair3 with ⟨hRun3, hRel3⟩
  let c4 : BioCoreState := { c3 with pc := 20#32, regs := c3.regs.set .x10 (bioCore0Spec x) }
  obtain ⟨k4, tRd4, tWb4, q4, hk4, hLo4, hMid4, hHi4, hpair4⟩ :=
    qPicoRv32_refines_stepCore_stream 0 q3 c3 sh1 envs readys (t0 + 1 + k0 + k1 + k2 + k3) hlive
      hRel3 (fun t => (core0_step_pc16 x c3 sh1 (envs t) him0 rfl rfl rfl rfl).2)
  let e4 : BioCoreEnv := { clkCount := (envs tRd4).clkCount, quantum := (envs tWb4).quantum }
  dsimp only at hpair4
  rw [(core0_step_pc16 x c3 sh1 e4 him0 rfl rfl rfl rfl).1] at hpair4
  rcases hpair4 with ⟨hRun4, hRel4⟩
  have hF1Wr1 : (sh1.fifos.get 1).writable = true := by
    dsimp only [sh1, shSeed, shReady]
    rw [Vec4.get_set_of_ne _ (by decide), Vec4.get_set_of_ne _ (by decide)]; exact hF1Wr
  let cDone : BioCoreState := { c4 with pc := 24#32 }
  let shDone : BioSharedState :=
    { sh1 with fifos := sh1.fifos.set 1 ((sh1.fifos.get 1).push (bioCore0Spec x)) }
  obtain ⟨k5, tRd5, tWb5, qDone, hk5, hLo5, hMid5, hHi5, hpair5⟩ :=
    qPicoRv32_refines_stepCore_stream 0 q4 c4 sh1 envs readys (t0 + 1 + k0 + k1 + k2 + k3 + k4)
      hlive hRel4 (fun t => (core0_step_pc20 (bioCore0Spec x) c4 sh1 (envs t) him0 rfl rfl rfl
        rfl hF1Wr1).2)
  let e5 : BioCoreEnv := { clkCount := (envs tRd5).clkCount, quantum := (envs tWb5).quantum }
  dsimp only at hpair5
  rw [(core0_step_pc20 (bioCore0Spec x) c4 sh1 e5 him0 rfl rfl rfl rfl hF1Wr1).1] at hpair5
  rcases hpair5 with ⟨hRun5, hRelDone⟩
  let K0b := k1 + k2 + k3 + k4 + k5
  have hRunB : runPicoCoreStream 0 qReady shSeed envs readys (t0 + 1 + k0) K0b =
      (qDone, shDone) := by
    have hK : K0b = k1 + (k2 + (k3 + (k4 + k5))) := by omega
    rw [hK, runPicoCoreStream_add, hRun1]; dsimp only
    rw [runPicoCoreStream_add, show t0 + 1 + k0 + k1 = t0 + 1 + k0 + k1 from rfl, hRun2]; dsimp only
    rw [runPicoCoreStream_add, show t0 + 1 + k0 + k1 + k2 = t0 + 1 + k0 + k1 + k2 from rfl, hRun3]
    dsimp only
    rw [runPicoCoreStream_add,
      show t0 + 1 + k0 + k1 + k2 + k3 = t0 + 1 + k0 + k1 + k2 + k3 from rfl, hRun4]
    dsimp only
    exact hRun5
  refine ⟨k0, K0b, [e0], [e1, e2, e3, e4, e5], qReady, qDone, cReady, cDone, shDone,
    hk0, rfl,
    ⟨k0, tRd0, tWb0, hk0, Nat.le_refl _, hLo0, hMid0, hHi0, rfl, by show k0 - k0 = 0; omega⟩,
    hRunA, hRelReady, rfl, ev24_or_bit sh0.eventBits 1 2#24 (by decide),
    by omega, rfl, ?_, hRunB, hRelDone, rfl, rfl, rfl, ?_, ?_, ?_, ?_,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · refine ⟨k1, tRd1, tWb1, hk1, by omega, hLo1, hMid1, hHi1, rfl,
      ⟨k2, tRd2, tWb2, hk2, by omega, hLo2, hMid2, hHi2, rfl,
      ⟨k3, tRd3, tWb3, hk3, by omega, hLo3, hMid3, hHi3, rfl,
      ⟨k4, tRd4, tWb4, hk4, by omega, hLo4, hMid4, hHi4, rfl,
      ⟨k5, tRd5, tWb5, hk5, by omega, hLo5, hMid5, hHi5, rfl, by show _ = 0; omega⟩⟩⟩⟩⟩
  · dsimp only [shDone, sh1]
    rw [Vec4.get_set_of_ne _ (by decide), Vec4.get_set_same]; exact hF0PoppedEnt
  · dsimp only [shDone, sh1, shSeed, shReady]
    rw [Vec4.get_set_same, Vec4.get_set_of_ne _ (by decide), Vec4.get_set_of_ne _ (by decide)]
  · dsimp only [shDone, sh1, shSeed, shReady]
    rw [Vec4.get_set_of_ne _ (by decide), Vec4.get_set_of_ne _ (by decide),
      Vec4.get_set_of_ne _ (by decide)]
  · dsimp only [shDone, sh1, shSeed, shReady]
    rw [Vec4.get_set_of_ne _ (by decide), Vec4.get_set_of_ne _ (by decide),
      Vec4.get_set_of_ne _ (by decide)]

/-- **Core 1 Hardware Execution (`qPicoRv32_exec_fiveCore_core1`, `<= std3`):**
From hardware reset (`resetn = 0#1`) on `1,202`-FF `qPicoRv32` with `imems[1]` matching loaded
`bioProg1Words` and FIFO 1 holding `y0`, under ANY `BusLive readys` and ANY varying `envs`, Core 1
pops `y0` from FIFO 1, computes `y1 = bioCore1Spec y0 = y0 ^^^ 0x4A`, pushes `y1` to FIFO 2, and
lands at `pc = 12#32`. -/
theorem qPicoRv32_exec_fiveCore_core1 (y0 : BitVec 32)
    (q1_init : PicoRv32State) (core1 : BioCoreState) (sh0 : BioSharedState) (rstInp : PicoRv32In)
    (envs : Nat → BioCoreEnv) (readys : Nat → Bool) (t0 : Nat)
    (hlive : BusLive readys)
    (hregs1 : absBioRegs q1_init.cpuregs.regs = core1.regs)
    (hnqr1Dec : FetchNoQuantaRd q1_init.core.dec)
    (hrst : rstInp.resetn = 0#1)
    (him1 : FiveCoreProgLoaded 1 (sh0.imems.get 1))
    (hF1Rd : (sh0.fifos.get 1).readable = true)
    (hF1Head : (sh0.fifos.get 1).pop.1 = y0)
    (hF2Wr : (sh0.fifos.get 2).writable = true) :
    let qRst := PicoRv32State.ofQ (qPicoRv32.stepFn q1_init.toQ rstInp.toQ).1
    ∃ (K1 : Nat) (stepEnvs : List BioCoreEnv)
      (qDone : PicoRv32State) (cDone : BioCoreState) (shDone : BioSharedState),
      K1 ≥ 3 ∧ stepEnvs.length = 3 ∧ StreamSampleAligned envs (t0 + 1) K1 stepEnvs ∧
      runPicoCoreStream 1 qRst sh0 envs readys t0 (1 + K1) = (qDone, shDone) ∧
      CoreBoundaryRel 1 qDone cDone shDone ∧
      cDone.pc = 12#32 ∧ cDone.trapped = false ∧
      cDone.regs.get .a0 = bioCore1Spec y0 ∧
      shDone.fifos.get 0 = sh0.fifos.get 0 ∧
      shDone.fifos.get 1 = (sh0.fifos.get 1).pop.2 ∧
      shDone.fifos.get 2 = (sh0.fifos.get 2).push (bioCore1Spec y0) ∧
      shDone.fifos.get 3 = sh0.fifos.get 3 ∧
      shDone.eventBits = sh0.eventBits ∧
      shDone.gpio = sh0.gpio ∧
      shDone.imems = sh0.imems ∧
      shDone.extMem = sh0.extMem ∧
      shDone.filter = sh0.filter ∧
      shDone.irqCfg = sh0.irqCfg ∧
      shDone.fifoEvents = sh0.fifoEvents := by
  let qRst := PicoRv32State.ofQ (qPicoRv32.stepFn q1_init.toQ rstInp.toQ).1
  let cRst := BioCoreState.reset core1
  obtain ⟨qPost, hPost, hRelPost⟩ :=
    qPicoRv32_reset_establishes_rel_any_mr 1 q1_init core1 sh0 (envs t0) (readys t0) rstInp
      hregs1 hnqr1Dec hrst (bioProgWord_noQuantaRd 1 sh0 him1 0 (by decide))
  let c1 : BioCoreState := { cRst with pc := 4#32, regs := cRst.regs.set .x10 y0 }
  let sh1 : BioSharedState := { sh0 with fifos := sh0.fifos.set 1 (sh0.fifos.get 1).pop.2 }
  obtain ⟨k0, tRd0, tWb0, q1, hk0, hLo0, hMid0, hHi0, hpair0⟩ :=
    qPicoRv32_refines_stepCore_stream 1 qPost cRst sh0 envs readys (t0 + 1) hlive hRelPost
      (fun t => (core1_step_pc0 y0 cRst sh0 (envs t) him1 rfl rfl rfl hF1Rd hF1Head).2)
  let e0 : BioCoreEnv := { clkCount := (envs tRd0).clkCount, quantum := (envs tWb0).quantum }
  dsimp only at hpair0
  rw [(core1_step_pc0 y0 cRst sh0 e0 him1 rfl rfl rfl hF1Rd hF1Head).1] at hpair0
  rcases hpair0 with ⟨hRun0, hRel1⟩
  let c2 : BioCoreState := { c1 with pc := 8#32, regs := c1.regs.set .x10 (bioCore1Spec y0) }
  obtain ⟨k1, tRd1, tWb1, q2, hk1, hLo1, hMid1, hHi1, hpair1⟩ :=
    qPicoRv32_refines_stepCore_stream 1 q1 c1 sh1 envs readys (t0 + 1 + k0) hlive hRel1
      (fun t => (core1_step_pc4 y0 c1 sh1 (envs t) him1 rfl rfl rfl rfl).2)
  let e1 : BioCoreEnv := { clkCount := (envs tRd1).clkCount, quantum := (envs tWb1).quantum }
  dsimp only at hpair1
  rw [(core1_step_pc4 y0 c1 sh1 e1 him1 rfl rfl rfl rfl).1] at hpair1
  rcases hpair1 with ⟨hRun1, hRel2⟩
  have hF2Wr1 : (sh1.fifos.get 2).writable = true := by
    dsimp only [sh1]; rw [Vec4.get_set_of_ne _ (by decide)]; exact hF2Wr
  let cDone : BioCoreState := { c2 with pc := 12#32 }
  let shDone : BioSharedState :=
    { sh1 with fifos := sh1.fifos.set 2 ((sh1.fifos.get 2).push (bioCore1Spec y0)) }
  obtain ⟨k2, tRd2, tWb2, qDone, hk2, hLo2, hMid2, hHi2, hpair2⟩ :=
    qPicoRv32_refines_stepCore_stream 1 q2 c2 sh1 envs readys (t0 + 1 + k0 + k1) hlive hRel2
      (fun t => (core1_step_pc8 (bioCore1Spec y0) c2 sh1 (envs t) him1 rfl rfl rfl rfl hF2Wr1).2)
  let e2 : BioCoreEnv := { clkCount := (envs tRd2).clkCount, quantum := (envs tWb2).quantum }
  dsimp only at hpair2
  rw [(core1_step_pc8 (bioCore1Spec y0) c2 sh1 e2 him1 rfl rfl rfl rfl hF2Wr1).1] at hpair2
  rcases hpair2 with ⟨hRun2, hRelDone⟩
  let K1 := k0 + k1 + k2
  have hRun : runPicoCoreStream 1 qRst sh0 envs readys t0 (1 + K1) = (qDone, shDone) := by
    have hK : 1 + K1 = 1 + (k0 + (k1 + k2)) := by omega
    rw [hK, runPicoCoreStream_add, runPicoCoreStream_one, hPost]; dsimp only
    rw [runPicoCoreStream_add, hRun0]; dsimp only
    rw [runPicoCoreStream_add, hRun1]; dsimp only
    exact hRun2
  refine ⟨K1, [e0, e1, e2], qDone, cDone, shDone, by omega, rfl, ?_, hRun, hRelDone, rfl, rfl,
    rfl, ?_, ?_, ?_, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · refine ⟨k0, tRd0, tWb0, hk0, by omega, hLo0, hMid0, hHi0, rfl,
      ⟨k1, tRd1, tWb1, hk1, by omega, hLo1, hMid1, hHi1, rfl,
      ⟨k2, tRd2, tWb2, hk2, by omega, hLo2, hMid2, hHi2, rfl, by show _ = 0; omega⟩⟩⟩
  · dsimp only [shDone, sh1]
    rw [Vec4.get_set_of_ne _ (by decide), Vec4.get_set_of_ne _ (by decide)]
  · dsimp only [shDone, sh1]
    rw [Vec4.get_set_of_ne _ (by decide), Vec4.get_set_same]
  · dsimp only [shDone, sh1]
    rw [Vec4.get_set_same, Vec4.get_set_of_ne _ (by decide)]
  · dsimp only [shDone, sh1]
    rw [Vec4.get_set_of_ne _ (by decide), Vec4.get_set_of_ne _ (by decide)]

/-- **Core 2 Hardware Execution (`qPicoRv32_exec_fiveCore_core2`, `<= std3`):**
From hardware reset (`resetn = 0#1`) on `1,202`-FF `qPicoRv32` with `imems[2]` matching loaded
`bioProg2Words` and FIFO 2 holding `y1`, under ANY `BusLive readys` and ANY varying `envs`, Core 2
pops `y1` from FIFO 2, computes `y2 = bioCore2Spec y1 = 5 * y1 + 7` on real `133`-FF `PicoFastMul`,
pushes `y2` to FIFO 3, and lands at `pc = 20#32`. -/
theorem qPicoRv32_exec_fiveCore_core2 (y1 : BitVec 32)
    (q2_init : PicoRv32State) (core2 : BioCoreState) (sh0 : BioSharedState) (rstInp : PicoRv32In)
    (envs : Nat → BioCoreEnv) (readys : Nat → Bool) (t0 : Nat)
    (hlive : BusLive readys)
    (hregs2 : absBioRegs q2_init.cpuregs.regs = core2.regs)
    (hnqr2Dec : FetchNoQuantaRd q2_init.core.dec)
    (hrst : rstInp.resetn = 0#1)
    (him2 : FiveCoreProgLoaded 2 (sh0.imems.get 2))
    (hF2Rd : (sh0.fifos.get 2).readable = true)
    (hF2Head : (sh0.fifos.get 2).pop.1 = y1)
    (hF3Wr : (sh0.fifos.get 3).writable = true) :
    let qRst := PicoRv32State.ofQ (qPicoRv32.stepFn q2_init.toQ rstInp.toQ).1
    ∃ (K2 : Nat) (stepEnvs : List BioCoreEnv)
      (qDone : PicoRv32State) (cDone : BioCoreState) (shDone : BioSharedState),
      K2 ≥ 5 ∧ stepEnvs.length = 5 ∧ StreamSampleAligned envs (t0 + 1) K2 stepEnvs ∧
      runPicoCoreStream 2 qRst sh0 envs readys t0 (1 + K2) = (qDone, shDone) ∧
      CoreBoundaryRel 2 qDone cDone shDone ∧
      cDone.pc = 20#32 ∧ cDone.trapped = false ∧
      cDone.regs.get .a0 = bioCore2Spec y1 ∧
      shDone.fifos.get 0 = sh0.fifos.get 0 ∧
      shDone.fifos.get 1 = sh0.fifos.get 1 ∧
      shDone.fifos.get 2 = (sh0.fifos.get 2).pop.2 ∧
      shDone.fifos.get 3 = (sh0.fifos.get 3).push (bioCore2Spec y1) ∧
      shDone.eventBits = sh0.eventBits ∧
      shDone.gpio = sh0.gpio ∧
      shDone.imems = sh0.imems ∧
      shDone.extMem = sh0.extMem ∧
      shDone.filter = sh0.filter ∧
      shDone.irqCfg = sh0.irqCfg ∧
      shDone.fifoEvents = sh0.fifoEvents := by
  let qRst := PicoRv32State.ofQ (qPicoRv32.stepFn q2_init.toQ rstInp.toQ).1
  let cRst := BioCoreState.reset core2
  obtain ⟨qPost, hPost, hRelPost⟩ :=
    qPicoRv32_reset_establishes_rel_any_mr 2 q2_init core2 sh0 (envs t0) (readys t0) rstInp
      hregs2 hnqr2Dec hrst (bioProgWord_noQuantaRd 2 sh0 him2 0 (by decide))
  let c1 : BioCoreState := { cRst with pc := 4#32, regs := cRst.regs.set .x10 y1 }
  let sh1 : BioSharedState := { sh0 with fifos := sh0.fifos.set 2 (sh0.fifos.get 2).pop.2 }
  obtain ⟨k0, tRd0, tWb0, q1, hk0, hLo0, hMid0, hHi0, hpair0⟩ :=
    qPicoRv32_refines_stepCore_stream 2 qPost cRst sh0 envs readys (t0 + 1) hlive hRelPost
      (fun t => (core2_step_pc0 y1 cRst sh0 (envs t) him2 rfl rfl rfl hF2Rd hF2Head).2)
  let e0 : BioCoreEnv := { clkCount := (envs tRd0).clkCount, quantum := (envs tWb0).quantum }
  dsimp only at hpair0
  rw [(core2_step_pc0 y1 cRst sh0 e0 him2 rfl rfl rfl hF2Rd hF2Head).1] at hpair0
  rcases hpair0 with ⟨hRun0, hRel1⟩
  let c2 : BioCoreState := { c1 with pc := 8#32, regs := c1.regs.set .x11 5#32 }
  obtain ⟨k1, tRd1, tWb1, q2, hk1, hLo1, hMid1, hHi1, hpair1⟩ :=
    qPicoRv32_refines_stepCore_stream 2 q1 c1 sh1 envs readys (t0 + 1 + k0) hlive hRel1
      (fun t => (core2_step_pc4 c1 sh1 (envs t) him2 rfl rfl rfl).2)
  let e1 : BioCoreEnv := { clkCount := (envs tRd1).clkCount, quantum := (envs tWb1).quantum }
  dsimp only at hpair1
  rw [(core2_step_pc4 c1 sh1 e1 him2 rfl rfl rfl).1] at hpair1
  rcases hpair1 with ⟨hRun1, hRel2⟩
  let c3 : BioCoreState := { c2 with pc := 12#32, regs := c2.regs.set .x10 (5#32 * y1) }
  obtain ⟨k2, tRd2, tWb2, q3, hk2, hLo2, hMid2, hHi2, hpair2⟩ :=
    qPicoRv32_refines_stepCore_stream 2 q2 c2 sh1 envs readys (t0 + 1 + k0 + k1) hlive hRel2
      (fun t => (core2_step_pc8 y1 c2 sh1 (envs t) him2 rfl rfl rfl rfl rfl).2)
  let e2 : BioCoreEnv := { clkCount := (envs tRd2).clkCount, quantum := (envs tWb2).quantum }
  dsimp only at hpair2
  rw [(core2_step_pc8 y1 c2 sh1 e2 him2 rfl rfl rfl rfl rfl).1] at hpair2
  rcases hpair2 with ⟨hRun2, hRel3⟩
  let c4 : BioCoreState := { c3 with pc := 16#32, regs := c3.regs.set .x10 (bioCore2Spec y1) }
  obtain ⟨k3, tRd3, tWb3, q4, hk3, hLo3, hMid3, hHi3, hpair3⟩ :=
    qPicoRv32_refines_stepCore_stream 2 q3 c3 sh1 envs readys (t0 + 1 + k0 + k1 + k2) hlive hRel3
      (fun t => (core2_step_pc12 y1 c3 sh1 (envs t) him2 rfl rfl rfl rfl).2)
  let e3 : BioCoreEnv := { clkCount := (envs tRd3).clkCount, quantum := (envs tWb3).quantum }
  dsimp only at hpair3
  rw [(core2_step_pc12 y1 c3 sh1 e3 him2 rfl rfl rfl rfl).1] at hpair3
  rcases hpair3 with ⟨hRun3, hRel4⟩
  have hF3Wr1 : (sh1.fifos.get 3).writable = true := by
    dsimp only [sh1]; rw [Vec4.get_set_of_ne _ (by decide)]; exact hF3Wr
  let cDone : BioCoreState := { c4 with pc := 20#32 }
  let shDone : BioSharedState :=
    { sh1 with fifos := sh1.fifos.set 3 ((sh1.fifos.get 3).push (bioCore2Spec y1)) }
  obtain ⟨k4, tRd4, tWb4, qDone, hk4, hLo4, hMid4, hHi4, hpair4⟩ :=
    qPicoRv32_refines_stepCore_stream 2 q4 c4 sh1 envs readys (t0 + 1 + k0 + k1 + k2 + k3) hlive
      hRel4 (fun t => (core2_step_pc16 (bioCore2Spec y1) c4 sh1 (envs t) him2 rfl rfl rfl
        rfl hF3Wr1).2)
  let e4 : BioCoreEnv := { clkCount := (envs tRd4).clkCount, quantum := (envs tWb4).quantum }
  dsimp only at hpair4
  rw [(core2_step_pc16 (bioCore2Spec y1) c4 sh1 e4 him2 rfl rfl rfl rfl hF3Wr1).1] at hpair4
  rcases hpair4 with ⟨hRun4, hRelDone⟩
  let K2 := k0 + k1 + k2 + k3 + k4
  have hRun : runPicoCoreStream 2 qRst sh0 envs readys t0 (1 + K2) = (qDone, shDone) := by
    have hK : 1 + K2 = 1 + (k0 + (k1 + (k2 + (k3 + k4)))) := by omega
    rw [hK, runPicoCoreStream_add, runPicoCoreStream_one, hPost]; dsimp only
    rw [runPicoCoreStream_add, hRun0]; dsimp only
    rw [runPicoCoreStream_add, hRun1]; dsimp only
    rw [runPicoCoreStream_add, hRun2]; dsimp only
    rw [runPicoCoreStream_add, hRun3]; dsimp only
    exact hRun4
  refine ⟨K2, [e0, e1, e2, e3, e4], qDone, cDone, shDone, by omega, rfl, ?_, hRun, hRelDone,
    rfl, rfl, rfl, ?_, ?_, ?_, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · refine ⟨k0, tRd0, tWb0, hk0, by omega, hLo0, hMid0, hHi0, rfl,
      ⟨k1, tRd1, tWb1, hk1, by omega, hLo1, hMid1, hHi1, rfl,
      ⟨k2, tRd2, tWb2, hk2, by omega, hLo2, hMid2, hHi2, rfl,
      ⟨k3, tRd3, tWb3, hk3, by omega, hLo3, hMid3, hHi3, rfl,
      ⟨k4, tRd4, tWb4, hk4, by omega, hLo4, hMid4, hHi4, rfl, by show _ = 0; omega⟩⟩⟩⟩⟩
  · dsimp only [shDone, sh1]
    rw [Vec4.get_set_of_ne _ (by decide), Vec4.get_set_of_ne _ (by decide)]
  · dsimp only [shDone, sh1]
    rw [Vec4.get_set_of_ne _ (by decide), Vec4.get_set_of_ne _ (by decide)]
  · dsimp only [shDone, sh1]
    rw [Vec4.get_set_of_ne _ (by decide), Vec4.get_set_same]
  · dsimp only [shDone, sh1]
    rw [Vec4.get_set_same, Vec4.get_set_of_ne _ (by decide)]

/-- **Core 3 Hardware Execution (`qPicoRv32_exec_fiveCore_core3`, `<= std3`):**
From hardware reset (`resetn = 0#1`) on `1,202`-FF `qPicoRv32` with `imems[3]` matching loaded
`bioProg3Words` and FIFO 3 holding `y2`, under ANY `BusLive readys` and ANY varying `envs`
(arbitrary advancing `clkCount`!), Core 3 pops `y2` from FIFO 3, extracts hardware `core_id = 3`
from `x31[31:30]` independently of `clkCount`, computes `y3 = bioCore3Spec y2 = y2 + 3`, pushes
`y3` to FIFO 0, sets `event[0] = 1` (`DONE`), sets `gpio.out[0] = 1`, and lands at `pc = 28#32`. -/
theorem qPicoRv32_exec_fiveCore_core3 (y2 : BitVec 32)
    (q3_init : PicoRv32State) (core3 : BioCoreState) (sh0 : BioSharedState) (rstInp : PicoRv32In)
    (envs : Nat → BioCoreEnv) (readys : Nat → Bool) (t0 : Nat)
    (hlive : BusLive readys)
    (hregs3 : absBioRegs q3_init.cpuregs.regs = core3.regs)
    (hnqr3Dec : FetchNoQuantaRd q3_init.core.dec)
    (hrst : rstInp.resetn = 0#1)
    (him3 : FiveCoreProgLoaded 3 (sh0.imems.get 3))
    (hF3Rd : (sh0.fifos.get 3).readable = true)
    (hF3Head : (sh0.fifos.get 3).pop.1 = y2)
    (hF0Wr : (sh0.fifos.get 0).writable = true) :
    let qRst := PicoRv32State.ofQ (qPicoRv32.stepFn q3_init.toQ rstInp.toQ).1
    ∃ (K3 : Nat) (stepEnvs : List BioCoreEnv)
      (qDone : PicoRv32State) (cDone : BioCoreState) (shDone : BioSharedState),
      K3 ≥ 7 ∧ stepEnvs.length = 7 ∧ StreamSampleAligned envs (t0 + 1) K3 stepEnvs ∧
      runPicoCoreStream 3 qRst sh0 envs readys t0 (1 + K3) = (qDone, shDone) ∧
      CoreBoundaryRel 3 qDone cDone shDone ∧
      cDone.pc = 28#32 ∧ cDone.trapped = false ∧
      cDone.regs.get .a0 = bioCore3Spec y2 ∧
      cDone.regs.get .a1 = 3#32 ∧
      shDone.fifos.get 0 = (sh0.fifos.get 0).push (bioCore3Spec y2) ∧
      shDone.fifos.get 1 = sh0.fifos.get 1 ∧
      shDone.fifos.get 2 = sh0.fifos.get 2 ∧
      shDone.fifos.get 3 = (sh0.fifos.get 3).pop.2 ∧
      shDone.eventBits = sh0.eventBits ||| 1#24 ∧
      shDone.eventBits.getLsbD 0 = true ∧
      shDone.gpio = sh0.gpio.withOut (sh0.gpio.out ||| 1#32) ∧
      shDone.gpio.out.getLsbD 0 = true ∧
      shDone.imems = sh0.imems ∧
      shDone.extMem = sh0.extMem ∧
      shDone.filter = sh0.filter ∧
      shDone.irqCfg = sh0.irqCfg ∧
      shDone.fifoEvents = sh0.fifoEvents := by
  let qRst := PicoRv32State.ofQ (qPicoRv32.stepFn q3_init.toQ rstInp.toQ).1
  let cRst := BioCoreState.reset core3
  obtain ⟨qPost, hPost, hRelPost⟩ :=
    qPicoRv32_reset_establishes_rel_any_mr 3 q3_init core3 sh0 (envs t0) (readys t0) rstInp
      hregs3 hnqr3Dec hrst (bioProgWord_noQuantaRd 3 sh0 him3 0 (by decide))
  let c1 : BioCoreState := { cRst with pc := 4#32, regs := cRst.regs.set .x10 y2 }
  let sh1 : BioSharedState := { sh0 with fifos := sh0.fifos.set 3 (sh0.fifos.get 3).pop.2 }
  obtain ⟨k0, tRd0, tWb0, q1, hk0, hLo0, hMid0, hHi0, hpair0⟩ :=
    qPicoRv32_refines_stepCore_stream 3 qPost cRst sh0 envs readys (t0 + 1) hlive hRelPost
      (fun t => (core3_step_pc0 y2 cRst sh0 (envs t) him3 rfl rfl rfl hF3Rd hF3Head).2)
  let e0 : BioCoreEnv := { clkCount := (envs tRd0).clkCount, quantum := (envs tWb0).quantum }
  dsimp only at hpair0
  rw [(core3_step_pc0 y2 cRst sh0 e0 him3 rfl rfl rfl hF3Rd hF3Head).1] at hpair0
  rcases hpair0 with ⟨hRun0, hRel1⟩
  obtain ⟨k1, tRd1, tWb1, q2, hk1, hLo1, hMid1, hHi1, hpair1⟩ :=
    qPicoRv32_refines_stepCore_stream 3 q1 c1 sh1 envs readys (t0 + 1 + k0) hlive hRel1
      (fun t => (core3_step_pc4 c1 sh1 (envs t) him3 rfl rfl rfl).2)
  let e1 : BioCoreEnv := { clkCount := (envs tRd1).clkCount, quantum := (envs tWb1).quantum }
  dsimp only at hpair1
  rw [(core3_step_pc4 c1 sh1 e1 him3 rfl rfl rfl).1] at hpair1
  rcases hpair1 with ⟨hRun1, hRel2⟩
  let c2 : BioCoreState :=
    { c1 with pc := 8#32,
              regs := c1.regs.set .x11 ((BitVec.ofNat 2 3 ++ e1.clkCount) >>> 15) }
  have hsh15 : c2.regs.X11 >>> 15 = 3#32 := hw_core3_id_extract e1.clkCount
  let c3 : BioCoreState := { c2 with pc := 12#32, regs := c2.regs.set .x11 3#32 }
  obtain ⟨k2, tRd2, tWb2, q3, hk2, hLo2, hMid2, hHi2, hpair2⟩ :=
    qPicoRv32_refines_stepCore_stream 3 q2 c2 sh1 envs readys (t0 + 1 + k0 + k1) hlive hRel2
      (fun t => (core3_step_pc8 c2 sh1 (envs t) him3 rfl rfl rfl hsh15).2)
  let e2 : BioCoreEnv := { clkCount := (envs tRd2).clkCount, quantum := (envs tWb2).quantum }
  dsimp only at hpair2
  rw [(core3_step_pc8 c2 sh1 e2 him3 rfl rfl rfl hsh15).1] at hpair2
  rcases hpair2 with ⟨hRun2, hRel3⟩
  let c4 : BioCoreState := { c3 with pc := 16#32, regs := c3.regs.set .x10 (bioCore3Spec y2) }
  obtain ⟨k3, tRd3, tWb3, q4, hk3, hLo3, hMid3, hHi3, hpair3⟩ :=
    qPicoRv32_refines_stepCore_stream 3 q3 c3 sh1 envs readys (t0 + 1 + k0 + k1 + k2) hlive hRel3
      (fun t => (core3_step_pc12 y2 c3 sh1 (envs t) him3 rfl rfl rfl rfl rfl).2)
  let e3 : BioCoreEnv := { clkCount := (envs tRd3).clkCount, quantum := (envs tWb3).quantum }
  dsimp only at hpair3
  rw [(core3_step_pc12 y2 c3 sh1 e3 him3 rfl rfl rfl rfl rfl).1] at hpair3
  rcases hpair3 with ⟨hRun3, hRel4⟩
  have hF0Wr1 : (sh1.fifos.get 0).writable = true := by
    dsimp only [sh1]; rw [Vec4.get_set_of_ne _ (by decide)]; exact hF0Wr
  let c5 : BioCoreState := { c4 with pc := 20#32 }
  let sh2 : BioSharedState :=
    { sh1 with fifos := sh1.fifos.set 0 ((sh1.fifos.get 0).push (bioCore3Spec y2)) }
  obtain ⟨k4, tRd4, tWb4, q5, hk4, hLo4, hMid4, hHi4, hpair4⟩ :=
    qPicoRv32_refines_stepCore_stream 3 q4 c4 sh1 envs readys (t0 + 1 + k0 + k1 + k2 + k3) hlive
      hRel4 (fun t => (core3_step_pc16 (bioCore3Spec y2) c4 sh1 (envs t) him3 rfl rfl rfl
        rfl hF0Wr1).2)
  let e4 : BioCoreEnv := { clkCount := (envs tRd4).clkCount, quantum := (envs tWb4).quantum }
  dsimp only at hpair4
  rw [(core3_step_pc16 (bioCore3Spec y2) c4 sh1 e4 him3 rfl rfl rfl rfl hF0Wr1).1] at hpair4
  rcases hpair4 with ⟨hRun4, hRel5⟩
  let c6 : BioCoreState := { c5 with pc := 24#32 }
  let sh3 : BioSharedState := { sh2 with eventBits := sh2.eventBits ||| 1#24 }
  obtain ⟨k5, tRd5, tWb5, q6, hk5, hLo5, hMid5, hHi5, hpair5⟩ :=
    qPicoRv32_refines_stepCore_stream 3 q5 c5 sh2 envs readys (t0 + 1 + k0 + k1 + k2 + k3 + k4)
      hlive hRel5 (fun t => (core3_step_pc20 c5 sh2 (envs t) him3 rfl rfl rfl).2)
  let e5 : BioCoreEnv := { clkCount := (envs tRd5).clkCount, quantum := (envs tWb5).quantum }
  dsimp only at hpair5
  rw [(core3_step_pc20 c5 sh2 e5 him3 rfl rfl rfl).1] at hpair5
  rcases hpair5 with ⟨hRun5, hRel6⟩
  let cDone : BioCoreState := { c6 with pc := 28#32 }
  let shDone : BioSharedState :=
    { sh3 with gpio := sh3.gpio.withOut (sh3.gpio.out ||| 1#32) }
  obtain ⟨k6, tRd6, tWb6, qDone, hk6, hLo6, hMid6, hHi6, hpair6⟩ :=
    qPicoRv32_refines_stepCore_stream 3 q6 c6 sh3 envs readys
      (t0 + 1 + k0 + k1 + k2 + k3 + k4 + k5) hlive hRel6
      (fun t => (core3_step_pc24 c6 sh3 (envs t) him3 rfl rfl rfl rfl).2)
  let e6 : BioCoreEnv := { clkCount := (envs tRd6).clkCount, quantum := (envs tWb6).quantum }
  dsimp only at hpair6
  rw [(core3_step_pc24 c6 sh3 e6 him3 rfl rfl rfl rfl).1] at hpair6
  rcases hpair6 with ⟨hRun6, hRelDone⟩
  let K3 := k0 + k1 + k2 + k3 + k4 + k5 + k6
  have hRun : runPicoCoreStream 3 qRst sh0 envs readys t0 (1 + K3) = (qDone, shDone) := by
    have hK : 1 + K3 = 1 + (k0 + (k1 + (k2 + (k3 + (k4 + (k5 + k6)))))) := by omega
    rw [hK, runPicoCoreStream_add, runPicoCoreStream_one, hPost]; dsimp only
    rw [runPicoCoreStream_add, hRun0]; dsimp only
    rw [runPicoCoreStream_add, hRun1]; dsimp only
    rw [runPicoCoreStream_add, hRun2]; dsimp only
    rw [runPicoCoreStream_add, hRun3]; dsimp only
    rw [runPicoCoreStream_add, hRun4]; dsimp only
    rw [runPicoCoreStream_add, hRun5]; dsimp only
    exact hRun6
  refine ⟨K3, [e0, e1, e2, e3, e4, e5, e6], qDone, cDone, shDone, by omega, rfl, ?_, hRun,
    hRelDone, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, rfl,
    ev24_or_bit sh0.eventBits 0 1#24 (by decide), rfl, gpio_withOut_out_bit0 sh0.gpio,
    rfl, rfl, rfl, rfl, rfl⟩
  · refine ⟨k0, tRd0, tWb0, hk0, by omega, hLo0, hMid0, hHi0, rfl,
      ⟨k1, tRd1, tWb1, hk1, by omega, hLo1, hMid1, hHi1, rfl,
      ⟨k2, tRd2, tWb2, hk2, by omega, hLo2, hMid2, hHi2, rfl,
      ⟨k3, tRd3, tWb3, hk3, by omega, hLo3, hMid3, hHi3, rfl,
      ⟨k4, tRd4, tWb4, hk4, by omega, hLo4, hMid4, hHi4, rfl,
      ⟨k5, tRd5, tWb5, hk5, by omega, hLo5, hMid5, hHi5, rfl,
      ⟨k6, tRd6, tWb6, hk6, by omega, hLo6, hMid6, hHi6, rfl, by show _ = 0; omega⟩⟩⟩⟩⟩⟩⟩
  · dsimp only [shDone, sh3, sh2, sh1]
    rw [Vec4.get_set_same, Vec4.get_set_of_ne _ (by decide)]
  · dsimp only [shDone, sh3, sh2, sh1]
    rw [Vec4.get_set_of_ne _ (by decide), Vec4.get_set_of_ne _ (by decide)]
  · dsimp only [shDone, sh3, sh2, sh1]
    rw [Vec4.get_set_of_ne _ (by decide), Vec4.get_set_of_ne _ (by decide)]
  · dsimp only [shDone, sh3, sh2, sh1]
    rw [Vec4.get_set_of_ne _ (by decide), Vec4.get_set_same]

/-! ## 4. End-to-End Composed `11,849`-FF Load + 4× `qPicoRv32` & 4× `CoreSlice` Pipelines -/

/-- **End-to-End Hardware IMEM Load + All 4 Real `1,202`-FF `qPicoRv32` Cores Pipeline
(`fiveCore_hw_imemLoad_and_all4_qPicoRv32_pipeline`, `<= std3`):**
Chains Part 1 (`100`-cycle `11,849`-FF `runBioBdmaClosedLoop` loading all `25` instruction words
into `BioRams4` from ANY arbitrary power-on `initRams : BioRams4`) directly into Part 2 (all 4 real
`1,202`-FF `qPicoRv32` hardware cores executing from reset over `imemsOfBioRams4 st100.rams`
under ANY `BusLive readys0..3` and ANY varying `envs0..3` for ANY symbolic `x : BitVec 32`),
carrying `CoreBoundaryRel` on all 4 cores onto `shFinal` and proving:
- `shReady.eventBits.getLsbD 1 = true` (`READY` asserted before host pushes `x`),
- `shFinal.eventBits.getLsbD 1 = true` (`READY`), `shFinal.eventBits.getLsbD 0 = true` (`DONE`),
- `shFinal.gpio.out.getLsbD 0 = true` (`gpio.out[0] = 1`), and
- `(shFinal.fifos.get 0).pop.1 = fiveCoreSpec x` (`entries = [fiveCoreSpec x]`)! -/
theorem fiveCore_hw_imemLoad_and_all4_qPicoRv32_pipeline
    (initRams : BioRams4) (x : BitVec 32)
    (q0 q1 q2 q3 : PicoRv32State) (c0 c1 c2 c3 : BioCoreState) (rstInp : PicoRv32In)
    (envs0 envs1 envs2 envs3 : Nat → BioCoreEnv)
    (readys0 readys1 readys2 readys3 : Nat → Bool)
    (t0 t1 t2 t3 : Nat)
    (hlive0 : BusLive readys0) (hlive1 : BusLive readys1)
    (hlive2 : BusLive readys2) (hlive3 : BusLive readys3)
    (hregs0 : absBioRegs q0.cpuregs.regs = c0.regs)
    (hregs1 : absBioRegs q1.cpuregs.regs = c1.regs)
    (hregs2 : absBioRegs q2.cpuregs.regs = c2.regs)
    (hregs3 : absBioRegs q3.cpuregs.regs = c3.regs)
    (hnqr0 : FetchNoQuantaRd q0.core.dec) (hnqr1 : FetchNoQuantaRd q1.core.dec)
    (hnqr2 : FetchNoQuantaRd q2.core.dec) (hnqr3 : FetchNoQuantaRd q3.core.dec)
    (hrst : rstInp.resetn = 0#1) :
    let st100 := runBioBdmaClosedLoop (fiveCoreInitBioFullState initRams) fiveCoreImemLoadTrace 100
    let sh0 : BioSharedState := { ({} : BioSharedState) with imems := imemsOfBioRams4 st100.rams }
    let shReady : BioSharedState := { sh0 with eventBits := sh0.eventBits ||| 2#24 }
    let shSeed : BioSharedState :=
      { shReady with fifos := shReady.fifos.set 0 ((shReady.fifos.get 0).push x) }
    let q0Rst := PicoRv32State.ofQ (qPicoRv32.stepFn q0.toQ rstInp.toQ).1
    let q1Rst := PicoRv32State.ofQ (qPicoRv32.stepFn q1.toQ rstInp.toQ).1
    let q2Rst := PicoRv32State.ofQ (qPicoRv32.stepFn q2.toQ rstInp.toQ).1
    let q3Rst := PicoRv32State.ofQ (qPicoRv32.stepFn q3.toQ rstInp.toQ).1
    -- Part 1: all 25 words loaded across all 4 `bioram1kx32` macros
    (∀ (c : CoreId) (i : Nat) (hi : i < (bioProgWords c).length),
      (st100.rams c).mem (BitVec.ofNat 10 i) = (bioProgWords c)[i]) ∧
    -- Part 2: all 4 real `1,202`-FF `qPicoRv32` cores execute cooperatively from reset
    ∃ (K0a K0b K1 K2 K3 : Nat)
      (q0Ready q0Done q1Done q2Done q3Done : PicoRv32State)
      (c0Done c1Done c2Done c3Done : BioCoreState)
      (sh1 sh2 sh3 shFinal : BioSharedState),
      K0a ≥ 1 ∧ K0b ≥ 5 ∧ K1 ≥ 3 ∧ K2 ≥ 5 ∧ K3 ≥ 7 ∧
      runPicoCoreStream 0 q0Rst sh0 envs0 readys0 t0 (1 + K0a) = (q0Ready, shReady) ∧
      shReady.eventBits.getLsbD 1 = true ∧
      runPicoCoreStream 0 q0Ready shSeed envs0 readys0 (t0 + 1 + K0a) K0b = (q0Done, sh1) ∧
      runPicoCoreStream 1 q1Rst sh1 envs1 readys1 t1 (1 + K1) = (q1Done, sh2) ∧
      runPicoCoreStream 2 q2Rst sh2 envs2 readys2 t2 (1 + K2) = (q2Done, sh3) ∧
      runPicoCoreStream 3 q3Rst sh3 envs3 readys3 t3 (1 + K3) = (q3Done, shFinal) ∧
      CoreBoundaryRel 0 q0Done c0Done shFinal ∧
      CoreBoundaryRel 1 q1Done c1Done shFinal ∧
      CoreBoundaryRel 2 q2Done c2Done shFinal ∧
      CoreBoundaryRel 3 q3Done c3Done shFinal ∧
      shFinal.eventBits.getLsbD 1 = true ∧
      shFinal.eventBits.getLsbD 0 = true ∧
      shFinal.gpio.out.getLsbD 0 = true ∧
      (shFinal.fifos.get 0).entries = [fiveCoreSpec x] ∧
      (shFinal.fifos.get 0).pop.1 = fiveCoreSpec x := by
  have hLoad := qBioBdma_closedLoop_loads_all_4_fiveCore_programs initRams
  have hHim : ∀ c : CoreId, FiveCoreProgLoaded c ((imemsOfBioRams4
      (runBioBdmaClosedLoop (fiveCoreInitBioFullState initRams) fiveCoreImemLoadTrace 100).rams).get
        c) := fun c => fiveCoreProgLoaded_of_st100 initRams c
  refine ⟨hLoad.2, ?_⟩
  let st100 := runBioBdmaClosedLoop (fiveCoreInitBioFullState initRams) fiveCoreImemLoadTrace 100
  let sh0 : BioSharedState := { ({} : BioSharedState) with imems := imemsOfBioRams4 st100.rams }
  have him0 : FiveCoreProgLoaded 0 (sh0.imems.get 0) := hHim 0
  have him1 : FiveCoreProgLoaded 1 (sh0.imems.get 1) := hHim 1
  have him2 : FiveCoreProgLoaded 2 (sh0.imems.get 2) := hHim 2
  have him3 : FiveCoreProgLoaded 3 (sh0.imems.get 3) := hHim 3
  -- Core 0: READY + host seed push + `bioCore0Spec x`
  obtain ⟨K0a, K0b, _, _, q0Ready, q0Done, _, c0Done, sh1, hK0a, _, _, hRun0a, _, _, hRdy1,
    hK0b, _, _, hRun0b, hRel0_1, _, _, _, hSh1F0, hSh1F1, hSh1F2, hSh1F3, hSh1Ev, hSh1Gp,
    hSh1Im, hSh1Ex, hSh1Fl, _, _⟩ :=
    qPicoRv32_exec_fiveCore_core0 x q0 c0 sh0 rstInp envs0 readys0 t0 hlive0 hregs0 hnqr0 hrst
      him0 rfl rfl
  -- Core 1: `bioCore1Spec (bioCore0Spec x)`
  have hSh1F1Ent : (sh1.fifos.get 1).entries = [bioCore0Spec x] := by rw [hSh1F1]; rfl
  have hSh1F1Rd : (sh1.fifos.get 1).readable = true := by
    unfold BioFifo.readable; rw [hSh1F1Ent]; rfl
  have hSh1F1Hd : (sh1.fifos.get 1).pop.1 = bioCore0Spec x := by
    unfold BioFifo.pop; rw [hSh1F1Ent]
  have hSh1F2Wr : (sh1.fifos.get 2).writable = true := by rw [hSh1F2]; rfl
  obtain ⟨K1, _, q1Done, c1Done, sh2, hK1, _, _, hRun1, hRel1_2, _, _, _, hSh2F0, _, hSh2F2,
    hSh2F3, hSh2Ev, hSh2Gp, hSh2Im, hSh2Ex, hSh2Fl, _, _⟩ :=
    qPicoRv32_exec_fiveCore_core1 (bioCore0Spec x) q1 c1 sh1 rstInp envs1 readys1 t1 hlive1 hregs1
      hnqr1 hrst (by rw [hSh1Im]; exact him1) hSh1F1Rd hSh1F1Hd hSh1F2Wr
  -- Core 2: `bioCore2Spec (bioCore1Spec (bioCore0Spec x))`
  let y1 := bioCore1Spec (bioCore0Spec x)
  have hSh2F2Ent : (sh2.fifos.get 2).entries = [y1] := by rw [hSh2F2, hSh1F2]; rfl
  have hSh2F2Rd : (sh2.fifos.get 2).readable = true := by
    unfold BioFifo.readable; rw [hSh2F2Ent]; rfl
  have hSh2F2Hd : (sh2.fifos.get 2).pop.1 = y1 := by unfold BioFifo.pop; rw [hSh2F2Ent]
  have hSh2F3Wr : (sh2.fifos.get 3).writable = true := by rw [hSh2F3, hSh1F3]; rfl
  obtain ⟨K2, _, q2Done, c2Done, sh3, hK2, _, _, hRun2, hRel2_3, _, _, _, hSh3F0, _, _, hSh3F3,
    hSh3Ev, hSh3Gp, hSh3Im, hSh3Ex, hSh3Fl, _, _⟩ :=
    qPicoRv32_exec_fiveCore_core2 y1 q2 c2 sh2 rstInp envs2 readys2 t2 hlive2 hregs2 hnqr2 hrst
      (by rw [hSh2Im, hSh1Im]; exact him2) hSh2F2Rd hSh2F2Hd hSh2F3Wr
  -- Core 3: `fiveCoreSpec x` + `DONE` + `gpio.out[0] = 1`
  let y2 := bioCore2Spec y1
  have hSh3F3Ent : (sh3.fifos.get 3).entries = [y2] := by rw [hSh3F3, hSh2F3, hSh1F3]; rfl
  have hSh3F3Rd : (sh3.fifos.get 3).readable = true := by
    unfold BioFifo.readable; rw [hSh3F3Ent]; rfl
  have hSh3F3Hd : (sh3.fifos.get 3).pop.1 = y2 := by unfold BioFifo.pop; rw [hSh3F3Ent]
  have hSh3F0Empty : (sh3.fifos.get 0).entries = [] := by rw [hSh3F0, hSh2F0, hSh1F0]
  have hSh3F0Wr : (sh3.fifos.get 0).writable = true := by
    unfold BioFifo.writable; rw [hSh3F0Empty]; decide
  obtain ⟨K3, _, q3Done, c3Done, shFinal, hK3, _, _, hRun3, hRel3_F, _, _, _, _, hShFF0, _, _, _,
    hShFEv, hShFEv0, _, hShFGp0, hShFIm, hShFEx, hShFFl, _, _⟩ :=
    qPicoRv32_exec_fiveCore_core3 y2 q3 c3 sh3 rstInp envs3 readys3 t3 hlive3 hregs3 hnqr3 hrst
      (by rw [hSh3Im, hSh2Im, hSh1Im]; exact him3) hSh3F3Rd hSh3F3Hd hSh3F0Wr
  -- Frame `CoreBoundaryRel` for Cores 0, 1, 2 onto `shFinal`
  have hRel0_F : CoreBoundaryRel 0 q0Done c0Done shFinal :=
    coreBoundaryRel_frame_imem 0 q0Done c0Done sh1 shFinal
      (hw_readWord32_eq_of_mem_eq 0 sh1 shFinal
        (hShFIm.trans (hSh3Im.trans hSh2Im))
        (hShFFl.trans (hSh3Fl.trans hSh2Fl))
        (hShFEx.trans (hSh3Ex.trans hSh2Ex))) hRel0_1
  have hRel1_F : CoreBoundaryRel 1 q1Done c1Done shFinal :=
    coreBoundaryRel_frame_imem 1 q1Done c1Done sh2 shFinal
      (hw_readWord32_eq_of_mem_eq 1 sh2 shFinal
        (hShFIm.trans hSh3Im) (hShFFl.trans hSh3Fl) (hShFEx.trans hSh3Ex)) hRel1_2
  have hRel2_F : CoreBoundaryRel 2 q2Done c2Done shFinal :=
    coreBoundaryRel_frame_imem 2 q2Done c2Done sh3 shFinal
      (hw_readWord32_eq_of_mem_eq 2 sh3 shFinal hShFIm hShFFl hShFEx) hRel2_3
  have hEv1 : shFinal.eventBits.getLsbD 1 = true := by
    rw [hShFEv, hSh3Ev, hSh2Ev, hSh1Ev]
    simp only [BitVec.getLsbD_or, show (2#24 : BitVec 24).getLsbD 1 = true from by decide,
      Bool.or_true, Bool.true_or]
  have hF0Ent : (shFinal.fifos.get 0).entries = [fiveCoreSpec x] := by
    rw [hShFF0]; unfold BioFifo.push; rw [hSh3F0Wr]; simp [hSh3F0Empty, fiveCoreSpec, y2, y1]
  have hF0Pop : (shFinal.fifos.get 0).pop.1 = fiveCoreSpec x := by
    unfold BioFifo.pop; rw [hF0Ent]
  exact ⟨K0a, K0b, K1, K2, K3, q0Ready, q0Done, q1Done, q2Done, q3Done,
    c0Done, c1Done, c2Done, c3Done, sh1, sh2, sh3, shFinal,
    hK0a, hK0b, hK1, hK2, hK3, hRun0a, hRdy1, hRun0b, hRun1, hRun2, hRun3,
    hRel0_F, hRel1_F, hRel2_F, hRel3_F, hEv1, hShFEv0, hShFGp0, hF0Ent, hF0Pop⟩

-- ### CoreSlice (`1,426`-FF `stepCoreSliceFn ⊗ bioram1kx32Step`) 4-Core Pipeline Lift

private theorem coreSlice_lift_run {cid : CoreId} {s0 : CoreSliceLocalState}
    {sh0 sh' : BioSharedState} {pins : Nat → CoreSliceHostPins} {t0 K : Nat}
    {q' : PicoRv32State} {c' : BioCoreState}
    (hRun : runPicoCoreStream cid s0.coreSt sh0
      (sliceEnvsStream cid s0 sh0 pins t0)
      (sliceEffectiveReadysStream cid s0 sh0 pins t0) t0 K = (q', sh'))
    (hRel : CoreBoundaryRel cid q' c' sh')
    (hLoc : ∀ j < K,
      let (sj, shj) := runCoreSliceClosedLoop cid s0 sh0 pins t0 j
      CoreSliceLocalOrIdleOk cid sj shj) :
    let (sK, shK) := runCoreSliceClosedLoop cid s0 sh0 pins t0 K
    sK.coreSt = q' ∧ shK = sh' ∧ CoreBoundaryRel cid sK.coreSt c' sh' := by
  have hS := coreSlice_imem_refines_stepPicoCore_orIdle cid s0 sh0 pins t0 K hLoc
  dsimp only at hS ⊢; rw [hRun] at hS
  have hEq : (runCoreSliceClosedLoop cid s0 sh0 pins t0 K).1.coreSt = q' :=
    hS.2.2 (coreBoundaryRel_cpuState_ne_ldmem hRel)
  exact ⟨hEq, hS.2.1, by rw [hEq]; exact hRel⟩


private theorem core0_phase0a_sh_const (q0 : PicoRv32State) (c0 : BioCoreState)
    (sh0 : BioSharedState) (rstInp : PicoRv32In) (envs : Nat → BioCoreEnv) (readys : Nat → Bool)
    (t0 : Nat) (hlive : BusLive readys) (hregs0 : absBioRegs q0.cpuregs.regs = c0.regs)
    (hnqr0 : FetchNoQuantaRd q0.core.dec) (hrst : rstInp.resetn = 0#1)
    (him0 : FiveCoreProgLoaded 0 (sh0.imems.get 0)) :
    let qRst := PicoRv32State.ofQ (qPicoRv32.stepFn q0.toQ rstInp.toQ).1
    let c0Rst := BioCoreState.reset c0
    let c0Ready : BioCoreState := { c0Rst with pc := 4#32 }
    let shReady : BioSharedState := { sh0 with eventBits := sh0.eventBits ||| 2#24 }
    ∃ (K0a : Nat) (q0Ready : PicoRv32State),
      K0a ≥ 1 ∧
      runPicoCoreStream 0 qRst sh0 envs readys t0 (1 + K0a) = (q0Ready, shReady) ∧
      (∀ j < 1 + K0a, (runPicoCoreStream 0 qRst sh0 envs readys t0 j).2 = sh0) ∧
      CoreBoundaryRel 0 q0Ready c0Ready shReady := by
  let qRst := PicoRv32State.ofQ (qPicoRv32.stepFn q0.toQ rstInp.toQ).1
  let c0Rst := BioCoreState.reset c0
  let c0Ready : BioCoreState := { c0Rst with pc := 4#32 }
  let shReady : BioSharedState := { sh0 with eventBits := sh0.eventBits ||| 2#24 }
  obtain ⟨qPost, hPost, hRelPost⟩ :=
    qPicoRv32_reset_establishes_rel_any_mr 0 q0 c0 sh0 (envs t0) (readys t0) rstInp
      hregs0 hnqr0 hrst (bioProgWord_noQuantaRd 0 sh0 him0 0 (by decide))
  have hpc0 : (c0Rst.pc &&& ~~~1#32 : BitVec 32) = 0#32 := by
    change (0#32 &&& ~~~1#32 : BitVec 32) = 0#32; decide
  have hw0 : picoLatchedWord 0 sh0 (c0Rst.pc &&& ~~~1#32) = bioProg0Words[0]'(by decide) := by
    rw [hpc0]
    unfold picoLatchedWord bioFetchWord32 bioFetchHalf bioReadHalf bioReadWord32 routeAddr
    dsimp only
    rw [show ((0#32 &&& ~~~3#32).extractLsb' 28 4 == 0#4) = true by decide,
        show ((0#32 &&& ~~~3#32).extractLsb' 2 10) = 0#10 by decide,
        show (0#32 : BitVec 32).getLsbD 1 = false by decide,
        show (((0#32 + 2#32) &&& ~~~3#32).extractLsb' 28 4 == 0#4) = true by decide,
        show (((0#32 + 2#32) &&& ~~~3#32).extractLsb' 2 10) = 0#10 by decide,
        show (0#32 + 2#32 : BitVec 32).getLsbD 1 = true by decide]
    simp only [↓reduceIte, him0 0 (by decide)]; decide
  have hdec0 : bioDecode (bioFetchHalf 0 sh0 (c0Rst.pc &&& ~~~1#32))
      (bioFetchWord32 0 sh0 (c0Rst.pc &&& ~~~1#32)) =
      some ⟨⟨.ADDI .x28 .x0 (.int64 2)⟩, 4, .x0, .x2, true, false, some .x28⟩ := by
    rw [← bioDecode_picoLatchedWord, hw0]; rfl
  have hFromClean : ∀ (k0 : Nat) (qA : PicoRv32State),
      runPicoCoreStream 0 qPost sh0 envs readys (t0 + 1) k0 = (qA, sh0) →
      (∀ j ≤ k0, (runPicoCoreStream 0 qPost sh0 envs readys (t0 + 1) j).2 = sh0) →
      CleanBoundary 0 qA c0Rst sh0 →
      (qA.core.exec.cpu_state = cpuStateLdRs1 ∨
        (qA.core.exec.cpu_state = cpuStateFetch ∧
          (qA.core.exec.latched_store = 1#1 ∨ qA.core.exec.latched_branch = 1#1))) →
      ∃ (K0a : Nat) (q0Ready : PicoRv32State),
        K0a ≥ 1 ∧
        runPicoCoreStream 0 qRst sh0 envs readys t0 (1 + K0a) = (q0Ready, shReady) ∧
        (∀ j < 1 + K0a, (runPicoCoreStream 0 qRst sh0 envs readys t0 j).2 = sh0) ∧
        CoreBoundaryRel 0 q0Ready c0Ready shReady := by
    intro k0 qA hrunA hshA hcbA hnotW
    cases hcbA with
    | fetchWait _ hcs hst hbr _ _ _ =>
      rcases hnotW with h | ⟨_, h | h⟩
      · rw [hcs] at h; exact absurd h (by decide)
      · rw [hst] at h; exact absurd h (by decide)
      · rw [hbr] at h; exact absurd h (by decide)
    | readyJal _ _ _ _ hdecJ hopJ _ => rw [hdec0] at hdecJ; cases hdecJ; cases hopJ
    | stalledPureWb hrm hcs hnqr hdecS _ _ hrdEq hdp _ hwb =>
      rw [hdec0] at hdecS; cases hdecS
      have hrd : _ = Reg.x28 := (Option.some.inj hrdEq).symm
      subst hrd
      have hdp0 := hdp sh0 (envs (t0 + 1 + k0))
      rw [hpc0] at hdp0
      have hEval : execBioDatapath 0 sh0
          (buildKrakenEvalRegs 0 c0Rst sh0 (envs (t0 + 1 + k0))
            ⟨⟨.ADDI .x28 .x0 (.int64 2)⟩, 4, .x0, .x2, true, false, some .x28⟩)
          0#32 ⟨⟨.ADDI .x28 .x0 (.int64 2)⟩, 4, .x0, .x2, true, false, some .x28⟩ =
          some (4#32, some 2#32, sh0) := by
        unfold execBioDatapath execBioDatapathOp buildKrakenEvalRegs readBioReg
        dsimp only [Operation.interp, MachineData.setReg, evalBioEffects, ConstExpr.interp!,
          opArchRd, bioDestReg]
        simp only [show ¬(Reg.x0.toNat ≥ 16) by decide, show ¬(Reg.x2.toNat ≥ 16) by decide,
          Bool.false_eq_true, ↓reduceIte,
          Option.map_some, show isFenceOp (.ADDI .x28 .x0 (.int64 2)) = false from rfl,
          RegFile.get_set_same _ (by decide : Reg.x28 ≠ Reg.x0) _,
          BioRegs.toRegFile_get_lt16 _ (by decide : Reg.x0.toNat < 16), BioRegs.get_x0,
          BitVec.zero_add]
        rfl
      rw [hEval] at hdp0; simp only [Option.some.injEq, Prod.mk.injEq] at hdp0
      rcases hdp0 with ⟨hnpcE, hwE, _⟩; subst hnpcE; subst hwE
      obtain ⟨qReady, hstDone, hcbDone⟩ :=
        fetchWb_commit_any_mr 0 qA c0Rst sh0 (envs (t0 + 1 + k0)) (readys (t0 + 1 + k0))
          .x28 2#32 4#32 hrm hcs hnqr hwb
          (fun _ => bioProgWord_noQuantaRd 0 sh0 him0 1 (by decide)) rfl
      have h24 : (2#32 : BitVec 32).extractLsb' 0 24 = 2#24 := rfl
      rw [h24] at hstDone hcbDone
      refine ⟨k0 + 1, qReady, by omega, ?_, ?_, .clean rfl rfl hcbDone⟩
      · rw [runPicoCoreStream_add, runPicoCoreStream_one, hPost]; dsimp only
        rw [runPicoCoreStream_add, hrunA]; dsimp only; rw [runPicoCoreStream_one]; exact hstDone
      · intro j hj
        cases j with
        | zero => rfl
        | succ j' =>
          rw [Nat.add_comm j' 1, runPicoCoreStream_add, runPicoCoreStream_one, hPost]
          exact hshA j' (by omega)
    | readyLdRs1 hrm hcs hst _ hbr hpc hnpc hrd hcm hnoj hs2 _ hmst hmval hpr hri hmrd hmwr hsec
        hlmv hdt hphw =>
      have hnotTrap : instrTrapEval (picoDecodeAll (picoLatchedWord 0 sh0 (c0Rst.pc &&& ~~~1#32))) =
          0#1 := by rw [hw0]; decide
      have hnotJalr :
          (picoDecodeAll (picoLatchedWord 0 sh0 (c0Rst.pc &&& ~~~1#32))).flow.instr_jalr = 0#1 := by
        rw [hw0]; decide
      have hnotLd :
          (picoDecodeAll (picoLatchedWord 0 sh0 (c0Rst.pc &&& ~~~1#32))).cls.is_lb_lh_lw_lbu_lhu =
          0#1 := by rw [hw0]; decide
      have hnotSt : (picoDecodeAll (picoLatchedWord 0 sh0 (c0Rst.pc &&& ~~~1#32))).cls.is_sb_sh_sw =
          0#1 := by rw [hw0]; decide
      obtain ⟨qEx, hstEx, hrmEx, hcsEx, hbrEx, _, _, hnpcEx, hrdEx, hop1Ex, hop2Ex, hdecEx, hdtEx,
          hnqrEx, hpaEx, _⟩ :=
        ldRs1_step_to_exec_prefetch 0 qA c0Rst sh0 (envs (t0 + 1 + k0)) hrm hcs hst hbr hpc hnpc
          hrd hnoj hs2 hmst hmval hpr hri hmrd hmwr hsec hlmv hdt hphw hdec0 rfl rfl
          hnotTrap hnotJalr hnotLd hnotSt
      have hstEx' : stepPicoCore 0 qA sh0 (envs (t0 + 1 + k0)) (readys (t0 + 1 + k0)) =
          (qEx, sh0) := by
        rw [stepPicoCore_memReady_irrel 0 qA sh0 _ _ hmval]
        simpa [bioFifoRdMask, popMaskedFifos_zero] using hstEx
      have hpaEx' : PrefetchActive 0 sh0 4#32 qEx.core.mem := by
        rw [hpc0] at hpaEx
        simpa [bioFifoRdMask, popMaskedFifos_zero] using hpaEx
      have hnpcEx' : qEx.core.exec.reg_next_pc_hi = (4#32 : BitVec 32).extractLsb' 1 31 := by
        rw [hpc0] at hnpcEx; exact hnpcEx
      have hrdEx' : qEx.core.exec.latched_rd = Reg.x28.toBitVec5 := by
        rw [hrdEx, hw0]; decide
      have hnotBrEx : qEx.core.dec.cls.is_beq_bne_blt_bge_bltu_bgeu = 0#1 := by
        rw [hdecEx.2.2.2.2.2.2.2.2.2.2, hw0]; decide
      have hnotJalrEx : qEx.core.dec.flow.instr_jalr = 0#1 := by
        rw [hdecEx.2.2.2.2.2.2.1, hw0]; decide
      obtain ⟨qWb, hstWb, hrmWb, hcsWb, _, hnqrWb, hwbWb⟩ :=
        exec_alu_step_to_fetchWb_any_mr 0 qEx c0Rst sh0 (envs (t0 + 1 + k0 + 1))
          (readys (t0 + 1 + k0 + 1)) 4#32 .x28 (by decide) hrmEx hcsEx hbrEx hnpcEx' hrdEx'
          hnotBrEx hnotJalrEx hdtEx hnqrEx hpaEx' (bioProgWord_noQuantaRd 0 sh0 him0 1 (by decide))
      have haluVal :
          (picoAluEval qEx.core.dec qEx.core.exec.reg_op1 qEx.core.exec.reg_op2).alu_out =
            2#32 := by
        rw [picoAluEval_of_decAll hdecEx, hw0, hop1Ex, hop2Ex]
        dsimp only [buildKrakenEvalRegs, readBioReg]
        rw [hw0]
        have hc1 :
            ((picoDecodeAll (bioProg0Words[0]'(by decide))).cls.is_lui_auipc_jal != 0#1) =
              false := by decide
        have hc2 :
            ((picoDecodeAll
              (bioProg0Words[0]'(by decide))).cls.is_jalr_addi_slti_sltiu_xori_ori_andi != 0#1) =
              true := by decide
        have hc3 :
            ((picoDecodeAll (bioProg0Words[0]'(by decide))).cls.is_slli_srli_srai != 0#1) =
              false := by decide
        simp only [show ¬(Reg.x0.toNat ≥ 16) by decide, show ¬(Reg.x2.toNat ≥ 16) by decide,
          hc1, hc2, hc3, Bool.not_false, Bool.true_or, Bool.and_true, Bool.and_false,
          Bool.not_true, Bool.false_eq_true, ↓reduceIte,
          BioRegs.toRegFile_get_lt16 _ (by decide : Reg.x0.toNat < 16), BioRegs.get_x0]
        decide
      rw [haluVal] at hwbWb
      obtain ⟨qReady, hstDone, hcbDone⟩ :=
        fetchWb_commit_any_mr 0 qWb c0Rst sh0 (envs (t0 + 1 + k0 + 2)) (readys (t0 + 1 + k0 + 2))
          .x28 2#32 4#32 hrmWb hcsWb hnqrWb hwbWb
          (fun _ => bioProgWord_noQuantaRd 0 sh0 him0 1 (by decide)) rfl
      have h24 : (2#32 : BitVec 32).extractLsb' 0 24 = 2#24 := rfl
      rw [h24] at hstDone hcbDone
      refine ⟨k0 + 3, qReady, by omega, ?_, ?_, .clean rfl rfl hcbDone⟩
      · have hK : 1 + (k0 + 3) = 1 + (k0 + (1 + (1 + 1))) := by omega
        rw [hK, runPicoCoreStream_add, runPicoCoreStream_one, hPost]; dsimp only
        rw [runPicoCoreStream_add, hrunA]; dsimp only
        rw [runPicoCoreStream_add, runPicoCoreStream_one, hstEx']; dsimp only
        rw [runPicoCoreStream_add, runPicoCoreStream_one, hstWb]; dsimp only
        rw [runPicoCoreStream_one]; exact hstDone
      · intro j hj
        cases j with
        | zero => rfl
        | succ j' =>
          rw [Nat.add_comm j' 1, runPicoCoreStream_add, runPicoCoreStream_one, hPost]; dsimp only
          by_cases h1 : j' ≤ k0
          · exact hshA j' h1
          · by_cases h2 : j' = k0 + 1
            · subst h2; rw [runPicoCoreStream_add, hrunA]; dsimp only
              rw [runPicoCoreStream_one, hstEx']
            · have h3 : j' = k0 + (1 + 1) := by omega
              subst h3; rw [runPicoCoreStream_add, hrunA]; dsimp only
              rw [runPicoCoreStream_add, runPicoCoreStream_one, hstEx']; dsimp only
              rw [runPicoCoreStream_one, hstWb]
  rcases hRelPost with ⟨_, _, hcb⟩ | ⟨_, hp, _, _, _, _⟩ | ⟨ht, _, _, _, _, _, _, _, _, _⟩
  · cases hcb with
    | fetchWait hrm hcs hst hbr hnpc hfmi hnqr =>
      have hnqr0' : NoQuantaRdAt 0 sh0 (c0Rst.pc &&& ~~~1#32) := by
        rw [hpc0]; exact bioProgWord_noQuantaRd 0 sh0 him0 0 (by decide)
      obtain ⟨kF, qLd, _, hrunF, hshF, hcbF, hstF⟩ :=
        fetchWait_to_ready_sh_const 0 qPost c0Rst sh0 envs readys (t0 + 1) hlive hrm hcs hst
          hbr hnpc hfmi hnqr hnqr0'
      refine hFromClean kF qLd hrunF hshF hcbF ?_
      rcases hstF with h1 | ⟨h1, h2⟩
      · exact Or.inl h1
      · exact Or.inr ⟨h1, Or.inr h2⟩
    | readyLdRs1 hrm hcs hst hsa hbr hpc hnpc hrd hcm hnoj hs2 hpcpi hmst hmval hpr hri hmrd
        hmwr hsec hlmv hdt hphw =>
      exact hFromClean 0 qPost rfl (fun j hj => by rcases Nat.le_zero.mp hj with rfl; rfl)
        (.readyLdRs1 hrm hcs hst hsa hbr hpc hnpc hrd hcm hnoj hs2 hpcpi hmst hmval hpr hri hmrd
          hmwr hsec hlmv hdt hphw) (Or.inl hcs)
    | readyJal _ _ _ _ hdecJ hopJ _ => rw [hdec0] at hdecJ; cases hdecJ; cases hopJ
    | stalledPureWb hrm hcs hnqr hdecS hrefS hpureS hrdEq hdp hnpc hwb =>
      refine hFromClean 0 qPost rfl (fun j hj => by rcases Nat.le_zero.mp hj with rfl; rfl)
        (.stalledPureWb hrm hcs hnqr hdecS hrefS hpureS hrdEq hdp hnpc hwb) (Or.inr ⟨hcs, ?_⟩)
      cases hwb with
      | normal hst _ _ _ _ _ _ | jalr hst _ _ _ _ _ _ _ _ _ _ _ _ _ _ => exact Or.inl hst
      | jal _ hbr _ _ _ _ _ _ _ _ _ _ _ _ _ => exact Or.inr hbr
  · cases hp
  · cases ht

private theorem bioSharedState_eq_of_fields {a b : BioSharedState}
    (hf0 : a.fifos.get 0 = b.fifos.get 0) (hf1 : a.fifos.get 1 = b.fifos.get 1)
    (hf2 : a.fifos.get 2 = b.fifos.get 2) (hf3 : a.fifos.get 3 = b.fifos.get 3)
    (hgp : a.gpio = b.gpio) (hev : a.eventBits = b.eventBits)
    (hfe : a.fifoEvents = b.fifoEvents) (him : a.imems = b.imems)
    (hex : a.extMem = b.extMem) (hfl : a.filter = b.filter) (hir : a.irqCfg = b.irqCfg) :
    a = b := by
  cases a; cases b; rename_i af _ _ _ _ _ _ _ bf _ _ _ _ _ _ _
  cases af; cases bf
  simp only [Vec4.get] at hf0 hf1 hf2 hf3
  simp_all

/-- **End-to-End Hardware IMEM Load + All 4 Real `1,426`-FF `CoreSlice`s Pipeline
(`fiveCore_hw_imemLoad_and_all4_coreSlice_pipeline`, `<= std3`, non-vacuous — instantiated
directly inside `fiveCore_bioHw_nonvacuous` and `fiveCore_coreSlice_pipeline_nonvacuous`):**
Chains Part 1's `100`-cycle `11,849`-FF `runBioBdmaClosedLoop` (loading all `25` words from
arbitrary power-on `initRams : BioRams4`) directly into all 4 real `1,426`-FF hardware core slices
(`stepCoreSliceFn ⊗ bioram1kx32Step` via `coreSlice_imem_refines_stepPicoCore_orIdle`) from
hardware reset (`resetn = 0#1`) under the exact deterministic intermediate `BioSharedState`s
(`sh0, shSeed, sh1, sh2, sh3`) and the unique first-`READY` handoff state `s0Ready`, with ZERO
universal `∀ s0R` / `∀ sh` quantification and ZERO assumptions on unloaded SRAM words! -/
theorem fiveCore_hw_imemLoad_and_all4_coreSlice_pipeline
    (initRams : BioRams4) (x : BitVec 32)
    (q0 q1 q2 q3 : PicoRv32State) (c0 c1 c2 c3 : BioCoreState) (rstInp : PicoRv32In)
    (pc0 pc1 pc2 pc3 : PerCoreGlueState) (im0 im1 im2 im3 : ImemRamState)
    (pins0 pins1 pins2 pins3 : Nat → CoreSliceHostPins)
    (t0 t1 t2 t3 : Nat)
    (hregs0 : absBioRegs q0.cpuregs.regs = c0.regs)
    (hregs1 : absBioRegs q1.cpuregs.regs = c1.regs)
    (hregs2 : absBioRegs q2.cpuregs.regs = c2.regs)
    (hregs3 : absBioRegs q3.cpuregs.regs = c3.regs)
    (hnqr0 : FetchNoQuantaRd q0.core.dec) (hnqr1 : FetchNoQuantaRd q1.core.dec)
    (hnqr2 : FetchNoQuantaRd q2.core.dec) (hnqr3 : FetchNoQuantaRd q3.core.dec)
    (hrst : rstInp.resetn = 0#1)
    (hSlicesOk :
      let st100 :=
        runBioBdmaClosedLoop (fiveCoreInitBioFullState initRams) fiveCoreImemLoadTrace 100
      let sh0 : BioSharedState := { ({} : BioSharedState) with imems := imemsOfBioRams4 st100.rams }
      let shReady : BioSharedState := { sh0 with eventBits := sh0.eventBits ||| 2#24 }
      let shSeed : BioSharedState :=
        { shReady with fifos := shReady.fifos.set 0 ((shReady.fifos.get 0).push x) }
      let sh1a : BioSharedState :=
        { shSeed with fifos := shSeed.fifos.set 0 (shSeed.fifos.get 0).pop.2 }
      let sh1 : BioSharedState :=
        { sh1a with fifos := sh1a.fifos.set 1 ((sh1a.fifos.get 1).push (bioCore0Spec x)) }
      let sh2a : BioSharedState :=
        { sh1 with fifos := sh1.fifos.set 1 (sh1.fifos.get 1).pop.2 }
      let y1 := bioCore1Spec (bioCore0Spec x)
      let sh2 : BioSharedState :=
        { sh2a with fifos := sh2a.fifos.set 2 ((sh2a.fifos.get 2).push y1) }
      let sh3a : BioSharedState :=
        { sh2 with fifos := sh2.fifos.set 2 (sh2.fifos.get 2).pop.2 }
      let y2 := bioCore2Spec y1
      let sh3 : BioSharedState :=
        { sh3a with fifos := sh3a.fifos.set 3 ((sh3a.fifos.get 3).push y2) }
      let s0Init : CoreSliceLocalState :=
        { coreSt := PicoRv32State.ofQ (qPicoRv32.stepFn q0.toQ rstInp.toQ).1
        , pcSt := pc0, imemSt := im0, ram := st100.rams 0 }
      let s1Init : CoreSliceLocalState :=
        { coreSt := PicoRv32State.ofQ (qPicoRv32.stepFn q1.toQ rstInp.toQ).1
        , pcSt := pc1, imemSt := im1, ram := st100.rams 1 }
      let s2Init : CoreSliceLocalState :=
        { coreSt := PicoRv32State.ofQ (qPicoRv32.stepFn q2.toQ rstInp.toQ).1
        , pcSt := pc2, imemSt := im2, ram := st100.rams 2 }
      let s3Init : CoreSliceLocalState :=
        { coreSt := PicoRv32State.ofQ (qPicoRv32.stepFn q3.toQ rstInp.toQ).1
        , pcSt := pc3, imemSt := im3, ram := st100.rams 3 }
      CoreSliceStreamOk 0 s0Init sh0 pins0 t0 ∧
      (∀ k0a : Nat,
        (∀ j < k0a,
          (runCoreSliceClosedLoop 0 s0Init sh0 pins0 t0 j).2.eventBits.getLsbD 1 = false) →
        (runCoreSliceClosedLoop 0 s0Init sh0 pins0 t0 k0a).2.eventBits.getLsbD 1 = true →
        CoreSliceStreamOk 0 (runCoreSliceClosedLoop 0 s0Init sh0 pins0 t0 k0a).1
          shSeed pins0 (t0 + k0a)) ∧
      CoreSliceStreamOk 1 s1Init sh1 pins1 t1 ∧
      CoreSliceStreamOk 2 s2Init sh2 pins2 t2 ∧
      CoreSliceStreamOk 3 s3Init sh3 pins3 t3) :
    let st100 := runBioBdmaClosedLoop (fiveCoreInitBioFullState initRams) fiveCoreImemLoadTrace 100
    let sh0 : BioSharedState := { ({} : BioSharedState) with imems := imemsOfBioRams4 st100.rams }
    let shReady : BioSharedState := { sh0 with eventBits := sh0.eventBits ||| 2#24 }
    let shSeed : BioSharedState :=
      { shReady with fifos := shReady.fifos.set 0 ((shReady.fifos.get 0).push x) }
    let s0Init : CoreSliceLocalState :=
      { coreSt := PicoRv32State.ofQ (qPicoRv32.stepFn q0.toQ rstInp.toQ).1
      , pcSt := pc0, imemSt := im0, ram := st100.rams 0 }
    let s1Init : CoreSliceLocalState :=
      { coreSt := PicoRv32State.ofQ (qPicoRv32.stepFn q1.toQ rstInp.toQ).1
      , pcSt := pc1, imemSt := im1, ram := st100.rams 1 }
    let s2Init : CoreSliceLocalState :=
      { coreSt := PicoRv32State.ofQ (qPicoRv32.stepFn q2.toQ rstInp.toQ).1
      , pcSt := pc2, imemSt := im2, ram := st100.rams 2 }
    let s3Init : CoreSliceLocalState :=
      { coreSt := PicoRv32State.ofQ (qPicoRv32.stepFn q3.toQ rstInp.toQ).1
      , pcSt := pc3, imemSt := im3, ram := st100.rams 3 }
    ∃ (K0a K0b K1 K2 K3 : Nat) (s0Ready s0Done s1Done s2Done s3Done : CoreSliceLocalState)
      (c0Done c1Done c2Done c3Done : BioCoreState) (sh1 sh2 sh3 shFinal : BioSharedState),
      K0a ≥ 1 ∧ K0b ≥ 5 ∧ K1 ≥ 3 ∧ K2 ≥ 5 ∧ K3 ≥ 7 ∧
      runCoreSliceClosedLoop 0 s0Init sh0 pins0 t0 (1 + K0a) = (s0Ready, shReady) ∧
      runCoreSliceClosedLoop 0 s0Ready shSeed pins0 (t0 + 1 + K0a) K0b = (s0Done, sh1) ∧
      runCoreSliceClosedLoop 1 s1Init sh1 pins1 t1 (1 + K1) = (s1Done, sh2) ∧
      runCoreSliceClosedLoop 2 s2Init sh2 pins2 t2 (1 + K2) = (s2Done, sh3) ∧
      runCoreSliceClosedLoop 3 s3Init sh3 pins3 t3 (1 + K3) = (s3Done, shFinal) ∧
      CoreBoundaryRel 0 s0Done.coreSt c0Done shFinal ∧
      CoreBoundaryRel 1 s1Done.coreSt c1Done shFinal ∧
      CoreBoundaryRel 2 s2Done.coreSt c2Done shFinal ∧
      CoreBoundaryRel 3 s3Done.coreSt c3Done shFinal ∧
      shFinal.eventBits.getLsbD 1 = true ∧
      shFinal.eventBits.getLsbD 0 = true ∧
      shFinal.gpio.out.getLsbD 0 = true ∧
      (shFinal.fifos.get 0).pop.1 = fiveCoreSpec x := by
  let st100 := runBioBdmaClosedLoop (fiveCoreInitBioFullState initRams) fiveCoreImemLoadTrace 100
  let sh0 : BioSharedState := { ({} : BioSharedState) with imems := imemsOfBioRams4 st100.rams }
  let shReady : BioSharedState := { sh0 with eventBits := sh0.eventBits ||| 2#24 }
  let shSeed : BioSharedState :=
    { shReady with fifos := shReady.fifos.set 0 ((shReady.fifos.get 0).push x) }
  let sh1a : BioSharedState :=
    { shSeed with fifos := shSeed.fifos.set 0 (shSeed.fifos.get 0).pop.2 }
  let sh1 : BioSharedState :=
    { sh1a with fifos := sh1a.fifos.set 1 ((sh1a.fifos.get 1).push (bioCore0Spec x)) }
  let y1 := bioCore1Spec (bioCore0Spec x)
  let sh2a : BioSharedState := { sh1 with fifos := sh1.fifos.set 1 (sh1.fifos.get 1).pop.2 }
  let sh2 : BioSharedState := { sh2a with fifos := sh2a.fifos.set 2 ((sh2a.fifos.get 2).push y1) }
  let y2 := bioCore2Spec y1
  let sh3a : BioSharedState := { sh2 with fifos := sh2.fifos.set 2 (sh2.fifos.get 2).pop.2 }
  let sh3 : BioSharedState := { sh3a with fifos := sh3a.fifos.set 3 ((sh3a.fifos.get 3).push y2) }
  let s0Init : CoreSliceLocalState :=
    { coreSt := PicoRv32State.ofQ (qPicoRv32.stepFn q0.toQ rstInp.toQ).1
    , pcSt := pc0, imemSt := im0, ram := st100.rams 0 }
  let s1Init : CoreSliceLocalState :=
    { coreSt := PicoRv32State.ofQ (qPicoRv32.stepFn q1.toQ rstInp.toQ).1
    , pcSt := pc1, imemSt := im1, ram := st100.rams 1 }
  let s2Init : CoreSliceLocalState :=
    { coreSt := PicoRv32State.ofQ (qPicoRv32.stepFn q2.toQ rstInp.toQ).1
    , pcSt := pc2, imemSt := im2, ram := st100.rams 2 }
  let s3Init : CoreSliceLocalState :=
    { coreSt := PicoRv32State.ofQ (qPicoRv32.stepFn q3.toQ rstInp.toQ).1
    , pcSt := pc3, imemSt := im3, ram := st100.rams 3 }
  rcases hSlicesOk with ⟨⟨hlive0a, hloc0a⟩, h0bOk, ⟨hlive1, hloc1⟩, ⟨hlive2, hloc2⟩,
    ⟨hlive3, hloc3⟩⟩
  have him0 : FiveCoreProgLoaded 0 (sh0.imems.get 0) := fiveCoreProgLoaded_of_st100 initRams 0
  have him1 : FiveCoreProgLoaded 1 (sh0.imems.get 1) := fiveCoreProgLoaded_of_st100 initRams 1
  have him2 : FiveCoreProgLoaded 2 (sh0.imems.get 2) := fiveCoreProgLoaded_of_st100 initRams 2
  have him3 : FiveCoreProgLoaded 3 (sh0.imems.get 3) := fiveCoreProgLoaded_of_st100 initRams 3
  -- Core 0 Phase 0a on `CoreSlice` 0 (`READY`), proving `1 + K0a` is the unique first `event[1]`
  let c0Rst := BioCoreState.reset c0
  let c0Ready : BioCoreState := { c0Rst with pc := 4#32 }
  let envs0a := sliceEnvsStream 0 s0Init sh0 pins0 t0
  let rdys0a := sliceEffectiveReadysStream 0 s0Init sh0 pins0 t0
  obtain ⟨K0a, q0Ready, hK0a, hRun0aQ, hSh0aConst, hRel0aQ⟩ :=
    core0_phase0a_sh_const q0 c0 sh0 rstInp envs0a rdys0a t0 hlive0a hregs0 hnqr0 hrst him0
  have hLift0a := coreSlice_lift_run hRun0aQ hRel0aQ (fun j _ => hloc0a j)
  rcases hSlice0a : runCoreSliceClosedLoop 0 s0Init sh0 pins0 t0 (1 + K0a) with ⟨s0Ready, sh0aOut⟩
  rw [hSlice0a] at hLift0a; dsimp only at hLift0a
  rcases hLift0a with ⟨_, rfl, hRel0aS⟩
  have hFirst0a : ∀ j < 1 + K0a,
      (runCoreSliceClosedLoop 0 s0Init sh0 pins0 t0 j).2.eventBits.getLsbD 1 = false := by
    intro j hj
    have hS := coreSlice_imem_refines_stepPicoCore_orIdle 0 s0Init sh0 pins0 t0 j
      (fun i _ => hloc0a i)
    dsimp only at hS
    rw [hS.2.1, hSh0aConst j hj]
    change (0#24 : BitVec 24).getLsbD 1 = false; decide
  have hAt0a : (runCoreSliceClosedLoop 0 s0Init sh0 pins0 t0 (1 + K0a)).2.eventBits.getLsbD 1 =
      true := by rw [hSlice0a]; exact ev24_or_bit sh0.eventBits 1 2#24 (by decide)
  have h0bStr := h0bOk (1 + K0a) hFirst0a hAt0a
  rw [hSlice0a, show t0 + (1 + K0a) = t0 + 1 + K0a by omega] at h0bStr
  rcases h0bStr with ⟨h0bL, h0bC⟩
  -- Core 0 Phase 0b on `CoreSlice` 0 (`shSeed` → `sh1`)
  have hRel0SeedS : CoreBoundaryRel 0 s0Ready.coreSt c0Ready shSeed :=
    coreBoundaryRel_frame_imem 0 s0Ready.coreSt c0Ready shReady shSeed
      (hw_readWord32_eq_of_mem_eq 0 shReady shSeed rfl rfl rfl) hRel0aS
  let envs0b := sliceEnvsStream 0 s0Ready shSeed pins0 (t0 + 1 + K0a)
  let rdys0b := sliceEffectiveReadysStream 0 s0Ready shSeed pins0 (t0 + 1 + K0a)
  have hF0SeedEnt : (shSeed.fifos.get 0).entries = [x] := by
    dsimp only [shSeed, shReady]; rw [Vec4.get_set_same]; rfl
  have hF0SeedRd : (shSeed.fifos.get 0).readable = true := by
    unfold BioFifo.readable; rw [hF0SeedEnt]; rfl
  have hF0SeedHd : (shSeed.fifos.get 0).pop.1 = x := by unfold BioFifo.pop; rw [hF0SeedEnt]
  let c0_1 : BioCoreState := { c0Ready with pc := 8#32, regs := c0Ready.regs.set .x10 x }
  obtain ⟨k1, _, _, q0_1, hk1, _, _, _, hpair1⟩ :=
    qPicoRv32_refines_stepCore_stream 0 s0Ready.coreSt c0Ready shSeed envs0b rdys0b (t0 + 1 + K0a)
      h0bL hRel0SeedS (fun t => (core0_step_pc4 x c0Ready shSeed (envs0b t) him0 rfl rfl rfl
        hF0SeedRd hF0SeedHd).2)
  dsimp only at hpair1
  rw [(core0_step_pc4 x c0Ready shSeed _ him0 rfl rfl rfl hF0SeedRd hF0SeedHd).1] at hpair1
  rcases hpair1 with ⟨hRun0_1, hRel0_1⟩
  let c0_2 : BioCoreState := { c0_1 with pc := 12#32, regs := c0_1.regs.set .x11 3#32 }
  obtain ⟨k2, _, _, q0_2, hk2, _, _, _, hpair2⟩ :=
    qPicoRv32_refines_stepCore_stream 0 q0_1 c0_1 sh1a envs0b rdys0b (t0 + 1 + K0a + k1) h0bL
      hRel0_1 (fun t => (core0_step_pc8 c0_1 sh1a (envs0b t) him0 rfl rfl rfl).2)
  dsimp only at hpair2; rw [(core0_step_pc8 c0_1 sh1a _ him0 rfl rfl rfl).1] at hpair2
  rcases hpair2 with ⟨hRun0_2, hRel0_2⟩
  let c0_3 : BioCoreState := { c0_2 with pc := 16#32, regs := c0_2.regs.set .x10 (3#32 * x) }
  obtain ⟨k3, _, _, q0_3, hk3, _, _, _, hpair3⟩ :=
    qPicoRv32_refines_stepCore_stream 0 q0_2 c0_2 sh1a envs0b rdys0b (t0 + 1 + K0a + k1 + k2) h0bL
      hRel0_2 (fun t => (core0_step_pc12 x c0_2 sh1a (envs0b t) him0 rfl rfl rfl rfl rfl).2)
  dsimp only at hpair3
  rw [(core0_step_pc12 x c0_2 sh1a _ him0 rfl rfl rfl rfl rfl).1] at hpair3
  rcases hpair3 with ⟨hRun0_3, hRel0_3⟩
  let c0_4 : BioCoreState := { c0_3 with pc := 20#32, regs := c0_3.regs.set .x10 (bioCore0Spec x) }
  obtain ⟨k4, _, _, q0_4, hk4, _, _, _, hpair4⟩ :=
    qPicoRv32_refines_stepCore_stream 0 q0_3 c0_3 sh1a envs0b rdys0b (t0 + 1 + K0a + k1 + k2 + k3)
      h0bL hRel0_3 (fun t => (core0_step_pc16 x c0_3 sh1a (envs0b t) him0 rfl rfl rfl rfl).2)
  dsimp only at hpair4
  rw [(core0_step_pc16 x c0_3 sh1a _ him0 rfl rfl rfl rfl).1] at hpair4
  rcases hpair4 with ⟨hRun0_4, hRel0_4⟩
  have hF1Wr1a : (sh1a.fifos.get 1).writable = true := by
    dsimp only [sh1a, shSeed, shReady]
    rw [Vec4.get_set_of_ne _ (by decide), Vec4.get_set_of_ne _ (by decide)]; rfl
  let c0Done : BioCoreState := { c0_4 with pc := 24#32 }
  obtain ⟨k5, _, _, q0Done, hk5, _, _, _, hpair5⟩ :=
    qPicoRv32_refines_stepCore_stream 0 q0_4 c0_4 sh1a envs0b rdys0b
      (t0 + 1 + K0a + k1 + k2 + k3 + k4) h0bL hRel0_4
      (fun t => (core0_step_pc20 (bioCore0Spec x) c0_4 sh1a (envs0b t) him0 rfl rfl rfl
        rfl hF1Wr1a).2)
  dsimp only at hpair5
  rw [(core0_step_pc20 (bioCore0Spec x) c0_4 sh1a _ him0 rfl rfl rfl rfl hF1Wr1a).1] at hpair5
  rcases hpair5 with ⟨hRun0_5, hRel0bQ⟩
  let K0b := k1 + k2 + k3 + k4 + k5
  have hRun0bQ : runPicoCoreStream 0 s0Ready.coreSt shSeed envs0b rdys0b (t0 + 1 + K0a) K0b =
      (q0Done, sh1) := by
    have hK : K0b = k1 + (k2 + (k3 + (k4 + k5))) := by omega
    rw [hK, runPicoCoreStream_add, hRun0_1]; dsimp only
    rw [runPicoCoreStream_add, hRun0_2]; dsimp only
    rw [runPicoCoreStream_add, hRun0_3]; dsimp only
    rw [runPicoCoreStream_add, hRun0_4]; dsimp only
    exact hRun0_5
  have hLift0b := coreSlice_lift_run hRun0bQ hRel0bQ (fun j _ => h0bC j)
  rcases hSlice0b : runCoreSliceClosedLoop 0 s0Ready shSeed pins0 (t0 + 1 + K0a) K0b with
    ⟨s0Done, sh0bOut⟩
  rw [hSlice0b] at hLift0b; dsimp only at hLift0b
  rcases hLift0b with ⟨_, rfl, hRel0_1S⟩
  -- Core 1 on `CoreSlice` 1 (`sh1` → `sh2`)
  have hSh1F1Ent : (sh1.fifos.get 1).entries = [bioCore0Spec x] := by
    dsimp only [sh1, sh1a, shSeed, shReady]
    rw [Vec4.get_set_same, Vec4.get_set_of_ne _ (by decide), Vec4.get_set_of_ne _ (by decide)]; rfl
  have hSh1F1Rd : (sh1.fifos.get 1).readable = true := by
    unfold BioFifo.readable; rw [hSh1F1Ent]; rfl
  have hSh1F1Hd : (sh1.fifos.get 1).pop.1 = bioCore0Spec x := by
    unfold BioFifo.pop; rw [hSh1F1Ent]
  have hSh1F2Wr : (sh1.fifos.get 2).writable = true := by
    dsimp only [sh1, sh1a, shSeed, shReady]
    rw [Vec4.get_set_of_ne _ (by decide), Vec4.get_set_of_ne _ (by decide),
      Vec4.get_set_of_ne _ (by decide)]; rfl
  obtain ⟨K1, _, q1Done, c1Done, sh2', hK1, _, _, hRun1Q, hRel1Q, _, _, _, hSh2F0, hSh2F1, hSh2F2,
    hSh2F3, hSh2Ev, hSh2Gp, hSh2Im, hSh2Ex, hSh2Fl, hSh2Ir, hSh2Fe⟩ :=
    qPicoRv32_exec_fiveCore_core1 (bioCore0Spec x) q1 c1 sh1 rstInp
      (sliceEnvsStream 1 s1Init sh1 pins1 t1) (sliceEffectiveReadysStream 1 s1Init sh1 pins1 t1) t1
      hlive1 hregs1 hnqr1 hrst him1 hSh1F1Rd hSh1F1Hd hSh1F2Wr
  have hSh2Eq : sh2' = sh2 := bioSharedState_eq_of_fields
    (hSh2F0.trans (show sh2.fifos.get 0 = sh1.fifos.get 0 by
      dsimp only [sh2, sh2a]
      rw [Vec4.get_set_of_ne _ (by decide), Vec4.get_set_of_ne _ (by decide)]).symm)
    (hSh2F1.trans (show sh2.fifos.get 1 = (sh1.fifos.get 1).pop.2 by
      dsimp only [sh2, sh2a]; rw [Vec4.get_set_of_ne _ (by decide), Vec4.get_set_same]).symm)
    (hSh2F2.trans (show sh2.fifos.get 2 = (sh1.fifos.get 2).push y1 by
      dsimp only [sh2, sh2a]; rw [Vec4.get_set_same, Vec4.get_set_of_ne _ (by decide)]).symm)
    (hSh2F3.trans (show sh2.fifos.get 3 = sh1.fifos.get 3 by
      dsimp only [sh2, sh2a]
      rw [Vec4.get_set_of_ne _ (by decide), Vec4.get_set_of_ne _ (by decide)]).symm)
    hSh2Gp hSh2Ev hSh2Fe hSh2Im hSh2Ex hSh2Fl hSh2Ir
  subst hSh2Eq
  have hLift1 := coreSlice_lift_run hRun1Q hRel1Q (fun j _ => hloc1 j)
  rcases hSlice1 : runCoreSliceClosedLoop 1 s1Init sh1 pins1 t1 (1 + K1) with ⟨s1Done, sh1Out⟩
  rw [hSlice1] at hLift1; dsimp only at hLift1
  rcases hLift1 with ⟨_, rfl, hRel1_2S⟩
  -- Core 2 on `CoreSlice` 2 (`sh2` → `sh3`)
  have hSh2F2Ent : (sh2.fifos.get 2).entries = [y1] := by
    dsimp only [sh2, sh2a, sh1, sh1a, shSeed, shReady]
    rw [Vec4.get_set_same, Vec4.get_set_of_ne _ (by decide), Vec4.get_set_of_ne _ (by decide),
      Vec4.get_set_of_ne _ (by decide), Vec4.get_set_of_ne _ (by decide)]; rfl
  have hSh2F2Rd : (sh2.fifos.get 2).readable = true := by
    unfold BioFifo.readable; rw [hSh2F2Ent]; rfl
  have hSh2F2Hd : (sh2.fifos.get 2).pop.1 = y1 := by unfold BioFifo.pop; rw [hSh2F2Ent]
  have hSh2F3Wr : (sh2.fifos.get 3).writable = true := by
    dsimp only [sh2, sh2a, sh1, sh1a, shSeed, shReady]
    rw [Vec4.get_set_of_ne _ (by decide), Vec4.get_set_of_ne _ (by decide),
      Vec4.get_set_of_ne _ (by decide), Vec4.get_set_of_ne _ (by decide),
      Vec4.get_set_of_ne _ (by decide)]; rfl
  obtain ⟨K2, _, q2Done, c2Done, sh3', hK2, _, _, hRun2Q, hRel2Q, _, _, _, hSh3F0, hSh3F1, hSh3F2,
    hSh3F3, hSh3Ev, hSh3Gp, hSh3Im, hSh3Ex, hSh3Fl, hSh3Ir, hSh3Fe⟩ :=
    qPicoRv32_exec_fiveCore_core2 y1 q2 c2 sh2 rstInp
      (sliceEnvsStream 2 s2Init sh2 pins2 t2) (sliceEffectiveReadysStream 2 s2Init sh2 pins2 t2) t2
      hlive2 hregs2 hnqr2 hrst him2 hSh2F2Rd hSh2F2Hd hSh2F3Wr
  have hSh3Eq : sh3' = sh3 := bioSharedState_eq_of_fields
    (hSh3F0.trans (show sh3.fifos.get 0 = sh2.fifos.get 0 by
      dsimp only [sh3, sh3a]
      rw [Vec4.get_set_of_ne _ (by decide), Vec4.get_set_of_ne _ (by decide)]).symm)
    (hSh3F1.trans (show sh3.fifos.get 1 = sh2.fifos.get 1 by
      dsimp only [sh3, sh3a]
      rw [Vec4.get_set_of_ne _ (by decide), Vec4.get_set_of_ne _ (by decide)]).symm)
    (hSh3F2.trans (show sh3.fifos.get 2 = (sh2.fifos.get 2).pop.2 by
      dsimp only [sh3, sh3a]; rw [Vec4.get_set_of_ne _ (by decide), Vec4.get_set_same]).symm)
    (hSh3F3.trans (show sh3.fifos.get 3 = (sh2.fifos.get 3).push y2 by
      dsimp only [sh3, sh3a]; rw [Vec4.get_set_same, Vec4.get_set_of_ne _ (by decide)]).symm)
    hSh3Gp hSh3Ev hSh3Fe hSh3Im hSh3Ex hSh3Fl hSh3Ir
  subst hSh3Eq
  have hLift2 := coreSlice_lift_run hRun2Q hRel2Q (fun j _ => hloc2 j)
  rcases hSlice2 : runCoreSliceClosedLoop 2 s2Init sh2 pins2 t2 (1 + K2) with ⟨s2Done, sh2Out⟩
  rw [hSlice2] at hLift2; dsimp only at hLift2
  rcases hLift2 with ⟨_, rfl, hRel2_3S⟩
  -- Core 3 on `CoreSlice` 3 (`sh3` → `shFinal`)
  have hSh3F3Ent : (sh3.fifos.get 3).entries = [y2] := by
    dsimp only [sh3, sh3a, sh2, sh2a, sh1, sh1a, shSeed, shReady]
    rw [Vec4.get_set_same, Vec4.get_set_of_ne _ (by decide), Vec4.get_set_of_ne _ (by decide),
      Vec4.get_set_of_ne _ (by decide), Vec4.get_set_of_ne _ (by decide),
      Vec4.get_set_of_ne _ (by decide), Vec4.get_set_of_ne _ (by decide)]; rfl
  have hSh3F3Rd : (sh3.fifos.get 3).readable = true := by
    unfold BioFifo.readable; rw [hSh3F3Ent]; rfl
  have hSh3F3Hd : (sh3.fifos.get 3).pop.1 = y2 := by unfold BioFifo.pop; rw [hSh3F3Ent]
  have hSh3F0Empty : (sh3.fifos.get 0).entries = [] := by
    dsimp only [sh3, sh3a, sh2, sh2a, sh1, sh1a]
    rw [Vec4.get_set_of_ne _ (by decide), Vec4.get_set_of_ne _ (by decide),
      Vec4.get_set_of_ne _ (by decide), Vec4.get_set_of_ne _ (by decide),
      Vec4.get_set_of_ne _ (by decide), Vec4.get_set_same]
    unfold BioFifo.pop; rw [hF0SeedEnt]
  have hSh3F0Wr : (sh3.fifos.get 0).writable = true := by
    unfold BioFifo.writable; rw [hSh3F0Empty]; decide
  obtain ⟨K3, _, q3Done, c3Done, shFinal, hK3, _, _, hRun3Q, hRel3Q, _, _, _, _, hShFF0, _, _, _,
    hShFEv, hShFEv0, _, hShFGp0, hShFIm, hShFEx, hShFFl, _, _⟩ :=
    qPicoRv32_exec_fiveCore_core3 y2 q3 c3 sh3 rstInp
      (sliceEnvsStream 3 s3Init sh3 pins3 t3) (sliceEffectiveReadysStream 3 s3Init sh3 pins3 t3) t3
      hlive3 hregs3 hnqr3 hrst him3 hSh3F3Rd hSh3F3Hd hSh3F0Wr
  have hLift3 := coreSlice_lift_run hRun3Q hRel3Q (fun j _ => hloc3 j)
  rcases hSlice3 : runCoreSliceClosedLoop 3 s3Init sh3 pins3 t3 (1 + K3) with ⟨s3Done, sh3Out⟩
  rw [hSlice3] at hLift3; dsimp only at hLift3
  rcases hLift3 with ⟨_, hSh3OutEq, hRel3_FS⟩
  rw [hSh3OutEq] at hSlice3
  -- Frame `CoreBoundaryRel` for Slices 0, 1, 2 onto `shFinal`
  have hRel0_FS : CoreBoundaryRel 0 s0Done.coreSt c0Done shFinal :=
    coreBoundaryRel_frame_imem 0 s0Done.coreSt c0Done sh1 shFinal
      (hw_readWord32_eq_of_mem_eq 0 sh1 shFinal hShFIm hShFFl hShFEx) hRel0_1S
  have hRel1_FS : CoreBoundaryRel 1 s1Done.coreSt c1Done shFinal :=
    coreBoundaryRel_frame_imem 1 s1Done.coreSt c1Done sh2 shFinal
      (hw_readWord32_eq_of_mem_eq 1 sh2 shFinal hShFIm hShFFl hShFEx) hRel1_2S
  have hRel2_FS : CoreBoundaryRel 2 s2Done.coreSt c2Done shFinal :=
    coreBoundaryRel_frame_imem 2 s2Done.coreSt c2Done sh3 shFinal
      (hw_readWord32_eq_of_mem_eq 2 sh3 shFinal hShFIm hShFFl hShFEx) hRel2_3S
  have hEv1 : shFinal.eventBits.getLsbD 1 = true := by
    rw [hShFEv]
    simp only [sh3, sh3a, sh2, sh2a, sh1, sh1a, shSeed, shReady, BitVec.getLsbD_or,
      show (2#24 : BitVec 24).getLsbD 1 = true from by decide, Bool.or_true, Bool.true_or]
  have hF0Pop : (shFinal.fifos.get 0).pop.1 = fiveCoreSpec x := by
    rw [hShFF0]; unfold BioFifo.push; rw [hSh3F0Wr]; simp [BioFifo.pop, hSh3F0Empty, fiveCoreSpec,
      y2, y1]
  exact ⟨K0a, K0b, K1, K2, K3, s0Ready, s0Done, s1Done, s2Done, s3Done,
    c0Done, c1Done, c2Done, c3Done, sh1, sh2, sh3, shFinal,
    hK0a, by omega, hK1, hK2, hK3, hSlice0a, hSlice0b, hSlice1, hSlice2, hSlice3,
    hRel0_FS, hRel1_FS, hRel2_FS, hRel3_FS, hEv1, hShFEv0, hShFGp0, hF0Pop⟩

/-! ## 5. Constructive Concrete Non-Vacuity Witness (`x = 10 → 435`, `0xDEAD_BEEF` Init SRAM) -/

private theorem absBioRegs_witnessQ0 :
    absBioRegs witnessQ0.cpuregs.regs = ({ regs := { ({} : BioRegs) with X2 := 0#32 } } :
      BioCoreState).regs := by
  dsimp only [witnessQ0, absBioRegs, readReg, zeroQVec32]; rfl

private theorem fetchNoQuantaRd_witnessQ0 : FetchNoQuantaRd witnessQ0.core.dec :=
  ⟨by decide, by decide⟩

/-- **Unified Constructive Non-Vacuity Witness (`fiveCore_bioHw_nonvacuous`, `<= std3`):**
Directly instantiates ALL THREE hardware pillars in one zero-hypothesis theorem:
- Part 1: `100`-cycle `11,849`-FF `runBioBdmaClosedLoop` loading all `25` words from non-zero
  `fiveCoreDeadBeefInitRams` (`0xDEAD_BEEF#32` everywhere) + `5`-cycle APB readback on
  `apbx_imem[3]` under `BioClockTicks.allActive` (`fiveCoreImemLoadTrace`),
- Part 2: `fiveCore_hw_imemLoad_and_all4_qPicoRv32_pipeline` (all 4 real `1,202`-FF `qPicoRv32`
  hardware cores executing from reset under `witnessSiliconReadys` 1-cycle `REGISTER_RAM` wait
  states and `witnessSiliconEnvs` advancing `clkCount = 100 + t`), AND
- Part 3: `fiveCore_hw_imemLoad_and_all4_coreSlice_pipeline` (all 4 real `1,426`-FF `CoreSlice`
  hardware slices `stepCoreSliceFn ⊗ bioram1kx32Step` executing from reset via
  `fiveCore_deadbeef_all5_coreSliceStreamOk`),
on seed `x = 10#32`, concluding `event[1] = 1`, `event[0] = 1`, `gpio.out[0] = 1`, and
`(shFinal.fifos.get 0).pop.1 = 435#32` (`= fiveCoreSpec 10#32`) on BOTH hardware pipelines! -/
theorem fiveCore_bioHw_nonvacuous :
    let f0 := fiveCoreInitBioFullState fiveCoreDeadBeefInitRams
    let st100 := runBioBdmaClosedLoop f0 fiveCoreImemLoadTrace 100
    let sh0 : BioSharedState := { ({} : BioSharedState) with imems := imemsOfBioRams4 st100.rams }
    let shReady : BioSharedState := { sh0 with eventBits := sh0.eventBits ||| 2#24 }
    let shSeed : BioSharedState :=
      { shReady with fifos := shReady.fifos.set 0 ((shReady.fifos.get 0).push 10#32) }
    let qRst := PicoRv32State.ofQ (qPicoRv32.stepFn witnessQ0.toQ witnessRstInp.toQ).1
    let sInit (c : CoreId) : CoreSliceLocalState :=
      { coreSt := qRst, pcSt := fiveCoreWitnessPcInit
      , imemSt := { undft_q := 0#32 }, ram := st100.rams c }
    -- 1. All 25 words loaded from `0xDEAD_BEEF` power-on SRAM + 5-cycle APB readback on port 3
    (∀ (c : CoreId) (i : Nat) (hi : i < (bioProgWords c).length),
      (st100.rams c).mem (BitVec.ofNat 10 i) = (bioProgWords c)[i]) ∧
    bioOutApbxImem
      (stepBioBdmaClosedLoop (runBioBdmaClosedLoop f0 fiveCoreImemLoadTrace 105)
        (fiveCoreImemLoadTrace 105)).2 3 =
      { prdata := bioProg3Words[7]'(by decide), pready := 1#1, pslverr := 0#1 } ∧
    -- 2. All 4 real `1,202`-FF `qPicoRv32` cores compute `fiveCoreSpec 10#32 = 435#32`
    (∃ (K0a K0b K1 K2 K3 : Nat)
      (q0Ready q0Done q1Done q2Done q3Done : PicoRv32State)
      (sh1 sh2 sh3 shFinal : BioSharedState),
      runPicoCoreStream 0 qRst sh0 witnessSiliconEnvs witnessSiliconReadys 0 (1 + K0a) =
        (q0Ready, shReady) ∧
      runPicoCoreStream 0 q0Ready shSeed witnessSiliconEnvs witnessSiliconReadys (1 + K0a) K0b =
        (q0Done, sh1) ∧
      runPicoCoreStream 1 qRst sh1 witnessSiliconEnvs witnessSiliconReadys 0 (1 + K1) =
        (q1Done, sh2) ∧
      runPicoCoreStream 2 qRst sh2 witnessSiliconEnvs witnessSiliconReadys 0 (1 + K2) =
        (q2Done, sh3) ∧
      runPicoCoreStream 3 qRst sh3 witnessSiliconEnvs witnessSiliconReadys 0 (1 + K3) =
        (q3Done, shFinal) ∧
      shFinal.eventBits.getLsbD 1 = true ∧
      shFinal.eventBits.getLsbD 0 = true ∧
      shFinal.gpio.out.getLsbD 0 = true ∧
      (shFinal.fifos.get 0).pop.1 = 435#32) ∧
    -- 3. All 4 real `1,426`-FF `CoreSlice` hardware slices compute `fiveCoreSpec 10#32 = 435#32`
    (∃ (K0a K0b K1 K2 K3 : Nat)
      (s0Ready s0Done s1Done s2Done s3Done : CoreSliceLocalState)
      (sh1 sh2 sh3 shFinal : BioSharedState),
      runCoreSliceClosedLoop 0 (sInit 0) sh0 (fun _ => {}) 0 (1 + K0a) = (s0Ready, shReady) ∧
      runCoreSliceClosedLoop 0 s0Ready shSeed (fun _ => {}) (1 + K0a) K0b = (s0Done, sh1) ∧
      runCoreSliceClosedLoop 1 (sInit 1) sh1 (fun _ => {}) 0 (1 + K1) = (s1Done, sh2) ∧
      runCoreSliceClosedLoop 2 (sInit 2) sh2 (fun _ => {}) 0 (1 + K2) = (s2Done, sh3) ∧
      runCoreSliceClosedLoop 3 (sInit 3) sh3 (fun _ => {}) 0 (1 + K3) = (s3Done, shFinal) ∧
      shFinal.eventBits.getLsbD 1 = true ∧
      shFinal.eventBits.getLsbD 0 = true ∧
      shFinal.gpio.out.getLsbD 0 = true ∧
      (shFinal.fifos.get 0).pop.1 = 435#32) := by
  let preCore : BioCoreState := { regs := { ({} : BioRegs) with X2 := 0#32 } }
  have hRb := qBioBdma_closedLoop_readback_last_word fiveCoreDeadBeefInitRams
  have hPipe := fiveCore_hw_imemLoad_and_all4_qPicoRv32_pipeline
    fiveCoreDeadBeefInitRams 10#32
    witnessQ0 witnessQ0 witnessQ0 witnessQ0 preCore preCore preCore preCore witnessRstInp
    witnessSiliconEnvs witnessSiliconEnvs witnessSiliconEnvs witnessSiliconEnvs
    witnessSiliconReadys witnessSiliconReadys witnessSiliconReadys witnessSiliconReadys
    0 0 0 0
    witnessSiliconReadys_busLive witnessSiliconReadys_busLive
    witnessSiliconReadys_busLive witnessSiliconReadys_busLive
    absBioRegs_witnessQ0 absBioRegs_witnessQ0 absBioRegs_witnessQ0 absBioRegs_witnessQ0
    fetchNoQuantaRd_witnessQ0 fetchNoQuantaRd_witnessQ0
    fetchNoQuantaRd_witnessQ0 fetchNoQuantaRd_witnessQ0 rfl
  rcases hPipe with ⟨hLoaded, K0a, K0b, K1, K2, K3, q0R, q0D, q1D, q2D, q3D, _, _, _, _,
    sh1, sh2, sh3, shF, _, _, _, _, _, h0a, _, h0b, h1, h2, h3, _, _, _, _, hEv1, hEv0, hGp0, _,
    hPop⟩
  have hSlice := fiveCore_hw_imemLoad_and_all4_coreSlice_pipeline
    fiveCoreDeadBeefInitRams 10#32
    witnessQ0 witnessQ0 witnessQ0 witnessQ0 preCore preCore preCore preCore witnessRstInp
    fiveCoreWitnessPcInit fiveCoreWitnessPcInit fiveCoreWitnessPcInit fiveCoreWitnessPcInit
    { undft_q := 0#32 } { undft_q := 0#32 } { undft_q := 0#32 } { undft_q := 0#32 }
    (fun _ => {}) (fun _ => {}) (fun _ => {}) (fun _ => {})
    0 0 0 0
    absBioRegs_witnessQ0 absBioRegs_witnessQ0 absBioRegs_witnessQ0 absBioRegs_witnessQ0
    fetchNoQuantaRd_witnessQ0 fetchNoQuantaRd_witnessQ0
    fetchNoQuantaRd_witnessQ0 fetchNoQuantaRd_witnessQ0 rfl
    fiveCore_deadbeef_all5_coreSliceStreamOk
  rcases hSlice with ⟨SK0a, SK0b, SK1, SK2, SK3, s0R, s0D, s1D, s2D, s3D, _, _, _, _,
    ssh1, ssh2, ssh3, sshF, _, _, _, _, _, sh0a, sh0b, sh1r, sh2r, sh3r, _, _, _, _,
    sEv1, sEv0, sGp0, sPop⟩
  exact ⟨hLoaded, hRb.2.2,
    ⟨K0a, K0b, K1, K2, K3, q0R, q0D, q1D, q2D, q3D, sh1, sh2, sh3, shF,
     h0a, by simpa [Nat.zero_add] using h0b, h1, h2, h3, hEv1, hEv0, hGp0,
     hPop.trans fiveCoreSpec_10⟩,
    ⟨SK0a, SK0b, SK1, SK2, SK3, s0R, s0D, s1D, s2D, s3D, ssh1, ssh2, ssh3, sshF,
     sh0a, by simpa [Nat.zero_add] using sh0b, sh1r, sh2r, sh3r, sEv1, sEv0, sGp0,
     sPop.trans fiveCoreSpec_10⟩⟩

/-- **Constructive Concrete `CoreSlice` Non-Vacuity Witness
(`fiveCore_coreSlice_pipeline_nonvacuous`, `<= std3`):**
Projects the `1,426`-FF `CoreSlice` hardware pipeline witness directly from
`fiveCore_bioHw_nonvacuous` (instantiating `fiveCore_hw_imemLoad_and_all4_coreSlice_pipeline` on
non-zero `0xDEAD_BEEF#32` power-on SRAM, `st100.rams[0..3]`,
`fiveCore_deadbeef_all5_coreSliceStreamOk`, and seed `x = 10#32 → 435#32`). -/
theorem fiveCore_coreSlice_pipeline_nonvacuous :
    let f0 := fiveCoreInitBioFullState fiveCoreDeadBeefInitRams
    let st100 := runBioBdmaClosedLoop f0 fiveCoreImemLoadTrace 100
    let sh0 : BioSharedState := { ({} : BioSharedState) with imems := imemsOfBioRams4 st100.rams }
    let shReady : BioSharedState := { sh0 with eventBits := sh0.eventBits ||| 2#24 }
    let shSeed : BioSharedState :=
      { shReady with fifos := shReady.fifos.set 0 ((shReady.fifos.get 0).push 10#32) }
    let qRst := PicoRv32State.ofQ (qPicoRv32.stepFn witnessQ0.toQ witnessRstInp.toQ).1
    let sInit (c : CoreId) : CoreSliceLocalState :=
      { coreSt := qRst, pcSt := fiveCoreWitnessPcInit
      , imemSt := { undft_q := 0#32 }, ram := st100.rams c }
    ∃ (K0a K0b K1 K2 K3 : Nat)
      (s0Ready s0Done s1Done s2Done s3Done : CoreSliceLocalState)
      (sh1 sh2 sh3 shFinal : BioSharedState),
      runCoreSliceClosedLoop 0 (sInit 0) sh0 (fun _ => {}) 0 (1 + K0a) = (s0Ready, shReady) ∧
      runCoreSliceClosedLoop 0 s0Ready shSeed (fun _ => {}) (1 + K0a) K0b = (s0Done, sh1) ∧
      runCoreSliceClosedLoop 1 (sInit 1) sh1 (fun _ => {}) 0 (1 + K1) = (s1Done, sh2) ∧
      runCoreSliceClosedLoop 2 (sInit 2) sh2 (fun _ => {}) 0 (1 + K2) = (s2Done, sh3) ∧
      runCoreSliceClosedLoop 3 (sInit 3) sh3 (fun _ => {}) 0 (1 + K3) = (s3Done, shFinal) ∧
      shFinal.eventBits.getLsbD 1 = true ∧
      shFinal.eventBits.getLsbD 0 = true ∧
      shFinal.gpio.out.getLsbD 0 = true ∧
      (shFinal.fifos.get 0).pop.1 = 435#32 :=
  fiveCore_bioHw_nonvacuous.2.2.2

/-- Combined constructive non-vacuity witness pairing the `qBioBdma` load + APB readback + 4×
`qPicoRv32` projection and the 4× `1,426`-FF `CoreSlice` projection of
`fiveCore_bioHw_nonvacuous`. -/
theorem fiveCore_bioHw_and_coreSlice_nonvacuous :
    (let f0 := fiveCoreInitBioFullState fiveCoreDeadBeefInitRams
     let st100 := runBioBdmaClosedLoop f0 fiveCoreImemLoadTrace 100
     let sh0 : BioSharedState := { ({} : BioSharedState) with imems := imemsOfBioRams4 st100.rams }
     let shReady : BioSharedState := { sh0 with eventBits := sh0.eventBits ||| 2#24 }
     let shSeed : BioSharedState :=
       { shReady with fifos := shReady.fifos.set 0 ((shReady.fifos.get 0).push 10#32) }
     let qRst := PicoRv32State.ofQ (qPicoRv32.stepFn witnessQ0.toQ witnessRstInp.toQ).1
     (∀ (c : CoreId) (i : Nat) (hi : i < (bioProgWords c).length),
       (st100.rams c).mem (BitVec.ofNat 10 i) = (bioProgWords c)[i]) ∧
     bioOutApbxImem
       (stepBioBdmaClosedLoop (runBioBdmaClosedLoop f0 fiveCoreImemLoadTrace 105)
         (fiveCoreImemLoadTrace 105)).2 3 =
       { prdata := bioProg3Words[7]'(by decide), pready := 1#1, pslverr := 0#1 } ∧
     ∃ (K0a K0b K1 K2 K3 : Nat)
       (q0Ready q0Done q1Done q2Done q3Done : PicoRv32State)
       (sh1 sh2 sh3 shFinal : BioSharedState),
       runPicoCoreStream 0 qRst sh0 witnessSiliconEnvs witnessSiliconReadys 0 (1 + K0a) =
         (q0Ready, shReady) ∧
       runPicoCoreStream 0 q0Ready shSeed witnessSiliconEnvs witnessSiliconReadys (1 + K0a) K0b =
         (q0Done, sh1) ∧
       runPicoCoreStream 1 qRst sh1 witnessSiliconEnvs witnessSiliconReadys 0 (1 + K1) =
         (q1Done, sh2) ∧
       runPicoCoreStream 2 qRst sh2 witnessSiliconEnvs witnessSiliconReadys 0 (1 + K2) =
         (q2Done, sh3) ∧
       runPicoCoreStream 3 qRst sh3 witnessSiliconEnvs witnessSiliconReadys 0 (1 + K3) =
         (q3Done, shFinal) ∧
       shFinal.eventBits.getLsbD 1 = true ∧
       shFinal.eventBits.getLsbD 0 = true ∧
       shFinal.gpio.out.getLsbD 0 = true ∧
       (shFinal.fifos.get 0).pop.1 = 435#32) ∧
    (let f0 := fiveCoreInitBioFullState fiveCoreDeadBeefInitRams
     let st100 := runBioBdmaClosedLoop f0 fiveCoreImemLoadTrace 100
     let sh0 : BioSharedState := { ({} : BioSharedState) with imems := imemsOfBioRams4 st100.rams }
     let shReady : BioSharedState := { sh0 with eventBits := sh0.eventBits ||| 2#24 }
     let shSeed : BioSharedState :=
       { shReady with fifos := shReady.fifos.set 0 ((shReady.fifos.get 0).push 10#32) }
     let qRst := PicoRv32State.ofQ (qPicoRv32.stepFn witnessQ0.toQ witnessRstInp.toQ).1
     let sInit (c : CoreId) : CoreSliceLocalState :=
       { coreSt := qRst, pcSt := fiveCoreWitnessPcInit
       , imemSt := { undft_q := 0#32 }, ram := st100.rams c }
     ∃ (K0a K0b K1 K2 K3 : Nat)
       (s0Ready s0Done s1Done s2Done s3Done : CoreSliceLocalState)
       (sh1 sh2 sh3 shFinal : BioSharedState),
       runCoreSliceClosedLoop 0 (sInit 0) sh0 (fun _ => {}) 0 (1 + K0a) = (s0Ready, shReady) ∧
       runCoreSliceClosedLoop 0 s0Ready shSeed (fun _ => {}) (1 + K0a) K0b = (s0Done, sh1) ∧
       runCoreSliceClosedLoop 1 (sInit 1) sh1 (fun _ => {}) 0 (1 + K1) = (s1Done, sh2) ∧
       runCoreSliceClosedLoop 2 (sInit 2) sh2 (fun _ => {}) 0 (1 + K2) = (s2Done, sh3) ∧
       runCoreSliceClosedLoop 3 (sInit 3) sh3 (fun _ => {}) 0 (1 + K3) = (s3Done, shFinal) ∧
       shFinal.eventBits.getLsbD 1 = true ∧
       shFinal.eventBits.getLsbD 0 = true ∧
       shFinal.gpio.out.getLsbD 0 = true ∧
       (shFinal.fifos.get 0).pop.1 = 435#32) :=
  let h := fiveCore_bioHw_nonvacuous
  ⟨⟨h.1, h.2.1, h.2.2.1⟩, h.2.2.2⟩

/-! ## 6. Tier-0 Axiom Hygiene Guards (`<= std3`) -/

/--
info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.qPicoRv32_exec_fiveCore_core0'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms qPicoRv32_exec_fiveCore_core0

/--
info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.qPicoRv32_exec_fiveCore_core1'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms qPicoRv32_exec_fiveCore_core1

/--
info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.qPicoRv32_exec_fiveCore_core2'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms qPicoRv32_exec_fiveCore_core2

/--
info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.qPicoRv32_exec_fiveCore_core3'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms qPicoRv32_exec_fiveCore_core3

/--
info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.fiveCore_hw_imemLoad_and_all4_qPicoRv32_pipeline'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms fiveCore_hw_imemLoad_and_all4_qPicoRv32_pipeline

/--
info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.fiveCore_hw_imemLoad_and_all4_coreSlice_pipeline'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms fiveCore_hw_imemLoad_and_all4_coreSlice_pipeline

/--
info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.fiveCore_bioHw_nonvacuous'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms fiveCore_bioHw_nonvacuous

/--
info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.fiveCore_coreSlice_pipeline_nonvacuous'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms fiveCore_coreSlice_pipeline_nonvacuous

/--
info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.fiveCore_bioHw_and_coreSlice_nonvacuous'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms fiveCore_bioHw_and_coreSlice_nonvacuous

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore
