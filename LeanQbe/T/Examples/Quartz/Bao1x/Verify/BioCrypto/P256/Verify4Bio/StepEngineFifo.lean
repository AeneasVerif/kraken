/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify4Bio.StepEngineCore
import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa.Theorems

/-!
# FIFO/Event Step Lemmas & Straight-Line Block Execution (`P256.Verify4Bio.StepEngineFifo`)

Clean-op step lemmas for BIO FIFO & event micro-ops (`fifoPush`, `fifoPushZero`, `fifoPop`,
`fifoPopAdd`, `lwFifo`, `swFifo`, `evSet`, `evClr`) and the straight-line block lifter
`coreIoExec_of_megaBlock`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify4Bio

open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_1Bio
  (getSReg setSReg isSReg isWritableSReg getSReg_setSReg_same getSReg_setSReg_ne
   fifoReg regToFifoId? bv32_even_and_not1)
open Kraken.RISCV

@[expose] public section

/-! ## 1. FIFO & Event Register Helper Lemmas -/

theorem regToFifoId?_eq_some {r : Reg} {fid : FifoId}
    (h : regToFifoId? r = some fid) : r = fifoReg fid := by
  cases r <;> try cases h
  all_goals rfl

theorem fifoReg_props (fid : FifoId) :
    fifoReg fid ≠ .x0 ∧
    (fifoReg fid == .x0) = false ∧
    (some (fifoReg fid) == some .x30) = false ∧
    (fifoReg fid).toNat ≥ 16 ∧
    fifoMaskOfReg (fifoReg fid) = (1#4 <<< fid.val) := by
  match fid with
  | ⟨0, _⟩ => exact ⟨(fun h => by cases h), rfl, rfl, Nat.le_refl 16, rfl⟩
  | ⟨1, _⟩ => exact ⟨(fun h => by cases h), rfl, rfl, Nat.le_add_right 16 1, rfl⟩
  | ⟨2, _⟩ => exact ⟨(fun h => by cases h), rfl, rfl, Nat.le_add_right 16 2, rfl⟩
  | ⟨3, _⟩ => exact ⟨(fun h => by cases h), rfl, rfl, Nat.le_add_right 16 3, rfl⟩

theorem fifoReg_ne_sreg (fid : FifoId) {r : Reg} (hr : isSReg r = true) :
    fifoReg fid ≠ r := by
  match fid with
  | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ =>
    cases r <;> first | exact absurd hr (by decide) | exact fun h => by cases h

theorem firstEmptyFifo_single (sh : SSt) (fid : FifoId) :
    firstEmptyFifo sh (1#4 <<< fid.val) =
      if (sh.fifos.get fid).readable then none else some fid := by
  rcases sh with ⟨⟨f0, f1, f2, f3⟩, gp, ev, fev, im, ext, fi, irq⟩
  match fid with
  | ⟨0, _⟩ => cases h : f0.readable <;> simp [firstEmptyFifo, Vec4.get, h]
  | ⟨1, _⟩ => cases h : f1.readable <;> simp [firstEmptyFifo, Vec4.get, h]
  | ⟨2, _⟩ => cases h : f2.readable <;> simp [firstEmptyFifo, Vec4.get, h]
  | ⟨3, _⟩ => cases h : f3.readable <;> simp [firstEmptyFifo, Vec4.get, h]

theorem popMaskedFifos_single (sh : SSt) (fid : FifoId) :
    popMaskedFifos sh (1#4 <<< fid.val) =
      { sh with fifos := sh.fifos.set fid (sh.fifos.get fid).pop.2 } := by
  rcases sh with ⟨⟨f0, f1, f2, f3⟩, gp, ev, fev, im, ext, fi, irq⟩
  match fid with
  | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ =>
    simp [popMaskedFifos, Vec4.get, Vec4.set]

theorem checkWriteBlock_fifo (sh : SSt) (env : BioCoreEnv) (fid : FifoId) :
    checkWriteBlock sh env (fifoReg fid) =
      if (sh.fifos.get fid).writable then none else some (.fifoFull fid) := by
  match fid with
  | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ => rfl

theorem applyDeviceWrite_fifo (c : CSt) (sh : SSt) (fid : FifoId) (v : W32) :
    applyDeviceWrite c sh (fifoReg fid) v =
      (c, { sh with fifos := sh.fifos.set fid ((sh.fifos.get fid).push v) }) := by
  match fid with
  | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ => rfl

theorem readBioReg_fifo (cid : CoreId) (c : CSt) (sh : SSt) (env : BioCoreEnv) (fid : FifoId) :
    readBioReg cid c sh env (fifoReg fid) = (sh.fifos.get fid).peek := by
  match fid with
  | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ => rfl

theorem archEvalRegs_get_fifo_sreg (cid : CoreId) (c : CSt) (sh : SSt)
    (env : BioCoreEnv) {op : Operation} {r1 : Reg} {fid : FifoId}
    (hs : opSrcRegs op = (some r1, some (fifoReg fid))) (h1 : isSReg r1 = true) :
    (archEvalRegs cid c sh env op).get r1 = getSReg c r1 ∧
    (archEvalRegs cid c sh env op).get (fifoReg fid) = (sh.fifos.get fid).peek := by
  have ⟨hfne0, _, _, hfge, _⟩ := fifoReg_props fid
  have hne : fifoReg fid ≠ r1 := fifoReg_ne_sreg fid h1
  unfold archEvalRegs
  rw [hs]
  dsimp only
  simp only [hfge, ↓reduceIte, RegFile.get_set_same _ hfne0, readBioReg_fifo, and_true]
  rw [RegFile.get_set_of_ne _ hne]
  cases r1 <;> first
    | exact absurd h1 (by decide)
    | rfl
    | (dsimp only [Reg.toNat]; rw [if_pos (by decide), RegFile.get_set_same _ (by decide)]; rfl)

theorem archEvalRegs_get_fifo_1 (cid : CoreId) (c : CSt) (sh : SSt)
    (env : BioCoreEnv) {op : Operation} {fid : FifoId}
    (hs : opSrcRegs op = (some (fifoReg fid), none)) :
    (archEvalRegs cid c sh env op).get (fifoReg fid) = (sh.fifos.get fid).peek := by
  have ⟨hfne0, _, _, hfge, _⟩ := fifoReg_props fid
  unfold archEvalRegs
  rw [hs]
  dsimp only
  simp only [hfge, ↓reduceIte, RegFile.get_set_same _ hfne0, readBioReg_fifo]

/-! ## 2. Clean-Op Step Lemmas for FIFO & Event Ops -/

theorem stepCoreCleanOp_fifoPush_add (cid : CoreId) (c : CSt) (sh : SSt)
    (env : BioCoreEnv) (fid : FifoId) (rs : Reg) (sz : Nat) (hrs : isSReg rs = true) :
    let nextPc := ((c.pc &&& ~~~1#32) + w32 sz) &&& ~~~1#32
    stepCoreCleanOp cid c sh env (.ADD (fifoReg fid) .x0 rs) sz =
      if (sh.fifos.get fid).writable then
        ({ c with pc := nextPc },
         { sh with fifos := sh.fifos.set fid ((sh.fifos.get fid).push (getSReg c rs)) }, .stepped)
      else (c, sh, .blocked (.fifoFull fid)) := by
  have ⟨hfne0, hfbeq, _, _, _⟩ := fifoReg_props fid
  have hmr := sreg_no_fifo hrs
  have her := sreg_no_event hrs
  have hrb : checkArchReadBlock c sh (.ADD (fifoReg fid) .x0 rs) = none := by
    unfold checkArchReadBlock archFifoRdMask archEventRd
    dsimp only [opSrcRegs]
    simp only [hmr, her]
    rfl
  have ham : archFifoRdMask (.ADD (fifoReg fid) .x0 rs) = 0#4 := by
    unfold archFifoRdMask
    dsimp only [opSrcRegs]
    rw [hmr]
    rfl
  have hvol : archHasSideEffectOrVolatileRead (.ADD (fifoReg fid) .x0 rs) = false := by
    unfold archHasSideEffectOrVolatileRead
    rw [ham]
    dsimp only [opSrcRegs]
    cases rs <;> first | rfl | exact absurd hrs (by decide)
  have ⟨hg0, hgr⟩ :=
    archEvalRegs_get_sreg_2 cid c sh env (op := .ADD (fifoReg fid) .x0 rs) rfl rfl hrs
  unfold stepCoreCleanOp
  rw [hrb, ham, show popMaskedFifos sh 0#4 = sh from rfl]
  unfold execBioDatapathOp
  dsimp only [Operation.interp, MachineData.setReg, evalBioEffects, opArchRd, bioDestReg, isFenceOp]
  simp only [hfbeq, Bool.false_eq_true, ↓reduceIte, Option.map_some,
    RegFile.get_set_same _ hfne0 _, hg0, hgr, show getSReg c .x0 = 0#32 from rfl, BitVec.zero_add,
    checkWriteBlock_fifo, applyDeviceWrite_fifo, int64_setWidth32_zeroExtend,
    bv32_mask_not1_idem, hvol]
  cases (sh.fifos.get fid).writable <;> rfl

theorem stepCoreCleanOp_fifoPush_addi (cid : CoreId) (c : CSt) (sh : SSt)
    (env : BioCoreEnv) (fid : FifoId) (rs : Reg) (sz : Nat) (hrs : isSReg rs = true) :
    let nextPc := ((c.pc &&& ~~~1#32) + w32 sz) &&& ~~~1#32
    stepCoreCleanOp cid c sh env (.ADDI (fifoReg fid) rs (.int64 0)) sz =
      if (sh.fifos.get fid).writable then
        ({ c with pc := nextPc },
         { sh with fifos := sh.fifos.set fid ((sh.fifos.get fid).push (getSReg c rs)) }, .stepped)
      else (c, sh, .blocked (.fifoFull fid)) := by
  have ⟨hfne0, hfbeq, _, _, _⟩ := fifoReg_props fid
  have hmr := sreg_no_fifo hrs
  have her := sreg_no_event hrs
  have hrb : checkArchReadBlock c sh (.ADDI (fifoReg fid) rs (.int64 0)) = none := by
    unfold checkArchReadBlock archFifoRdMask archEventRd
    dsimp only [opSrcRegs]
    simp only [hmr, her]
    rfl
  have ham : archFifoRdMask (.ADDI (fifoReg fid) rs (.int64 0)) = 0#4 := by
    unfold archFifoRdMask
    dsimp only [opSrcRegs]
    rw [hmr]
    rfl
  have hvol : archHasSideEffectOrVolatileRead (.ADDI (fifoReg fid) rs (.int64 0)) = false := by
    unfold archHasSideEffectOrVolatileRead
    rw [ham]
    dsimp only [opSrcRegs]
    cases rs <;> first | rfl | exact absurd hrs (by decide)
  have hgr :=
    archEvalRegs_get_sreg_1 cid c sh env (op := .ADDI (fifoReg fid) rs (.int64 0)) rfl hrs
  unfold stepCoreCleanOp
  rw [hrb, ham, show popMaskedFifos sh 0#4 = sh from rfl]
  unfold execBioDatapathOp
  dsimp only [Operation.interp, MachineData.setReg, evalBioEffects, opArchRd, bioDestReg,
    ConstExpr.interp!, isFenceOp]
  simp only [hfbeq, Bool.false_eq_true, ↓reduceIte, Option.map_some,
    RegFile.get_set_same _ hfne0 _, hgr, show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl,
    BitVec.add_zero, checkWriteBlock_fifo, applyDeviceWrite_fifo, int64_setWidth32_zeroExtend,
    bv32_mask_not1_idem, hvol]
  cases (sh.fifos.get fid).writable <;> rfl

theorem stepCoreCleanOp_fifoPop_add (cid : CoreId) (c : CSt) (sh : SSt)
    (env : BioCoreEnv) (rd : Reg) (fid : FifoId) (sz : Nat) (hrd : isWritableSReg rd = true) :
    let nextPc := ((c.pc &&& ~~~1#32) + w32 sz) &&& ~~~1#32
    stepCoreCleanOp cid c sh env (.ADD rd .x0 (fifoReg fid)) sz =
      if (sh.fifos.get fid).readable then
        ({ setSReg c rd (sh.fifos.get fid).peek with pc := nextPc },
         { sh with fifos := sh.fifos.set fid (sh.fifos.get fid).pop.2 }, .stepped)
      else (c, sh, .blocked (.fifoEmpty fid)) := by
  have ⟨_, _, hfev, _, hfmask⟩ := fifoReg_props fid
  have hcw := sreg_no_wb (wsreg_isSReg hrd)
    { sh with fifos := sh.fifos.set fid (sh.fifos.get fid).pop.2 } env
  have hdw := sreg_applyDeviceWrite hrd c
    { sh with fifos := sh.fifos.set fid (sh.fifos.get fid).pop.2 }
  have hrd0 := wsreg_ne_x0 hrd
  have hrdne := wsreg_beq_x0_false hrd
  have ham : archFifoRdMask (.ADD rd .x0 (fifoReg fid)) = 1#4 <<< fid.val := by
    unfold archFifoRdMask
    dsimp only [opSrcRegs]
    rw [show fifoMaskOfReg .x0 = 0#4 from rfl, hfmask, BitVec.zero_or]
  have hrb : checkArchReadBlock c sh (.ADD rd .x0 (fifoReg fid)) =
      if (sh.fifos.get fid).readable then none else some (.fifoEmpty fid) := by
    unfold checkArchReadBlock archEventRd
    rw [ham, firstEmptyFifo_single]
    dsimp only [opSrcRegs]
    simp only [hfev]
    cases (sh.fifos.get fid).readable <;> rfl
  have ⟨hg0, hgf⟩ :=
    archEvalRegs_get_fifo_sreg cid c sh env (op := .ADD rd .x0 (fifoReg fid)) rfl rfl
  unfold stepCoreCleanOp
  rw [hrb, ham, popMaskedFifos_single]
  cases hr : (sh.fifos.get fid).readable
  · rfl
  · simp only [↓reduceIte]
    unfold execBioDatapathOp
    dsimp only [Operation.interp, MachineData.setReg, evalBioEffects, opArchRd, bioDestReg,
      isFenceOp]
    simp only [hrdne, Bool.false_eq_true, ↓reduceIte, Option.map_some,
      RegFile.get_set_same _ hrd0 _, hg0, hgf, show getSReg c .x0 = 0#32 from rfl,
      BitVec.zero_add, hcw, hdw, int64_setWidth32_zeroExtend, bv32_mask_not1_idem]

theorem stepCoreCleanOp_fifoPop_addi (cid : CoreId) (c : CSt) (sh : SSt)
    (env : BioCoreEnv) (rd : Reg) (fid : FifoId) (sz : Nat) (hrd : isWritableSReg rd = true) :
    let nextPc := ((c.pc &&& ~~~1#32) + w32 sz) &&& ~~~1#32
    stepCoreCleanOp cid c sh env (.ADDI rd (fifoReg fid) (.int64 0)) sz =
      if (sh.fifos.get fid).readable then
        ({ setSReg c rd (sh.fifos.get fid).peek with pc := nextPc },
         { sh with fifos := sh.fifos.set fid (sh.fifos.get fid).pop.2 }, .stepped)
      else (c, sh, .blocked (.fifoEmpty fid)) := by
  have ⟨_, _, hfev, _, hfmask⟩ := fifoReg_props fid
  have hcw := sreg_no_wb (wsreg_isSReg hrd)
    { sh with fifos := sh.fifos.set fid (sh.fifos.get fid).pop.2 } env
  have hdw := sreg_applyDeviceWrite hrd c
    { sh with fifos := sh.fifos.set fid (sh.fifos.get fid).pop.2 }
  have hrd0 := wsreg_ne_x0 hrd
  have hrdne := wsreg_beq_x0_false hrd
  have ham : archFifoRdMask (.ADDI rd (fifoReg fid) (.int64 0)) = 1#4 <<< fid.val := by
    unfold archFifoRdMask
    dsimp only [opSrcRegs]
    rw [hfmask, BitVec.or_zero]
  have hrb : checkArchReadBlock c sh (.ADDI rd (fifoReg fid) (.int64 0)) =
      if (sh.fifos.get fid).readable then none else some (.fifoEmpty fid) := by
    unfold checkArchReadBlock archEventRd
    rw [ham, firstEmptyFifo_single]
    dsimp only [opSrcRegs]
    simp only [hfev]
    cases (sh.fifos.get fid).readable <;> rfl
  have hgf :=
    archEvalRegs_get_fifo_1 cid c sh env (op := .ADDI rd (fifoReg fid) (.int64 0)) rfl
  unfold stepCoreCleanOp
  rw [hrb, ham, popMaskedFifos_single]
  cases hr : (sh.fifos.get fid).readable
  · rfl
  · simp only [↓reduceIte]
    unfold execBioDatapathOp
    dsimp only [Operation.interp, MachineData.setReg, evalBioEffects, opArchRd, bioDestReg,
      ConstExpr.interp!, isFenceOp]
    simp only [hrdne, Bool.false_eq_true, ↓reduceIte, Option.map_some,
      RegFile.get_set_same _ hrd0 _, hgf, show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl,
      BitVec.add_zero, hcw, hdw, int64_setWidth32_zeroExtend, bv32_mask_not1_idem]

theorem stepCoreCleanOp_fifoPopAdd (cid : CoreId) (c : CSt) (sh : SSt)
    (env : BioCoreEnv) (rd rs1 : Reg) (fid : FifoId) (sz : Nat)
    (hrd : isWritableSReg rd = true) (h1 : isSReg rs1 = true) :
    let nextPc := ((c.pc &&& ~~~1#32) + w32 sz) &&& ~~~1#32
    stepCoreCleanOp cid c sh env (.ADD rd rs1 (fifoReg fid)) sz =
      if (sh.fifos.get fid).readable then
        ({ setSReg c rd (getSReg c rs1 + (sh.fifos.get fid).peek) with pc := nextPc },
         { sh with fifos := sh.fifos.set fid (sh.fifos.get fid).pop.2 }, .stepped)
      else (c, sh, .blocked (.fifoEmpty fid)) := by
  have ⟨_, _, hfev, _, hfmask⟩ := fifoReg_props fid
  have hm1 := sreg_no_fifo h1
  have he1 := sreg_no_event h1
  have hcw := sreg_no_wb (wsreg_isSReg hrd)
    { sh with fifos := sh.fifos.set fid (sh.fifos.get fid).pop.2 } env
  have hdw := sreg_applyDeviceWrite hrd c
    { sh with fifos := sh.fifos.set fid (sh.fifos.get fid).pop.2 }
  have hrd0 := wsreg_ne_x0 hrd
  have hrdne := wsreg_beq_x0_false hrd
  have ham : archFifoRdMask (.ADD rd rs1 (fifoReg fid)) = 1#4 <<< fid.val := by
    unfold archFifoRdMask
    dsimp only [opSrcRegs]
    rw [hm1, hfmask, BitVec.zero_or]
  have hrb : checkArchReadBlock c sh (.ADD rd rs1 (fifoReg fid)) =
      if (sh.fifos.get fid).readable then none else some (.fifoEmpty fid) := by
    unfold checkArchReadBlock archEventRd
    rw [ham, firstEmptyFifo_single]
    dsimp only [opSrcRegs]
    simp only [he1, hfev]
    cases (sh.fifos.get fid).readable <;> rfl
  have ⟨hg1, hgf⟩ :=
    archEvalRegs_get_fifo_sreg cid c sh env (op := .ADD rd rs1 (fifoReg fid)) rfl h1
  unfold stepCoreCleanOp
  rw [hrb, ham, popMaskedFifos_single]
  cases hr : (sh.fifos.get fid).readable
  · rfl
  · simp only [↓reduceIte]
    unfold execBioDatapathOp
    dsimp only [Operation.interp, MachineData.setReg, evalBioEffects, opArchRd, bioDestReg,
      isFenceOp]
    simp only [hrdne, Bool.false_eq_true, ↓reduceIte, Option.map_some,
      RegFile.get_set_same _ hrd0 _, hg1, hgf, hcw, hdw, int64_setWidth32_zeroExtend,
      bv32_mask_not1_idem]

theorem stepCoreCleanOp_lwFifo (cid : CoreId) (c : CSt) (sh : SSt)
    (env : BioCoreEnv) (fid : FifoId) (base : Reg) (ofs : Int64) (sz : Nat)
    (hb : isSReg base = true)
    (hloc : isLocalWordAddr (getSReg c base + ofs.toBitVec.setWidth 32)) :
    let nextPc := ((c.pc &&& ~~~1#32) + w32 sz) &&& ~~~1#32
    let addr := getSReg c base + ofs.toBitVec.setWidth 32
    let v := (sh.imems.get cid).readWord (addr.extractLsb' 2 10)
    stepCoreCleanOp cid c sh env (.LW (fifoReg fid) ⟨base, .int64 ofs⟩) sz =
      if (sh.fifos.get fid).writable then
        ({ c with pc := nextPc },
         { sh with fifos := sh.fifos.set fid ((sh.fifos.get fid).push v) }, .stepped)
      else
        ({ c with pendingWb := some { rd := fifoReg fid, wdata := v, nextPc := nextPc } },
         sh, .blockedWriteback (.fifoFull fid)) := by
  have ⟨hfne0, hfbeq, _, _, _⟩ := fifoReg_props fid
  have hmb := sreg_no_fifo hb
  have heb := sreg_no_event hb
  have hrb : checkArchReadBlock c sh (.LW (fifoReg fid) ⟨base, .int64 ofs⟩) = none := by
    unfold checkArchReadBlock archFifoRdMask archEventRd
    dsimp only [opSrcRegs]
    simp only [hmb, heb]
    rfl
  have ham : archFifoRdMask (.LW (fifoReg fid) ⟨base, .int64 ofs⟩) = 0#4 := by
    unfold archFifoRdMask
    dsimp only [opSrcRegs]
    rw [hmb]
    rfl
  have hvol : archHasSideEffectOrVolatileRead (.LW (fifoReg fid) ⟨base, .int64 ofs⟩) = true := by
    unfold archHasSideEffectOrVolatileRead
    simp [isLoadOp]
  have hgb :=
    archEvalRegs_get_sreg_1 cid c sh env (op := .LW (fifoReg fid) ⟨base, .int64 ofs⟩) rfl hb
  have hal := isAligned_W32_of_mod4 hloc.2
  unfold stepCoreCleanOp
  rw [hrb, ham, show popMaskedFifos sh 0#4 = sh from rfl]
  unfold execBioDatapathOp
  dsimp only [Operation.interp, MemExpr.eval, ConstExpr.interp!, MachineData.setReg,
    MachineData.load, Config.bits, Xlen.bits, MemWidth.bytes, MemWidth.bits,
    opArchRd, bioDestReg, isFenceOp]
  simp only [hgb, hal, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rw [evalBioEffects_require_r cid, mem_loadInt_empty_4]
  dsimp only [evalBioEffects, MachineData.setReg]
  simp only [show (4 == 1) = false from rfl, show (4 == 2) = false from rfl,
    Bool.false_eq_true, ↓reduceIte, BitVec.setWidth_eq, ofBytes_toBytes_32, BitVec.signExtend_eq,
    bioReadWord32_of_local cid hloc.1, hfbeq, Option.map_some, RegFile.get_set_same _ hfne0 _,
    checkWriteBlock_fifo, applyDeviceWrite_fifo, int64_setWidth32_zeroExtend,
    bv32_mask_not1_idem, hvol]
  cases (sh.fifos.get fid).writable <;> rfl

theorem stepCoreCleanOp_swFifo (cid : CoreId) (c : CSt) (sh : SSt)
    (env : BioCoreEnv) (fid : FifoId) (base : Reg) (ofs : Int64) (sz : Nat)
    (hb : isSReg base = true)
    (hloc : isLocalWordAddr (getSReg c base + ofs.toBitVec.setWidth 32)) :
    let nextPc := ((c.pc &&& ~~~1#32) + w32 sz) &&& ~~~1#32
    let addr := getSReg c base + ofs.toBitVec.setWidth 32
    let im' := (sh.imems.get cid).writeWord (addr.extractLsb' 2 10) (sh.fifos.get fid).peek
    stepCoreCleanOp cid c sh env (.SW (fifoReg fid) ⟨base, .int64 ofs⟩) sz =
      if (sh.fifos.get fid).readable then
        ({ c with pc := nextPc },
         { sh with
           imems := sh.imems.set cid im',
           fifos := sh.fifos.set fid (sh.fifos.get fid).pop.2 }, .stepped)
      else (c, sh, .blocked (.fifoEmpty fid)) := by
  have ⟨_, _, hfev, _, hfmask⟩ := fifoReg_props fid
  have hmb := sreg_no_fifo hb
  have heb := sreg_no_event hb
  have ham : archFifoRdMask (.SW (fifoReg fid) ⟨base, .int64 ofs⟩) = 1#4 <<< fid.val := by
    unfold archFifoRdMask
    dsimp only [opSrcRegs]
    rw [hmb, hfmask, BitVec.zero_or]
  have hrb : checkArchReadBlock c sh (.SW (fifoReg fid) ⟨base, .int64 ofs⟩) =
      if (sh.fifos.get fid).readable then none else some (.fifoEmpty fid) := by
    unfold checkArchReadBlock archEventRd
    rw [ham, firstEmptyFifo_single]
    dsimp only [opSrcRegs]
    simp only [heb, hfev]
    cases (sh.fifos.get fid).readable <;> rfl
  have ⟨hgb, hgf⟩ :=
    archEvalRegs_get_fifo_sreg cid c sh env (op := .SW (fifoReg fid) ⟨base, .int64 ofs⟩) rfl hb
  have hal := isAligned_W32_of_mod4 hloc.2
  unfold stepCoreCleanOp
  rw [hrb, ham, popMaskedFifos_single]
  cases hr : (sh.fifos.get fid).readable
  · rfl
  · simp only [↓reduceIte]
    unfold execBioDatapathOp
    dsimp only [Operation.interp, MemExpr.eval, ConstExpr.interp!, MachineData.store,
      Config.bits, Xlen.bits, MemWidth.bytes, MemWidth.bits, opArchRd, bioDestReg, isFenceOp]
    simp only [hgb, hgf, hal, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [evalBioEffects_require_w cid, mem_loadInt_empty_4]
    dsimp only [evalBioEffects]
    rw [Int.toBytes_length]
    simp only [show (4 == 1) = false from rfl, show (4 == 2) = false from rfl,
      Bool.false_eq_true, ↓reduceIte, ofBytes_toBytes_32, BitVec.setWidth_eq,
      bioWriteWord32_of_local cid _ hloc.1, int64_setWidth32_zeroExtend, bv32_mask_not1_idem]

theorem stepCoreCleanOp_evSet (cid : CoreId) (c : CSt) (sh : SSt)
    (env : BioCoreEnv) (rs : Reg) (sz : Nat) (hrs : isSReg rs = true) :
    let nextPc := ((c.pc &&& ~~~1#32) + w32 sz) &&& ~~~1#32
    stepCoreCleanOp cid c sh env (.ADD .x28 .x0 rs) sz =
      ({ c with pc := nextPc },
       { sh with eventBits := sh.eventBits ||| (getSReg c rs).extractLsb' 0 24 }, .stepped) := by
  have hmr := sreg_no_fifo hrs
  have her := sreg_no_event hrs
  have hrb : checkArchReadBlock c sh (.ADD .x28 .x0 rs) = none := by
    unfold checkArchReadBlock archFifoRdMask archEventRd
    dsimp only [opSrcRegs]
    simp only [hmr, her]
    rfl
  have ham : archFifoRdMask (.ADD .x28 .x0 rs) = 0#4 := by
    unfold archFifoRdMask
    dsimp only [opSrcRegs]
    rw [hmr]
    rfl
  have ⟨hg0, hgr⟩ :=
    archEvalRegs_get_sreg_2 cid c sh env (op := .ADD .x28 .x0 rs) rfl rfl hrs
  unfold stepCoreCleanOp
  rw [hrb, ham, show popMaskedFifos sh 0#4 = sh from rfl]
  unfold execBioDatapathOp
  dsimp only [Operation.interp, MachineData.setReg, evalBioEffects, opArchRd, bioDestReg, isFenceOp]
  simp only [show (Reg.x28 == Reg.x0) = false from rfl, Bool.false_eq_true, ↓reduceIte,
    Option.map_some, RegFile.get_set_same _ (by decide : Reg.x28 ≠ .x0) _, hg0, hgr,
    show getSReg c .x0 = 0#32 from rfl, BitVec.zero_add,
    show checkWriteBlock sh env .x28 = none from rfl,
    show ∀ v, applyDeviceWrite c sh .x28 v =
      (c, { sh with eventBits := sh.eventBits ||| v.extractLsb' 0 24 }) from fun _ => rfl,
    int64_setWidth32_zeroExtend, bv32_mask_not1_idem]

theorem stepCoreCleanOp_evClr (cid : CoreId) (c : CSt) (sh : SSt)
    (env : BioCoreEnv) (rs : Reg) (sz : Nat) (hrs : isSReg rs = true) :
    let nextPc := ((c.pc &&& ~~~1#32) + w32 sz) &&& ~~~1#32
    stepCoreCleanOp cid c sh env (.ADD .x29 .x0 rs) sz =
      ({ c with pc := nextPc },
       { sh with eventBits := sh.eventBits &&& ~~~((getSReg c rs).extractLsb' 0 24) },
       .stepped) := by
  have hmr := sreg_no_fifo hrs
  have her := sreg_no_event hrs
  have hrb : checkArchReadBlock c sh (.ADD .x29 .x0 rs) = none := by
    unfold checkArchReadBlock archFifoRdMask archEventRd
    dsimp only [opSrcRegs]
    simp only [hmr, her]
    rfl
  have ham : archFifoRdMask (.ADD .x29 .x0 rs) = 0#4 := by
    unfold archFifoRdMask
    dsimp only [opSrcRegs]
    rw [hmr]
    rfl
  have ⟨hg0, hgr⟩ :=
    archEvalRegs_get_sreg_2 cid c sh env (op := .ADD .x29 .x0 rs) rfl rfl hrs
  unfold stepCoreCleanOp
  rw [hrb, ham, show popMaskedFifos sh 0#4 = sh from rfl]
  unfold execBioDatapathOp
  dsimp only [Operation.interp, MachineData.setReg, evalBioEffects, opArchRd, bioDestReg, isFenceOp]
  simp only [show (Reg.x29 == Reg.x0) = false from rfl, Bool.false_eq_true, ↓reduceIte,
    Option.map_some, RegFile.get_set_same _ (by decide : Reg.x29 ≠ .x0) _, hg0, hgr,
    show getSReg c .x0 = 0#32 from rfl, BitVec.zero_add,
    show checkWriteBlock sh env .x29 = none from rfl,
    show ∀ v, applyDeviceWrite c sh .x29 v =
      (c, { sh with eventBits := sh.eventBits &&& ~~~(v.extractLsb' 0 24) }) from fun _ => rfl,
    int64_setWidth32_zeroExtend, bv32_mask_not1_idem]

theorem fifoPushLatched_of_pendingWb {cid : CoreId} {c : CSt} {im : Imem}
    {fid : FifoId} {v nextPc : W32} (hnt : c.trapped = false) (hnp : c.pendingWb = none) :
    FifoPushLatched cid fid v
      { c with pendingWb := some { rd := fifoReg fid, wdata := v, nextPc := nextPc } }
      im (fun c1 im1 => c1 = { c with pc := nextPc } ∧ im1 = im) := by
  let cwb : CSt := { c with pendingWb := some { rd := fifoReg fid, wdata := v, nextPc := nextPc } }
  have hnq : ∀ sh, NoQuantumAccess cid cwb sh := fun sh => by
    unfold NoQuantumAccess isWaitingQuantum stepCore
    simp only [cwb, hnt, Bool.false_eq_true, ↓reduceIte, checkWriteBlock_fifo]
    cases (sh.fifos.get fid).writable <;> rfl
  have hng : ∀ sh, NoGpioAccess cid cwb sh := fun sh => by
    unfold NoGpioAccess
    simp only [cwb, hnt, Bool.false_eq_true, ↓reduceIte]
    match fid with
    | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ =>
      exact ⟨(fun h => by cases h), (fun h => by cases h), (fun h => by cases h),
        (fun h => by cases h), (fun h => by cases h)⟩
  refine ⟨hnt, fun sh _ => ⟨hnq sh, hng sh, fun hnw env => ?_, fun hw env => ?_⟩⟩
  · unfold stepCore
    simp only [hnt, Bool.false_eq_true, ↓reduceIte, checkWriteBlock_fifo, hnw]
  · refine ⟨{ c with pc := nextPc }, ?_, rfl, rfl⟩
    unfold stepCore
    simp only [hnt, Bool.false_eq_true, ↓reduceIte, checkWriteBlock_fifo, hw,
      applyDeviceWrite_fifo]
    rcases c with ⟨r, pc, tr, pwb, gm, em⟩
    cases hnp
    rfl

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify4Bio
