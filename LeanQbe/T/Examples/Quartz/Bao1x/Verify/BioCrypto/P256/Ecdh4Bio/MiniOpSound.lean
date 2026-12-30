/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh4Bio.StepBlockSound
import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa.Theorems
import LeanQbe.T.OpsLemmas

/-!
# Layer-B Clean-Step Rules for `MiniOp4` (`Ecdh4Bio.MiniOpSound`)

Proves `stepCoreCleanOp` laws for every straight-line `MiniOp4` instruction (RV32IMC+Zmmul
ALU/mem, FIFO push/pop, direct ALU FIFO pop `addFifoPop` for `fe_mul2`, and event set/clear).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh4Bio

open Kraken.RISCV
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.OnlineS
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_1Bio
  (getSReg setSReg isSReg isWritableSReg fifoReg regToFifoId? bv32_even_and_not1)

@[expose] public section

/-! ## 1. Auxiliary Lemmas -/

private theorem bv32_extractLsb24_eq_setWidth24 (x : BitVec 32) :
    x.extractLsb' 0 24 = x.setWidth 24 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [hi]

private theorem mem_loadInt_empty_4 (addr : BitVec 32) :
    Mem.loadInt (∅ : Mem 32) addr 4 = none := by
  rw [LeanQbe.T.mem_loadInt_def, LeanQbe.T.mem_loadBytes_def]
  simp [List.range, List.range.loop, Std.ExtHashMap.get?_eq_getElem?]

theorem bioDecode_size_2_or_4 {lo : BitVec 16} {full : BitVec 32} {d : DecodedBioInstr}
    (h : bioDecode lo full = some d) : d.size = 2 ∨ d.size = 4 := by
  unfold bioDecode at h
  split at h
  · cases h32 : decode32 .RV32 full
    · rw [h32] at h
      cases h
    · rw [h32] at h
      dsimp only at h
      split at h
      · cases h
      · cases h
        exact .inr rfl
  · cases h16 : decode16 .RV32 lo
    · rw [h16] at h
      cases h
    · rw [h16] at h
      dsimp only at h
      split at h
      · cases h
      · cases h
        exact .inl rfl

theorem regToFifoId?_some_eq {r : Reg} {fid : FifoId} (h : regToFifoId? r = some fid) :
    r = fifoReg fid := by
  cases r <;> cases h <;> rfl

private theorem fifo_checkWriteBlock_none (sh : BioSharedState) (env : BioCoreEnv) (fid : FifoId)
    (hw : (sh.fifos.get fid).writable = true) :
    checkWriteBlock sh env (fifoReg fid) = none := by
  rcases fin4_cases fid with rfl | rfl | rfl | rfl <;> simp [fifoReg, checkWriteBlock, hw]

private theorem fifo_checkWriteBlock_full (sh : BioSharedState) (env : BioCoreEnv) (fid : FifoId)
    (hw : (sh.fifos.get fid).writable = false) :
    checkWriteBlock sh env (fifoReg fid) = some (.fifoFull fid) := by
  rcases fin4_cases fid with rfl | rfl | rfl | rfl <;> simp [fifoReg, checkWriteBlock, hw]

private theorem fifo_applyDeviceWrite (c : BioCoreState) (sh : BioSharedState) (fid : FifoId)
    (w : BitVec 32) :
    applyDeviceWrite c sh (fifoReg fid) w =
      (c, { sh with fifos := sh.fifos.set fid ((sh.fifos.get fid).push w) }) := by
  rcases fin4_cases fid with rfl | rfl | rfl | rfl <;> rfl

private theorem fifoReg_ne_x0 (fid : FifoId) : fifoReg fid ≠ .x0 := by
  rcases fin4_cases fid with rfl | rfl | rfl | rfl <;> decide

private theorem fifoReg_beq_x0 (fid : FifoId) : (fifoReg fid == .x0) = false := by
  rcases fin4_cases fid with rfl | rfl | rfl | rfl <;> rfl

private theorem sreg_not_volatile {r : Reg} (hr : isSReg r = true) :
    isVolatileOrSideEffectReg r = false := by
  cases r <;> first | rfl | exact absurd hr (by decide)

theorem setSReg_trapped (c : BioCoreState) (r : Reg) (v : BitVec 32) :
    (setSReg c r v).trapped = c.trapped := by
  cases r <;> rfl

theorem setSReg_pendingWb (c : BioCoreState) (r : Reg) (v : BitVec 32) :
    (setSReg c r v).pendingWb = c.pendingWb := by
  cases r <;> rfl

theorem bv32_nextPc_ofNat (pc sz : Nat) (heven : pc % 2 = 0)
    (hsz : sz = 2 ∨ sz = 4) (hlt : pc < 0x1000) :
    ((BitVec.ofNat 32 pc &&& ~~~1#32) + BitVec.ofNat 32 sz) &&& ~~~1#32 =
      BitVec.ofNat 32 pc + BitVec.ofNat 32 sz := by
  have h1 := bv32_even_and_not1 heven (by omega)
  have h2 : BitVec.ofNat 32 pc + BitVec.ofNat 32 sz = BitVec.ofNat 32 (pc + sz) := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_add]
  rw [h1, h2]
  exact bv32_even_and_not1 (by omega) (by omega)

theorem imem_writeWord_stack_frame (cid : CoreId) (im : Imem) {addr : BitVec 32}
    (hstk : isCoreStackAddr cid addr) (v : BitVec 32) :
    imemAgreeOutside im (im.writeWord (addr.extractLsb' 2 10) v) (coreStackWord cid) 1024 := by
  intro w hw hdisj
  have hwa : (addr.extractLsb' 2 10).toNat = addr.toNat / 4 := by
    simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
    have := hstk.2.1
    omega
  have hge : coreStackWord cid ≤ (addr.extractLsb' 2 10).toNat := by
    have := hstk.1
    unfold coreStackWord coreStackBase at *
    rcases fin4_cases cid with rfl | rfl | rfl | rfl <;> omega
  have hne : BitVec.ofNat 10 w ≠ addr.extractLsb' 2 10 := by
    intro heq
    have hto := congrArg BitVec.toNat heq
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : w < 1024)] at hto
    omega
  exact WordMem.readWord_writeWord_ne im hne.symm v

theorem coreImemLoaded_of_stackWrite (cid : CoreId) {im : Imem}
    (hload : coreImemLoaded cid im) {addr : BitVec 32} (hstk : isCoreStackAddr cid addr)
    (v : BitVec 32) :
    coreImemLoaded cid (im.writeWord (addr.extractLsb' 2 10) v) := by
  have hag := imem_writeWord_stack_frame cid im hstk v
  intro j hj
  have htb : (coreHwLen cid + 1) / 2 ≤ coreStackWord cid := by
    rcases fin4_cases cid with rfl | rfl | rfl | rfl <;> decide
  have hltw : j / 2 < coreStackWord cid := by omega
  rw [hag (j / 2) (by have := coreStackWord_lt_1024 cid; omega) (.inl hltw)]
  exact hload j hj

private theorem fifo_checkRead_empty (c : BioCoreState) (sh : BioSharedState) (fid : FifoId)
    {op : Operation} (hfm : archFifoRdMask op = fifoMaskOfReg (fifoReg fid))
    (hempty : (sh.fifos.get fid).readable = false) :
    checkArchReadBlock c sh op = some (.fifoEmpty fid) := by
  unfold checkArchReadBlock
  rw [hfm]
  rcases fin4_cases fid with rfl | rfl | rfl | rfl <;>
    simp [firstEmptyFifo, fifoReg, fifoMaskOfReg, hempty]

private theorem fifo_checkRead_ok (c : BioCoreState) (sh : BioSharedState) (fid : FifoId)
    {op : Operation} (hfm : archFifoRdMask op = fifoMaskOfReg (fifoReg fid))
    (hev : archEventRd op = false) (hr : (sh.fifos.get fid).readable = true) :
    checkArchReadBlock c sh op = none ∧
    popMaskedFifos sh (archFifoRdMask op) =
      { sh with fifos := sh.fifos.set fid (sh.fifos.get fid).pop.2 } := by
  unfold checkArchReadBlock popMaskedFifos
  rw [hfm, hev]
  rcases fin4_cases fid with rfl | rfl | rfl | rfl <;>
    exact ⟨by simp [firstEmptyFifo, fifoReg, fifoMaskOfReg, hr],
           by simp [fifoReg, fifoMaskOfReg]⟩

/-! ## 2. Clean-Step Rules for Every `MiniOp4` -/

def mkBinOp4 : BinOp4 → Reg → Reg → Reg → Operation
  | .add,    rd, r1, r2 => .ADD rd r1 r2
  | .sub,    rd, r1, r2 => .SUB rd r1 r2
  | .xor,    rd, r1, r2 => .XOR rd r1 r2
  | .and,    rd, r1, r2 => .AND rd r1 r2
  | .or,     rd, r1, r2 => .OR rd r1 r2
  | .sltu,   rd, r1, r2 => .SLTU rd r1 r2
  | .sll,    rd, r1, r2 => .SLL rd r1 r2
  | .srl,    rd, r1, r2 => .SRL rd r1 r2
  | .mul,    rd, r1, r2 => .MUL rd r1 r2
  | .mulh,   rd, r1, r2 => .MULH rd r1 r2
  | .mulhsu, rd, r1, r2 => .MULHSU rd r1 r2
  | .mulhu,  rd, r1, r2 => .MULHU rd r1 r2

theorem stepClean_nop {cid : CoreId} {c : BioCoreState} {sh : BioSharedState}
    {env : BioCoreEnv} {sz : Nat} :
    stepCoreCleanOp cid c sh env (.ADDI .x0 .x0 (.int64 0)) sz =
      ({ c with pc := ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 sz) &&& ~~~1#32 }, sh, .stepped) := by
  have ⟨hrb, hpop⟩ := checkArchReadBlock_sreg1 c sh (op := .ADDI .x0 .x0 (.int64 0)) rfl rfl
  unfold stepCoreCleanOp
  rw [hrb, hpop]
  unfold execBioDatapathOp
  dsimp only [Operation.interp, ConstExpr.interp!, MachineData.setReg, evalBioEffects,
    opArchRd, bioDestReg, isFenceOp, Config.bits, Xlen.bits]
  simp only [show (Reg.x0 == Reg.x0) = true from rfl, ↓reduceIte, Option.map_none,
    int64_setWidth32_zeroExtend, bv32_mask_not1_idem]

theorem stepClean_bin {cid : CoreId} {c : BioCoreState} {sh : BioSharedState}
    {env : BioCoreEnv} {bop : BinOp4} {rd rs1 rs2 : Reg} {sz : Nat}
    (hrd : isWritableSReg rd = true) (h1 : isSReg rs1 = true) (h2 : isSReg rs2 = true) :
    let nextPc := ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 sz) &&& ~~~1#32
    stepCoreCleanOp cid c sh env (mkBinOp4 bop rd rs1 rs2) sz =
      ({ setSReg c rd (evalBinOp4 bop (getSReg c rs1) (getSReg c rs2)) with pc := nextPc },
       sh, .stepped) := by
  have hs : opSrcRegs (mkBinOp4 bop rd rs1 rs2) = (some rs1, some rs2) := by cases bop <;> rfl
  have ⟨hrb, hpop⟩ := checkArchReadBlock_sreg2 c sh hs h1 h2
  have ⟨hg1, hg2⟩ := archEvalRegs_get_sreg_2 cid c sh env hs h1 h2
  have hcw := wsreg_checkWriteBlock sh env hrd
  have hdw := wsreg_applyDeviceWrite c sh hrd
  have hrd0 := wsreg_ne_x0 hrd
  have hrdne := wsreg_beq_x0_false hrd
  unfold stepCoreCleanOp
  rw [hrb, hpop]
  cases bop <;> (
    unfold mkBinOp4 at hg1 hg2 ⊢
    unfold execBioDatapathOp
    dsimp only [Operation.interp, MachineData.setReg, evalBioEffects, opArchRd, bioDestReg,
      Config.hasM, Config.rv32imc, Config.bits, Xlen.bits, evalBinOp4, isFenceOp]
    simp only [hrdne, Bool.false_eq_true, ↓reduceIte, Option.map_some,
      RegFile.get_set_same _ hrd0 _, hg1, hg2, hcw, hdw, int64_setWidth32_zeroExtend,
      bv32_mask_not1_idem])

theorem stepClean_imm {cid : CoreId} {c : BioCoreState} {sh : BioSharedState}
    {env : BioCoreEnv} {iop : ImmOp4} {rd rs1 : Reg} {v : Int64} {sz : Nat} {op : Operation}
    (hop : match iop with
      | .addi => op = .ADDI rd rs1 (.int64 v)
      | .andi => op = .ANDI rd rs1 (.int64 v)
      | .xori => op = .XORI rd rs1 (.int64 v)
      | .sltiu => op = .SLTIU rd rs1 (.int64 v)
      | .slli => ∃ n : Nat, n < 32 ∧ v = Int64.ofNat n ∧ op = .SLLI rd rs1 n
      | .srli => ∃ n : Nat, n < 32 ∧ v = Int64.ofNat n ∧ op = .SRLI rd rs1 n
      | .srai => ∃ n : Nat, n < 32 ∧ v = Int64.ofNat n ∧ op = .SRAI rd rs1 n
      | .lui => rs1 = .x0 ∧ op = .LUI rd (.int64 v)
      | .auipc => rs1 = .x0 ∧ op = .AUIPC rd (.int64 v))
    (hrd : isWritableSReg rd = true) (h1 : isSReg rs1 = true)
    (hpcEven : c.pc &&& ~~~1#32 = c.pc) :
    let nextPc := ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 sz) &&& ~~~1#32
    stepCoreCleanOp cid c sh env op sz =
      ({ setSReg c rd (evalImmOp4 c.pc iop (getSReg c rs1) v) with pc := nextPc },
       sh, .stepped) := by
  have hcw := wsreg_checkWriteBlock sh env hrd
  have hdw := wsreg_applyDeviceWrite c sh hrd
  have hrd0 := wsreg_ne_x0 hrd
  have hrdne := wsreg_beq_x0_false hrd
  cases iop with
  | addi | andi | xori | sltiu =>
    have ⟨hrb, hpop⟩ := checkArchReadBlock_sreg1 c sh (op := op) (by rw [hop]; rfl) h1
    have hg1 := archEvalRegs_get_sreg_1 cid c sh env (op := op) (by rw [hop]; rfl) h1
    unfold stepCoreCleanOp
    rw [hrb, hpop]
    subst hop
    unfold execBioDatapathOp
    dsimp only [Operation.interp, MachineData.setReg, evalBioEffects, opArchRd, bioDestReg,
      ConstExpr.interp!, Config.bits, Xlen.bits, evalImmOp4, isFenceOp]
    simp only [hrdne, Bool.false_eq_true, ↓reduceIte, Option.map_some,
      RegFile.get_set_same _ hrd0 _, hg1, hcw, hdw, int64_setWidth32_zeroExtend,
      bv32_mask_not1_idem]
  | slli | srli | srai =>
    rcases hop with ⟨n, hn, rfl, hop'⟩
    have hnat : (Int64.ofNat n).toBitVec.toNat = n := by
      simp [Nat.mod_eq_of_lt (by omega : n < 2 ^ 64)]
    have ⟨hrb, hpop⟩ := checkArchReadBlock_sreg1 c sh (op := op) (by rw [hop']; rfl) h1
    have hg1 := archEvalRegs_get_sreg_1 cid c sh env (op := op) (by rw [hop']; rfl) h1
    unfold stepCoreCleanOp
    rw [hrb, hpop]
    subst hop'
    unfold execBioDatapathOp
    dsimp only [Operation.interp, MachineData.setReg, evalBioEffects, opArchRd, bioDestReg,
      Config.bits, Xlen.bits, evalImmOp4, isFenceOp]
    rw [show decide (n < 32) = true from decide_eq_true hn]
    dsimp only [MachineData.setReg, evalBioEffects]
    simp only [hrdne, Bool.false_eq_true, ↓reduceIte, Option.map_some,
      RegFile.get_set_same _ hrd0 _, hg1, hnat, hcw, hdw, int64_setWidth32_zeroExtend,
      bv32_mask_not1_idem]
  | lui =>
    rcases hop with ⟨rfl, rfl⟩
    have ⟨hrb, hpop⟩ := checkArchReadBlock_none c sh (op := .LUI rd (.int64 v)) rfl
    unfold stepCoreCleanOp
    rw [hrb, hpop]
    unfold execBioDatapathOp
    dsimp only [Operation.interp, MachineData.setReg, evalBioEffects, opArchRd, bioDestReg,
      ConstExpr.interp!, Config.bits, Xlen.bits, evalImmOp4, isFenceOp]
    simp only [hrdne, Bool.false_eq_true, ↓reduceIte, Option.map_some,
      RegFile.get_set_same _ hrd0 _, BitVec.signExtend_eq, hcw, hdw, int64_setWidth32_zeroExtend,
      bv32_mask_not1_idem]
  | auipc =>
    rcases hop with ⟨rfl, rfl⟩
    have ⟨hrb, hpop⟩ := checkArchReadBlock_none c sh (op := .AUIPC rd (.int64 v)) rfl
    unfold stepCoreCleanOp
    rw [hrb, hpop]
    unfold execBioDatapathOp
    dsimp only [Operation.interp, MachineData.setReg, evalBioEffects, opArchRd, bioDestReg,
      ConstExpr.interp!, Config.bits, Xlen.bits, evalImmOp4, isFenceOp]
    simp only [hrdne, Bool.false_eq_true, ↓reduceIte, Option.map_some,
      RegFile.get_set_same _ hrd0 _, BitVec.signExtend_eq, hcw, hdw, int64_setWidth32_zeroExtend,
      bv32_mask_not1_idem, hpcEven]

theorem stepClean_lw {cid : CoreId} {c : BioCoreState} {sh : BioSharedState}
    {env : BioCoreEnv} {rd base : Reg} {ofs : Int64} {sz : Nat}
    (hrd : isWritableSReg rd = true) (hb : isSReg base = true)
    (hloc : isLocalWordAddr (getSReg c base + ofs.toBitVec.setWidth 32)) :
    let nextPc := ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 sz) &&& ~~~1#32
    let addr := getSReg c base + ofs.toBitVec.setWidth 32
    stepCoreCleanOp cid c sh env (.LW rd ⟨base, .int64 ofs⟩) sz =
      ({ setSReg c rd ((sh.imems.get cid).readWord (addr.extractLsb' 2 10)) with pc := nextPc },
       sh, .stepped) := by
  have ⟨hrb, hpop⟩ := checkArchReadBlock_sreg1 c sh (op := .LW rd ⟨base, .int64 ofs⟩) rfl hb
  have hg1 := archEvalRegs_get_sreg_1 cid c sh env (op := .LW rd ⟨base, .int64 ofs⟩) rfl hb
  have hcw := wsreg_checkWriteBlock sh env hrd
  have hdw := wsreg_applyDeviceWrite c sh hrd
  have hrd0 := wsreg_ne_x0 hrd
  have hrdne := wsreg_beq_x0_false hrd
  have hal := isAligned_W32_of_mod4 hloc.2
  unfold stepCoreCleanOp
  rw [hrb, hpop]
  unfold execBioDatapathOp
  dsimp only [Operation.interp, MemExpr.eval, ConstExpr.interp!, MachineData.load,
    MachineData.setReg, evalBioEffects, opArchRd, bioDestReg, Config.bits, Xlen.bits,
    MemWidth.bytes, MemWidth.bits, isFenceOp]
  simp only [hg1, hal, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rw [evalBioEffects_require_r, mem_loadInt_empty_4]
  dsimp only [evalBioEffects, MachineData.setReg]
  simp only [show (32 == 8) = false from rfl, show (32 == 16) = false from rfl,
    Bool.false_eq_true, ↓reduceIte, BitVec.setWidth_eq, BitVec.signExtend_eq, hrdne,
    Option.map_some, RegFile.get_set_same _ hrd0 _, bioReadWord32_of_local cid hloc.1,
    hcw, hdw, int64_setWidth32_zeroExtend, bv32_mask_not1_idem]

theorem stepClean_sw {cid : CoreId} {c : BioCoreState} {sh : BioSharedState}
    {env : BioCoreEnv} {rs2 base : Reg} {ofs : Int64} {sz : Nat}
    (h2 : isSReg rs2 = true) (hb : isSReg base = true)
    (hloc : isLocalWordAddr (getSReg c base + ofs.toBitVec.setWidth 32)) :
    let nextPc := ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 sz) &&& ~~~1#32
    let addr := getSReg c base + ofs.toBitVec.setWidth 32
    let im' := (sh.imems.get cid).writeWord (addr.extractLsb' 2 10) (getSReg c rs2)
    stepCoreCleanOp cid c sh env (.SW rs2 ⟨base, .int64 ofs⟩) sz =
      ({ c with pc := nextPc }, { sh with imems := sh.imems.set cid im' }, .stepped) := by
  have ⟨hrb, hpop⟩ := checkArchReadBlock_sreg2 c sh (op := .SW rs2 ⟨base, .int64 ofs⟩) rfl hb h2
  have ⟨hgb, hg2⟩ := archEvalRegs_get_sreg_2 cid c sh env (op := .SW rs2 ⟨base,
    .int64 ofs⟩) rfl hb h2
  have hal := isAligned_W32_of_mod4 hloc.2
  unfold stepCoreCleanOp
  rw [hrb, hpop, show opArchRd (.SW rs2 ⟨base, .int64 ofs⟩) = none from rfl]
  unfold execBioDatapathOp
  dsimp only [Operation.interp, MemExpr.eval, ConstExpr.interp!, MachineData.store,
    evalBioEffects, Config.bits, Xlen.bits, MemWidth.bytes, MemWidth.bits]
  simp only [hgb, hg2, hal, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rw [evalBioEffects_require_w, mem_loadInt_empty_4]
  dsimp only [evalBioEffects]
  simp only [show (32 == 8) = false from rfl, show (32 == 16) = false from rfl,
    Bool.false_eq_true, ↓reduceIte, BitVec.setWidth_eq, bioWriteWord32_of_local cid sh hloc.1,
    int64_setWidth32_zeroExtend, bv32_mask_not1_idem]

theorem stepClean_fifoPush_add {cid : CoreId} {c : BioCoreState} {sh : BioSharedState}
    {env : BioCoreEnv} {fid : FifoId} {rs : Reg} {sz : Nat} (hrs : isSReg rs = true) :
    ((sh.fifos.get fid).writable = false →
      stepCoreCleanOp cid c sh env (.ADD (fifoReg fid) .x0 rs) sz =
        (c, sh, .blocked (.fifoFull fid))) ∧
    ((sh.fifos.get fid).writable = true →
      stepCoreCleanOp cid c sh env (.ADD (fifoReg fid) .x0 rs) sz =
        ({ c with pc := ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 sz) &&& ~~~1#32 },
         { sh with fifos := sh.fifos.set fid ((sh.fifos.get fid).push (getSReg c rs)) },
         .stepped)) := by
  have ⟨hrb, hpop⟩ := checkArchReadBlock_sreg2 c sh (op := .ADD (fifoReg fid) .x0 rs) rfl rfl hrs
  have ⟨hg0, hgrs⟩ := archEvalRegs_get_sreg_2 cid c sh env
    (op := .ADD (fifoReg fid) .x0 rs) rfl rfl hrs
  have hrd0 := fifoReg_ne_x0 fid
  have hrdne := fifoReg_beq_x0 fid
  have hnv : archHasSideEffectOrVolatileRead (.ADD (fifoReg fid) .x0 rs) = false := by
    unfold archHasSideEffectOrVolatileRead archFifoRdMask
    dsimp only [opSrcRegs, isLoadOp]
    rw [sreg_fifoMask_zero hrs, sreg_not_volatile hrs]
    rfl
  constructor
  · intro hfull
    have hcw := fifo_checkWriteBlock_full sh env fid hfull
    unfold stepCoreCleanOp
    rw [hrb, hpop]
    unfold execBioDatapathOp
    dsimp only [Operation.interp, MachineData.setReg, evalBioEffects, opArchRd, bioDestReg]
    simp only [hrdne, Bool.false_eq_true, ↓reduceIte, Option.map_some,
      show isFenceOp (.ADD (fifoReg fid) .x0 rs) = false from rfl, RegFile.get_set_same _ hrd0 _,
      hg0, hgrs, hcw, hnv]
  · intro hw
    have hcw := fifo_checkWriteBlock_none sh env fid hw
    have hdw := fifo_applyDeviceWrite c sh fid
    unfold stepCoreCleanOp
    rw [hrb, hpop]
    unfold execBioDatapathOp
    dsimp only [Operation.interp, MachineData.setReg, evalBioEffects, opArchRd, bioDestReg]
    simp only [hrdne, Bool.false_eq_true, ↓reduceIte, Option.map_some,
      show isFenceOp (.ADD (fifoReg fid) .x0 rs) = false from rfl, RegFile.get_set_same _ hrd0 _,
      hg0, hgrs, getSReg, BioRegs.get_x0, BitVec.zero_add, hcw, hdw,
      int64_setWidth32_zeroExtend, bv32_mask_not1_idem]

theorem stepClean_fifoPush_addi {cid : CoreId} {c : BioCoreState} {sh : BioSharedState}
    {env : BioCoreEnv} {fid : FifoId} {rs : Reg} {sz : Nat} (hrs : isSReg rs = true) :
    ((sh.fifos.get fid).writable = false →
      stepCoreCleanOp cid c sh env (.ADDI (fifoReg fid) rs (.int64 0)) sz =
        (c, sh, .blocked (.fifoFull fid))) ∧
    ((sh.fifos.get fid).writable = true →
      stepCoreCleanOp cid c sh env (.ADDI (fifoReg fid) rs (.int64 0)) sz =
        ({ c with pc := ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 sz) &&& ~~~1#32 },
         { sh with fifos := sh.fifos.set fid ((sh.fifos.get fid).push (getSReg c rs)) },
         .stepped)) := by
  have ⟨hrb, hpop⟩ := checkArchReadBlock_sreg1 c sh
    (op := .ADDI (fifoReg fid) rs (.int64 0)) rfl hrs
  have hgrs := archEvalRegs_get_sreg_1 cid c sh env
    (op := .ADDI (fifoReg fid) rs (.int64 0)) rfl hrs
  have hrd0 := fifoReg_ne_x0 fid
  have hrdne := fifoReg_beq_x0 fid
  have hnv : archHasSideEffectOrVolatileRead (.ADDI (fifoReg fid) rs (.int64 0)) = false := by
    unfold archHasSideEffectOrVolatileRead archFifoRdMask
    dsimp only [opSrcRegs, isLoadOp]
    rw [sreg_fifoMask_zero hrs, sreg_not_volatile hrs]
    rfl
  constructor
  · intro hfull
    have hcw := fifo_checkWriteBlock_full sh env fid hfull
    unfold stepCoreCleanOp
    rw [hrb, hpop]
    unfold execBioDatapathOp
    dsimp only [Operation.interp, MachineData.setReg, evalBioEffects, opArchRd, bioDestReg,
      ConstExpr.interp!]
    simp only [hrdne, Bool.false_eq_true, ↓reduceIte, Option.map_some,
      show isFenceOp (.ADDI (fifoReg fid) rs (.int64 0)) = false from rfl,
      RegFile.get_set_same _ hrd0 _, hgrs, hcw, hnv]
  · intro hw
    have hcw := fifo_checkWriteBlock_none sh env fid hw
    have hdw := fifo_applyDeviceWrite c sh fid
    unfold stepCoreCleanOp
    rw [hrb, hpop]
    unfold execBioDatapathOp
    dsimp only [Operation.interp, MachineData.setReg, evalBioEffects, opArchRd, bioDestReg,
      ConstExpr.interp!]
    simp only [hrdne, Bool.false_eq_true, ↓reduceIte, Option.map_some,
      show isFenceOp (.ADDI (fifoReg fid) rs (.int64 0)) = false from rfl,
      RegFile.get_set_same _ hrd0 _, hgrs,
      show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl, BitVec.add_zero,
      hcw, hdw, int64_setWidth32_zeroExtend, bv32_mask_not1_idem]

theorem stepClean_addFifoPop {cid : CoreId} {c : BioCoreState} {sh : BioSharedState}
    {env : BioCoreEnv} {rd rs1 : Reg} {fid : FifoId} {sz : Nat}
    (hrd : isWritableSReg rd = true) (h1 : isSReg rs1 = true) :
    ((sh.fifos.get fid).readable = false →
      stepCoreCleanOp cid c sh env (.ADD rd rs1 (fifoReg fid)) sz =
        (c, sh, .blocked (.fifoEmpty fid))) ∧
    ((sh.fifos.get fid).readable = true →
      stepCoreCleanOp cid c sh env (.ADD rd rs1 (fifoReg fid)) sz =
        ({ setSReg c rd (getSReg c rs1 + (sh.fifos.get fid).pop.1) with
            pc := ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 sz) &&& ~~~1#32 },
         { sh with fifos := sh.fifos.set fid (sh.fifos.get fid).pop.2 }, .stepped)) := by
  have hfm : archFifoRdMask (.ADD rd rs1 (fifoReg fid)) = fifoMaskOfReg (fifoReg fid) := by
    unfold archFifoRdMask
    dsimp only [opSrcRegs]
    rw [sreg_fifoMask_zero h1, BitVec.zero_or]
  have hev : archEventRd (.ADD rd rs1 (fifoReg fid)) = false := by
    cases rs1 <;> first
      | exact absurd h1 (by decide)
      | (rcases fin4_cases fid with rfl | rfl | rfl | rfl <;> rfl)
  have hcw := wsreg_checkWriteBlock
    { sh with fifos := sh.fifos.set fid (sh.fifos.get fid).pop.2 } env hrd
  have hdw := wsreg_applyDeviceWrite c
    { sh with fifos := sh.fifos.set fid (sh.fifos.get fid).pop.2 } hrd
  have hrd0 := wsreg_ne_x0 hrd
  have hrdne := wsreg_beq_x0_false hrd
  have hpeek : (sh.fifos.get fid).peek = (sh.fifos.get fid).pop.1 := by
    cases h : (sh.fifos.get fid).entries <;> simp [BioFifo.peek, BioFifo.pop, h]
  have ⟨hg1, hgf⟩ := archEvalRegs_get_sreg_fifo cid c sh env
    (op := .ADD rd rs1 (fifoReg fid)) rfl h1
  constructor
  · intro hempty
    unfold stepCoreCleanOp
    rw [fifo_checkRead_empty c sh fid hfm hempty]
  · intro hr
    have ⟨hrb, hpop⟩ := fifo_checkRead_ok c sh fid hfm hev hr
    unfold stepCoreCleanOp
    rw [hrb, hpop]
    unfold execBioDatapathOp
    dsimp only [Operation.interp, MachineData.setReg, evalBioEffects, opArchRd, bioDestReg]
    simp only [hrdne, Bool.false_eq_true, ↓reduceIte, Option.map_some,
      show isFenceOp (.ADD rd rs1 (fifoReg fid)) = false from rfl,
      RegFile.get_set_same _ hrd0 _, hg1, hgf, hpeek, hcw, hdw,
      int64_setWidth32_zeroExtend, bv32_mask_not1_idem]

theorem stepClean_fifoPop_addi {cid : CoreId} {c : BioCoreState} {sh : BioSharedState}
    {env : BioCoreEnv} {rd : Reg} {fid : FifoId} {sz : Nat}
    (hrd : isWritableSReg rd = true) :
    ((sh.fifos.get fid).readable = false →
      stepCoreCleanOp cid c sh env (.ADDI rd (fifoReg fid) (.int64 0)) sz =
        (c, sh, .blocked (.fifoEmpty fid))) ∧
    ((sh.fifos.get fid).readable = true →
      stepCoreCleanOp cid c sh env (.ADDI rd (fifoReg fid) (.int64 0)) sz =
        ({ setSReg c rd (sh.fifos.get fid).pop.1 with
            pc := ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 sz) &&& ~~~1#32 },
         { sh with fifos := sh.fifos.set fid (sh.fifos.get fid).pop.2 }, .stepped)) := by
  have hfm : archFifoRdMask (.ADDI rd (fifoReg fid) (.int64 0)) = fifoMaskOfReg (fifoReg fid) := by
    unfold archFifoRdMask
    dsimp only [opSrcRegs]
    exact BitVec.or_zero
  have hev : archEventRd (.ADDI rd (fifoReg fid) (.int64 0)) = false := by
    unfold archEventRd
    dsimp only [opSrcRegs]
    rcases fin4_cases fid with rfl | rfl | rfl | rfl <;> rfl
  have hcw := wsreg_checkWriteBlock
    { sh with fifos := sh.fifos.set fid (sh.fifos.get fid).pop.2 } env hrd
  have hdw := wsreg_applyDeviceWrite c
    { sh with fifos := sh.fifos.set fid (sh.fifos.get fid).pop.2 } hrd
  have hrd0 := wsreg_ne_x0 hrd
  have hrdne := wsreg_beq_x0_false hrd
  have hpeek : (sh.fifos.get fid).peek = (sh.fifos.get fid).pop.1 := by
    cases h : (sh.fifos.get fid).entries <;> simp [BioFifo.peek, BioFifo.pop, h]
  have hgf : (archEvalRegs cid c sh env (.ADDI rd (fifoReg fid) (.int64 0))).get (fifoReg fid) =
      (sh.fifos.get fid).peek := by
    rcases fin4_cases fid with rfl | rfl | rfl | rfl
    · change (archEvalRegs cid c sh env (.ADDI rd .x16 (.int64 0))).get .x16 = _
      dsimp only [archEvalRegs, opSrcRegs, Reg.toNat]
      simp only [show 16 ≤ 16 by decide, ↓reduceIte,
        RegFile.get_set_same c.regs.toRegFile (r := .x16) (by decide)]
      rfl
    · change (archEvalRegs cid c sh env (.ADDI rd .x17 (.int64 0))).get .x17 = _
      dsimp only [archEvalRegs, opSrcRegs, Reg.toNat]
      simp only [show 16 ≤ 17 by decide, ↓reduceIte,
        RegFile.get_set_same c.regs.toRegFile (r := .x17) (by decide)]
      rfl
    · change (archEvalRegs cid c sh env (.ADDI rd .x18 (.int64 0))).get .x18 = _
      dsimp only [archEvalRegs, opSrcRegs, Reg.toNat]
      simp only [show 16 ≤ 18 by decide, ↓reduceIte,
        RegFile.get_set_same c.regs.toRegFile (r := .x18) (by decide)]
      rfl
    · change (archEvalRegs cid c sh env (.ADDI rd .x19 (.int64 0))).get .x19 = _
      dsimp only [archEvalRegs, opSrcRegs, Reg.toNat]
      simp only [show 16 ≤ 19 by decide, ↓reduceIte,
        RegFile.get_set_same c.regs.toRegFile (r := .x19) (by decide)]
      rfl
  constructor
  · intro hempty
    unfold stepCoreCleanOp
    rw [fifo_checkRead_empty c sh fid hfm hempty]
  · intro hr
    have ⟨hrb, hpop⟩ := fifo_checkRead_ok c sh fid hfm hev hr
    unfold stepCoreCleanOp
    rw [hrb, hpop]
    unfold execBioDatapathOp
    dsimp only [Operation.interp, MachineData.setReg, evalBioEffects, opArchRd, bioDestReg,
      ConstExpr.interp!]
    simp only [hrdne, Bool.false_eq_true, ↓reduceIte, Option.map_some,
      show isFenceOp (.ADDI rd (fifoReg fid) (.int64 0)) = false from rfl,
      RegFile.get_set_same _ hrd0 _, hgf, hpeek,
      show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl, BitVec.add_zero,
      hcw, hdw, int64_setWidth32_zeroExtend, bv32_mask_not1_idem]

theorem stepClean_evSet {cid : CoreId} {c : BioCoreState} {sh : BioSharedState}
    {env : BioCoreEnv} {rs : Reg} {sz : Nat} (hrs : isSReg rs = true) :
    stepCoreCleanOp cid c sh env (.ADD .x28 .x0 rs) sz =
      ({ c with pc := ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 sz) &&& ~~~1#32 },
       { sh with eventBits := sh.eventBits ||| (getSReg c rs).setWidth 24 }, .stepped) := by
  have ⟨hrb, hpop⟩ := checkArchReadBlock_sreg2 c sh (op := .ADD .x28 .x0 rs) rfl rfl hrs
  have ⟨hg0, hgrs⟩ := archEvalRegs_get_sreg_2 cid c sh env (op := .ADD .x28 .x0 rs) rfl rfl hrs
  unfold stepCoreCleanOp
  rw [hrb, hpop]
  unfold execBioDatapathOp
  dsimp only [Operation.interp, MachineData.setReg, evalBioEffects, opArchRd, bioDestReg,
    isFenceOp]
  simp only [show (Reg.x28 == Reg.x0) = false from rfl, Bool.false_eq_true, ↓reduceIte,
    Option.map_some, RegFile.get_set_same _ (by decide : Reg.x28 ≠ Reg.x0) _,
    hg0, hgrs, getSReg, BioRegs.get_x0, BitVec.zero_add, checkWriteBlock, applyDeviceWrite,
    bv32_extractLsb24_eq_setWidth24, int64_setWidth32_zeroExtend, bv32_mask_not1_idem]

theorem stepClean_evClr {cid : CoreId} {c : BioCoreState} {sh : BioSharedState}
    {env : BioCoreEnv} {rs : Reg} {sz : Nat} (hrs : isSReg rs = true) :
    stepCoreCleanOp cid c sh env (.ADD .x29 .x0 rs) sz =
      ({ c with pc := ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 sz) &&& ~~~1#32 },
       { sh with eventBits := sh.eventBits &&& ~~~((getSReg c rs).setWidth 24) }, .stepped) := by
  have ⟨hrb, hpop⟩ := checkArchReadBlock_sreg2 c sh (op := .ADD .x29 .x0 rs) rfl rfl hrs
  have ⟨hg0, hgrs⟩ := archEvalRegs_get_sreg_2 cid c sh env (op := .ADD .x29 .x0 rs) rfl rfl hrs
  unfold stepCoreCleanOp
  rw [hrb, hpop]
  unfold execBioDatapathOp
  dsimp only [Operation.interp, MachineData.setReg, evalBioEffects, opArchRd, bioDestReg,
    isFenceOp]
  simp only [show (Reg.x29 == Reg.x0) = false from rfl, Bool.false_eq_true, ↓reduceIte,
    Option.map_some, RegFile.get_set_same _ (by decide : Reg.x29 ≠ Reg.x0) _,
    hg0, hgrs, getSReg, BioRegs.get_x0, BitVec.zero_add, checkWriteBlock, applyDeviceWrite,
    bv32_extractLsb24_eq_setWidth24, int64_setWidth32_zeroExtend, bv32_mask_not1_idem]

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh4Bio
