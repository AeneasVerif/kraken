/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit.RtlCycleClassifyBase
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit.RtlCycleBranchBase
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit.RtlCycleMemBase
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit.RtlCycleStoreBase
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit.RtlCycleMulBase
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.BioImageTypes

/-!
# Hardware-Proved `qPicoRv32` RTL Cycle-Count Soundness & FIFO Timing Alignment
(`KrakenKit.RtlCycleSoundness`)

Closes Audit P0-5 (and strengthens P0-4) by proving an **exact, hardware-grounded** per-instruction
and multi-instruction RTL clock-cycle soundness theorem directly against the fabricated `1,202`-FF
`qPicoRv32.stepFn` model (`CoreRefines.runPicoCore`, zero-wait-state ready SRAM + FIFO/event ready):

1. **Canonical RV32IMC + Zmmul Cycle Model (`picoStepCycles`, `picoTraceCyclesImg`)**:
   Decodes `(instrSizeBytes, PicoInsnClass)` directly from raw 16-bit and 32-bit machine words and
   computes exact `qPicoRv32.stepFn` clock ticks between consecutive `ReadyBoundary` states:
   - `alu` / `fence`: `3 + u32(nextPc)`
   - `load` / `store`: `5 + u32(nextPc)` (100% independent of effective memory address!)
   - `mul`: `6 + u32(nextPc)`
   - `jal` / `c.jal` / `c.j`: `3 + u32(tgtPc)`
   - `jalr` / `c.jr` / `c.jalr`: `6 + u32(tgtPc)`
   - `branch`: `3 + u32(nextPc)` (not taken) or `5 + u32(nextPc) + u32(tgtPc)` (taken)
2. **Single-Instruction RTL Soundness (`qPicoRv32_exact_cycles_step`)** and
   **Address-Independent Load Timing (`qPicoRv32_load_cycles_addr_independent`)**.
3. **Trace Composition & Constant-Time Lifting**:
   - `qPicoRv32_exact_cycles_trace`: sums `picoInsnCyclesImg` over an arbitrary retired PC trace
     to the exact `runPicoCore` tick count.
   - `qPicoRv32_equal_cycles_of_trace_cycles_eq`: lifts equal `picoTraceCyclesImg` totals over
     two executions directly to **identical exact `qPicoRv32.stepFn` RTL clock cycle counts `K`**.
   - `qPicoRv32_reset_to_ready_exact`: exact startup cycle count from hardware reset.
4. **Intra-Branch FIFO Timing Alignment (`fifoTimingProfile`, `IntraBranchFifoTimingAligned`)**:
   Verifies that inside balanced secret branches, either zero FIFO I/O occurs or every FIFO
   push/pop occurs at the **exact same RTL cycle offset** from branch entry.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit

open Kraken.RISCV
open LeanQbe.T.Examples.Quartz
open LeanQbe.T.Examples.Quartz.Bao1x.Verify
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRegsBio
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoFastMul
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRv32
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRv32.Alu
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRv32.Decode
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRv32.MemIf
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRv32.Fsm
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRv32.Core
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.CoreRefines

@[expose] public section

/-! ## 1. Canonical Zero-Kraken-TCB Image & Trace Cycle Evaluators (`picoStepCycles`) -/

/-- Fetch the 16-bit halfword at byte offset `pc` of `img.textHalfwords`. -/
def fetchHalfAtImg (img : BioCryptoImage) (pc : BitVec 32) : BitVec 16 :=
  img.textHalfwords.getD (pc.toNat / 2) 0#16

/-- Fetch the 32-bit instruction word at byte offset `pc` of `img.textHalfwords`. -/
def fetchWord32AtImg (img : BioCryptoImage) (pc : BitVec 32) : BitVec 32 :=
  fetchHalfAtImg img (pc + 2#32) ++ fetchHalfAtImg img pc

/-- Decode `(instrSizeBytes, PicoInsnClass)` at byte offset `pc` of `img`. -/
def classifyRv32imcAtImg (img : BioCryptoImage) (pc : BitVec 32) : Nat × PicoInsnClass :=
  classifyRv32imcWords (fetchHalfAtImg img pc) (fetchWord32AtImg img pc)

/-- True iff the instruction at `pc` in `img` straddles two 32-bit words (`pc % 4 == 2`, 32-bit). -/
def isUnaligned32Img (img : BioCryptoImage) (pc : BitVec 32) : Bool :=
  pc.getLsbD 1 && ((fetchHalfAtImg img pc).extractLsb' 0 2 == 3#2)

/-- Exact single-instruction `qPicoRv32.stepFn` (`runPicoCore`, ready SRAM + ready FIFO/event)
clock-cycle count between consecutive `ReadyBoundary` states. -/
def picoStepCycles (cls : PicoInsnClass) (taken nextU32 tgtU32 : Bool) : Nat :=
  match cls with
  | .alu => 3 + if nextU32 then 1 else 0
  | .load => 5 + if nextU32 then 1 else 0
  | .store => 5 + if nextU32 then 1 else 0
  | .mul => 6 + if nextU32 then 1 else 0
  | .jal => 3 + if tgtU32 then 1 else 0
  | .jalr => 6 + if tgtU32 then 1 else 0
  | .branch =>
    if taken then
      5 + (if nextU32 then 1 else 0) + (if tgtU32 then 1 else 0)
    else
      3 + if nextU32 then 1 else 0

/-- Exact single-instruction `qPicoRv32` cycle count evaluated directly on `BioSharedState`. -/
def picoInsnCyclesAt (cid : CoreId) (shared : BioSharedState) (pc nextPc : BitVec 32) : Nat :=
  let (sz, cls) := classifyRv32imcWords (bioFetchHalf cid shared pc) (bioFetchWord32 cid shared pc)
  let seqPc := pc + BitVec.ofNat 32 sz
  let taken := nextPc != seqPc
  picoStepCycles cls taken (isUnaligned32At cid shared seqPc) (isUnaligned32At cid shared nextPc)

/-- Exact single-instruction `qPicoRv32` cycle count evaluated purely on `BioCryptoImage`. -/
def picoInsnCyclesImg (img : BioCryptoImage) (pc nextPc : BitVec 32) : Nat :=
  let (sz, cls) := classifyRv32imcAtImg img pc
  let seqPc := pc + BitVec.ofNat 32 sz
  let taken := nextPc != seqPc
  picoStepCycles cls taken (isUnaligned32Img img seqPc) (isUnaligned32Img img nextPc)

/-- Total exact `qPicoRv32` RTL clock cycles over a retired PC trace `pcs` ending at `endPc`. -/
def picoTraceCyclesImg (img : BioCryptoImage) : List (BitVec 32) → BitVec 32 → Nat
  | [], _ => 0
  | [pc], endPc => picoInsnCyclesImg img pc endPc
  | pc :: nxt :: rest, endPc =>
    picoInsnCyclesImg img pc nxt + picoTraceCyclesImg img (nxt :: rest) endPc

theorem picoTraceCyclesImg_append (img : BioCryptoImage) (a b : List (BitVec 32))
    (hb : b ≠ []) (endPc : BitVec 32) :
    picoTraceCyclesImg img (a ++ b) endPc =
      picoTraceCyclesImg img a (b.head hb) + picoTraceCyclesImg img b endPc := by
  induction a with
  | nil => simp [picoTraceCyclesImg]
  | cons x xs ih =>
    cases xs with
    | nil =>
      cases b with
      | nil => exact absurd rfl hb
      | cons y ys => simp [picoTraceCyclesImg]
    | cons x2 rest =>
      simp only [List.cons_append, picoTraceCyclesImg]
      rw [← List.cons_append, ih, Nat.add_assoc]

/-! ## 2. Master Single-Instruction RTL Cycle Soundness (`qPicoRv32_exact_cycles_step`) -/

/-- Exact single-step precondition for zero-stall, non-trapping, deterministic `qPicoRv32` cycle
counting: `StepPrecond`, valid decoded instruction, ready FIFO/event read & write, `NoQuantaRdAt`
at the successor PC and any branch target, and non-degenerate branch target (`tgtPc ≠ nextPc`). -/
def ExactCycleStepPrecond (cid : CoreId) (core : BioCoreState) (shared : BioSharedState)
    (env : BioCoreEnv) : Prop :=
  StepPrecond cid core shared env ∧
  let pc32 := core.pc &&& ~~~1#32
  let (core', _, _) := stepCore cid core shared env
  NoQuantaRdAt cid shared core'.pc ∧
  ∃ d,
    bioDecode (bioFetchHalf cid shared pc32) (bioFetchWord32 cid shared pc32) = some d ∧
    checkReadBlock core shared env d = none ∧
    (∀ r, d.rd = some r →
      checkWriteBlock (popMaskedFifos shared (bioFifoRdMask d)) env r = none) ∧
    (∀ k rs1 rs2 imm64, d.instr.op = PicoBranchKind.toOp k rs1 rs2 imm64 →
      ((pc32 + imm64.toBitVec.setWidth 32) &&& ~~~1#32) ≠ pc32 + BitVec.ofNat 32 d.size ∧
      NoQuantaRdAt cid shared ((pc32 + imm64.toBitVec.setWidth 32) &&& ~~~1#32))

private theorem alu_class_notOther {w : BitVec 32} {op : Operation}
    (hspec : PicoOpSpec (picoDecodeAll w) (picoExpandRvc w) op)
    (ht0 : instrTrapEval (picoDecodeAll w) = 0#1)
    (hj0 : (picoDecodeAll w).flow.instr_jal = 0#1)
    (hjr0 : (picoDecodeAll w).flow.instr_jalr = 0#1)
    (hbr0 : (picoDecodeAll w).cls.is_beq_bne_blt_bge_bltu_bgeu = 0#1)
    (hld0 : (picoDecodeAll w).cls.is_lb_lh_lw_lbu_lhu = 0#1)
    (hst0 : (picoDecodeAll w).cls.is_sb_sh_sw = 0#1) :
    (∀ rd imm64, op ≠ .JAL rd (.int64 imm64)) ∧
    (∀ rd rs1 imm64, op ≠ .JALR rd rs1 (.int64 imm64)) ∧
    (∀ k rs1 rs2 imm64, op ≠ PicoBranchKind.toOp k rs1 rs2 imm64) ∧
    (∀ k rd rs1 imm64, op ≠ PicoLoadKind.toOp k rd rs1 imm64) ∧
    (∀ k rs1 rs2 imm64, op ≠ PicoStoreKind.toOp k rs1 rs2 imm64) ∧
    (∀ k rd rs1 rs2, op ≠ mulKindToOp k rd rs1 rs2) := by
  cases hspec with
  | lui _ _ hop _ _ _ _ _ _ _ _ _ _ =>
    rw [hop]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro _ _ h
      cases h
    · intro _ _ _ h
      cases h
    · intro k _ _ _ h
      cases k <;> cases h
    · intro k _ _ _ h
      cases k <;> cases h
    · intro k _ _ _ h
      cases k <;> cases h
    · intro k _ _ _ h
      cases k <;> cases h
  | auipc _ _ hop _ _ _ _ _ _ _ _ _ _ _ =>
    rw [hop]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro _ _ h
      cases h
    · intro _ _ _ h
      cases h
    · intro k _ _ _ h
      cases k <;> cases h
    · intro k _ _ _ h
      cases k <;> cases h
    · intro k _ _ _ h
      cases k <;> cases h
    · intro k _ _ _ h
      cases k <;> cases h
  | aluImm kc _ _ _ hop _ _ _ _ _ _ _ _ _ _ _ _ =>
    rw [hop]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro _ _ h
      cases kc <;> cases h
    · intro _ _ _ h
      cases kc <;> cases h
    · intro k _ _ _ h
      cases kc <;> cases k <;> cases h
    · intro k _ _ _ h
      cases kc <;> cases k <;> cases h
    · intro k _ _ _ h
      cases kc <;> cases k <;> cases h
    · intro k _ _ _ h
      cases kc <;> cases k <;> cases h
  | shiftImm kc _ _ _ hop _ _ _ _ _ _ _ _ _ _ _ _ =>
    rw [hop]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro _ _ h
      cases kc <;> cases h
    · intro _ _ _ h
      cases kc <;> cases h
    · intro k _ _ _ h
      cases kc <;> cases k <;> cases h
    · intro k _ _ _ h
      cases kc <;> cases k <;> cases h
    · intro k _ _ _ h
      cases kc <;> cases k <;> cases h
    · intro k _ _ _ h
      cases kc <;> cases k <;> cases h
  | aluReg kc _ _ _ hop _ _ _ _ _ _ _ _ _ _ _ _ _ =>
    rw [hop]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro _ _ h
      cases kc <;> cases h
    · intro _ _ _ h
      cases kc <;> cases h
    · intro k _ _ _ h
      cases kc <;> cases k <;> cases h
    · intro k _ _ _ h
      cases kc <;> cases k <;> cases h
    · intro k _ _ _ h
      cases kc <;> cases k <;> cases h
    · intro k _ _ _ h
      cases kc <;> cases k <;> cases h
  | fence _ _ hop _ _ _ _ _ _ _ _ _ _ =>
    rw [hop]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro _ _ h
      cases h
    · intro _ _ _ h
      cases h
    · intro k _ _ _ h
      cases k <;> cases h
    · intro k _ _ _ h
      cases k <;> cases h
    · intro k _ _ _ h
      cases k <;> cases h
    · intro k _ _ _ h
      cases k <;> cases h
  | jal _ _ _ _ _ h => exact absurd (hj0.symm.trans h) (by decide)
  | jalr _ _ _ _ _ _ _ _ _ h _ _ _ _ _ _ _ => exact absurd (hjr0.symm.trans h) (by decide)
  | branch _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h _ => exact absurd (hbr0.symm.trans h) (by decide)
  | load _ _ _ _ _ _ _ _ _ _ _ _ h _ => exact absurd (hld0.symm.trans h) (by decide)
  | store _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h _ => exact absurd (hst0.symm.trans h) (by decide)
  | mul _ _ _ _ _ _ _ _ h _ _ _ _ => exact absurd (ht0.symm.trans h) (by decide)

private theorem jal_no_rd_fifo_mask {w : BitVec 32} {d : DecodedBioInstr} {rd : Reg} {imm64 : Int64}
    (hbd : bioDecode (w.extractLsb' 0 16) w = some d) (hop : d.instr.op = .JAL rd (.int64 imm64))
    (hjal1 : (picoDecodeAll w).flow.instr_jal = 1#1)
    (hports : PicoPortsMatch (picoDecodeAll w) d) :
    bioFifoRdMask d = 0#4 := by
  have hren1 : d.ren1 = false := by
    have h := hports.2.2.2.2.1
    rw [hjal1] at h
    exact h.symm
  have hren2 : d.ren2 = false := by
    dsimp only [bioDecode] at hbd
    cases h32 : ((w.extractLsb' 0 16).extractLsb' 0 2 == 3#2) <;> rw [h32] at hbd
    · simp only [Bool.false_eq_true, ↓reduceIte] at hbd
      cases hd : decode16 .RV32 (w.extractLsb' 0 16) with
      | none =>
        rw [hd] at hbd
        cases hbd
      | some ins =>
        rw [hd] at hbd
        cases hs : isBioSupportedOp ins.op <;> simp [hs] at hbd
        subst hbd
        dsimp only at hop ⊢
        rw [hop]
        rfl
    · simp only [↓reduceIte] at hbd
      cases hd : decode32 .RV32 w with
      | none =>
        rw [hd] at hbd
        cases hbd
      | some ins =>
        rw [hd] at hbd
        cases hs : isBioSupportedOp ins.op <;> simp [hs] at hbd
        subst hbd
        dsimp only at hop ⊢
        rw [hop]
        rfl
  dsimp only [bioFifoRdMask]
  rw [hren1, hren2]
  cases d.raddr1 <;> cases d.raddr2 <;> decide

private theorem jal_rd_eq {w : BitVec 32} {d : DecodedBioInstr} {rd : Reg} {imm64 : Int64}
    (hbd : bioDecode (w.extractLsb' 0 16) w = some d) (hop : d.instr.op = .JAL rd (.int64 imm64)) :
    d.rd = if rd == .x0 then none else some rd := by
  dsimp only [bioDecode] at hbd
  cases h32 : ((w.extractLsb' 0 16).extractLsb' 0 2 == 3#2) <;> rw [h32] at hbd
  · simp only [Bool.false_eq_true, ↓reduceIte] at hbd
    cases hd : decode16 .RV32 (w.extractLsb' 0 16) with
    | none =>
      rw [hd] at hbd
      cases hbd
    | some ins =>
      rw [hd] at hbd
      cases hs : isBioSupportedOp ins.op <;> simp [hs] at hbd
      subst hbd
      dsimp only at hop ⊢
      rw [hop]
      rfl
  · simp only [↓reduceIte] at hbd
    cases hd : decode32 .RV32 w with
    | none =>
      rw [hd] at hbd
      cases hbd
    | some ins =>
      rw [hd] at hbd
      cases hs : isBioSupportedOp ins.op <;> simp [hs] at hbd
      subst hbd
      dsimp only at hop ⊢
      rw [hop]
      rfl

private theorem jalr_rd_eq {w : BitVec 32} {d : DecodedBioInstr} {rd rs1 : Reg} {imm64 : Int64}
    (hbd : bioDecode (w.extractLsb' 0 16) w = some d)
    (hop : d.instr.op = .JALR rd rs1 (.int64 imm64)) :
    d.rd = if rd == .x0 then none else some rd := by
  dsimp only [bioDecode] at hbd
  cases h32 : ((w.extractLsb' 0 16).extractLsb' 0 2 == 3#2) <;> rw [h32] at hbd
  · simp only [Bool.false_eq_true, ↓reduceIte] at hbd
    cases hd : decode16 .RV32 (w.extractLsb' 0 16) with
    | none =>
      rw [hd] at hbd
      cases hbd
    | some ins =>
      rw [hd] at hbd
      cases hs : isBioSupportedOp ins.op <;> simp [hs] at hbd
      subst hbd
      dsimp only at hop ⊢
      rw [hop]
      rfl
  · simp only [↓reduceIte] at hbd
    cases hd : decode32 .RV32 w with
    | none =>
      rw [hd] at hbd
      cases hbd
    | some ins =>
      rw [hd] at hbd
      cases hs : isBioSupportedOp ins.op <;> simp [hs] at hbd
      subst hbd
      dsimp only at hop ⊢
      rw [hop]
      rfl

private theorem alu_dispatch_helper (cid : CoreId) (q : PicoRv32State) (core : BioCoreState)
    (shared : BioSharedState) (env : BioCoreEnv) {d : DecodedBioInstr}
    (htrap : core.trapped = false) (hpwb : core.pendingWb = none)
    (hrm : RegsAndMulInv q core) (hcs : q.core.exec.cpu_state = cpuStateLdRs1)
    (hst : q.core.exec.latched_store = 0#1) (hbr : q.core.exec.latched_branch = 0#1)
    (hpc : q.core.exec.reg_pc_hi = (core.pc &&& ~~~1#32).extractLsb' 1 31)
    (hnpc : q.core.exec.reg_next_pc_hi =
      ((core.pc &&& ~~~1#32) +
        (if q.core.dec.compressed_instr != 0#1 then 2#32 else 4#32)).extractLsb' 1 31)
    (hrd : q.core.exec.latched_rd = q.core.dec.decoded_rd)
    (hnoj : q.core.dec.flow.instr_jal = 0#1)
    (hs2 : DecStage2Agrees q.core.dec (picoLatchedWord cid shared (core.pc &&& ~~~1#32)))
    (hmst : q.core.mem.mem_state = 0#2) (hmval : q.core.mem.mem_valid = 0#1)
    (hpr : q.core.mem.mem_do_prefetch = BitVec.ofBool (!(q.core.dec.flow.instr_jalr != 0#1)))
    (hri : q.core.mem.mem_do_rinst = 0#1) (hmrd : q.core.mem.mem_do_rdata = 0#1)
    (hmwr : q.core.mem.mem_do_wdata = 0#1) (hsec : q.core.mem.mem_la_secondword = 0#1)
    (hlmv : q.core.mem.last_mem_valid = 0#1) (hdt : q.core.dec.decoder_trigger = 0#1)
    (hphw : PhwInvNext cid shared (core.pc &&& ~~~1#32) q.core.mem)
    (hdec : bioDecode (bioFetchHalf cid shared (core.pc &&& ~~~1#32))
      (bioFetchWord32 cid shared (core.pc &&& ~~~1#32)) = some d)
    (href : bioRefinableInstr d = true)
    (hnqrSeq : NoQuantaRdAt cid shared ((core.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size))
    (hcrb : checkReadBlock core shared env d = none)
    (hunblkW : ∀ r, d.rd = some r →
      checkWriteBlock (popMaskedFifos shared (bioFifoRdMask d)) env r = none)
    (hspec : PicoOpSpec (picoDecodeAll (picoLatchedWord cid shared (core.pc &&& ~~~1#32)))
      (picoExpandRvc (picoLatchedWord cid shared (core.pc &&& ~~~1#32))) d.instr.op)
    (hszEq : (classifyRv32imcWords (bioFetchHalf cid shared (core.pc &&& ~~~1#32))
      (bioFetchWord32 cid shared (core.pc &&& ~~~1#32))).1 = d.size)
    (ht0 : instrTrapEval (picoDecodeAll (picoLatchedWord cid shared (core.pc &&& ~~~1#32))) = 0#1)
    (hj0 : (picoDecodeAll (picoLatchedWord cid shared (core.pc &&& ~~~1#32))).flow.instr_jal = 0#1)
    (hjr0 :
      (picoDecodeAll (picoLatchedWord cid shared (core.pc &&& ~~~1#32))).flow.instr_jalr = 0#1)
    (hbr0 : (picoDecodeAll
      (picoLatchedWord cid shared (core.pc &&& ~~~1#32))).cls.is_beq_bne_blt_bge_bltu_bgeu = 0#1)
    (hld0 : (picoDecodeAll
      (picoLatchedWord cid shared (core.pc &&& ~~~1#32))).cls.is_lb_lh_lw_lbu_lhu = 0#1)
    (hst0 : (picoDecodeAll
      (picoLatchedWord cid shared (core.pc &&& ~~~1#32))).cls.is_sb_sh_sw = 0#1) :
    let (core', shared', _) := stepCore cid core shared env
    let k := picoInsnCyclesAt cid shared (core.pc &&& ~~~1#32) core'.pc
    ∃ q' : PicoRv32State,
      runPicoCore cid q shared env k = (q', shared') ∧
      ReadyBoundary cid q' core' shared' := by
  let pc32 := core.pc &&& ~~~1#32
  let w := picoLatchedWord cid shared pc32
  have hcls : (classifyRv32imcWords (bioFetchHalf cid shared pc32)
      (bioFetchWord32 cid shared pc32)).2 = .alu := by
    rw [classify_eq_picoLatchedWord]
    exact (classify_agrees_with_picoDecodeAll w).2.2.2.2.2.2.2 ht0 hj0 hjr0 hbr0 hld0 hst0
  have hcyc : picoInsnCyclesAt cid shared pc32 (stepCore cid core shared env).1.pc =
      3 + if isUnaligned32At cid shared (pc32 + BitVec.ofNat 32 d.size) then 1 else 0 := by
    dsimp only [picoInsnCyclesAt]
    rw [hszEq, hcls]
    rfl
  have hnotOther := alu_class_notOther hspec ht0 hj0 hjr0 hbr0 hld0 hst0
  have hres := alu_exact_cycles cid q core shared env htrap hpwb hrm hcs hst hbr hpc hnpc hrd
    hnoj hs2 hmst hmval hpr hri hmrd hmwr hsec hlmv hdt hphw hdec href hnqrSeq hcrb hunblkW
    hspec hnotOther
  dsimp only at hres ⊢
  rw [hcyc]
  exact hres

/-- **Master Single-Instruction `qPicoRv32` RTL Cycle-Count Soundness Theorem
(`qPicoRv32_exact_cycles_step`):**
For EVERY RV32IMC + Zmmul instruction executed from `ReadyBoundary` under ready SRAM and ready
FIFO/event conditions, the actual number of fabricated `1,202`-FF `qPicoRv32.stepFn` clock ticks
elapsed between consecutive `ReadyBoundary` states is **EXACTLY** `picoInsnCyclesAt`! -/
theorem qPicoRv32_exact_cycles_step (cid : CoreId) (q : PicoRv32State) (core : BioCoreState)
    (shared : BioSharedState) (env : BioCoreEnv)
    (hrdy : ReadyBoundary cid q core shared)
    (hpre : ExactCycleStepPrecond cid core shared env) :
    let (core', shared', _) := stepCore cid core shared env
    let k := picoInsnCyclesAt cid shared (core.pc &&& ~~~1#32) core'.pc
    ∃ q' : PicoRv32State,
      runPicoCore cid q shared env k = (q', shared') ∧
      ReadyBoundary cid q' core' shared' := by
  rcases hrdy with ⟨htrap, hpwb, hcsOr, hcb⟩
  rcases hpre with ⟨hsp, hnqrNextPc, d, hdec, hcrb, hunblkW, hNoDegBr⟩
  let pc32 := core.pc &&& ~~~1#32
  let w := picoLatchedWord cid shared pc32
  have hbd : bioDecode (w.extractLsb' 0 16) w = some d := by
    rw [bioDecode_picoLatchedWord]
    exact hdec
  have hsp' := hsp
  dsimp only [StepPrecond] at hsp'
  rw [htrap, hpwb] at hsp'
  simp only [Bool.false_eq_true, ↓reduceIte] at hsp'
  rw [hdec] at hsp'
  rcases hsp' with ⟨href, hnqrSeq, hnosmAll⟩
  have hpx := picoDecode_exact w
  dsimp only [PicoDecodeExact] at hpx
  rw [hbd] at hpx
  rcases hpx with ⟨hports, hspec⟩
  have hszEq : (classifyRv32imcWords (bioFetchHalf cid shared pc32)
      (bioFetchWord32 cid shared pc32)).1 = d.size := by
    rw [classify_eq_picoLatchedWord]
    exact (classify_agrees_with_picoDecodeAll w).1.trans hports.2.1.symm
  have hclsAll := classify_agrees_with_picoDecodeAll w
  cases hcb with
  | fetchWait _ hcsF _ hbr0 =>
    rcases hcsOr with hld | ⟨_, _, hbr1, _⟩
    · exact absurd (hcsF.symm.trans hld) (by decide)
    · exact absurd (hbr0.symm.trans hbr1) (by decide)
  | stalledPureWb hrmS hcsS hnqrS hdecS hrefS hpureS hrdS hdpS hnpcS hwbS =>
    rename_i dS rdS wdS npS
    rcases hcsOr with hld | ⟨_, hst0, hbr1, hjalAll⟩
    · exact absurd (hcsS.symm.trans hld) (by decide)
    · rw [hdec] at hdecS
      cases hdecS
      cases hwbS with
      | normal hst1 => exact absurd (hst0.symm.trans hst1) (by decide)
      | jalr hst1 => exact absurd (hst0.symm.trans hst1) (by decide)
      | jal hst1 hbr1' hrd1' hval1' hnpc1' heven1' hmst1' hmval1' hri1' hpr1' hmrd1' hmwr1'
          hsec1' hlmv1' hdt1' =>
        cases hspec with
        | jal rd imm64 hop _ himm hjal1 =>
          have hcls : (classifyRv32imcWords (bioFetchHalf cid shared pc32)
              (bioFetchWord32 cid shared pc32)).2 = .jal := by
            rw [classify_eq_picoLatchedWord]
            exact hclsAll.2.1 hjal1
          have hcyc : picoInsnCyclesAt cid shared pc32 (stepCore cid core shared env).1.pc =
              3 +
                if isUnaligned32At cid shared (stepCore cid core shared env).1.pc
                then 1 else 0 := by
            dsimp only [picoInsnCyclesAt]
            rw [hcls]
            rfl
          have hsc := hdpS shared env
          have hmask0 : bioFifoRdMask d = 0#4 := bioFifoRdMask_zero_of_pure hpureS
          have hrdEq : d.rd = if rd == .x0 then none else some rd := jal_rd_eq hbd hop
          have hrdEqS : rd = rdS := by
            rw [hrdEq] at hrdS
            by_cases hx : (rd == .x0) = true
            · rw [hx] at hrdS
              cases hrdS
            · simp [hx] at hrdS
              exact hrdS
          subst hrdEqS
          have hwbEq : wdS = ((pc32 + BitVec.ofNat 32 d.size) &&& ~~~1#32) ∧
              npS = ((pc32 + imm64.toBitVec.setWidth 32) &&& ~~~1#32) := by
            dsimp only [execBioDatapath] at hsc
            rw [hrdEq, datapath_jal cid shared _ pc32 d.size hop himm, himm] at hsc
            rw [← hrdEq, hrdS] at hsc
            injection hsc with h1
            injection h1 with hnp h2
            injection h2 with hw _
            injection hw with hw'
            exact ⟨hw'.symm, hnp.symm⟩
          have hnqrTgt : NoQuantaRdAt cid shared
              ((pc32 + imm64.toBitVec.setWidth 32) &&& ~~~1#32) := by
            dsimp only [stepCore] at hnqrNextPc
            rw [htrap, hpwb] at hnqrNextPc
            rw [hdec] at hnqrNextPc
            dsimp only at hnqrNextPc
            rw [hcrb] at hnqrNextPc
            dsimp only at hnqrNextPc
            rw [hmask0, popMaskedFifos_zero] at hnqrNextPc
            rw [hsc] at hnqrNextPc
            dsimp only at hnqrNextPc
            rw [hrdS] at hnqrNextPc
            dsimp only at hnqrNextPc
            have hwb0 := hunblkW rd hrdS
            rw [hmask0, popMaskedFifos_zero] at hwb0
            rw [hwb0] at hnqrNextPc
            dsimp only at hnqrNextPc
            rw [hwbEq.2] at hnqrNextPc
            exact hnqrNextPc
          have hwbJ : FetchWbState cid shared q rd
              ((pc32 + BitVec.ofNat 32 d.size) &&& ~~~1#32)
              ((pc32 + imm64.toBitVec.setWidth 32) &&& ~~~1#32) := by
            rw [← hwbEq.1, ← hwbEq.2]
            exact .jal hst1 hbr1' hrd1' hval1' hnpc1' heven1' hmst1' hmval1' hri1' hpr1' hmrd1'
              hmwr1' hsec1' hlmv1' hdt1'
          have hres := jal_exact_cycles cid q core shared env htrap hpwb hrmS hcsS hst0 hbr1 hnqrS
            hdec hop hwbJ href hnqrTgt
            (fun r hr => by
              have := hunblkW r hr
              rwa [hmask0, popMaskedFifos_zero] at this)
          dsimp only at hres ⊢
          rw [hcyc]
          exact hres
        | lui _ _ _ _ _ _ _ hj0 _ _ _ _ _
        | auipc _ _ _ _ _ _ _ _ hj0 _ _ _ _ _
        | jalr _ _ _ _ _ _ _ _ hj0 _ _ _ _ _ _ _ _
        | branch _ _ _ _ _ _ _ _ _ hj0 _ _ _ _ _ _ _ _
        | load _ _ _ _ _ _ _ _ _ hj0 _ _ _ _
        | store _ _ _ _ _ _ _ _ _ hj0 _ _ _ _ _ _ _
        | aluImm _ _ _ _ _ _ _ _ _ hj0 _ _ _ _ _ _ _
        | shiftImm _ _ _ _ _ _ _ _ _ hj0 _ _ _ _ _ _ _
        | aluReg _ _ _ _ _ _ _ _ _ hj0 _ _ _ _ _ _ _ _
        | mul _ _ _ _ _ _ _ _ _ _ hj0 _ _
        | fence _ _ _ _ _ hj0 _ _ _ _ _ _ _ =>
          exact absurd (hj0.symm.trans hjalAll) (by decide)
  | readyJal hrm hcs hbr hnqr hdec' hop hwb =>
    rename_i dJ rdJ immJ
    rw [hdec] at hdec'
    cases hdec'
    have hst0 : q.core.exec.latched_store = 0#1 := by
      rcases hcsOr with hld | ⟨_, hst0, _, _⟩
      · exact absurd (hcs.symm.trans hld) (by decide)
      · exact hst0
    have ⟨hjal1, himm⟩ : (picoDecodeAll w).flow.instr_jal = 1#1 ∧
        ((picoDecodeAll w).decoded_imm_j_hi ++ 0#1 : BitVec 32) = immJ.toBitVec.setWidth 32 := by
      cases hspec with
      | jal _ _ hop' _ hi hj1 =>
        rw [hop] at hop'
        cases hop'
        exact ⟨hj1, hi⟩
      | lui _ _ h _ _ _ _ _ _ _ _ _ _ | auipc _ _ h _ _ _ _ _ _ _ _ _ _ _
      | jalr _ _ _ h _ _ _ _ _ _ _ _ _ _ _ _ _ | fence _ _ h _ _ _ _ _ _ _ _ _ _ =>
        rw [hop] at h
        cases h
      | branch k _ _ _ h _ _ _ _ _ _ _ _ _ _ _ _ _ =>
        rw [hop] at h
        cases k <;> cases h
      | load k _ _ _ h _ _ _ _ _ _ _ _ _ =>
        rw [hop] at h
        cases k <;> cases h
      | store k _ _ _ h _ _ _ _ _ _ _ _ _ _ _ =>
        rw [hop] at h
        cases k <;> cases h
      | aluImm k _ _ _ h _ _ _ _ _ _ _ _ _ _ _ _ =>
        rw [hop] at h
        cases k <;> cases h
      | shiftImm k _ _ _ h _ _ _ _ _ _ _ _ _ _ _ _ =>
        rw [hop] at h
        cases k <;> cases h
      | aluReg k _ _ _ h _ _ _ _ _ _ _ _ _ _ _ _ _ =>
        rw [hop] at h
        cases k <;> cases h
      | mul k _ _ _ h _ _ _ _ _ _ _ _ =>
        rw [hop] at h
        cases k <;> cases h
    have hcls : (classifyRv32imcWords (bioFetchHalf cid shared pc32)
        (bioFetchWord32 cid shared pc32)).2 = .jal := by
      rw [classify_eq_picoLatchedWord]
      exact hclsAll.2.1 hjal1
    have hcyc : picoInsnCyclesAt cid shared pc32 (stepCore cid core shared env).1.pc =
        3 + if isUnaligned32At cid shared (stepCore cid core shared env).1.pc then 1 else 0 := by
      dsimp only [picoInsnCyclesAt]
      rw [hcls]
      rfl
    have hmask0 : bioFifoRdMask d = 0#4 := jal_no_rd_fifo_mask hbd hop hjal1 hports
    have hrdEq : d.rd = if rdJ == .x0 then none else some rdJ := jal_rd_eq hbd hop
    have hnqrTgt : NoQuantaRdAt cid shared ((pc32 + immJ.toBitVec.setWidth 32) &&& ~~~1#32) := by
      dsimp only [stepCore] at hnqrNextPc
      rw [htrap, hpwb] at hnqrNextPc
      rw [hdec] at hnqrNextPc
      dsimp only at hnqrNextPc
      rw [hcrb] at hnqrNextPc
      dsimp only at hnqrNextPc
      rw [hmask0, popMaskedFifos_zero] at hnqrNextPc
      dsimp only [execBioDatapath] at hnqrNextPc
      rw [hrdEq, datapath_jal cid shared _ pc32 d.size hop himm, himm, ← hrdEq] at hnqrNextPc
      cases hrdC : d.rd with
      | none =>
        rw [hrdC] at hnqrNextPc
        exact hnqrNextPc
      | some r =>
        rw [hrdC] at hnqrNextPc
        dsimp only [Option.map] at hnqrNextPc
        have hwb0 := hunblkW r hrdC
        rw [hmask0, popMaskedFifos_zero] at hwb0
        rw [hwb0] at hnqrNextPc
        exact hnqrNextPc
    have hres := jal_exact_cycles cid q core shared env htrap hpwb hrm hcs hst0 hbr hnqr hdec
      hop hwb href hnqrTgt
      (fun r hr => by
        have := hunblkW r hr
        rwa [hmask0, popMaskedFifos_zero] at this)
    dsimp only at hres ⊢
    rw [hcyc]
    exact hres
  | readyLdRs1 hrm hcs hst hsa hbr hpc hnpc hrd hcm hnoj hs2 hpcpi hmst hmval hpr hri hmrd hmwr
      hsec hlmv hdt hphw =>
    have hspecKeep := hspec
    cases hspec with
    | jal rd imm64 _ _ _ hjal1 =>
      have ⟨_, _, _, _, hd_fl, _⟩ := decStage2_eq_all_fields hs2
      rw [hd_fl] at hnoj
      exact absurd (hnoj.symm.trans hjal1) (by decide)
    | jalr rd rs1 imm64 hop hrdDec hrs1 himm htrap0 _ hjalr1 hlui0 hld0 himmC hsh0 hbr0 hadd hsub =>
      have hcls : (classifyRv32imcWords (bioFetchHalf cid shared pc32)
          (bioFetchWord32 cid shared pc32)).2 = .jalr := by
        rw [classify_eq_picoLatchedWord]
        exact hclsAll.2.2.1 hjalr1
      have hcyc : picoInsnCyclesAt cid shared pc32 (stepCore cid core shared env).1.pc =
          6 + if isUnaligned32At cid shared (stepCore cid core shared env).1.pc then 1 else 0 := by
        dsimp only [picoInsnCyclesAt]
        rw [hcls]
        rfl
      have hrdEq : d.rd = if rd == .x0 then none else some rd := jalr_rd_eq hbd hop
      have hnqrTgt : NoQuantaRdAt cid shared
          (((buildKrakenEvalRegs cid core shared env d).get rs1 +
            imm64.toBitVec.setWidth 32) &&& ~~~1#32) := by
        have htgtAlu :
            (picoAluEval (picoDecodeAll w) ((buildKrakenEvalRegs cid core shared env d).get rs1)
              (picoDecodeAll w).decoded_imm).alu_out &&& ~~~1#32 =
            ((buildKrakenEvalRegs cid core shared env d).get rs1 +
              imm64.toBitVec.setWidth 32) &&& ~~~1#32 := by
          dsimp only [picoAluEval, w, pc32]
          rw [hadd, hsub, himm]
          simp
        dsimp only [stepCore] at hnqrNextPc
        rw [htrap, hpwb] at hnqrNextPc
        rw [hdec] at hnqrNextPc
        dsimp only at hnqrNextPc
        rw [hcrb] at hnqrNextPc
        dsimp only [execBioDatapath] at hnqrNextPc
        rw [hrdEq, datapath_jalr cid _ _ pc32 d.size hop himm hadd hsub, htgtAlu,
          ← hrdEq] at hnqrNextPc
        cases hrdC : d.rd with
        | none =>
          rw [hrdC] at hnqrNextPc
          exact hnqrNextPc
        | some r =>
          rw [hrdC] at hnqrNextPc
          dsimp only [Option.map] at hnqrNextPc
          rw [hunblkW r hrdC] at hnqrNextPc
          exact hnqrNextPc
      have hres := jalr_exact_cycles cid q core shared env htrap hpwb hrm hcs hbr hpc hrd hcm hnoj
        hs2 hmst hmval hpr hri hmrd hmwr hsec hlmv hdt hphw hdec href hcrb hunblkW hop hrdDec hrs1
        himm htrap0 hjalr1 hlui0 hld0 himmC hsh0 hbr0 hadd hsub hnqrTgt
      dsimp only at hres ⊢
      rw [hcyc]
      exact hres
    | branch k rs1 rs2 imm64 hop hrs1 hrs2 himm htrap0 _ hjalr0 hlui0 hld0 himm0 hsh0 hst0 hbr1
        hfl =>
      have hcls : (classifyRv32imcWords (bioFetchHalf cid shared pc32)
          (bioFetchWord32 cid shared pc32)).2 = .branch := by
        rw [classify_eq_picoLatchedWord]
        exact hclsAll.2.2.2.1 hbr1
      have hcyc : picoInsnCyclesAt cid shared pc32 (stepCore cid core shared env).1.pc =
          let nextPc := pc32 + BitVec.ofNat 32 d.size
          let taken := (stepCore cid core shared env).1.pc != nextPc
          let uNext := if isUnaligned32At cid shared nextPc then 1 else 0
          let uTgt :=
            if isUnaligned32At cid shared (stepCore cid core shared env).1.pc then 1 else 0
          if taken then 5 + uNext + uTgt else 3 + uNext := by
        dsimp only [picoInsnCyclesAt]
        rw [hszEq, hcls]
        rfl
      have ⟨hNoDeg, hnqrTgt⟩ := hNoDegBr k rs1 rs2 imm64 hop
      have hres := branch_exact_cycles cid q core shared env htrap hpwb hrm hcs hst hsa hbr hpc
        hnpc hrd hnoj hs2 hmst hmval hpr hri hmrd hmwr hsec hlmv hdt hphw hdec href hnqrSeq hnqrTgt
        hcrb hop hrs1 hrs2 himm htrap0 hjalr0 hlui0 hld0 himm0 hsh0 hst0 hbr1 hfl hNoDeg
      dsimp only at hres ⊢
      rw [hcyc]
      exact hres
    | load k rd rs1 imm64 hop hrdDec hrs1 himm htrap0 _ hjalr0 hlui0 hld1 hfl =>
      have hcls : (classifyRv32imcWords (bioFetchHalf cid shared pc32)
          (bioFetchWord32 cid shared pc32)).2 = .load := by
        rw [classify_eq_picoLatchedWord]
        exact hclsAll.2.2.2.2.1 hld1
      have hcyc : picoInsnCyclesAt cid shared pc32 (stepCore cid core shared env).1.pc =
          5 + if isUnaligned32At cid shared (pc32 + BitVec.ofNat 32 d.size) then 1 else 0 := by
        dsimp only [picoInsnCyclesAt]
        rw [hszEq, hcls]
        rfl
      have hres := load_exact_cycles cid q core shared env htrap hpwb hrm hcs hsa hbr hnpc hrd hnoj
        hs2 hmst hmval hpr hri hmrd hmwr hsec hlmv hdt hphw hdec href hnqrSeq hcrb hunblkW hop
        hrdDec hrs1 himm htrap0 hjalr0 hlui0 hld1 hfl
      dsimp only at hres ⊢
      rw [hcyc]
      exact hres
    | store k rs1 rs2 imm64 hop hrs1 hrs2 himm htrap0 _ hjalr0 hlui0 hld0 himm0 hsh0 hst1 hfl =>
      have hcls : (classifyRv32imcWords (bioFetchHalf cid shared pc32)
          (bioFetchWord32 cid shared pc32)).2 = .store := by
        rw [classify_eq_picoLatchedWord]
        exact hclsAll.2.2.2.2.2.1 hst1
      have hcyc : picoInsnCyclesAt cid shared pc32 (stepCore cid core shared env).1.pc =
          5 + if isUnaligned32At cid shared (pc32 + BitVec.ofNat 32 d.size) then 1 else 0 := by
        dsimp only [picoInsnCyclesAt]
        rw [hszEq, hcls]
        rfl
      have hnosm := hnosmAll k rs1 rs2 imm64 hop
      have hres := store_exact_cycles cid q core shared env htrap hpwb hrm hcs hst hbr hnpc hnoj
        hs2 hmst hmval hpr hri hmrd hmwr hsec hlmv hdt hphw hdec href hnqrSeq hcrb hop hrs1 hrs2
        himm htrap0 hjalr0 hlui0 hld0 himm0 hsh0 hst1 hfl (by cases k <;> exact hnosm)
      dsimp only at hres ⊢
      rw [hcyc]
      exact hres
    | mul k rd rs1 rs2 hop hrdDec hrs1 hrs2 htrap1 hecall0 _ hjalr0 hmul =>
      have hcls : (classifyRv32imcWords (bioFetchHalf cid shared pc32)
          (bioFetchWord32 cid shared pc32)).2 = .mul := by
        rw [classify_eq_picoLatchedWord]
        exact hclsAll.2.2.2.2.2.2.1 (by simp [hmul])
      have hcyc : picoInsnCyclesAt cid shared pc32 (stepCore cid core shared env).1.pc =
          6 + if isUnaligned32At cid shared (pc32 + BitVec.ofNat 32 d.size) then 1 else 0 := by
        dsimp only [picoInsnCyclesAt]
        rw [hszEq, hcls]
        rfl
      have hmask0 : bioFifoRdMask d = 0#4 := by
        have hmulOp : isMulOp d.instr.op = true := by
          rw [hop]
          cases k <;> rfl
        dsimp only [bioRefinableInstr] at href
        rw [hmulOp] at href
        simp only [↓reduceIte] at href
        have h1 : (regToFifo? d.raddr1).isSome = false := by
          revert href
          cases (regToFifo? d.raddr1).isSome <;> simp
        have h2 : (regToFifo? d.raddr2).isSome = false := by
          revert href
          cases (regToFifo? d.raddr2).isSome <;> simp
        dsimp only [bioFifoRdMask]
        cases hr1 : d.raddr1 <;> rw [hr1] at h1 <;>
          first | exact absurd h1 (by decide)
                | (cases hr2 : d.raddr2 <;> rw [hr2] at h2 <;>
                    first | exact absurd h2 (by decide) | rfl)
      have hres := mul_exact_cycles cid q core shared env htrap hpwb hrm hcs hst hsa hbr hnpc hrd
        hnoj hs2 hpcpi hmst hmval hpr hri hmrd hmwr hsec hlmv hdt hphw hdec href hnqrSeq hcrb
        (fun r hr => by
          have := hunblkW r hr
          rwa [hmask0, popMaskedFifos_zero] at this)
        hop hrdDec hrs1 hrs2 htrap1 hecall0 hjalr0 hmul
      dsimp only at hres ⊢
      rw [hcyc]
      exact hres
    | lui _ _ _ _ _ ht0 _ hj0 hjr0 hc1 hbr0 _ _ =>
      have hd := (picoDecodeAll_stage1_disjoint w).1 hc1
      exact alu_dispatch_helper cid q core shared env htrap hpwb hrm hcs hst hbr hpc hnpc hrd hnoj
        hs2 hmst hmval hpr hri hmrd hmwr hsec hlmv hdt hphw hdec href hnqrSeq hcrb hunblkW
        hspecKeep hszEq ht0 hj0 hjr0 hbr0 hd.1 hd.2
    | auipc _ _ _ _ _ ht0 _ _ hj0 hjr0 hc1 hbr0 _ _ =>
      have hd := (picoDecodeAll_stage1_disjoint w).1 hc1
      exact alu_dispatch_helper cid q core shared env htrap hpwb hrm hcs hst hbr hpc hnpc hrd hnoj
        hs2 hmst hmval hpr hri hmrd hmwr hsec hlmv hdt hphw hdec href hnqrSeq hcrb hunblkW
        hspecKeep hszEq ht0 hj0 hjr0 hbr0 hd.1 hd.2
    | aluImm _ _ _ _ _ _ _ _ ht0 hj0 hjr0 _ hld0 hc1 _ hbr0 _ =>
      have hst0 := (picoDecodeAll_stage1_disjoint w).2.1 hc1
      exact alu_dispatch_helper cid q core shared env htrap hpwb hrm hcs hst hbr hpc hnpc hrd hnoj
        hs2 hmst hmval hpr hri hmrd hmwr hsec hlmv hdt hphw hdec href hnqrSeq hcrb hunblkW
        hspecKeep hszEq ht0 hj0 hjr0 hbr0 hld0 hst0
    | shiftImm _ _ _ _ _ _ _ _ ht0 hj0 hjr0 _ hld0 _ hc1 hbr0 _ =>
      have hst0 := (picoDecodeAll_stage1_disjoint w).2.2 hc1
      exact alu_dispatch_helper cid q core shared env htrap hpwb hrm hcs hst hbr hpc hnpc hrd hnoj
        hs2 hmst hmval hpr hri hmrd hmwr hsec hlmv hdt hphw hdec href hnqrSeq hcrb hunblkW
        hspecKeep hszEq ht0 hj0 hjr0 hbr0 hld0 hst0
    | aluReg _ _ _ _ _ _ _ _ ht0 hj0 hjr0 _ hld0 _ _ hst0 hbr0 _ =>
      exact alu_dispatch_helper cid q core shared env htrap hpwb hrm hcs hst hbr hpc hnpc hrd hnoj
        hs2 hmst hmval hpr hri hmrd hmwr hsec hlmv hdt hphw hdec href hnqrSeq hcrb hunblkW
        hspecKeep hszEq ht0 hj0 hjr0 hbr0 hld0 hst0
    | fence _ _ _ ht0 _ hj0 hjr0 _ hld0 _ _ hst0 hbr0 =>
      exact alu_dispatch_helper cid q core shared env htrap hpwb hrm hcs hst hbr hpc hnpc hrd hnoj
        hs2 hmst hmval hpr hri hmrd hmwr hsec hlmv hdt hphw hdec href hnqrSeq hcrb hunblkW
        hspecKeep hszEq ht0 hj0 hjr0 hbr0 hld0 hst0

/-- **Hardware Constant-Time Load Timing Corollary (Closes P0-4 for `O1_LUT8` Private SRAM):**
Any two `qPicoRv32` load executions at the same PC `pc32` with identical instruction words at
`pc32` and `nextPc` retire in the **exact same number of `qPicoRv32.stepFn` clock ticks**
(`5 + u32(nextPc)`), completely independent of the effective load addresses `addr₁` vs `addr₂`! -/
theorem qPicoRv32_load_cycles_addr_independent (cid : CoreId) (q₁ q₂ : PicoRv32State)
    (core₁ core₂ : BioCoreState) (sh₁ sh₂ : BioSharedState) (env : BioCoreEnv)
    (hrdy₁ : ReadyBoundary cid q₁ core₁ sh₁) (hrdy₂ : ReadyBoundary cid q₂ core₂ sh₂)
    (hpre₁ : ExactCycleStepPrecond cid core₁ sh₁ env)
    (hpre₂ : ExactCycleStepPrecond cid core₂ sh₂ env)
    (hpc : core₁.pc &&& ~~~1#32 = core₂.pc &&& ~~~1#32)
    (hload : (classifyRv32imcWords (bioFetchHalf cid sh₁ (core₁.pc &&& ~~~1#32))
      (bioFetchWord32 cid sh₁ (core₁.pc &&& ~~~1#32))).2 = .load)
    (himg1 : bioFetchHalf cid sh₂ (core₁.pc &&& ~~~1#32) =
      bioFetchHalf cid sh₁ (core₁.pc &&& ~~~1#32))
    (himg2 : bioFetchWord32 cid sh₂ (core₁.pc &&& ~~~1#32) =
      bioFetchWord32 cid sh₁ (core₁.pc &&& ~~~1#32))
    (himgNext :
      let sz := (classifyRv32imcWords (bioFetchHalf cid sh₁ (core₁.pc &&& ~~~1#32))
        (bioFetchWord32 cid sh₁ (core₁.pc &&& ~~~1#32))).1
      let nextPc := (core₁.pc &&& ~~~1#32) + BitVec.ofNat 32 sz
      bioFetchHalf cid sh₂ nextPc = bioFetchHalf cid sh₁ nextPc) :
    let (core₁', sh₁', _) := stepCore cid core₁ sh₁ env
    let (core₂', sh₂', _) := stepCore cid core₂ sh₂ env
    let sz := (classifyRv32imcWords (bioFetchHalf cid sh₁ (core₁.pc &&& ~~~1#32))
      (bioFetchWord32 cid sh₁ (core₁.pc &&& ~~~1#32))).1
    let K := 5 + if isUnaligned32At cid sh₁ ((core₁.pc &&& ~~~1#32) + BitVec.ofNat 32 sz)
                 then 1 else 0
    ∃ q₁' q₂' : PicoRv32State,
      runPicoCore cid q₁ sh₁ env K = (q₁', sh₁') ∧
      runPicoCore cid q₂ sh₂ env K = (q₂', sh₂') ∧
      ReadyBoundary cid q₁' core₁' sh₁' ∧
      ReadyBoundary cid q₂' core₂' sh₂' := by
  have h1 := qPicoRv32_exact_cycles_step cid q₁ core₁ sh₁ env hrdy₁ hpre₁
  have h2 := qPicoRv32_exact_cycles_step cid q₂ core₂ sh₂ env hrdy₂ hpre₂
  have hk1 : picoInsnCyclesAt cid sh₁ (core₁.pc &&& ~~~1#32) (stepCore cid core₁ sh₁ env).1.pc =
      5 + if isUnaligned32At cid sh₁ ((core₁.pc &&& ~~~1#32) +
        BitVec.ofNat 32 (classifyRv32imcWords (bioFetchHalf cid sh₁ (core₁.pc &&& ~~~1#32))
          (bioFetchWord32 cid sh₁ (core₁.pc &&& ~~~1#32))).1) then 1 else 0 := by
    dsimp only [picoInsnCyclesAt]
    rw [hload]
    rfl
  have hk2 : picoInsnCyclesAt cid sh₂ (core₂.pc &&& ~~~1#32) (stepCore cid core₂ sh₂ env).1.pc =
      5 + if isUnaligned32At cid sh₁ ((core₁.pc &&& ~~~1#32) +
        BitVec.ofNat 32 (classifyRv32imcWords (bioFetchHalf cid sh₁ (core₁.pc &&& ~~~1#32))
          (bioFetchWord32 cid sh₁ (core₁.pc &&& ~~~1#32))).1) then 1 else 0 := by
    dsimp only [picoInsnCyclesAt]
    rw [← hpc, himg1, himg2, hload]
    dsimp only [picoStepCycles, isUnaligned32At]
    rw [himgNext]
    rfl
  dsimp only at h1 h2 ⊢
  rw [hk1] at h1
  rw [hk2] at h2
  obtain ⟨q₁', hrun₁, hr₁⟩ := h1
  obtain ⟨q₂', hrun₂, hr₂⟩ := h2
  exact ⟨q₁', q₂', hrun₁, hrun₂, hr₁, hr₂⟩

/-! ## 3. Multi-Step Trace Soundness, Reset Startup & Constant-Time Cycle Lifting -/

/-- Agreement between core `cid`'s live memory in `shared` and static image `img` at instruction
`pc` and its sequential/branch successor `nextPc`. -/
def ImgMatchesStep (cid : CoreId) (img : BioCryptoImage) (shared : BioSharedState)
    (pc nextPc : BitVec 32) : Prop :=
  let sz := (classifyRv32imcAtImg img pc).1
  bioFetchHalf cid shared pc = fetchHalfAtImg img pc ∧
  bioFetchWord32 cid shared pc = fetchWord32AtImg img pc ∧
  bioFetchHalf cid shared (pc + BitVec.ofNat 32 sz) = fetchHalfAtImg img (pc + BitVec.ofNat 32 sz) ∧
  bioFetchHalf cid shared nextPc = fetchHalfAtImg img nextPc

theorem picoInsnCyclesAt_eq_img {cid : CoreId} {img : BioCryptoImage} {shared : BioSharedState}
    {pc nextPc : BitVec 32} (hm : ImgMatchesStep cid img shared pc nextPc) :
    picoInsnCyclesAt cid shared pc nextPc = picoInsnCyclesImg img pc nextPc := by
  rcases hm with ⟨h1, h2, h3, h4⟩
  dsimp only [picoInsnCyclesAt, picoInsnCyclesImg, isUnaligned32At, isUnaligned32Img]
  rw [h1, h2, show classifyRv32imcWords (fetchHalfAtImg img pc) (fetchWord32AtImg img pc) =
    classifyRv32imcAtImg img pc from rfl, h3, h4]

/-- Inductive multi-step `BioIsa.stepCore` execution trace over static image `img` recording the
exact retired PC sequence `pcs`, with `ExactCycleStepPrecond` and `ImgMatchesStep` at every step. -/
inductive ExactCycleTrace (cid : CoreId) (img : BioCryptoImage) (env : BioCoreEnv) :
    List (BitVec 32) → BioCoreState → BioSharedState → BioCoreState → BioSharedState → Prop where
  | nil (core : BioCoreState) (shared : BioSharedState) :
      ExactCycleTrace cid img env [] core shared core shared
  | cons {pc : BitVec 32} {rest : List (BitVec 32)}
      {core core1 core' : BioCoreState} {sh sh1 sh' : BioSharedState} {st : StepStatus}
      (hpc : core.pc &&& ~~~1#32 = pc)
      (hpre : ExactCycleStepPrecond cid core sh env)
      (hstep : stepCore cid core sh env = (core1, sh1, st))
      (himg : ImgMatchesStep cid img sh pc core1.pc)
      (hnext : match rest with | [] => True | pc2 :: _ => core1.pc = pc2)
      (hrest : ExactCycleTrace cid img env rest core1 sh1 core' sh') :
      ExactCycleTrace cid img env (pc :: rest) core sh core' sh'

/-- **Multi-Step `qPicoRv32` RTL Cycle-Count Soundness Theorem (`qPicoRv32_exact_cycles_trace`):**
Any `ExactCycleTrace` retiring PC sequence `pcs` (ending at `core'.pc`) executes on fabricated
`1,202`-FF `qPicoRv32.stepFn` (`runPicoCore`) in **EXACTLY** `picoTraceCyclesImg img pcs core'.pc`
clock ticks! -/
theorem qPicoRv32_exact_cycles_trace (cid : CoreId) (img : BioCryptoImage) (env : BioCoreEnv)
    {pcs : List (BitVec 32)} {core₀ core' : BioCoreState} {sh₀ sh' : BioSharedState}
    (htr : ExactCycleTrace cid img env pcs core₀ sh₀ core' sh')
    {q₀ : PicoRv32State} (hrdy₀ : ReadyBoundary cid q₀ core₀ sh₀) :
    ∃ q' : PicoRv32State,
      runPicoCore cid q₀ sh₀ env (picoTraceCyclesImg img pcs core'.pc) = (q', sh') ∧
      ReadyBoundary cid q' core' sh' := by
  induction htr generalizing q₀ with
  | nil core sh => exact ⟨q₀, rfl, hrdy₀⟩
  | cons hpc hpre hstep himg hnext hrest ih =>
    have h1 := qPicoRv32_exact_cycles_step cid q₀ _ _ env hrdy₀ hpre
    dsimp only at h1
    rw [hstep, hpc, picoInsnCyclesAt_eq_img himg] at h1
    obtain ⟨q₁, hrun₁, hrdy₁⟩ := h1
    obtain ⟨q', hrunR, hrdy'⟩ := ih hrdy₁
    cases hrest with
    | nil =>
      dsimp only [picoTraceCyclesImg]
      exact ⟨q₁, hrun₁, hrdy₁⟩
    | cons hpc2 hpre2 hstep2 himg2 hnext2 hrest2 =>
      dsimp only at hnext
      dsimp only [picoTraceCyclesImg]
      rw [← hnext, runPicoCore_add, hrun₁]
      dsimp only
      rw [hnext]
      exact ⟨q', hrunR, hrdy'⟩

/-- **Constant-Time RTL Cycle-Equality Composition Theorem
(`qPicoRv32_equal_cycles_of_trace_cycles_eq`):**
Lifts equal `picoTraceCyclesImg` totals over two instruction traces directly to **identical exact
`qPicoRv32.stepFn` RTL clock cycle counts `K`** (`runPicoCore ... K` on BOTH runs)! -/
theorem qPicoRv32_equal_cycles_of_trace_cycles_eq (cid : CoreId) (img : BioCryptoImage)
    (env : BioCoreEnv)
    {pcs₁ pcs₂ : List (BitVec 32)}
    {core₁ core₁' core₂ core₂' : BioCoreState} {sh₁ sh₁' sh₂ sh₂' : BioSharedState}
    {q₁ q₂ : PicoRv32State}
    (hrdy₁ : ReadyBoundary cid q₁ core₁ sh₁) (hrdy₂ : ReadyBoundary cid q₂ core₂ sh₂)
    (htr₁ : ExactCycleTrace cid img env pcs₁ core₁ sh₁ core₁' sh₁')
    (htr₂ : ExactCycleTrace cid img env pcs₂ core₂ sh₂ core₂' sh₂')
    (hcycEq : picoTraceCyclesImg img pcs₁ core₁'.pc = picoTraceCyclesImg img pcs₂ core₂'.pc) :
    let K := picoTraceCyclesImg img pcs₁ core₁'.pc
    ∃ q₁' q₂' : PicoRv32State,
      runPicoCore cid q₁ sh₁ env K = (q₁', sh₁') ∧
      runPicoCore cid q₂ sh₂ env K = (q₂', sh₂') ∧
      ReadyBoundary cid q₁' core₁' sh₁' ∧
      ReadyBoundary cid q₂' core₂' sh₂' := by
  obtain ⟨q₁', hrun₁, hr₁⟩ := qPicoRv32_exact_cycles_trace cid img env htr₁ hrdy₁
  obtain ⟨q₂', hrun₂, hr₂⟩ := qPicoRv32_exact_cycles_trace cid img env htr₂ hrdy₂
  rw [← hcycEq] at hrun₂
  exact ⟨q₁', q₂', hrun₁, hrun₂, hr₁, hr₂⟩

/-- **Exact Startup Cycles from Hardware Reset (`qPicoRv32_reset_to_ready_exact`):**
From any post-reset `CleanBoundary.fetchWait` state established by `qPicoRv32_reset_establishes_rel`
at `coreRst = BioCoreState.reset`, `runPicoCore` enters `ReadyBoundary` at `pc = 0#32` in
exact `fetchWaitCycles cid shared 0#32 qPost.core.mem qPost.core.dec` cycles (`≤ 5`), with zero
shared-state mutation. -/
theorem qPicoRv32_reset_to_ready_exact (cid : CoreId) (qPost : PicoRv32State)
    (shared : BioSharedState) (env : BioCoreEnv)
    (hcb : CleanBoundary cid qPost (BioCoreState.reset ({} : BioCoreState)) shared)
    (hcs : qPost.core.exec.cpu_state = cpuStateFetch)
    (hst : qPost.core.exec.latched_store = 0#1)
    (hbr : qPost.core.exec.latched_branch = 0#1)
    (hnqr0 : NoQuantaRdAt cid shared 0#32) :
    ∃ qRdy : PicoRv32State,
      runPicoCore cid qPost shared env
        (fetchWaitCycles cid shared 0#32 qPost.core.mem qPost.core.dec) = (qRdy, shared) ∧
      ReadyBoundary cid qRdy (BioCoreState.reset ({} : BioCoreState)) shared := by
  cases hcb with
  | fetchWait hrm _ _ _ hnpc hfmi hnqr =>
    exact fetchWait_exact_cycles cid qPost (BioCoreState.reset {}) shared env rfl rfl hrm hcs hst
      hbr hnpc hfmi hnqr hnqr0
  | readyLdRs1 _ hcsL => exact absurd (hcs.symm.trans hcsL) (by decide)
  | readyJal _ _ hbrJ => exact absurd (hbr.symm.trans hbrJ) (by decide)
  | stalledPureWb _ _ _ _ _ _ _ _ _ hwbS =>
    cases hwbS with
    | normal hst1 => exact absurd (hst.symm.trans hst1) (by decide)
    | jal _ hbr1 => exact absurd (hbr.symm.trans hbr1) (by decide)
    | jalr hst1 => exact absurd (hst.symm.trans hst1) (by decide)

/-! ## 4. Intra-Branch FIFO Push/Pop Timing Alignment (Preventing Peer-Stall Leakage) -/

/-- Secret-erased FIFO I/O event tag (channel ID and direction only; zero secret payload). -/
inductive FifoIoTag where
  | push (fid : FifoId)
  | pop (fid : FifoId)
  deriving DecidableEq, Repr

/-- Compute the exact `(rtlCycleOffset, FifoIoTag)` sequence emitted along an annotated PC trace
starting from cycle offset `offset` under `picoInsnCyclesImg`. -/
def fifoTimingProfileAux (img : BioCryptoImage) (offset : Nat) :
    List (BitVec 32 × Option FifoIoTag) → BitVec 32 → List (Nat × FifoIoTag)
  | [], _ => []
  | [(_pc, tag?)], _ =>
    match tag? with
    | none => []
    | some tag => [(offset, tag)]
  | (pc, tag?) :: (nxt, tag2?) :: rest, endPc =>
    let tail := fifoTimingProfileAux img (offset + picoInsnCyclesImg img pc nxt)
      ((nxt, tag2?) :: rest) endPc
    match tag? with
    | none => tail
    | some tag => (offset, tag) :: tail

/-- Exact intra-branch FIFO timing profile (cycle offsets from entry = 0). -/
def fifoTimingProfile (img : BioCryptoImage) (tr : List (BitVec 32 × Option FifoIoTag))
    (endPc : BitVec 32) : List (Nat × FifoIoTag) :=
  fifoTimingProfileAux img 0 tr endPc

theorem fifoTimingProfileAux_shift (img : BioCryptoImage) (d offset : Nat)
    (tr : List (BitVec 32 × Option FifoIoTag)) (endPc : BitVec 32) :
    fifoTimingProfileAux img (d + offset) tr endPc =
      (fifoTimingProfileAux img offset tr endPc).map (fun p => (d + p.1, p.2)) := by
  induction tr generalizing offset with
  | nil => rfl
  | cons x xs ih =>
    rcases x with ⟨pc, tag?⟩
    cases xs with
    | nil => cases tag? <;> rfl
    | cons y ys =>
      rcases y with ⟨nxt, tag2?⟩
      dsimp only [fifoTimingProfileAux]
      rw [Nat.add_assoc, ih (offset + picoInsnCyclesImg img pc nxt)]
      cases tag? <;> rfl

theorem fifoTimingProfileAux_append (img : BioCryptoImage) (offset : Nat)
    (a b : List (BitVec 32 × Option FifoIoTag)) (hb : b ≠ []) (endPc : BitVec 32) :
    fifoTimingProfileAux img offset (a ++ b) endPc =
      fifoTimingProfileAux img offset a (b.head hb).1 ++
      fifoTimingProfileAux img (offset + picoTraceCyclesImg img (a.map Prod.fst) (b.head hb).1)
        b endPc := by
  induction a generalizing offset with
  | nil => simp [fifoTimingProfileAux, picoTraceCyclesImg]
  | cons x xs ih =>
    rcases x with ⟨pc, tag?⟩
    cases xs with
    | nil =>
      cases b with
      | nil => exact absurd rfl hb
      | cons y ys =>
        rcases y with ⟨nxt, tag2?⟩
        dsimp only [List.cons_append, List.nil_append, List.map, List.head,
          fifoTimingProfileAux, picoTraceCyclesImg]
        cases tag? <;> simp
    | cons x2 rest =>
      rcases x2 with ⟨pc2, tag2?⟩
      have hrec := ih (offset + picoInsnCyclesImg img pc pc2)
      dsimp only [List.cons_append, List.map, fifoTimingProfileAux, picoTraceCyclesImg] at hrec ⊢
      rw [hrec, Nat.add_assoc]
      cases tag? <;> simp

/-- **Intra-Branch FIFO Timing Alignment Predicate (`IntraBranchFifoTimingAligned`):**
Certifies that two balanced secret-dependent branches:
1. execute in the **exact same total `qPicoRv32.stepFn` RTL clock cycles**, AND
2. issue every FIFO push/pop at the **exact same `(rtlCycleOffset, FifoIoTag)`** from entry,
eliminating cross-core peer-stall timing side channels! -/
def IntraBranchFifoTimingAligned (img : BioCryptoImage)
    (tr₁ : List (BitVec 32 × Option FifoIoTag)) (endPc₁ : BitVec 32)
    (tr₂ : List (BitVec 32 × Option FifoIoTag)) (endPc₂ : BitVec 32) : Prop :=
  picoTraceCyclesImg img (tr₁.map Prod.fst) endPc₁ =
    picoTraceCyclesImg img (tr₂.map Prod.fst) endPc₂ ∧
  fifoTimingProfile img tr₁ endPc₁ = fifoTimingProfile img tr₂ endPc₂

/-- Predicate asserting that an annotated trace performs zero FIFO push/pop operations. -/
def NoFifoIoInTrace (tr : List (BitVec 32 × Option FifoIoTag)) : Prop :=
  ∀ p ∈ tr, p.2 = none

theorem fifoTimingProfileAux_of_noFifoIo (img : BioCryptoImage) (offset : Nat)
    {tr : List (BitVec 32 × Option FifoIoTag)} (hNo : NoFifoIoInTrace tr) (endPc : BitVec 32) :
    fifoTimingProfileAux img offset tr endPc = [] := by
  induction tr generalizing offset with
  | nil => rfl
  | cons x xs ih =>
    rcases x with ⟨pc, tag?⟩
    have htag : tag? = none := hNo (pc, tag?) (List.Mem.head _)
    subst htag
    cases xs with
    | nil => rfl
    | cons y ys =>
      rcases y with ⟨nxt, tag2?⟩
      dsimp only [fifoTimingProfileAux]
      exact ih (offset + picoInsnCyclesImg img pc nxt)
        (fun p hp => hNo p (List.Mem.tail _ hp))

/-- If both arms of a balanced secret branch perform zero FIFO I/O (`NoFifoIoInTrace`) and have
equal `picoTraceCyclesImg`, then `IntraBranchFifoTimingAligned` holds immediately! -/
theorem intraBranchFifoTimingAligned_of_noFifoIo (img : BioCryptoImage)
    {tr₁ tr₂ : List (BitVec 32 × Option FifoIoTag)} {endPc₁ endPc₂ : BitVec 32}
    (hNo₁ : NoFifoIoInTrace tr₁) (hNo₂ : NoFifoIoInTrace tr₂)
    (hCyc : picoTraceCyclesImg img (tr₁.map Prod.fst) endPc₁ =
      picoTraceCyclesImg img (tr₂.map Prod.fst) endPc₂) :
    IntraBranchFifoTimingAligned img tr₁ endPc₁ tr₂ endPc₂ :=
  ⟨hCyc, by
    dsimp only [fifoTimingProfile]
    rw [fifoTimingProfileAux_of_noFifoIo img 0 hNo₁,
      fifoTimingProfileAux_of_noFifoIo img 0 hNo₂]⟩

/-- **Combined Hardware RTL Cycle & FIFO-Timing-Aligned Branch CT Theorem
(`qPicoRv32_intraBranch_ct_of_aligned`):**
From `IntraBranchFifoTimingAligned` plus two `ExactCycleTrace` executions, concludes BOTH:
1. identical exact `qPicoRv32.stepFn` RTL clock cycle count `K`, AND
2. identical intra-branch FIFO push/pop RTL cycle-offset profile! -/
theorem qPicoRv32_intraBranch_ct_of_aligned (cid : CoreId) (img : BioCryptoImage)
    (env : BioCoreEnv)
    {tr₁ tr₂ : List (BitVec 32 × Option FifoIoTag)}
    {core₁ core₁' core₂ core₂' : BioCoreState} {sh₁ sh₁' sh₂ sh₂' : BioSharedState}
    {q₁ q₂ : PicoRv32State}
    (hrdy₁ : ReadyBoundary cid q₁ core₁ sh₁) (hrdy₂ : ReadyBoundary cid q₂ core₂ sh₂)
    (htr₁ : ExactCycleTrace cid img env (tr₁.map Prod.fst) core₁ sh₁ core₁' sh₁')
    (htr₂ : ExactCycleTrace cid img env (tr₂.map Prod.fst) core₂ sh₂ core₂' sh₂')
    (hAlign : IntraBranchFifoTimingAligned img tr₁ core₁'.pc tr₂ core₂'.pc) :
    let K := picoTraceCyclesImg img (tr₁.map Prod.fst) core₁'.pc
    fifoTimingProfile img tr₁ core₁'.pc = fifoTimingProfile img tr₂ core₂'.pc ∧
    ∃ q₁' q₂' : PicoRv32State,
      runPicoCore cid q₁ sh₁ env K = (q₁', sh₁') ∧
      runPicoCore cid q₂ sh₂ env K = (q₂', sh₂') ∧
      ReadyBoundary cid q₁' core₁' sh₁' ∧
      ReadyBoundary cid q₂' core₂' sh₂' :=
  ⟨hAlign.2, qPicoRv32_equal_cycles_of_trace_cycles_eq cid img env hrdy₁ hrdy₂ htr₁ htr₂ hAlign.1⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit
