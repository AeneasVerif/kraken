/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit.BioSymTree
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.PackedRomTree
import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa.Clean
import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa.Theorems
import Kraken.RISCV.Regs

/-!
# Unified Reflective RV32IMC + BIO Symbolic Execution Engine (`KrakenKit.BioSymExec`)

Single-pass halfword-stream reflective symbolic executor for mixed RV32IMC + Zmmul +
BIO FIFO (`x16..x19`) + BIO event (`x28..x30`) + `{x26, x27}` scratch + stack-window `LW`/`SW`
straight-line blocks over ANY `CoreId` and ANY `BioCryptoImage`:

1. **Single-Pass Decoder + Executor (`execBioStep`, `execBioBlock`, `execBioBlockImg`):**
   decodes directly from `img.textHalfwords` with zero manual instruction transcription, using
   the depth-3 4-ary strict-CPS trees (`RegTree18`, `WordTree4`) and flat let-DAG (`SymDag`)
   from `KrakenKit.BioSymTree`.
2. **One-Shot Soundness (`bioExecBundle_of_execBioBlock`, `bioExecBundle_of_execBioBlockImg`):**
   certifies `BioExecBundle` (`CoreIoExec` + `BioObsStep` CT + `ExactCycleStepPrecond` RTL +
   `StepPrecondStream` + `ImemMatchesImage` + local SRAM framing) in one step.
3. **Real Live End-to-End Validation Tests:**
   - `validate_x25519_c0_fe_e_t2_block`: 36 real straight-line instructions from
     `x25519_3core_c0` (`fe_e_t2`: `lw`, `sw`, `sltu`, `sub`, `slli`, `srli`, `addi`, `lui`,
     `or`, `mul`, `mulhu`, `add`, `x26` scratch, BIO FIFO 3 push `mv x19, a5`).
   - `validate_x25519_c1_fe_mul_bfifo_block`: 45 real straight-line instructions from
     `x25519_3core_c1` (`fe_mul_bfifo` + full `P1_STEP_BFIFO`: 5 BIO FIFO pops from `x17`/`x19`,
     `x26`/`x27` scratch, 4× `mul` + 4× `mulhu`, `add`, `sltu`, 4× stack `sw`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit

open Kraken.RISCV
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRv32.Decode
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.CoreRefines
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.VexPerspective
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.OnlineS

@[expose] public section

/-! ## 1. Single-Pass Halfword-Stream Decoder & Symbolic Executor -/

/-- Fast `NoQuantaRd` check on the 32-bit latched word at even `pc` given halfword pair
`(lo16, hi16)`, using `picoDecodeDirect` (equal to `picoDecodeAll` by `picoDecodeAll_eq_direct`). -/
noncomputable def checkNoQuantaRdPair (pc : BitVec 32) (lo16 hi16 : BitVec 16) : Bool :=
  let latched :=
    if pc.getLsbD 1 && (lo16.extractLsb' 0 2 != 3#2) then
      0#16 ++ lo16
    else
      hi16 ++ lo16
  let dec := picoDecodeDirect (decodeStage1Eval latched) (picoExpandRvc latched)
  dec.decoded_rs1 != 20#5 && dec.decoded_rs2 != 20#5

set_option genSizeOf false in
/-- Classified straight-line RV32IMC + Zmmul instruction handled by `execBioStep`. -/
inductive DecodedStepOp where
  | alu1 (rd : Reg) (isAuipc : Bool) (imm32 : BitVec 32)
  | aluImm (rd rs1 : Reg) (bop : SymBinOp) (imm32 : BitVec 32)
  | aluReg (rd rs1 rs2 : Reg) (bop : SymBinOp)
  | lw (rd rs1 : Reg) (imm32 : BitVec 32)
  | sw (rs2 rs1 : Reg) (imm32 : BitVec 32)
  deriving DecidableEq

/-- Extract a concrete 32-bit immediate from `ConstExpr.int64`. -/
noncomputable def constInt64? : ConstExpr → Option (BitVec 32)
  | .int64 imm64 => some (imm64.toBitVec.setWidth 32)
  | _ => none

/-- Extract `(baseReg, imm32)` from a `MemExpr` with `.int64` offset. -/
noncomputable def memInt64? : MemExpr → Option (Reg × BitVec 32)
  | ⟨b, .int64 imm64⟩ => some (b, imm64.toBitVec.setWidth 32)
  | _ => none

/-- Classify a decoded `Kraken.RISCV.Operation` into `DecodedStepOp` (flat 1-level match). -/
noncomputable def classifyStepOp : Operation → Option DecodedStepOp
  | .LUI rd imm => (constInt64? imm).map fun (v : BitVec 32) => .alu1 rd false (v <<< 12)
  | .AUIPC rd imm => (constInt64? imm).map fun (v : BitVec 32) => .alu1 rd true (v <<< 12)
  | .ADDI rd rs1 imm => (constInt64? imm).map fun v => .aluImm rd rs1 .add v
  | .SLTI rd rs1 imm => (constInt64? imm).map fun v => .aluImm rd rs1 .slt v
  | .SLTIU rd rs1 imm => (constInt64? imm).map fun v => .aluImm rd rs1 .sltu v
  | .XORI rd rs1 imm => (constInt64? imm).map fun v => .aluImm rd rs1 .xor v
  | .ORI rd rs1 imm => (constInt64? imm).map fun v => .aluImm rd rs1 .or v
  | .ANDI rd rs1 imm => (constInt64? imm).map fun v => .aluImm rd rs1 .and v
  | .SLLI rd rs1 sh => if sh < 32 then some (.aluImm rd rs1 .sll (BitVec.ofNat 32 sh)) else none
  | .SRLI rd rs1 sh => if sh < 32 then some (.aluImm rd rs1 .srl (BitVec.ofNat 32 sh)) else none
  | .SRAI rd rs1 sh => if sh < 32 then some (.aluImm rd rs1 .sra (BitVec.ofNat 32 sh)) else none
  | .ADD rd rs1 rs2 => some (.aluReg rd rs1 rs2 .add)
  | .SUB rd rs1 rs2 => some (.aluReg rd rs1 rs2 .sub)
  | .SLL rd rs1 rs2 => some (.aluReg rd rs1 rs2 .sll)
  | .SLT rd rs1 rs2 => some (.aluReg rd rs1 rs2 .slt)
  | .SLTU rd rs1 rs2 => some (.aluReg rd rs1 rs2 .sltu)
  | .XOR rd rs1 rs2 => some (.aluReg rd rs1 rs2 .xor)
  | .SRL rd rs1 rs2 => some (.aluReg rd rs1 rs2 .srl)
  | .SRA rd rs1 rs2 => some (.aluReg rd rs1 rs2 .sra)
  | .OR rd rs1 rs2 => some (.aluReg rd rs1 rs2 .or)
  | .AND rd rs1 rs2 => some (.aluReg rd rs1 rs2 .and)
  | .MUL rd rs1 rs2 => some (.aluReg rd rs1 rs2 .mul)
  | .MULH rd rs1 rs2 => some (.aluReg rd rs1 rs2 .mulh)
  | .MULHSU rd rs1 rs2 => some (.aluReg rd rs1 rs2 .mulhsu)
  | .MULHU rd rs1 rs2 => some (.aluReg rd rs1 rs2 .mulhu)
  | .LW rd mem => (memInt64? mem).map fun (b, v) => .lw rd b v
  | .SW rs2 mem => (memInt64? mem).map fun (b, v) => .sw rs2 b v
  | _ => none

/-- Static hardware/errata/no-quanta guard checked at every `execBioStep`. -/
noncomputable def checkStepGuard (lo16 hi16 nlo nhi : BitVec 16) (pc : BitVec 32)
    (d : DecodedBioInstr) : Bool :=
  let full32 := hi16 ++ lo16
  let nextPc := pc + BitVec.ofNat 32 d.size
  bioWellFormedInstr d && !bioQuantaRd d &&
  decide (d.size = 2 ∨ d.size = 4) &&
  decide ((classifyRv32imcWords lo16 full32).1 = d.size) &&
  decide (bioFifoRdMask d = archFifoRdMask d.instr.op) &&
  decide (bioEventRd d = archEventRd d.instr.op) &&
  decide (d.rd = opArchRd d.instr.op) &&
  checkNoQuantaRdPair nextPc nlo nhi

/-- Execute a classified `DecodedStepOp` symbolically on `st`, producing the updated state,
emitted IO ops, and symbolic observation. -/
noncomputable def execClassifiedOp (st : BioSymState) (lo16 hi16 : BitVec 16)
    (d : DecodedBioInstr) (sop : DecodedStepOp) :
    Option (BioSymState × List SymIoOp × SymObs) :=
  let full32 := hi16 ++ lo16
  let nextPc := st.pc + BitVec.ofNat 32 d.size
  match sop with
  | .alu1 rd isAuipc imm32 =>
    if decide (decodeMemAccessSpec lo16 full32 = none) then
      let wbVal : SymVal := .const (if isAuipc then st.pc + imm32 else imm32)
      match writeSymRd st.regs rd wbVal with
      | none => none
      | some (regs', wOps) =>
        some ({ st with pc := nextPc, regs := regs' }, wOps, ⟨st.pc, none⟩)
    else none
  | .aluImm rd rs1 bop imm32 =>
    if decide (decodeMemAccessSpec lo16 full32 = none) then
      match readSymOne st.dag st.nextVar st.regs rs1 with
      | none => none
      | some (d1, nv1, v1, rOps) =>
        match d1.applyBinOp bop v1 (.const imm32) with
        | none => none
        | some (d2, wbVal) =>
          match writeSymRd st.regs rd wbVal with
          | none => none
          | some (regs', wOps) =>
            some ({ st with pc := nextPc, dag := d2, nextVar := nv1, regs := regs' },
              rOps ++ wOps, ⟨st.pc, none⟩)
    else none
  | .aluReg rd rs1 rs2 bop =>
    if decide (decodeMemAccessSpec lo16 full32 = none) then
      match readSymTwo st.dag st.nextVar st.regs rs1 rs2 with
      | none => none
      | some (d1, nv1, v1, v2, rOps) =>
        match d1.applyBinOp bop v1 v2 with
        | none => none
        | some (d2, wbVal) =>
          match writeSymRd st.regs rd wbVal with
          | none => none
          | some (regs', wOps) =>
            some ({ st with pc := nextPc, dag := d2, nextVar := nv1, regs := regs' },
              rOps ++ wOps, ⟨st.pc, none⟩)
    else none
  | .lw rd rs1 imm32 =>
    if isSymGpr rs1 &&
        decide (decodeMemAccessSpec lo16 full32 =
          some (false, BitVec.ofNat 5 rs1.toNat, imm32, 4)) then
      match st.regs.get rs1 with
      | .ptr off =>
        let effOff := off + imm32
        let slot := effOff.toNat / 4
        if decide (effOff.toNat % 4 = 0 ∧ slot < st.nSlots) then
          match writeSymRd st.regs rd (st.mem.get st.depth slot) with
          | none => none
          | some (regs', wOps) =>
            some ({ st with pc := nextPc, regs := regs' }, wOps, ⟨st.pc, some (false, effOff, 4)⟩)
        else none
      | _ => none
    else none
  | .sw rs2 rs1 imm32 =>
    if isSymGpr rs1 && decide (d.raddr1 = rs1) &&
        decide (decodeMemAccessSpec lo16 full32 =
          some (true, BitVec.ofNat 5 rs1.toNat, imm32, 4)) then
      match st.regs.get rs1 with
      | .ptr off =>
        let effOff := off + imm32
        let slot := effOff.toNat / 4
        if decide (effOff.toNat % 4 = 0 ∧ slot < st.nSlots) then
          match readSymOne st.dag st.nextVar st.regs rs2 with
          | none => none
          | some (d1, nv1, v2, rOps) =>
            st.mem.withSet st.depth slot v2 fun mem' =>
              some ({ st with pc := nextPc, dag := d1, nextVar := nv1, mem := mem' },
                rOps, ⟨st.pc, some (true, effOff, 4)⟩)
        else none
      | _ => none
    else none

/-- Single-pass reflective decoder + symbolic step over a halfword stream `hws` starting at
`st.pc`. Checks all static hardware/errata/no-quanta/obs-spec invariants in O(1). -/
noncomputable def execBioStep (st : BioSymState) (hws : List (BitVec 16)) :
    Option (BioSymState × List (BitVec 16) × List SymIoOp × SymObs) :=
  match hws with
  | lo16 :: hi16 :: tail =>
    match bioDecode lo16 (hi16 ++ lo16) with
    | none => none
    | some d =>
      let restHws := if d.size = 4 then tail else hi16 :: tail
      match restHws with
      | nlo :: nhi :: _ =>
        if !checkStepGuard lo16 hi16 nlo nhi st.pc d then none
        else
          match classifyStepOp d.instr.op with
          | none => none
          | some sop =>
            match execClassifiedOp st lo16 hi16 d sop with
            | none => none
            | some (st1, ops, obs) => some (st1, restHws, ops, obs)
      | _ => none
  | _ => none

/-- Multi-step straight-line reflective block executor over halfword stream `hws`. -/
noncomputable def execBioBlock (st : BioSymState) (hws : List (BitVec 16)) :
    Nat → Option BioBlockResult
  | 0 => some { endState := st, ioOps := [], pcs := [], obs := [] }
  | n + 1 =>
    match execBioStep st hws with
    | none => none
    | some (st1, restHws, stepOps, stepObs) =>
      match execBioBlock st1 restHws n with
      | none => none
      | some res =>
        some { endState := res.endState
               ioOps := stepOps ++ res.ioOps
               pcs := st.pc :: res.pcs
               obs := stepObs :: res.obs }

/-- Convenience wrapper running `execBioBlock` directly on `img.textHalfwords` at `st.pc`. -/
noncomputable def execBioBlockImg (img : BioCryptoImage) (st : BioSymState) (nSteps : Nat) :
    Option BioBlockResult :=
  execBioBlock st (img.textHalfwords.drop (st.pc.toNat / 2)) nSteps

/-- Single-pass reflective decoder + symbolic step fetching halfwords in `<= romDepth` hops
via `PackedRomTree.getHalf` (O(log₄ N) random access instead of linear `List.drop`). -/
noncomputable def execBioStepRom (rom : PackedRomTree) (romDepth romLen : Nat)
    (st : BioSymState) : Option (BioSymState × List SymIoOp × SymObs) :=
  let idx := st.pc.toNat / 2
  if idx + 2 ≤ romLen then
    let lo16 := rom.getHalf romDepth idx
    let hi16 := rom.getHalf romDepth (idx + 1)
    match bioDecode lo16 (hi16 ++ lo16) with
    | none => none
    | some d =>
      let nIdx := if d.size = 4 then idx + 2 else idx + 1
      if nIdx + 2 ≤ romLen then
        let nlo := rom.getHalf romDepth nIdx
        let nhi := rom.getHalf romDepth (nIdx + 1)
        if !checkStepGuard lo16 hi16 nlo nhi st.pc d then none
        else
          match classifyStepOp d.instr.op with
          | none => none
          | some sop => execClassifiedOp st lo16 hi16 d sop
      else none
  else none

/-- Multi-step straight-line reflective block executor over a `PackedRomTree`. -/
noncomputable def execBioBlockRom (rom : PackedRomTree) (romDepth romLen : Nat)
    (st : BioSymState) : Nat → Option BioBlockResult
  | 0 => some { endState := st, ioOps := [], pcs := [], obs := [] }
  | n + 1 =>
    match execBioStepRom rom romDepth romLen st with
    | none => none
    | some (st1, stepOps, stepObs) =>
      match execBioBlockRom rom romDepth romLen st1 n with
      | none => none
      | some res =>
        some { endState := res.endState
               ioOps := stepOps ++ res.ioOps
               pcs := st.pc :: res.pcs
               obs := stepObs :: res.obs }

/-- Convenience wrapper running `execBioBlockRom` on `PackedRomTree.ofBioCryptoImage img depth`
(default depth `4`, `<= 4` hops for `4 KiB` BIO IMEM). -/
noncomputable def execBioBlockTree (img : BioCryptoImage) (st : BioSymState) (nSteps : Nat)
    (depth : Nat := 4) : Option BioBlockResult :=
  execBioBlockRom (PackedRomTree.ofBioCryptoImage img depth) depth
    img.textHalfwords.length st nSteps

/-! ## 2. Phase 1 / 2 / 3 Step Soundness Lemmas -/

private theorem noQuantaRdAt_of_checkPair {cid : CoreId} {sh : BioSharedState} {pc : BitVec 32}
    {lo16 hi16 : BitVec 16}
    (hlo : bioFetchHalf cid sh pc = lo16)
    (hw32 : bioFetchWord32 cid sh pc = hi16 ++ lo16)
    (hchk : checkNoQuantaRdPair pc lo16 hi16 = true) :
    NoQuantaRdAt cid sh pc := by
  unfold NoQuantaRdAt picoLatchedWord
  dsimp only
  rw [hlo, hw32, picoDecodeAll_eq_direct]
  unfold checkNoQuantaRdPair at hchk
  have hpair := (Bool.and_eq_true _ _).mp hchk
  exact ⟨bne_iff_ne.mp hpair.1, bne_iff_ne.mp hpair.2⟩

private theorem reg_beq_x0_false {r : Reg} (h : r ≠ .x0) : (r == .x0) = false := by
  cases r <;> first | exact absurd rfl h | rfl

private theorem execBioDatapathOp_reg_done (cid : CoreId) (sh : BioSharedState)
    (rf : RegFile 32) (pc32 : BitVec 32) (op : Operation) (sz : Nat) (rd : Reg) (v : BitVec 32)
    (heven : (pc32 + BitVec.ofNat 32 sz) &&& ~~~1#32 = pc32 + BitVec.ofNat 32 sz)
    (hnotF : isFenceOp op = false) (hrd : opArchRd op = if rd = .x0 then none else some rd)
    (hinterp : ∀ (lbl : Kraken.Labels) (s0 : Kraken.RISCV.MachineData 32)
        (k : Kraken.RISCV.MachineData 32 → Kraken.RISCV.Effects 32)
        (j : Int64 → Kraken.RISCV.MachineData 32 → Kraken.RISCV.Effects 32),
      letI := lbl
      let nextPc64 := Int64.ofBitVec ((pc32 + BitVec.ofNat 32 sz).zeroExtend 64)
      let p : Std.Rco Int64 := ⟨Int64.ofBitVec (pc32.zeroExtend 64), nextPc64⟩
      s0.regs = rf → Operation.interp Config.rv32imc op p s0 k j = s0.setReg rd v k) :
    execBioDatapathOp cid sh rf pc32 op sz (opArchRd op) =
      some (pc32 + BitVec.ofNat 32 sz, if rd = .x0 then none else some v, sh) := by
  have hpc : ((Int64.ofBitVec ((pc32 + BitVec.ofNat 32 sz).zeroExtend 64)).toBitVec.setWidth 32) &&&
      ~~~1#32 = pc32 + BitVec.ofNat 32 sz := by
    rw [sym_bv32_int64_setWidth32, heven]
  unfold execBioDatapathOp
  dsimp only
  rw [heven,
    hinterp ⟨fun _ => none⟩ { regs := rf, dmem := ∅, csrs := {} } _ _ rfl, hrd]
  by_cases h0 : rd = .x0
  · subst h0
    simp only [MachineData.setReg, ↓reduceIte, evalBioEffects, hpc, Option.map_none]
  · simp only [MachineData.setReg, h0, ↓reduceIte, evalBioEffects, hpc, Option.map_some,
      hnotF, Bool.false_eq_true, RegFile.get_set_same _ h0]

private theorem opArchRd_eq_ite (op : Operation) (rd : Reg)
    (h : opArchRd op = if (rd == .x0) then none else some rd) :
    opArchRd op = if rd = .x0 then none else some rd := by
  rw [h]
  by_cases h0 : rd = .x0
  · subst h0
    rfl
  · simp [h0, reg_beq_x0_false h0]

private theorem mem_loadInt_empty_w32 (addr : BitVec 32) :
    _root_.Mem.loadInt (∅ : _root_.Mem 32) addr MemWidth.W32.bytes = none := by
  rw [LeanQbe.T.mem_loadInt_def, LeanQbe.T.mem_loadBytes_def]
  simp [List.range, List.range.loop]

private theorem evalBioEffects_req_rw (cid : CoreId) (sh : BioSharedState)
    (addr : BitVec 32) (k : Unit → Kraken.RISCV.Effects 32) :
    evalBioEffects cid sh (Kraken.require_access .require_read_access addr 4#32 k) =
      evalBioEffects cid sh (k ()) ∧
    evalBioEffects cid sh (Kraken.require_access .require_write_access addr 4#32 k) =
      evalBioEffects cid sh (k ()) := by
  unfold Kraken.require_access
  dsimp only
  split <;> exact ⟨rfl, rfl⟩

private theorem isAligned_w32_of_mod4 {a : BitVec 32} (h : a.toNat % 4 = 0) :
    isAligned .W32 a = true := by
  unfold isAligned
  rw [beq_iff_eq]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and, Nat.zero_add,
    BitVec.getLsbD_zero]
  simp only [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq, decide_eq_false_iff_not]
  match i, hi with
  | 0, _ =>
    simp only [Nat.pow_zero]
    omega
  | 1, _ =>
    simp only [Nat.pow_one]
    omega

/-- Combined single-pass specification of `classifyStepOp`: `opSrcRegs`, `opArchRd`, and exact
`execBioDatapathOp` semantics proved in ONE single `cases op` elimination. -/
private def StepOpSpec (op : Operation) (s : DecodedStepOp) : Prop :=
  match s with
  | .alu1 rd isAuipc imm32 =>
    opSrcRegs op = (none, none) ∧
    opArchRd op = (if rd = .x0 then none else some rd) ∧
    ∀ cid sh rf pc32 sz,
      (pc32 + BitVec.ofNat 32 sz) &&& ~~~1#32 = pc32 + BitVec.ofNat 32 sz →
      execBioDatapathOp cid sh rf pc32 op sz (opArchRd op) =
        some (pc32 + BitVec.ofNat 32 sz,
          if rd = .x0 then none else some (if isAuipc then pc32 + imm32 else imm32), sh)
  | .aluImm rd rs1 bop imm32 =>
    opSrcRegs op = (some rs1, none) ∧
    opArchRd op = (if rd = .x0 then none else some rd) ∧
    ∀ cid sh rf pc32 sz,
      (pc32 + BitVec.ofNat 32 sz) &&& ~~~1#32 = pc32 + BitVec.ofNat 32 sz →
      execBioDatapathOp cid sh rf pc32 op sz (opArchRd op) =
        some (pc32 + BitVec.ofNat 32 sz,
          if rd = .x0 then none else some (bop.evalConcrete (rf.get rs1) imm32), sh)
  | .aluReg rd rs1 rs2 bop =>
    opSrcRegs op = (some rs1, some rs2) ∧
    opArchRd op = (if rd = .x0 then none else some rd) ∧
    ∀ cid sh rf pc32 sz,
      (pc32 + BitVec.ofNat 32 sz) &&& ~~~1#32 = pc32 + BitVec.ofNat 32 sz →
      execBioDatapathOp cid sh rf pc32 op sz (opArchRd op) =
        some (pc32 + BitVec.ofNat 32 sz,
          if rd = .x0 then none else some (bop.evalConcrete (rf.get rs1) (rf.get rs2)), sh)
  | .lw rd rs1 imm32 =>
    opSrcRegs op = (some rs1, none) ∧
    opArchRd op = (if rd = .x0 then none else some rd) ∧
    ∀ cid sh rf pc32 sz,
      (rf.get rs1 + imm32).toNat % 4 = 0 →
      (pc32 + BitVec.ofNat 32 sz) &&& ~~~1#32 = pc32 + BitVec.ofNat 32 sz →
      execBioDatapathOp cid sh rf pc32 op sz (opArchRd op) =
        some (pc32 + BitVec.ofNat 32 sz,
          if rd = .x0 then none else some (bioReadWord32 cid sh (rf.get rs1 + imm32)), sh)
  | .sw rs2 rs1 imm32 =>
    opSrcRegs op = (some rs1, some rs2) ∧
    opArchRd op = none ∧
    ∀ cid sh rf pc32 sz,
      (rf.get rs1 + imm32).toNat % 4 = 0 →
      (pc32 + BitVec.ofNat 32 sz) &&& ~~~1#32 = pc32 + BitVec.ofNat 32 sz →
      execBioDatapathOp cid sh rf pc32 op sz (opArchRd op) =
        some (pc32 + BitVec.ofNat 32 sz, none,
          bioWriteWord32 cid sh (rf.get rs1 + imm32) (rf.get rs2))

private theorem classifyStepOp_spec {op : Operation} {s : DecodedStepOp}
    (hcls : classifyStepOp op = some s) : StepOpSpec op s := by
  cases op
  case LUI rd' imm =>
    cases imm with
    | int64 imm64 =>
      dsimp only [classifyStepOp, constInt64?] at hcls
      simp only [Option.map_some, Option.some.injEq] at hcls
      subst hcls
      refine ⟨rfl, opArchRd_eq_ite _ rd' rfl, fun cid sh rf pc32 sz heven => ?_⟩
      exact execBioDatapathOp_reg_done cid sh rf pc32 _ sz rd' _ heven rfl
        (opArchRd_eq_ite _ rd' rfl)
        (fun _ _ _ _ _ => by
          dsimp only [Operation.interp, ConstExpr.interp!, Config.rv32imc, Config.bits, Xlen.bits]
          rw [BitVec.signExtend_eq]
          rfl)
    | _ =>
      dsimp only [classifyStepOp, constInt64?] at hcls
      cases hcls
  case AUIPC rd' imm =>
    cases imm with
    | int64 imm64 =>
      dsimp only [classifyStepOp, constInt64?] at hcls
      simp only [Option.map_some, Option.some.injEq] at hcls
      subst hcls
      refine ⟨rfl, opArchRd_eq_ite _ rd' rfl, fun cid sh rf pc32 sz heven => ?_⟩
      exact execBioDatapathOp_reg_done cid sh rf pc32 _ sz rd' _ heven rfl
        (opArchRd_eq_ite _ rd' rfl)
        (fun _ _ _ _ _ => by
          dsimp only [Operation.interp, ConstExpr.interp!, Config.rv32imc, Config.bits, Xlen.bits]
          rw [sym_bv32_int64_setWidth32, BitVec.signExtend_eq]
          rfl)
    | _ =>
      dsimp only [classifyStepOp, constInt64?] at hcls
      cases hcls
  case ADDI rd' rs1' imm | SLTI rd' rs1' imm | SLTIU rd' rs1' imm
      | XORI rd' rs1' imm | ORI rd' rs1' imm | ANDI rd' rs1' imm =>
    cases imm with
    | int64 imm64 =>
      dsimp only [classifyStepOp, constInt64?] at hcls
      simp only [Option.map_some, Option.some.injEq] at hcls
      subst hcls
      refine ⟨rfl, opArchRd_eq_ite _ rd' rfl, fun cid sh rf pc32 sz heven => ?_⟩
      exact execBioDatapathOp_reg_done cid sh rf pc32 _ sz rd' _ heven rfl
        (opArchRd_eq_ite _ rd' rfl)
        (fun _ _ _ _ hr => by
          dsimp only [Operation.interp, ConstExpr.interp!, SymBinOp.evalConcrete]
          rw [hr]
          try rfl)
    | _ =>
      dsimp only [classifyStepOp, constInt64?] at hcls
      cases hcls
  case SLLI rd' rs1' shamt | SRLI rd' rs1' shamt | SRAI rd' rs1' shamt =>
    dsimp only [classifyStepOp] at hcls
    by_cases hlt : shamt < 32
    · simp only [hlt, ↓reduceIte, Option.some.injEq] at hcls
      subst hcls
      have hsh : (BitVec.ofNat 32 shamt).toNat % 32 = shamt := by
        rw [BitVec.toNat_ofNat]
        omega
      refine ⟨rfl, opArchRd_eq_ite _ rd' rfl, fun cid sh rf pc32 sz heven => ?_⟩
      exact execBioDatapathOp_reg_done cid sh rf pc32 _ sz rd' _ heven rfl
        (opArchRd_eq_ite _ rd' rfl)
        (fun _ _ _ _ hr => by
          dsimp only [Operation.interp, Config.bits, Xlen.bits, SymBinOp.evalConcrete]
          rw [decide_eq_true hlt, hsh, hr])
    · simp only [hlt, ↓reduceIte] at hcls
      cases hcls
  case ADD rd' rs1' rs2' | SUB rd' rs1' rs2' | SLL rd' rs1' rs2' | SLT rd' rs1' rs2'
      | SLTU rd' rs1' rs2' | XOR rd' rs1' rs2' | SRL rd' rs1' rs2' | SRA rd' rs1' rs2'
      | OR rd' rs1' rs2' | AND rd' rs1' rs2' | MUL rd' rs1' rs2' | MULH rd' rs1' rs2'
      | MULHSU rd' rs1' rs2' | MULHU rd' rs1' rs2' =>
    dsimp only [classifyStepOp] at hcls
    simp only [Option.some.injEq] at hcls
    subst hcls
    refine ⟨rfl, opArchRd_eq_ite _ rd' rfl, fun cid sh rf pc32 sz heven => ?_⟩
    exact execBioDatapathOp_reg_done cid sh rf pc32 _ sz rd' _ heven rfl
      (opArchRd_eq_ite _ rd' rfl)
      (fun _ _ _ _ hr => by
        dsimp only [Operation.interp, SymBinOp.evalConcrete]
        rw [hr])
  case LW rd' mem =>
    rcases mem with ⟨b, ofs⟩
    cases ofs with
    | int64 imm64 =>
      dsimp only [classifyStepOp, memInt64?] at hcls
      simp only [Option.map_some, Option.some.injEq] at hcls
      subst hcls
      refine ⟨rfl, opArchRd_eq_ite _ rd' rfl, fun cid sh rf pc32 sz hal heven => ?_⟩
      have hpc :
          ((Int64.ofBitVec ((pc32 + BitVec.ofNat 32 sz).zeroExtend 64)).toBitVec.setWidth 32)
          &&& ~~~1#32 = pc32 + BitVec.ofNat 32 sz := by
        rw [sym_bv32_int64_setWidth32, heven]
      have hisAl := isAligned_w32_of_mod4 hal
      unfold execBioDatapathOp
      dsimp only [Operation.interp, MemExpr.eval, ConstExpr.interp!, Config.rv32imc,
        Config.bits, Xlen.bits]
      unfold MachineData.load
      simp only [hisAl, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        (evalBioEffects_req_rw cid sh _ _).1, heven]
      rw [mem_loadInt_empty_w32]
      dsimp only [evalBioEffects, MemWidth.bits]
      simp only [BitVec.setWidth_eq, BitVec.signExtend_eq]
      rw [opArchRd_eq_ite _ rd' rfl]
      by_cases h0 : rd' = .x0
      · subst h0
        simp only [MachineData.setReg, ↓reduceIte, evalBioEffects, hpc]
        rfl
      · simp only [MachineData.setReg, h0, ↓reduceIte, evalBioEffects, hpc,
          Option.map_some, isFenceOp, Bool.false_eq_true, RegFile.get_set_same _ h0]
        rfl
    | _ =>
      dsimp only [classifyStepOp, memInt64?] at hcls
      cases hcls
  case SW rs2' mem =>
    rcases mem with ⟨b, ofs⟩
    cases ofs with
    | int64 imm64 =>
      dsimp only [classifyStepOp, memInt64?] at hcls
      simp only [Option.map_some, Option.some.injEq] at hcls
      subst hcls
      refine ⟨rfl, rfl, fun cid sh rf pc32 sz hal heven => ?_⟩
      have hpc :
          ((Int64.ofBitVec ((pc32 + BitVec.ofNat 32 sz).zeroExtend 64)).toBitVec.setWidth 32)
          &&& ~~~1#32 = pc32 + BitVec.ofNat 32 sz := by
        rw [sym_bv32_int64_setWidth32, heven]
      have hisAl := isAligned_w32_of_mod4 hal
      unfold execBioDatapathOp
      dsimp only [Operation.interp, MemExpr.eval, ConstExpr.interp!, Config.rv32imc,
        Config.bits, Xlen.bits, opArchRd, bioDestReg]
      unfold MachineData.store
      simp only [hisAl, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        (evalBioEffects_req_rw cid sh _ _).2, heven]
      rw [mem_loadInt_empty_w32]
      dsimp only [evalBioEffects, MemWidth.bits]
      simp only [BitVec.setWidth_eq, hpc, Option.map_none]
      rfl
    | _ =>
      dsimp only [classifyStepOp, memInt64?] at hcls
      cases hcls
  all_goals cases hcls

private theorem classifyStepOp_not_branch {op : Operation} {s : DecodedStepOp}
    (h : classifyStepOp op = some s) :
    ∀ k rs1 rs2 imm64, op ≠ PicoBranchKind.toOp k rs1 rs2 imm64 := by
  intro k rs1 rs2 imm64 heq
  subst heq
  cases k <;> cases h

private theorem classifyStepOp_store_inv {op : Operation} {s : DecodedStepOp}
    (h : classifyStepOp op = some s) :
    ∀ k rs1 rs2 imm64, op = PicoStoreKind.toOp k rs1 rs2 imm64 →
      k = .sw ∧ s = .sw rs2 rs1 (imm64.toBitVec.setWidth 32) := by
  intro k rs1 rs2 imm64 heq
  subst heq
  cases k with
  | sb | sh => cases h
  | sw =>
    dsimp only [PicoStoreKind.toOp, classifyStepOp, memInt64?] at h
    simp only [Option.map_some, Option.some.injEq] at h
    exact ⟨rfl, h.symm⟩

private theorem archEvalRegs_get_one {cid : CoreId} {c : BioCoreState} {sh : BioSharedState}
    {benv : BioCoreEnv} {op : Operation} {r : Reg} (hs : opSrcRegs op = (some r, none)) :
    (archEvalRegs cid c sh benv op).get r = readBioReg cid c sh benv r := by
  unfold archEvalRegs
  rw [hs]
  dsimp only
  by_cases h16 : r.toNat ≥ 16
  · simp only [h16, ↓reduceIte]
    have hr0 : r ≠ .x0 := fun h => absurd (h ▸ h16) (by decide)
    exact RegFile.get_set_same _ hr0 _
  · simp only [h16, ↓reduceIte]
    have hlt : r.toNat < 16 := by omega
    rw [BioRegs.toRegFile_get_lt16 _ hlt]
    cases r <;> first | rfl | exact absurd hlt (by decide)

private theorem archEvalRegs_get_two {cid : CoreId} {c : BioCoreState} {sh : BioSharedState}
    {benv : BioCoreEnv} {op : Operation} {r1 r2 : Reg} (hs : opSrcRegs op = (some r1, some r2)) :
    (archEvalRegs cid c sh benv op).get r1 = readBioReg cid c sh benv r1 ∧
    (archEvalRegs cid c sh benv op).get r2 = readBioReg cid c sh benv r2 := by
  unfold archEvalRegs
  rw [hs]
  dsimp only
  have hBase : ∀ r : Reg, r.toNat < 16 → c.regs.toRegFile.get r = readBioReg cid c sh benv r := by
    intro r hlt
    rw [BioRegs.toRegFile_get_lt16 _ hlt]
    cases r <;> first | rfl | exact absurd hlt (by decide)
  constructor
  · by_cases h2 : r2.toNat ≥ 16
    · simp only [h2, ↓reduceIte]
      by_cases he : r2 = r1
      · subst he
        have hr0 : r2 ≠ .x0 := fun h => absurd (h ▸ h2) (by decide)
        exact RegFile.get_set_same _ hr0 _
      · rw [RegFile.get_set_of_ne _ he]
        by_cases h1 : r1.toNat ≥ 16
        · simp only [h1, ↓reduceIte]
          have hr0 : r1 ≠ .x0 := fun h => absurd (h ▸ h1) (by decide)
          exact RegFile.get_set_same _ hr0 _
        · simp only [h1, ↓reduceIte]
          exact hBase r1 (by omega)
    · simp only [h2, ↓reduceIte]
      by_cases h1 : r1.toNat ≥ 16
      · simp only [h1, ↓reduceIte]
        have hr0 : r1 ≠ .x0 := fun h => absurd (h ▸ h1) (by decide)
        exact RegFile.get_set_same _ hr0 _
      · simp only [h1, ↓reduceIte]
        exact hBase r1 (by omega)
  · by_cases h2 : r2.toNat ≥ 16
    · simp only [h2, ↓reduceIte]
      have hr0 : r2 ≠ .x0 := fun h => absurd (h ▸ h2) (by decide)
      exact RegFile.get_set_same _ hr0 _
    · simp only [h2, ↓reduceIte]
      by_cases h1 : r1.toNat ≥ 16
      · simp only [h1, ↓reduceIte]
        have hne : r1 ≠ r2 := fun he => h2 (he ▸ h1)
        rw [RegFile.get_set_of_ne _ hne]
        exact hBase r2 (by omega)
      · simp only [h1, ↓reduceIte]
        exact hBase r2 (by omega)

private theorem buildKrakenEvalRegs_get_raddr1 {cid : CoreId} {c : BioCoreState}
    {sh : BioSharedState} {benv : BioCoreEnv} {d : DecodedBioInstr} {r : Reg}
    (hr1 : d.raddr1 = r) :
    (buildKrakenEvalRegs cid c sh benv d).get r = readBioReg cid c sh benv r := by
  unfold buildKrakenEvalRegs
  rw [hr1]
  by_cases h2 : d.raddr2.toNat ≥ 16
  · simp only [h2, ↓reduceIte]
    by_cases he : d.raddr2 = r
    · rw [← he]
      have hr0 : d.raddr2 ≠ .x0 := fun h => absurd (h ▸ h2) (by decide)
      exact RegFile.get_set_same _ hr0 _
    · rw [RegFile.get_set_of_ne _ he]
      by_cases h1 : r.toNat ≥ 16
      · simp only [h1, ↓reduceIte]
        have hr0 : r ≠ .x0 := fun h => absurd (h ▸ h1) (by decide)
        exact RegFile.get_set_same _ hr0 _
      · simp only [h1, ↓reduceIte]
        have hlt : r.toNat < 16 := by omega
        rw [BioRegs.toRegFile_get_lt16 _ hlt]
        cases r <;> first | rfl | exact absurd hlt (by decide)
  · simp only [h2, ↓reduceIte]
    by_cases h1 : r.toNat ≥ 16
    · simp only [h1, ↓reduceIte]
      have hr0 : r ≠ .x0 := fun h => absurd (h ▸ h1) (by decide)
      exact RegFile.get_set_same _ hr0 _
    · simp only [h1, ↓reduceIte]
      have hlt : r.toNat < 16 := by omega
      rw [BioRegs.toRegFile_get_lt16 _ hlt]
      cases r <;> first | rfl | exact absurd hlt (by decide)

private theorem fifoMaskOfReg_eq (r : Reg) :
    fifoMaskOfReg r = match regToFifo? r with | some fid => 1#4 <<< fid.val | none => 0#4 := by
  cases r <;> rfl

private theorem checkArchReadBlock_of_one {c : BioCoreState} {sh : BioSharedState}
    {op : Operation} {r : Reg}
    (hs : opSrcRegs op = (some r, none))
    (hfe : firstEmptyFifo sh
      (match regToFifo? r with | some fid => 1#4 <<< fid.val | none => 0#4) = none)
    (hev : (r == .x30) = true → c.eventMask ≠ 0#32 → (c.eventMask &&& sh.aggregatedEvents) ≠ 0#32) :
    checkArchReadBlock c sh op = none ∧
    archFifoRdMask op = (match regToFifo? r with | some fid => 1#4 <<< fid.val | none => 0#4) := by
  have hf : archFifoRdMask op =
      (match regToFifo? r with | some fid => 1#4 <<< fid.val | none => 0#4) := by
    unfold archFifoRdMask
    rw [hs]
    dsimp only
    rw [fifoMaskOfReg_eq r]
    exact BitVec.or_zero
  have he : archEventRd op = (r == .x30) := by
    unfold archEventRd
    rw [hs]
    simp
  refine ⟨?_, hf⟩
  unfold checkArchReadBlock
  rw [hf, hfe, he]
  cases hr30 : (r == .x30)
  · rfl
  · by_cases hm : c.eventMask = 0#32
    · simp [hm]
    · have hneB : ((c.eventMask &&& sh.aggregatedEvents) == 0#32) = false :=
        beq_false_of_ne (hev hr30 hm)
      simp [hneB]

private theorem checkArchReadBlock_of_two {c : BioCoreState} {sh : BioSharedState}
    {op : Operation} {r1 r2 : Reg}
    (hs : opSrcRegs op = (some r1, some r2))
    (hfe : firstEmptyFifo sh
      ((match regToFifo? r1 with | some fid => 1#4 <<< fid.val | none => 0#4) |||
       (match regToFifo? r2 with | some fid => 1#4 <<< fid.val | none => 0#4)) = none)
    (hev : (r1 == .x30 || r2 == .x30) = true →
      c.eventMask ≠ 0#32 → (c.eventMask &&& sh.aggregatedEvents) ≠ 0#32) :
    checkArchReadBlock c sh op = none ∧
    archFifoRdMask op =
      ((match regToFifo? r1 with | some fid => 1#4 <<< fid.val | none => 0#4) |||
       (match regToFifo? r2 with | some fid => 1#4 <<< fid.val | none => 0#4)) := by
  have hf : archFifoRdMask op =
      ((match regToFifo? r1 with | some fid => 1#4 <<< fid.val | none => 0#4) |||
       (match regToFifo? r2 with | some fid => 1#4 <<< fid.val | none => 0#4)) := by
    unfold archFifoRdMask
    rw [hs]
    dsimp only
    rw [fifoMaskOfReg_eq r1, fifoMaskOfReg_eq r2]
  have he : archEventRd op = (r1 == .x30 || r2 == .x30) := by
    unfold archEventRd
    rw [hs]
    dsimp only
    rfl
  refine ⟨?_, hf⟩
  unfold checkArchReadBlock
  rw [hf, hfe, he]
  cases hr30 : (r1 == .x30 || r2 == .x30)
  · rfl
  · by_cases hm : c.eventMask = 0#32
    · simp [hm]
    · have hneB : ((c.eventMask &&& sh.aggregatedEvents) == 0#32) = false :=
        beq_false_of_ne (hev hr30 hm)
      simp [hneB]

/-! ## 3. Well-Formedness Preservation & Factored Single-Step Soundness -/

private theorem execClassifiedOp_meta {st st1 : BioSymState} {lo16 hi16 : BitVec 16}
    {d : DecodedBioInstr} {sop : DecodedStepOp} {stepOps : List SymIoOp} {stepObs : SymObs}
    (hle : st.nSlots ≤ 4 ^ st.depth) (hwf : st.Wf)
    (h : execClassifiedOp st lo16 hi16 d sop = some (st1, stepOps, stepObs)) :
    st1.Wf ∧ st.dag.Extends st1.dag ∧ st1.pc = st.pc + BitVec.ofNat 32 d.size ∧
    st1.depth = st.depth ∧ st1.nSlots = st.nSlots ∧
    (∀ op ∈ stepOps, op.Wf st1.dag) := by
  rcases hwf with ⟨hdWf, hrWf, hmWf⟩
  unfold execClassifiedOp at h
  cases sop with
  | alu1 rd isAuipc imm32 =>
    dsimp only at h
    split at h
    · cases hw : writeSymRd st.regs rd _ with
      | none =>
        rw [hw] at h
        cases h
      | some p =>
        rcases p with ⟨regs', wOps⟩
        rw [hw] at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl, rfl⟩
        obtain ⟨hr', ho'⟩ := writeSymRd_wf hrWf
          (show SymVal.Wf st.dag (.const (if isAuipc then st.pc + imm32 else imm32)) from trivial)
          hw
        exact ⟨⟨hdWf, hr', hmWf⟩, SymDag.extends_refl hdWf, rfl, rfl, rfl, ho'⟩
    · cases h
  | aluImm rd rs1 bop imm32 =>
    dsimp only at h
    split at h
    · cases hr : readSymOne st.dag st.nextVar st.regs rs1 with
      | none => simp [hr] at h
      | some p1 =>
        rcases p1 with ⟨d1, nv1, v1, rOps⟩
        rw [hr] at h
        dsimp only at h
        cases ha : d1.applyBinOp bop v1 (.const imm32) with
        | none => simp [ha] at h
        | some p2 =>
          rcases p2 with ⟨d2, wbVal⟩
          rw [ha] at h
          dsimp only at h
          cases hw : writeSymRd st.regs rd wbVal with
          | none => simp [hw] at h
          | some p3 =>
            rcases p3 with ⟨regs', wOps⟩
            rw [hw] at h
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl, rfl⟩
            obtain ⟨he1, hv1, ho1⟩ := readSymOne_wf hdWf hrWf hr
            obtain ⟨he2, hwb, _⟩ :=
              SymDag.applyBinOp_sound he1.2.1 hv1 (show SymVal.Wf d1 (.const imm32) from trivial) ha
            have he12 := SymDag.extends_trans he1 he2
            obtain ⟨hr', ho2⟩ := writeSymRd_wf (RegTree18.wf_of_extends he12 hrWf) hwb hw
            refine ⟨⟨he12.2.1, hr', WordTree4.slotsWf_of_extends he12 hmWf⟩,
              he12, rfl, rfl, rfl, fun op hm => (List.mem_append.mp hm).elim
                (fun h => SymIoOp.wf_of_extends he2 (ho1 op h)) (ho2 op)⟩
    · cases h
  | aluReg rd rs1 rs2 bop =>
    dsimp only at h
    split at h
    · cases hr : readSymTwo st.dag st.nextVar st.regs rs1 rs2 with
      | none => simp [hr] at h
      | some p1 =>
        rcases p1 with ⟨d1, nv1, v1, v2, rOps⟩
        rw [hr] at h
        dsimp only at h
        cases ha : d1.applyBinOp bop v1 v2 with
        | none => simp [ha] at h
        | some p2 =>
          rcases p2 with ⟨d2, wbVal⟩
          rw [ha] at h
          dsimp only at h
          cases hw : writeSymRd st.regs rd wbVal with
          | none => simp [hw] at h
          | some p3 =>
            rcases p3 with ⟨regs', wOps⟩
            rw [hw] at h
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl, rfl⟩
            obtain ⟨he1, hv1, hv2, ho1⟩ := readSymTwo_wf hdWf hrWf hr
            obtain ⟨he2, hwb, _⟩ := SymDag.applyBinOp_sound he1.2.1 hv1 hv2 ha
            have he12 := SymDag.extends_trans he1 he2
            obtain ⟨hr', ho2⟩ := writeSymRd_wf (RegTree18.wf_of_extends he12 hrWf) hwb hw
            refine ⟨⟨he12.2.1, hr', WordTree4.slotsWf_of_extends he12 hmWf⟩,
              he12, rfl, rfl, rfl, fun op hm => (List.mem_append.mp hm).elim
                (fun h => SymIoOp.wf_of_extends he2 (ho1 op h)) (ho2 op)⟩
    · cases h
  | lw rd rs1 imm32 =>
    dsimp only at h
    split at h
    · cases hreg : st.regs.get rs1 with
      | const _ | node _ => simp [hreg] at h
      | ptr off =>
        rw [hreg] at h
        dsimp only at h
        split at h
        · rename_i hslotD
          have hslot := of_decide_eq_true hslotD
          cases hw : writeSymRd st.regs rd (st.mem.get st.depth ((off + imm32).toNat / 4)) with
          | none =>
            rw [hw] at h
            cases h
          | some p =>
            rcases p with ⟨regs', wOps⟩
            rw [hw] at h
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl, rfl⟩
            obtain ⟨hr', ho'⟩ := writeSymRd_wf hrWf (hmWf _ hslot.2) hw
            exact ⟨⟨hdWf, hr', hmWf⟩, SymDag.extends_refl hdWf, rfl, rfl, rfl, ho'⟩
        · cases h
    · cases h
  | sw rs2 rs1 imm32 =>
    dsimp only at h
    split at h
    · cases hreg : st.regs.get rs1 with
      | const _ | node _ => simp [hreg] at h
      | ptr off =>
        rw [hreg] at h
        dsimp only at h
        split at h
        · rename_i hslotD
          have hslot := of_decide_eq_true hslotD
          cases hr : readSymOne st.dag st.nextVar st.regs rs2 with
          | none => simp [hr] at h
          | some p1 =>
            rcases p1 with ⟨d1, nv1, v2, rOps⟩
            rw [hr] at h
            dsimp only at h
            rw [WordTree4.withSet_eq] at h
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl, rfl⟩
            obtain ⟨he1, hv2, ho1⟩ := readSymOne_wf hdWf hrWf hr
            exact ⟨⟨he1.2.1, RegTree18.wf_of_extends he1 hrWf,
              WordTree4.slotsWf_set hle hslot.2
                (WordTree4.slotsWf_of_extends he1 hmWf) hv2⟩,
              he1, rfl, rfl, rfl, ho1⟩
        · cases h
    · cases h

private theorem execBioStep_meta {st st1 : BioSymState} {hws restHws : List (BitVec 16)}
    {stepOps : List SymIoOp} {stepObs : SymObs}
    (hle : st.nSlots ≤ 4 ^ st.depth) (hwf : st.Wf)
    (hstep : execBioStep st hws = some (st1, restHws, stepOps, stepObs)) :
    st1.Wf ∧ st.dag.Extends st1.dag ∧
    st1.depth = st.depth ∧ st1.nSlots = st.nSlots ∧
    (∀ op ∈ stepOps, op.Wf st1.dag) := by
  unfold execBioStep at hstep
  cases hws with
  | nil => cases hstep
  | cons lo16 tl =>
    cases tl with
    | nil => cases hstep
    | cons hi16 tail =>
      dsimp only at hstep
      cases hdec : bioDecode lo16 (hi16 ++ lo16) with
      | none => simp [hdec] at hstep
      | some d =>
        rw [hdec] at hstep
        dsimp only at hstep
        cases hrest : (if d.size = 4 then tail else hi16 :: tail) with
        | nil => simp [hrest] at hstep
        | cons nlo ntl =>
          rw [hrest] at hstep
          cases ntl with
          | nil => cases hstep
          | cons nhi ntail =>
            dsimp only at hstep
            split at hstep
            · cases hstep
            · cases hcls : classifyStepOp d.instr.op with
              | none => simp [hcls] at hstep
              | some sop =>
                rw [hcls] at hstep
                dsimp only at hstep
                cases hex : execClassifiedOp st lo16 hi16 d sop with
                | none => simp [hex] at hstep
                | some q =>
                  rcases q with ⟨st1', ops', obs'⟩
                  rw [hex] at hstep
                  simp only [Option.some.injEq, Prod.mk.injEq] at hstep
                  rcases hstep with ⟨rfl, rfl, rfl, rfl⟩
                  obtain ⟨hwf1, he1, _, hd1, hn1, ho1⟩ := execClassifiedOp_meta hle hwf hex
                  exact ⟨hwf1, he1, hd1, hn1, ho1⟩

private theorem execBioBlock_meta {st : BioSymState} {hws : List (BitVec 16)}
    {n : Nat} {res : BioBlockResult}
    (hle : st.nSlots ≤ 4 ^ st.depth) (hwf : st.Wf)
    (hrun : execBioBlock st hws n = some res) :
    res.endState.Wf ∧ st.dag.Extends res.endState.dag ∧
    res.endState.depth = st.depth ∧ res.endState.nSlots = st.nSlots ∧
    (∀ op ∈ res.ioOps, op.Wf res.endState.dag) ∧
    res.pcs.length = n ∧ res.obs.length = n := by
  induction n generalizing st hws res with
  | zero =>
    simp only [execBioBlock, Option.some.injEq] at hrun
    subst hrun
    exact ⟨hwf, SymDag.extends_refl hwf.1, rfl, rfl,
      fun _ hm => (List.not_mem_nil hm).elim, rfl, rfl⟩
  | succ m ih =>
    unfold execBioBlock at hrun
    cases hs : execBioStep st hws with
    | none => simp [hs] at hrun
    | some p =>
      rcases p with ⟨st1, restHws, stepOps, stepObs⟩
      rw [hs] at hrun
      dsimp only at hrun
      cases hr : execBioBlock st1 restHws m with
      | none => simp [hr] at hrun
      | some res' =>
        rw [hr] at hrun
        simp only [Option.some.injEq] at hrun
        subst hrun
        obtain ⟨hwf1, he1, hd1, hn1, ho1⟩ := execBioStep_meta hle hwf hs
        obtain ⟨hwfF, heF, hdF, hnF, hoF, hpL, hobL⟩ :=
          ih (hd1 ▸ hn1 ▸ hle) hwf1 hr
        refine ⟨hwfF, SymDag.extends_trans he1 heF, hdF.trans hd1, hnF.trans hn1, ?_,
          by simp [hpL], by simp [hobL]⟩
        intro op hm
        exact (List.mem_append.mp hm).elim
          (fun h => SymIoOp.wf_of_extends heF (ho1 op h)) (hoF op)

/-- Shared single-step soundness postcondition returned by `execClassifiedOp_sound`. -/
private structure StepSoundRes (cid : CoreId) (img : BioCryptoImage)
    (memBase : BitVec 32) (env : Nat → BitVec 32)
    (st st1 : BioSymState) (stepOps : List SymIoOp) (stepObs : SymObs)
    (c₀ : BioCoreState) (sh₀ : BioSharedState)
    (c₁ : BioCoreState) (sh₁ : BioSharedState) : Prop where
  step_eq : ∀ e : BioCoreEnv, stepCore cid c₀ sh₀ e = (c₁, sh₁, .stepped)
  pre_s : ∀ e : BioCoreEnv, StepPrecondStream cid c₀ sh₀ e
  exact_p : ∀ clk : BitVec 30,
    ExactCycleStepPrecond cid c₀ sh₀ { quantum := false, clkCount := clk }
  ma_eq : bioCoreMemAccess cid c₀ sh₀ = (stepObs.eval memBase).memAccess
  obs_pc : stepObs.pc = st.pc
  pc1 : c₁.pc = st1.pc
  tr1 : c₁.trapped = false
  pw1 : c₁.pendingWb = none
  im1 : ImemMatchesImage (sh₁.imems.get cid) img
  regs1 : SymRegsMatch memBase env st1.dag st1.regs c₁
  mem1 : SymMemMatch cid memBase env st1.dag st.depth st.nSlots st1.mem sh₁
  fr1 : LocalWindowFrame cid memBase st.nSlots sh₀ sh₁
  comm1 : SharedCommStateEq sh₁ (applyBioIoOps sh₀ (stepOps.map (SymIoOp.eval memBase env st1.dag)))
  imems_eq : sh₁.imems =
    match stepObs.memAccess with
    | some (true, off, _) =>
      (bioWriteWord32 cid sh₀ (memBase + off)
        ((st1.mem.get st.depth (off.toNat / 4)).eval memBase env st1.dag)).imems
    | _ => sh₀.imems

/-- Pack all non-store (`alu1`, `aluImm`, `aluReg`, `lw`) single-step invariants uniformly. -/
private theorem pack_nonstore_res {cid : CoreId} {img : BioCryptoImage}
    {memBase : BitVec 32} {env : Nat → BitVec 32}
    {st st1 : BioSymState} {d : DecodedBioInstr} {sop : DecodedStepOp}
    {stepOps : List SymIoOp} {stepObs : SymObs}
    {c₀ c₁ : BioCoreState} {sh₀ sh₁ : BioSharedState}
    (hwin : StackWindowOk img memBase st.depth st.nSlots)
    (hwf : st.Wf) (hext : st.dag.Extends st1.dag)
    (hnt : c₀.trapped = false) (hnp : c₀.pendingWb = none)
    (hpcEv : c₀.pc &&& ~~~1#32 = st.pc)
    (him0 : ImemMatchesImage (sh₀.imems.get cid) img)
    (hmem0 : SymMemMatch cid memBase env st.dag st.depth st.nSlots st.mem sh₀)
    (hdec : bioDecode (bioFetchHalf cid sh₀ (c₀.pc &&& ~~~1#32))
      (bioFetchWord32 cid sh₀ (c₀.pc &&& ~~~1#32)) = some d)
    (hcls : classifyStepOp d.instr.op = some sop)
    (hnoSt : ∀ k rs1 rs2 imm64, d.instr.op ≠ PicoStoreKind.toOp k rs1 rs2 imm64)
    (hRef : bioRefinableInstr d = true)
    (hqF : bioQuantaRd d = false)
    (hfMaskEq : bioFifoRdMask d = archFifoRdMask d.instr.op)
    (hevRdEq : bioEventRd d = archEventRd d.instr.op)
    (hrdEq : d.rd = opArchRd d.instr.op)
    (hnqrNext : NoQuantaRdAt cid sh₀ (st.pc + BitVec.ofNat 32 d.size))
    (hStep : ∀ e : BioCoreEnv, stepCore cid c₀ sh₀ e = (c₁, sh₁, .stepped))
    (hRbk : checkArchReadBlock c₀ sh₀ d.instr.op = none)
    (hWb : ∀ e r, opArchRd d.instr.op = some r →
      checkWriteBlock (popMaskedFifos sh₀ (archFifoRdMask d.instr.op)) e r = none)
    (hMa : bioCoreMemAccess cid c₀ sh₀ = (stepObs.eval memBase).memAccess)
    (hObsPc : stepObs.pc = st.pc)
    (hPc1 : c₁.pc = st.pc + BitVec.ofNat 32 d.size)
    (hSt1Pc : st1.pc = st.pc + BitVec.ofNat 32 d.size)
    (hSt1Mem : st1.mem = st.mem)
    (hTr1 : c₁.trapped = false) (hPw1 : c₁.pendingWb = none)
    (hRegs1 : SymRegsMatch memBase env st1.dag st1.regs c₁)
    (hShAll : sh₁ = applyBioIoOps sh₀ (stepOps.map (SymIoOp.eval memBase env st1.dag)))
    (hNotStObs : ∀ off w, stepObs.memAccess ≠ some (true, off, w)) :
    ∃ c' sh', StepSoundRes cid img memBase env st st1 stepOps stepObs c₀ sh₀ c' sh' := by
  have hNotBr := classifyStepOp_not_branch hcls
  obtain ⟨hFr, hImEq, hExtEq, hFltEq⟩ :=
    sym_applyBioIoOps_localWindowFrame cid memBase st.nSlots sh₀
      (stepOps.map (SymIoOp.eval memBase env st1.dag))
  have hdecSt : bioDecode (bioFetchHalf cid sh₀ st.pc) (bioFetchWord32 cid sh₀ st.pc) = some d := by
    rwa [hpcEv] at hdec
  have hPre : ∀ e : BioCoreEnv, StepPrecond cid c₀ sh₀ e := fun _ => by
    unfold StepPrecond
    simp only [hnt, Bool.false_eq_true, ↓reduceIte, hnp, hpcEv, hdecSt]
    exact ⟨hRef, hnqrNext, fun k rs1 rs2 imm64 h => absurd h (hnoSt k rs1 rs2 imm64)⟩
  refine ⟨c₁, sh₁, ⟨hStep,
    fun e => ⟨hPre e, by
      simp only [hnt, Bool.false_eq_true, ↓reduceIte, hnp, hpcEv, hdecSt]
      exact fun k rs1 rs2 imm64 h => absurd h (hNotBr k rs1 rs2 imm64)⟩,
    fun clk => ⟨hPre _,
      by
        show NoQuantaRdAt cid sh₀ (stepCore cid c₀ sh₀ _).1.pc
        rw [hStep, hPc1]
        exact hnqrNext,
      d, hdec,
      by
        unfold checkReadBlock
        rw [hqF, hfMaskEq, hevRdEq]
        exact hRbk,
      fun r hr => by
        rw [hrdEq] at hr
        rw [hfMaskEq]
        exact hWb _ r hr,
      fun k rs1 rs2 imm64 h => absurd h (hNotBr k rs1 rs2 imm64)⟩,
    hMa, hObsPc, hPc1.trans hSt1Pc.symm, hTr1, hPw1,
    sym_imemMatchesImage_of_frame hwin (hShAll ▸ hFr) him0,
    hRegs1,
    fun i hi => by
      have hRw : ∀ a, bioReadWord32 cid sh₁ a = bioReadWord32 cid sh₀ a := fun a => by
        unfold bioReadWord32
        rw [hShAll, hImEq, hExtEq, hFltEq]
      rw [hRw, hSt1Mem]
      exact symMemMatch_of_extends hext hwf.2.2 hmem0 i hi,
    hShAll ▸ hFr,
    hShAll ▸ sharedCommStateEq_refl _,
    by cases hma : stepObs.memAccess with
       | none => rw [hShAll, hImEq]
       | some t =>
         rcases t with ⟨isSt, off, w⟩
         cases isSt with
         | false => rw [hShAll, hImEq]
         | true => exact absurd hma (hNotStObs off w)⟩⟩

private theorem execSw_sound {cid : CoreId} {img : BioCryptoImage}
    {memBase : BitVec 32} {env : Nat → BitVec 32}
    {st st1 : BioSymState} {lo16 hi16 : BitVec 16} {d : DecodedBioInstr}
    {rs2 rs1 : Reg} {imm32 : BitVec 32} {stepOps : List SymIoOp} {stepObs : SymObs}
    {c₀ : BioCoreState} {sh₀ : BioSharedState}
    (hwin : StackWindowOk img memBase st.depth st.nSlots)
    (hwf : st.Wf) (hnt : c₀.trapped = false) (hnp : c₀.pendingWb = none)
    (hpcEv : c₀.pc &&& ~~~1#32 = st.pc)
    (hnextAnd : (st.pc + BitVec.ofNat 32 d.size) &&& ~~~1#32 = st.pc + BitVec.ofNat 32 d.size)
    (hnextNat : (st.pc + BitVec.ofNat 32 d.size).toNat < 2 * img.textHalfwords.length)
    (him0 : ImemMatchesImage (sh₀.imems.get cid) img)
    (hregs : SymRegsMatch memBase env st.dag st.regs c₀)
    (hmem : SymMemMatch cid memBase env st.dag st.depth st.nSlots st.mem sh₀)
    (hloFetch : bioFetchHalf cid sh₀ st.pc = lo16)
    (hfullFetch : bioFetchWord32 cid sh₀ st.pc = hi16 ++ lo16)
    (hdec : bioDecode (bioFetchHalf cid sh₀ (c₀.pc &&& ~~~1#32))
      (bioFetchWord32 cid sh₀ (c₀.pc &&& ~~~1#32)) = some d)
    (hdWf : bioWellFormedInstr d = true) (hqF : bioQuantaRd d = false)
    (hfMaskEq : bioFifoRdMask d = archFifoRdMask d.instr.op)
    (hevRdEq : bioEventRd d = archEventRd d.instr.op)
    (hrdEq : d.rd = opArchRd d.instr.op)
    (hnqrNext : NoQuantaRdAt cid sh₀ (st.pc + BitVec.ofNat 32 d.size))
    (hcls : classifyStepOp d.instr.op = some (.sw rs2 rs1 imm32))
    (hex : execClassifiedOp st lo16 hi16 d (.sw rs2 rs1 imm32) = some (st1, stepOps, stepObs))
    (hio : SymIoReady memBase env st1.dag sh₀ stepOps) :
    ∃ c₁ sh₁, StepSoundRes cid img memBase env st st1 stepOps stepObs c₀ sh₀ c₁ sh₁ := by
  have hClean : ∀ e : BioCoreEnv,
      stepCore cid c₀ sh₀ e = stepCoreCleanOp cid c₀ sh₀ e d.instr.op d.size :=
    fun e => stepCore_eq_clean_of_wellFormed cid c₀ sh₀ e hnt hnp hdec hdWf
  have hRef := bioWellFormedInstr_implies_refinable hdWf
  obtain ⟨hSrc, hRd, hDp⟩ := classifyStepOp_spec hcls
  have hNotBr := classifyStepOp_not_branch hcls
  unfold execClassifiedOp at hex
  dsimp only at hex
  split at hex
  · rename_i hCond
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hCond
    obtain ⟨⟨hgpr1, hraddr1⟩, hmaEq⟩ := hCond
    cases hreg : st.regs.get rs1 with
    | const _ | node _ => simp [hreg] at hex
    | ptr off =>
      rw [hreg] at hex
      dsimp only at hex
      split at hex
      · rename_i hslotD
        obtain ⟨hoffAl, hslotLt⟩ := of_decide_eq_true hslotD
        let effOff := off + imm32
        let slot := effOff.toNat / 4
        cases hr : readSymOne st.dag st.nextVar st.regs rs2 with
        | none => simp [hr] at hex
        | some p1 =>
          rcases p1 with ⟨d1, nv1, v2, rOps⟩
          rw [hr] at hex
          dsimp only at hex
          rw [WordTree4.withSet_eq] at hex
          simp only [Option.some.injEq, Prod.mk.injEq] at hex
          rcases hex with ⟨rfl, rfl, rfl⟩
          obtain ⟨he1, _, _⟩ := readSymOne_wf hwf.1 hwf.2.1 hr
          have hnf1 : regToFifo? rs1 = none := by
            cases rs1 <;> first | rfl | exact absurd hgpr1 (by decide)
          have hn30_1 : (rs1 == .x30) = false := by
            cases rs1 <;> first | rfl | exact absurd hgpr1 (by decide)
          let shR := popMaskedFifos sh₀ (archFifoRdMask d.instr.op)
          have hReadS : ∀ e : BioCoreEnv,
              checkArchReadBlock c₀ sh₀ d.instr.op = none ∧
              readBioReg cid c₀ sh₀ e rs2 = v2.eval memBase env d1 ∧
              shR = applyBioIoOps sh₀ (rOps.map (SymIoOp.eval memBase env d1)) := fun e => by
            obtain ⟨hfe, hev, hrd2, hpop⟩ :=
              readSymOne_sound (benv := e) hwf.1 hwf.2.1 hregs hr hio
            have hfMask : archFifoRdMask d.instr.op =
                match regToFifo? rs2 with | some fid => 1#4 <<< fid.val | none => 0#4 := by
              unfold archFifoRdMask
              rw [hSrc]
              dsimp only
              rw [fifoMaskOfReg_eq rs1, fifoMaskOfReg_eq rs2, hnf1]
              exact BitVec.zero_or
            have hfe' : firstEmptyFifo sh₀ (archFifoRdMask d.instr.op) = none :=
              hfMask.symm ▸ hfe
            have hrb : checkArchReadBlock c₀ sh₀ d.instr.op = none := by
              unfold checkArchReadBlock archEventRd
              rw [hfe', hSrc]
              have hopt : (some rs1 == some Reg.x30) = false := hn30_1
              have hopt2 : (some rs2 == some Reg.x30) = (rs2 == Reg.x30) := rfl
              simp only [hopt, hopt2, Bool.false_or]
              cases hr30 : (rs2 == .x30)
              · rfl
              · by_cases hm : c₀.eventMask = 0#32
                · simp [hm]
                · simp [beq_false_of_ne (hev hr30 hm)]
            exact ⟨hrb, hrd2, by
              dsimp only [shR]
              rw [hfMask]
              exact hpop⟩
          have hShREq := (hReadS { quantum := false, clkCount := 0#30 }).2.2
          have hOffEq : effOff = BitVec.ofNat 32 (4 * slot) := by
            apply BitVec.eq_of_toNat_eq
            dsimp only [effOff, slot]
            have hLt : 4 * ((off + imm32).toNat / 4) < 2 ^ 32 :=
              Nat.lt_of_le_of_lt (Nat.mul_div_le _ 4) (off + imm32).isLt
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hLt]
            omega
          have hAddrEq : (memBase + off) + imm32 = memBase + BitVec.ofNat 32 (4 * slot) := by
            rw [BitVec.add_assoc, ← hOffEq]
          have hAddrAl : (memBase + off + imm32).toNat % 4 = 0 := by
            rw [hAddrEq, BitVec.toNat_add, BitVec.toNat_ofNat]
            rcases hwin with ⟨hAl, _, hHi, _⟩
            have h4lt : 4 * slot < 2 ^ 32 := by
              dsimp only [slot, effOff]
              omega
            have hsumLt : memBase.toNat + 4 * slot < 2 ^ 32 := by
              dsimp only [slot, effOff]
              omega
            rw [Nat.mod_eq_of_lt h4lt, Nat.mod_eq_of_lt hsumLt]
            omega
          let shW := bioWriteWord32 cid shR
            (memBase + BitVec.ofNat 32 (4 * slot)) (v2.eval memBase env d1)
          have hStepEq : ∀ e : BioCoreEnv,
              stepCore cid c₀ sh₀ e =
                ({ c₀ with pc := st.pc + BitVec.ofNat 32 d.size }, shW, .stepped) := fun e => by
            rw [hClean e]
            unfold stepCoreCleanOp
            dsimp only
            obtain ⟨hrb, hrd2, _⟩ := hReadS e
            have hEv := archEvalRegs_get_two (cid := cid) (c := c₀) (sh := sh₀) (benv := e) hSrc
            have hBase : (archEvalRegs cid c₀ sh₀ e d.instr.op).get rs1 = memBase + off := by
              rw [hEv.1, sym_readBioReg_gpr hregs hgpr1, hreg]
              rfl
            rw [hpcEv, hrb]
            dsimp only
            rw [hDp cid shR _ st.pc d.size (hBase.symm ▸ hAddrAl) hnextAnd,
              hRd, hBase, hEv.2, hrd2, hAddrEq]
          obtain ⟨hFrR, hImEqR, hExtEqR, hFltEqR⟩ :=
            sym_applyBioIoOps_localWindowFrame cid memBase st.nSlots sh₀
              (rOps.map (SymIoOp.eval memBase env d1))
          obtain ⟨hFrW, hCommW, hSlotRd, _⟩ :=
            sym_bioWriteWord32_local_props (sh := shR) (val := v2.eval memBase env d1) hwin hslotLt
          have hFrAll := LocalWindowFrame.trans (hShREq ▸ hFrR) hFrW
          have hImLen : (imemWordsOfImage img).length =
              (img.textHalfwords.length + 1) / 2 + img.rodataWords.length := by
            simp [imemWordsOfImage, packHalfwordsToWords32_length]
          have hdecSt :
              bioDecode (bioFetchHalf cid sh₀ st.pc) (bioFetchWord32 cid sh₀ st.pc) = some d := by
            rwa [hpcEv] at hdec
          have hPre : ∀ e : BioCoreEnv, StepPrecond cid c₀ sh₀ e := fun e => by
            unfold StepPrecond
            simp only [hnt, Bool.false_eq_true, ↓reduceIte, hnp, hpcEv, hdecSt]
            refine ⟨hRef, hnqrNext, fun k rs1' rs2' imm64 hOpEq => ?_⟩
            obtain ⟨hkSw, hSopEq⟩ := classifyStepOp_store_inv hcls k rs1' rs2' imm64 hOpEq
            subst hkSw
            injection hSopEq with hrs2Eq hrs1Eq himmEq
            subst hrs2Eq hrs1Eq
            dsimp only
            rw [← himmEq, buildKrakenEvalRegs_get_raddr1 hraddr1,
              sym_readBioReg_gpr hregs hgpr1, hreg]
            dsimp only [SymVal.eval]
            rw [hAddrEq]
            have hBel := (sym_bioWriteWord32_local_props (cid := cid)
              (sh := popMaskedFifos sh₀ (bioFifoRdMask d))
              (val := (buildKrakenEvalRegs cid c₀ sh₀ e d).get rs2) hwin hslotLt).2.2.2
            rcases hwin with ⟨_, hLo, hHi, _⟩
            have hN0 : (st.pc + BitVec.ofNat 32 d.size).toNat < memBase.toNat := by omega
            have hN2 : (st.pc + BitVec.ofNat 32 d.size + 2#32).toNat < memBase.toNat := by
              rw [BitVec.toNat_add, BitVec.toNat_ofNat]
              omega
            have hN4 : (st.pc + BitVec.ofNat 32 d.size + 4#32).toNat < memBase.toNat := by
              rw [BitVec.toNat_add, BitVec.toNat_ofNat]
              omega
            exact ⟨hBel _ hN0, hBel _ hN2, hBel _ hN4⟩
          exact ⟨{ c₀ with pc := st.pc + BitVec.ofNat 32 d.size }, shW, ⟨hStepEq,
            fun e => ⟨hPre e, by
              simp only [hnt, Bool.false_eq_true, ↓reduceIte, hnp, hpcEv, hdecSt]
              exact fun k rs1' rs2' imm64 h => absurd h (hNotBr k rs1' rs2' imm64)⟩,
            fun clk => ⟨hPre _,
              (by
                show NoQuantaRdAt cid sh₀ (stepCore cid c₀ sh₀ _).1.pc
                rw [hStepEq]
                exact hnqrNext),
              ⟨d, hdec,
                (by
                  unfold checkReadBlock
                  rw [hqF, hfMaskEq, hevRdEq]
                  exact (hReadS { quantum := false, clkCount := 0#30 }).1),
                (fun r hr => by
                  rw [hrdEq, hRd] at hr
                  cases hr),
                (fun k rs1' rs2' imm64 h => absurd h (hNotBr k rs1' rs2' imm64))⟩⟩,
            by unfold bioCoreMemAccess
               simp only [hnt, Bool.false_eq_true, ↓reduceIte, hpcEv,
                 hloFetch, hfullFetch, hmaEq, sym_bioGprVal_eq_regs hregs hgpr1, hreg]
               dsimp only [SymVal.eval, SymObs.eval, Option.map]
               rw [BitVec.add_assoc],
            rfl, rfl, hnt, hnp,
            sym_imemMatchesImage_of_frame hwin hFrAll him0,
            symRegsMatch_of_extends he1 hwf.2.1 hregs,
            fun i hi => by
              rw [hSlotRd i hi,
                WordTree4.get_set st.depth st.mem slot i v2
                  (Nat.lt_of_lt_of_le hslotLt hwin.2.2.2) (Nat.lt_of_lt_of_le hi hwin.2.2.2)]
              split
              · rfl
              · have hRw : bioReadWord32 cid shR (memBase + BitVec.ofNat 32 (4 * i)) =
                    bioReadWord32 cid sh₀ (memBase + BitVec.ofNat 32 (4 * i)) := by
                  unfold bioReadWord32
                  rw [hShREq, hImEqR, hExtEqR, hFltEqR]
                rw [hRw]
                exact symMemMatch_of_extends he1 hwf.2.2 hmem i hi,
            hFrAll, hShREq ▸ hCommW,
            by dsimp only [shW]
               rw [WordTree4.get_set st.depth st.mem slot slot v2
                 (Nat.lt_of_lt_of_le hslotLt hwin.2.2.2) (Nat.lt_of_lt_of_le hslotLt hwin.2.2.2),
                 ite_eq_left rfl, ← hOffEq]
               unfold bioWriteWord32 bioWriteMasked
               rw [hShREq, hFltEqR, hImEqR]
               cases routeAddr sh₀.filter (memBase + effOff) <;> simp [hImEqR]⟩⟩
      · cases hex
  · cases hex

private theorem execClassifiedOp_sound {cid : CoreId} {img : BioCryptoImage}
    {memBase : BitVec 32} {env : Nat → BitVec 32}
    {st st1 : BioSymState} {lo16 hi16 : BitVec 16} {d : DecodedBioInstr} {sop : DecodedStepOp}
    {stepOps : List SymIoOp} {stepObs : SymObs}
    {c₀ : BioCoreState} {sh₀ : BioSharedState}
    (hwin : StackWindowOk img memBase st.depth st.nSlots)
    (hwf : st.Wf) (hnt : c₀.trapped = false) (hnp : c₀.pendingWb = none)
    (hpcEv : c₀.pc &&& ~~~1#32 = st.pc)
    (hnextAnd : (st.pc + BitVec.ofNat 32 d.size) &&& ~~~1#32 = st.pc + BitVec.ofNat 32 d.size)
    (hnextNat : (st.pc + BitVec.ofNat 32 d.size).toNat < 2 * img.textHalfwords.length)
    (him0 : ImemMatchesImage (sh₀.imems.get cid) img)
    (hregs : SymRegsMatch memBase env st.dag st.regs c₀)
    (hmem : SymMemMatch cid memBase env st.dag st.depth st.nSlots st.mem sh₀)
    (hloFetch : bioFetchHalf cid sh₀ st.pc = lo16)
    (hfullFetch : bioFetchWord32 cid sh₀ st.pc = hi16 ++ lo16)
    (hdec : bioDecode (bioFetchHalf cid sh₀ (c₀.pc &&& ~~~1#32))
      (bioFetchWord32 cid sh₀ (c₀.pc &&& ~~~1#32)) = some d)
    (hdWf : bioWellFormedInstr d = true) (hqF : bioQuantaRd d = false)
    (hfMaskEq : bioFifoRdMask d = archFifoRdMask d.instr.op)
    (hevRdEq : bioEventRd d = archEventRd d.instr.op)
    (hrdEq : d.rd = opArchRd d.instr.op)
    (hnqrNext : NoQuantaRdAt cid sh₀ (st.pc + BitVec.ofNat 32 d.size))
    (hcls : classifyStepOp d.instr.op = some sop)
    (hex : execClassifiedOp st lo16 hi16 d sop = some (st1, stepOps, stepObs))
    (hio : SymIoReady memBase env st1.dag sh₀ stepOps) :
    ∃ c₁ sh₁, StepSoundRes cid img memBase env st st1 stepOps stepObs c₀ sh₀ c₁ sh₁ := by
  have hClean : ∀ e : BioCoreEnv,
      stepCore cid c₀ sh₀ e = stepCoreCleanOp cid c₀ sh₀ e d.instr.op d.size :=
    fun e => stepCore_eq_clean_of_wellFormed cid c₀ sh₀ e hnt hnp hdec hdWf
  have hRef := bioWellFormedInstr_implies_refinable hdWf
  have hSpec := classifyStepOp_spec hcls
  cases sop with
  | sw rs2 rs1 imm32 =>
    exact execSw_sound hwin hwf hnt hnp hpcEv hnextAnd hnextNat him0 hregs hmem
      hloFetch hfullFetch hdec hdWf hqF hfMaskEq hevRdEq hrdEq hnqrNext hcls hex hio
  | alu1 rd isAuipc imm32 =>
    obtain ⟨hSrc, hRd, hDp⟩ := hSpec
    unfold execClassifiedOp at hex
    dsimp only at hex
    split at hex
    · rename_i hmaD
      have hmaNone := of_decide_eq_true hmaD
      cases hw : writeSymRd st.regs rd (.const (if isAuipc then st.pc + imm32 else imm32)) with
      | none => simp [hw] at hex
      | some p =>
        rcases p with ⟨regs', wOps⟩
        rw [hw] at hex
        simp only [Option.some.injEq, Prod.mk.injEq] at hex
        rcases hex with ⟨rfl, rfl, rfl⟩
        have hf0 : archFifoRdMask d.instr.op = 0#4 := by
          unfold archFifoRdMask
          rw [hSrc]
          rfl
        have hRbk : checkArchReadBlock c₀ sh₀ d.instr.op = none := by
          unfold checkArchReadBlock archEventRd
          rw [hf0, hSrc]
          rfl
        have hW0 := fun e : BioCoreEnv => writeSymRd_sound (benv := e) hregs hw hio
        rcases hdw : applyDeviceWrite c₀ sh₀ rd
            (if isAuipc then st.pc + imm32 else imm32) with ⟨cW, shW⟩
        have hStepEq : ∀ e : BioCoreEnv,
            stepCore cid c₀ sh₀ e =
              ({ cW with pc := st.pc + BitVec.ofNat 32 d.size }, shW, .stepped) := fun e => by
          rw [hClean e]
          unfold stepCoreCleanOp
          dsimp only
          rw [hpcEv, hRbk, hf0, sym_popMaskedFifos_zero]
          dsimp only
          rw [hDp cid sh₀ _ st.pc d.size hnextAnd, hRd]
          by_cases hr0 : rd = .x0
          · subst hr0
            simp only [↓reduceIte]
            have : (cW, shW) = (c₀, sh₀) := hdw.symm
            rcases Prod.mk.inj this with ⟨rfl, rfl⟩
            rfl
          · simp only [hr0, ↓reduceIte, (hW0 e).1, hdw]
        have hWres := hW0 { quantum := false, clkCount := 0#30 }
        dsimp only [SymVal.eval] at hWres
        rw [hdw] at hWres
        obtain ⟨_, hRegs', hTr', hPw', hShEq⟩ := hWres
        exact pack_nonstore_res hwin hwf (SymDag.extends_refl hwf.1) hnt hnp hpcEv him0 hmem
          hdec hcls
          (fun k rs1 rs2 imm64 h => by cases (classifyStepOp_store_inv hcls k rs1 rs2 imm64 h).2)
          hRef hqF hfMaskEq hevRdEq hrdEq hnqrNext hStepEq hRbk
          (fun e r hr => by
            rw [hRd] at hr
            split at hr
            · cases hr
            · simp only [Option.some.injEq] at hr
              subst hr
              rw [hf0, sym_popMaskedFifos_zero]
              exact (hW0 e).1)
          (by
            unfold bioCoreMemAccess
            simp only [hnt, Bool.false_eq_true, ↓reduceIte, hpcEv, hloFetch, hfullFetch, hmaNone]
            rfl)
          rfl rfl rfl rfl (hTr'.trans hnt) (hPw'.trans hnp) hRegs' hShEq (fun _ _ h => nomatch h)
    · cases hex
  | aluImm rd rs1 bop imm32 =>
    obtain ⟨hSrc, hRd, hDp⟩ := hSpec
    unfold execClassifiedOp at hex
    dsimp only at hex
    split at hex
    · rename_i hmaD
      have hmaNone := of_decide_eq_true hmaD
      cases hr : readSymOne st.dag st.nextVar st.regs rs1 with
      | none => simp [hr] at hex
      | some p1 =>
        rcases p1 with ⟨d1, nv1, v1, rOps⟩
        rw [hr] at hex
        dsimp only at hex
        cases ha : d1.applyBinOp bop v1 (.const imm32) with
        | none => simp [ha] at hex
        | some p2 =>
          rcases p2 with ⟨d2, wbVal⟩
          rw [ha] at hex
          dsimp only at hex
          cases hw : writeSymRd st.regs rd wbVal with
          | none => simp [hw] at hex
          | some p3 =>
            rcases p3 with ⟨regs', wOps⟩
            rw [hw] at hex
            simp only [Option.some.injEq, Prod.mk.injEq] at hex
            rcases hex with ⟨rfl, rfl, rfl⟩
            obtain ⟨he1, hv1, ho1⟩ := readSymOne_wf hwf.1 hwf.2.1 hr
            obtain ⟨he2, _, hwbEval⟩ :=
              SymDag.applyBinOp_sound he1.2.1 hv1 (show SymVal.Wf d1 (.const imm32) from trivial) ha
            have he12 := SymDag.extends_trans he1 he2
            rw [symIoReady_append] at hio
            have hioR := (symIoReady_congr_dag he2 ho1).mp hio.1
            have hMapR : rOps.map (SymIoOp.eval memBase env d2) =
                rOps.map (SymIoOp.eval memBase env d1) :=
              List.map_congr_left fun op hop => SymIoOp.eval_of_extends memBase env he2 (ho1 op hop)
            let shR := popMaskedFifos sh₀ (archFifoRdMask d.instr.op)
            have hReadS : ∀ e : BioCoreEnv,
                checkArchReadBlock c₀ sh₀ d.instr.op = none ∧
                readBioReg cid c₀ sh₀ e rs1 = v1.eval memBase env d1 ∧
                shR = applyBioIoOps sh₀ (rOps.map (SymIoOp.eval memBase env d2)) := fun e => by
              obtain ⟨hfe, hev, hrdR, hpop⟩ :=
                readSymOne_sound (benv := e) hwf.1 hwf.2.1 hregs hr hioR
              obtain ⟨hrb, hfm⟩ := checkArchReadBlock_of_one hSrc hfe hev
              exact ⟨hrb, hrdR, by
                dsimp only [shR]
                rw [hfm, hMapR]
                exact hpop⟩
            have hShREq := (hReadS { quantum := false, clkCount := 0#30 }).2.2
            have hW0 := fun e : BioCoreEnv =>
              writeSymRd_sound (benv := e) (symRegsMatch_of_extends he12 hwf.2.1 hregs) hw
                (hShREq ▸ hio.2)
            rcases hdw : applyDeviceWrite c₀ shR rd (wbVal.eval memBase env d2) with ⟨cW, shW⟩
            have hStepEq : ∀ e : BioCoreEnv,
                stepCore cid c₀ sh₀ e =
                  ({ cW with pc := st.pc + BitVec.ofNat 32 d.size }, shW, .stepped) := fun e => by
              rw [hClean e]
              unfold stepCoreCleanOp
              dsimp only
              obtain ⟨hrb, hrdR, _⟩ := hReadS e
              rw [hpcEv, hrb]
              dsimp only
              have hwbEq : wbVal.eval memBase env d2 =
                  bop.evalConcrete (v1.eval memBase env d1) imm32 := hwbEval memBase env
              rw [hDp cid shR _ st.pc d.size hnextAnd, hRd,
                archEvalRegs_get_one hSrc, hrdR, ← hwbEq]
              by_cases hr0 : rd = .x0
              · subst hr0
                simp only [↓reduceIte]
                have : (cW, shW) = (c₀, shR) := hdw.symm
                rcases Prod.mk.inj this with ⟨rfl, rfl⟩
                rfl
              · simp only [hr0, ↓reduceIte, (hW0 e).1, hdw]
            have hWres := hW0 { quantum := false, clkCount := 0#30 }
            rw [hdw] at hWres
            obtain ⟨_, hRegs', hTr', hPw', hShWEq⟩ := hWres
            exact pack_nonstore_res hwin hwf he12 hnt hnp hpcEv him0 hmem hdec hcls
              (fun k rs1' rs2' imm64 h => by
                cases (classifyStepOp_store_inv hcls k rs1' rs2' imm64 h).2)
              hRef hqF hfMaskEq hevRdEq hrdEq hnqrNext hStepEq
              (hReadS { quantum := false, clkCount := 0#30 }).1
              (fun e r hr => by
                rw [hRd] at hr
                split at hr
                · cases hr
                · simp only [Option.some.injEq] at hr
                  subst hr
                  exact (hW0 e).1)
              (by
                unfold bioCoreMemAccess
                simp only [hnt, Bool.false_eq_true, ↓reduceIte, hpcEv, hloFetch, hfullFetch,
                  hmaNone]
                rfl)
              rfl rfl rfl rfl (hTr'.trans hnt) (hPw'.trans hnp) hRegs'
              (by rw [hShWEq, hShREq, List.map_append, applyBioIoOps_append])
              (fun _ _ h => nomatch h)
    · cases hex
  | aluReg rd rs1 rs2 bop =>
    obtain ⟨hSrc, hRd, hDp⟩ := hSpec
    unfold execClassifiedOp at hex
    dsimp only at hex
    split at hex
    · rename_i hmaD
      have hmaNone := of_decide_eq_true hmaD
      cases hr : readSymTwo st.dag st.nextVar st.regs rs1 rs2 with
      | none => simp [hr] at hex
      | some p1 =>
        rcases p1 with ⟨d1, nv1, v1, v2, rOps⟩
        rw [hr] at hex
        dsimp only at hex
        cases ha : d1.applyBinOp bop v1 v2 with
        | none => simp [ha] at hex
        | some p2 =>
          rcases p2 with ⟨d2, wbVal⟩
          rw [ha] at hex
          dsimp only at hex
          cases hw : writeSymRd st.regs rd wbVal with
          | none => simp [hw] at hex
          | some p3 =>
            rcases p3 with ⟨regs', wOps⟩
            rw [hw] at hex
            simp only [Option.some.injEq, Prod.mk.injEq] at hex
            rcases hex with ⟨rfl, rfl, rfl⟩
            obtain ⟨he1, hv1, hv2, ho1⟩ := readSymTwo_wf hwf.1 hwf.2.1 hr
            obtain ⟨he2, _, hwbEval⟩ := SymDag.applyBinOp_sound he1.2.1 hv1 hv2 ha
            have he12 := SymDag.extends_trans he1 he2
            rw [symIoReady_append] at hio
            have hioR := (symIoReady_congr_dag he2 ho1).mp hio.1
            have hMapR : rOps.map (SymIoOp.eval memBase env d2) =
                rOps.map (SymIoOp.eval memBase env d1) :=
              List.map_congr_left fun op hop => SymIoOp.eval_of_extends memBase env he2 (ho1 op hop)
            let shR := popMaskedFifos sh₀ (archFifoRdMask d.instr.op)
            have hReadS : ∀ e : BioCoreEnv,
                checkArchReadBlock c₀ sh₀ d.instr.op = none ∧
                readBioReg cid c₀ sh₀ e rs1 = v1.eval memBase env d1 ∧
                readBioReg cid c₀ sh₀ e rs2 = v2.eval memBase env d1 ∧
                shR = applyBioIoOps sh₀ (rOps.map (SymIoOp.eval memBase env d2)) := fun e => by
              obtain ⟨hfe, hev, hrd1, hrd2, hpop⟩ :=
                readSymTwo_sound (benv := e) hwf.1 hwf.2.1 hregs hr hioR
              obtain ⟨hrb, hfm⟩ := checkArchReadBlock_of_two hSrc hfe hev
              exact ⟨hrb, hrd1, hrd2, by
                dsimp only [shR]
                rw [hfm, hMapR]
                exact hpop⟩
            have hShREq := (hReadS { quantum := false, clkCount := 0#30 }).2.2.2
            have hW0 := fun e : BioCoreEnv =>
              writeSymRd_sound (benv := e) (symRegsMatch_of_extends he12 hwf.2.1 hregs) hw
                (hShREq ▸ hio.2)
            rcases hdw : applyDeviceWrite c₀ shR rd (wbVal.eval memBase env d2) with ⟨cW, shW⟩
            have hStepEq : ∀ e : BioCoreEnv,
                stepCore cid c₀ sh₀ e =
                  ({ cW with pc := st.pc + BitVec.ofNat 32 d.size }, shW, .stepped) := fun e => by
              rw [hClean e]
              unfold stepCoreCleanOp
              dsimp only
              obtain ⟨hrb, hrd1, hrd2, _⟩ := hReadS e
              have hEv := archEvalRegs_get_two (cid := cid) (c := c₀) (sh := sh₀) (benv := e) hSrc
              rw [hpcEv, hrb]
              dsimp only
              rw [hDp cid shR _ st.pc d.size hnextAnd, hRd,
                hEv.1, hEv.2, hrd1, hrd2, ← hwbEval memBase env]
              by_cases hr0 : rd = .x0
              · subst hr0
                simp only [↓reduceIte]
                have : (cW, shW) = (c₀, shR) := hdw.symm
                rcases Prod.mk.inj this with ⟨rfl, rfl⟩
                rfl
              · simp only [hr0, ↓reduceIte, (hW0 e).1, hdw]
            have hWres := hW0 { quantum := false, clkCount := 0#30 }
            rw [hdw] at hWres
            obtain ⟨_, hRegs', hTr', hPw', hShWEq⟩ := hWres
            exact pack_nonstore_res hwin hwf he12 hnt hnp hpcEv him0 hmem hdec hcls
              (fun k rs1' rs2' imm64 h => by
                cases (classifyStepOp_store_inv hcls k rs1' rs2' imm64 h).2)
              hRef hqF hfMaskEq hevRdEq hrdEq hnqrNext hStepEq
              (hReadS { quantum := false, clkCount := 0#30 }).1
              (fun e r hr => by
                rw [hRd] at hr
                split at hr
                · cases hr
                · simp only [Option.some.injEq] at hr
                  subst hr
                  exact (hW0 e).1)
              (by
                unfold bioCoreMemAccess
                simp only [hnt, Bool.false_eq_true, ↓reduceIte, hpcEv, hloFetch, hfullFetch,
                  hmaNone]
                rfl)
              rfl rfl rfl rfl (hTr'.trans hnt) (hPw'.trans hnp) hRegs'
              (by rw [hShWEq, hShREq, List.map_append, applyBioIoOps_append])
              (fun _ _ h => nomatch h)
    · cases hex
  | lw rd rs1 imm32 =>
    obtain ⟨hSrc, hRd, hDp⟩ := hSpec
    unfold execClassifiedOp at hex
    dsimp only at hex
    split at hex
    · rename_i hCond
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hCond
      obtain ⟨hgpr1, hmaEq⟩ := hCond
      cases hreg : st.regs.get rs1 with
      | const _ | node _ => simp [hreg] at hex
      | ptr off =>
        rw [hreg] at hex
        dsimp only at hex
        split at hex
        · rename_i hslotD
          obtain ⟨hoffAl, hslotLt⟩ := of_decide_eq_true hslotD
          let effOff := off + imm32
          let slot := effOff.toNat / 4
          cases hw : writeSymRd st.regs rd (st.mem.get st.depth slot) with
          | none =>
            rw [hw] at hex
            cases hex
          | some p =>
            rcases p with ⟨regs', wOps⟩
            rw [hw] at hex
            simp only [Option.some.injEq, Prod.mk.injEq] at hex
            rcases hex with ⟨rfl, rfl, rfl⟩
            have hnf1 : regToFifo? rs1 = none := by
              cases rs1 <;> first | rfl | exact absurd hgpr1 (by decide)
            have hn30_1 : (rs1 == .x30) = false := by
              cases rs1 <;> first | rfl | exact absurd hgpr1 (by decide)
            have hf0 : archFifoRdMask d.instr.op = 0#4 := by
              unfold archFifoRdMask
              rw [hSrc]
              dsimp only
              rw [fifoMaskOfReg_eq rs1, hnf1]
              rfl
            have hRbk : checkArchReadBlock c₀ sh₀ d.instr.op = none := by
              unfold checkArchReadBlock archEventRd
              rw [hf0, hSrc]
              have hopt : (some rs1 == some Reg.x30) = false := hn30_1
              simp only [hopt]
              rfl
            have hOffEq : effOff = BitVec.ofNat 32 (4 * slot) := by
              apply BitVec.eq_of_toNat_eq
              dsimp only [effOff, slot]
              have hLt : 4 * ((off + imm32).toNat / 4) < 2 ^ 32 :=
                Nat.lt_of_le_of_lt (Nat.mul_div_le _ 4) (off + imm32).isLt
              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hLt]
              omega
            have hAddrEq : (memBase + off) + imm32 = memBase + BitVec.ofNat 32 (4 * slot) := by
              rw [BitVec.add_assoc, ← hOffEq]
            have hAddrAl : (memBase + off + imm32).toNat % 4 = 0 := by
              rw [hAddrEq, BitVec.toNat_add, BitVec.toNat_ofNat]
              rcases hwin with ⟨hAl, _, hHi, _⟩
              have h4lt : 4 * slot < 2 ^ 32 := by
                dsimp only [slot, effOff]
                omega
              have hsumLt : memBase.toNat + 4 * slot < 2 ^ 32 := by
                dsimp only [slot, effOff]
                omega
              rw [Nat.mod_eq_of_lt h4lt, Nat.mod_eq_of_lt hsumLt]
              omega
            have hValEq : bioReadWord32 cid sh₀ (memBase + off + imm32) =
                (st.mem.get st.depth slot).eval memBase env st.dag := by
              rw [hAddrEq]
              exact hmem slot hslotLt
            have hW0 := fun e : BioCoreEnv => writeSymRd_sound (benv := e) hregs hw hio
            rcases hdw : applyDeviceWrite c₀ sh₀ rd
                ((st.mem.get st.depth slot).eval memBase env st.dag) with ⟨cW, shW⟩
            have hStepEq : ∀ e : BioCoreEnv,
                stepCore cid c₀ sh₀ e =
                  ({ cW with pc := st.pc + BitVec.ofNat 32 d.size }, shW, .stepped) := fun e => by
              rw [hClean e]
              unfold stepCoreCleanOp
              dsimp only
              have hBase : (archEvalRegs cid c₀ sh₀ e d.instr.op).get rs1 = memBase + off := by
                rw [archEvalRegs_get_one hSrc, sym_readBioReg_gpr hregs hgpr1, hreg]
                rfl
              rw [hpcEv, hRbk, hf0, sym_popMaskedFifos_zero]
              dsimp only
              rw [hDp cid sh₀ _ st.pc d.size (hBase.symm ▸ hAddrAl) hnextAnd,
                hRd, hBase, hValEq]
              by_cases hr0 : rd = .x0
              · subst hr0
                simp only [↓reduceIte]
                have : (cW, shW) = (c₀, sh₀) := hdw.symm
                rcases Prod.mk.inj this with ⟨rfl, rfl⟩
                rfl
              · simp only [hr0, ↓reduceIte, (hW0 e).1, hdw]
            have hWres := hW0 { quantum := false, clkCount := 0#30 }
            rw [hdw] at hWres
            obtain ⟨_, hRegs', hTr', hPw', hShEq⟩ := hWres
            exact pack_nonstore_res hwin hwf (SymDag.extends_refl hwf.1) hnt hnp hpcEv him0 hmem
              hdec hcls
              (fun k rs1' rs2' imm64 h => by
                cases (classifyStepOp_store_inv hcls k rs1' rs2' imm64 h).2)
              hRef hqF hfMaskEq hevRdEq hrdEq hnqrNext hStepEq hRbk
              (fun e r hr => by
                rw [hRd] at hr
                split at hr
                · cases hr
                · simp only [Option.some.injEq] at hr
                  subst hr
                  rw [hf0, sym_popMaskedFifos_zero]
                  exact (hW0 e).1)
              (by
                unfold bioCoreMemAccess
                simp only [hnt, Bool.false_eq_true, ↓reduceIte, hpcEv,
                  hloFetch, hfullFetch, hmaEq, sym_bioGprVal_eq_regs hregs hgpr1, hreg]
                dsimp only [SymVal.eval, SymObs.eval, Option.map]
                rw [BitVec.add_assoc])
              rfl rfl rfl rfl (hTr'.trans hnt) (hPw'.trans hnp) hRegs' hShEq
              (fun _ _ h => nomatch h)
        · cases hex
    · cases hex

private theorem execBioStep_core_sound {cid : CoreId} {img : BioCryptoImage}
    {memBase : BitVec 32} {env : Nat → BitVec 32}
    {st st1 : BioSymState} {restHws : List (BitVec 16)}
    {stepOps : List SymIoOp} {stepObs : SymObs}
    {c₀ : BioCoreState} {sh₀ : BioSharedState}
    (hwin : StackWindowOk img memBase st.depth st.nSlots)
    (hwf : st.Wf) (heven : st.pc.toNat % 2 = 0)
    (hpc : c₀.pc = st.pc) (hnt : c₀.trapped = false) (hnp : c₀.pendingWb = none)
    (him0 : ImemMatchesImage (sh₀.imems.get cid) img)
    (hregs : SymRegsMatch memBase env st.dag st.regs c₀)
    (hmem : SymMemMatch cid memBase env st.dag st.depth st.nSlots st.mem sh₀)
    (hstep : execBioStep st (img.textHalfwords.drop (st.pc.toNat / 2)) =
      some (st1, restHws, stepOps, stepObs))
    (hio : SymIoReady memBase env st1.dag sh₀ stepOps) :
    (∃ c₁ sh₁, StepSoundRes cid img memBase env st st1 stepOps stepObs c₀ sh₀ c₁ sh₁) ∧
    ImgMatchesStep cid img sh₀ st.pc st1.pc ∧
    st1.pc.toNat % 2 = 0 ∧
    restHws = img.textHalfwords.drop (st1.pc.toNat / 2) := by
  have hfit : 4 * (imemWordsOfImage img).length ≤ 0x1000 := by
    rcases hwin with ⟨_, hLo, hHi, _⟩
    omega
  have hImLen : (imemWordsOfImage img).length =
      (img.textHalfwords.length + 1) / 2 + img.rodataWords.length := by
    simp [imemWordsOfImage, packHalfwordsToWords32_length]
  have hpcEv : c₀.pc &&& ~~~1#32 = st.pc := by
    rw [hpc]
    exact sym_bv32_and_not1_of_even heven
  unfold execBioStep at hstep
  cases hdrop : img.textHalfwords.drop (st.pc.toNat / 2) with
  | nil => simp [hdrop] at hstep
  | cons lo16 tl =>
    rw [hdrop] at hstep
    cases tl with
    | nil => cases hstep
    | cons hi16 tail =>
      dsimp only at hstep
      have hidx0 : st.pc.toNat / 2 < img.textHalfwords.length := by
        have hne : img.textHalfwords.drop (st.pc.toNat / 2) ≠ [] := by simp [hdrop]
        exact Nat.lt_of_not_le fun hge => hne (List.drop_eq_nil_of_le hge)
      have hdrop0 := List.drop_eq_getElem_cons hidx0
      rw [hdrop] at hdrop0
      injection hdrop0 with hloEq htlEq
      have hidx1 : st.pc.toNat / 2 + 1 < img.textHalfwords.length := by
        have hne : img.textHalfwords.drop (st.pc.toNat / 2 + 1) ≠ [] := by simp [← htlEq]
        exact Nat.lt_of_not_le fun hge => hne (List.drop_eq_nil_of_le hge)
      have hdrop1 := List.drop_eq_getElem_cons hidx1
      rw [← htlEq] at hdrop1
      injection hdrop1 with hhiEq htailEq
      have hfH := sym_bioFetchHalf_of_imem him0 hfit heven hidx0
      have hfW := sym_bioFetchWord32_of_imem him0 hfit heven hidx1
      have hloFetch : bioFetchHalf cid sh₀ st.pc = lo16 := hfH.2.trans hloEq.symm
      have hfullFetch : bioFetchWord32 cid sh₀ st.pc = hi16 ++ lo16 := by
        rw [hfW.2, hloEq, hhiEq]
      cases hdec : bioDecode lo16 (hi16 ++ lo16) with
      | none => simp [hdec] at hstep
      | some d =>
        rw [hdec] at hstep
        dsimp only at hstep
        cases hrest : (if d.size = 4 then tail else hi16 :: tail) with
        | nil => simp [hrest] at hstep
        | cons nlo ntl =>
          rw [hrest] at hstep
          cases ntl with
          | nil => cases hstep
          | cons nhi ntail =>
            dsimp only at hstep
            split at hstep
            · cases hstep
            · rename_i hG_not
              have hG : checkStepGuard lo16 hi16 nlo nhi st.pc d = true := by
                cases hb : checkStepGuard lo16 hi16 nlo nhi st.pc d
                · exact absurd (by simp [hb]) hG_not
                · rfl
              unfold checkStepGuard at hG
              simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hG
              obtain ⟨⟨⟨⟨⟨⟨⟨hdWf, hqF⟩, hsz24⟩, hclsSz⟩, hfMaskEq⟩, hevRdEq⟩, hrdEq⟩,
                hnqrNextB⟩ := hG
              cases hcls : classifyStepOp d.instr.op with
              | none =>
                rw [hcls] at hstep
                cases hstep
              | some sop =>
                rw [hcls] at hstep
                dsimp only at hstep
                cases hex : execClassifiedOp st lo16 hi16 d sop with
                | none =>
                  rw [hex] at hstep
                  cases hstep
                | some q =>
                  rcases q with ⟨st1', ops', obs'⟩
                  rw [hex] at hstep
                  simp only [Option.some.injEq, Prod.mk.injEq] at hstep
                  rcases hstep with ⟨rfl, rfl, rfl, rfl⟩
                  have hSt1Pc := (execClassifiedOp_meta hwin.2.2.2 hwf hex).2.2.1
                  have hnextNat :
                      (st.pc + BitVec.ofNat 32 d.size).toNat = st.pc.toNat + d.size := by
                    rw [BitVec.toNat_add, BitVec.toNat_ofNat,
                      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
                  have hnextEven : (st.pc + BitVec.ofNat 32 d.size).toNat % 2 = 0 := by omega
                  have hnextAnd := sym_bv32_and_not1_of_even hnextEven
                  have hrestDrop : nlo :: nhi :: ntail =
                      img.textHalfwords.drop ((st.pc + BitVec.ofNat 32 d.size).toNat / 2) := by
                    rcases hsz24 with hsz2 | hsz4
                    · have hdiv : (st.pc + BitVec.ofNat 32 d.size).toNat / 2 =
                          st.pc.toNat / 2 + 1 := by omega
                      rw [hdiv, ← htlEq]
                      simp only [hsz2, show (2 = 4) = false by decide] at hrest
                      exact hrest.symm
                    · have hdiv : (st.pc + BitVec.ofNat 32 d.size).toNat / 2 =
                          st.pc.toNat / 2 + 2 := by omega
                      rw [hdiv, ← htailEq]
                      simp only [hsz4, ↓reduceIte] at hrest
                      exact hrest.symm
                  have hnIdx0 : (st.pc + BitVec.ofNat 32 d.size).toNat / 2 <
                      img.textHalfwords.length := by
                    have hne :
                        img.textHalfwords.drop ((st.pc + BitVec.ofNat 32 d.size).toNat / 2) ≠
                          [] := by
                      rw [← hrestDrop]
                      simp
                    exact Nat.lt_of_not_le fun hge => hne (List.drop_eq_nil_of_le hge)
                  have hnDrop0 := List.drop_eq_getElem_cons hnIdx0
                  rw [← hrestDrop] at hnDrop0
                  injection hnDrop0 with hnloEq hntlEq
                  have hnIdx1 : (st.pc + BitVec.ofNat 32 d.size).toNat / 2 + 1 <
                      img.textHalfwords.length := by
                    have hne :
                        img.textHalfwords.drop ((st.pc + BitVec.ofNat 32 d.size).toNat / 2 + 1) ≠
                          [] := by
                      rw [← hntlEq]
                      simp
                    exact Nat.lt_of_not_le fun hge => hne (List.drop_eq_nil_of_le hge)
                  have hnDrop1 := List.drop_eq_getElem_cons hnIdx1
                  rw [← hntlEq] at hnDrop1
                  injection hnDrop1 with hnhiEq _
                  have hnfH := sym_bioFetchHalf_of_imem him0 hfit hnextEven hnIdx0
                  have hnfW := sym_bioFetchWord32_of_imem him0 hfit hnextEven hnIdx1
                  have hnqrNext : NoQuantaRdAt cid sh₀ (st.pc + BitVec.ofNat 32 d.size) :=
                    noQuantaRdAt_of_checkPair (hnfH.2.trans hnloEq.symm)
                      (by rw [hnfW.2, hnloEq, hnhiEq]) hnqrNextB
                  have himgStep :
                      ImgMatchesStep cid img sh₀ st.pc (st.pc + BitVec.ofNat 32 d.size) := by
                    have hszImg : (classifyRv32imcAtImg img st.pc).1 = d.size := by
                      unfold classifyRv32imcAtImg
                      rw [← hfH.1, ← hfW.1, hloFetch, hfullFetch]
                      exact hclsSz
                    exact ⟨hfH.1, hfW.1, hszImg.symm ▸ hnfH.1, hnfH.1⟩
                  have hdecLive : bioDecode (bioFetchHalf cid sh₀ (c₀.pc &&& ~~~1#32))
                      (bioFetchWord32 cid sh₀ (c₀.pc &&& ~~~1#32)) = some d := by
                    rw [hpcEv, hloFetch, hfullFetch, hdec]
                  have hRes := execClassifiedOp_sound hwin hwf hnt hnp hpcEv hnextAnd (by omega)
                    him0 hregs hmem hloFetch hfullFetch hdecLive hdWf hqF hfMaskEq hevRdEq hrdEq
                    hnqrNext hcls hex hio
                  exact ⟨hRes, hSt1Pc ▸ himgStep, hSt1Pc ▸ hnextEven, hSt1Pc ▸ hrestDrop⟩

private theorem bioExecBundle_of_execBioStep {cid : CoreId} {img : BioCryptoImage}
    {memBase : BitVec 32} {env : Nat → BitVec 32}
    {st st1 : BioSymState} {restHws : List (BitVec 16)}
    {stepOps : List SymIoOp} {stepObs : SymObs}
    {c₀ : BioCoreState} {sh₀ : BioSharedState} {clk : BitVec 30}
    (hwin : StackWindowOk img memBase st.depth st.nSlots)
    (hwf : st.Wf) (heven : st.pc.toNat % 2 = 0)
    (hpc : c₀.pc = st.pc) (hnt : c₀.trapped = false) (hnp : c₀.pendingWb = none)
    (him0 : ImemMatchesImage (sh₀.imems.get cid) img)
    (hregs : SymRegsMatch memBase env st.dag st.regs c₀)
    (hmem : SymMemMatch cid memBase env st.dag st.depth st.nSlots st.mem sh₀)
    (hstep : execBioStep st (img.textHalfwords.drop (st.pc.toNat / 2)) =
      some (st1, restHws, stepOps, stepObs))
    (hio : SymIoReady memBase env st1.dag sh₀ stepOps) :
    ∃ c₁ sh₁,
      BioExecBundle cid img c₀ sh₀ [clk] c₁ sh₁
        (stepOps.map (SymIoOp.eval memBase env st1.dag)) [st.pc] [stepObs.eval memBase] ∧
      c₁.pc = st1.pc ∧ c₁.trapped = false ∧ c₁.pendingWb = none ∧
      st1.pc.toNat % 2 = 0 ∧
      restHws = img.textHalfwords.drop (st1.pc.toNat / 2) ∧
      ImemMatchesImage (sh₁.imems.get cid) img ∧
      SymRegsMatch memBase env st1.dag st1.regs c₁ ∧
      SymMemMatch cid memBase env st1.dag st.depth st.nSlots st1.mem sh₁ ∧
      LocalWindowFrame cid memBase st.nSlots sh₀ sh₁ := by
  obtain ⟨⟨c₁, sh₁, hR⟩, hImgS, hEv1, hDrop1⟩ :=
    execBioStep_core_sound hwin hwf heven hpc hnt hnp him0 hregs hmem hstep hio
  have hNoQ : NoQuantumAccess cid c₀ sh₀ := by
    unfold NoQuantumAccess isWaitingQuantum
    rw [hR.step_eq { quantum := false }]
  have hGpioIrrel : BioCoreGpioIrrel cid c₀ sh₀ := by
    intro benv g
    have hioG : SymIoReady memBase env st1.dag { sh₀ with gpio := g } stepOps :=
      (symIoReady_congr_comm (sh₁ := { sh₀ with gpio := g }) (sh₂ := sh₀)
        ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩).mpr hio
    obtain ⟨⟨c₁g, sh₁g, hRg⟩, _, _, _⟩ :=
      execBioStep_core_sound (sh₀ := { sh₀ with gpio := g })
        hwin hwf heven hpc hnt hnp him0 hregs hmem hstep hioG
    dsimp only
    rw [hR.step_eq benv, hRg.step_eq benv]
    have hcEq : c₁g = c₁ := by
      have hpcg := hRg.pc1
      have hpcr := hR.pc1
      have htrg := hRg.tr1
      have htrr := hR.tr1
      have hpwg := hRg.pw1
      have hpwr := hR.pw1
      have hrg := hRg.regs1
      have hrr := hR.regs1
      cases c₁g
      cases c₁
      dsimp only at hpcg hpcr htrg htrr hpwg hpwr
      congr 1
      · exact hpcg.trans hpcr.symm
      · apply BioRegs.ext
        intro r hr
        exact (hrg.1 r hr).trans (hrr.1 r hr).symm
      · exact hrg.2.1.trans hrr.2.1.symm
      · exact hrg.2.2.trans hrr.2.2.symm
      · exact htrg.trans htrr.symm
      · exact hpwg.trans hpwr.symm
    have hshEq : sh₁g = { sh₁ with gpio := g } := by
      have hCg0 : SharedCommStateEq sh₁g
          (applyBioIoOps sh₀ (stepOps.map (SymIoOp.eval memBase env st1.dag))) :=
        sharedCommStateEq_trans hRg.comm1
          (sharedCommStateEq_applyBioIoOps _ ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩)
      have hCr := hR.comm1
      have hFg := hRg.fr1
      have hFr := hR.fr1
      have hWrGpio : ∀ a v, (bioWriteWord32 cid { sh₀ with gpio := g } a v).imems =
          (bioWriteWord32 cid sh₀ a v).imems := fun a v => by
        unfold bioWriteWord32 bioWriteMasked
        cases routeAddr sh₀.filter a <;> rfl
      have hImEq : sh₁g.imems = sh₁.imems := by
        rw [hRg.imems_eq, hR.imems_eq]
        cases stepObs.memAccess with
        | none => rfl
        | some t =>
          rcases t with ⟨isSt, off, w⟩
          cases isSt with
          | false => rfl
          | true => exact hWrGpio _ _
      cases sh₁g
      cases sh₁
      dsimp only [SharedCommStateEq, LocalWindowFrame] at hCg0 hCr hFg hFr hImEq ⊢
      congr 1
      · exact hCg0.1.trans hCr.1.symm
      · exact hFg.2.2.1
      · exact hCg0.2.1.trans hCr.2.1.symm
      · exact hCg0.2.2.1.trans hCr.2.2.1.symm
      · exact hFg.1.trans hFr.1.symm
      · exact hFg.2.1.trans hFr.2.1.symm
      · exact hCg0.2.2.2.2.2.trans hCr.2.2.2.2.2.symm
    rw [hcEq, hshEq]
  have hCoreIo : CoreIoExec cid c₀ sh₀ [clk] c₁ sh₁
      (stepOps.map (SymIoOp.eval memBase env st1.dag)) [c₀.pc] :=
    CoreIoExec.single
      ⟨by rw [hR.step_eq], by rw [hR.step_eq]⟩
      hnt hNoQ hGpioIrrel hR.comm1 hR.fr1.2.2.1 hR.fr1.2.2.2.1
  have hB := BioExecBundle.single hCoreIo him0 hR.im1 hR.pre_s
    (hpc.symm ▸ sym_bv32_and_not1_of_even heven) hR.ma_eq (by rw [hR.step_eq])
    (hR.exact_p clk) (hpc.symm ▸ hR.pc1.symm ▸ hImgS)
  refine ⟨c₁, sh₁, ?_, hR.pc1, hR.tr1, hR.pw1, hEv1, hDrop1,
    hR.im1, hR.regs1, hR.mem1, hR.fr1⟩
  have hObsEq :
      [{ pc := c₀.pc, memAccess := (stepObs.eval memBase).memAccess, status := some .stepped }] =
      [stepObs.eval memBase] := by
    cases stepObs
    have hpcObs := hR.obs_pc
    dsimp only [SymObs.eval] at hpcObs ⊢
    rw [hpc, hpcObs]
  exact hB.congr rfl rfl rfl rfl rfl rfl (by rw [hpc]) hObsEq

/-! ## 4. Master One-Shot Multi-Step Soundness (`bioExecBundle_of_execBioBlock`) -/

/-- **One-Shot Reflective Soundness Theorem (`bioExecBundle_of_execBioBlock`):**
Lifts ANY successful `execBioBlock st₀ (img.textHalfwords.drop (st₀.pc.toNat / 2)) nSteps`
directly into `BioExecBundle` (`CoreIoExec` + `BioObsStep` CT + `ExactCycleStepPrecond` RTL +
`StepPrecondStream` + `ImemMatchesImage`), preserving all 18 GPRs (`RegTree18`), stack-window
SRAM (`WordTree4`), and frame outside `[memBase, memBase + 4 * nSlots)`, for ANY `cid`, ANY `img`,
and ANY non-quantum clock list `clks` of length `nSteps`. -/
theorem bioExecBundle_of_execBioBlock {cid : CoreId} {img : BioCryptoImage}
    {memBase : BitVec 32} {env : Nat → BitVec 32}
    {st₀ : BioSymState} {nSteps : Nat} {res : BioBlockResult}
    {c₀ : BioCoreState} {sh₀ : BioSharedState} {clks : List (BitVec 30)}
    (hwin : StackWindowOk img memBase st₀.depth st₀.nSlots)
    (hwf : st₀.Wf) (heven : st₀.pc.toNat % 2 = 0)
    (hclks : clks.length = nSteps)
    (hpc : c₀.pc = st₀.pc) (hnt : c₀.trapped = false) (hnp : c₀.pendingWb = none)
    (him0 : ImemMatchesImage (sh₀.imems.get cid) img)
    (hregs : SymRegsMatch memBase env st₀.dag st₀.regs c₀)
    (hmem : SymMemMatch cid memBase env st₀.dag st₀.depth st₀.nSlots st₀.mem sh₀)
    (hrun : execBioBlock st₀ (img.textHalfwords.drop (st₀.pc.toNat / 2)) nSteps = some res)
    (hio : SymIoReady memBase env res.endState.dag sh₀ res.ioOps) :
    ∃ c₁ sh₁,
      BioExecBundle cid img c₀ sh₀ clks c₁ sh₁
        (res.ioOps.map (SymIoOp.eval memBase env res.endState.dag))
        res.pcs
        (res.obs.map (SymObs.eval memBase)) ∧
      c₁.pc = res.endState.pc ∧ c₁.trapped = false ∧ c₁.pendingWb = none ∧
      ImemMatchesImage (sh₁.imems.get cid) img ∧
      SymRegsMatch memBase env res.endState.dag res.endState.regs c₁ ∧
      SymMemMatch cid memBase env res.endState.dag st₀.depth st₀.nSlots res.endState.mem sh₁ ∧
      LocalWindowFrame cid memBase st₀.nSlots sh₀ sh₁ := by
  induction nSteps generalizing st₀ res c₀ sh₀ clks with
  | zero =>
    cases clks with
    | cons _ _ => cases hclks
    | nil =>
      simp only [execBioBlock, Option.some.injEq] at hrun
      subst hrun
      exact ⟨c₀, sh₀, BioExecBundle.nil him0, hpc, hnt, hnp, him0, hregs, hmem,
        LocalWindowFrame.refl cid memBase st₀.nSlots sh₀⟩
  | succ m ih =>
    cases clks with
    | nil => cases hclks
    | cons clk restClks =>
      have hRestLen : restClks.length = m := Nat.succ.inj hclks
      unfold execBioBlock at hrun
      cases hs : execBioStep st₀ (img.textHalfwords.drop (st₀.pc.toNat / 2)) with
      | none => simp [hs] at hrun
      | some p =>
        rcases p with ⟨st1, restHws, stepOps, stepObs⟩
        rw [hs] at hrun
        dsimp only at hrun
        cases hr : execBioBlock st1 restHws m with
        | none => simp [hr] at hrun
        | some res' =>
          rw [hr] at hrun
          simp only [Option.some.injEq] at hrun
          subst hrun
          obtain ⟨hwf1, he1, hd1, hn1, ho1⟩ := execBioStep_meta hwin.2.2.2 hwf hs
          obtain ⟨hwfF, heF, _, _, _, _, _⟩ :=
            execBioBlock_meta (hd1 ▸ hn1 ▸ hwin.2.2.2) hwf1 hr
          rw [symIoReady_append] at hio
          have hioStep : SymIoReady memBase env st1.dag sh₀ stepOps :=
            (symIoReady_congr_dag heF ho1).mp hio.1
          obtain ⟨c1, sh1, hB1, hPc1, hTr1, hPw1, hEv1, hDrop1, hIm1, hRegs1, hMem1, hFr1⟩ :=
            bioExecBundle_of_execBioStep (clk := clk) hwin hwf heven hpc hnt hnp him0 hregs hmem
              hs hioStep
          have hMapStep : stepOps.map (SymIoOp.eval memBase env res'.endState.dag) =
              stepOps.map (SymIoOp.eval memBase env st1.dag) :=
            List.map_congr_left fun op hop =>
              SymIoOp.eval_of_extends memBase env heF (ho1 op hop)
          have hioRest : SymIoReady memBase env res'.endState.dag sh1 res'.ioOps := by
            have hComm := hB1.io.comm_eq
            rw [← hMapStep] at hComm
            exact (symIoReady_congr_comm hComm).mpr hio.2
          have hwin1 : StackWindowOk img memBase st1.depth st1.nSlots :=
            hd1.symm ▸ hn1.symm ▸ hwin
          have hmem1' : SymMemMatch cid memBase env st1.dag st1.depth st1.nSlots st1.mem sh1 :=
            hd1.symm ▸ hn1.symm ▸ hMem1
          have hr' :
              execBioBlock st1 (img.textHalfwords.drop (st1.pc.toNat / 2)) m = some res' := by
            rw [← hDrop1]
            exact hr
          obtain ⟨cF, shF, hBR, hPcF, hTrF, hPwF, hImF, hRegsF, hMemF, hFrR⟩ :=
            ih hwin1 hwf1 hEv1 hRestLen hPc1 hTr1 hPw1 hIm1 hRegs1 hmem1' hr' hioRest
          have hB1' : BioExecBundle cid img c₀ sh₀ [clk] c1 sh1
              (stepOps.map (SymIoOp.eval memBase env res'.endState.dag))
              [st₀.pc] [stepObs.eval memBase] :=
            hB1.congr rfl rfl rfl rfl rfl hMapStep.symm rfl rfl
          refine ⟨cF, shF, ?_, hPcF, hTrF, hPwF, hImF, hRegsF,
            hd1 ▸ hn1 ▸ hMemF,
            hFr1.trans (hn1 ▸ hFrR)⟩
          have hAll := hB1'.cons hBR
          exact hAll.congr rfl rfl rfl rfl rfl (List.map_append ..).symm rfl rfl

/-- Convenience wrapper for `bioExecBundle_of_execBioBlock` taking `execBioBlockImg`. -/
theorem bioExecBundle_of_execBioBlockImg {cid : CoreId} {img : BioCryptoImage}
    {memBase : BitVec 32} {env : Nat → BitVec 32}
    {st₀ : BioSymState} {nSteps : Nat} {res : BioBlockResult}
    {c₀ : BioCoreState} {sh₀ : BioSharedState} {clks : List (BitVec 30)}
    (hwin : StackWindowOk img memBase st₀.depth st₀.nSlots)
    (hwf : st₀.Wf) (heven : st₀.pc.toNat % 2 = 0)
    (hclks : clks.length = nSteps)
    (hpc : c₀.pc = st₀.pc) (hnt : c₀.trapped = false) (hnp : c₀.pendingWb = none)
    (him0 : ImemMatchesImage (sh₀.imems.get cid) img)
    (hregs : SymRegsMatch memBase env st₀.dag st₀.regs c₀)
    (hmem : SymMemMatch cid memBase env st₀.dag st₀.depth st₀.nSlots st₀.mem sh₀)
    (hrun : execBioBlockImg img st₀ nSteps = some res)
    (hio : SymIoReady memBase env res.endState.dag sh₀ res.ioOps) :
    ∃ c₁ sh₁,
      BioExecBundle cid img c₀ sh₀ clks c₁ sh₁
        (res.ioOps.map (SymIoOp.eval memBase env res.endState.dag))
        res.pcs
        (res.obs.map (SymObs.eval memBase)) ∧
      c₁.pc = res.endState.pc ∧ c₁.trapped = false ∧ c₁.pendingWb = none ∧
      ImemMatchesImage (sh₁.imems.get cid) img ∧
      SymRegsMatch memBase env res.endState.dag res.endState.regs c₁ ∧
      SymMemMatch cid memBase env res.endState.dag st₀.depth st₀.nSlots res.endState.mem sh₁ ∧
      LocalWindowFrame cid memBase st₀.nSlots sh₀ sh₁ :=
  bioExecBundle_of_execBioBlock hwin hwf heven hclks hpc hnt hnp him0 hregs hmem hrun hio

/-! ## 4b. `PackedRomTree` Fetch Equivalence & One-Shot Soundness -/

private theorem list_drop_two_eq {α : Type} (xs : List α) {i : Nat} (hi : i + 2 ≤ xs.length) :
    xs.drop i = xs[i]'(by omega) :: xs[i + 1]'(by omega) :: xs.drop (i + 2) := by
  rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons (by omega)]

private theorem getHalf_eq_getElem {rom : PackedRomTree} {romDepth romLen i : Nat}
    {hws : List (BitVec 16)}
    (hRom : ∀ j < romLen, rom.getHalf romDepth j = hws.getD j 0#16)
    (hLen : romLen ≤ hws.length) (hi : i < romLen) :
    rom.getHalf romDepth i = hws[i]'(by omega) := by
  rw [hRom i hi, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
  rfl

private theorem textHalfwords_le_2048_of_stackWindow {img : BioCryptoImage} {memBase : BitVec 32}
    {depth nSlots : Nat} (hwin : StackWindowOk img memBase depth nSlots) :
    img.textHalfwords.length ≤ 2048 := by
  rcases hwin with ⟨_, hLo, hHi, _⟩
  have hImLen : (imemWordsOfImage img).length =
      (img.textHalfwords.length + 1) / 2 + img.rodataWords.length := by
    simp [imemWordsOfImage, packHalfwordsToWords32_length]
  omega

private theorem execBioStepRom_imp_execBioStep {rom : PackedRomTree} {romDepth romLen : Nat}
    {hws : List (BitVec 16)} {st st1 : BioSymState} {stepOps : List SymIoOp} {stepObs : SymObs}
    (hRom : ∀ i < romLen, rom.getHalf romDepth i = hws.getD i 0#16)
    (hLen : romLen ≤ hws.length) (hCap : romLen < 2 ^ 31)
    (hle : st.nSlots ≤ 4 ^ st.depth) (hwf : st.Wf) (heven : st.pc.toNat % 2 = 0)
    (hstep : execBioStepRom rom romDepth romLen st = some (st1, stepOps, stepObs)) :
    execBioStep st (hws.drop (st.pc.toNat / 2)) =
      some (st1, hws.drop (st1.pc.toNat / 2), stepOps, stepObs) ∧
    st1.Wf ∧ st1.depth = st.depth ∧ st1.nSlots = st.nSlots ∧ st1.pc.toNat % 2 = 0 := by
  unfold execBioStepRom at hstep
  dsimp only at hstep
  split at hstep
  · rename_i hIdx
    rw [getHalf_eq_getElem hRom hLen (by omega : st.pc.toNat / 2 < romLen),
      getHalf_eq_getElem hRom hLen (by omega : st.pc.toNat / 2 + 1 < romLen)] at hstep
    cases hdec : bioDecode (hws[st.pc.toNat / 2]'(by omega))
        (hws[st.pc.toNat / 2 + 1]'(by omega) ++ hws[st.pc.toNat / 2]'(by omega)) with
    | none => simp [hdec] at hstep
    | some d =>
      rw [hdec] at hstep
      dsimp only at hstep
      let nIdx := if d.size = 4 then st.pc.toNat / 2 + 2 else st.pc.toNat / 2 + 1
      by_cases hNIdx : nIdx + 2 ≤ romLen
      · simp only [nIdx, hNIdx, ↓reduceIte] at hstep
        rw [getHalf_eq_getElem hRom hLen (by omega : nIdx < romLen),
          getHalf_eq_getElem hRom hLen (by omega : nIdx + 1 < romLen)] at hstep
        cases hG : checkStepGuard (hws[st.pc.toNat / 2]'(by omega))
            (hws[st.pc.toNat / 2 + 1]'(by omega))
            (hws[nIdx]'(by omega)) (hws[nIdx + 1]'(by omega)) st.pc d with
        | false => simp [hG] at hstep
        | true =>
          simp only [hG, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hstep
          cases hcls : classifyStepOp d.instr.op with
          | none => simp [hcls] at hstep
          | some sop =>
            rw [hcls] at hstep
            obtain ⟨hwf1, _, hpc1, hd1, hn1, _⟩ := execClassifiedOp_meta hle hwf hstep
            have hsz24 : d.size = 2 ∨ d.size = 4 := by
              unfold checkStepGuard at hG
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hG
              exact hG.1.1.1.1.1.2
            have hnextNat : st1.pc.toNat = st.pc.toNat + d.size := by
              rw [hpc1, BitVec.toNat_add, BitVec.toNat_ofNat,
                Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
            have hNIdxEq : st1.pc.toNat / 2 = nIdx := by
              dsimp only [nIdx]
              rcases hsz24 with h2 | h4
              · simp [h2]
                omega
              · simp [h4]
                omega
            have hRest : (if d.size = 4 then hws.drop (st.pc.toNat / 2 + 2)
                else hws[st.pc.toNat / 2 + 1]'(by omega) :: hws.drop (st.pc.toNat / 2 + 2)) =
                hws.drop nIdx := by
              dsimp only [nIdx]
              split
              · rfl
              · exact (List.drop_eq_getElem_cons (by omega)).symm
            refine ⟨?_, hwf1, hd1, hn1, by omega⟩
            rw [list_drop_two_eq hws (by omega : st.pc.toNat / 2 + 2 ≤ hws.length)]
            unfold execBioStep
            dsimp only
            rw [hdec]
            dsimp only
            rw [hRest, list_drop_two_eq hws (by omega : nIdx + 2 ≤ hws.length)]
            simp only [hG, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hcls, hstep, hNIdxEq,
              list_drop_two_eq hws (by omega : nIdx + 2 ≤ hws.length)]
      · simp only [nIdx, hNIdx, ↓reduceIte] at hstep
        cases hstep
  · cases hstep

/-- Exact reduction of O(log₄ N) `PackedRomTree` block execution (`execBioBlockRom`) to linear
halfword-stream execution (`execBioBlock`) with zero proof duplication. -/
theorem execBioBlockRom_imp_execBioBlock {rom : PackedRomTree} {romDepth romLen : Nat}
    {hws : List (BitVec 16)} {st : BioSymState} {nSteps : Nat} {res : BioBlockResult}
    (hRom : ∀ i < romLen, rom.getHalf romDepth i = hws.getD i 0#16)
    (hLen : romLen ≤ hws.length) (hCap : romLen < 2 ^ 31)
    (hle : st.nSlots ≤ 4 ^ st.depth) (hwf : st.Wf) (heven : st.pc.toNat % 2 = 0)
    (hrun : execBioBlockRom rom romDepth romLen st nSteps = some res) :
    execBioBlock st (hws.drop (st.pc.toNat / 2)) nSteps = some res := by
  induction nSteps generalizing st res with
  | zero =>
    simp only [execBioBlockRom, Option.some.injEq] at hrun
    subst hrun
    rfl
  | succ m ih =>
    unfold execBioBlockRom at hrun
    cases hs : execBioStepRom rom romDepth romLen st with
    | none => simp [hs] at hrun
    | some p =>
      rcases p with ⟨st1, stepOps, stepObs⟩
      rw [hs] at hrun
      dsimp only at hrun
      cases hr : execBioBlockRom rom romDepth romLen st1 m with
      | none => simp [hr] at hrun
      | some res' =>
        rw [hr] at hrun
        simp only [Option.some.injEq] at hrun
        subst hrun
        obtain ⟨hs', hwf1, hd1, hn1, hEv1⟩ :=
          execBioStepRom_imp_execBioStep hRom hLen hCap hle hwf heven hs
        unfold execBioBlock
        rw [hs']
        dsimp only
        rw [ih (hd1 ▸ hn1 ▸ hle) hwf1 hEv1 hr]

/-- **One-Shot `PackedRomTree` Soundness (`bioExecBundle_of_execBioBlockRom`):**
Lifts any successful O(log₄ N) `execBioBlockRom` directly into `BioExecBundle` by reducing cleanly
to `bioExecBundle_of_execBioBlock`. -/
theorem bioExecBundle_of_execBioBlockRom {cid : CoreId} {img : BioCryptoImage}
    {rom : PackedRomTree} {romDepth romLen : Nat}
    {memBase : BitVec 32} {env : Nat → BitVec 32}
    {st₀ : BioSymState} {nSteps : Nat} {res : BioBlockResult}
    {c₀ : BioCoreState} {sh₀ : BioSharedState} {clks : List (BitVec 30)}
    (hRom : ∀ i < romLen, rom.getHalf romDepth i = img.textHalfwords.getD i 0#16)
    (hLen : romLen ≤ img.textHalfwords.length)
    (hwin : StackWindowOk img memBase st₀.depth st₀.nSlots)
    (hwf : st₀.Wf) (heven : st₀.pc.toNat % 2 = 0)
    (hclks : clks.length = nSteps)
    (hpc : c₀.pc = st₀.pc) (hnt : c₀.trapped = false) (hnp : c₀.pendingWb = none)
    (him0 : ImemMatchesImage (sh₀.imems.get cid) img)
    (hregs : SymRegsMatch memBase env st₀.dag st₀.regs c₀)
    (hmem : SymMemMatch cid memBase env st₀.dag st₀.depth st₀.nSlots st₀.mem sh₀)
    (hrun : execBioBlockRom rom romDepth romLen st₀ nSteps = some res)
    (hio : SymIoReady memBase env res.endState.dag sh₀ res.ioOps) :
    ∃ c₁ sh₁,
      BioExecBundle cid img c₀ sh₀ clks c₁ sh₁
        (res.ioOps.map (SymIoOp.eval memBase env res.endState.dag))
        res.pcs
        (res.obs.map (SymObs.eval memBase)) ∧
      c₁.pc = res.endState.pc ∧ c₁.trapped = false ∧ c₁.pendingWb = none ∧
      ImemMatchesImage (sh₁.imems.get cid) img ∧
      SymRegsMatch memBase env res.endState.dag res.endState.regs c₁ ∧
      SymMemMatch cid memBase env res.endState.dag st₀.depth st₀.nSlots res.endState.mem sh₁ ∧
      LocalWindowFrame cid memBase st₀.nSlots sh₀ sh₁ :=
  bioExecBundle_of_execBioBlock hwin hwf heven hclks hpc hnt hnp him0 hregs hmem
    (execBioBlockRom_imp_execBioBlock hRom hLen
      (Nat.lt_of_le_of_lt (Nat.le_trans hLen (textHalfwords_le_2048_of_stackWindow hwin))
        (by decide))
      hwin.2.2.2 hwf heven hrun) hio

/-- One-line wrapper for `bioExecBundle_of_execBioBlockRom` automatically discharging `hRom` from
`PackedRomTree.getHalf_ofBioCryptoImage` for any tree depth `depth ≥ 4` (`capacity ≥ 4,096`
halfwords = `8 KiB`, covering any `4 KiB` Baochip-1x BIO IMEM). -/
theorem bioExecBundle_of_execBioBlockTree {cid : CoreId} {img : BioCryptoImage} {depth : Nat}
    {memBase : BitVec 32} {env : Nat → BitVec 32}
    {st₀ : BioSymState} {nSteps : Nat} {res : BioBlockResult}
    {c₀ : BioCoreState} {sh₀ : BioSharedState} {clks : List (BitVec 30)}
    (hDepth : 4 ≤ depth)
    (hwin : StackWindowOk img memBase st₀.depth st₀.nSlots)
    (hwf : st₀.Wf) (heven : st₀.pc.toNat % 2 = 0)
    (hclks : clks.length = nSteps)
    (hpc : c₀.pc = st₀.pc) (hnt : c₀.trapped = false) (hnp : c₀.pendingWb = none)
    (him0 : ImemMatchesImage (sh₀.imems.get cid) img)
    (hregs : SymRegsMatch memBase env st₀.dag st₀.regs c₀)
    (hmem : SymMemMatch cid memBase env st₀.dag st₀.depth st₀.nSlots st₀.mem sh₀)
    (hrun : execBioBlockTree img st₀ nSteps depth = some res)
    (hio : SymIoReady memBase env res.endState.dag sh₀ res.ioOps) :
    ∃ c₁ sh₁,
      BioExecBundle cid img c₀ sh₀ clks c₁ sh₁
        (res.ioOps.map (SymIoOp.eval memBase env res.endState.dag))
        res.pcs
        (res.obs.map (SymObs.eval memBase)) ∧
      c₁.pc = res.endState.pc ∧ c₁.trapped = false ∧ c₁.pendingWb = none ∧
      ImemMatchesImage (sh₁.imems.get cid) img ∧
      SymRegsMatch memBase env res.endState.dag res.endState.regs c₁ ∧
      SymMemMatch cid memBase env res.endState.dag st₀.depth st₀.nSlots res.endState.mem sh₁ ∧
      LocalWindowFrame cid memBase st₀.nSlots sh₀ sh₁ := by
  have hCap : img.textHalfwords.length ≤ PackedRomTree.capacity depth := by
    have hLe := textHalfwords_le_2048_of_stackWindow hwin
    have hPow : 4 ^ 4 ≤ 4 ^ depth := Nat.pow_le_pow_right (by decide) hDepth
    unfold PackedRomTree.capacity
    omega
  exact bioExecBundle_of_execBioBlockRom
    (fun i hi => PackedRomTree.getHalf_ofBioCryptoImage img depth i (Nat.lt_of_lt_of_le hi hCap))
    (Nat.le_refl _) hwin hwf heven hclks hpc hnt hnp him0 hregs hmem hrun hio

/-! ## 5. Real Live End-to-End Firmware Validation Tests -/

/-- Initial symbolic state for `x25519_3core_c0` `fe_e_t2` (`0x0008#32`, 36 straight-line
instructions: `lw`, `sw`, `sltu`, `sub`, `slli`, `srli`, `addi`, `lui`, `or`, `mul`, `mulhu`,
`add`, `x26` scratch, and BIO FIFO 3 push `mv x19, a5`). -/
noncomputable def c0FeEt2Init : BioSymState :=
  { pc := 0x0008#32
    dag := SymDag.withVars 24
    nextVar := 24
    regs := RegTree18.ofFn fun
      | .x10 => .ptr 0#32
      | _ => .const 0#32
    depth := 3
    nSlots := 24
    mem := WordTree4.ofFn 3 fun i => if i < 24 then .node i else .const 0#32 }

/-- Exact symbolic output of executing 36 real instructions of `x25519_3core_c0` `fe_e_t2`. -/
noncomputable def c0FeEt2Result : BioBlockResult :=
  (execBioBlockImg x25519_3core_c0 c0FeEt2Init 36).getD
    { endState := c0FeEt2Init, ioOps := [], pcs := [], obs := [] }

theorem c0FeEt2_exec_ok :
    execBioBlockImg x25519_3core_c0 c0FeEt2Init 36 = some c0FeEt2Result := by
  unfold c0FeEt2Result
  have h : (execBioBlockImg x25519_3core_c0 c0FeEt2Init 36).isSome = true := by decide
  cases heq : execBioBlockImg x25519_3core_c0 c0FeEt2Init 36 with
  | none => simp [heq] at h
  | some r => rfl

private theorem c0FeEt2_setup {sh₀ : BioSharedState} {env : Nat → BitVec 32}
    (hf3 : (sh₀.fifos.get 3).writable = true) :
    StackWindowOk x25519_3core_c0 0x0f80#32 3 24 ∧ c0FeEt2Init.Wf ∧
    SymIoReady 0x0f80#32 env c0FeEt2Result.endState.dag sh₀ c0FeEt2Result.ioOps := by
  have hwin : StackWindowOk x25519_3core_c0 0x0f80#32 3 24 := by
    have hLen : (imemWordsOfImage x25519_3core_c0).length = 963 := by decide +kernel
    refine ⟨by decide, ?_, by decide, by decide⟩
    rw [hLen]
    decide
  have hwf : c0FeEt2Init.Wf := ⟨SymDag.withVars_wf 24,
    fun r => by cases r <;> trivial,
    fun i hi => by
      dsimp only [c0FeEt2Init] at hi ⊢
      rw [WordTree4.get_ofFn 3 _ i (by omega)]
      simp only [hi, ↓reduceIte, SymVal.Wf, SymDag.withVars_size]⟩
  have hio : SymIoReady 0x0f80#32 env c0FeEt2Result.endState.dag sh₀ c0FeEt2Result.ioOps := by
    have hOps : c0FeEt2Result.ioOps =
        [.fifoPush 3 (c0FeEt2Result.ioOps.headD (.fifoPush 3 (.const 0#32)) |> fun
          | .fifoPush _ v => v | _ => .const 0#32)] := by decide
    rw [hOps]
    exact ⟨hf3, trivial⟩
  exact ⟨hwin, hwf, hio⟩

/-- **Live End-to-End Validation Test 1 (`x25519_3core_c0` `fe_e_t2`, 36 instructions):**
Executes 36 genuine straight-line instructions from `ImageDataX25519.x25519_3core_c0` (mixing
RV32IMC ALU, `mul`, `mulhu`, `x26` scratch, stack `lw`/`sw`, and BIO FIFO 3 push `mv x19, a5`)
directly into `BioExecBundle` (`CoreIoExec` + `BioObsStep` CT + `ExactCycleStepPrecond` RTL) in
under 20 lines! -/
theorem validate_x25519_c0_fe_e_t2_block
    {c₀ : BioCoreState} {sh₀ : BioSharedState} {clks : List (BitVec 30)}
    {env : Nat → BitVec 32}
    (hclks : clks.length = 36)
    (hpc : c₀.pc = 0x0008#32) (hnt : c₀.trapped = false) (hnp : c₀.pendingWb = none)
    (him0 : ImemMatchesImage (sh₀.imems.get 0) x25519_3core_c0)
    (hregs : SymRegsMatch 0x0f80#32 env c0FeEt2Init.dag c0FeEt2Init.regs c₀)
    (hmem : SymMemMatch 0 0x0f80#32 env c0FeEt2Init.dag 3 24 c0FeEt2Init.mem sh₀)
    (hf3 : (sh₀.fifos.get 3).writable = true) :
    ∃ c₁ sh₁,
      BioExecBundle 0 x25519_3core_c0 c₀ sh₀ clks c₁ sh₁
        (c0FeEt2Result.ioOps.map (SymIoOp.eval 0x0f80#32 env c0FeEt2Result.endState.dag))
        c0FeEt2Result.pcs
        (c0FeEt2Result.obs.map (SymObs.eval 0x0f80#32)) ∧
      c₁.pc = c0FeEt2Result.endState.pc ∧
      SymRegsMatch 0x0f80#32 env c0FeEt2Result.endState.dag c0FeEt2Result.endState.regs c₁ := by
  obtain ⟨hwin, hwf, hio⟩ := c0FeEt2_setup (env := env) hf3
  obtain ⟨c₁, sh₁, hB, hPc1, _, _, _, hR1, _, _⟩ :=
    bioExecBundle_of_execBioBlockImg hwin hwf (by decide) hclks hpc hnt hnp him0 hregs hmem
      c0FeEt2_exec_ok hio
  exact ⟨c₁, sh₁, hB, hPc1, hR1⟩

/-- Initial symbolic state for `x25519_3core_c1` `fe_mul_bfifo` (`0x0008#32`, 45 straight-line
instructions: `addi sp, -56`, `sw`, 4× BIO FIFO 1 pops `mv s0..tp, x17`, BIO FIFO 3 pop into `x27`
scratch `mv x27, x19`, `x26` scratch, 4× `mul` + 4× `mulhu`, `add`, `sltu`, stack `sw`). -/
noncomputable def c1FeMulInit : BioSymState :=
  { pc := 0x0008#32
    dag := SymDag.withVars 2
    nextVar := 2
    regs := RegTree18.ofFn fun
      | .x1 => .node 0
      | .x2 => .ptr 56#32
      | .x10 => .node 1
      | .x12 => .ptr 64#32
      | _ => .const 0#32
    depth := 3
    nSlots := 24
    mem := WordTree4.leaf (.const 0#32) }

/-- Exact symbolic output of executing 45 real instructions of `x25519_3core_c1` `fe_mul_bfifo`. -/
noncomputable def c1FeMulResult : BioBlockResult :=
  (execBioBlockImg x25519_3core_c1 c1FeMulInit 45).getD
    { endState := c1FeMulInit, ioOps := [], pcs := [], obs := [] }

theorem c1FeMul_exec_ok :
    execBioBlockImg x25519_3core_c1 c1FeMulInit 45 = some c1FeMulResult := by
  unfold c1FeMulResult
  have h : (execBioBlockImg x25519_3core_c1 c1FeMulInit 45).isSome = true := by decide
  cases heq : execBioBlockImg x25519_3core_c1 c1FeMulInit 45 with
  | none => simp [heq] at h
  | some r => rfl

/-- **Live End-to-End Validation Test 2 (`x25519_3core_c1` `fe_mul_bfifo`, 45 instructions):**
Executes 45 genuine straight-line instructions from `ImageDataX25519.x25519_3core_c1` (mixing
5 BIO FIFO pops from `x17`/`x19`, `x26`/`x27` scratch GPRs, 4× `mul` + 4× `mulhu`, `add`, `sltu`,
and 4× stack `sw`) directly into `BioExecBundle` (`CoreIoExec` + `BioObsStep` CT +
`ExactCycleStepPrecond` RTL) in under 20 lines! -/
theorem validate_x25519_c1_fe_mul_bfifo_block
    {c₀ : BioCoreState} {sh₀ : BioSharedState} {clks : List (BitVec 30)}
    {env : Nat → BitVec 32}
    (hclks : clks.length = 45)
    (hpc : c₀.pc = 0x0008#32) (hnt : c₀.trapped = false) (hnp : c₀.pendingWb = none)
    (him0 : ImemMatchesImage (sh₀.imems.get 1) x25519_3core_c1)
    (hregs : SymRegsMatch 0x0f70#32 env c1FeMulInit.dag c1FeMulInit.regs c₀)
    (hmem : SymMemMatch 1 0x0f70#32 env c1FeMulInit.dag 3 24 c1FeMulInit.mem sh₀)
    (hio : SymIoReady 0x0f70#32 env c1FeMulResult.endState.dag sh₀ c1FeMulResult.ioOps) :
    ∃ c₁ sh₁,
      BioExecBundle 1 x25519_3core_c1 c₀ sh₀ clks c₁ sh₁
        (c1FeMulResult.ioOps.map (SymIoOp.eval 0x0f70#32 env c1FeMulResult.endState.dag))
        c1FeMulResult.pcs
        (c1FeMulResult.obs.map (SymObs.eval 0x0f70#32)) ∧
      c₁.pc = c1FeMulResult.endState.pc ∧
      SymRegsMatch 0x0f70#32 env c1FeMulResult.endState.dag c1FeMulResult.endState.regs c₁ := by
  have hwin : StackWindowOk x25519_3core_c1 0x0f70#32 3 24 := by
    have hLen : (imemWordsOfImage x25519_3core_c1).length = 983 := by decide +kernel
    refine ⟨by decide, ?_, by decide, by decide⟩
    rw [hLen]
    decide
  have hwf : c1FeMulInit.Wf := ⟨SymDag.withVars_wf 2,
    fun r => by
      have hs : c1FeMulInit.dag.size = 2 := SymDag.withVars_size 2
      have h0 : 0 < c1FeMulInit.dag.size := hs.symm ▸ Nat.zero_lt_two
      have h1 : 1 < c1FeMulInit.dag.size := hs.symm ▸ Nat.one_lt_two
      cases r <;> first | trivial | exact h0 | exact h1,
    fun _ _ => trivial⟩
  obtain ⟨c₁, sh₁, hB, hPc1, _, _, _, hR1, _, _⟩ :=
    bioExecBundle_of_execBioBlockImg hwin hwf (by decide) hclks hpc hnt hnp him0 hregs hmem
      c1FeMul_exec_ok hio
  exact ⟨c₁, sh₁, hB, hPc1, hR1⟩

/-- Live `PackedRomTree` validation: executes the 36-instruction `x25519_3core_c0` `fe_e_t2`
block via 4-hop `PackedRomTree.getHalf` (`execBioBlockTree`) and produces the identical
`c0FeEt2Result` symbolic output. -/
theorem c0FeEt2Tree_exec_ok :
    execBioBlockTree x25519_3core_c0 c0FeEt2Init 36 4 = some c0FeEt2Result := by
  decide +kernel

/-- **Live End-to-End Validation Test 3 (`PackedRomTree` O(log₄ N) fetch on `x25519_3core_c0`):**
Certifies the 36-instruction `x25519_3core_c0` `fe_e_t2` block through
`bioExecBundle_of_execBioBlockTree` using depth-4 `PackedRomTree` halfword fetches (`<= 4` hops). -/
theorem validate_x25519_c0_fe_e_t2_rom_block
    {c₀ : BioCoreState} {sh₀ : BioSharedState} {clks : List (BitVec 30)}
    {env : Nat → BitVec 32}
    (hclks : clks.length = 36)
    (hpc : c₀.pc = 0x0008#32) (hnt : c₀.trapped = false) (hnp : c₀.pendingWb = none)
    (him0 : ImemMatchesImage (sh₀.imems.get 0) x25519_3core_c0)
    (hregs : SymRegsMatch 0x0f80#32 env c0FeEt2Init.dag c0FeEt2Init.regs c₀)
    (hmem : SymMemMatch 0 0x0f80#32 env c0FeEt2Init.dag 3 24 c0FeEt2Init.mem sh₀)
    (hf3 : (sh₀.fifos.get 3).writable = true) :
    ∃ c₁ sh₁,
      BioExecBundle 0 x25519_3core_c0 c₀ sh₀ clks c₁ sh₁
        (c0FeEt2Result.ioOps.map (SymIoOp.eval 0x0f80#32 env c0FeEt2Result.endState.dag))
        c0FeEt2Result.pcs
        (c0FeEt2Result.obs.map (SymObs.eval 0x0f80#32)) ∧
      c₁.pc = c0FeEt2Result.endState.pc ∧
      SymRegsMatch 0x0f80#32 env c0FeEt2Result.endState.dag c0FeEt2Result.endState.regs c₁ := by
  obtain ⟨hwin, hwf, hio⟩ := c0FeEt2_setup (env := env) hf3
  obtain ⟨c₁, sh₁, hB, hPc1, _, _, _, hR1, _, _⟩ :=
    bioExecBundle_of_execBioBlockTree (by decide) hwin hwf (by decide) hclks hpc hnt hnp him0
      hregs hmem c0FeEt2Tree_exec_ok hio
  exact ⟨c₁, sh₁, hB, hPc1, hR1⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit
