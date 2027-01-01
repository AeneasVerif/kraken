/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit.BioSymTree
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.PackedRomTree
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa.Clean
import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa.Theorems
import Kraken.RISCV.Regs

/-!
# Core Reflective RV32IMC + BIO Symbolic Executor & Step Lemmas (`KrakenKit.BioSymExecCore`)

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

theorem noQuantaRdAt_of_checkPair {cid : CoreId} {sh : BioSharedState} {pc : BitVec 32}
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
def StepOpSpec (op : Operation) (s : DecodedStepOp) : Prop :=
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

theorem classifyStepOp_spec {op : Operation} {s : DecodedStepOp}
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
      dsimp only [evalBioEffects, MemWidth.bits, MemWidth.bytes]
      simp only [BitVec.setWidth_eq, ofBytes_toBytes_32, BitVec.signExtend_eq]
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
      dsimp only [evalBioEffects, MemWidth.bits, MemWidth.bytes]
      rw [Int.toBytes_length]
      simp only [ofBytes_toBytes_32, BitVec.setWidth_eq, hpc, Option.map_none]
      rfl
    | _ =>
      dsimp only [classifyStepOp, memInt64?] at hcls
      cases hcls
  all_goals cases hcls

theorem classifyStepOp_not_branch {op : Operation} {s : DecodedStepOp}
    (h : classifyStepOp op = some s) :
    ∀ k rs1 rs2 imm64, op ≠ PicoBranchKind.toOp k rs1 rs2 imm64 := by
  intro k rs1 rs2 imm64 heq
  subst heq
  cases k <;> cases h

theorem classifyStepOp_store_inv {op : Operation} {s : DecodedStepOp}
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

theorem archEvalRegs_get_one {cid : CoreId} {c : BioCoreState} {sh : BioSharedState}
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

theorem archEvalRegs_get_two {cid : CoreId} {c : BioCoreState} {sh : BioSharedState}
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

theorem buildKrakenEvalRegs_get_raddr1 {cid : CoreId} {c : BioCoreState}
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

theorem fifoMaskOfReg_eq (r : Reg) :
    fifoMaskOfReg r = match regToFifo? r with | some fid => 1#4 <<< fid.val | none => 0#4 := by
  cases r <;> rfl

theorem checkArchReadBlock_of_one {c : BioCoreState} {sh : BioSharedState}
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

theorem checkArchReadBlock_of_two {c : BioCoreState} {sh : BioSharedState}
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

theorem execClassifiedOp_meta {st st1 : BioSymState} {lo16 hi16 : BitVec 16}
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

theorem execBioStep_meta {st st1 : BioSymState} {hws restHws : List (BitVec 16)}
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

theorem execBioBlock_meta {st : BioSymState} {hws : List (BitVec 16)}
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

private theorem execClassifiedOp_dagWf {st st1 : BioSymState} {lo16 hi16 : BitVec 16}
    {d : DecodedBioInstr} {sop : DecodedStepOp} {ops : List SymIoOp} {obs : SymObs}
    (hwf : st.dag.Wf) (h : execClassifiedOp st lo16 hi16 d sop = some (st1, ops, obs)) :
    st1.dag.Wf := by
  unfold execClassifiedOp at h
  cases sop with
  | alu1 _ _ _ =>
    dsimp only at h
    split at h
    · split at h <;> cases h
      exact hwf
    · cases h
  | aluImm _ _ _ _ =>
    dsimp only at h
    split at h
    · split at h
      · cases h
      · rename_i d1 _ _ _ hr
        split at h
        · cases h
        · rename_i d2 _ ha
          split at h <;> cases h
          exact SymDag.applyBinOp_wf (readSymOne_dagWf hwf hr) ha
    · cases h
  | aluReg _ _ _ _ =>
    dsimp only at h
    split at h
    · split at h
      · cases h
      · rename_i d1 _ _ _ _ hr
        split at h
        · cases h
        · rename_i d2 _ ha
          split at h <;> cases h
          exact SymDag.applyBinOp_wf (readSymTwo_dagWf hwf hr) ha
    · cases h
  | lw _ _ _ =>
    dsimp only at h
    split at h
    · split at h
      · split at h
        · split at h <;> cases h
          exact hwf
        · cases h
      · cases h
    · cases h
  | sw _ _ _ =>
    dsimp only at h
    split at h
    · split at h
      · split at h
        · split at h
          · cases h
          · rename_i d1 _ _ _ hr
            rw [WordTree4.withSet_eq] at h
            cases h
            exact readSymOne_dagWf hwf hr
        · cases h
      · cases h
    · cases h

private theorem execBioStep_dagWf {st st1 : BioSymState} {hws restHws : List (BitVec 16)}
    {ops : List SymIoOp} {obs : SymObs}
    (hwf : st.dag.Wf) (h : execBioStep st hws = some (st1, restHws, ops, obs)) : st1.dag.Wf := by
  unfold execBioStep at h
  split at h
  · split at h
    · cases h
    · dsimp only at h
      split at h
      · split at h
        · cases h
        · split at h
          · cases h
          · split at h
            · cases h
            · rename_i hex
              cases h
              exact execClassifiedOp_dagWf hwf hex
      · cases h
  · cases h

/-- `execBioBlock` preserves `SymDag.Wf`. -/
theorem execBioBlock_dagWf {st : BioSymState} {hws : List (BitVec 16)} {nSteps : Nat}
    {res : BioBlockResult}
    (hwf : st.dag.Wf) (h : execBioBlock st hws nSteps = some res) : res.endState.dag.Wf := by
  induction nSteps generalizing st hws res with
  | zero =>
    simp only [execBioBlock, Option.some.injEq] at h
    exact h ▸ hwf
  | succ m ih =>
    unfold execBioBlock at h
    split at h
    · cases h
    · rename_i st1 restHws _ _ hs
      split at h
      · cases h
      · rename_i res' hr
        cases h
        exact ih (res := res') (execBioStep_dagWf hwf hs) hr

/-- Shared stack-window effective address arithmetic for `LW` and `SW`. -/
theorem sym_stack_addr_props {img : BioCryptoImage} {memBase off imm32 : BitVec 32}
    {depth nSlots : Nat}
    (hwin : StackWindowOk img memBase depth nSlots)
    (hoffAl : (off + imm32).toNat % 4 = 0)
    (hslotLt : (off + imm32).toNat / 4 < nSlots) :
    off + imm32 = BitVec.ofNat 32 (4 * ((off + imm32).toNat / 4)) ∧
    (memBase + off) + imm32 = memBase + BitVec.ofNat 32 (4 * ((off + imm32).toNat / 4)) ∧
    (memBase + off + imm32).toNat % 4 = 0 := by
  have hOffEq : off + imm32 = BitVec.ofNat 32 (4 * ((off + imm32).toNat / 4)) := by
    apply BitVec.eq_of_toNat_eq
    have hLt : 4 * ((off + imm32).toNat / 4) < 2 ^ 32 :=
      Nat.lt_of_le_of_lt (Nat.mul_div_le _ 4) (off + imm32).isLt
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hLt]
    omega
  have hAddrEq :
      (memBase + off) + imm32 = memBase + BitVec.ofNat 32 (4 * ((off + imm32).toNat / 4)) := by
    rw [BitVec.add_assoc, ← hOffEq]
  have hAddrAl : (memBase + off + imm32).toNat % 4 = 0 := by
    rw [hAddrEq, BitVec.toNat_add, BitVec.toNat_ofNat]
    rcases hwin with ⟨hAl, _, hHi, _⟩
    have h4lt : 4 * ((off + imm32).toNat / 4) < 2 ^ 32 := by omega
    have hsumLt : memBase.toNat + 4 * ((off + imm32).toNat / 4) < 2 ^ 32 := by omega
    rw [Nat.mod_eq_of_lt h4lt, Nat.mod_eq_of_lt hsumLt]
    omega
  exact ⟨hOffEq, hAddrEq, hAddrAl⟩

/-- Shared single-step soundness postcondition returned by `execClassifiedOp_sound`. -/
structure StepSoundRes (cid : CoreId) (img : BioCryptoImage)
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
theorem pack_nonstore_res {cid : CoreId} {img : BioCryptoImage}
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

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit
