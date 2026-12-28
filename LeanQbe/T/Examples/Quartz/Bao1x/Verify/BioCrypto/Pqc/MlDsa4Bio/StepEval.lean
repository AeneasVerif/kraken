/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlDsa4Bio.StepRules
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.Subr.MlDsa.OverlayStubs
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlDsa1Bio.SubrLift
import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa.Clean
import LeanQbe.T.Logic.FrameCalc.WnfTactics
meta import LeanQbe.T.Logic.FrameCalc.WnfTactics

/-!
# Reflective RV32IMC + BIO Symbolic Evaluator & Pure-Op Soundness (`MlDsa4Bio.StepEval`)

Core symbolic state (`DsaSymState`), automatic decoder (`decodeDsaMiniStep`), step evaluator
(`evalDsaStep`, `evalDsaTrace`), matching invariant (`DsaSymMatches`), and soundness for all
pure ALU/memory/control-flow instructions.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlDsa4Bio

open Kraken.RISCV
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.CoreRefines
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.OnlineS

@[expose] public section

/-! ## 1. Decoded Instruction Classification (`DsaMiniOp`) & Automatic Decoder -/

/-- Exact instruction classes automatically decoded directly from `BioCryptoImage`. -/
inductive DsaMiniOp where
  | lui (rd : Reg) (imm : Int64)
  | auipc (rd : Reg) (imm : Int64)
  | addi (rd rs : Reg) (imm : Int64)
  | andi (rd rs : Reg) (imm : Int64)
  | sltiu (rd rs : Reg) (imm : Int64)
  | srli (rd rs : Reg) (sh : Nat)
  | slli (rd rs : Reg) (sh : Nat)
  | add (rd r1 r2 : Reg)
  | sub (rd r1 r2 : Reg)
  | lw (rd base : Reg) (off : Int64)
  | sw (rs base : Reg) (off : Int64)
  | jal (rd : Reg) (imm : Int64)
  | jalr (rs : Reg)
  | beq (r1 r2 : Reg) (imm : Int64)
  | bne (r1 r2 : Reg) (imm : Int64)
  | fifoPop (rd : Reg) (fid : FifoId) (isCmv : Bool)
  | fifoPush (fid : FifoId) (rs : Reg) (isCmv : Bool)
  | clkRead (rd : Reg) (isCmv : Bool)
  | setEvMaskCmv (rs : Reg)
  | evWait (rd : Reg) (isCmv : Bool)
  | evSet (rs : Reg) (isCmv : Bool)
  | evClr (rs : Reg) (isCmv : Bool)
  | halt
  deriving DecidableEq, Repr

/-- One automatically decoded instruction step at byte address `pc` of byte width `sz`. -/
structure DsaMiniStep where
  pc : Nat
  sz : Nat
  op : DsaMiniOp
  deriving DecidableEq, Repr

/-- Map a FIFO register `x16..x19` to its `FifoId`. -/
def regToFifoId? : Reg → Option FifoId
  | .x16 => some 0
  | .x17 => some 1
  | .x18 => some 2
  | .x19 => some 3
  | _ => none

/-- Expected `decodeMemAccessSpec` for `DsaMiniOp`. -/
def DsaMiniOp.expectedMemSpec : DsaMiniOp → Option (Bool × BitVec 5 × BitVec 32 × Nat)
  | .lw _ base off => some (false, BitVec.ofNat 5 base.toNat, off.toBitVec.setWidth 32, 4)
  | .sw _ base off => some (true, BitVec.ofNat 5 base.toNat, off.toBitVec.setWidth 32, 4)
  | _ => none

/-- Canonical `Operation` corresponding to each non-halt `DsaMiniOp`. -/
def DsaMiniOp.toBioOp? : DsaMiniOp → Option Operation
  | .lui rd imm => some (.LUI rd (.int64 imm))
  | .auipc rd imm => some (.AUIPC rd (.int64 imm))
  | .addi rd rs imm => some (.ADDI rd rs (.int64 imm))
  | .andi rd rs imm => some (.ANDI rd rs (.int64 imm))
  | .sltiu rd rs imm => some (.SLTIU rd rs (.int64 imm))
  | .srli rd rs sh => some (.SRLI rd rs sh)
  | .slli rd rs sh => some (.SLLI rd rs sh)
  | .add rd r1 r2 => some (.ADD rd r1 r2)
  | .sub rd r1 r2 => some (.SUB rd r1 r2)
  | .lw rd base off => some (.LW rd ⟨base, .int64 off⟩)
  | .sw rs base off => some (.SW rs ⟨base, .int64 off⟩)
  | .jal rd imm => some (.JAL rd (.int64 imm))
  | .jalr rs => some (.JALR .x0 rs (.int64 0))
  | .beq r1 r2 imm => some (.BEQ r1 r2 (.int64 imm))
  | .bne r1 r2 imm => some (.BNE r1 r2 (.int64 imm))
  | .fifoPop rd fid false => some (.ADDI rd (fifoReg fid) (.int64 0))
  | .fifoPop rd fid true => some (.ADD rd .x0 (fifoReg fid))
  | .fifoPush fid rs false => some (.ADDI (fifoReg fid) rs (.int64 0))
  | .fifoPush fid rs true => some (.ADD (fifoReg fid) .x0 rs)
  | .clkRead rd false => some (.ADDI rd .x31 (.int64 0))
  | .clkRead rd true => some (.ADD rd .x0 .x31)
  | .setEvMaskCmv rs => some (.ADD .x27 .x0 rs)
  | .evWait rd false => some (.ADDI rd .x30 (.int64 0))
  | .evWait rd true => some (.ADD rd .x0 .x30)
  | .evSet rs false => some (.ADDI .x28 rs (.int64 0))
  | .evSet rs true => some (.ADD .x28 .x0 rs)
  | .evClr rs false => some (.ADDI .x29 rs (.int64 0))
  | .evClr rs true => some (.ADD .x29 .x0 rs)
  | .halt => none

/-- Register/shift validity predicate for `DsaMiniOp`. -/
def DsaMiniOp.regsOk : DsaMiniOp → Bool
  | .lui rd _ => decide (rd ≠ .x0) && isPureReg rd
  | .auipc rd _ => decide (rd ≠ .x0) && rd.toNat < 16
  | .addi rd rs _ => decide (rd ≠ .x0) && isPureReg rd && isPureReg rs
  | .andi rd rs _ | .sltiu rd rs _ => decide (rd ≠ .x0) && rd.toNat < 16 && rs.toNat < 16
  | .srli rd rs sh | .slli rd rs sh =>
    decide (rd ≠ .x0) && rd.toNat < 16 && rs.toNat < 16 && sh < 32
  | .add rd r1 r2 | .sub rd r1 r2 =>
    decide (rd ≠ .x0) && rd.toNat < 16 && r1.toNat < 16 && r2.toNat < 16
  | .lw rd base _ => decide (rd ≠ .x0) && rd.toNat < 16 && base.toNat < 16
  | .sw rs base _ => rs.toNat < 16 && base.toNat < 16
  | .jal rd _ => rd.toNat < 16
  | .jalr rs => rs.toNat < 16
  | .beq r1 r2 _ | .bne r1 r2 _ => r1.toNat < 16 && r2.toNat < 16
  | .fifoPop rd _ _ | .clkRead rd _ | .evWait rd _ => decide (rd ≠ .x0) && rd.toNat < 16
  | .fifoPush _ rs _ | .setEvMaskCmv rs | .evSet rs _ | .evClr rs _ => rs.toNat < 16
  | .halt => true

/-- Classify a decoded `Kraken.RISCV.Operation` into `DsaMiniOp`. -/
def classifyBioOp : Operation → Option DsaMiniOp
  | .LUI rd (.int64 imm) => some (.lui rd imm)
  | .AUIPC rd (.int64 imm) => some (.auipc rd imm)
  | .ADDI rd rs (.int64 imm) =>
    if imm == 0 then
      match regToFifoId? rs with
      | some fid => some (.fifoPop rd fid false)
      | none =>
        match regToFifoId? rd with
        | some fid => some (.fifoPush fid rs false)
        | none =>
          if rs == .x31 then some (.clkRead rd false)
          else if rs == .x30 then some (.evWait rd false)
          else if rd == .x28 then some (.evSet rs false)
          else if rd == .x29 then some (.evClr rs false)
          else some (.addi rd rs imm)
    else some (.addi rd rs imm)
  | .ANDI rd rs (.int64 imm) => some (.andi rd rs imm)
  | .SLTIU rd rs (.int64 imm) => some (.sltiu rd rs imm)
  | .SRLI rd rs sh => some (.srli rd rs sh)
  | .SLLI rd rs sh => some (.slli rd rs sh)
  | .ADD rd .x0 rs =>
    match regToFifoId? rs with
    | some fid => some (.fifoPop rd fid true)
    | none =>
      match regToFifoId? rd with
      | some fid => some (.fifoPush fid rs true)
      | none =>
        if rs == .x31 then some (.clkRead rd true)
        else if rs == .x30 then some (.evWait rd true)
        else if rd == .x27 then some (.setEvMaskCmv rs)
        else if rd == .x28 then some (.evSet rs true)
        else if rd == .x29 then some (.evClr rs true)
        else some (.add rd .x0 rs)
  | .ADD rd r1 r2 => some (.add rd r1 r2)
  | .SUB rd r1 r2 => some (.sub rd r1 r2)
  | .LW rd ⟨base, .int64 off⟩ => some (.lw rd base off)
  | .SW rs ⟨base, .int64 off⟩ => some (.sw rs base off)
  | .JAL rd (.int64 imm) => some (.jal rd imm)
  | .JALR .x0 rs (.int64 0) => some (.jalr rs)
  | .BEQ r1 r2 (.int64 imm) => some (.beq r1 r2 imm)
  | .BNE r1 r2 (.int64 imm) => some (.bne r1 r2 imm)
  | _ => none

/-- Automatically decode and validate one instruction at byte address `pc` in `img`. -/
def decodeDsaMiniStep (img : BioCryptoImage) (pc : Nat) : Option DsaMiniStep :=
  if pc % 2 == 0 && pc + 4 ≤ 4 * (img.imageBytes / 4) then
    let lo := dsaImgHalfAt img pc
    let w := dsaImgWord32At img pc
    match bioDecode lo w with
    | none =>
      if decodeMemAccessSpec lo w == none then some ⟨pc, 2, .halt⟩ else none
    | some d =>
      if bioWellFormedInstr d && decNoGpio d && (d.size == 2 || d.size == 4) then
        match classifyBioOp d.instr.op with
        | some op =>
          if op.regsOk && decide (op.toBioOp? = some d.instr.op) &&
              decodeMemAccessSpec lo w == op.expectedMemSpec then
            some ⟨pc, d.size, op⟩
          else none
        | none => none
      else none
  else none

/-! ## 2. Symbolic Core State (`DsaSymState`), Step IO, & Evaluator -/

/-- Flat symbolic register file (`x1..x15`, `x26 = gpioMask`, `x27 = eventMask`) for O(1) kernel
reduction. -/
structure DsaSymState where
  pc : Nat := 0
  trapped : Bool := false
  x1 : Option (BitVec 32) := none
  x2 : Option (BitVec 32) := none
  x3 : Option (BitVec 32) := none
  x4 : Option (BitVec 32) := none
  x5 : Option (BitVec 32) := none
  x6 : Option (BitVec 32) := none
  x7 : Option (BitVec 32) := none
  x8 : Option (BitVec 32) := none
  x9 : Option (BitVec 32) := none
  x10 : Option (BitVec 32) := none
  x11 : Option (BitVec 32) := none
  x12 : Option (BitVec 32) := none
  x13 : Option (BitVec 32) := none
  x14 : Option (BitVec 32) := none
  x15 : Option (BitVec 32) := none
  x26 : Option (BitVec 32) := none
  x27 : Option (BitVec 32) := none
  mem : List (Nat × Option (BitVec 32)) := []
  deriving DecidableEq, Repr

/-- Lookup pure register (`x0..x15`, `x26`, `x27`) in `DsaSymState`. -/
def DsaSymState.getReg (s : DsaSymState) : Reg → Option (BitVec 32)
  | .x0 => some 0#32
  | .x1 => s.x1 | .x2 => s.x2 | .x3 => s.x3 | .x4 => s.x4
  | .x5 => s.x5 | .x6 => s.x6 | .x7 => s.x7 | .x8 => s.x8
  | .x9 => s.x9 | .x10 => s.x10 | .x11 => s.x11 | .x12 => s.x12
  | .x13 => s.x13 | .x14 => s.x14 | .x15 => s.x15
  | .x26 => s.x26 | .x27 => s.x27
  | _ => none

/-- Update pure register (`x1..x15`, `x26`, `x27`) in `DsaSymState`. -/
def DsaSymState.setReg (s : DsaSymState) (r : Reg) (v : Option (BitVec 32)) : DsaSymState :=
  match r with
  | .x1 => { s with x1 := v } | .x2 => { s with x2 := v } | .x3 => { s with x3 := v }
  | .x4 => { s with x4 := v } | .x5 => { s with x5 := v } | .x6 => { s with x6 := v }
  | .x7 => { s with x7 := v } | .x8 => { s with x8 := v } | .x9 => { s with x9 := v }
  | .x10 => { s with x10 := v } | .x11 => { s with x11 := v } | .x12 => { s with x12 := v }
  | .x13 => { s with x13 := v } | .x14 => { s with x14 := v } | .x15 => { s with x15 := v }
  | .x26 => { s with x26 := v } | .x27 => { s with x27 := v }
  | _ => s

/-- IO action emitted by one symbolic step. -/
inductive DsaStepIo where
  | pure
  | fifoPop (fid : FifoId) (v : BitVec 32)
  | fifoPush (fid : FifoId) (v : BitVec 32)
  | clkRead
  | evSet (m24 : BitVec 24)
  | evClr (m24 : BitVec 24)
  | evWait (m32 : BitVec 32)
  | halt
  deriving DecidableEq, Repr

/-- Lookup tracked SRAM word `w` in `mem`. -/
def memLookup (mem : List (Nat × Option (BitVec 32))) (w : Nat) :
    Option (Option (BitVec 32)) :=
  List.lookup w mem

/-- Association-list update replacing/prepending word index `w` with `ov`. -/
def setMemWord (mem : List (Nat × Option (BitVec 32))) (w : Nat) (ov : Option (BitVec 32)) :
    List (Nat × Option (BitVec 32)) :=
  (w, ov) :: mem.filter (fun p => p.1 != w)

/-- Evaluate one decoded `DsaMiniStep` on symbolic state `s`. -/
def evalDsaOp (img : BioCryptoImage) (minWrW maxWrW : Nat)
    (s : DsaSymState) (ms : DsaMiniStep) (popVal : BitVec 32 := 0#32) :
    Option (DsaSymState × DsaStepIo × BioObsStep) :=
  let pc32 := BitVec.ofNat 32 ms.pc
  let nextPc := (ms.pc + ms.sz) % 2 ^ 32
  let obs0 : BioObsStep := { pc := pc32, memAccess := none, status := some .stepped }
  match ms.op with
  | .lui rd imm =>
    some ({ s.setReg rd (some (imm.toBitVec.setWidth 32 <<< 12)) with pc := nextPc }, .pure, obs0)
  | .auipc rd imm =>
    let v := pc32 + (imm.toBitVec.setWidth 32 <<< 12)
    some ({ s.setReg rd (some v) with pc := nextPc }, .pure, obs0)
  | .addi rd rs imm =>
    let ov := (s.getReg rs).map fun v => v + imm.toBitVec.setWidth 32
    some ({ s.setReg rd ov with pc := nextPc }, .pure, obs0)
  | .andi rd rs imm =>
    let ov := (s.getReg rs).map fun v => v &&& imm.toBitVec.setWidth 32
    some ({ s.setReg rd ov with pc := nextPc }, .pure, obs0)
  | .sltiu rd rs imm =>
    let ov := (s.getReg rs).map fun v =>
      if v.ult (imm.toBitVec.setWidth 32) then 1#32 else 0#32
    some ({ s.setReg rd ov with pc := nextPc }, .pure, obs0)
  | .srli rd rs sh =>
    let ov := (s.getReg rs).map fun (v : BitVec 32) => v >>> sh
    some ({ s.setReg rd ov with pc := nextPc }, .pure, obs0)
  | .slli rd rs sh =>
    let ov := (s.getReg rs).map fun (v : BitVec 32) => v <<< sh
    some ({ s.setReg rd ov with pc := nextPc }, .pure, obs0)
  | .add rd r1 r2 =>
    let ov := match s.getReg r1, s.getReg r2 with
      | some v1, some v2 => some (v1 + v2)
      | _, _ => none
    some ({ s.setReg rd ov with pc := nextPc }, .pure, obs0)
  | .sub rd r1 r2 =>
    let ov := match s.getReg r1, s.getReg r2 with
      | some v1, some v2 => some (v1 - v2)
      | _, _ => none
    some ({ s.setReg rd ov with pc := nextPc }, .pure, obs0)
  | .lw rd base off =>
    match s.getReg base with
    | none => none
    | some bv =>
      let addr := bv + off.toBitVec.setWidth 32
      if addr.toNat % 4 == 0 && addr.toNat < 4096 then
        let idx := addr.toNat / 4
        let ov : Option (BitVec 32) :=
          match memLookup s.mem idx with
          | some v => v
          | none => if idx < img.imageBytes / 4 then some (dsaImgWordAt img idx) else none
        let obs : BioObsStep :=
          { pc := pc32, memAccess := some (false, addr, 4), status := some .stepped }
        some ({ s.setReg rd ov with pc := nextPc }, .pure, obs)
      else none
  | .sw rs base off =>
    match s.getReg base with
    | none => none
    | some bv =>
      let addr := bv + off.toBitVec.setWidth 32
      let idx := addr.toNat / 4
      if addr.toNat % 4 == 0 && addr.toNat < 4096 && minWrW ≤ idx && idx < maxWrW then
        let obs : BioObsStep :=
          { pc := pc32, memAccess := some (true, addr, 4), status := some .stepped }
        some ({ s with pc := nextPc, mem := setMemWord s.mem idx (s.getReg rs) }, .pure, obs)
      else none
  | .jal rd imm =>
    let tgt := ((pc32 + imm.toBitVec.setWidth 32) &&& ~~~1#32).toNat
    let s1 := if rd == .x0 then s else s.setReg rd (some (BitVec.ofNat 32 nextPc))
    some ({ s1 with pc := tgt }, .pure, obs0)
  | .jalr rs =>
    match s.getReg rs with
    | none => none
    | some rv => some ({ s with pc := (rv &&& ~~~1#32).toNat }, .pure, obs0)
  | .beq r1 r2 imm =>
    match s.getReg r1, s.getReg r2 with
    | some v1, some v2 =>
      let tgt := if v1 == v2 then ((pc32 + imm.toBitVec.setWidth 32) &&& ~~~1#32).toNat
        else nextPc
      some ({ s with pc := tgt }, .pure, obs0)
    | _, _ => none
  | .bne r1 r2 imm =>
    match s.getReg r1, s.getReg r2 with
    | some v1, some v2 =>
      let tgt := if v1 != v2 then ((pc32 + imm.toBitVec.setWidth 32) &&& ~~~1#32).toNat
        else nextPc
      some ({ s with pc := tgt }, .pure, obs0)
    | _, _ => none
  | .fifoPop rd fid _ =>
    some ({ s.setReg rd (some popVal) with pc := nextPc }, .fifoPop fid popVal, obs0)
  | .fifoPush fid rs _ =>
    match s.getReg rs with
    | none => none
    | some v => some ({ s with pc := nextPc }, .fifoPush fid v, obs0)
  | .clkRead rd _ =>
    some ({ s.setReg rd none with pc := nextPc }, .clkRead, obs0)
  | .setEvMaskCmv rs =>
    some ({ s with pc := nextPc, x27 := s.getReg rs }, .pure, obs0)
  | .evWait rd _ =>
    match s.x27 with
    | none => none
    | some m32 => some ({ s.setReg rd none with pc := nextPc }, .evWait m32, obs0)
  | .evSet rs _ =>
    match s.getReg rs with
    | none => none
    | some v => some ({ s with pc := nextPc }, .evSet (v.extractLsb' 0 24), obs0)
  | .evClr rs _ =>
    match s.getReg rs with
    | none => none
    | some v => some ({ s with pc := nextPc }, .evClr (v.extractLsb' 0 24), obs0)
  | .halt =>
    some ({ s with trapped := true }, .halt,
      { pc := pc32, memAccess := none, status := some .trapped })

/-- Evaluate one symbolic step directly from `img` with writable word window
`[minWrW .. maxWrW)`. -/
def evalDsaStep (img : BioCryptoImage) (minWrW maxWrW : Nat)
    (s : DsaSymState) (popVal : BitVec 32 := 0#32) :
    Option (DsaSymState × DsaStepIo × BioObsStep) :=
  if s.trapped then none
  else if memLookup s.mem (s.pc / 4) != none || memLookup s.mem ((s.pc + 2) / 4) != none then none
  else
    match decodeDsaMiniStep img s.pc with
    | none => none
    | some ms => evalDsaOp img minWrW maxWrW s ms popVal

/-- Multi-step symbolic trace evaluator fed by a list of FIFO pop payloads `pops`. -/
def evalDsaTrace (img : BioCryptoImage) (minWrW maxWrW : Nat) :
    Nat → DsaSymState → List (BitVec 32) →
      Option (DsaSymState × List (DsaSymState × DsaStepIo × BioObsStep))
  | 0, s, _ => some (s, [])
  | n + 1, s, pops =>
    let pv := pops.headD 0#32
    match evalDsaStep img minWrW maxWrW s pv with
    | none => none
    | some (s', io, obs) =>
      let pops' := match io with | .fifoPop _ _ => pops.tail | _ => pops
      match evalDsaTrace img minWrW maxWrW n s' pops' with
      | none => none
      | some (sFinal, rest) => some (sFinal, (s, io, obs) :: rest)

/-! ## 3. Concrete Matching Relation `DsaSymMatches` & Result Judgment -/

/-- Concrete correspondence between symbolic state `s` and `(c, im)` relative to image `img` and
writable word window `[minWrW .. maxWrW)`. -/
def DsaSymMatches (img : BioCryptoImage) (minWrW maxWrW : Nat)
    (s : DsaSymState) (c : BioCoreState) (im : Imem) : Prop :=
  (∀ w : Nat, w < img.imageBytes / 4 → memLookup s.mem w = none →
    im.readWord (BitVec.ofNat 10 w) = dsaImgWordAt img w) ∧
  (∀ w ov, memLookup s.mem w = some ov →
    minWrW ≤ w ∧ w < maxWrW ∧ ∀ v, ov = some v → im.readWord (BitVec.ofNat 10 w) = v) ∧
  c.pc = BitVec.ofNat 32 s.pc ∧ s.pc < 2 ^ 32 ∧
  c.trapped = s.trapped ∧ c.pendingWb = none ∧
  (∀ r : Reg, r.toNat < 16 → ∀ v, s.getReg r = some v → c.regs.get r = v) ∧
  (∀ v, s.x26 = some v → c.gpioMask = v) ∧
  (∀ v, s.x27 = some v → c.eventMask = v)

/-- Exact postcondition of one symbolic step lifted to real `BioIsa.stepCore` + `CoreObsExec`. -/
def DsaStepResult (img : BioCryptoImage) (minWrW maxWrW : Nat) (cid : CoreId)
    (s' : DsaSymState) (io : DsaStepIo) (obs : BioObsStep)
    (c : BioCoreState) (sh : BioSharedState) : Prop :=
  match io with
  | .pure =>
    ∀ clk : BitVec 30, ∃ c' sh',
      CoreObsExec cid c sh [clk] c' sh' [] [c.pc] [obs] ∧
      DsaSymMatches img minWrW maxWrW s' c' (sh'.imems.get cid) ∧
      (∀ w, (w < minWrW ∨ maxWrW ≤ w) → w < 1024 →
        (sh'.imems.get cid).readWord (BitVec.ofNat 10 w) =
          (sh.imems.get cid).readWord (BitVec.ofNat 10 w)) ∧
      (∀ o, o ≠ cid → sh'.imems.get o = sh.imems.get o) ∧
      sh'.fifos = sh.fifos ∧ sh'.eventBits = sh.eventBits
  | .fifoPop fid v =>
    ((sh.fifos.get fid).entries = [] →
      ∀ env : BioCoreEnv, stepCore cid c sh env = (c, sh, .blocked (.fifoEmpty fid))) ∧
    (∀ rest, (sh.fifos.get fid).entries = v :: rest → ∀ clk : BitVec 30, ∃ c' sh',
      CoreObsExec cid c sh [clk] c' sh' [.fifoPop fid v] [c.pc] [obs] ∧
      DsaSymMatches img minWrW maxWrW s' c' (sh'.imems.get cid) ∧
      sh'.imems = sh.imems ∧ sh'.eventBits = sh.eventBits ∧
      sh'.fifos = sh.fifos.set fid (sh.fifos.get fid).pop.2)
  | .fifoPush fid v =>
    ((sh.fifos.get fid).writable = false →
      ∀ env : BioCoreEnv, stepCore cid c sh env = (c, sh, .blocked (.fifoFull fid))) ∧
    ((sh.fifos.get fid).writable = true → ∀ clk : BitVec 30, ∃ c' sh',
      CoreObsExec cid c sh [clk] c' sh' [.fifoPush fid v] [c.pc] [obs] ∧
      DsaSymMatches img minWrW maxWrW s' c' (sh'.imems.get cid) ∧
      sh'.imems = sh.imems ∧ sh'.eventBits = sh.eventBits ∧
      sh'.fifos = sh.fifos.set fid ((sh.fifos.get fid).push v))
  | .clkRead =>
    ∀ clk : BitVec 30, ∃ c' sh',
      CoreObsExec cid c sh [clk] c' sh' [.clkRead ((BitVec.ofNat 2 cid.val) ++ clk)] [c.pc] [obs] ∧
      DsaSymMatches img minWrW maxWrW s' c' (sh'.imems.get cid) ∧
      sh'.imems = sh.imems ∧ sh'.fifos = sh.fifos ∧ sh'.eventBits = sh.eventBits
  | .evSet m24 =>
    ∀ clk : BitVec 30, ∃ c' sh',
      CoreObsExec cid c sh [clk] c' sh' [.evSet m24] [c.pc] [obs] ∧
      DsaSymMatches img minWrW maxWrW s' c' (sh'.imems.get cid) ∧
      sh'.imems = sh.imems ∧ sh'.fifos = sh.fifos ∧
      sh'.eventBits = sh.eventBits ||| m24
  | .evClr m24 =>
    ∀ clk : BitVec 30, ∃ c' sh',
      CoreObsExec cid c sh [clk] c' sh' [.evClr m24] [c.pc] [obs] ∧
      DsaSymMatches img minWrW maxWrW s' c' (sh'.imems.get cid) ∧
      sh'.imems = sh.imems ∧ sh'.fifos = sh.fifos ∧
      sh'.eventBits = sh.eventBits &&& ~~~m24
  | .evWait m32 =>
    (m32 ≠ 0#32 → (m32 &&& sh.aggregatedEvents) = 0#32 →
      ∀ env : BioCoreEnv, stepCore cid c sh env = (c, sh, .blocked .event)) ∧
    ((m32 = 0#32 ∨ (m32 &&& sh.aggregatedEvents) ≠ 0#32) → ∀ clk : BitVec 30, ∃ c' sh',
      CoreObsExec cid c sh [clk] c' sh' [.evWait m32 sh.aggregatedEvents] [c.pc] [obs] ∧
      DsaSymMatches img minWrW maxWrW s' c' (sh'.imems.get cid) ∧
      sh'.imems = sh.imems ∧ sh'.fifos = sh.fifos ∧ sh'.eventBits = sh.eventBits)
  | .halt =>
    ∀ clk : BitVec 30, ∃ c' sh',
      CoreObsExec cid c sh [clk] c' sh' [.halt] [c.pc] [obs] ∧
      DsaSymMatches img minWrW maxWrW s' c' (sh'.imems.get cid) ∧
      sh'.imems = sh.imems ∧ sh'.fifos = sh.fifos ∧ sh'.eventBits = sh.eventBits

/-- Initial matching from any `CoreResetReady` core and `ImemMatchesDsaImg img im`. -/
theorem dsaSymMatches_init {img : BioCryptoImage} {minWrW maxWrW : Nat}
    {c : BioCoreState} {im : Imem}
    (hReady : CoreResetReady c) (hIm : ImemMatchesDsaImg img im) :
    DsaSymMatches img minWrW maxWrW {} c im := by
  refine ⟨fun w hw _ => hIm w hw, fun _ _ h => (by cases h), hReady.1, by decide,
    hReady.2.1, hReady.2.2.1, fun r hr v hv => ?_, fun _ h => (by cases h),
    fun _ h => (by cases h)⟩
  cases r with
  | x0 =>
    cases hv
    rfl
  | x1 | x2 | x3 | x4 | x5 | x6 | x7 | x8 | x9 | x10 | x11 | x12 | x13 | x14 | x15 => cases hv
  | _ => exact absurd hr (by decide)

/-- When `img.imageBytes / 4 ≤ minWrW`, `DsaSymMatches` implies full `ImemMatchesDsaImg img im`. -/
theorem dsaSymMatches_imem {img : BioCryptoImage} {minWrW maxWrW : Nat}
    {s : DsaSymState} {c : BioCoreState} {im : Imem}
    (hm : DsaSymMatches img minWrW maxWrW s c im) (hle : img.imageBytes / 4 ≤ minWrW) :
    ImemMatchesDsaImg img im := by
  intro w hw
  cases hlu : memLookup s.mem w with
  | none => exact hm.1 w hw hlu
  | some ov =>
    have hbd := (hm.2.1 w ov hlu).1
    omega

theorem dsaSymMatches_readPure {img minWrW maxWrW s c im r v}
    (hm : DsaSymMatches img minWrW maxWrW s c im)
    (hr : isPureReg r = true) (hv : s.getReg r = some v) :
    readPureReg c r = v := by
  cases r with
  | x0 | x1 | x2 | x3 | x4 | x5 | x6 | x7 | x8 | x9 | x10 | x11 | x12 | x13 | x14 | x15 =>
    exact hm.2.2.2.2.2.2.1 _ (by decide) v hv
  | x26 => exact hm.2.2.2.2.2.2.2.1 v hv
  | x27 => exact hm.2.2.2.2.2.2.2.2 v hv
  | _ => exact absurd hr (by decide)

theorem dsaSymMatches_setPureOpt {img minWrW maxWrW s c im r v pc'}
    (ov : Option (BitVec 32)) (hov : ∀ w, ov = some w → v = w)
    (hm : DsaSymMatches img minWrW maxWrW s c im)
    (hr0 : r ≠ .x0) (hr : isPureReg r = true) (hpc' : pc' < 2 ^ 32) :
    DsaSymMatches img minWrW maxWrW { s.setReg r ov with pc := pc' }
      { writePureReg c r v with pc := BitVec.ofNat 32 pc' } im := by
  cases r with
  | x0 => exact absurd rfl hr0
  | x26 =>
    refine ⟨hm.1, hm.2.1, rfl, hpc', hm.2.2.2.2.1, hm.2.2.2.2.2.1, fun r' hr' w hw => ?_,
      fun w hw => hov w hw, hm.2.2.2.2.2.2.2.2⟩
    cases r' <;> first | exact absurd hr' (by decide) | exact hm.2.2.2.2.2.2.1 _ hr' w hw
  | x27 =>
    refine ⟨hm.1, hm.2.1, rfl, hpc', hm.2.2.2.2.1, hm.2.2.2.2.2.1, fun r' hr' w hw => ?_,
      hm.2.2.2.2.2.2.2.1, fun w hw => hov w hw⟩
    cases r' <;> first | exact absurd hr' (by decide) | exact hm.2.2.2.2.2.2.1 _ hr' w hw
  | x1 | x2 | x3 | x4 | x5 | x6 | x7 | x8 | x9 | x10 | x11 | x12 | x13 | x14 | x15 =>
    refine ⟨hm.1, hm.2.1, rfl, hpc', hm.2.2.2.2.1, hm.2.2.2.2.2.1, fun r' hr' w hw => ?_,
      hm.2.2.2.2.2.2.2.1, hm.2.2.2.2.2.2.2.2⟩
    cases r' with
    | x0 | x1 | x2 | x3 | x4 | x5 | x6 | x7 | x8 | x9 | x10 | x11 | x12 | x13 | x14 | x15 =>
      first
        | exact hov w hw
        | exact hm.2.2.2.2.2.2.1 _ hr' w hw
    | _ => exact absurd hr' (by decide)
  | _ => exact absurd hr (by decide)

theorem dsaSymMatches_setRegOpt {img minWrW maxWrW s c im r v pc'}
    (ov : Option (BitVec 32)) (hov : ∀ w, ov = some w → v = w)
    (hm : DsaSymMatches img minWrW maxWrW s c im)
    (hr0 : r ≠ .x0) (hr16 : r.toNat < 16) (hpc' : pc' < 2 ^ 32) :
    DsaSymMatches img minWrW maxWrW { s.setReg r ov with pc := pc' }
      { c with pc := BitVec.ofNat 32 pc', regs := c.regs.set r v } im := by
  have hr : isPureReg r = true := by simp [isPureReg, hr16]
  have h := dsaSymMatches_setPureOpt ov hov hm hr0 hr hpc'
  have heq : writePureReg c r v = { c with regs := c.regs.set r v } := by
    cases r <;> first | exact absurd hr16 (by decide) | rfl
  simpa [heq] using h

theorem dsaSymMatches_pcOnly {img minWrW maxWrW s c im pc'}
    (hm : DsaSymMatches img minWrW maxWrW s c im) (hpc' : pc' < 2 ^ 32) :
    DsaSymMatches img minWrW maxWrW { s with pc := pc' }
      { c with pc := BitVec.ofNat 32 pc' } im :=
  ⟨hm.1, hm.2.1, rfl, hpc', hm.2.2.2.2.1, hm.2.2.2.2.2.1, hm.2.2.2.2.2.2.1,
    hm.2.2.2.2.2.2.2.1, hm.2.2.2.2.2.2.2.2⟩

theorem memLookup_setMemWord (mem : List (Nat × Option (BitVec 32))) (w k : Nat)
    (ov : Option (BitVec 32)) :
    memLookup (setMemWord mem w ov) k = if k == w then some ov else memLookup mem k := by
  unfold memLookup setMemWord
  dsimp only [List.lookup]
  by_cases hEq : k = w
  · subst hEq
    simp
  · have hbf : (k == w) = false := beq_false_of_ne hEq
    simp only [hbf]
    induction mem with
    | nil => rfl
    | cons p rest ih =>
      rcases p with ⟨a, b⟩
      dsimp only [List.filter]
      by_cases haw : a = w
      · subst haw
        simp only [bne_self_eq_false, List.lookup, hbf, ih]
      · have hne : (a != w) = true := bne_iff_ne.mpr haw
        simp only [hne, List.lookup]
        cases hka : (k == a) <;> simp [ih]

theorem dsaSymMatches_writeMem {img minWrW maxWrW s c im idx v pc'}
    (ov : Option (BitVec 32)) (hov : ∀ w, ov = some w → v = w)
    (hm : DsaSymMatches img minWrW maxWrW s c im) (hfit : img.imageBytes ≤ 4096)
    (hmin : minWrW ≤ idx) (hmax : idx < maxWrW) (h1024 : maxWrW ≤ 1024) (hpc' : pc' < 2 ^ 32) :
    DsaSymMatches img minWrW maxWrW { s with pc := pc', mem := setMemWord s.mem idx ov }
      { c with pc := BitVec.ofNat 32 pc' } (im.writeWord (BitVec.ofNat 10 idx) v) := by
  have hne10 : ∀ w : Nat, w < 1024 → w ≠ idx → BitVec.ofNat 10 idx ≠ BitVec.ofNat 10 w :=
    fun w hw hne hEq => by
      have hn := congrArg BitVec.toNat hEq
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : idx < 1024),
        Nat.mod_eq_of_lt hw] at hn
      omega
  refine ⟨fun w hw hlu => ?_, fun w ov' hlu => ?_, rfl, hpc', hm.2.2.2.2.1, hm.2.2.2.2.2.1,
    hm.2.2.2.2.2.2.1, hm.2.2.2.2.2.2.2.1, hm.2.2.2.2.2.2.2.2⟩
  · rw [memLookup_setMemWord] at hlu
    by_cases heq : w = idx
    · subst heq
      simp at hlu
    · have hbf : (w == idx) = false := beq_false_of_ne heq
      simp only [hbf, Bool.false_eq_true, ↓reduceIte] at hlu
      rw [WordMem.readWord_writeWord_ne _ (hne10 w (by omega) heq)]
      exact hm.1 w hw hlu
  · rw [memLookup_setMemWord] at hlu
    by_cases heq : w = idx
    · subst heq
      simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hlu
      subst hlu
      refine ⟨hmin, hmax, fun x hx => ?_⟩
      rw [WordMem.readWord_writeWord_same, hov x hx]
    · have hbf : (w == idx) = false := beq_false_of_ne heq
      simp only [hbf, Bool.false_eq_true, ↓reduceIte] at hlu
      obtain ⟨h1, h2, h3⟩ := hm.2.1 w ov' hlu
      refine ⟨h1, h2, fun x hx => ?_⟩
      rw [WordMem.readWord_writeWord_ne _ (hne10 w (by omega) heq)]
      exact h3 x hx

/-! ## 4. Compact Status, `c.mv` IO, & `CoreObsExec` Helpers -/

theorem coreObsExec_of_io_single {cid : CoreId} {c₀ c₁ : BioCoreState}
    {sh₀ sh₁ : BioSharedState} {ops : List BioIoOp} {clk : BitVec 30} {pc : Nat}
    (hio : CoreIoExec cid c₀ sh₀ [clk] c₁ sh₁ ops [c₀.pc])
    (hst : (stepCore cid c₀ sh₀ { quantum := false, clkCount := clk }).2.2 = .stepped)
    (hma : bioCoreMemAccess cid c₀ sh₀ = none) (hpc : c₀.pc = BitVec.ofNat 32 pc) :
    CoreObsExec cid c₀ sh₀ [clk] c₁ sh₁ ops [c₀.pc]
      [{ pc := BitVec.ofNat 32 pc, memAccess := none, status := some .stepped }] := by
  refine ⟨hio, ?_⟩
  simp only [nonQuantumEnvs, List.map_cons, List.map_nil, bioCoreObsTrace, hma, hpc]
  rcases hs : stepCore cid c₀ sh₀ { quantum := false, clkCount := clk } with ⟨c', sh', st⟩
  rw [hs] at hst
  subst hst
  rfl

theorem coreObsExec_rw_obs {cid : CoreId} {c₀ c₁ : BioCoreState}
    {sh₀ sh₁ : BioSharedState} {ops : List BioIoOp} {clk : BitVec 30} {pc : Nat}
    {ma : Option (Bool × BitVec 32 × Nat)}
    (hco : CoreObsExec cid c₀ sh₀ [clk] c₁ sh₁ ops [c₀.pc]
      [{ pc := c₀.pc, memAccess := ma, status := some .stepped }])
    (hpc : c₀.pc = BitVec.ofNat 32 pc) :
    CoreObsExec cid c₀ sh₀ [clk] c₁ sh₁ ops [c₀.pc]
      [{ pc := BitVec.ofNat 32 pc, memAccess := ma, status := some .stepped }] :=
  ⟨hco.io, by rw [hco.obs_eq, hpc]⟩

theorem pure_step_pack {img minWrW maxWrW cid s' c c' sh d} {ma}
    (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hdec : bioDecode (bioFetchHalf cid sh (c.pc &&& ~~~1#32))
      (bioFetchWord32 cid sh (c.pc &&& ~~~1#32)) = some d)
    (hng : decNoGpio d = true)
    (hstep : ∀ e : BioCoreEnv, stepCore cid c sh e = (c', sh, .stepped))
    (hma : bioCoreMemAccess cid c sh = ma)
    (hm' : DsaSymMatches img minWrW maxWrW s' c' (sh.imems.get cid)) :
    DsaStepResult img minWrW maxWrW cid s' .pure
      { pc := c.pc, memAccess := ma, status := some .stepped } c sh := fun clk =>
  ⟨c', sh,
    coreObsExec_of_step clk hnt hstep (noGpioAccess_of_decNoGpio hnt hnp hdec hng)
      (sharedCommStateEq_refl sh) rfl (fun _ _ => rfl) hma,
    hm', fun _ _ _ => rfl, fun _ _ => rfl, rfl, rfl⟩

theorem reg_beq_x0_false' {r : Reg} (h : r ≠ .x0) : (r == .x0) = false := by
  cases r <;> first | exact absurd rfl h | rfl

theorem execBioDatapathOp_cmv' (cid : CoreId) (sh : BioSharedState)
    (rf : RegFile 32) (pc32 : BitVec 32) (rd rs : Reg) (sz : Nat) (hrd0 : rd ≠ .x0) :
    execBioDatapathOp cid sh rf pc32 (.ADD rd .x0 rs) sz (some rd) =
      some ((pc32 + BitVec.ofNat 32 sz) &&& ~~~1#32, some (rf.get rs), sh) := by
  unfold execBioDatapathOp
  dsimp only [Operation.interp, evalBioEffects, Config.bits, Xlen.bits, MachineData.setReg,
    RegFile.get_x0, isFenceOp]
  simp only [Bool.false_eq_true, ↓reduceIte, Option.map]
  rw [RegFile.get_set_same _ hrd0, BitVec.zero_add]
  have hpc : (Int64.ofBitVec ((pc32 + BitVec.ofNat 32 sz &&& ~~~1#32).zeroExtend
      64)).toBitVec.setWidth 32 &&& ~~~1#32 = (pc32 + BitVec.ofNat 32 sz) &&& ~~~1#32 := by
    wnf_omega
  rw [hpc]

theorem stepCoreCleanOp_cmv_status {cid : CoreId} {c : BioCoreState}
    {sh : BioSharedState} {e : BioCoreEnv} {rd rs : Reg} {sz : Nat}
    (hrd0 : rd ≠ .x0) (hrb : checkArchReadBlock c sh (.ADD rd .x0 rs) = none)
    (hcw : checkWriteBlock (popMaskedFifos sh (archFifoRdMask (.ADD rd .x0 rs))) e rd = none) :
    (stepCoreCleanOp cid c sh e (.ADD rd .x0 rs) sz).2.2 = .stepped := by
  have hb0 := reg_beq_x0_false' hrd0
  unfold stepCoreCleanOp
  rw [hrb]
  dsimp only [opArchRd, bioDestReg]
  rw [hb0]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [execBioDatapathOp_cmv' _ _ _ _ _ _ _ hrd0]
  dsimp only [Option.map]
  rw [hcw]

theorem stepCore_cmv_fifoPop_ok {cid : CoreId} {c : BioCoreState} {sh : BioSharedState}
    {d : DecodedBioInstr} {fid : FifoId} {rd : Reg} {v : BitVec 32} {rest : List (BitVec 32)}
    (e : BioCoreEnv) (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hdec : bioDecode (bioFetchHalf cid sh (c.pc &&& ~~~1#32))
      (bioFetchWord32 cid sh (c.pc &&& ~~~1#32)) = some d)
    (hwf : bioWellFormedInstr d = true)
    (hop : d.instr.op = .ADD rd .x0 (fifoReg fid))
    (hrd0 : rd ≠ .x0) (hrd16 : rd.toNat < 16)
    (hent : (sh.fifos.get fid).entries = v :: rest) :
    let nextPc := ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32
    stepCore cid c sh e =
      ({ c with pc := nextPc, regs := c.regs.set rd v },
       { sh with fifos := sh.fifos.set fid (sh.fifos.get fid).pop.2 }, .stepped) := by
  have hr : (sh.fifos.get fid).readable = true := by simp [BioFifo.readable, hent]
  have hp : (sh.fifos.get fid).peek = v := by
    cases hf : sh.fifos.get fid with
    | mk es lr => simp_all [BioFifo.peek]
  have ⟨hb0, hcw, hdw⟩ := pure_rd_lt16_ne0 hrd0 hrd16
  rw [stepCore_eq_clean_of_wellFormed cid c sh e hnt hnp hdec hwf, hop]
  have hpop :
      checkArchReadBlock c sh (.ADD rd .x0 (fifoReg fid)) = none ∧
      popMaskedFifos sh (archFifoRdMask (.ADD rd .x0 (fifoReg fid))) =
        { sh with fifos := sh.fifos.set fid (sh.fifos.get fid).pop.2 } ∧
      (archEvalRegs cid c sh e (.ADD rd .x0 (fifoReg fid))).get (fifoReg fid) = v := by
    rcases coreId_cases4 fid with rfl | rfl | rfl | rfl <;>
      refine ⟨by
          unfold checkArchReadBlock archFifoRdMask archEventRd opSrcRegs fifoReg fifoMaskOfReg
          dsimp only
          simp [firstEmptyFifo, hr]
          intro h
          rcases h with h | h <;> exact absurd h (by decide),
        by
          cases sh with
          | mk fs _ _ _ _ _ _ _ =>
            cases fs
            simp [popMaskedFifos, archFifoRdMask, opSrcRegs, fifoReg, fifoMaskOfReg,
              Vec4.get, Vec4.set],
        by
          unfold archEvalRegs opSrcRegs fifoReg
          dsimp only
          rw [ite_eq_right (by decide : ¬ (Reg.x0).toNat ≥ 16), ite_eq_left (by decide),
            RegFile.get_set_same _ (by decide)]
          exact hp⟩
  unfold stepCoreCleanOp
  rw [hpop.1, hpop.2.1]
  dsimp only [opArchRd, bioDestReg]
  rw [hb0]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [execBioDatapathOp_cmv' _ _ _ _ _ _ _ hrd0]
  dsimp only [Option.map]
  rw [hpop.2.2, hcw, hdw]

theorem stepCore_cmv_fifoPush_ok {cid : CoreId} {c : BioCoreState} {sh : BioSharedState}
    {d : DecodedBioInstr} {fid : FifoId} {rs : Reg} (e : BioCoreEnv)
    (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hdec : bioDecode (bioFetchHalf cid sh (c.pc &&& ~~~1#32))
      (bioFetchWord32 cid sh (c.pc &&& ~~~1#32)) = some d)
    (hwf : bioWellFormedInstr d = true)
    (hop : d.instr.op = .ADD (fifoReg fid) .x0 rs)
    (hrs : rs.toNat < 16) (hw : (sh.fifos.get fid).writable = true) :
    let nextPc := ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32
    stepCore cid c sh e =
      ({ c with pc := nextPc },
       { sh with fifos := sh.fifos.set fid ((sh.fifos.get fid).push (c.regs.get rs)) },
       .stepped) := by
  have ⟨hfm, hne30, hge⟩ := pure_src_lt16 hrs
  have ham : archFifoRdMask (.ADD (fifoReg fid) .x0 rs) = 0#4 := by
    unfold archFifoRdMask opSrcRegs
    dsimp only
    rw [hfm]
    rfl
  have hev : archEventRd (.ADD (fifoReg fid) .x0 rs) = false := by
    unfold archEventRd opSrcRegs
    dsimp only
    rw [hne30]
    rfl
  have haev : archEvalRegs cid c sh e (.ADD (fifoReg fid) .x0 rs) = c.regs.toRegFile := by
    unfold archEvalRegs opSrcRegs
    dsimp only
    simp [hge]
  have hfp : fifoReg fid ≠ .x0 ∧ (fifoReg fid == .x0) = false ∧
      checkWriteBlock sh e (fifoReg fid) = none ∧
      applyDeviceWrite c sh (fifoReg fid) (c.regs.get rs) =
        (c, { sh with fifos := sh.fifos.set fid ((sh.fifos.get fid).push (c.regs.get rs)) }) := by
    rcases coreId_cases4 fid with rfl | rfl | rfl | rfl <;>
      exact ⟨by decide, rfl, by simp [checkWriteBlock, fifoReg, hw], rfl⟩
  rw [stepCore_eq_clean_of_wellFormed cid c sh e hnt hnp hdec hwf, hop]
  unfold stepCoreCleanOp
  rw [show checkArchReadBlock c sh (.ADD (fifoReg fid) .x0 rs) = none by
      unfold checkArchReadBlock
      rw [ham, hev]
      rfl,
    ham, show popMaskedFifos sh 0#4 = sh by
      cases sh
      rfl, haev]
  dsimp only [opArchRd, bioDestReg]
  rw [hfp.2.1]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [execBioDatapathOp_cmv' _ _ _ _ _ _ _ hfp.1]
  dsimp only [Option.map]
  rw [BioRegs.toRegFile_get_lt16 _ hrs, hfp.2.2.1]
  dsimp only
  rw [hfp.2.2.2]

theorem stepCore_cmv_clkRead_ok {cid : CoreId} {c : BioCoreState} {sh : BioSharedState}
    {d : DecodedBioInstr} {rd : Reg} (e : BioCoreEnv)
    (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hdec : bioDecode (bioFetchHalf cid sh (c.pc &&& ~~~1#32))
      (bioFetchWord32 cid sh (c.pc &&& ~~~1#32)) = some d)
    (hwf : bioWellFormedInstr d = true)
    (hop : d.instr.op = .ADD rd .x0 .x31) (hrd0 : rd ≠ .x0) (hrd16 : rd.toNat < 16) :
    let nextPc := ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32
    stepCore cid c sh e =
      ({ c with pc := nextPc, regs := c.regs.set rd ((BitVec.ofNat 2 cid.val) ++ e.clkCount) },
       sh, .stepped) := by
  have ⟨hb0, hcw, hdw⟩ := pure_rd_lt16_ne0 hrd0 hrd16
  rw [stepCore_eq_clean_of_wellFormed cid c sh e hnt hnp hdec hwf, hop]
  unfold stepCoreCleanOp
  have ham : archFifoRdMask (.ADD rd .x0 .x31) = 0#4 := rfl
  have hrb : checkArchReadBlock c sh (.ADD rd .x0 .x31) = none := by
    unfold checkArchReadBlock
    rw [ham]
    rfl
  rw [hrb, ham, show popMaskedFifos sh 0#4 = sh by
    cases sh
    rfl]
  dsimp only [opArchRd, bioDestReg]
  rw [hb0]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [execBioDatapathOp_cmv' _ _ _ _ _ _ _ hrd0]
  dsimp only [Option.map]
  have hget : (archEvalRegs cid c sh e (.ADD rd .x0 .x31)).get .x31 =
      (BitVec.ofNat 2 cid.val) ++ e.clkCount := by
    unfold archEvalRegs opSrcRegs
    dsimp only
    rw [ite_eq_right (by decide : ¬ (Reg.x0).toNat ≥ 16), ite_eq_left (by decide),
      RegFile.get_set_same _ (by decide)]
    rfl
  rw [hget, hcw, hdw]

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlDsa4Bio
