/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.XyzzEcdsa1Bio.Common
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit.SeqCore
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit.RtlCycleSoundness
import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa.Theorems

/-!
# Pure `BioIsa.stepCore` Execution & Hardware-Lift Core (`P256.XyzzEcdsa1Bio.StepKitBase`)

Self-contained zero-Kraken-overhead execution foundation directly over `BioIsa.stepCore` for
`p256_1core_xyzz_ecdsa`:
1. **`SReg`, `XyzzFastOp`, `XyzzFastState`, `execXyzzOp`, `fastOpReady`, `fastOpObs`**:
   flat functional state and compact 31-op RV32IMC + Zmmul + `{x16..x19, x26, x27, x31}` AST
   covering every non-trap instruction in `p256_1core_xyzz_ecdsa` (including `add rd, rs1, x16`).
2. **`XyzzStepExec`**: unified multi-step `BioIsa.stepCore` execution relation recording exact
   PC trace `pcs`, classified memory/status observation trace `obs : List XyzzObsStepClass`,
   BIO IO events `ops`, `StepPrecondStream`, `ExactCycleStepPrecond`, `ImgMatchesStep`, and
   `XyzzNonFifoFrame`.
3. **Direct lifts from `XyzzStepExec`:**
   - `XyzzStepExec.toCoreIoExec` (`KrakenKit.CoreIoExec 0`),
   - `XyzzStepExec.toObsClassTrace` (`OnlineS.bioCoreObsTrace` projected via `toXyzzClass`),
   - `XyzzStepExec.toExactCycleTrace` (`RtlCycleSoundness.ExactCycleTrace`),
   - `XyzzStepExec.stepPrecond_at` (`CoreRefines.StepPrecondStream`).
4. **`XyzzRun`**: pure `XyzzFastState`-level compositional execution judgment (`refl`, `trans`,
   `loop_nat`) and fast state-accessor / framing lemmas.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.XyzzEcdsa1Bio

open Kraken.RISCV
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRv32
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.CoreRefines
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.OnlineS

@[expose] public section

/-! ## 1. `SReg`, `XyzzFastOp`, `XyzzFastState`, & `execXyzzOp` -/

/-- Architectural register set used by pure compute + scratch ops (`x0..x15, x26, x27`). -/
inductive SReg where
  | x0 | x1 | x2 | x3 | x4 | x5 | x6 | x7
  | x8 | x9 | x10 | x11 | x12 | x13 | x14 | x15
  | x26 | x27
  deriving Repr, BEq, DecidableEq

instance : LawfulBEq SReg where
  eq_of_beq {a b} h := by
    cases a <;> cases b <;> first | rfl | exact False.elim (Bool.false_ne_true h)
  rfl {a} := by
    cases a <;> rfl

noncomputable def SReg.toReg : SReg → Reg
  | .x0 => .x0 | .x1 => .x1 | .x2 => .x2 | .x3 => .x3
  | .x4 => .x4 | .x5 => .x5 | .x6 => .x6 | .x7 => .x7
  | .x8 => .x8 | .x9 => .x9 | .x10 => .x10 | .x11 => .x11
  | .x12 => .x12 | .x13 => .x13 | .x14 => .x14 | .x15 => .x15
  | .x26 => .x26 | .x27 => .x27

noncomputable def SReg.ofReg? : Reg → Option SReg
  | .x0 => some .x0 | .x1 => some .x1 | .x2 => some .x2 | .x3 => some .x3
  | .x4 => some .x4 | .x5 => some .x5 | .x6 => some .x6 | .x7 => some .x7
  | .x8 => some .x8 | .x9 => some .x9 | .x10 => some .x10 | .x11 => some .x11
  | .x12 => some .x12 | .x13 => some .x13 | .x14 => some .x14 | .x15 => some .x15
  | .x26 => some .x26 | .x27 => some .x27
  | _ => none

noncomputable def xyzzRegToFifo? : Reg → Option FifoId
  | .x16 => some ⟨0, by decide⟩
  | .x17 => some ⟨1, by decide⟩
  | .x18 => some ⟨2, by decide⟩
  | .x19 => some ⟨3, by decide⟩
  | _ => none

/-- Compact 31-op AST covering every non-trap instruction in `p256_1core_xyzz_ecdsa`. -/
inductive XyzzFastOp where
  | add    (rd rs1 rs2 : SReg)
  | sub    (rd rs1 rs2 : SReg)
  | and_   (rd rs1 rs2 : SReg)
  | or_    (rd rs1 rs2 : SReg)
  | xor_   (rd rs1 rs2 : SReg)
  | sltu   (rd rs1 rs2 : SReg)
  | srl    (rd rs1 rs2 : SReg)
  | mul    (rd rs1 rs2 : SReg)
  | mulh   (rd rs1 rs2 : SReg)
  | mulhsu (rd rs1 rs2 : SReg)
  | mulhu  (rd rs1 rs2 : SReg)
  | addi   (rd rs1 : SReg) (imm : BitVec 32)
  | andi   (rd rs1 : SReg) (imm : BitVec 32)
  | xori   (rd rs1 : SReg) (imm : BitVec 32)
  | sltiu  (rd rs1 : SReg) (imm : BitVec 32)
  | slli   (rd rs1 : SReg) (sh : Nat)
  | srli   (rd rs1 : SReg) (sh : Nat)
  | srai   (rd rs1 : SReg) (sh : Nat)
  | lui    (rd : SReg) (imm : BitVec 32)
  | lw     (rd rs1 : SReg) (off : BitVec 32)
  | sw     (rs2 rs1 : SReg) (off : BitVec 32)
  | jal    (rd : SReg) (off : BitVec 32)
  | jalr   (rd rs1 : SReg) (off : BitVec 32)
  | beq    (rs1 rs2 : SReg) (off : BitVec 32)
  | bne    (rs1 rs2 : SReg) (off : BitVec 32)
  | blt    (rs1 rs2 : SReg) (off : BitVec 32)
  | bge    (rs1 rs2 : SReg) (off : BitVec 32)
  | fifoPop    (rd : SReg) (fid : FifoId)
  | fifoPush   (fid : FifoId) (rs : SReg)
  | addFifoPop (rd rs1 : SReg) (fid : FifoId)
  | readClk    (rd : SReg)
  deriving Repr, BEq, DecidableEq

/-- Translate a decoded `Kraken.RISCV.Operation` into `XyzzFastOp`. -/
noncomputable def opToXyzzFastOp : Operation → Option XyzzFastOp
  | .ADD rd r1 r2 =>
    match SReg.ofReg? rd, SReg.ofReg? r1, SReg.ofReg? r2 with
    | some d, some s1, some s2 => some (.add d s1 s2)
    | some d, some .x0, none =>
      if r2 == .x31 then some (.readClk d)
      else (xyzzRegToFifo? r2).map fun fid => .fifoPop d fid
    | some d, some s1, none =>
      (xyzzRegToFifo? r2).map fun fid => .addFifoPop d s1 fid
    | none, some .x0, some s2 =>
      (xyzzRegToFifo? rd).map fun fid => .fifoPush fid s2
    | _, _, _ => none
  | .SUB rd r1 r2 => do return .sub (← SReg.ofReg? rd) (← SReg.ofReg? r1) (← SReg.ofReg? r2)
  | .AND rd r1 r2 => do return .and_ (← SReg.ofReg? rd) (← SReg.ofReg? r1) (← SReg.ofReg? r2)
  | .OR  rd r1 r2 => do return .or_ (← SReg.ofReg? rd) (← SReg.ofReg? r1) (← SReg.ofReg? r2)
  | .XOR rd r1 r2 => do return .xor_ (← SReg.ofReg? rd) (← SReg.ofReg? r1) (← SReg.ofReg? r2)
  | .SLTU rd r1 r2 => do return .sltu (← SReg.ofReg? rd) (← SReg.ofReg? r1) (← SReg.ofReg? r2)
  | .SRL rd r1 r2 => do return .srl (← SReg.ofReg? rd) (← SReg.ofReg? r1) (← SReg.ofReg? r2)
  | .MUL rd r1 r2 => do return .mul (← SReg.ofReg? rd) (← SReg.ofReg? r1) (← SReg.ofReg? r2)
  | .MULH rd r1 r2 => do return .mulh (← SReg.ofReg? rd) (← SReg.ofReg? r1) (← SReg.ofReg? r2)
  | .MULHSU rd r1 r2 => do return .mulhsu (← SReg.ofReg? rd) (← SReg.ofReg? r1) (← SReg.ofReg? r2)
  | .MULHU rd r1 r2 => do return .mulhu (← SReg.ofReg? rd) (← SReg.ofReg? r1) (← SReg.ofReg? r2)
  | .ADDI rd r1 (.int64 i) =>
    if i == 0 then
      match SReg.ofReg? rd, SReg.ofReg? r1 with
      | some d, some s => some (.addi d s 0#32)
      | some d, none =>
        if r1 == .x31 then some (.readClk d)
        else (xyzzRegToFifo? r1).map fun fid => .fifoPop d fid
      | none, some s => (xyzzRegToFifo? rd).map fun fid => .fifoPush fid s
      | none, none => none
    else do
      return .addi (← SReg.ofReg? rd) (← SReg.ofReg? r1) (i.toBitVec.setWidth 32)
  | .ANDI rd r1 (.int64 i) => do
      return .andi (← SReg.ofReg? rd) (← SReg.ofReg? r1) (i.toBitVec.setWidth 32)
  | .XORI rd r1 (.int64 i) => do
      return .xori (← SReg.ofReg? rd) (← SReg.ofReg? r1) (i.toBitVec.setWidth 32)
  | .SLTIU rd r1 (.int64 i) => do
      return .sltiu (← SReg.ofReg? rd) (← SReg.ofReg? r1) (i.toBitVec.setWidth 32)
  | .SLLI rd r1 sh =>
      if sh < 32 then do return .slli (← SReg.ofReg? rd) (← SReg.ofReg? r1) sh else none
  | .SRLI rd r1 sh =>
      if sh < 32 then do return .srli (← SReg.ofReg? rd) (← SReg.ofReg? r1) sh else none
  | .SRAI rd r1 sh =>
      if sh < 32 then do return .srai (← SReg.ofReg? rd) (← SReg.ofReg? r1) sh else none
  | .LUI rd (.int64 i) => do
      return .lui (← SReg.ofReg? rd) (i.toBitVec.setWidth 32)
  | .LW rd ⟨r1, .int64 i⟩ => do
      return .lw (← SReg.ofReg? rd) (← SReg.ofReg? r1) (i.toBitVec.setWidth 32)
  | .SW r2 ⟨r1, .int64 i⟩ => do
      return .sw (← SReg.ofReg? r2) (← SReg.ofReg? r1) (i.toBitVec.setWidth 32)
  | .JAL rd (.int64 i) => do
      return .jal (← SReg.ofReg? rd) (i.toBitVec.setWidth 32)
  | .JALR rd r1 (.int64 i) => do
      return .jalr (← SReg.ofReg? rd) (← SReg.ofReg? r1) (i.toBitVec.setWidth 32)
  | .BEQ r1 r2 (.int64 i) => do
      return .beq (← SReg.ofReg? r1) (← SReg.ofReg? r2) (i.toBitVec.setWidth 32)
  | .BNE r1 r2 (.int64 i) => do
      return .bne (← SReg.ofReg? r1) (← SReg.ofReg? r2) (i.toBitVec.setWidth 32)
  | .BLT r1 r2 (.int64 i) => do
      return .blt (← SReg.ofReg? r1) (← SReg.ofReg? r2) (i.toBitVec.setWidth 32)
  | .BGE r1 r2 (.int64 i) => do
      return .bge (← SReg.ofReg? r1) (← SReg.ofReg? r2) (i.toBitVec.setWidth 32)
  | _ => none

/-- Pure flat execution state for Core 0 symbolic evaluation. -/
structure XyzzFastState where
  pc   : BitVec 32
  regs : BioRegs
  x26  : BitVec 32
  x27  : BitVec 32
  mem  : BitVec 10 → BitVec 32
  f0   : BioFifo
  f1   : BioFifo
  f2   : BioFifo
  f3   : BioFifo

noncomputable def XyzzFastState.getR (fs : XyzzFastState) : SReg → BitVec 32
  | .x26 => fs.x26
  | .x27 => fs.x27
  | r => fs.regs.get r.toReg

noncomputable def XyzzFastState.setR (fs : XyzzFastState) (r : SReg) (v : BitVec 32) :
    XyzzFastState :=
  match r with
  | .x0 => fs
  | .x26 => { fs with x26 := v }
  | .x27 => { fs with x27 := v }
  | _ => { fs with regs := fs.regs.set r.toReg v }

noncomputable def XyzzFastState.getFifo (fs : XyzzFastState) (fid : FifoId) : BioFifo :=
  match fid.val with
  | 0 => fs.f0
  | 1 => fs.f1
  | 2 => fs.f2
  | _ => fs.f3

noncomputable def XyzzFastState.setFifo (fs : XyzzFastState) (fid : FifoId) (f : BioFifo) :
    XyzzFastState :=
  match fid.val with
  | 0 => { fs with f0 := f }
  | 1 => { fs with f1 := f }
  | 2 => { fs with f2 := f }
  | _ => { fs with f3 := f }

noncomputable def XyzzFastState.writeMem (fs : XyzzFastState) (widx : BitVec 10)
    (v : BitVec 32) : XyzzFastState :=
  { fs with mem := fun a => if a == widx then v else fs.mem a }

/-- Execute one `XyzzFastOp` on `XyzzFastState` (Core 0, matching `BioIsa.stepCore`). -/
noncomputable def execXyzzOp (clk : BitVec 30) (op : XyzzFastOp) (sz : Nat)
    (fs : XyzzFastState) : XyzzFastState :=
  let nextPc := (fs.pc + BitVec.ofNat 32 sz) &&& ~~~1#32
  let setPC (s : XyzzFastState) (p : BitVec 32) := { s with pc := p }
  match op with
  | .add rd r1 r2 => setPC (fs.setR rd (fs.getR r1 + fs.getR r2)) nextPc
  | .sub rd r1 r2 => setPC (fs.setR rd (fs.getR r1 - fs.getR r2)) nextPc
  | .and_ rd r1 r2 => setPC (fs.setR rd (fs.getR r1 &&& fs.getR r2)) nextPc
  | .or_ rd r1 r2 => setPC (fs.setR rd (fs.getR r1 ||| fs.getR r2)) nextPc
  | .xor_ rd r1 r2 => setPC (fs.setR rd (fs.getR r1 ^^^ fs.getR r2)) nextPc
  | .sltu rd r1 r2 =>
      setPC (fs.setR rd (if fs.getR r1 < fs.getR r2 then 1#32 else 0#32)) nextPc
  | .srl rd r1 r2 =>
      setPC (fs.setR rd (fs.getR r1 >>> ((fs.getR r2).toNat % 32))) nextPc
  | .mul rd r1 r2 => setPC (fs.setR rd (fs.getR r1 * fs.getR r2)) nextPc
  | .mulh rd r1 r2 => setPC (fs.setR rd (rvMulh (fs.getR r1) (fs.getR r2))) nextPc
  | .mulhsu rd r1 r2 => setPC (fs.setR rd (rvMulhsu (fs.getR r1) (fs.getR r2))) nextPc
  | .mulhu rd r1 r2 => setPC (fs.setR rd (rvMulhu (fs.getR r1) (fs.getR r2))) nextPc
  | .addi rd r1 imm => setPC (fs.setR rd (fs.getR r1 + imm)) nextPc
  | .andi rd r1 imm => setPC (fs.setR rd (fs.getR r1 &&& imm)) nextPc
  | .xori rd r1 imm => setPC (fs.setR rd (fs.getR r1 ^^^ imm)) nextPc
  | .sltiu rd r1 imm =>
      setPC (fs.setR rd (if fs.getR r1 < imm then 1#32 else 0#32)) nextPc
  | .slli rd r1 sh => setPC (fs.setR rd (fs.getR r1 <<< sh)) nextPc
  | .srli rd r1 sh => setPC (fs.setR rd (fs.getR r1 >>> sh)) nextPc
  | .srai rd r1 sh => setPC (fs.setR rd (BitVec.sshiftRight (fs.getR r1) sh)) nextPc
  | .lui rd imm => setPC (fs.setR rd (imm <<< 12)) nextPc
  | .lw rd r1 off =>
      let addr := fs.getR r1 + off
      setPC (fs.setR rd (fs.mem (addr.extractLsb' 2 10))) nextPc
  | .sw r2 r1 off =>
      let addr := fs.getR r1 + off
      setPC (fs.writeMem (addr.extractLsb' 2 10) (fs.getR r2)) nextPc
  | .jal rd off =>
      setPC (fs.setR rd nextPc) ((fs.pc + off) &&& ~~~1#32)
  | .jalr rd r1 off =>
      let tgt := (fs.getR r1 + off) &&& ~~~1#32
      setPC (fs.setR rd nextPc) tgt
  | .beq r1 r2 off =>
      let tgt := if fs.getR r1 == fs.getR r2 then (fs.pc + off) &&& ~~~1#32 else nextPc
      setPC fs tgt
  | .bne r1 r2 off =>
      let tgt := if fs.getR r1 != fs.getR r2 then (fs.pc + off) &&& ~~~1#32 else nextPc
      setPC fs tgt
  | .blt r1 r2 off =>
      let tgt := if (fs.getR r1).slt (fs.getR r2) then (fs.pc + off) &&& ~~~1#32 else nextPc
      setPC fs tgt
  | .bge r1 r2 off =>
      let tgt := if !(fs.getR r1).slt (fs.getR r2) then (fs.pc + off) &&& ~~~1#32 else nextPc
      setPC fs tgt
  | .fifoPop rd fid =>
      let (v, f') := (fs.getFifo fid).pop
      setPC ((fs.setFifo fid f').setR rd v) nextPc
  | .fifoPush fid rs =>
      let f' := (fs.getFifo fid).push (fs.getR rs)
      setPC (fs.setFifo fid f') nextPc
  | .addFifoPop rd r1 fid =>
      let (v, f') := (fs.getFifo fid).pop
      setPC ((fs.setFifo fid f').setR rd (fs.getR r1 + v)) nextPc
  | .readClk rd =>
      setPC (fs.setR rd ((0#2 : BitVec 2) ++ clk)) nextPc

/-- Classified side-channel observation emitted by one `XyzzFastOp` step. -/
noncomputable def fastOpObs (pc : BitVec 32) (op : XyzzFastOp) (fs : XyzzFastState) :
    XyzzObsStepClass :=
  match op with
  | .lw _ r1 off =>
      { pc := pc
        memClass := classifyXyzzMemAccess (some (false, fs.getR r1 + off, 4))
        status := some .stepped }
  | .sw _ r1 off =>
      { pc := pc
        memClass := .exact true (fs.getR r1 + off) 4
        status := some .stepped }
  | _ => { pc := pc, memClass := .none, status := some .stepped }

/-- BIO IO event list emitted by one `XyzzFastOp` step. -/
noncomputable def fastOpIoOps (clk : BitVec 30) (op : XyzzFastOp) (fs : XyzzFastState) :
    List BioIoOp :=
  match op with
  | .fifoPop _ fid => [.fifoPop fid (fs.getFifo fid).pop.1]
  | .fifoPush fid rs => [.fifoPush fid (fs.getR rs)]
  | .addFifoPop _ _ fid => [.fifoPop fid (fs.getFifo fid).pop.1]
  | .readClk _ => [.clkRead ((0#2 : BitVec 2) ++ clk)]
  | _ => []

/-- Runtime readiness side-condition for `XyzzFastOp`:
aligned local SRAM reads, aligned stack writes (`[0x0edc, 0x1000)`), FIFO ready,
and `jalr` target in `.text` (`even < 2668`). -/
def fastOpReady (op : XyzzFastOp) (fs : XyzzFastState) : Prop :=
  match op with
  | .lw _ r1 off =>
      let a := fs.getR r1 + off
      a.toNat < 0x1000 ∧ a.extractLsb' 0 2 = 0#2
  | .sw _ r1 off =>
      let a := fs.getR r1 + off
      0x0edc ≤ a.toNat ∧ a.toNat < 0x1000 ∧ a.extractLsb' 0 2 = 0#2
  | .jalr _ r1 off =>
      let tgt := (fs.getR r1 + off) &&& ~~~1#32
      tgt.toNat < 2668
  | .fifoPop _ fid => (fs.getFifo fid).readable = true
  | .fifoPush fid _ => (fs.getFifo fid).writable = true
  | .addFifoPop _ _ fid => (fs.getFifo fid).readable = true
  | _ => True

/-- Architectural coupling between Core 0 `(BioCoreState, BioSharedState)` and `XyzzFastState`. -/
structure XyzzFastRel (c : BioCoreState) (sh : BioSharedState) (fs : XyzzFastState) : Prop where
  notTrapped : c.trapped = false
  noPending  : c.pendingWb = none
  pcEven     : fs.pc.getLsbD 0 = false
  pcEq       : c.pc = fs.pc
  regsEq     : c.regs = fs.regs
  x26Eq      : c.gpioMask = fs.x26
  x27Eq      : c.eventMask = fs.x27
  memEq      : ∀ a : BitVec 10, (sh.imems.get 0).readWord a = fs.mem a
  fifosEq    : sh.fifos = ⟨fs.f0, fs.f1, fs.f2, fs.f3⟩

/-! ## 2. Unified `XyzzStepExec` Judgment & Direct Hardware/CT Lifts -/

/-- `BioCryptoImage` view of `p256_1core_xyzz_ecdsa` with the first word of `.rodata`
(`const_P[0] = 0xffffffff` at `0x0a6c`) appended to `textHalfwords` so `ImgMatchesStep`
matches `bioFetchHalf 0 sh (0x0a6a + 2)` on `fe_mac_mod_n`'s final `c.jr ra` instruction. -/
noncomputable def xyzzCycleImg : BioCryptoImage :=
  { p256_1core_xyzz_ecdsa with
    textRegions := p256_1core_xyzz_ecdsa.textRegions ++ [.inlinePool [0xffffffff#32]] }

/-- Unified multi-step `BioIsa.stepCore` execution relation on Core 0 carrying:
exact PC trace `pcs`, classified CT observation trace `obs`, `BioIoOp` log `ops`,
`StepPrecondStream`, `NoQuantumAccess`, `BioCoreGpioIrrel`, `ExactCycleStepPrecond`,
`ImgMatchesStep`, and `XyzzNonFifoFrame`. -/
inductive XyzzStepExec :
    List (BitVec 32) → List XyzzObsStepClass → List BioIoOp →
    BioCoreState → BioSharedState → List (BitVec 30) →
    BioCoreState → BioSharedState → Prop where
  | nil (c : BioCoreState) (sh : BioSharedState) :
      XyzzStepExec [] [] [] c sh [] c sh
  | step {pc : BitVec 32} {pcs : List (BitVec 32)}
      {ob : XyzzObsStepClass} {obs : List XyzzObsStepClass}
      {op1 : List BioIoOp} {ops : List BioIoOp}
      {c c₁ c₂ : BioCoreState} {sh sh₁ sh₂ : BioSharedState}
      {clk : BitVec 30} {clks : List (BitVec 30)} :
      c.pc = pc →
      c.pc.getLsbD 0 = false →
      c.trapped = false →
      (∀ e : BioCoreEnv, StepPrecondStream 0 c sh e) →
      NoQuantumAccess 0 c sh →
      BioCoreGpioIrrel 0 c sh →
      ExactCycleStepPrecond 0 c sh { quantum := false, clkCount := clk } →
      ImgMatchesStep 0 xyzzCycleImg sh pc c₁.pc →
      stepCore 0 c sh { quantum := false, clkCount := clk } = (c₁, sh₁, .stepped) →
      BioObsStep.toXyzzClass (bioCoreStepObs 0 c sh { quantum := false, clkCount := clk }) = ob →
      SharedCommStateEq sh₁ (applyBioIoOps sh op1) →
      sh₁.gpio = sh.gpio →
      (∀ o : CoreId, o ≠ 0 → sh₁.imems.get o = sh.imems.get o) →
      XyzzStepExec pcs obs ops c₁ sh₁ clks c₂ sh₂ →
      XyzzStepExec (pc :: pcs) (ob :: obs) (op1 ++ ops) c sh (clk :: clks) c₂ sh₂

theorem XyzzStepExec.trans {pcs₁ pcs₂ obs₁ obs₂ ops₁ ops₂ clks₁ clks₂ c₀ sh₀ c₁ sh₁ c₂ sh₂}
    (h1 : XyzzStepExec pcs₁ obs₁ ops₁ c₀ sh₀ clks₁ c₁ sh₁)
    (h2 : XyzzStepExec pcs₂ obs₂ ops₂ c₁ sh₁ clks₂ c₂ sh₂) :
    XyzzStepExec (pcs₁ ++ pcs₂) (obs₁ ++ obs₂) (ops₁ ++ ops₂) c₀ sh₀ (clks₁ ++ clks₂) c₂ sh₂ := by
  induction h1 with
  | nil => exact h2
  | step hpc hev hnt hpre hnq hgp hcyc himg hst hob hcm hgpio hoim _ ih =>
    rw [List.append_assoc]
    exact .step hpc hev hnt hpre hnq hgp hcyc himg hst hob hcm hgpio hoim (ih h2)

theorem XyzzStepExec.len_eq {pcs obs ops c₀ sh₀ clks c₁ sh₁}
    (h : XyzzStepExec pcs obs ops c₀ sh₀ clks c₁ sh₁) :
    pcs.length = clks.length ∧ obs.length = clks.length := by
  induction h with
  | nil => exact ⟨rfl, rfl⟩
  | step _ _ _ _ _ _ _ _ _ _ _ _ _ _ ih => exact ⟨congrArg Nat.succ ih.1, congrArg Nat.succ ih.2⟩

theorem XyzzStepExec.toCoreIoExec {pcs obs ops c₀ sh₀ clks c₁ sh₁}
    (h : XyzzStepExec pcs obs ops c₀ sh₀ clks c₁ sh₁) :
    CoreIoExec 0 c₀ sh₀ clks c₁ sh₁ ops pcs := by
  induction h with
  | nil c sh => exact CoreIoExec.refl 0 c sh
  | @step pc pcs ob obs op1 ops c c₁ c₂ sh sh₁ sh₂ clk clks
      hpc _ hnt _ hnq hgp _ _ hst _ hcm hgpio hoim _ ih =>
    have h1 : CoreIoExec 0 c sh [clk] c₁ sh₁ op1 [pc] :=
      hpc ▸ CoreIoExec.single (by rw [hst]; exact ⟨rfl, rfl⟩) hnt hnq hgp hcm hgpio hoim
    simpa only [List.singleton_append] using h1.trans ih

theorem XyzzStepExec.toObsClassTrace {pcs obs ops c₀ sh₀ clks c₁ sh₁}
    (h : XyzzStepExec pcs obs ops c₀ sh₀ clks c₁ sh₁) :
    (bioCoreObsTrace 0 c₀ sh₀ (nonQuantumEnvs clks)).map BioObsStep.toXyzzClass = obs := by
  induction h with
  | nil => rfl
  | step _ _ _ _ _ _ _ _ hst hob _ _ _ _ ih =>
    simp only [nonQuantumEnvs, List.map_cons, bioCoreObsTrace]
    rw [hst]
    dsimp only [bioCoreStepObs] at hob
    rw [hst] at hob
    dsimp only at hob ⊢
    change _ :: (bioCoreObsTrace 0 _ _ (nonQuantumEnvs _)).map BioObsStep.toXyzzClass = _
    rw [hob, ih]

theorem XyzzStepExec.stepPrecond_at {pcs obs ops c₀ sh₀ clks c₁ sh₁}
    (h : XyzzStepExec pcs obs ops c₀ sh₀ clks c₁ sh₁) :
    ∀ k, k < clks.length → ∀ e : BioCoreEnv,
      let (ck, shk) := bioCoreSteps 0 c₀ sh₀ (nonQuantumEnvs (clks.take k))
      StepPrecondStream 0 ck shk e := by
  induction h with
  | nil => intro k hk; cases hk
  | step _ _ _ hpre _ _ _ _ hst _ _ _ _ _ ih =>
    intro k hk e
    cases k with
    | zero => exact hpre e
    | succ m =>
      simp only [List.take_succ_cons, nonQuantumEnvs, List.map_cons, bioCoreSteps]
      rw [hst]
      exact ih m (Nat.lt_of_succ_lt_succ hk) e

private theorem bv32_even_and_not1 {x : BitVec 32} (h : x.getLsbD 0 = false) :
    x &&& ~~~1#32 = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, hi, decide_true, Bool.true_and]
  cases i with
  | zero => simpa [BitVec.getLsbD] using h
  | succ j =>
    have hb : (1#32 : BitVec 32).getLsbD (j + 1) = false := by
      simp only [BitVec.getLsbD, BitVec.toNat_ofNat, Nat.testBit, Nat.shiftRight_eq_div_pow]
      have hpow : 1 < 2 ^ (j + 1) := by
        have : 2 ≤ 2 ^ (j + 1) := Nat.le_self_pow (Nat.succ_ne_zero j) 2
        omega
      rw [Nat.mod_eq_of_lt (by decide : 1 < 2 ^ 32), Nat.div_eq_of_lt hpow]
      rfl
    simp [hb]

private theorem xyzzStepExec_head_pc {pcs obs ops c₀ sh₀ clks c₁ sh₁}
    (h : XyzzStepExec pcs obs ops c₀ sh₀ clks c₁ sh₁) :
    match (generalizing := false) pcs with
    | [] => True
    | pc2 :: _ => c₀.pc = pc2 := by
  cases h with
  | nil => trivial
  | step hpc _ _ _ _ _ _ _ _ _ _ _ _ _ => exact hpc

/-- Lift any uniform-clock `XyzzStepExec` directly into `RtlCycleSoundness.ExactCycleTrace`. -/
theorem XyzzStepExec.toExactCycleTrace {pcs obs ops c₀ sh₀ clks c₁ sh₁}
    (h : XyzzStepExec pcs obs ops c₀ sh₀ clks c₁ sh₁)
    (clk0 : BitVec 30) (hclks : ∀ c ∈ clks, c = clk0) :
    ExactCycleTrace 0 xyzzCycleImg { quantum := false, clkCount := clk0 }
      pcs c₀ sh₀ c₁ sh₁ := by
  induction h with
  | nil c sh => exact .nil c sh
  | @step pc pcs ob obs op1 ops c c₁ c₂ sh sh₁ sh₂ clk clks
      hpc hev _ _ _ _ hcyc himg hst _ _ _ _ hrest ih =>
    have hclkEq : clk = clk0 := hclks clk (List.mem_cons_self ..)
    subst hclkEq
    have htail := ih fun c hc => hclks c (List.mem_cons_of_mem _ hc)
    have hmask : c.pc &&& ~~~1#32 = pc := by rw [bv32_even_and_not1 hev, hpc]
    exact .cons hmask hcyc hst himg (xyzzStepExec_head_pc hrest) htail

/-! ## 3. Pure `XyzzRun` Judgment on `XyzzFastState` & Frame Lemmas -/

/-- Pure `XyzzFastState`-level multi-step execution judgment abstracting `(BioCoreState,
BioSharedState, XyzzFastRel)` away from subroutine proofs. -/
def XyzzRun (pcs : List (BitVec 32)) (obs : List XyzzObsStepClass)
    (fs₀ : XyzzFastState) (clks : List (BitVec 30)) (fs₁ : XyzzFastState) : Prop :=
  ∀ (c₀ : BioCoreState) (sh₀ : BioSharedState),
    XyzzFastRel c₀ sh₀ fs₀ → XyzzImemLoaded (sh₀.imems.get 0) →
    ∃ c₁ sh₁ ops,
      XyzzStepExec pcs obs ops c₀ sh₀ clks c₁ sh₁ ∧
      XyzzFastRel c₁ sh₁ fs₁ ∧
      XyzzImemLoaded (sh₁.imems.get 0) ∧
      XyzzNonFifoFrame sh₀ sh₁

theorem XyzzRun.refl (fs : XyzzFastState) : XyzzRun [] [] fs [] fs :=
  fun c₀ sh₀ hrel him => ⟨c₀, sh₀, [], .nil c₀ sh₀, hrel, him, XyzzNonFifoFrame.refl sh₀⟩

theorem XyzzRun.trans {pcs₁ pcs₂ obs₁ obs₂ clks₁ clks₂ fs₀ fs₁ fs₂}
    (h1 : XyzzRun pcs₁ obs₁ fs₀ clks₁ fs₁) (h2 : XyzzRun pcs₂ obs₂ fs₁ clks₂ fs₂) :
    XyzzRun (pcs₁ ++ pcs₂) (obs₁ ++ obs₂) fs₀ (clks₁ ++ clks₂) fs₂ := by
  intro c₀ sh₀ hrel₀ him₀
  obtain ⟨c₁, sh₁, ops₁, hex₁, hrel₁, him₁, hfr₁⟩ := h1 c₀ sh₀ hrel₀ him₀
  obtain ⟨c₂, sh₂, ops₂, hex₂, hrel₂, him₂, hfr₂⟩ := h2 c₁ sh₁ hrel₁ him₁
  exact ⟨c₂, sh₂, ops₁ ++ ops₂, hex₁.trans hex₂, hrel₂, him₂, hfr₁.trans hfr₂⟩

/-- Nat-indexed loop induction for `XyzzRun` with fixed per-iteration clock slices. -/
theorem XyzzRun.loop_nat {n : Nat} {S : Nat → XyzzFastState}
    {stepPcs : Nat → List (BitVec 32)} {stepObs : Nat → List XyzzObsStepClass}
    {stepClks : Nat → List (BitVec 30)}
    (hstep : ∀ i < n, XyzzRun (stepPcs i) (stepObs i) (S i) (stepClks i) (S (i + 1))) :
    XyzzRun ((List.range n).flatMap stepPcs) ((List.range n).flatMap stepObs) (S 0)
      ((List.range n).flatMap stepClks) (S n) := by
  induction n with
  | zero => exact XyzzRun.refl (S 0)
  | succ m ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton,
      List.flatMap_append, List.flatMap_singleton, List.flatMap_append, List.flatMap_singleton]
    exact (ih fun i hi => hstep i (Nat.lt_succ_of_lt hi)).trans (hstep m (Nat.lt_succ_self m))

/-! ## 4. Fast Accessor & Framing Lemmas on `XyzzFastState` -/

abbrev FifosEq (s₁ s₂ : XyzzFastState) : Prop :=
  s₁.f0 = s₂.f0 ∧ s₁.f1 = s₂.f1 ∧ s₁.f2 = s₂.f2 ∧ s₁.f3 = s₂.f3

abbrev F123Eq (s₁ s₂ : XyzzFastState) : Prop :=
  s₁.f1 = s₂.f1 ∧ s₁.f2 = s₂.f2 ∧ s₁.f3 = s₂.f3

abbrev MemFrameOut (lo hi : Nat) (s₁ s₂ : XyzzFastState) : Prop :=
  ∀ a : BitVec 10, a.toNat < lo ∨ hi ≤ a.toNat → s₁.mem a = s₂.mem a

/-- Read `n` contiguous 32-bit words from `fs.mem` starting at word index `wIdx`. -/
noncomputable def fsReadWords (fs : XyzzFastState) (wIdx : Nat) : Nat → List (BitVec 32)
  | 0 => []
  | n + 1 => fs.mem (BitVec.ofNat 10 wIdx) :: fsReadWords fs (wIdx + 1) n

theorem fsReadWords_length (fs : XyzzFastState) (wIdx n : Nat) :
    (fsReadWords fs wIdx n).length = n := by
  induction n generalizing wIdx with
  | zero => rfl
  | succ k ih => simp [fsReadWords, ih]

theorem fsReadWords_getElem (fs : XyzzFastState) (wIdx n k : Nat) (hk : k < n) :
    (fsReadWords fs wIdx n)[k]'(by rw [fsReadWords_length]; exact hk) =
      fs.mem (BitVec.ofNat 10 (wIdx + k)) := by
  induction n generalizing wIdx k with
  | zero => omega
  | succ m ih =>
    cases k with
    | zero => simp [fsReadWords]
    | succ j =>
      simp only [fsReadWords, List.getElem_cons_succ]
      rw [ih (wIdx + 1) j (by omega), show wIdx + 1 + j = wIdx + (j + 1) by omega]

theorem fsReadWords_eq_xyzzReadWords {c : BioCoreState} {sh : BioSharedState}
    {fs : XyzzFastState} (hrel : XyzzFastRel c sh fs) (wIdx n : Nat) :
    fsReadWords fs wIdx n = xyzzReadWords (sh.imems.get 0) wIdx n := by
  induction n generalizing wIdx with
  | zero => rfl
  | succ k ih => simp only [fsReadWords, xyzzReadWords, hrel.memEq, ih]

theorem fsReadWords_congr {fs₁ fs₂ : XyzzFastState} {wIdx n : Nat}
    (h : ∀ k < n, fs₁.mem (BitVec.ofNat 10 (wIdx + k)) = fs₂.mem (BitVec.ofNat 10 (wIdx + k))) :
    fsReadWords fs₁ wIdx n = fsReadWords fs₂ wIdx n := by
  apply List.ext_getElem (by rw [fsReadWords_length, fsReadWords_length])
  intro k hk _
  rw [fsReadWords_length] at hk
  rw [fsReadWords_getElem _ _ _ _ hk, fsReadWords_getElem _ _ _ _ hk]
  exact h k hk

theorem getR_setR_same (fs : XyzzFastState) (r : SReg) (v : BitVec 32) (hr : r ≠ .x0) :
    (fs.setR r v).getR r = v := by
  cases r <;> first | exact absurd rfl hr | rfl

theorem getR_setR_ne (fs : XyzzFastState) (r1 r2 : SReg) (v : BitVec 32) (hne : r1 ≠ r2) :
    (fs.setR r1 v).getR r2 = fs.getR r2 := by
  cases r1 <;> cases r2 <;> first | exact absurd rfl hne | rfl

theorem mem_setR (fs : XyzzFastState) (r : SReg) (v : BitVec 32) :
    (fs.setR r v).mem = fs.mem := by cases r <;> rfl

theorem mem_writeMem_same (fs : XyzzFastState) (a : BitVec 10) (v : BitVec 32) :
    (fs.writeMem a v).mem a = v := by simp [XyzzFastState.writeMem]

theorem mem_writeMem_ne (fs : XyzzFastState) (a a' : BitVec 10) (v : BitVec 32) (h : a' ≠ a) :
    (fs.writeMem a v).mem a' = fs.mem a' := by simp [XyzzFastState.writeMem, h]

theorem getR_writeMem (fs : XyzzFastState) (a : BitVec 10) (v : BitVec 32) (r : SReg) :
    (fs.writeMem a v).getR r = fs.getR r := by cases r <;> rfl

theorem getR_setFifo (fs : XyzzFastState) (fid : FifoId) (f : BioFifo) (r : SReg) :
    (fs.setFifo fid f).getR r = fs.getR r := by
  rcases fid with ⟨n, hn⟩
  cases r <;> match n, hn with | 0, _ | 1, _ | 2, _ | 3, _ => rfl

theorem mem_setFifo (fs : XyzzFastState) (fid : FifoId) (f : BioFifo) :
    (fs.setFifo fid f).mem = fs.mem := by
  rcases fid with ⟨n, hn⟩
  match n, hn with | 0, _ | 1, _ | 2, _ | 3, _ => rfl

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.XyzzEcdsa1Bio
