/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.Prelude
public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.FastWf
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRv32.Types
meta import LeanQbe.T.Examples.Quartz.Elab.QuartzTermElab
meta import LeanQbe.T.Examples.Quartz.Elab.StructElab

/-!
# Baochip-1x BIO PicoRV32 Combinational ALU, Shift & Compare Datapath
(`LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRv32.Alu`)

Pure combinational datapath matching `picorv32.v` lines 1294-1340 in the BIO silicon
configuration (`TWO_CYCLE_ALU = 0`, `TWO_CYCLE_COMPARE = 0`, `BARREL_SHIFTER = 1`).

Provides:
- `PicoAluIn` / `PicoAluOut` record types
- `picoAlu` (`QEExpr`) and `picoAluFn` (`QFns`, with `picoAluFn_wf`)
- `picoAluEval` pure Lean evaluator and exact per-operation functional lemmas (`<= std3`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRv32.Alu

open LeanQbe.T.Examples.Quartz
open LeanQbe.T.Examples.Quartz.Elab
open LeanQbe.T.Examples.Quartz.Bao1x.Arch
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.FastWf
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRv32

public section

/-! ## 1. ALU Port Bundles (`quartz_struct!`) -/

-- Inputs to the combinational ALU/shift/compare unit.
quartz_struct! PicoAluIn where
  dec     : PicoDecState
  reg_op1 : BitVec 32
  reg_op2 : BitVec 32

-- Outputs of the combinational ALU/shift/compare unit (`alu_out`, `alu_out_0`).
quartz_struct! PicoAluOut where
  alu_out   : BitVec 32
  alu_out_0 : BitVec 1

/-! ## 2. Quartz Combinational ALU Kernel (`QEExpr` / `QFns`) -/

/-- Combinational ALU, barrel shifter, and comparator matching `picorv32.v` lines 1294-1340
(`TWO_CYCLE_ALU = 0`, `TWO_CYCLE_COMPARE = 0`, `BARREL_SHIFTER = 1`). -/
@[expose] def picoAlu {var fn}
    (inp : QExpr var fn PicoAluIn.qtype) : QEExpr var fn PicoAluOut.qtype :=
  (quartz|
    let inp := $inp
    let d := inp.dec
    let fl := d.flow; let ai := d.aluImm; let ar := d.aluReg; let cl := d.cls
    let op1 := inp.reg_op1; let op2 := inp.reg_op2
    let shamt := zext(32, op2[4:0])
    let aluAddSub := if ar.instr_sub then op1 - op2 else op1 + op2
    let aluEq  := op1 == op2
    let aluLts := op1 .< op2
    let aluLtu := op1 < op2
    let aluShl := op1 <<< shamt
    let aluShr := if ar.instr_sra || ai.instr_srai then op1 .>>> shamt else op1 >>> shamt
    let aluOut0 :=
      if fl.instr_beq then aluEq
      else if fl.instr_bne then !aluEq
      else if fl.instr_bge then !aluLts
      else if fl.instr_bgeu then !aluLtu
      else if cl.is_slti_blt_slt then aluLts
      else if cl.is_sltiu_bltu_sltu then aluLtu
      else false
    let aluOut :=
      if cl.is_lui_auipc_jal_jalr_addi_add_sub then aluAddSub
      else if cl.is_compare then zext(32, aluOut0)
      else if ai.instr_xori || ar.instr_xor then op1 ^^^ op2
      else if ai.instr_ori  || ar.instr_or  then op1 ||| op2
      else if ai.instr_andi || ar.instr_and then op1 &&& op2
      else if ar.instr_sll  || ai.instr_slli then aluShl
      else if ar.instr_srl  || ai.instr_srli || ar.instr_sra || ai.instr_srai then aluShr
      else 0#32
    { alu_out := aluOut, alu_out_0 := aluOut0 : PicoAluOut })

/-- Closed `QFns` wrapper for `picoAlu` (used via `bindQFns` in `Core`). -/
@[expose] def picoAluFn (var : QType → Type) (fn : QType → QType → Type) :
    QFns var fn PicoAluIn.qtype PicoAluOut.qtype :=
  (quartz|
    fn pico_alu (arg : PicoAluIn.qtype) : PicoAluOut.qtype :=
      $(picoAlu (quartz| arg)))

/-- PHOAS well-formedness of `picoAluFn`. -/
theorem picoAluFn_wf : QFns.Wf picoAluFn :=
  QFns.wf_of_roundtrip _ (fun _ _ => rfl)

/-! ## 3. Pure Lean Evaluator & Functional Lemmas (`<= std3`) -/

/-- Pure Lean evaluator matching `picoAluFn`. -/
@[expose] def picoAluEval (dec : PicoDecState) (op1 op2 : BitVec 32) : PicoAluOut :=
  let fl := dec.flow; let ai := dec.aluImm; let ar := dec.aluReg; let cl := dec.cls
  let shamt := (op2.extractLsb' 0 5).toNat
  let aluAddSub := if ar.instr_sub != 0#1 then op1 - op2 else op1 + op2
  let aluEq  := op1 == op2
  let aluLts := op1.slt op2
  let aluLtu := op1.ult op2
  let aluShl := op1 <<< shamt
  let aluShr :=
    if (ar.instr_sra != 0#1) || (ai.instr_srai != 0#1)
    then op1.sshiftRight shamt
    else op1 >>> shamt
  let aluOut0 : Bool :=
    if fl.instr_beq != 0#1 then aluEq
    else if fl.instr_bne != 0#1 then !aluEq
    else if fl.instr_bge != 0#1 then !aluLts
    else if fl.instr_bgeu != 0#1 then !aluLtu
    else if cl.is_slti_blt_slt != 0#1 then aluLts
    else if cl.is_sltiu_bltu_sltu != 0#1 then aluLtu
    else false
  let aluOut : BitVec 32 :=
    if cl.is_lui_auipc_jal_jalr_addi_add_sub != 0#1 then aluAddSub
    else if cl.is_compare != 0#1 then (BitVec.ofBool aluOut0).setWidth 32
    else if (ai.instr_xori != 0#1) || (ar.instr_xor != 0#1) then op1 ^^^ op2
    else if (ai.instr_ori  != 0#1) || (ar.instr_or  != 0#1) then op1 ||| op2
    else if (ai.instr_andi != 0#1) || (ar.instr_and != 0#1) then op1 &&& op2
    else if (ar.instr_sll  != 0#1) || (ai.instr_slli != 0#1) then aluShl
    else if (ar.instr_srl  != 0#1) || (ai.instr_srli != 0#1) ||
            (ar.instr_sra  != 0#1) || (ai.instr_srai != 0#1) then aluShr
    else 0#32
  { alu_out := aluOut, alu_out_0 := BitVec.ofBool aluOut0 }

/-- `picoAluEval` computes `op1 + op2` on add-class instructions (`instr_sub = 0`). -/
theorem picoAluEval_add (dec : PicoDecState) (op1 op2 : BitVec 32)
    (hCls : dec.cls.is_lui_auipc_jal_jalr_addi_add_sub = 1#1)
    (hSub : dec.aluReg.instr_sub = 0#1) :
    (picoAluEval dec op1 op2).alu_out = op1 + op2 := by
  simp [picoAluEval, hCls, hSub]

/-- `picoAluEval` computes `op1 - op2` on `SUB`. -/
theorem picoAluEval_sub (dec : PicoDecState) (op1 op2 : BitVec 32)
    (hCls : dec.cls.is_lui_auipc_jal_jalr_addi_add_sub = 1#1)
    (hSub : dec.aluReg.instr_sub = 1#1) :
    (picoAluEval dec op1 op2).alu_out = op1 - op2 := by
  simp [picoAluEval, hCls, hSub]

/-- `picoAluEval` computes `op1 ^^^ op2` on `XOR`/`XORI`. -/
theorem picoAluEval_xor (dec : PicoDecState) (op1 op2 : BitVec 32)
    (hAdd : dec.cls.is_lui_auipc_jal_jalr_addi_add_sub = 0#1)
    (hCmp : dec.cls.is_compare = 0#1)
    (hXor : dec.aluImm.instr_xori = 1#1 ∨ dec.aluReg.instr_xor = 1#1) :
    (picoAluEval dec op1 op2).alu_out = op1 ^^^ op2 := by
  rcases hXor with h | h <;> simp [picoAluEval, hAdd, hCmp, h]

/-- `picoAluEval` computes `op1 ||| op2` on `OR`/`ORI`. -/
theorem picoAluEval_or (dec : PicoDecState) (op1 op2 : BitVec 32)
    (hAdd : dec.cls.is_lui_auipc_jal_jalr_addi_add_sub = 0#1)
    (hCmp : dec.cls.is_compare = 0#1)
    (hXorI : dec.aluImm.instr_xori = 0#1) (hXorR : dec.aluReg.instr_xor = 0#1)
    (hOr : dec.aluImm.instr_ori = 1#1 ∨ dec.aluReg.instr_or = 1#1) :
    (picoAluEval dec op1 op2).alu_out = op1 ||| op2 := by
  rcases hOr with h | h <;> simp [picoAluEval, hAdd, hCmp, hXorI, hXorR, h]

/-- `picoAluEval` computes `op1 &&& op2` on `AND`/`ANDI`. -/
theorem picoAluEval_and (dec : PicoDecState) (op1 op2 : BitVec 32)
    (hAdd : dec.cls.is_lui_auipc_jal_jalr_addi_add_sub = 0#1)
    (hCmp : dec.cls.is_compare = 0#1)
    (hXorI : dec.aluImm.instr_xori = 0#1) (hXorR : dec.aluReg.instr_xor = 0#1)
    (hOrI : dec.aluImm.instr_ori = 0#1) (hOrR : dec.aluReg.instr_or = 0#1)
    (hAnd : dec.aluImm.instr_andi = 1#1 ∨ dec.aluReg.instr_and = 1#1) :
    (picoAluEval dec op1 op2).alu_out = op1 &&& op2 := by
  rcases hAnd with h | h <;> simp [picoAluEval, hAdd, hCmp, hXorI, hXorR, hOrI, hOrR, h]

/-- `picoAluEval` computes `op1 <<< op2[4:0]` on `SLL`/`SLLI`. -/
theorem picoAluEval_sll (dec : PicoDecState) (op1 op2 : BitVec 32)
    (hAdd : dec.cls.is_lui_auipc_jal_jalr_addi_add_sub = 0#1)
    (hCmp : dec.cls.is_compare = 0#1)
    (hXorI : dec.aluImm.instr_xori = 0#1) (hXorR : dec.aluReg.instr_xor = 0#1)
    (hOrI : dec.aluImm.instr_ori = 0#1) (hOrR : dec.aluReg.instr_or = 0#1)
    (hAndI : dec.aluImm.instr_andi = 0#1) (hAndR : dec.aluReg.instr_and = 0#1)
    (hSll : dec.aluReg.instr_sll = 1#1 ∨ dec.aluImm.instr_slli = 1#1) :
    (picoAluEval dec op1 op2).alu_out = op1 <<< (op2.extractLsb' 0 5).toNat := by
  rcases hSll with h | h <;>
    simp [picoAluEval, hAdd, hCmp, hXorI, hXorR, hOrI, hOrR, hAndI, hAndR, h]

/-- `picoAluEval` computes logical right shift `op1 >>> op2[4:0]` on `SRL`/`SRLI`. -/
theorem picoAluEval_srl (dec : PicoDecState) (op1 op2 : BitVec 32)
    (hAdd : dec.cls.is_lui_auipc_jal_jalr_addi_add_sub = 0#1)
    (hCmp : dec.cls.is_compare = 0#1)
    (hXorI : dec.aluImm.instr_xori = 0#1) (hXorR : dec.aluReg.instr_xor = 0#1)
    (hOrI : dec.aluImm.instr_ori = 0#1) (hOrR : dec.aluReg.instr_or = 0#1)
    (hAndI : dec.aluImm.instr_andi = 0#1) (hAndR : dec.aluReg.instr_and = 0#1)
    (hSllR : dec.aluReg.instr_sll = 0#1) (hSllI : dec.aluImm.instr_slli = 0#1)
    (hSraR : dec.aluReg.instr_sra = 0#1) (hSraI : dec.aluImm.instr_srai = 0#1)
    (hSrl : dec.aluReg.instr_srl = 1#1 ∨ dec.aluImm.instr_srli = 1#1) :
    (picoAluEval dec op1 op2).alu_out = op1 >>> (op2.extractLsb' 0 5).toNat := by
  rcases hSrl with h | h <;>
    simp [picoAluEval, hAdd, hCmp, hXorI, hXorR, hOrI, hOrR, hAndI, hAndR,
          hSllR, hSllI, hSraR, hSraI, h]

/-- `picoAluEval` computes arithmetic right shift `op1.sshiftRight op2[4:0]` on `SRA`/`SRAI`. -/
theorem picoAluEval_sra (dec : PicoDecState) (op1 op2 : BitVec 32)
    (hAdd : dec.cls.is_lui_auipc_jal_jalr_addi_add_sub = 0#1)
    (hCmp : dec.cls.is_compare = 0#1)
    (hXorI : dec.aluImm.instr_xori = 0#1) (hXorR : dec.aluReg.instr_xor = 0#1)
    (hOrI : dec.aluImm.instr_ori = 0#1) (hOrR : dec.aluReg.instr_or = 0#1)
    (hAndI : dec.aluImm.instr_andi = 0#1) (hAndR : dec.aluReg.instr_and = 0#1)
    (hSllR : dec.aluReg.instr_sll = 0#1) (hSllI : dec.aluImm.instr_slli = 0#1)
    (hSra : dec.aluReg.instr_sra = 1#1 ∨ dec.aluImm.instr_srai = 1#1) :
    (picoAluEval dec op1 op2).alu_out = op1.sshiftRight (op2.extractLsb' 0 5).toNat := by
  rcases hSra with h | h <;>
    simp [picoAluEval, hAdd, hCmp, hXorI, hXorR, hOrI, hOrR, hAndI, hAndR, hSllR, hSllI, h]

/-- `picoAluEval` computes signed less-than on `SLT`/`SLTI` (`alu_out = zext(op1.slt op2)`). -/
theorem picoAluEval_slt (dec : PicoDecState) (op1 op2 : BitVec 32)
    (hAdd : dec.cls.is_lui_auipc_jal_jalr_addi_add_sub = 0#1)
    (hCmp : dec.cls.is_compare = 1#1)
    (hBeq : dec.flow.instr_beq = 0#1) (hBne : dec.flow.instr_bne = 0#1)
    (hBge : dec.flow.instr_bge = 0#1) (hBgeu : dec.flow.instr_bgeu = 0#1)
    (hSlt : dec.cls.is_slti_blt_slt = 1#1) :
    (picoAluEval dec op1 op2).alu_out = (BitVec.ofBool (op1.slt op2)).setWidth 32 := by
  simp [picoAluEval, hAdd, hCmp, hBeq, hBne, hBge, hBgeu, hSlt]

/-- `picoAluEval` computes unsigned less-than on `SLTU`/`SLTIU`. -/
theorem picoAluEval_sltu (dec : PicoDecState) (op1 op2 : BitVec 32)
    (hAdd : dec.cls.is_lui_auipc_jal_jalr_addi_add_sub = 0#1)
    (hCmp : dec.cls.is_compare = 1#1)
    (hBeq : dec.flow.instr_beq = 0#1) (hBne : dec.flow.instr_bne = 0#1)
    (hBge : dec.flow.instr_bge = 0#1) (hBgeu : dec.flow.instr_bgeu = 0#1)
    (hSlt : dec.cls.is_slti_blt_slt = 0#1) (hSltu : dec.cls.is_sltiu_bltu_sltu = 1#1) :
    (picoAluEval dec op1 op2).alu_out = (BitVec.ofBool (op1.ult op2)).setWidth 32 := by
  simp [picoAluEval, hAdd, hCmp, hBeq, hBne, hBge, hBgeu, hSlt, hSltu]

end

end LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRv32.Alu
