/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRv32.Decode
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.QuartzSimp

/-!
# Pure Lean Evaluators & `evalQFns` Bridges for `PicoRv32.Decode`
(`LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.CoreRefines.PicoDecodeEval`)

Provides pure record-level Lean evaluators for every `QFns` unit in `PicoRv32.Decode`
(`expandRvcMemFn`, `decodeStage1Fn`, `decodeStage2Fn`, `instrTrapFn`, `stepDecodeFn`),
proves exact denotational equivalence against `evalQFns` (`<= std3`), and defines the
canonical two-stage + derived decoder view `picoDecodeAll` used by `PicoDecodeBridge`,
`PicoDatapathBridge`, and `CoreRefinesBioMachine`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.CoreRefines

open LeanQbe.T.Examples.Quartz
open LeanQbe.T.Examples.Quartz.Bao1x.Arch
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRv32
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRv32.Decode

public section

/-! ## 1. Pure Evaluators Matching `PicoRv32.Decode` -/

/-- Pure Lean evaluator for `Decode.expandRvcMemFn` (`picorv32.v` lines 486-600). -/
@[expose] def expandRvcMemEval (inp : ExpandRvcMemIn) : BitVec 32 :=
  let m := inp.mem_rdata_latched
  let base := if inp.mem_xfer != 0#1 then m else inp.cur_rdata_q
  let doExpand := (inp.mem_done != 0#1) && (inp.mem_do_inst != 0#1)
  let q  := m.extractLsb' 0 2
  let f3 := m.extractLsb' 13 3
  let addi4Imm : BitVec 12 :=
    (0#2 ++ (m.extractLsb' 7 4 ++ (m.extractLsb' 11 2 ++
      (m.extractLsb' 5 1 ++ (m.extractLsb' 6 1 ++ 0#2))))).cast (by decide)
  let lswImm : BitVec 12 :=
    (0#5 ++ (m.extractLsb' 5 1 ++ (m.extractLsb' 10 3 ++
      (m.extractLsb' 6 1 ++ 0#2)))).cast (by decide)
  let ciImm : BitVec 12 :=
    (m.extractLsb' 12 1 ++ m.extractLsb' 2 5).signExtend 12
  let addi16Imm : BitVec 12 :=
    ((m.extractLsb' 12 1 ++ (m.extractLsb' 3 2 ++ (m.extractLsb' 5 1 ++
      (m.extractLsb' 2 1 ++ (m.extractLsb' 6 1 ++ 0#4))))).cast (by decide) :
        BitVec 10).signExtend 12
  let cluiImm : BitVec 20 :=
    (m.extractLsb' 12 1 ++ m.extractLsb' 2 5).signExtend 20
  let cbImm12 : BitVec 12 :=
    ((m.extractLsb' 12 1 ++ (m.extractLsb' 5 2 ++ (m.extractLsb' 2 1 ++
      (m.extractLsb' 10 2 ++ m.extractLsb' 3 2)))).cast (by decide) : BitVec 8).signExtend 12
  let lwspImm : BitVec 12 :=
    (0#4 ++ (m.extractLsb' 2 2 ++ (m.extractLsb' 12 1 ++
      (m.extractLsb' 4 3 ++ 0#2)))).cast (by decide)
  let swspImm : BitVec 12 :=
    (0#4 ++ (m.extractLsb' 7 2 ++ (m.extractLsb' 9 4 ++ 0#2))).cast (by decide)
  let q0Val : BitVec 32 :=
    if f3 == 0#3 then
      (addi4Imm ++ (base.extractLsb' 15 5 ++ (0#3 ++ base.extractLsb' 0 12))).cast (by decide)
    else if f3 == 2#3 then
      (lswImm ++ (base.extractLsb' 15 5 ++ (2#3 ++ base.extractLsb' 0 12))).cast (by decide)
    else if f3 == 6#3 then
      (lswImm.extractLsb' 5 7 ++ (base.extractLsb' 15 10 ++
        (2#3 ++ (lswImm.extractLsb' 0 5 ++ base.extractLsb' 0 7)))).cast (by decide)
    else base
  let q1AluF3 : BitVec 3 :=
    if m.extractLsb' 5 2 == 0#2 then 0#3
    else if m.extractLsb' 5 2 == 1#2 then 4#3
    else if m.extractLsb' 5 2 == 2#2 then 6#3
    else 7#3
  let q1AluF7 : BitVec 7 := if m.extractLsb' 5 2 == 0#2 then 0x20#7 else 0#7
  let q1F34 : BitVec 32 :=
    if m.extractLsb' 10 2 == 0#2 then
      (0#7 ++ (base.extractLsb' 15 10 ++ (5#3 ++ base.extractLsb' 0 12))).cast (by decide)
    else if m.extractLsb' 10 2 == 1#2 then
      (0x20#7 ++ (base.extractLsb' 15 10 ++ (5#3 ++ base.extractLsb' 0 12))).cast (by decide)
    else if m.extractLsb' 10 2 == 2#2 then
      (ciImm ++ (base.extractLsb' 15 5 ++ (7#3 ++ base.extractLsb' 0 12))).cast (by decide)
    else if m.extractLsb' 10 3 == 3#3 then
      (q1AluF7 ++ (base.extractLsb' 15 10 ++ (q1AluF3 ++ base.extractLsb' 0 12))).cast (by decide)
    else base
  let q1BrF3 : BitVec 3 := if f3 == 6#3 then 0#3 else 1#3
  let q1Br : BitVec 32 :=
    (cbImm12.extractLsb' 11 1 ++ (cbImm12.extractLsb' 4 6 ++ (base.extractLsb' 15 10 ++
      (q1BrF3 ++ (cbImm12.extractLsb' 0 4 ++ (cbImm12.extractLsb' 10 1 ++
        base.extractLsb' 0 7)))))).cast (by decide)
  let q1Val : BitVec 32 :=
    if (f3 == 0#3) || (f3 == 2#3) then
      (ciImm ++ (base.extractLsb' 15 5 ++ (0#3 ++ base.extractLsb' 0 12))).cast (by decide)
    else if f3 == 3#3 then
      if m.extractLsb' 7 5 == 2#5 then
        (addi16Imm ++ (base.extractLsb' 15 5 ++ (0#3 ++ base.extractLsb' 0 12))).cast (by decide)
      else
        (cluiImm ++ base.extractLsb' 0 12).cast (by decide)
    else if f3 == 4#3 then q1F34
    else if (f3 == 6#3) || (f3 == 7#3) then q1Br
    else base
  let m12 := m.extractLsb' 12 1 != 0#1
  let rdZ := m.extractLsb' 7 5 == 0#5
  let rs2Z := m.extractLsb' 2 5 == 0#5
  let q2F34 : BitVec 32 :=
    if !m12 && rs2Z then
      (0#12 ++ (base.extractLsb' 15 5 ++ (0#3 ++ base.extractLsb' 0 12))).cast (by decide)
    else if !m12 && !rs2Z then
      (0#7 ++ (base.extractLsb' 15 10 ++ (0#3 ++ base.extractLsb' 0 12))).cast (by decide)
    else if m12 && !rdZ && rs2Z then
      (0#12 ++ (base.extractLsb' 15 5 ++ (0#3 ++ base.extractLsb' 0 12))).cast (by decide)
    else if m12 && !rs2Z then
      (0#7 ++ (base.extractLsb' 15 10 ++ (0#3 ++ base.extractLsb' 0 12))).cast (by decide)
    else base
  let q2Val : BitVec 32 :=
    if f3 == 0#3 then
      (0#7 ++ (base.extractLsb' 15 10 ++ (1#3 ++ base.extractLsb' 0 12))).cast (by decide)
    else if f3 == 2#3 then
      (lwspImm ++ (base.extractLsb' 15 5 ++ (2#3 ++ base.extractLsb' 0 12))).cast (by decide)
    else if f3 == 4#3 then q2F34
    else if f3 == 6#3 then
      (swspImm.extractLsb' 5 7 ++ (base.extractLsb' 15 10 ++
        (2#3 ++ (swspImm.extractLsb' 0 5 ++ base.extractLsb' 0 7)))).cast (by decide)
    else base
  let expanded :=
    if q == 0#2 then q0Val
    else if q == 1#2 then q1Val
    else if q == 2#2 then q2Val
    else base
  if doExpand then expanded else base

/-- In-place RV32C expansion of a fetched 32-bit word (`doExpand = true`, `base = m`). -/
@[expose] def picoExpandRvc (m : BitVec 32) : BitVec 32 :=
  expandRvcMemEval
    { cur_rdata_q := m, mem_rdata_latched := m, mem_xfer := 1#1, mem_done := 1#1,
      mem_do_inst := 1#1 }

/-- Whenever `mem_done = 1`, `mem_do_inst = 1`, and either `mem_xfer = 1` or
`cur_rdata_q = mem_rdata_latched`, `expandRvcMemEval` equals `picoExpandRvc`. -/
theorem expandRvcMemEval_eq_picoExpandRvc (inp : ExpandRvcMemIn)
    (hd : inp.mem_done = 1#1) (hi : inp.mem_do_inst = 1#1)
    (hb : inp.mem_xfer = 1#1 ∨ inp.cur_rdata_q = inp.mem_rdata_latched) :
    expandRvcMemEval inp = picoExpandRvc inp.mem_rdata_latched := by
  unfold picoExpandRvc expandRvcMemEval
  rcases inp with ⟨cur, m, xfer, md, mi⟩
  simp only at hd hi hb ⊢
  subst hd; subst hi
  rcases hb with rfl | rfl
  · rfl
  · simp only [ite_self]

/-- Pure Lean evaluator for `Decode.decodeStage1Fn` (`picorv32.v` lines 921-1090). -/
@[expose] noncomputable def decodeStage1Eval (m : BitVec 32) : DecodeStage1Out :=
  let q := m.extractLsb' 0 2
  let isCompr := q != 3#2
  let op := m.extractLsb' 0 7
  let f3_32 := m.extractLsb' 12 3
  let immJ32 : BitVec 31 :=
    ((m.extractLsb' 31 1 ++ (m.extractLsb' 12 8 ++
      (m.extractLsb' 20 1 ++ m.extractLsb' 21 10))).cast (by decide) : BitVec 20).signExtend 31
  let f3 := m.extractLsb' 13 3
  let b12 := m.extractLsb' 12 1 != 0#1
  let rd5 := m.extractLsb' 7 5
  let rs2_5 := m.extractLsb' 2 5
  let r1p : BitVec 5 := (1#2 ++ m.extractLsb' 7 3).cast (by decide)
  let r2p : BitVec 5 := (1#2 ++ m.extractLsb' 2 3).cast (by decide)
  let immJ16 : BitVec 31 :=
    ((m.extractLsb' 12 1 ++ (m.extractLsb' 8 1 ++ (m.extractLsb' 9 2 ++
      (m.extractLsb' 6 1 ++ (m.extractLsb' 7 1 ++ (m.extractLsb' 2 1 ++
        (m.extractLsb' 11 1 ++ m.extractLsb' 3 3))))))).cast (by decide) : BitVec 11).signExtend 31
  let q0 := q == 0#2
  let q1 := q == 1#2
  let q2 := q == 2#2
  let cAddi4spn := q0 && (f3 == 0#3)
  let cLw       := q0 && (f3 == 2#3)
  let cSw       := q0 && (f3 == 6#3)
  let cAddi     := q1 && (f3 == 0#3)
  let cJal      := q1 && (f3 == 1#3)
  let cLi       := q1 && (f3 == 2#3)
  let cImmNz    := b12 || (rs2_5 != 0#5)
  let cAddi16sp := q1 && (f3 == 3#3) && cImmNz && (rd5 == 2#5)
  let cLui      := q1 && (f3 == 3#3) && cImmNz && (rd5 != 2#5)
  let cSr       := q1 && (f3 == 4#3) && !(m.extractLsb' 11 1 != 0#1) && !b12
  let cAndi     := q1 && (f3 == 4#3) && (m.extractLsb' 10 2 == 2#2)
  let cAluReg   := q1 && (f3 == 4#3) && (m.extractLsb' 10 3 == 3#3)
  let cJ        := q1 && (f3 == 5#3)
  let cBr       := q1 && ((f3 == 6#3) || (f3 == 7#3))
  let cSlli     := q2 && (f3 == 0#3) && !b12
  let cLwsp     := q2 && (f3 == 2#3) && (rd5 != 0#5)
  let cJr       := q2 && (f3 == 4#3) && !b12 && (rd5 != 0#5) && (rs2_5 == 0#5)
  let cMv       := q2 && (f3 == 4#3) && !b12 && (rs2_5 != 0#5)
  let cJalr     := q2 && (f3 == 4#3) && b12 && (rd5 != 0#5) && (rs2_5 == 0#5)
  let cAdd      := q2 && (f3 == 4#3) && b12 && (rs2_5 != 0#5)
  let cSwsp     := q2 && (f3 == 6#3)
  let cRd :=
    if cAddi4spn || cLw then r2p
    else if cAddi || cLi || cAddi16sp || cLui || cSlli || cLwsp || cMv || cAdd then rd5
    else if cJal || cJalr then 1#5
    else if cSr || cAndi || cAluReg then r1p
    else 0#5
  let cRs1 :=
    if cAddi4spn || cLwsp || cSwsp then 2#5
    else if cLw || cSw || cSr || cAndi || cAluReg || cBr then r1p
    else if cAddi || cAddi16sp || cSlli || cJr || cJalr || cAdd then rd5
    else 0#5
  let cRs2 :=
    if cSw || cAluReg then r2p
    else if cSr || cSlli || cMv || cAdd || cSwsp then rs2_5
    else 0#5
  { instr_lui := BitVec.ofBool (if isCompr then cLui else (op == 0x37#7))
  , instr_auipc := BitVec.ofBool (if isCompr then false else (op == 0x17#7))
  , instr_jal := BitVec.ofBool (if isCompr then (cJal || cJ) else (op == 0x6f#7))
  , instr_jalr :=
    BitVec.ofBool (if isCompr then (cJr || cJalr) else ((op == 0x67#7) && (f3_32 == 0#3)))
  , is_beq_bne_blt_bge_bltu_bgeu := BitVec.ofBool (if isCompr then cBr else (op == 0x63#7))
  , is_lb_lh_lw_lbu_lhu := BitVec.ofBool (if isCompr then (cLw || cLwsp) else (op == 0x03#7))
  , is_sb_sh_sw := BitVec.ofBool (if isCompr then (cSw || cSwsp) else (op == 0x23#7))
  , is_alu_reg_imm := BitVec.ofBool (
      if isCompr then
        (cAddi4spn && (m.extractLsb' 5 8 != 0#8)) || cAddi || cLi || cAddi16sp ||
        cSr || cAndi || cSlli
      else (op == 0x13#7))
  , is_alu_reg_reg := BitVec.ofBool (if isCompr then (cAluReg || cMv || cAdd) else (op == 0x33#7))
  , decoded_imm_j_hi := if isCompr then immJ16 else immJ32
  , decoded_rd := if isCompr then cRd else rd5
  , decoded_rs1 := if isCompr then cRs1 else m.extractLsb' 15 5
  , decoded_rs2 := if isCompr then cRs2 else m.extractLsb' 20 5
  , compressed_instr := BitVec.ofBool isCompr }

/-- Pure Lean evaluator for `Decode.decodeStage2Fn` (`picorv32.v` lines 1092-1189). -/
@[expose] def decodeStage2Eval (inp : DecodeStage2In) : DecodeStage2Out :=
  let d := inp.dec; let fl := d.flow; let cl := d.cls
  let mq := inp.mem_rdata_q
  let op := mq.extractLsb' 0 7
  let f3 := mq.extractLsb' 12 3
  let f7 := mq.extractLsb' 25 7
  let f7z := f7 == 0#7
  let f7s := f7 == 0x20#7
  let isBr := cl.is_beq_bne_blt_bge_bltu_bgeu != 0#1
  let isLd := cl.is_lb_lh_lw_lbu_lhu != 0#1
  let isSt := cl.is_sb_sh_sw != 0#1
  let isAi := cl.is_alu_reg_imm != 0#1
  let isAr := cl.is_alu_reg_reg != 0#1
  let iSlli := isAi && (f3 == 1#3) && f7z
  let iSrli := isAi && (f3 == 5#3) && f7z
  let iSrai := isAi && (f3 == 5#3) && f7s
  let iEcallEbreak :=
    ((op == 0x73#7) && (mq.extractLsb' 21 11 == 0#11) && (mq.extractLsb' 7 13 == 0#13)) ||
    (mq.extractLsb' 0 16 == 0x9002#16)
  let iFence := (op == 0x0f#7) && (f3 == 0#3)
  let isSlliSrliSrai := iSlli || iSrli || iSrai
  let isJalrAluImm :=
    (fl.instr_jalr != 0#1) ||
    (isAi && ((f3 == 0#3) || (f3 == 2#3) || (f3 == 3#3) ||
              (f3 == 4#3) || (f3 == 6#3) || (f3 == 7#3)))
  let immJ : BitVec 32 := (d.decoded_imm_j_hi ++ 0#1).cast (by decide)
  let immU : BitVec 32 := (mq.extractLsb' 12 20 ++ 0#12).cast (by decide)
  let immI : BitVec 32 := (mq.extractLsb' 20 12).signExtend 32
  let immB : BitVec 32 :=
    ((mq.extractLsb' 31 1 ++ (mq.extractLsb' 7 1 ++ (mq.extractLsb' 25 6 ++
      (mq.extractLsb' 8 4 ++ 0#1)))).cast (by decide) : BitVec 13).signExtend 32
  let immS : BitVec 32 :=
    ((mq.extractLsb' 25 7 ++ mq.extractLsb' 7 5).cast (by decide) : BitVec 12).signExtend 32
  let decImm :=
    if fl.instr_jal != 0#1 then immJ
    else if (fl.instr_lui != 0#1) || (fl.instr_auipc != 0#1) then immU
    else if (fl.instr_jalr != 0#1) || isLd || isAi then immI
    else if isBr then immB
    else if isSt then immS
    else 0#32
  { instr_beq  := BitVec.ofBool (isBr && (f3 == 0#3))
  , instr_bne  := BitVec.ofBool (isBr && (f3 == 1#3))
  , instr_blt  := BitVec.ofBool (isBr && (f3 == 4#3))
  , instr_bge  := BitVec.ofBool (isBr && (f3 == 5#3))
  , instr_bltu := BitVec.ofBool (isBr && (f3 == 6#3))
  , instr_bgeu := BitVec.ofBool (isBr && (f3 == 7#3))
  , instr_ecall_ebreak := BitVec.ofBool iEcallEbreak
  , instr_fence := BitVec.ofBool iFence
  , mem :=
      { instr_lb  := BitVec.ofBool (isLd && (f3 == 0#3))
      , instr_lh  := BitVec.ofBool (isLd && (f3 == 1#3))
      , instr_lw  := BitVec.ofBool (isLd && (f3 == 2#3))
      , instr_lbu := BitVec.ofBool (isLd && (f3 == 4#3))
      , instr_lhu := BitVec.ofBool (isLd && (f3 == 5#3))
      , instr_sb  := BitVec.ofBool (isSt && (f3 == 0#3))
      , instr_sh  := BitVec.ofBool (isSt && (f3 == 1#3))
      , instr_sw  := BitVec.ofBool (isSt && (f3 == 2#3)) }
  , aluImm :=
      { instr_addi  := BitVec.ofBool (isAi && (f3 == 0#3))
      , instr_slti  := BitVec.ofBool (isAi && (f3 == 2#3))
      , instr_sltiu := BitVec.ofBool (isAi && (f3 == 3#3))
      , instr_xori  := BitVec.ofBool (isAi && (f3 == 4#3))
      , instr_ori   := BitVec.ofBool (isAi && (f3 == 6#3))
      , instr_andi  := BitVec.ofBool (isAi && (f3 == 7#3))
      , instr_slli  := BitVec.ofBool iSlli
      , instr_srli  := BitVec.ofBool iSrli
      , instr_srai  := BitVec.ofBool iSrai }
  , aluReg :=
      { instr_add  := BitVec.ofBool (isAr && (f3 == 0#3) && f7z)
      , instr_sub  := BitVec.ofBool (isAr && (f3 == 0#3) && f7s)
      , instr_sll  := BitVec.ofBool (isAr && (f3 == 1#3) && f7z)
      , instr_slt  := BitVec.ofBool (isAr && (f3 == 2#3) && f7z)
      , instr_sltu := BitVec.ofBool (isAr && (f3 == 3#3) && f7z)
      , instr_xor  := BitVec.ofBool (isAr && (f3 == 4#3) && f7z)
      , instr_srl  := BitVec.ofBool (isAr && (f3 == 5#3) && f7z)
      , instr_sra  := BitVec.ofBool (isAr && (f3 == 5#3) && f7s)
      , instr_or   := BitVec.ofBool (isAr && (f3 == 6#3) && f7z)
      , instr_and  := BitVec.ofBool (isAr && (f3 == 7#3) && f7z) }
  , is_slli_srli_srai := BitVec.ofBool isSlliSrliSrai
  , is_jalr_addi_slti_sltiu_xori_ori_andi := BitVec.ofBool isJalrAluImm
  , decoded_imm := decImm }

/-- Pure Lean evaluator for `Decode.instrTrapFn` (`picorv32.v` lines 734-740). -/
@[expose] def instrTrapEval (d : PicoDecState) : BitVec 1 :=
  let fl := d.flow; let m := d.mem; let ai := d.aluImm; let ar := d.aluReg
  let anyFlow :=
    (fl.instr_lui != 0#1) || (fl.instr_auipc != 0#1) || (fl.instr_jal != 0#1) ||
    (fl.instr_jalr != 0#1) || (fl.instr_beq != 0#1) || (fl.instr_bne != 0#1) ||
    (fl.instr_blt != 0#1) || (fl.instr_bge != 0#1) || (fl.instr_bltu != 0#1) ||
    (fl.instr_bgeu != 0#1) || (fl.instr_fence != 0#1)
  let anyMem :=
    (m.instr_lb != 0#1) || (m.instr_lh != 0#1) || (m.instr_lw != 0#1) ||
    (m.instr_lbu != 0#1) || (m.instr_lhu != 0#1) ||
    (m.instr_sb != 0#1) || (m.instr_sh != 0#1) || (m.instr_sw != 0#1)
  let anyAi :=
    (ai.instr_addi != 0#1) || (ai.instr_slti != 0#1) || (ai.instr_sltiu != 0#1) ||
    (ai.instr_xori != 0#1) || (ai.instr_ori != 0#1) || (ai.instr_andi != 0#1) ||
    (ai.instr_slli != 0#1) || (ai.instr_srli != 0#1) || (ai.instr_srai != 0#1)
  let anyAr :=
    (ar.instr_add != 0#1) || (ar.instr_sub != 0#1) || (ar.instr_sll != 0#1) ||
    (ar.instr_slt != 0#1) || (ar.instr_sltu != 0#1) || (ar.instr_xor != 0#1) ||
    (ar.instr_srl != 0#1) || (ar.instr_sra != 0#1) || (ar.instr_or != 0#1) ||
    (ar.instr_and != 0#1)
  BitVec.ofBool (!(anyFlow || anyMem || anyAi || anyAr))

/-- Pure Lean evaluator for `Decode.stepDecodeFn` (`picorv32.v` lines 913-1222). -/
@[expose] noncomputable def stepDecodeEval (inp : StepDecodeIn) : StepDecodeOut :=
  let rstn := inp.resetn != 0#1
  let d := inp.dec
  let fl := d.flow; let m := d.mem; let ai := d.aluImm; let ar := d.aluReg; let cl := d.cls
  let trig1 := inp.mem_do_rinst_done != 0#1
  let trig2 := (d.decoder_trigger != 0#1) && !(d.decoder_pseudo_trigger != 0#1)
  let s1 := decodeStage1Eval inp.mem_rdata_latched
  let s2 := decodeStage2Eval { dec := d, mem_rdata_q := inp.mem_rdata_q }
  let drvLuiAuipcJal :=
    BitVec.ofBool ((fl.instr_lui != 0#1) || (fl.instr_auipc != 0#1) || (fl.instr_jal != 0#1))
  let drvAddSub :=
    BitVec.ofBool ((fl.instr_lui != 0#1) || (fl.instr_auipc != 0#1) || (fl.instr_jal != 0#1) ||
      (fl.instr_jalr != 0#1) || (ai.instr_addi != 0#1) || (ar.instr_add != 0#1) ||
      (ar.instr_sub != 0#1))
  let drvSlt :=
    BitVec.ofBool ((ai.instr_slti != 0#1) || (fl.instr_blt != 0#1) || (ar.instr_slt != 0#1))
  let drvSltu :=
    BitVec.ofBool ((ai.instr_sltiu != 0#1) || (fl.instr_bltu != 0#1) || (ar.instr_sltu != 0#1))
  let drvLbuLhuLw :=
    BitVec.ofBool ((m.instr_lbu != 0#1) || (m.instr_lhu != 0#1) || (m.instr_lw != 0#1))
  let drvCompare :=
    BitVec.ofBool ((cl.is_beq_bne_blt_bge_bltu_bgeu != 0#1) || (ai.instr_slti != 0#1) ||
      (ar.instr_slt != 0#1) || (ai.instr_sltiu != 0#1) || (ar.instr_sltu != 0#1))
  let flNext : PicoInstrFlow :=
    { instr_lui   := if trig1 then s1.instr_lui else fl.instr_lui
    , instr_auipc := if trig1 then s1.instr_auipc else fl.instr_auipc
    , instr_jal   := if trig1 then s1.instr_jal else fl.instr_jal
    , instr_jalr  := if trig1 then s1.instr_jalr else fl.instr_jalr
    , instr_beq   := if !rstn then 0#1 else if trig2 then s2.instr_beq else fl.instr_beq
    , instr_bne   := if !rstn then 0#1 else if trig2 then s2.instr_bne else fl.instr_bne
    , instr_blt   := if !rstn then 0#1 else if trig2 then s2.instr_blt else fl.instr_blt
    , instr_bge   := if !rstn then 0#1 else if trig2 then s2.instr_bge else fl.instr_bge
    , instr_bltu  := if !rstn then 0#1 else if trig2 then s2.instr_bltu else fl.instr_bltu
    , instr_bgeu  := if !rstn then 0#1 else if trig2 then s2.instr_bgeu else fl.instr_bgeu
    , instr_ecall_ebreak := if trig2 then s2.instr_ecall_ebreak else fl.instr_ecall_ebreak
    , instr_fence := if !rstn then 0#1 else if trig2 then s2.instr_fence else fl.instr_fence }
  let memNext : PicoInstrMem := if trig2 then s2.mem else m
  let s2Ai := s2.aluImm
  let aiNext : PicoInstrAluImm :=
    { instr_addi  := if !rstn then 0#1 else if trig2 then s2Ai.instr_addi else ai.instr_addi
    , instr_slti  := if !rstn then 0#1 else if trig2 then s2Ai.instr_slti else ai.instr_slti
    , instr_sltiu := if !rstn then 0#1 else if trig2 then s2Ai.instr_sltiu else ai.instr_sltiu
    , instr_xori  := if !rstn then 0#1 else if trig2 then s2Ai.instr_xori else ai.instr_xori
    , instr_ori   := if !rstn then 0#1 else if trig2 then s2Ai.instr_ori else ai.instr_ori
    , instr_andi  := if !rstn then 0#1 else if trig2 then s2Ai.instr_andi else ai.instr_andi
    , instr_slli  := if trig2 then s2Ai.instr_slli else ai.instr_slli
    , instr_srli  := if trig2 then s2Ai.instr_srli else ai.instr_srli
    , instr_srai  := if trig2 then s2Ai.instr_srai else ai.instr_srai }
  let zeroAr : PicoInstrAluReg :=
    { instr_add := 0#1, instr_sub := 0#1, instr_sll := 0#1, instr_slt := 0#1
    , instr_sltu := 0#1, instr_xor := 0#1, instr_srl := 0#1, instr_sra := 0#1
    , instr_or := 0#1, instr_and := 0#1 }
  let arNext : PicoInstrAluReg := if !rstn then zeroAr else if trig2 then s2.aluReg else ar
  let clsNext : PicoClassFlags :=
    { is_lui_auipc_jal := drvLuiAuipcJal
    , is_lb_lh_lw_lbu_lhu := if trig1 then s1.is_lb_lh_lw_lbu_lhu else cl.is_lb_lh_lw_lbu_lhu
    , is_slli_srli_srai := if trig2 then s2.is_slli_srli_srai else cl.is_slli_srli_srai
    , is_jalr_addi_slti_sltiu_xori_ori_andi :=
        if trig2 then s2.is_jalr_addi_slti_sltiu_xori_ori_andi
        else cl.is_jalr_addi_slti_sltiu_xori_ori_andi
    , is_sb_sh_sw := if trig1 then s1.is_sb_sh_sw else cl.is_sb_sh_sw
    , is_lui_auipc_jal_jalr_addi_add_sub := if trig2 then 0#1 else drvAddSub
    , is_slti_blt_slt := drvSlt
    , is_sltiu_bltu_sltu := drvSltu
    , is_beq_bne_blt_bge_bltu_bgeu :=
        if !rstn then 0#1
        else if trig1 then s1.is_beq_bne_blt_bge_bltu_bgeu
        else cl.is_beq_bne_blt_bge_bltu_bgeu
    , is_lbu_lhu_lw := drvLbuLhuLw
    , is_alu_reg_imm := if trig1 then s1.is_alu_reg_imm else cl.is_alu_reg_imm
    , is_alu_reg_reg := if trig1 then s1.is_alu_reg_reg else cl.is_alu_reg_reg
    , is_compare := if !rstn then 0#1 else if trig2 then 0#1 else drvCompare }
  let decNext : PicoDecState :=
    { decoded_rd := if trig1 then s1.decoded_rd else d.decoded_rd
    , decoded_rs1 := if trig1 then s1.decoded_rs1 else d.decoded_rs1
    , decoded_rs2 := if trig1 then s1.decoded_rs2 else d.decoded_rs2
    , decoded_imm := if trig2 then s2.decoded_imm else d.decoded_imm
    , decoded_imm_j_hi := if trig1 then s1.decoded_imm_j_hi else d.decoded_imm_j_hi
    , decoder_trigger := inp.next_decoder_trigger
    , decoder_pseudo_trigger := inp.next_decoder_pseudo
    , compressed_instr := if trig1 then s1.compressed_instr else d.compressed_instr
    , flow := flNext
    , mem := memNext
    , aluImm := aiNext
    , aluReg := arNext
    , cls := clsNext }
  let pcpiInsnNext := if trig2 then inp.mem_rdata_q else inp.pcpi_insn
  { dec := decNext, pcpi_insn := pcpiInsnNext }

/-! ## 2. Exact `evalQFns` Equivalence Bridges (`<= std3`) -/

private theorem bv1_and_eq_ofBool (a b : BitVec 1) :
    (a &&& b) = BitVec.ofBool ((a != 0#1) && (b != 0#1)) := by
  revert a b; decide

private theorem bv1_or_eq_ofBool (a b : BitVec 1) :
    (a ||| b) = BitVec.ofBool ((a != 0#1) || (b != 0#1)) := by
  revert a b; decide

private theorem bv1_ofBool_ne_zero (b : Bool) :
    (BitVec.ofBool b != 0#1) = b := by
  cases b <;> decide

private theorem bv1_ite_ofBool (c : Bool) (a b : Bool) :
    (if c = true then BitVec.ofBool a else BitVec.ofBool b) =
      BitVec.ofBool (if c = true then a else b) := by
  cases c <;> rfl

private theorem bv1_ite_zero_ofBool (c : Bool) (b : Bool) :
    (if c = true then (0#1 : BitVec 1) else BitVec.ofBool b) =
      BitVec.ofBool (if c = true then false else b) := by
  cases c <;> rfl

private theorem bv_not_beq_eq_bne {w : Nat} (a b : BitVec w) :
    (!(a == b)) = (a != b) := rfl

private theorem bv1_not_ne_zero (a : BitVec 1) :
    (a == 0#1) = !(a != 0#1) := by
  revert a; decide

/-- Exact bridge between `evalQFns Decode.expandRvcMemFn` and `expandRvcMemEval`. -/
theorem evalQFns_expandRvcMemFn (inp : ExpandRvcMemIn) :
    evalQFns Decode.expandRvcMemFn inp.toQ = expandRvcMemEval inp := by
  rcases inp with ⟨cur, m, xfer, md, mi⟩
  dsimp only [evalQFns, Decode.expandRvcMemFn, Decode.expandRvcMem, expandRvcMemEval,
    ExpandRvcMemIn.toQ, ExpandRvcMemIn.qtype,
    QFns.interp, QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp,
    QPath.get, QPath.upd, QPath.plug, QType.structGetAt, QType.structUpdAt,
    QType.default, QType.defaultStruct, QType.interp, QExpr.bfalse, QExpr.btrue]
  simp only [bv1_and_eq_ofBool, bv1_or_eq_ofBool, bv1_ofBool_ne_zero, bv1_not_ne_zero,
    BitVec.cast_eq, Bool.and_assoc, bv_not_beq_eq_bne]
  rfl

/-- Exact bridge between `evalQFns Decode.decodeStage1Fn` and `decodeStage1Eval`. -/
theorem evalQFns_decodeStage1Fn (m : BitVec 32) :
    evalQFns Decode.decodeStage1Fn m = (decodeStage1Eval m).toQ := by
  dsimp only [evalQFns, Decode.decodeStage1Fn, Decode.decodeStage1, decodeStage1Eval,
    DecodeStage1Out.toQ, DecodeStage1Out.qtype,
    QFns.interp, QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp,
    QPath.get, QPath.upd, QPath.plug, QType.structGetAt, QType.structUpdAt,
    QType.default, QType.defaultStruct, QType.interp, QExpr.bfalse, QExpr.btrue]
  simp only [bv1_and_eq_ofBool, bv1_or_eq_ofBool, bv1_ofBool_ne_zero, bv1_not_ne_zero,
    bv1_ite_ofBool, bv1_ite_zero_ofBool, BitVec.cast_eq, Bool.and_assoc, Bool.or_assoc,
    bv_not_beq_eq_bne]

/-- Exact bridge between `evalQFns Decode.decodeStage2Fn` and `decodeStage2Eval`. -/
theorem evalQFns_decodeStage2Fn (inp : DecodeStage2In) :
    evalQFns Decode.decodeStage2Fn inp.toQ = (decodeStage2Eval inp).toQ := by
  rcases inp with ⟨⟨rd, rs1, rs2, dimm, dimmj, dt, dpt, ci,
    ⟨fl1, fl2, fl3, fl4, fl5, fl6, fl7, fl8, fl9, fl10, fl11, fl12⟩,
    ⟨m1, m2, m3, m4, m5, m6, m7, m8⟩,
    ⟨ai1, ai2, ai3, ai4, ai5, ai6, ai7, ai8, ai9⟩,
    ⟨ar1, ar2, ar3, ar4, ar5, ar6, ar7, ar8, ar9, ar10⟩,
    ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13⟩⟩, mq⟩
  dsimp only [evalQFns, Decode.decodeStage2Fn, Decode.decodeStage2, decodeStage2Eval,
    DecodeStage2In.toQ, DecodeStage2Out.toQ, PicoDecState.toQ,
    PicoInstrFlow.toQ, PicoInstrMem.toQ, PicoInstrAluImm.toQ, PicoInstrAluReg.toQ,
    PicoClassFlags.toQ,
    DecodeStage2In.qtype, DecodeStage2Out.qtype, PicoDecState.qtype,
    PicoInstrFlow.qtype, PicoInstrMem.qtype, PicoInstrAluImm.qtype, PicoInstrAluReg.qtype,
    PicoClassFlags.qtype,
    QFns.interp, QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp,
    QPath.get, QPath.upd, QPath.plug, QType.structGetAt, QType.structUpdAt,
    QType.default, QType.defaultStruct, QType.interp, QExpr.bfalse, QExpr.btrue]
  simp only [bv1_and_eq_ofBool, bv1_or_eq_ofBool, bv1_ofBool_ne_zero,
    BitVec.cast_eq, Bool.and_assoc, Bool.or_assoc]
  rfl

/-- Exact bridge between `evalQFns Decode.instrTrapFn` and `instrTrapEval`. -/
theorem evalQFns_instrTrapFn (d : PicoDecState) :
    evalQFns Decode.instrTrapFn d.toQ = instrTrapEval d := by
  rcases d with ⟨rd, rs1, rs2, dimm, dimmj, dt, dpt, ci,
    ⟨fl1, fl2, fl3, fl4, fl5, fl6, fl7, fl8, fl9, fl10, fl11, fl12⟩,
    ⟨m1, m2, m3, m4, m5, m6, m7, m8⟩,
    ⟨ai1, ai2, ai3, ai4, ai5, ai6, ai7, ai8, ai9⟩,
    ⟨ar1, ar2, ar3, ar4, ar5, ar6, ar7, ar8, ar9, ar10⟩,
    ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13⟩⟩
  dsimp only [evalQFns, Decode.instrTrapFn, Decode.instrTrap, instrTrapEval,
    PicoDecState.toQ, PicoInstrFlow.toQ, PicoInstrMem.toQ, PicoInstrAluImm.toQ,
    PicoInstrAluReg.toQ, PicoClassFlags.toQ,
    PicoDecState.qtype, PicoInstrFlow.qtype, PicoInstrMem.qtype, PicoInstrAluImm.qtype,
    PicoInstrAluReg.qtype, PicoClassFlags.qtype,
    QFns.interp, QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp,
    QPath.get, QPath.upd, QPath.plug, QType.structGetAt, QType.structUpdAt,
    QType.default, QType.defaultStruct, QType.interp, QExpr.bfalse, QExpr.btrue]
  simp only [bv1_or_eq_ofBool, bv1_ofBool_ne_zero, bv1_not_ne_zero, Bool.or_assoc]

/-- Exact bridge between `evalQFns Decode.stepDecodeFn` and `stepDecodeEval`. -/
theorem evalQFns_stepDecodeFn (inp : StepDecodeIn) :
    evalQFns Decode.stepDecodeFn inp.toQ = (stepDecodeEval inp).toQ := by
  rcases inp with ⟨rstn, dec, pcpi, mq, ml, mr, ndt, ndp⟩
  unfold evalQFns Decode.stepDecodeFn
  rw [bindQFns_interp, bindQFns_interp]
  have hs1 : (Decode.decodeStage1Fn QType.interp QType.interpFn).interp ml =
      (decodeStage1Eval ml).toQ := evalQFns_decodeStage1Fn ml
  have hs2 : (Decode.decodeStage2Fn QType.interp QType.interpFn).interp
      ({ dec := dec, mem_rdata_q := mq : DecodeStage2In }).toQ =
      (decodeStage2Eval { dec := dec, mem_rdata_q := mq }).toQ :=
    evalQFns_decodeStage2Fn { dec := dec, mem_rdata_q := mq }
  simp only [QFns.interp, QEExpr.interp, QExpr.interp, QPath.get, QPath.upd, QPath.plug,
    QType.structGetAt, QType.structUpdAt, QType.default, QType.defaultStruct,
    StepDecodeIn.toQ, DecodeStage2In.toQ, DecodeStage2In.qtype] at hs2 ⊢
  rw [hs1, hs2]
  dsimp only [stepDecodeEval]
  generalize decodeStage1Eval ml = s1
  generalize decodeStage2Eval { dec := dec, mem_rdata_q := mq } = s2
  rcases dec with ⟨rd, rs1, rs2, dimm, dimmj, dt, dpt, ci,
    ⟨fl1, fl2, fl3, fl4, fl5, fl6, fl7, fl8, fl9, fl10, fl11, fl12⟩,
    ⟨m1, m2, m3, m4, m5, m6, m7, m8⟩,
    ⟨ai1, ai2, ai3, ai4, ai5, ai6, ai7, ai8, ai9⟩,
    ⟨ar1, ar2, ar3, ar4, ar5, ar6, ar7, ar8, ar9, ar10⟩,
    ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13⟩⟩
  rcases s1 with ⟨s1_1, s1_2, s1_3, s1_4, s1_5, s1_6, s1_7, s1_8, s1_9,
    s1_10, s1_11, s1_12, s1_13, s1_14⟩
  rcases s2 with ⟨s2_1, s2_2, s2_3, s2_4, s2_5, s2_6, s2_7, s2_8,
    ⟨sm1, sm2, sm3, sm4, sm5, sm6, sm7, sm8⟩,
    ⟨sai1, sai2, sai3, sai4, sai5, sai6, sai7, sai8, sai9⟩,
    ⟨sar1, sar2, sar3, sar4, sar5, sar6, sar7, sar8, sar9, sar10⟩,
    s2_9, s2_10, s2_11⟩
  dsimp only [StepDecodeOut.toQ, DecodeStage1Out.toQ, DecodeStage2Out.toQ,
    PicoDecState.toQ, PicoInstrFlow.toQ, PicoInstrMem.toQ, PicoInstrAluImm.toQ,
    PicoInstrAluReg.toQ, PicoClassFlags.toQ,
    StepDecodeOut.qtype, DecodeStage1Out.qtype, DecodeStage2Out.qtype,
    PicoDecState.qtype, PicoInstrFlow.qtype, PicoInstrMem.qtype, PicoInstrAluImm.qtype,
    PicoInstrAluReg.qtype, PicoClassFlags.qtype,
    QUnop.interp, QBinop.interp, QPath.get, QPath.upd, QPath.plug,
    QType.structGetAt, QType.structUpdAt, QType.default, QType.defaultStruct,
    QType.interp, QExpr.bfalse, QExpr.btrue]
  simp only [QExpr.interp, bv1_and_eq_ofBool, bv1_or_eq_ofBool, bv1_ofBool_ne_zero,
    bv1_not_ne_zero, Bool.or_assoc]
  cases _ : (rstn != 0#1) <;> cases _ : (dt != 0#1 && !dpt != 0#1) <;>
    (simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, ite_true, ite_false]; rfl)

/-! ## 3. Canonical Two-Stage + Derived Decoder States (`picoDecodeAll`) -/

/-- Default zero-initialized `PicoDecState` (used as clean base for canonical stage states). -/
@[expose] def zeroDecState : PicoDecState :=
  { decoded_rd := 0#5, decoded_rs1 := 0#5, decoded_rs2 := 0#5
  , decoded_imm := 0#32, decoded_imm_j_hi := 0#31
  , decoder_trigger := 0#1, decoder_pseudo_trigger := 0#1, compressed_instr := 0#1
  , flow := { instr_lui := 0#1, instr_auipc := 0#1, instr_jal := 0#1, instr_jalr := 0#1
            , instr_beq := 0#1, instr_bne := 0#1, instr_blt := 0#1, instr_bge := 0#1
            , instr_bltu := 0#1, instr_bgeu := 0#1, instr_ecall_ebreak := 0#1
            , instr_fence := 0#1 }
  , mem := { instr_lb := 0#1, instr_lh := 0#1, instr_lw := 0#1, instr_lbu := 0#1
           , instr_lhu := 0#1, instr_sb := 0#1, instr_sh := 0#1, instr_sw := 0#1 }
  , aluImm := { instr_addi := 0#1, instr_slti := 0#1, instr_sltiu := 0#1, instr_xori := 0#1
              , instr_ori := 0#1, instr_andi := 0#1, instr_slli := 0#1, instr_srli := 0#1
              , instr_srai := 0#1 }
  , aluReg := { instr_add := 0#1, instr_sub := 0#1, instr_sll := 0#1, instr_slt := 0#1
              , instr_sltu := 0#1, instr_xor := 0#1, instr_srl := 0#1, instr_sra := 0#1
              , instr_or := 0#1, instr_and := 0#1 }
  , cls := { is_lui_auipc_jal := 0#1, is_lb_lh_lw_lbu_lhu := 0#1, is_slli_srli_srai := 0#1
           , is_jalr_addi_slti_sltiu_xori_ori_andi := 0#1, is_sb_sh_sw := 0#1
           , is_lui_auipc_jal_jalr_addi_add_sub := 0#1, is_slti_blt_slt := 0#1
           , is_sltiu_bltu_sltu := 0#1, is_beq_bne_blt_bge_bltu_bgeu := 0#1
           , is_lbu_lhu_lw := 0#1, is_alu_reg_imm := 0#1, is_alu_reg_reg := 0#1
           , is_compare := 0#1 } }

/-- Canonical `PicoDecState` immediately after Stage-1 decode of fetched word `m`. -/
@[expose] noncomputable def picoDecAfterS1 (m : BitVec 32) : PicoDecState :=
  (stepDecodeEval
    { resetn := 1#1, dec := zeroDecState, pcpi_insn := 0#32
    , mem_rdata_q := 0#32, mem_rdata_latched := m
    , mem_do_rinst_done := 1#1, next_decoder_trigger := 1#1, next_decoder_pseudo := 0#1 }).dec

/-- Canonical `PicoDecState` immediately after Stage-2 decode of fetched word `m`
(entering `cpu_state_ld_rs1`: all Stage-1, Stage-2, and `is_lui_auipc_jal` flags ready). -/
@[expose] noncomputable def picoDecAfterS2 (m : BitVec 32) : PicoDecState :=
  (stepDecodeEval
    { resetn := 1#1, dec := picoDecAfterS1 m, pcpi_insn := 0#32
    , mem_rdata_q := picoExpandRvc m, mem_rdata_latched := 0#32
    , mem_do_rinst_done := 0#1, next_decoder_trigger := 0#1, next_decoder_pseudo := 0#1 }).dec

/-- Canonical `PicoDecState` after derived-class-flag propagation (entering `exec`/`ldmem`/`stmem`:
all Stage-1, Stage-2, and derived class flags ready). -/
@[expose] noncomputable def picoDecodeAll (m : BitVec 32) : PicoDecState :=
  (stepDecodeEval
    { resetn := 1#1, dec := picoDecAfterS2 m, pcpi_insn := picoExpandRvc m
    , mem_rdata_q := picoExpandRvc m, mem_rdata_latched := 0#32
    , mem_do_rinst_done := 0#1, next_decoder_trigger := 0#1, next_decoder_pseudo := 0#1 }).dec

/-- Combinational `ren2Mask` driven by `Fsm.wbComb` (`picorv32.v` lines 1462-1465). -/
@[expose] def picoRen2 (d : PicoDecState) : Bool :=
  let cl := d.cls
  !(cl.is_slli_srli_srai != 0#1) &&
  !(cl.is_jalr_addi_slti_sltiu_xori_ori_andi != 0#1) &&
  !(cl.is_lui_auipc_jal != 0#1) &&
  !(cl.is_lb_lh_lw_lbu_lhu != 0#1)

/-- Structural agreement on the Stage-1 decoder fields (all fields read by Stage-2 and `fetch`). -/
@[expose] def DecStage1Agrees (d : PicoDecState) (m : BitVec 32) : Prop :=
  let s1 := decodeStage1Eval m
  d.flow.instr_lui = s1.instr_lui ∧
  d.flow.instr_auipc = s1.instr_auipc ∧
  d.flow.instr_jal = s1.instr_jal ∧
  d.flow.instr_jalr = s1.instr_jalr ∧
  d.cls.is_beq_bne_blt_bge_bltu_bgeu = s1.is_beq_bne_blt_bge_bltu_bgeu ∧
  d.cls.is_lb_lh_lw_lbu_lhu = s1.is_lb_lh_lw_lbu_lhu ∧
  d.cls.is_sb_sh_sw = s1.is_sb_sh_sw ∧
  d.cls.is_alu_reg_imm = s1.is_alu_reg_imm ∧
  d.cls.is_alu_reg_reg = s1.is_alu_reg_reg ∧
  d.decoded_imm_j_hi = s1.decoded_imm_j_hi ∧
  d.decoded_rd = s1.decoded_rd ∧
  d.decoded_rs1 = s1.decoded_rs1 ∧
  d.decoded_rs2 = s1.decoded_rs2 ∧
  d.compressed_instr = s1.compressed_instr

/-- Structural agreement on Stage-1 + Stage-2 + `is_lui_auipc_jal` fields (entering `ld_rs1`). -/
@[expose] def DecStage2Agrees (d : PicoDecState) (m : BitVec 32) : Prop :=
  let ref := picoDecAfterS2 m
  d.decoded_rd = ref.decoded_rd ∧
  d.decoded_rs1 = ref.decoded_rs1 ∧
  d.decoded_rs2 = ref.decoded_rs2 ∧
  d.decoded_imm = ref.decoded_imm ∧
  d.decoded_imm_j_hi = ref.decoded_imm_j_hi ∧
  d.compressed_instr = ref.compressed_instr ∧
  d.flow = ref.flow ∧
  d.mem = ref.mem ∧
  d.aluImm = ref.aluImm ∧
  d.aluReg = ref.aluReg ∧
  d.cls.is_lui_auipc_jal = ref.cls.is_lui_auipc_jal ∧
  d.cls.is_lb_lh_lw_lbu_lhu = ref.cls.is_lb_lh_lw_lbu_lhu ∧
  d.cls.is_slli_srli_srai = ref.cls.is_slli_srli_srai ∧
  d.cls.is_jalr_addi_slti_sltiu_xori_ori_andi = ref.cls.is_jalr_addi_slti_sltiu_xori_ori_andi ∧
  d.cls.is_sb_sh_sw = ref.cls.is_sb_sh_sw ∧
  d.cls.is_beq_bne_blt_bge_bltu_bgeu = ref.cls.is_beq_bne_blt_bge_bltu_bgeu ∧
  d.cls.is_alu_reg_imm = ref.cls.is_alu_reg_imm ∧
  d.cls.is_alu_reg_reg = ref.cls.is_alu_reg_reg

/-- Structural agreement on all decoded flags (excluding `decoder_trigger` /
`decoder_pseudo_trigger`), ready for `exec` / `ldmem` / `stmem`. -/
@[expose] def DecAllAgrees (d : PicoDecState) (m : BitVec 32) : Prop :=
  let ref := picoDecodeAll m
  d.decoded_rd = ref.decoded_rd ∧
  d.decoded_rs1 = ref.decoded_rs1 ∧
  d.decoded_rs2 = ref.decoded_rs2 ∧
  d.decoded_imm = ref.decoded_imm ∧
  d.decoded_imm_j_hi = ref.decoded_imm_j_hi ∧
  d.compressed_instr = ref.compressed_instr ∧
  d.flow = ref.flow ∧
  d.mem = ref.mem ∧
  d.aluImm = ref.aluImm ∧
  d.aluReg = ref.aluReg ∧
  d.cls = ref.cls

/-- Running `stepDecodeEval` with `resetn = 1` and `trig1 = 1` produces `DecStage1Agrees`. -/
theorem stepDecodeEval_stage1_agrees (inp : StepDecodeIn)
    (hrst : inp.resetn = 1#1) (ht1 : inp.mem_do_rinst_done = 1#1) :
    DecStage1Agrees (stepDecodeEval inp).dec inp.mem_rdata_latched := by
  simp only [DecStage1Agrees, stepDecodeEval, hrst, ht1]
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- `decodeStage2Eval` depends only on the Stage-1 fields of `inp.dec`. -/
theorem decodeStage2Eval_of_stage1 {d : PicoDecState} {m mq : BitVec 32}
    (h1 : DecStage1Agrees d m) :
    decodeStage2Eval { dec := d, mem_rdata_q := mq } =
      decodeStage2Eval { dec := picoDecAfterS1 m, mem_rdata_q := mq } := by
  rcases h1 with ⟨h_lui, h_auipc, h_jal, h_jalr, h_br, h_ld, h_st, h_ai, h_ar, h_immj, _⟩
  simp only [decodeStage2Eval, picoDecAfterS1, stepDecodeEval,
    h_lui, h_auipc, h_jal, h_jalr, h_br, h_ld, h_st, h_ai, h_ar, h_immj]
  rfl

/-- Running `stepDecodeEval` with `resetn = 1`, `trig1 = 0`, `trig2 = 1`, and
`mem_rdata_q = picoExpandRvc m` from any `DecStage1Agrees d m` produces `DecStage2Agrees`
and latches `pcpi_insn = picoExpandRvc m`. -/
theorem stepDecodeEval_stage2_agrees (inp : StepDecodeIn) (m : BitVec 32)
    (hrst : inp.resetn = 1#1) (ht1 : inp.mem_do_rinst_done = 0#1)
    (hdt : inp.dec.decoder_trigger = 1#1) (hdpt : inp.dec.decoder_pseudo_trigger = 0#1)
    (h1 : DecStage1Agrees inp.dec m) (hmq : inp.mem_rdata_q = picoExpandRvc m) :
    DecStage2Agrees (stepDecodeEval inp).dec m ∧
    (stepDecodeEval inp).pcpi_insn = picoExpandRvc m := by
  have hs2 := decodeStage2Eval_of_stage1 (mq := picoExpandRvc m) h1
  rcases h1 with ⟨h_lui, h_auipc, h_jal, h_jalr, h_br, h_ld, h_st, h_ai, h_ar,
    h_immj, h_rd, h_rs1, h_rs2, h_ci⟩
  constructor
  · simp only [DecStage2Agrees, picoDecAfterS2, stepDecodeEval,
      hrst, ht1, hdt, hdpt, hmq]
    have hs1_dt : (picoDecAfterS1 m).decoder_trigger = 1#1 := rfl
    have hs1_dpt : (picoDecAfterS1 m).decoder_pseudo_trigger = 0#1 := rfl
    simp only [hs1_dt, hs1_dpt, hs2]
    refine ⟨h_rd, h_rs1, h_rs2, rfl, h_immj, h_ci, ?_, rfl, rfl, rfl, ?_, h_ld, rfl, rfl,
      h_st, h_br, h_ai, h_ar⟩
    · simp only [h_lui, h_auipc, h_jal, h_jalr, picoDecAfterS1, stepDecodeEval]
      rfl
    · simp only [h_lui, h_auipc, h_jal, picoDecAfterS1, stepDecodeEval]
      rfl
  · simp only [stepDecodeEval, hdt, hdpt, hmq]
    rfl

/-- Running `stepDecodeEval` with `resetn = 1`, `trig1 = 0`, `trig2 = 0` from any
`DecStage2Agrees d m` produces `DecAllAgrees d' m` (all derived flags populated) and preserves
`pcpi_insn`. -/
theorem stepDecodeEval_derived_agrees (inp : StepDecodeIn) (m : BitVec 32)
    (hrst : inp.resetn = 1#1) (ht1 : inp.mem_do_rinst_done = 0#1)
    (ht2 : inp.dec.decoder_trigger = 0#1 ∨ inp.dec.decoder_pseudo_trigger = 1#1)
    (h2 : DecStage2Agrees inp.dec m) :
    DecAllAgrees (stepDecodeEval inp).dec m ∧
    (stepDecodeEval inp).pcpi_insn = inp.pcpi_insn := by
  have ht2b : ((inp.dec.decoder_trigger != 0#1) && !(inp.dec.decoder_pseudo_trigger != 0#1)) =
    false := by
    rcases ht2 with h | h <;> simp [h]
  rcases h2 with ⟨h_rd, h_rs1, h_rs2, h_imm, h_immj, h_ci, h_fl, h_mem, h_ai, h_ar,
    _, h_ld, h_sh, h_ja, h_st, h_br, h_air, h_arr⟩
  constructor
  · simp only [DecAllAgrees, picoDecodeAll, stepDecodeEval, hrst, ht1, ht2b]
    have hs2_dt : (picoDecAfterS2 m).decoder_trigger = 0#1 := rfl
    simp only [hs2_dt]
    refine ⟨h_rd, h_rs1, h_rs2, h_imm, h_immj, h_ci, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [h_fl]; rfl
    · exact h_mem
    · simp only [h_ai]; rfl
    · exact h_ar
    · simp only [h_fl, h_mem, h_ai, h_ar, h_ld, h_sh, h_ja, h_st, h_br, h_air, h_arr]
      rfl
  · simp only [stepDecodeEval, ht2b]
    rfl

/-- `DecAllAgrees` implies `DecStage2Agrees` (in particular, holding `trig1 = trig2 = 0` is
idempotent once derived flags are populated). -/
theorem DecAllAgrees.toStage2 {d : PicoDecState} {m : BitVec 32}
    (ha : DecAllAgrees d m) : DecStage2Agrees d m := by
  rcases ha with ⟨h_rd, h_rs1, h_rs2, h_imm, h_immj, h_ci, h_fl, h_mem, h_ai, h_ar, h_cls⟩
  have hdt : (picoDecAfterS2 m).decoder_trigger = 0#1 := rfl
  have hfl_eq : (picoDecodeAll m).flow = (picoDecAfterS2 m).flow := by
    simp only [picoDecodeAll, stepDecodeEval, hdt]; rfl
  have hai_eq : (picoDecodeAll m).aluImm = (picoDecAfterS2 m).aluImm := by
    simp only [picoDecodeAll, stepDecodeEval, hdt]; rfl
  have hcls_eq :
      (picoDecodeAll m).cls.is_lui_auipc_jal = (picoDecAfterS2 m).cls.is_lui_auipc_jal ∧
      (picoDecodeAll m).cls.is_lb_lh_lw_lbu_lhu = (picoDecAfterS2 m).cls.is_lb_lh_lw_lbu_lhu ∧
      (picoDecodeAll m).cls.is_slli_srli_srai = (picoDecAfterS2 m).cls.is_slli_srli_srai ∧
      (picoDecodeAll m).cls.is_jalr_addi_slti_sltiu_xori_ori_andi =
        (picoDecAfterS2 m).cls.is_jalr_addi_slti_sltiu_xori_ori_andi ∧
      (picoDecodeAll m).cls.is_sb_sh_sw = (picoDecAfterS2 m).cls.is_sb_sh_sw ∧
      (picoDecodeAll m).cls.is_beq_bne_blt_bge_bltu_bgeu =
        (picoDecAfterS2 m).cls.is_beq_bne_blt_bge_bltu_bgeu ∧
      (picoDecodeAll m).cls.is_alu_reg_imm = (picoDecAfterS2 m).cls.is_alu_reg_imm ∧
      (picoDecodeAll m).cls.is_alu_reg_reg = (picoDecAfterS2 m).cls.is_alu_reg_reg := by
    have hdt1 : (picoDecAfterS1 m).decoder_trigger = 1#1 := rfl
    have hdpt1 : (picoDecAfterS1 m).decoder_pseudo_trigger = 0#1 := rfl
    simp only [picoDecodeAll, picoDecAfterS2, stepDecodeEval, hdt1, hdpt1]
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  rcases hcls_eq with ⟨hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8⟩
  refine ⟨h_rd, h_rs1, h_rs2, h_imm, h_immj, h_ci, h_fl.trans hfl_eq, h_mem,
    h_ai.trans hai_eq, h_ar, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [h_cls, hc1]
  · rw [h_cls, hc2]
  · rw [h_cls, hc3]
  · rw [h_cls, hc4]
  · rw [h_cls, hc5]
  · rw [h_cls, hc6]
  · rw [h_cls, hc7]
  · rw [h_cls, hc8]

/-- `instrTrapEval` and `picoRen2` already agree with `picoDecodeAll` at `DecStage2Agrees`
(so they are valid immediately upon entering `cpu_state_ld_rs1`). -/
theorem instrTrapEval_of_stage2 {d : PicoDecState} {m : BitVec 32}
    (h2 : DecStage2Agrees d m) :
    instrTrapEval d = instrTrapEval (picoDecodeAll m) := by
  have hdt : (picoDecAfterS2 m).decoder_trigger = 0#1 := rfl
  rcases h2 with ⟨_, _, _, _, _, _, h_fl, h_mem, h_ai, h_ar, _⟩
  simp only [instrTrapEval, h_fl, h_mem, h_ai, h_ar, picoDecodeAll, stepDecodeEval, hdt]
  rfl

theorem picoRen2_of_stage2 {d : PicoDecState} {m : BitVec 32}
    (h2 : DecStage2Agrees d m) :
    picoRen2 d = picoRen2 (picoDecodeAll m) := by
  have hdt1 : (picoDecAfterS1 m).decoder_trigger = 1#1 := rfl
  have hdpt1 : (picoDecAfterS1 m).decoder_pseudo_trigger = 0#1 := rfl
  rcases h2 with ⟨_, _, _, _, _, _, _, _, _, _, h_lui, h_ld, h_sh, h_ja, _⟩
  simp only [picoRen2, h_lui, h_ld, h_sh, h_ja, picoDecodeAll, picoDecAfterS2, stepDecodeEval,
    hdt1, hdpt1]
  rfl

/-- Direct closed-form Stage-2 + derived-flags record built from `(s1, mq)` with zero dead
`if trig1` / `if !rstn` branches (fast kernel reduction in `PicoDecodeBridge32/16`). -/
@[expose] def picoDecodeDirect (s1 : DecodeStage1Out) (mq : BitVec 32) : PicoDecState :=
  let op := mq.extractLsb' 0 7
  let f3 := mq.extractLsb' 12 3
  let f7 := mq.extractLsb' 25 7
  let f7z := f7 == 0#7
  let f7s := f7 == 0x20#7
  let isBr := s1.is_beq_bne_blt_bge_bltu_bgeu != 0#1
  let isLd := s1.is_lb_lh_lw_lbu_lhu != 0#1
  let isSt := s1.is_sb_sh_sw != 0#1
  let isAi := s1.is_alu_reg_imm != 0#1
  let isAr := s1.is_alu_reg_reg != 0#1
  let iSlli := isAi && (f3 == 1#3) && f7z
  let iSrli := isAi && (f3 == 5#3) && f7z
  let iSrai := isAi && (f3 == 5#3) && f7s
  let iEcallEbreak :=
    ((op == 0x73#7) && (mq.extractLsb' 21 11 == 0#11) && (mq.extractLsb' 7 13 == 0#13)) ||
    (mq.extractLsb' 0 16 == 0x9002#16)
  let iFence := (op == 0x0f#7) && (f3 == 0#3)
  let isSlliSrliSrai := iSlli || iSrli || iSrai
  let isJalrAluImm :=
    (s1.instr_jalr != 0#1) ||
    (isAi && ((f3 == 0#3) || (f3 == 2#3) || (f3 == 3#3) ||
              (f3 == 4#3) || (f3 == 6#3) || (f3 == 7#3)))
  let immJ : BitVec 32 := (s1.decoded_imm_j_hi ++ 0#1).cast (by decide)
  let immU : BitVec 32 := (mq.extractLsb' 12 20 ++ 0#12).cast (by decide)
  let immI : BitVec 32 := (mq.extractLsb' 20 12).signExtend 32
  let immB : BitVec 32 :=
    ((mq.extractLsb' 31 1 ++ (mq.extractLsb' 7 1 ++ (mq.extractLsb' 25 6 ++
      (mq.extractLsb' 8 4 ++ 0#1)))).cast (by decide) : BitVec 13).signExtend 32
  let immS : BitVec 32 :=
    ((mq.extractLsb' 25 7 ++ mq.extractLsb' 7 5).cast (by decide) : BitVec 12).signExtend 32
  let decImm :=
    if s1.instr_jal != 0#1 then immJ
    else if (s1.instr_lui != 0#1) || (s1.instr_auipc != 0#1) then immU
    else if (s1.instr_jalr != 0#1) || isLd || isAi then immI
    else if isBr then immB
    else if isSt then immS
    else 0#32
  let fl : PicoInstrFlow :=
    { instr_lui := s1.instr_lui, instr_auipc := s1.instr_auipc
    , instr_jal := s1.instr_jal, instr_jalr := s1.instr_jalr
    , instr_beq := BitVec.ofBool (isBr && (f3 == 0#3))
    , instr_bne := BitVec.ofBool (isBr && (f3 == 1#3))
    , instr_blt := BitVec.ofBool (isBr && (f3 == 4#3))
    , instr_bge := BitVec.ofBool (isBr && (f3 == 5#3))
    , instr_bltu := BitVec.ofBool (isBr && (f3 == 6#3))
    , instr_bgeu := BitVec.ofBool (isBr && (f3 == 7#3))
    , instr_ecall_ebreak := BitVec.ofBool iEcallEbreak
    , instr_fence := BitVec.ofBool iFence }
  let mem : PicoInstrMem :=
    { instr_lb  := BitVec.ofBool (isLd && (f3 == 0#3))
    , instr_lh  := BitVec.ofBool (isLd && (f3 == 1#3))
    , instr_lw  := BitVec.ofBool (isLd && (f3 == 2#3))
    , instr_lbu := BitVec.ofBool (isLd && (f3 == 4#3))
    , instr_lhu := BitVec.ofBool (isLd && (f3 == 5#3))
    , instr_sb  := BitVec.ofBool (isSt && (f3 == 0#3))
    , instr_sh  := BitVec.ofBool (isSt && (f3 == 1#3))
    , instr_sw  := BitVec.ofBool (isSt && (f3 == 2#3)) }
  let ai : PicoInstrAluImm :=
    { instr_addi  := BitVec.ofBool (isAi && (f3 == 0#3))
    , instr_slti  := BitVec.ofBool (isAi && (f3 == 2#3))
    , instr_sltiu := BitVec.ofBool (isAi && (f3 == 3#3))
    , instr_xori  := BitVec.ofBool (isAi && (f3 == 4#3))
    , instr_ori   := BitVec.ofBool (isAi && (f3 == 6#3))
    , instr_andi  := BitVec.ofBool (isAi && (f3 == 7#3))
    , instr_slli  := BitVec.ofBool iSlli
    , instr_srli  := BitVec.ofBool iSrli
    , instr_srai  := BitVec.ofBool iSrai }
  let ar : PicoInstrAluReg :=
    { instr_add  := BitVec.ofBool (isAr && (f3 == 0#3) && f7z)
    , instr_sub  := BitVec.ofBool (isAr && (f3 == 0#3) && f7s)
    , instr_sll  := BitVec.ofBool (isAr && (f3 == 1#3) && f7z)
    , instr_slt  := BitVec.ofBool (isAr && (f3 == 2#3) && f7z)
    , instr_sltu := BitVec.ofBool (isAr && (f3 == 3#3) && f7z)
    , instr_xor  := BitVec.ofBool (isAr && (f3 == 4#3) && f7z)
    , instr_srl  := BitVec.ofBool (isAr && (f3 == 5#3) && f7z)
    , instr_sra  := BitVec.ofBool (isAr && (f3 == 5#3) && f7s)
    , instr_or   := BitVec.ofBool (isAr && (f3 == 6#3) && f7z)
    , instr_and  := BitVec.ofBool (isAr && (f3 == 7#3) && f7z) }
  let cls : PicoClassFlags :=
    { is_lui_auipc_jal :=
        BitVec.ofBool ((s1.instr_lui != 0#1) || (s1.instr_auipc != 0#1) || (s1.instr_jal != 0#1))
    , is_lb_lh_lw_lbu_lhu := s1.is_lb_lh_lw_lbu_lhu
    , is_slli_srli_srai := BitVec.ofBool isSlliSrliSrai
    , is_jalr_addi_slti_sltiu_xori_ori_andi := BitVec.ofBool isJalrAluImm
    , is_sb_sh_sw := s1.is_sb_sh_sw
    , is_lui_auipc_jal_jalr_addi_add_sub :=
        BitVec.ofBool ((s1.instr_lui != 0#1) || (s1.instr_auipc != 0#1) || (s1.instr_jal != 0#1) ||
          (s1.instr_jalr != 0#1) || (isAi && (f3 == 0#3)) ||
          (isAr && (f3 == 0#3) && f7z) || (isAr && (f3 == 0#3) && f7s))
    , is_slti_blt_slt :=
        BitVec.ofBool ((isAi && (f3 == 2#3)) || (isBr && (f3 == 4#3)) ||
          (isAr && (f3 == 2#3) && f7z))
    , is_sltiu_bltu_sltu :=
        BitVec.ofBool ((isAi && (f3 == 3#3)) || (isBr && (f3 == 6#3)) ||
          (isAr && (f3 == 3#3) && f7z))
    , is_beq_bne_blt_bge_bltu_bgeu := s1.is_beq_bne_blt_bge_bltu_bgeu
    , is_lbu_lhu_lw :=
        BitVec.ofBool ((isLd && (f3 == 4#3)) || (isLd && (f3 == 5#3)) || (isLd && (f3 == 2#3)))
    , is_alu_reg_imm := s1.is_alu_reg_imm
    , is_alu_reg_reg := s1.is_alu_reg_reg
    , is_compare :=
        BitVec.ofBool (isBr || (isAi && (f3 == 2#3)) || (isAr && (f3 == 2#3) && f7z) ||
          (isAi && (f3 == 3#3)) || (isAr && (f3 == 3#3) && f7z)) }
  { decoded_rd := s1.decoded_rd
  , decoded_rs1 := s1.decoded_rs1
  , decoded_rs2 := s1.decoded_rs2
  , decoded_imm := decImm
  , decoded_imm_j_hi := s1.decoded_imm_j_hi
  , decoder_trigger := 0#1
  , decoder_pseudo_trigger := 0#1
  , compressed_instr := s1.compressed_instr
  , flow := fl
  , mem := mem
  , aluImm := ai
  , aluReg := ar
  , cls := cls }

/-- Exact closed-form collapse of `picoDecodeAll m` into `picoDecodeDirect (decodeStage1Eval m)
(picoExpandRvc m)`. -/
theorem picoDecodeAll_eq_direct (m : BitVec 32) :
    picoDecodeAll m = picoDecodeDirect (decodeStage1Eval m) (picoExpandRvc m) := by
  unfold picoDecodeAll picoDecAfterS2 picoDecAfterS1 stepDecodeEval decodeStage2Eval
    picoDecodeDirect
  generalize decodeStage1Eval m = s1
  generalize picoExpandRvc m = mq
  dsimp only
  simp only [Bao1x.Verify.QuartzSimp.bv1_one_ne_zero, Bao1x.Verify.QuartzSimp.bv1_zero_ne_zero,
    Bool.not_true, Bool.not_false, Bool.true_and, Bool.false_and, Bool.false_eq_true,
    ite_true, ite_false, bv1_ofBool_ne_zero]

end

end LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.CoreRefines
