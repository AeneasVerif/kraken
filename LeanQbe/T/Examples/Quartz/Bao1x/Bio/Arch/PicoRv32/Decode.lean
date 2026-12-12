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
# Baochip-1x BIO PicoRV32 Compressed Expander & Two-Stage Instruction Decoder
(`LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRv32.Decode`)

Faithful Quartz specification of the BIO-configured PicoRV32 instruction decoder and RV32C
decompressor (`picorv32.v` lines 486-600, 734-740, 913-1222):
- `expandRvcMem` / `expandRvcMemFn`: `mem_rdata_q` update with in-place RV32C bit-field expansion
  (lines 486-600).
- `decodeStage1` / `decodeStage1Fn`: stage-1 opcode/register/J-imm decode on
  `mem_do_rinst && mem_done`, including full RV32C quadrant 0/1/2 expansion (lines 921-1090).
- `decodeStage2` / `decodeStage2Fn`: stage-2 funct3/funct7/immediate decode on
  `decoder_trigger && !decoder_pseudo_trigger` (lines 1092-1189).
- `instrTrap` / `instrTrapFn`: combinational `instr_trap` predicate (`CATCH_ILLINSN = 1`,
  `WITH_PCPI = 1`, lines 734-740).
- `stepDecode` / `stepDecodeFn`: full single-cycle sequential update of `PicoDecState` +
  `pcpi_insn` including derived class-flag pipelining (lines 914-919) and synchronous `!resetn`
  clear (lines 1191-1221).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRv32.Decode

open LeanQbe.T.Examples.Quartz
open LeanQbe.T.Examples.Quartz.Elab
open LeanQbe.T.Examples.Quartz.Bao1x.Arch
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.FastWf
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRv32

public section

/-! ## 1. Decoder Sub-Function Port Records (`quartz_struct!`) -/

-- Inputs to `expandRvcMem` (`picorv32.v` lines 486-600).
quartz_struct! ExpandRvcMemIn where
  cur_rdata_q       : BitVec 32
  mem_rdata_latched : BitVec 32
  mem_xfer          : BitVec 1
  mem_done          : BitVec 1
  mem_do_inst       : BitVec 1  -- mem_do_prefetch || mem_do_rinst

-- Stage-1 decoded bundle produced when `mem_do_rinst && mem_done` (`picorv32.v` lines 921-1090).
quartz_struct! DecodeStage1Out where
  instr_lui                    : BitVec 1
  instr_auipc                  : BitVec 1
  instr_jal                    : BitVec 1
  instr_jalr                   : BitVec 1
  is_beq_bne_blt_bge_bltu_bgeu : BitVec 1
  is_lb_lh_lw_lbu_lhu          : BitVec 1
  is_sb_sh_sw                  : BitVec 1
  is_alu_reg_imm               : BitVec 1
  is_alu_reg_reg               : BitVec 1
  decoded_imm_j_hi             : BitVec 31
  decoded_rd                   : BitVec 5
  decoded_rs1                  : BitVec 5
  decoded_rs2                  : BitVec 5
  compressed_instr             : BitVec 1

-- Inputs to `decodeStage2` (`picorv32.v` lines 1092-1189).
quartz_struct! DecodeStage2In where
  dec         : PicoDecState
  mem_rdata_q : BitVec 32

-- Stage-2 decoded bundle produced when `decoder_trigger && !decoder_pseudo_trigger`.
quartz_struct! DecodeStage2Out where
  instr_beq                             : BitVec 1
  instr_bne                             : BitVec 1
  instr_blt                             : BitVec 1
  instr_bge                             : BitVec 1
  instr_bltu                            : BitVec 1
  instr_bgeu                            : BitVec 1
  instr_ecall_ebreak                    : BitVec 1
  instr_fence                           : BitVec 1
  mem                                   : PicoInstrMem
  aluImm                                : PicoInstrAluImm
  aluReg                                : PicoInstrAluReg
  is_slli_srli_srai                     : BitVec 1
  is_jalr_addi_slti_sltiu_xori_ori_andi : BitVec 1
  decoded_imm                           : BitVec 32

-- Inputs to `stepDecode` (`picorv32.v` lines 913-1222).
quartz_struct! StepDecodeIn where
  resetn                 : BitVec 1
  dec                    : PicoDecState
  pcpi_insn              : BitVec 32
  mem_rdata_q            : BitVec 32
  mem_rdata_latched      : BitVec 32
  mem_do_rinst_done      : BitVec 1  -- mem_do_rinst && mem_done
  next_decoder_trigger   : BitVec 1  -- computed in Block 5
  next_decoder_pseudo    : BitVec 1  -- computed in Block 5

-- Outputs of `stepDecode` (`decNext`, `pcpiInsnNext`).
quartz_struct! StepDecodeOut where
  dec       : PicoDecState
  pcpi_insn : BitVec 32

/-! ## 2. `mem_rdata_q` Update with In-Place RV32C Expansion (`picorv32.v` L486-600) -/

/-- Compute next `mem_rdata_q`, including in-place RV32C field expansion when
`mem_done && (mem_do_prefetch || mem_do_rinst)`. Mirrors `picorv32.v` lines 486-600 verbatim. -/
@[expose] def expandRvcMem {var fn}
    (inp : QExpr var fn ExpandRvcMemIn.qtype) : QEExpr var fn (.bits 32) :=
  (quartz|
    let inp := $inp
    let m := inp.mem_rdata_latched
    let base := if inp.mem_xfer then m else inp.cur_rdata_q
    let doExpand := inp.mem_done && inp.mem_do_inst
    let q  := m[1:0]
    let f3 := m[15:13]
    -- Precomputed compressed immediates
    let addi4Imm  := 0#2 ++ m[10:7] ++ m[12:11] ++ m[5] ++ m[6] ++ 0#2
    let lswImm    := 0#5 ++ m[5] ++ m[12:10] ++ m[6] ++ 0#2
    let ciImm     := sext(12, m[12] ++ m[6:2])
    let addi16Imm := sext(12, m[12] ++ m[4:3] ++ m[5] ++ m[2] ++ m[6] ++ 0#4)
    let cluiImm   := sext(20, m[12] ++ m[6:2])
    let cbImm12   := sext(12, m[12] ++ m[6:5] ++ m[2] ++ m[11:10] ++ m[4:3])
    let lwspImm   := 0#4 ++ m[3:2] ++ m[12] ++ m[6:4] ++ 0#2
    let swspImm   := 0#4 ++ m[8:7] ++ m[12:9] ++ 0#2
    -- Quadrant 0 (2'b00)
    let q0Val :=
      if f3 == 0#3 then addi4Imm ++ base[19:15] ++ 0#3 ++ base[11:0]
      else if f3 == 2#3 then lswImm ++ base[19:15] ++ 2#3 ++ base[11:0]
      else if f3 == 6#3 then
        lswImm[11:5] ++ base[24:15] ++ 2#3 ++ lswImm[4:0] ++ base[6:0]
      else base
    -- Quadrant 1 (2'b01)
    let q1AluF3 :=
      if m[6:5] == 0#2 then 0#3
      else if m[6:5] == 1#2 then 4#3
      else if m[6:5] == 2#2 then 6#3
      else 7#3
    let q1AluF7 := if m[6:5] == 0#2 then 0x20#7 else 0#7
    let q1F34 :=
      if m[11:10] == 0#2 then 0#7 ++ base[24:15] ++ 5#3 ++ base[11:0]
      else if m[11:10] == 1#2 then 0x20#7 ++ base[24:15] ++ 5#3 ++ base[11:0]
      else if m[11:10] == 2#2 then ciImm ++ base[19:15] ++ 7#3 ++ base[11:0]
      else if m[12:10] == 3#3 then q1AluF7 ++ base[24:15] ++ q1AluF3 ++ base[11:0]
      else base
    let q1BrF3 := if f3 == 6#3 then 0#3 else 1#3
    let q1Br :=
      cbImm12[11] ++ cbImm12[9:4] ++ base[24:15] ++ q1BrF3 ++
      cbImm12[3:0] ++ cbImm12[10] ++ base[6:0]
    let q1Val :=
      if (f3 == 0#3) || (f3 == 2#3) then ciImm ++ base[19:15] ++ 0#3 ++ base[11:0]
      else if f3 == 3#3 then
        if m[11:7] == 2#5 then addi16Imm ++ base[19:15] ++ 0#3 ++ base[11:0]
        else cluiImm ++ base[11:0]
      else if f3 == 4#3 then q1F34
      else if (f3 == 6#3) || (f3 == 7#3) then q1Br
      else base
    -- Quadrant 2 (2'b10)
    let m12 := m[12]; let rdZ := m[11:7] == 0#5; let rs2Z := m[6:2] == 0#5
    let q2F34 :=
      if !m12 && rs2Z then 0#12 ++ base[19:15] ++ 0#3 ++ base[11:0]
      else if !m12 && !rs2Z then 0#7 ++ base[24:15] ++ 0#3 ++ base[11:0]
      else if m12 && !rdZ && rs2Z then 0#12 ++ base[19:15] ++ 0#3 ++ base[11:0]
      else if m12 && !rs2Z then 0#7 ++ base[24:15] ++ 0#3 ++ base[11:0]
      else base
    let q2Val :=
      if f3 == 0#3 then 0#7 ++ base[24:15] ++ 1#3 ++ base[11:0]
      else if f3 == 2#3 then lwspImm ++ base[19:15] ++ 2#3 ++ base[11:0]
      else if f3 == 4#3 then q2F34
      else if f3 == 6#3 then
        swspImm[11:5] ++ base[24:15] ++ 2#3 ++ swspImm[4:0] ++ base[6:0]
      else base
    let expanded :=
      if q == 0#2 then q0Val
      else if q == 1#2 then q1Val
      else if q == 2#2 then q2Val
      else base
    if doExpand then expanded else base)

/-- Closed `QFns` wrapper for `expandRvcMem`. -/
@[expose] def expandRvcMemFn (var : QType → Type) (fn : QType → QType → Type) :
    QFns var fn ExpandRvcMemIn.qtype (.bits 32) :=
  (quartz|
    fn expand_rvc_mem (arg : ExpandRvcMemIn.qtype) : .bits 32 :=
      $(expandRvcMem (quartz| arg)))

theorem expandRvcMemFn_wf : QFns.Wf expandRvcMemFn :=
  QFns.wf_of_roundtrip _ (fun _ _ => rfl)

/-! ## 3. Stage-1 Instruction Decoder (`picorv32.v` L921-1090) -/

/-- Stage-1 decoder evaluated on `mem_rdata_latched` when `mem_do_rinst && mem_done`.
Handles both 32-bit RV32I/M words (`m[1:0] == 2'b11`) and 16-bit RV32C halfwords
(`m[1:0] != 2'b11`). Mirrors `picorv32.v` lines 921-1090 verbatim. -/
@[expose] def decodeStage1 {var fn}
    (mIn : QExpr var fn (.bits 32)) : QEExpr var fn DecodeStage1Out.qtype :=
  (quartz|
    let m := $mIn
    let q := m[1:0]
    let isCompr := q != 3#2
    -- 32-bit decode
    let op := m[6:0]; let f3_32 := m[14:12]
    let immJ32 := sext(31, m[31] ++ m[19:12] ++ m[20] ++ m[30:21])
    -- 16-bit compressed decode
    let f3 := m[15:13]
    let b12 := m[12]; let rd5 := m[11:7]; let rs2_5 := m[6:2]
    let r1p := 1#2 ++ m[9:7]; let r2p := 1#2 ++ m[4:2]
    let immJ16 := sext(31, b12 ++ m[8] ++ m[10:9] ++ m[6] ++ m[7] ++ m[2] ++ m[11] ++ m[5:3])
    -- Compressed predicates
    let q0 := q == 0#2; let q1 := q == 1#2; let q2 := q == 2#2
    let cAddi4spn := q0 && (f3 == 0#3)
    let cLw       := q0 && (f3 == 2#3)
    let cSw       := q0 && (f3 == 6#3)
    let cAddi     := q1 && (f3 == 0#3)
    let cJal      := q1 && (f3 == 1#3)
    let cLi       := q1 && (f3 == 2#3)
    let cImmNz    := b12 || (rs2_5 != 0#5)
    let cAddi16sp := q1 && (f3 == 3#3) && cImmNz && (rd5 == 2#5)
    let cLui      := q1 && (f3 == 3#3) && cImmNz && (rd5 != 2#5)
    let cSr       := q1 && (f3 == 4#3) && !m[11] && !b12
    let cAndi     := q1 && (f3 == 4#3) && (m[11:10] == 2#2)
    let cAluReg   := q1 && (f3 == 4#3) && (m[12:10] == 3#3)
    let cJ        := q1 && (f3 == 5#3)
    let cBr       := q1 && ((f3 == 6#3) || (f3 == 7#3))
    -- `picorv32.v:950-952,1042-1049`: `if (!mem_rdata_latched[12])` gates `is_alu_reg_imm` and
    -- `decoded_{rd,rs1,rs2}` on `C.SLLI` (illegal `b12=1` keeps them `0`, matching silicon).
    -- Contrast `C.ADDI4SPN` (`picorv32.v:960-964`), where `decoded_{rs1,rd}` are ungated.
    let cSlli     := q2 && (f3 == 0#3) && !b12
    let cLwsp     := q2 && (f3 == 2#3) && (rd5 != 0#5)
    let cJr       := q2 && (f3 == 4#3) && !b12 && (rd5 != 0#5) && (rs2_5 == 0#5)
    let cMv       := q2 && (f3 == 4#3) && !b12 && (rs2_5 != 0#5)
    let cJalr     := q2 && (f3 == 4#3) && b12 && (rd5 != 0#5) && (rs2_5 == 0#5)
    let cAdd      := q2 && (f3 == 4#3) && b12 && (rs2_5 != 0#5)
    let cSwsp     := q2 && (f3 == 6#3)
    -- Decoded register indices for compressed instructions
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
    -- For 32-bit opcodes, op[1:0] == 2'b11 is guaranteed, so !isCompr holds whenever any matches
    { instr_lui := if isCompr then cLui else (op == 0x37#7)
    , instr_auipc := if isCompr then false else (op == 0x17#7)
    , instr_jal := if isCompr then (cJal || cJ) else (op == 0x6f#7)
    , instr_jalr := if isCompr then (cJr || cJalr) else ((op == 0x67#7) && (f3_32 == 0#3))
    , is_beq_bne_blt_bge_bltu_bgeu := if isCompr then cBr else (op == 0x63#7)
    , is_lb_lh_lw_lbu_lhu := if isCompr then (cLw || cLwsp) else (op == 0x03#7)
    , is_sb_sh_sw := if isCompr then (cSw || cSwsp) else (op == 0x23#7)
    , is_alu_reg_imm :=
        if isCompr then
          (cAddi4spn && (m[12:5] != 0#8)) || cAddi || cLi || cAddi16sp || cSr || cAndi || cSlli
        else (op == 0x13#7)
    , is_alu_reg_reg := if isCompr then (cAluReg || cMv || cAdd) else (op == 0x33#7)
    , decoded_imm_j_hi := if isCompr then immJ16 else immJ32
    , decoded_rd := if isCompr then cRd else rd5
    , decoded_rs1 := if isCompr then cRs1 else m[19:15]
    , decoded_rs2 := if isCompr then cRs2 else m[24:20]
    , compressed_instr := isCompr : DecodeStage1Out })

/-- Closed `QFns` wrapper for `decodeStage1`. -/
@[expose] def decodeStage1Fn (var : QType → Type) (fn : QType → QType → Type) :
    QFns var fn (.bits 32) DecodeStage1Out.qtype :=
  (quartz|
    fn decode_stage1 (m : .bits 32) : DecodeStage1Out.qtype :=
      $(decodeStage1 (quartz| m)))

theorem decodeStage1Fn_wf : QFns.Wf decodeStage1Fn :=
  QFns.wf_of_roundtrip _ (fun _ _ => rfl)

/-! ## 4. Stage-2 Instruction Decoder (`picorv32.v` L1092-1189) -/

/-- Stage-2 decoder evaluated when `decoder_trigger && !decoder_pseudo_trigger`.
Reads current stage-1 class flags from `dec` and `mem_rdata_q`. Mirrors `picorv32.v` L1092-1189. -/
@[expose] def decodeStage2 {var fn}
    (inp : QExpr var fn DecodeStage2In.qtype) : QEExpr var fn DecodeStage2Out.qtype :=
  (quartz|
    let inp := $inp
    let d := inp.dec; let fl := d.flow; let cl := d.cls
    let mq := inp.mem_rdata_q
    let op := mq[6:0]; let f3 := mq[14:12]; let f7 := mq[31:25]
    let f7z := f7 == 0#7; let f7s := f7 == 0x20#7
    let isBr := cl.is_beq_bne_blt_bge_bltu_bgeu
    let isLd := cl.is_lb_lh_lw_lbu_lhu
    let isSt := cl.is_sb_sh_sw
    let isAi := cl.is_alu_reg_imm
    let isAr := cl.is_alu_reg_reg
    let iSlli := isAi && (f3 == 1#3) && f7z
    let iSrli := isAi && (f3 == 5#3) && f7z
    let iSrai := isAi && (f3 == 5#3) && f7s
    let iEcallEbreak :=
      ((op == 0x73#7) && (mq[31:21] == 0#11) && (mq[19:7] == 0#13)) ||
      (mq[15:0] == 0x9002#16)
    let iFence := (op == 0x0f#7) && (f3 == 0#3)
    let isSlliSrliSrai := iSlli || iSrli || iSrai
    let isJalrAluImm :=
      fl.instr_jalr ||
      (isAi && ((f3 == 0#3) || (f3 == 2#3) || (f3 == 3#3) ||
                (f3 == 4#3) || (f3 == 6#3) || (f3 == 7#3)))
    let immJ := d.decoded_imm_j_hi ++ 0#1
    let immU := mq[31:12] ++ 0#12
    let immI := sext(32, mq[31:20])
    let immB := sext(32, mq[31] ++ mq[7] ++ mq[30:25] ++ mq[11:8] ++ 0#1)
    let immS := sext(32, mq[31:25] ++ mq[11:7])
    let decImm :=
      if fl.instr_jal then immJ
      else if fl.instr_lui || fl.instr_auipc then immU
      else if fl.instr_jalr || isLd || isAi then immI
      else if isBr then immB
      else if isSt then immS
      else 0#32
    { instr_beq  := isBr && (f3 == 0#3)
    , instr_bne  := isBr && (f3 == 1#3)
    , instr_blt  := isBr && (f3 == 4#3)
    , instr_bge  := isBr && (f3 == 5#3)
    , instr_bltu := isBr && (f3 == 6#3)
    , instr_bgeu := isBr && (f3 == 7#3)
    , instr_ecall_ebreak := iEcallEbreak
    , instr_fence := iFence
    , mem :=
        { instr_lb  := isLd && (f3 == 0#3)
        , instr_lh  := isLd && (f3 == 1#3)
        , instr_lw  := isLd && (f3 == 2#3)
        , instr_lbu := isLd && (f3 == 4#3)
        , instr_lhu := isLd && (f3 == 5#3)
        , instr_sb  := isSt && (f3 == 0#3)
        , instr_sh  := isSt && (f3 == 1#3)
        , instr_sw  := isSt && (f3 == 2#3) : PicoInstrMem }
    , aluImm :=
        { instr_addi  := isAi && (f3 == 0#3)
        , instr_slti  := isAi && (f3 == 2#3)
        , instr_sltiu := isAi && (f3 == 3#3)
        , instr_xori  := isAi && (f3 == 4#3)
        , instr_ori   := isAi && (f3 == 6#3)
        , instr_andi  := isAi && (f3 == 7#3)
        , instr_slli  := iSlli
        , instr_srli  := iSrli
        , instr_srai  := iSrai : PicoInstrAluImm }
    , aluReg :=
        { instr_add  := isAr && (f3 == 0#3) && f7z
        , instr_sub  := isAr && (f3 == 0#3) && f7s
        , instr_sll  := isAr && (f3 == 1#3) && f7z
        , instr_slt  := isAr && (f3 == 2#3) && f7z
        , instr_sltu := isAr && (f3 == 3#3) && f7z
        , instr_xor  := isAr && (f3 == 4#3) && f7z
        , instr_srl  := isAr && (f3 == 5#3) && f7z
        , instr_sra  := isAr && (f3 == 5#3) && f7s
        , instr_or   := isAr && (f3 == 6#3) && f7z
        , instr_and  := isAr && (f3 == 7#3) && f7z : PicoInstrAluReg }
    , is_slli_srli_srai := isSlliSrliSrai
    , is_jalr_addi_slti_sltiu_xori_ori_andi := isJalrAluImm
    , decoded_imm := decImm : DecodeStage2Out })

/-- Closed `QFns` wrapper for `decodeStage2`. -/
@[expose] def decodeStage2Fn (var : QType → Type) (fn : QType → QType → Type) :
    QFns var fn DecodeStage2In.qtype DecodeStage2Out.qtype :=
  (quartz|
    fn decode_stage2 (arg : DecodeStage2In.qtype) : DecodeStage2Out.qtype :=
      $(decodeStage2 (quartz| arg)))

theorem decodeStage2Fn_wf : QFns.Wf decodeStage2Fn :=
  QFns.wf_of_roundtrip _ (fun _ _ => rfl)

/-! ## 5. Combinational `instr_trap` & Sequential `stepDecode` (`picorv32.v` L734-740, L913-1222) -/

/-- Combinational `instr_trap` signal (`CATCH_ILLINSN = 1`, `WITH_PCPI = 1`, `ENABLE_COUNTERS = 0`,
`ENABLE_IRQ = 0`). True iff none of the 38 legal base/fence instructions is decoded (in particular,
true for `ECALL`/`EBREAK`/`C.EBREAK`, RV32M `MUL*` PCPI instructions, and illegal encodings). -/
@[expose] def instrTrap {var fn}
    (d : QExpr var fn PicoDecState.qtype) : QEExpr var fn .bool :=
  (quartz|
    let d := $d
    let fl := d.flow; let m := d.mem; let ai := d.aluImm; let ar := d.aluReg
    let anyFlow :=
      fl.instr_lui || fl.instr_auipc || fl.instr_jal || fl.instr_jalr ||
      fl.instr_beq || fl.instr_bne || fl.instr_blt || fl.instr_bge ||
      fl.instr_bltu || fl.instr_bgeu || fl.instr_fence
    let anyMem :=
      m.instr_lb || m.instr_lh || m.instr_lw || m.instr_lbu || m.instr_lhu ||
      m.instr_sb || m.instr_sh || m.instr_sw
    let anyAi :=
      ai.instr_addi || ai.instr_slti || ai.instr_sltiu || ai.instr_xori ||
      ai.instr_ori || ai.instr_andi || ai.instr_slli || ai.instr_srli || ai.instr_srai
    let anyAr :=
      ar.instr_add || ar.instr_sub || ar.instr_sll || ar.instr_slt || ar.instr_sltu ||
      ar.instr_xor || ar.instr_srl || ar.instr_sra || ar.instr_or || ar.instr_and
    !(anyFlow || anyMem || anyAi || anyAr))

/-- Closed `QFns` wrapper for `instrTrap`. -/
@[expose] def instrTrapFn (var : QType → Type) (fn : QType → QType → Type) :
    QFns var fn PicoDecState.qtype .bool :=
  (quartz|
    fn instr_trap (d : PicoDecState.qtype) : .bool :=
      $(instrTrap (quartz| d)))

theorem instrTrapFn_wf : QFns.Wf instrTrapFn :=
  QFns.wf_of_roundtrip _ (fun _ _ => rfl)

/-- Full single-cycle sequential update of `PicoDecState` and `pcpi_insn`
(`picorv32.v` lines 913-1222). Composes `decodeStage1Fn` and `decodeStage2Fn`. -/
@[expose] def stepDecodeFn (var : QType → Type) (fn : QType → QType → Type) :
    QFns var fn StepDecodeIn.qtype StepDecodeOut.qtype :=
  (quartz|
    use s1Fn := decodeStage1Fn
    use s2Fn := decodeStage2Fn
    fn step_decode (inp : StepDecodeIn.qtype) : StepDecodeOut.qtype :=
      let rstn := inp.resetn
      let d := inp.dec
      let fl := d.flow; let m := d.mem; let ai := d.aluImm; let ar := d.aluReg; let cl := d.cls
      let trig1 := inp.mem_do_rinst_done
      let trig2 := d.decoder_trigger && !d.decoder_pseudo_trigger
      let s1 := s1Fn(inp.mem_rdata_latched)
      let s2 := s2Fn({ dec := d, mem_rdata_q := inp.mem_rdata_q : DecodeStage2In })
      -- Derived pipelined class flags (L914-919)
      let drvLuiAuipcJal := fl.instr_lui || fl.instr_auipc || fl.instr_jal
      let drvAddSub :=
        fl.instr_lui || fl.instr_auipc || fl.instr_jal || fl.instr_jalr ||
        ai.instr_addi || ar.instr_add || ar.instr_sub
      let drvSlt  := ai.instr_slti || fl.instr_blt || ar.instr_slt
      let drvSltu := ai.instr_sltiu || fl.instr_bltu || ar.instr_sltu
      let drvLbuLhuLw := m.instr_lbu || m.instr_lhu || m.instr_lw
      let drvCompare :=
        cl.is_beq_bne_blt_bge_bltu_bgeu || ai.instr_slti || ar.instr_slt ||
        ai.instr_sltiu || ar.instr_sltu
      -- Flow flags (stage 1: lui/auipc/jal/jalr; stage 2: beq..bgeu/ecall/fence; rstn clear)
      let flNext : PicoInstrFlow :=
        { instr_lui   := if trig1 then s1.instr_lui else fl.instr_lui
        , instr_auipc := if trig1 then s1.instr_auipc else fl.instr_auipc
        , instr_jal   := if trig1 then s1.instr_jal else fl.instr_jal
        , instr_jalr  := if trig1 then s1.instr_jalr else fl.instr_jalr
        , instr_beq   := if !rstn then false else if trig2 then s2.instr_beq else fl.instr_beq
        , instr_bne   := if !rstn then false else if trig2 then s2.instr_bne else fl.instr_bne
        , instr_blt   := if !rstn then false else if trig2 then s2.instr_blt else fl.instr_blt
        , instr_bge   := if !rstn then false else if trig2 then s2.instr_bge else fl.instr_bge
        , instr_bltu  := if !rstn then false else if trig2 then s2.instr_bltu else fl.instr_bltu
        , instr_bgeu  := if !rstn then false else if trig2 then s2.instr_bgeu else fl.instr_bgeu
        , instr_ecall_ebreak := if trig2 then s2.instr_ecall_ebreak else fl.instr_ecall_ebreak
        , instr_fence := if !rstn then false else if trig2 then s2.instr_fence else fl.instr_fence }
      -- Mem flags (stage 2 only; not reset by !rstn)
      let memNext : PicoInstrMem := if trig2 then s2.mem else m
      -- AluImm flags (stage 2; addi..andi cleared on !rstn, slli/srli/srai NOT cleared)
      let s2Ai := s2.aluImm
      let aiNext : PicoInstrAluImm :=
        { instr_addi  := if !rstn then false else if trig2 then s2Ai.instr_addi else ai.instr_addi
        , instr_slti  := if !rstn then false else if trig2 then s2Ai.instr_slti else ai.instr_slti
        , instr_sltiu := if !rstn then false else if trig2 then s2Ai.instr_sltiu else ai.instr_sltiu
        , instr_xori  := if !rstn then false else if trig2 then s2Ai.instr_xori else ai.instr_xori
        , instr_ori   := if !rstn then false else if trig2 then s2Ai.instr_ori else ai.instr_ori
        , instr_andi  := if !rstn then false else if trig2 then s2Ai.instr_andi else ai.instr_andi
        , instr_slli  := if trig2 then s2Ai.instr_slli else ai.instr_slli
        , instr_srli  := if trig2 then s2Ai.instr_srli else ai.instr_srli
        , instr_srai  := if trig2 then s2Ai.instr_srai else ai.instr_srai }
      -- AluReg flags (stage 2; ALL 10 cleared on !rstn)
      let zeroAr : PicoInstrAluReg :=
        { instr_add := false, instr_sub := false, instr_sll := false, instr_slt := false
        , instr_sltu := false, instr_xor := false, instr_srl := false, instr_sra := false
        , instr_or := false, instr_and := false }
      let arNext : PicoInstrAluReg := if !rstn then zeroAr else if trig2 then s2.aluReg else ar
      -- Class flags (L914-919, L929-933, L1150-1172, L1192-1193)
      let clsNext : PicoClassFlags :=
        { is_lui_auipc_jal := drvLuiAuipcJal
        , is_lb_lh_lw_lbu_lhu := if trig1 then s1.is_lb_lh_lw_lbu_lhu else cl.is_lb_lh_lw_lbu_lhu
        , is_slli_srli_srai := if trig2 then s2.is_slli_srli_srai else cl.is_slli_srli_srai
        , is_jalr_addi_slti_sltiu_xori_ori_andi :=
            if trig2 then s2.is_jalr_addi_slti_sltiu_xori_ori_andi
            else cl.is_jalr_addi_slti_sltiu_xori_ori_andi
        , is_sb_sh_sw := if trig1 then s1.is_sb_sh_sw else cl.is_sb_sh_sw
        , is_lui_auipc_jal_jalr_addi_add_sub := if trig2 then false else drvAddSub
        , is_slti_blt_slt := drvSlt
        , is_sltiu_bltu_sltu := drvSltu
        , is_beq_bne_blt_bge_bltu_bgeu :=
            if !rstn then false
            else if trig1 then s1.is_beq_bne_blt_bge_bltu_bgeu
            else cl.is_beq_bne_blt_bge_bltu_bgeu
        , is_lbu_lhu_lw := drvLbuLhuLw
        , is_alu_reg_imm := if trig1 then s1.is_alu_reg_imm else cl.is_alu_reg_imm
        , is_alu_reg_reg := if trig1 then s1.is_alu_reg_reg else cl.is_alu_reg_reg
        , is_compare := if !rstn then false else if trig2 then false else drvCompare }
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
      { dec := decNext, pcpi_insn := pcpiInsnNext : StepDecodeOut })

/-- Modular PHOAS well-formedness of `stepDecodeFn`. -/
theorem stepDecodeFn_wf : QFns.Wf stepDecodeFn := by
  intro var1 var2 fn1 fn2
  unfold stepDecodeFn
  refine QFnsRel.bindClosed decodeStage1Fn_wf fun _ _ =>
    QFnsRel.bindClosed decodeStage2Fn_wf fun _ _ => ?_
  fast_quartz_wf

end

end LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRv32.Decode
