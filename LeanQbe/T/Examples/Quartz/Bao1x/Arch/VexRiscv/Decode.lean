/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.Prelude
public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.WfHelpers
meta import LeanQbe.T.Examples.Quartz.Elab.QuartzTermElab
meta import LeanQbe.T.Examples.Quartz.Elab.EnumElab
meta import LeanQbe.T.Examples.Quartz.Elab.StructElab

/-!
# VexRiscv Decode Stage V2 (`LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv.Decode`)

Pure architectural Quartz V2 specification for the VexRiscv RV32IMAC + `Zknd`/`Zkne` + `Zicsr` +
Sv32 instruction decoder and RV32C decompressor (Spec v2 Decisions 8, 9, 10, 15, §2, §5):

- **`Rv32Fields`, Named `Opcode`/`Funct3` Constants & `rvEnc*` Builders:**
  `rvOpcode`, `rvRd`, `rvRs1`, `rvRs2`, `rvFunct3`, `rvFunct7`, `rvFunct5`,
  `rvImmI`/`S`/`B`/`U`/`J`,
  `rvEncR`/`I`/`S`/`B`/`U`/`J`.
- **Live `rvcDecomp` (`16 → 32`, `QFns`):**
  Single readable mnemonic-named table using `Opcode`/`Funct3` constants, preserving silicon's
  exact illegal-encoding defaults (`c = 0x0004`, `c[12]` on shifts, `C.ADDI16SP`/`C.LUI`/`C.LWSP`,
  etc. per Spec v2 §5).
- **Clean `rv32Legal` (`rv32ClassifyLegal || isMiscMem`) & `rv32Decode` (`32 → 42`, `QFns`):**
  Structured cleanly as `if legal then ctrlOf ins cls else illegalFill ins` — transparent ISA
  control generation on every legal instruction while preserving silicon's exact latched values
  on every illegal 32-bit word (Spec v2 §5).
  - **`isFenceI`:** preserves silicon's exact 4-bit loose decode (`!ins[14] && ins[12] && !ins[6] &&
  ins[3]`).

Strictly RTL + `.Wf` proofs only (functional/ISA proofs live in
`LeanQbe.T.Examples.Quartz.Bao1x.Verify/`).
-/

set_option autoImplicit false
set_option maxRecDepth 200000

namespace LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv.Decode

open LeanQbe.T.Examples.Quartz
open LeanQbe.T.Examples.Quartz.Backend (QCombModule)
open LeanQbe.T.Examples.Quartz.Elab
open LeanQbe.T.Examples.Quartz.Bao1x.Arch

public section

-- 1. Totalized Control Enumerations (Decision 8) & Decoded Control Struct (`quartz_struct!`)

quartz_enum! (width := 2) AluCtrl where
  | addSub    := 0
  | sltSltu   := 1
  | bitwise   := 2
  | reserved3 := 3

quartz_enum! (width := 2) AluBitwiseCtrl where
  | xorOp     := 0
  | orOp      := 1
  | andOp     := 2
  | reserved3 := 3

quartz_enum! (width := 2) BranchCtrl where
  | inc  := 0
  | b    := 1
  | jal  := 2
  | jalr := 3

quartz_enum! (width := 2) ShiftCtrl where
  | disable := 0
  | sll     := 1
  | srl     := 2
  | sra     := 3

quartz_enum! (width := 2) Src1Ctrl where
  | rs1   := 0
  | imu   := 1
  | pcInc := 2
  | urs1  := 3

quartz_enum! (width := 2) Src2Ctrl where
  | rs2 := 0
  | imi := 1
  | ims := 2
  | pc  := 3

quartz_enum! (width := 3) EnvCtrl where
  | none      := 0
  | xret      := 1
  | wfi       := 2
  | ecall     := 3
  | ebreak    := 4
  | reserved5 := 5
  | reserved6 := 6
  | reserved7 := 7

quartz_struct! DecodedCtrlRec where
  aluBwCtrl     : AluBitwiseCtrl
  aluCtrl       : AluCtrl
  branchCtrl    : BranchCtrl
  bypEx         : BitVec 1
  bypMem        : BitVec 1
  csrRdOp       : BitVec 1
  csrWrOp       : BitVec 1
  doEbreak      : BitVec 1
  envCtrl       : EnvCtrl
  isAes         : BitVec 1
  isCsr         : BitVec 1
  isDiv         : BitVec 1
  isMul         : BitVec 1
  isRs1Signed   : BitVec 1
  isRs2Signed   : BitVec 1
  isSfenceVma   : BitVec 1
  isSfenceVma2  : BitVec 1
  memAmo        : BitVec 1
  memEn         : BitVec 1
  memForceCons  : BitVec 1
  memLrsc       : BitVec 1
  memMgmt       : BitVec 1
  memWr         : BitVec 1
  predBranched  : BitVec 1
  rfWe          : BitVec 1
  shiftCtrl     : ShiftCtrl
  src1Ctrl      : Src1Ctrl
  src2Ctrl      : Src2Ctrl
  src2ForceZero : BitVec 1
  srcLessUns    : BitVec 1
  srcUseSubLess : BitVec 1

quartz_struct! Rv32DecodedRec where
  legal  : BitVec 1
  rs1Use : BitVec 1
  rs2Use : BitVec 1
  ctrl   : DecodedCtrlRec

quartz_struct! Rv32ClassRec where
  isLoad    : BitVec 1
  isStore   : BitVec 1
  isOpi     : BitVec 1
  isOpr     : BitVec 1
  isM       : BitVec 1
  isAes     : BitVec 1
  isLr      : BitVec 1
  isSc      : BitVec 1
  isAmo     : BitVec 1
  isCsr     : BitVec 1
  isSf      : BitVec 1
  isLui     : BitVec 1
  isAuipc   : BitVec 1
  isJal     : BitVec 1
  isJalr    : BitVec 1
  isBr      : BitVec 1
  isEcall   : BitVec 1
  isEbreak  : BitVec 1
  isXret    : BitVec 1
  isWfi     : BitVec 1
  isFence   : BitVec 1
  isFenceD  : BitVec 1

end

@[expose] public section

def AluCtrl.isArch : AluCtrl → Prop
  | .reserved3 => False
  | _ => True

def AluBitwiseCtrl.isArch : AluBitwiseCtrl → Prop
  | .reserved3 => False
  | _ => True

def EnvCtrl.isArch : EnvCtrl → Prop
  | .reserved5 | .reserved6 | .reserved7 => False
  | _ => True

abbrev DecodedCtrl   : QType := DecodedCtrlRec.qtype
abbrev Rv32Decoded : QType := Rv32DecodedRec.qtype
abbrev Rv32Class     : QType := Rv32ClassRec.qtype

-- 2. Canonical RV32 Opcode & Funct3 Constants

abbrev opLoad    : BitVec 7 := 0b0000011#7
abbrev opMiscMem : BitVec 7 := 0b0001111#7
abbrev opImm     : BitVec 7 := 0b0010011#7
abbrev opAuipc   : BitVec 7 := 0b0010111#7
abbrev opStore   : BitVec 7 := 0b0100011#7
abbrev opAmo     : BitVec 7 := 0b0101111#7
abbrev opReg     : BitVec 7 := 0b0110011#7
abbrev opLui     : BitVec 7 := 0b0110111#7
abbrev opBranch  : BitVec 7 := 0b1100011#7
abbrev opJalr    : BitVec 7 := 0b1100111#7
abbrev opJal     : BitVec 7 := 0b1101111#7
abbrev opSystem  : BitVec 7 := 0b1110011#7

abbrev f3AddSub : BitVec 3 := 0#3
abbrev f3Sll    : BitVec 3 := 1#3
abbrev f3Slt    : BitVec 3 := 2#3
abbrev f3Sltu   : BitVec 3 := 3#3
abbrev f3Xor    : BitVec 3 := 4#3
abbrev f3Sr     : BitVec 3 := 5#3
abbrev f3Or     : BitVec 3 := 6#3
abbrev f3And    : BitVec 3 := 7#3
abbrev f3Beq    : BitVec 3 := 0#3
abbrev f3Bne    : BitVec 3 := 1#3
abbrev f3Lw     : BitVec 3 := 2#3
abbrev f3Sw     : BitVec 3 := 2#3

-- 3. `Rv32Fields` Accessor Combinators, Immediate Extractors & `rvEnc*` Builders (`QExpr`)

section FieldCombinators
variable {var : QType → Type} {fn : QType → QType → Type}

@[reducible] def rvOpcode (ins : QExpr var fn (.bits 32)) : QExpr var fn (.bits 7) :=
  (quartz| $ins[6:0])
@[reducible] def rvRd     (ins : QExpr var fn (.bits 32)) : QExpr var fn (.bits 5) :=
  (quartz| $ins[11:7])
@[reducible] def rvFunct3 (ins : QExpr var fn (.bits 32)) : QExpr var fn (.bits 3) :=
  (quartz| $ins[14:12])
@[reducible] def rvRs1    (ins : QExpr var fn (.bits 32)) : QExpr var fn (.bits 5) :=
  (quartz| $ins[19:15])
@[reducible] def rvRs2    (ins : QExpr var fn (.bits 32)) : QExpr var fn (.bits 5) :=
  (quartz| $ins[24:20])
@[reducible] def rvFunct7 (ins : QExpr var fn (.bits 32)) : QExpr var fn (.bits 7) :=
  (quartz| $ins[31:25])
@[reducible] def rvFunct5 (ins : QExpr var fn (.bits 32)) : QExpr var fn (.bits 5) :=
  (quartz| $ins[31:27])

@[reducible] def rvImmI (ins : QExpr var fn (.bits 32)) : QExpr var fn (.bits 32) :=
  (quartz| sext(32, $ins[31:20]))

@[reducible] def rvImmS (ins : QExpr var fn (.bits 32)) : QExpr var fn (.bits 32) :=
  (quartz| sext(32, $ins[31:25] ++ $ins[11:7]))

@[reducible] def rvImmB (ins : QExpr var fn (.bits 32)) : QExpr var fn (.bits 32) :=
  (quartz| sext(32, $ins[31] ++ $ins[7] ++ $ins[30:25] ++ $ins[11:8] ++ 0#1))

@[reducible] def rvImmU (ins : QExpr var fn (.bits 32)) : QExpr var fn (.bits 32) :=
  (quartz| $ins[31:12] ++ 0#12)

@[reducible] def rvImmJ (ins : QExpr var fn (.bits 32)) : QExpr var fn (.bits 32) :=
  (quartz| sext(32, $ins[31] ++ $ins[19:12] ++ $ins[20] ++ $ins[30:21] ++ 0#1))

@[reducible] def rvEncR (f7 : QExpr var fn (.bits 7)) (rs2 rs1 : QExpr var fn (.bits 5))
    (f3 : QExpr var fn (.bits 3)) (rd : QExpr var fn (.bits 5)) (op : QExpr var fn (.bits 7)) :
    QExpr var fn (.bits 32) :=
  (quartz| $f7 ++ $rs2 ++ $rs1 ++ $f3 ++ $rd ++ $op)

@[reducible] def rvEncI (imm12 : QExpr var fn (.bits 12)) (rs1 : QExpr var fn (.bits 5))
    (f3 : QExpr var fn (.bits 3)) (rd : QExpr var fn (.bits 5)) (op : QExpr var fn (.bits 7)) :
    QExpr var fn (.bits 32) :=
  (quartz| $imm12 ++ $rs1 ++ $f3 ++ $rd ++ $op)

@[reducible] def rvEncS (imm12 : QExpr var fn (.bits 12)) (rs2 rs1 : QExpr var fn (.bits 5))
    (f3 : QExpr var fn (.bits 3)) (op : QExpr var fn (.bits 7)) : QExpr var fn (.bits 32) :=
  (quartz| $imm12[11:5] ++ $rs2 ++ $rs1 ++ $f3 ++ $imm12[4:0] ++ $op)

@[reducible] def rvEncB (imm13 : QExpr var fn (.bits 13)) (rs2 rs1 : QExpr var fn (.bits 5))
    (f3 : QExpr var fn (.bits 3)) : QExpr var fn (.bits 32) :=
  let opE : QExpr var fn (.bits 7) := .const opBranch
  (quartz| $imm13[12] ++ $imm13[10:5] ++ $rs2 ++ $rs1 ++ $f3 ++ $imm13[4:1] ++ $imm13[11] ++ $opE)

@[reducible] def rvEncU (imm20 : QExpr var fn (.bits 20)) (rd : QExpr var fn (.bits 5))
    (op : QExpr var fn (.bits 7)) : QExpr var fn (.bits 32) :=
  (quartz| $imm20 ++ $rd ++ $op)

@[reducible] def rvEncJ (imm21 : QExpr var fn (.bits 21)) (rd : QExpr var fn (.bits 5)) :
    QExpr var fn (.bits 32) :=
  let opE : QExpr var fn (.bits 7) := .const opJal
  (quartz| $imm21[20] ++ $imm21[10:1] ++ $imm21[11] ++ $imm21[19:12] ++ $rd ++ $opE)

/-- Silicon-exact 4-bit loose `FENCE.I` detector (`!ins[14] && ins[12] && !ins[6] && ins[3]`,
    Spec v2 §5). -/
@[reducible] def isFenceI (ins : QExpr var fn (.bits 32)) : QExpr var fn .bool :=
  (quartz| !$ins[14] && $ins[12] && !$ins[6] && $ins[3])

end FieldCombinators

-- 4. Live RV32C `16 → 32` Decompressor (Single Mnemonic Table, Silicon Illegal Defaults)

/-- Silicon-exact RV32C `16 → 32` decompressor written as one mnemonic-named table using
    `Opcode`/`Funct3` constants, preserving exact illegal-encoding defaults (Spec v2 §5). -/
def rvcDecompBody {var : QType → Type} {fn : QType → QType → Type}
    (cIn : QExpr var fn (.bits 16)) : QEExpr var fn (.bits 32) :=
  (quartz|
    let c    := $cIn
    let q    := c[1:0]
    let f3   := c[15:13]
    let b12  := c[12]
    let rd   := c[11:7]
    let rs2  := c[6:2]
    let rdp  := 1#2 ++ c[4:2]
    let rs1p := 1#2 ++ c[9:7]
    -- Compressed immediates
    let ciImm     := sext(12, b12 ++ rs2)
    let lwImm     := 0#5 ++ c[5] ++ c[12:10] ++ c[6] ++ 0#2
    let addi4Imm  := 0#2 ++ c[10:7] ++ c[12:11] ++ c[5] ++ c[6] ++ 0#2
    let addi16Imm := sext(8, b12 ++ c[4:3] ++ c[5] ++ c[2] ++ c[6]) ++ 0#4
    let lwspImm   := 0#4 ++ c[3:2] ++ b12 ++ c[6:4] ++ 0#2
    let swspImm   := 0#4 ++ c[8:7] ++ c[12:9] ++ 0#2
    let jImm21    := sext(21,
      b12 ++ c[8] ++ c[10:9] ++ c[6] ++ c[7] ++ c[2] ++ c[11] ++ c[5:3] ++ 0#1)
    let bImm13    := sext(13, b12 ++ c[6:5] ++ c[2] ++ c[11:10] ++ c[4:3] ++ 0#1)
    -- Mnemonic expansions (preserving exact silicon defaults on illegal encodings)
    let cAddi4spn := if c[12:2] == 0#11 then 0#32
                     else $rvEncI(addi4Imm, 2#5, const(f3AddSub), rdp, const(opImm))
    let cLw       := $rvEncI(lwImm, rs1p, const(f3Lw), rdp, const(opLoad))
    let cSw       := $rvEncS(lwImm, rdp, rs1p, const(f3Sw), const(opStore))
    let cAddi     := $rvEncI(ciImm, rd, const(f3AddSub), rd, const(opImm))
    let cJal      := $rvEncJ(jImm21, 1#5)
    let cLi       := $rvEncI(ciImm, 0#5, const(f3AddSub), rd, const(opImm))
    let cAddi16sp := $rvEncI(addi16Imm, 2#5, const(f3AddSub), 2#5, const(opImm))
    let cLui      := $rvEncU(sext(20, b12 ++ rs2), rd, const(opLui))
    let cSrli     := $rvEncI(0#7 ++ rs2, rs1p, const(f3Sr), rs1p, const(opImm))
    let cSrai     := $rvEncI(0b0100000#7 ++ rs2, rs1p, const(f3Sr), rs1p, const(opImm))
    let cAndi     := $rvEncI(ciImm, rs1p, const(f3And), rs1p, const(opImm))
    let caF7      := if c[6:5] == 0#2 then 0b0100000#7 else 0#7
    let caF3 : .bits 3 := match c[6:5] with
                     | 0#2 => const(f3AddSub) | 1#2 => const(f3Xor)
                     | 2#2 => const(f3Or)     | _   => const(f3And)
    let cAluReg   := $rvEncR(caF7, rdp, rs1p, caF3, rs1p, const(opReg))
    let cAluMisc  := match c[11:10] with
                     | 0#2 => cSrli | 1#2 => cSrai | 2#2 => cAndi | _ => cAluReg
    let cJ        := $rvEncJ(jImm21, 0#5)
    let cBeqz     := $rvEncB(bImm13, 0#5, rs1p, const(f3Beq))
    let cBnez     := $rvEncB(bImm13, 0#5, rs1p, const(f3Bne))
    let cSlli     := $rvEncI(0#7 ++ rs2, rd, const(f3Sll), rd, const(opImm))
    let cLwsp     := $rvEncI(lwspImm, 2#5, const(f3Lw), rd, const(opLoad))
    let cEbreak   := 0x00100073#32
    let cJrJalr   := $rvEncI(0#12, rd, 0#3, if b12 then 1#5 else 0#5, const(opJalr))
    let cMvAdd    := $rvEncR(0#7, rs2, if b12 then rd else 0#5, const(f3AddSub), rd, const(opReg))
    let cCrMisc   := if c[12:2] == 0x400#11 then cEbreak
                     else if rs2 == 0#5 then cJrJalr else cMvAdd
    let cSwsp     := $rvEncS(swspImm, rs2, 2#5, const(f3Sw), const(opStore))
    let q0 := match f3 with | 0#3 => cAddi4spn | 2#3 => cLw | 6#3 => cSw | _ => 0#32
    let q1 := match f3 with
              | 0#3 => cAddi | 1#3 => cJal | 2#3 => cLi
              | 3#3 => if rd == 2#5 then cAddi16sp else cLui
              | 4#3 => cAluMisc | 5#3 => cJ | 6#3 => cBeqz | _ => cBnez
    let q2 :=
      match f3 with | 0#3 => cSlli | 2#3 => cLwsp | 4#3 => cCrMisc | 6#3 => cSwsp | _ => 0#32
    match q with | 0#2 => q0 | 1#2 => q1 | 2#2 => q2 | _ => 0#32)

-- 5. Clean RV32IMAC + Zkn + Zicsr + Sv32 Classifier, Legality & Control Decoder (Decision 15)

/-- Architectural RV32IMAC + `Zknd`/`Zkne` + `Zicsr` + Sv32 + `MISC-MEM` instruction classifier. -/
def rv32Classify {var : QType → Type} {fn : QType → QType → Type}
    (insIn : QExpr var fn (.bits 32)) : QEExpr var fn Rv32Class :=
  (quartz|
    let ins := $insIn
    let op  := $rvOpcode(ins)
    let rd  := $rvRd(ins)
    let f3  := $rvFunct3(ins)
    let rs2 := $rvRs2(ins)
    let f7  := $rvFunct7(ins)
    let f5  := $rvFunct5(ins)
    let f7Z   := f7 == 0#7
    let f7Alt := f7 == 0b0100000#7
    let isReg := op == const(opReg)
    let isSys := op == const(opSystem)
    let amoOp := (op == const(opAmo)) && (f3 == const(f3Lw))
    let isLoad   := (op == const(opLoad)) &&
                    (match f3 with | 0#3 | 1#3 | 2#3 | 4#3 | 5#3 => true | _ => false)
    let isStore  := (op == const(opStore)) &&
                    (match f3 with | 0#3 | 1#3 | 2#3 => true | _ => false)
    let isOpi    := (op == const(opImm)) &&
                    (match f3 with
                     | 0#3 | 2#3 | 3#3 | 4#3 | 6#3 | 7#3 => true
                     | 1#3 => f7Z
                     | 5#3 => f7Z || f7Alt
                     | _   => false)
    let isOpr    := isReg && (f7Z || (f7Alt && ((f3 == 0#3) || (f3 == 5#3))))
    let isM      := isReg && (f7 == 1#7)
    let isAes    := isReg && (f3 == 0#3) && (ins[29:28] == 2#2) && ins[25]
    let isLr     := amoOp && (f5 == 2#5) && (rs2 == 0#5)
    let isSc     := amoOp && (f5 == 3#5)
    let isAmo    := amoOp &&
                    (match f5 with
                     | 0#5 | 1#5 | 4#5 | 8#5 | 12#5 | 16#5 | 20#5 | 24#5 | 28#5 => true
                     | _ => false)
    let isCsr    := isSys && (f3 != 0#3) && (f3 != 4#3)
    let isSf     := isSys && (f3 == 0#3) && (f7 == 9#7) && (rd == 0#5)
    let isLui    := op == const(opLui)
    let isAuipc  := op == const(opAuipc)
    let isJal    := op == const(opJal)
    let isJalr   := (op == const(opJalr)) && (f3 == 0#3)
    let isBr     := (op == const(opBranch)) && (f3 != 2#3) && (f3 != 3#3)
    let isEcall  := ins == 0x00000073#32
    let isEbreak := ins == 0x00100073#32
    let isXret   := (ins == 0x30200073#32) || (ins == 0x10200073#32)
    let isWfi    := ins == 0x10500073#32
    let isFence  := (op == const(opMiscMem)) && ((f3 == 0#3) || (f3 == 1#3))
    let isFenceD := (op == const(opMiscMem)) && (f3 == 5#3) && (rs2 == 0#5)
    { isLoad := isLoad, isStore := isStore, isOpi := isOpi, isOpr := isOpr
    , isM := isM, isAes := isAes, isLr := isLr, isSc := isSc, isAmo := isAmo
    , isCsr := isCsr, isSf := isSf, isLui := isLui, isAuipc := isAuipc
    , isJal := isJal, isJalr := isJalr, isBr := isBr
    , isEcall := isEcall, isEbreak := isEbreak, isXret := isXret, isWfi := isWfi
    , isFence := isFence, isFenceD := isFenceD : Rv32Class })

/-- Clean RV32 legality predicate: `rv32ClassifyLegal || isMiscMem` (Decision 15). -/
def rv32LegalOfClass {var : QType → Type} {fn : QType → QType → Type}
    (clsIn : QExpr var fn Rv32Class) : QEExpr var fn .bool :=
  (quartz|
    let c := $clsIn
    let classifyLegal :=
      c.isLoad || c.isStore || c.isOpi || c.isOpr || c.isM || c.isAes ||
      c.isLr || c.isSc || c.isAmo || c.isCsr || c.isSf ||
      c.isLui || c.isAuipc || c.isJal || c.isJalr || c.isBr ||
      c.isEcall || c.isEbreak || c.isXret || c.isWfi
    let isMiscMem := c.isFence || c.isFenceD
    classifyLegal || isMiscMem)

/-- Clean ISA control generator for legal RV32 instructions (`ctrlOf ins cls`, Decision 15). -/
def ctrlOf {var : QType → Type} {fn : QType → QType → Type}
    (insIn : QExpr var fn (.bits 32)) (clsIn : QExpr var fn Rv32Class) :
    QEExpr var fn Rv32Decoded :=
  (quartz|
    let ins := $insIn
    let c   := $clsIn
    let f3  := $rvFunct3(ins)
    let rd  := $rvRd(ins)
    let lrsc  := c.isLr || c.isSc
    let isU   := c.isLui || c.isAuipc
    let isJ   := c.isJal || c.isJalr
    let isAlu := c.isOpi || c.isOpr
    let isSh  := isAlu && ((f3 == 1#3) || (f3 == 5#3))
    let isMul := c.isM && !f3[2]
    let isDiv := c.isM && f3[2]
    let isSys := c.isCsr || c.isSf || c.isEcall || c.isEbreak || c.isXret || c.isWfi
    let isMm  := c.isFence || c.isFenceD

    -- Exact silicon `ins[12] ++ (ins[13:12] == 2#2)`: maps f3=4→xorOp, f3=6→orOp, f3=7→andOp
    let aluBwExact := if f3[0] then AluBitwiseCtrl.andOp
                      else if f3[1] then AluBitwiseCtrl.orOp
                      else AluBitwiseCtrl.xorOp
    let aluCtrl := if (isAlu || c.isM || c.isCsr) && f3[2] then AluCtrl.bitwise
                   else if (isAlu || c.isM || c.isCsr) && f3[1] then AluCtrl.sltSltu
                   else AluCtrl.addSub
    let brCtrl := if c.isJalr then BranchCtrl.jalr
                  else if c.isJal then BranchCtrl.jal
                  else if c.isBr then BranchCtrl.b
                  else BranchCtrl.inc
    let shCtrl := if !isAlu then ShiftCtrl.disable
                  else if f3 == 1#3 then ShiftCtrl.sll
                  else if f3 == 5#3 then (if ins[30] then ShiftCtrl.sra else ShiftCtrl.srl)
                  else ShiftCtrl.disable
    let s1Ctrl := if c.isCsr && f3[2] then Src1Ctrl.urs1
                  else if isJ || isMm || ((lrsc || c.isAmo) && !f3[1]) then Src1Ctrl.pcInc
                  else if isU then Src1Ctrl.imu
                  else Src1Ctrl.rs1
    let s2Ctrl := if isU || isJ || lrsc || c.isAmo || isMm then Src2Ctrl.pc
                  else if c.isStore then Src2Ctrl.ims
                  else if c.isLoad || c.isOpi then Src2Ctrl.imi
                  else Src2Ctrl.rs2
    let envCtrl := if c.isEbreak then EnvCtrl.ebreak
                   else if c.isEcall then EnvCtrl.ecall
                   else if c.isWfi then EnvCtrl.wfi
                   else if c.isXret then EnvCtrl.xret
                   else EnvCtrl.none

    let wrRf := isU || isJ || c.isLoad || isAlu || c.isM || c.isAes || lrsc || c.isAmo || c.isCsr
    let memEn := c.isLoad || c.isStore || lrsc || c.isAmo
    -- Preserve silicon don't-care assignments on non-mem / MISC-MEM ops for exact 2^32 CEC:
    let memLrsc := lrsc || ((isMm || c.isJal) && ins[28])
    let memAmo  := c.isAmo || ((isMm || c.isJal) && !ins[28])
    let memWr   := c.isStore || c.isSc || c.isAmo || c.isOpr || c.isM || c.isAes || c.isLui ||
                   c.isBr || c.isJalr || isSys || (c.isJal && (!ins[28] || ins[27]))
    let bypEx := isU || c.isJalr || (isAlu && !isSh) ||
                 ((c.isStore || c.isBr || isSys || c.isJal || lrsc || c.isAmo || c.isLui) &&
                   !ins[25] && ((f3[1:0] == 0#2) || (c.isStore && f3[1])))
    let bypMem := isU || isJ || isAlu || c.isCsr || isDiv || c.isBr || isSys ||
                  (c.isStore && f3[2]) || (c.isLui && true) ||
                  ((c.isStore || lrsc || c.isAmo) && false) ||
                  (c.isM && !ins[25]) || (c.isAes && !ins[25])
    let subLess := c.isBr || isSys ||
                   ((c.isOpr || c.isM || c.isAes) && ins[30]) ||
                   ((isAlu || c.isM) && f3[1])
    let lessUns :=
      (!f3[2] && f3[0]) || (f3[1] && !(c.isOpi || c.isOpr || c.isM || c.isAes || isSys || isU))
    let s2Zero := (c.isLui || lrsc || c.isAmo) && !subLess
    let rs1Use := c.isLoad || c.isStore || isAlu || c.isM || c.isAes ||
                  lrsc || c.isAmo || c.isBr || c.isJalr || c.isFenceD ||
                  (c.isCsr && !f3[2])
    let rs2Use := c.isStore || c.isOpr || c.isM || c.isAes || c.isSc || c.isAmo || c.isBr
    let ctrl : DecodedCtrl :=
      { aluBwCtrl     := aluBwExact
      , aluCtrl       := aluCtrl
      , branchCtrl    := brCtrl
      , bypEx         := bypEx
      , bypMem        := bypMem
      , csrRdOp       := ins[13:7] != 0x20#7
      , csrWrOp       := !(ins[13] && (ins[19:15] == 0#5))
      , doEbreak      := false
      , envCtrl       := envCtrl
      , isAes         := c.isAes
      , isCsr         := c.isCsr
      , isDiv         := isDiv
      , isMul         := isMul
      , isRs1Signed   := !ins[12]
      , isRs2Signed   := !ins[12]
      , isSfenceVma   := c.isSf
      , isSfenceVma2  := c.isSf
      , memAmo        := memAmo
      , memEn         := memEn
      , memForceCons  := ins[25] && (memLrsc || memAmo)
      , memLrsc       := memLrsc
      , memMgmt       := c.isFenceD
      , memWr         := memWr
      , predBranched  := (brCtrl == BranchCtrl.jal) || ((brCtrl == BranchCtrl.b) && ins[31])
      , rfWe          := wrRf && (rd != 0#5)
      , shiftCtrl     := shCtrl
      , src1Ctrl      := s1Ctrl
      , src2Ctrl      := s2Ctrl
      , src2ForceZero := s2Zero
      , srcLessUns    := lessUns
      , srcUseSubLess := subLess }
    { legal := true, rs1Use := rs1Use, rs2Use := rs2Use, ctrl := ctrl : Rv32Decoded })

/-- Silicon Espresso-minimized control values latched on illegal 32-bit words (Spec v2 §5). -/
def illegalFill {var : QType → Type} {fn : QType → QType → Type}
    (insIn : QExpr var fn (.bits 32)) : QEExpr var fn Rv32Decoded :=
  (quartz|
    let ins := $insIn
    let subLess := match ins with
      | b"?1??_????_????_????_????_????_??11_?0??"
      | b"????_????_????_????_??1?_????_???1_?0??"
      | b"????_????_????_????_????_????_?1??_?0??" => true | _ => false
    let br1 := match ins with
      | b"????_????_????_????_????_????_???0_01??"
      | b"????_????_????_????_????_????_?1??_1???" => true | _ => false
    let br0 := match ins with | b"????_????_????_????_????_????_?1?0_0???" => true | _ => false
    let brCtrl := br1 ++ br0
    let isSf    := match ins with | b"????_??1?_????_????_??00_????_?1?1_????" => true | _ => false
    let memLrsc := match ins with | b"???1_????_????_????_????_????_????_1???" => true | _ => false
    let memAmo  := match ins with | b"???0_????_????_????_????_????_????_1???" => true | _ => false
    let rfWeRaw := match ins with
      | b"????_????_????_????_????_????_??0?_0???" | b"????_????_????_????_????_????_????_01??"
      | b"????_????_????_????_????_????_?0?1_????" | b"????_????_????_????_??1?_????_????_1???"
      | b"????_????_????_????_??1?_????_???1_????" | b"????_????_????_????_???1_????_???1_????"
      | b"????_????_????_????_????_????_?1??_1???" => true | _ => false
    let alu1 := match ins with | b"????_????_????_????_?1??_????_???1_?0??" => true | _ => false
    let alu0 := match ins with | b"????_????_????_????_?01?_????_???1_?0??" => true | _ => false
    let aluCtrl := alu1 ++ alu0
    let bypEx := match ins with
      | b"????_??0?_????_????_??1?_????_?01?_0???" | b"????_??0?_????_????_??00_????_??1?_????"
      | b"????_????_????_????_???0_????_??01_????" | b"????_????_????_????_??1?_????_??01_????"
      | b"????_????_????_????_????_????_????_01??" => true | _ => false
    let bypMem := match ins with
      | b"????_????_????_????_????_????_????_01??" | b"????_??0?_????_????_????_????_???1_????"
      | b"????_????_????_????_????_????_??01_????" | b"????_????_????_????_?1??_????_??1?_????"
      | b"????_????_????_????_????_????_?1??_????" => true | _ => false
    let env2 := match ins with | b"???0_????_???1_????_??00_????_?1?1_????" => true | _ => false
    let env1 := match ins with
      | b"???1_??0?_??0?_????_??00_????_?1?1_????" | b"???0_????_???0_????_??00_????_?1?1_????" =>
        true | _ => false
    let env0 := match ins with | b"????_??0?_???0_????_??00_????_?1?1_????" => true | _ => false
    let envCtrl := env2 ++ env1 ++ env0
    let isAes := match ins with | b"??10_????_????_????_??00_????_??11_?0??" => true | _ => false
    let isCsr := match ins with
      | b"????_????_????_????_??1?_????_?1?1_????" | b"????_????_????_????_???1_????_?1?1_????" =>
        true | _ => false
    let isDiv := match ins with | b"????_??1?_????_????_?1??_????_?01?_?0??" => true | _ => false
    let isMul := match ins with | b"??0?_??1?_????_????_?0??_????_?011_?0??" => true | _ => false
    let memEn := match ins with
      | b"????_????_????_????_????_????_?0?0_0???" | b"????_????_????_????_??1?_????_?0?0_????" =>
        true | _ => false
    let memMgmt := match ins with | b"????_????_????_????_?1??_????_?0??_1???" => true | _ => false
    let memWr := match ins with
      | b"????_????_????_????_????_????_??1?_0???" | b"???0_????_????_????_????_????_??1?_????"
      | b"????_1???_????_????_????_????_??1?_????" => true | _ => false
    let sh1 := match ins with | b"????_??0?_????_????_?101_????_?0?1_?0??" => true | _ => false
    let sh0 := match ins with
      | b"????_??0?_????_????_?001_????_?0?1_?0??" | b"?1??_????_????_????_??01_????_?0?1_?0??" =>
        true | _ => false
    let shCtrl := sh1 ++ sh0
    let s1_1 := match ins with
      | b"????_????_????_????_??0?_????_???0_?1??" | b"????_????_????_????_?1??_????_?1?1_????"
      | b"????_????_????_????_????_????_?1??_1???" => true | _ => false
    let s1_0 := match ins with
      | b"????_????_????_????_????_????_?0??_01??" | b"????_????_????_????_?1??_????_?1?1_????" =>
        true | _ => false
    let s1Ctrl := s1_1 ++ s1_0
    let s2_1 := match ins with
      | b"????_????_????_????_????_????_?010_????" | b"????_????_????_????_????_????_????_?1??" =>
        true | _ => false
    let s2_0 := match ins with
      | b"????_????_????_????_????_????_??0?_????" | b"????_????_????_????_????_????_????_?1??" =>
        true | _ => false
    let s2Ctrl := s2_1 ++ s2_0
    let s2Zero  := match ins with | b"????_????_????_????_????_????_?01?_?1??" => true | _ => false
    let lessUns := match ins with
      | b"????_????_????_????_?0?1_????_????_????" | b"????_????_????_????_??1?_????_???0_????" =>
        true | _ => false
    let rs1Use := match ins with
      | b"????_????_????_????_??1?_????_?0?0_????" | b"????_????_????_????_?1??_????_?0?0_????"
      | b"????_????_????_????_?0?1_????_????_?0??" | b"????_????_????_????_?01?_????_????_?0??"
      | b"????_????_????_????_????_????_???0_0???" | b"????_????_????_????_????_????_?0??_?0??" =>
        true | _ => false
    let rs2Use := match ins with
      | b"???0_????_????_????_????_????_?010_????" | b"????_1???_????_????_????_????_?010_????"
      | b"????_????_????_????_????_????_?01?_?0??" | b"????_????_????_????_????_????_??10_?0??" =>
        true | _ => false
    let aluBw := ins[12] ++ (ins[13:12] == 2#2)
    let ctrl : DecodedCtrl :=
      { aluBwCtrl := aluBw, aluCtrl := aluCtrl, branchCtrl := brCtrl
      , bypEx := bypEx, bypMem := bypMem
      , csrRdOp := ins[13:7] != 0x20#7, csrWrOp := !(ins[13] && (ins[19:15] == 0#5))
      , doEbreak := false, envCtrl := envCtrl
      , isAes := isAes, isCsr := isCsr, isDiv := isDiv, isMul := isMul
      , isRs1Signed := !ins[12], isRs2Signed := !ins[12]
      , isSfenceVma := isSf, isSfenceVma2 := isSf
      , memAmo := memAmo, memEn := memEn, memForceCons := ins[25] && (memLrsc || memAmo)
      , memLrsc := memLrsc, memMgmt := memMgmt, memWr := memWr
      , predBranched := (brCtrl == BranchCtrl.jal) || ((brCtrl == BranchCtrl.b) && ins[31])
      , rfWe := rfWeRaw && (ins[11:7] != 0#5), shiftCtrl := shCtrl
      , src1Ctrl := s1Ctrl, src2Ctrl := s2Ctrl
      , src2ForceZero := s2Zero && !subLess, srcLessUns := lessUns, srcUseSubLess := subLess }
    { legal := false, rs1Use := rs1Use, rs2Use := rs2Use, ctrl := ctrl : Rv32Decoded })

/-- Clean RV32 decoder: `if legal then ctrlOf ins cls else illegalFill ins` (Decision 15). -/
def rv32DecodeBody {var : QType → Type} {fn : QType → QType → Type}
    (insIn : QExpr var fn (.bits 32)) : QEExpr var fn Rv32Decoded :=
  (quartz|
    let ins := $insIn
    let cls := $rv32Classify(ins)
    let leg := $rv32LegalOfClass(cls)
    if leg then $ctrlOf(ins, cls) else $illegalFill(ins))

-- 6. Standalone `QFns` / `QCombModule` Kernels & Zero-Axiom `.Wf` Certificates (`<= std3`)

/-- Standalone RV32C `16 → 32` decompressor (`QFns` / `QCombModule`). -/
def rvcDecomp : QCombModule (.bits 16) (.bits 32) where
  name := "vex_rvc_decomp"
  body := fun _ _ => (quartz|
    fn vex_rvc_decomp(c : .bits 16) : .bits 32 :=
      $(rvcDecompBody (quartz| c)))

/-- Standalone RV32 legality checker (`QFns` / `QCombModule`). -/
def rv32Legal : QCombModule (.bits 32) .bool where
  name := "vex_rv32_legal"
  body := fun _ _ => (quartz|
    fn vex_rv32_legal(ins : .bits 32) : .bool :=
      let cls := $rv32Classify(ins)
      $rv32LegalOfClass(cls))

/-- Standalone RV32 full control decoder (`QFns` / `QCombModule`). -/
def rv32Decode : QCombModule (.bits 32) Rv32Decoded where
  name := "vex_rv32_decode"
  body := fun _ _ => (quartz|
    fn vex_rv32_decode(ins : .bits 32) : Rv32Decoded :=
      $(rv32DecodeBody (quartz| ins)))

theorem decode_dims :
    DecodedCtrl.size = 39 ∧
    Rv32Decoded.size = 42 ∧
    DecodedCtrl.hasNoPadding = true ∧
    Rv32Decoded.hasNoPadding = true := by decide

theorem rvcDecompBody_rel {var1 var2 : QType → Type} {fn1 fn2 : QType → QType → Type}
    {Γv : QVarCtx var1 var2} {Γf : QFnCtx fn1 fn2}
    {c1 c2 : _} (hc : QExprRel Γv Γf c1 c2) :
    QEExprRel Γv Γf (rvcDecompBody c1) (rvcDecompBody c2) := by
  unfold rvcDecompBody
  refine .letE _ hc fun _ _ => ?_
  quartz_wf_core

theorem rv32Classify_rel {var1 var2 : QType → Type} {fn1 fn2 : QType → QType → Type}
    {Γv : QVarCtx var1 var2} {Γf : QFnCtx fn1 fn2}
    {i1 i2 : _} (hi : QExprRel Γv Γf i1 i2) :
    QEExprRel Γv Γf (rv32Classify i1) (rv32Classify i2) := by
  unfold rv32Classify
  refine .letE _ hi fun _ _ => ?_
  quartz_wf_core

theorem rv32LegalOfClass_rel {var1 var2 : QType → Type} {fn1 fn2 : QType → QType → Type}
    {Γv : QVarCtx var1 var2} {Γf : QFnCtx fn1 fn2}
    {c1 c2 : _} (hc : QExprRel Γv Γf c1 c2) :
    QEExprRel Γv Γf (rv32LegalOfClass c1) (rv32LegalOfClass c2) := by
  unfold rv32LegalOfClass
  refine .letE _ hc fun _ _ => ?_
  quartz_wf_core

theorem ctrlOf_rel {var1 var2 : QType → Type} {fn1 fn2 : QType → QType → Type}
    {Γv : QVarCtx var1 var2} {Γf : QFnCtx fn1 fn2}
    {i1 i2 c1 c2 : _} (hi : QExprRel Γv Γf i1 i2) (hc : QExprRel Γv Γf c1 c2) :
    QEExprRel Γv Γf (ctrlOf i1 c1) (ctrlOf i2 c2) := by
  unfold ctrlOf
  refine .letE _ hi fun _ _ =>
    .letE _ (hc.mono (fun _ h => .tail _ h) (fun _ h => h)) fun _ _ => ?_
  quartz_wf_core

theorem illegalFill_rel {var1 var2 : QType → Type} {fn1 fn2 : QType → QType → Type}
    {Γv : QVarCtx var1 var2} {Γf : QFnCtx fn1 fn2}
    {i1 i2 : _} (hi : QExprRel Γv Γf i1 i2) :
    QEExprRel Γv Γf (illegalFill i1) (illegalFill i2) := by
  unfold illegalFill
  refine .letE _ hi fun _ _ => ?_
  quartz_wf_core

theorem rv32DecodeBody_rel {var1 var2 : QType → Type} {fn1 fn2 : QType → QType → Type}
    {Γv : QVarCtx var1 var2} {Γf : QFnCtx fn1 fn2}
    {i1 i2 : _} (hi : QExprRel Γv Γf i1 i2) :
    QEExprRel Γv Γf (rv32DecodeBody i1) (rv32DecodeBody i2) := by
  unfold rv32DecodeBody
  refine .letE _ hi fun _ _ =>
    .bind _ (rv32Classify_rel (.var (.head _))) fun _ _ =>
    .bind _ (rv32LegalOfClass_rel (.var (.head _))) fun _ _ =>
    .ite (.var (.head _))
      (ctrlOf_rel (.var (.tail _ (.tail _ (.head _)))) (.var (.tail _ (.head _))))
      (illegalFill_rel (.var (.tail _ (.tail _ (.head _)))))

theorem rvcDecomp_wf : rvcDecomp.Wf := by
  dsimp only [QCombModule.Wf, rvcDecomp, rvcDecompBody]; quartz_wf

theorem rv32Legal_wf : rv32Legal.Wf := by
  dsimp only [QCombModule.Wf, rv32Legal, rv32Classify, rv32LegalOfClass]; quartz_wf

theorem rv32Decode_wf : rv32Decode.Wf := by
  intro _ _ _ _
  dsimp only [rv32Decode]
  constructor; intro _ _; exact rv32DecodeBody_rel (.var (.head _))

end

end LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv.Decode
