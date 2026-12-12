/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Syntax
public import LeanQbe.T.Examples.Quartz.Transform
public import LeanQbe.T.Examples.Quartz.Wf
public import LeanQbe.T.Examples.Quartz.DbWf
public import LeanQbe.T.Examples.Quartz.Examples.Rv32iSpec
public import LeanQbe.T.Examples.Quartz.Examples.Rv32iAlu
public import LeanQbe.T.Examples.Quartz.TinySilicon.Tv0Bio.Spec
public import LeanQbe.T.Examples.Quartz.TinySilicon.Tv0Bio.Core
public import LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioV3.SpecV3
public import LeanQbe.T.Native.Std3Guard
import LeanQbe.T.Examples.Quartz.Elab.QuartzTermElab
import LeanQbe.T.Examples.Quartz.Elab.StructElab
meta import LeanQbe.T.Examples.Quartz.Elab.QuartzTermElab
meta import LeanQbe.T.Examples.Quartz.Elab.StructElab
meta import LeanQbe.T.Native.Std3Guard

/-!
# `TV0Bio v3` Single-Cycle Enabled `RV32EMC + Zbb + BIO-Light` Core in Quartz
(`LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioV3.CoreV3`)

Strictly Tier-0 (`<= std3`, `0` `sorry`, `0` warnings, `#assert_std3` on every public theorem)
synthesizable Quartz RTL for the **`TV0Bio v3`** processor core:
- **Exact Same `541`-FF State Schema (`tv0CoreStateTy`) as v2** (`15×32` GPRs `x1..x15` with `x0`
  hardwired `0`, `31`-bit `pcHi` with `pc[0]` hardwired `0`, sticky `halted`, single-cycle
  `BIO-Light` GPIO `bioOut`/`bioDir`/`bioMask`, `qwaitReq`/`qwaitMsk`).
- **Locked Shared Interfaces (`140`-bit `Tv0CoreV3In`, `226`-bit `Tv0CoreV3Out`):**
  - External multiplier port (`mulResult` in; `mulReq`, `mulF3`, `mulOpA`, `mulOpB` out) pairing
    directly with `MulUnit.qMulUnit` (`MUL`/`MULH`/`MULHSU`/`MULHU`).
  - Direct `nextPcFull` output pin for `SocV3`'s 1-CPI Loop Target Buffer.
- **Resource-Shared Single-Cycle `Zbb` ALU (`qRv32ZbbAluBody`):**
  - Reuses the 5-stage left/right barrel shifters (`mkSll5`/`mkShr5`) for `ROL`/`ROR`/`RORI`.
  - Shares one 5-stage `O(log 32)` binary-search tree (`qClz32Body`) for `CLZ`/`CTZ` via a
    zero-gate wire-permutation `qBitrev32` built on `REV8`.
  - Shares bitwise logic with a single negated-operand mux for `ANDN`/`ORN`/`XNOR`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioV3.CoreV3

open LeanQbe.T.Examples.Quartz
open LeanQbe.T.Examples.Quartz.Elab
open LeanQbe.T.Examples.Quartz.Examples.Rv32iSpec
open LeanQbe.T.Examples.Quartz.Examples.Rv32iAlu
open LeanQbe.T.Examples.Quartz.TinySilicon.Tv0Bio.Spec
open LeanQbe.T.Examples.Quartz.TinySilicon.Tv0Bio.Core
open LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioV3.SpecV3

public section

-- Re-export `tv0CoreStateTy` and core state helpers so `SocV3` sees a single cohesive core API.
export LeanQbe.T.Examples.Quartz.TinySilicon.Tv0Bio.Core
  (tv0CoreStateTy coreStateReset coreStateToArch coreStateToArch_wf coreStateReset_toArch
   qReadRegBio qIsLegalReg qExtractLoadData qAlignStoreData)

/-! ## 1. Locked `CoreV3` Input & Output Structs (`140` bits in, `226` bits out) -/

-- `Tv0CoreV3In` (`140` bits, zero padding).
quartz_struct! Tv0CoreV3In where
  rstN       : BitVec 1
  en         : BitVec 1
  instr      : BitVec 32
  instrValid : BitVec 1
  isComp     : BitVec 1
  rdata      : BitVec 32
  mulResult  : BitVec 32
  bioIn      : BitVec 8
  cycleCnt   : BitVec 32

-- `Tv0CoreV3Out` (`226` bits, zero padding): exact 12 `Tv0CoreOut` fields + Mul & LTB pins.
quartz_struct! Tv0CoreV3Out where
  pc         : BitVec 32
  memIsLoad  : BitVec 1
  memIsStore : BitVec 1
  memAddr    : BitVec 32
  memWdata   : BitVec 32
  memWstrb   : BitVec 4
  memF3      : BitVec 3
  halted     : BitVec 1
  bioOut     : BitVec 8
  bioDir     : BitVec 8
  qwaitReq   : BitVec 1
  qwaitMsk   : BitVec 4
  mulReq     : BitVec 1
  mulF3      : BitVec 2
  mulOpA     : BitVec 32
  mulOpB     : BitVec 32
  nextPcFull : BitVec 32

end

@[expose] public section

/-! ## 2. Projection Helpers & Bitwidth Layout Theorem -/

/-- Project `Tv0CoreV3Out` memory fields to `Tv0MemOp`. -/
def coreV3OutToMemOp (o : Tv0CoreV3Out) : Tv0MemOp where
  isLoad  := o.memIsLoad == 1#1
  isStore := o.memIsStore == 1#1
  addr    := o.memAddr
  wdata   := o.memWdata
  wstrb   := o.memWstrb
  funct3  := o.memF3

/-- Project `Tv0CoreV3Out` multiplier fields to `Tv0MulReq`. -/
def coreV3OutToMulReq (o : Tv0CoreV3Out) : Tv0MulReq where
  req := o.mulReq == 1#1
  f3  := o.mulF3
  opA := o.mulOpA
  opB := o.mulOpB

theorem coreV3_sizes :
    tv0CoreStateTy.size = 541 ∧ tv0CoreStateTy.hasNoPadding = true ∧
    Tv0CoreV3In.qtype.size = 140 ∧ Tv0CoreV3In.qtype.hasNoPadding = true ∧
    Tv0CoreV3Out.qtype.size = 226 ∧ Tv0CoreV3Out.qtype.hasNoPadding = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## 3. Shared `RV32I + Zbb` Combinational ALU (`qRv32ZbbAluBody`) -/

/-- Pure 5-bit ALU + `Zbb` operation evaluator (`0..15` = `AluOp`, `16..25` = `Zbb`). -/
def evalAluZbb (op : BitVec 5) (a b : BitVec 32) : BitVec 32 :=
  if op.getLsbD 4 then
    if op == 16#5 then andn32 a b
    else if op == 17#5 then orn32 a b
    else if op == 18#5 then xnor32 a b
    else if op == 19#5 then rol32 a b
    else if op == 20#5 then ror32 a b
    else if op == 21#5 then clz32 a
    else if op == 22#5 then ctz32 a
    else if op == 23#5 then sextB32 a
    else if op == 24#5 then sextH32 a
    else if op == 25#5 then rev8_32 a
    else a + b
  else
    (AluOp.ofBv (op.extractLsb' 0 4)).eval a b

/-- Zero-gate wire-permutation 8-bit reversal in Quartz. -/
@[reducible] def qBitrev8 {var fn} (b : QExpr var fn (.bits 8)) : QExpr var fn (.bits 8) :=
  (quartz| ((($b[0] ++ $b[1]) ++ ($b[2] ++ $b[3])) ++ (($b[4] ++ $b[5]) ++ ($b[6] ++ $b[7]))))

/-- Zero-gate wire-permutation 32-bit reversal in Quartz (builds on `qBitrev8`). -/
def qBitrev32 {var fn} (a : QExpr var fn (.bits 32)) : QExpr var fn (.bits 32) :=
  (quartz|
    ((($(qBitrev8 (quartz| $a[7:0])) ++ $(qBitrev8 (quartz| $a[15:8]))) ++
      $(qBitrev8 (quartz| $a[23:16]))) ++ $(qBitrev8 (quartz| $a[31:24]))))

/-- 5-stage `O(log 32)` binary-search tree for `CLZ` (`32#32` when `x = 0#32`). -/
def qClz32Body {var fn} (x : QExpr var fn (.bits 32)) : QEExpr var fn (.bits 32) :=
  (quartz|
    let z16 := ($x[31:16] == 0#16)
    let v16 := if z16 then $x[15:0] else $x[31:16]
    let z8  := (v16[15:8] == 0#8)
    let v8  := if z8 then v16[7:0] else v16[15:8]
    let z4  := (v8[7:4] == 0#4)
    let v4  := if z4 then v8[3:0] else v8[7:4]
    let z2  := (v4[3:2] == 0#2)
    let v2  := if z2 then v4[1:0] else v4[3:2]
    let z1  := (v2[1] == 0#1)
    let cnt5 := ((((z16 ++ z8) ++ z4) ++ z2) ++ z1)
    if $x == 0#32 then 32#32 else zext(32, cnt5))

/-- Shared `RV32I + Zbb` combinational ALU body:
- Reuses `mkSll5` & `mkShr5` barrel shifters for `SLL`/`SRL`/`SRA`/`ROL`/`ROR`/`RORI`.
- Shares one 5-stage `qClz32Body` tree for `CLZ` and `CTZ` (via zero-gate `qBitrev8`).
- Shares bitwise logic for `AND`/`ANDN`, `OR`/`ORN`, `XOR`/`XNOR`. -/
def qRv32ZbbAluBody {var fn}
    (op : QExpr var fn (.bits 5)) (a b : QExpr var fn (.bits 32)) :
    QEExpr var fn (.bits 32) :=
  let isSub   := (quartz| $op == 8#5)
  let isSll   := (quartz| $op == 1#5)
  let isSlt   := (quartz| $op == 2#5)
  let isSltu  := (quartz| $op == 3#5)
  let isXor   := (quartz| $op == 4#5)
  let isSrl   := (quartz| $op == 5#5)
  let isSra   := (quartz| $op == 13#5)
  let isOr    := (quartz| $op == 6#5)
  let isAnd   := (quartz| $op == 7#5)
  let isAndn  := (quartz| $op == 16#5)
  let isOrn   := (quartz| $op == 17#5)
  let isXnor  := (quartz| $op == 18#5)
  let isRol   := (quartz| $op == 19#5)
  let isRor   := (quartz| $op == 20#5)
  let isClz   := (quartz| $op == 21#5)
  let isCtz   := (quartz| $op == 22#5)
  let isSextB := (quartz| $op == 23#5)
  let isSextH := (quartz| $op == 24#5)
  let isRev8  := (quartz| $op == 25#5)
  (quartz|
    let addRes  := $a + $b
    let subRes  := $a - $b
    let sltRes  := zext(32, $a .< $b)
    let sltuRes := zext(32, $a < $b)
    let bInv    := if ($isAndn || $isOrn) then ~~~$b else $b
    let andRes  := $a &&& bInv
    let orRes   := $a ||| bInv
    let xorRaw  := $a ^^^ $b
    let xorRes  := if $isXnor then ~~~xorRaw else xorRaw
    let sextB   := sext(32, $a[7:0])
    let sextH   := sext(32, $a[15:0])
    let b0 := $a[7:0]
    let b1 := $a[15:8]
    let b2 := $a[23:16]
    let b3 := $a[31:24]
    let rev8Res   := (((b0 ++ b1) ++ b2) ++ b3)
    let bitrevRes := $(qBitrev32 a)
    let clzIn  := if $isCtz then bitrevRes else $a
    let clzRes := $(qClz32Body (quartz| clzIn))
    let sh5    := $b[4:0]
    let neg5   := 0#5 - sh5
    let sllSh  := zext(32, if $isRor then neg5 else sh5)
    let shrSh  := zext(32, if $isRol then neg5 else sh5)
    $(mkSll5 a (quartz| sllSh) fun sllR =>
      mkShr5 isSra a (quartz| shrSh) fun shrR =>
        (quartz|
          let rotRes := $sllR ||| $shrR
          if $isSub then subRes
          else if $isSll then $sllR
          else if $isSlt then sltRes
          else if $isSltu then sltuRes
          else if ($isXor || $isXnor) then xorRes
          else if ($isSrl || $isSra) then $shrR
          else if ($isOr || $isOrn) then orRes
          else if ($isAnd || $isAndn) then andRes
          else if ($isRol || $isRor) then rotRes
          else if ($isClz || $isCtz) then clzRes
          else if $isSextB then sextB
          else if $isSextH then sextH
          else if $isRev8 then rev8Res
          else addRes)))

/-! ## 4. Complete Single-Cycle Enabled `TV0Bio v3` Core (`qTv0CoreV3`) -/

/-- Inner step body of `qTv0CoreV3` parameterized by `aluFn` (`RV32I + Zbb`) and `brFn`. -/
def qTv0CoreV3Body {var fn}
    (arg : var (.pair tv0CoreStateTy Tv0CoreV3In.qtype))
    (aluFn : fn (.pair (.bits 5) (.pair (.bits 32) (.bits 32))) (.bits 32))
    (brFn  : fn (.pair (.bits 3) (.pair (.bits 32) (.bits 32))) .bool) :
    QEExpr var fn (.pair tv0CoreStateTy Tv0CoreV3Out.qtype) :=
  (quartz|
    let st := arg.1
    let inp := arg.2
    let pc := st.pcHi ++ 0#1
    let instr := inp.instr
    let opc := instr[6:0]
    let rd  := instr[11:7]
    let f3  := instr[14:12]
    let rs1 := instr[19:15]
    let rs2 := instr[24:20]
    let f7  := instr[31:25]
    -- Immediates (I, S, B, U, J)
    let immI := sext(32, instr[31:20])
    let immS := sext(32, instr[31:25] ++ instr[11:7])
    let immB := sext(32, instr[31] ++ instr[7] ++ instr[30:25] ++ instr[11:8] ++ 0#1)
    let immU := instr[31:12] ++ 0#12
    let immJ := sext(32, instr[31] ++ instr[19:12] ++ instr[20] ++ instr[30:21] ++ 0#1)
    -- Register reads (GPR x0..x15 + BIO-Light x20..x25)
    let v1 := $(qReadRegBio (quartz| st.regs) (quartz| st.bioOut) (quartz| st.bioDir)
                  (quartz| st.bioMask) (quartz| inp.bioIn) (quartz| inp.cycleCnt) (quartz| rs1))
    let v2 := $(qReadRegBio (quartz| st.regs) (quartz| st.bioOut) (quartz| st.bioDir)
                  (quartz| st.bioMask) (quartz| inp.bioIn) (quartz| inp.cycleCnt) (quartz| rs2))
    let rdOk  := $(qIsLegalReg (quartz| rd))
    let rs1Ok := $(qIsLegalReg (quartz| rs1))
    let rs2Ok := $(qIsLegalReg (quartz| rs2))
    -- Base opcode classification
    let isLui    := opc == 55#7
    let isAuipc  := opc == 23#7
    let isJal    := opc == 111#7
    let isJalr   := opc == 103#7
    let isBranch := opc == 99#7
    let isLoad   := opc == 3#7
    let isStore  := opc == 35#7
    let isOpImm  := opc == 19#7
    let isOp     := opc == 51#7
    let isFence  := opc == 15#7
    -- Zbb & RV32M decode classification
    let isZbbRori  := (f3 == 5#3) && (f7 == 0x30#7)
    let isZbbUnF7  := (f3 == 1#3) && (f7 == 0x30#7)
    let isZbbClz   := isZbbUnF7 && (rs2 == 0#5)
    let isZbbCtz   := isZbbUnF7 && (rs2 == 1#5)
    let isZbbSextB := isZbbUnF7 && (rs2 == 4#5)
    let isZbbSextH := isZbbUnF7 && (rs2 == 5#5)
    let isZbbRev8  := (f3 == 5#3) && (f7 == 0x34#7) && (rs2 == 24#5)
    let isZbbImm   := isZbbRori || isZbbClz || isZbbCtz || isZbbSextB || isZbbSextH || isZbbRev8
    let isZbbAndn  := (f7 == 0x20#7) && (f3 == 7#3)
    let isZbbOrn   := (f7 == 0x20#7) && (f3 == 6#3)
    let isZbbXnor  := (f7 == 0x20#7) && (f3 == 4#3)
    let isZbbRol   := (f7 == 0x30#7) && (f3 == 1#3)
    let isZbbRor   := (f7 == 0x30#7) && (f3 == 5#3)
    let isZbbReg   := isZbbAndn || isZbbOrn || isZbbXnor || isZbbRol || isZbbRor
    let isMulOp    := (f7 == 1#7) &&
                      ((f3 == 0#3) || (f3 == 1#3) || (f3 == 2#3) || (f3 == 3#3))
    -- 5-bit ALU+Zbb opcode & Branch execution
    let aluBit3 :=
      if isOp then f7[5]
      else if isOpImm && (f3 == 5#3) then f7[5]
      else 0#1
    let baseAlu5 := (0#1 ++ aluBit3) ++ f3
    let zbbImmOp5 :=
      if isZbbRori then 20#5
      else if isZbbRev8 then 25#5
      else if isZbbClz then 21#5
      else if isZbbCtz then 22#5
      else if isZbbSextB then 23#5
      else 24#5
    let zbbRegOp5 :=
      if isZbbAndn then 16#5
      else if isZbbOrn then 17#5
      else if isZbbXnor then 18#5
      else if isZbbRol then 19#5
      else 20#5
    let aluOp5 :=
      if isOpImm && isZbbImm then zbbImmOp5
      else if isOp && isZbbReg then zbbRegOp5
      else baseAlu5
    let aluOpB := if isOpImm then immI else v2
    let aluRes := aluFn(aluOp5, v1, aluOpB)
    let brCond := brFn(f3, v1, v2)
    -- Shared address / PC arithmetic
    let pcInc     := if inp.isComp then 2#32 else 4#32
    let pcNextSeq := pc + pcInc
    let pcImm     := pc + (if isAuipc then immU else if isJal then immJ else immB)
    let jalrTgt   := (v1 + immI) &&& 0xFFFFFFFE#32
    let memAddr   := v1 + (if isStore then immS else immI)
    let memOff    := memAddr[1:0]
    let memAlOk   :=
      if (f3 == 0#3) || (f3 == 4#3) then true
      else if (f3 == 1#3) || (f3 == 5#3) then (memOff[0] == 0#1)
      else if f3 == 2#3 then (memOff == 0#2)
      else false
    -- Per-opcode legality checks (invalid => sticky HALT)
    let validLoadF3   := (f3 == 0#3) || (f3 == 1#3) || (f3 == 2#3) || (f3 == 4#3) || (f3 == 5#3)
    let validStoreF3  := (f3 == 0#3) || (f3 == 1#3) || (f3 == 2#3)
    let validBranchF3 := (f3 == 0#3) || (f3 == 1#3) || (f3 == 4#3) || (f3 == 5#3) ||
                         (f3 == 6#3) || (f3 == 7#3)
    let isImmShift := (f3 == 1#3) || (f3 == 5#3)
    let immShiftOk := ((f3 == 1#3) && (f7 == 0#7)) ||
                      ((f3 == 5#3) && ((f7 == 0#7) || (f7 == 32#7)))
    let opF7Ok     := (f7 == 0#7) || ((f7 == 32#7) && ((f3 == 0#3) || (f3 == 5#3)))
    let okLui    := isLui && rdOk
    let okAuipc  := isAuipc && rdOk
    let okJal    := isJal && rdOk && (pcImm[0] == 0#1)
    let okJalr   := isJalr && (f3 == 0#3) && rs1Ok && rdOk && (jalrTgt[0] == 0#1)
    let okBranch := isBranch && validBranchF3 && rs1Ok && rs2Ok &&
                    ((!brCond) || (pcImm[0] == 0#1))
    let okLoad   := isLoad && validLoadF3 && rs1Ok && rdOk && memAlOk
    let okStore  := isStore && validStoreF3 && rs1Ok && rs2Ok && memAlOk
    let okOpImm  := isOpImm && rs1Ok && rdOk && ((!isImmShift) || immShiftOk || isZbbImm)
    let okOp     := isOp && rs1Ok && rs2Ok && rdOk && (opF7Ok || isZbbReg || isMulOp)
    let okMul    := isOp && rs1Ok && rs2Ok && rdOk && isMulOp
    let okFence  := isFence && (f3 == 0#3)
    let instrOk  := inp.instrValid &&
      (okLui || okAuipc || okJal || okJalr || okBranch ||
       okLoad || okStore || okOpImm || okOp || okFence)
    let doHalt   := !instrOk
    -- Load data extraction & store alignment
    let ldVal := $(qExtractLoadData (quartz| inp.rdata) (quartz| memOff) (quartz| f3))
    let stPair := $(qAlignStoreData (quartz| v2) (quartz| memOff) (quartz| f3))
    let stWd := stPair.1
    let stWs := stPair.2
    -- Writeback value & write-enable
    let doWb := instrOk && (okLui || okAuipc || okJal || okJalr || okLoad || okOpImm || okOp)
    let wbVal :=
      if okLui then immU
      else if okAuipc then pcImm
      else if okJal || okJalr then pcNextSeq
      else if okLoad then ldVal
      else if okMul then inp.mulResult
      else aluRes
    let nextPcFull :=
      if okJal then pcImm
      else if okJalr then jalrTgt
      else if okBranch && brCond then pcImm
      else pcNextSeq
    -- Register file (x1..x15) & BIO-Light (x20..x25) single-cycle updates
    let wrGpr := doWb && (rd[4] == 0#1) && (rd != 0#5)
    let rdIdx4 := rd[3:0] - 1#4
    let regsUpd := if wrGpr then st.regs[rdIdx4 := wbVal] else st.regs
    let wb8 := wbVal[7:0]
    let bioOutUpd :=
      if doWb && (rd == 21#5) then
        (st.bioOut &&& (~~~st.bioMask)) ||| (wb8 &&& st.bioMask)
      else if doWb && (rd == 22#5) then
        st.bioOut ||| (wb8 &&& st.bioMask)
      else if doWb && (rd == 23#5) then
        st.bioOut &&& (wb8 ||| (~~~st.bioMask))
      else st.bioOut
    let bioDirUpd  := if doWb && (rd == 24#5) then wb8 else st.bioDir
    let bioMaskUpd := if doWb && (rd == 25#5) then wb8 else st.bioMask
    let qwReqUpd   := doWb && (rd == 20#5)
    let qwMskUpd   := if doWb && (rd == 20#5) then wbVal[3:0] else st.qwaitMsk
    let stExec : tv0CoreStateTy :=
      if doHalt then
        { st with halted := true, qwaitReq := false }
      else
        { regs := regsUpd, pcHi := nextPcFull[31:1], halted := false
        , bioOut := bioOutUpd, bioDir := bioDirUpd, bioMask := bioMaskUpd
        , qwaitReq := qwReqUpd, qwaitMsk := qwMskUpd }
    let stNext : tv0CoreStateTy :=
      if !inp.rstN then const(coreStateReset)
      else if (!inp.en) || st.halted then st
      else stExec
    let active     := inp.rstN && (!st.halted) && inp.instrValid
    let outIsLoad  := active && okLoad
    let outIsStore := active && okStore
    let outMulReq  := active && okMul
    let outNextPc  :=
      if !inp.rstN then 0#32
      else if active && instrOk then nextPcFull
      else pc
    let out : Tv0CoreV3Out.qtype :=
      { pc         := pc
      , memIsLoad  := outIsLoad
      , memIsStore := outIsStore
      , memAddr    := if outIsLoad || outIsStore then memAddr else 0#32
      , memWdata   := if outIsStore then stWd else 0#32
      , memWstrb   := if outIsStore then stWs else 0#4
      , memF3      := if outIsLoad || outIsStore then f3 else 0#3
      , halted     := st.halted
      , bioOut     := st.bioOut
      , bioDir     := st.bioDir
      , qwaitReq   := st.qwaitReq
      , qwaitMsk   := st.qwaitMsk
      , mulReq     := outMulReq
      , mulF3      := if outMulReq then f3[1:0] else 0#2
      , mulOpA     := if outMulReq then v1 else 0#32
      , mulOpB     := if outMulReq then v2 else 0#32
      , nextPcFull := outNextPc }
    (stNext, out))

/-- Closed modular `QFns` for `qTv0CoreV3` (with shared `tv0_v3_alu` and `tv0_v3_br` callees). -/
def qTv0CoreV3 {var fn} :
    QFns var fn (.pair tv0CoreStateTy Tv0CoreV3In.qtype)
      (.pair tv0CoreStateTy Tv0CoreV3Out.qtype) :=
  .letFn "tv0_v3_alu" "ai" (fun ai =>
      qRv32ZbbAluBody (quartz| ai.1) (quartz| ai.2.1) (quartz| ai.2.2)) fun aluFn =>
  .letFn "tv0_v3_br" "bi" (fun bi =>
      rv32iBranchBody (quartz| bi.1) (quartz| bi.2.1) (quartz| bi.2.2)) fun brFn =>
  .retFn "tv0_core_v3" "arg" fun arg =>
    qTv0CoreV3Body arg aluFn brFn

/-! ## 5. PHOAS Well-Formedness, Reset, Stutter, & Halt Proofs (`<= std3`) -/

theorem qTv0CoreV3_wf : QFns.Wf (fun var fn => qTv0CoreV3 (var := var) (fn := fn)) :=
  QFns.wf_of_roundtrip (fun var fn => qTv0CoreV3 (var := var) (fn := fn)) (fun _ _ => rfl)

/-- Active-low synchronous reset unconditionally clears `qTv0CoreV3` to `coreStateReset`. -/
theorem qTv0CoreV3_reset_clears (st : tv0CoreStateTy.interp) (inp : Tv0CoreV3In)
    (hRst : inp.rstN = 0#1) :
    (qTv0CoreV3.interp (st, inp.toQ)).1 = coreStateReset := by
  rcases st with ⟨regs, pcHi, halted, bioOut, bioDir, bioMask, qwaitReq, qwaitMsk, ⟨⟩⟩
  rcases inp with ⟨rn, en, instr, iv, ic, rdata, mulRes, bioIn, cyc⟩
  dsimp only at hRst ⊢
  subst hRst
  rfl

private theorem bv1_if_or_left {α : Type} (c : BitVec 1) (t f : α) :
    (if ((1#1 ||| c) != 0#1) = true then t else f) = t := by
  have h : ((1#1 ||| c) != 0#1) = true := by revert c; decide
  rw [h]; rfl

private theorem bv1_if_or_right {α : Type} (c : BitVec 1) (t f : α) :
    (if ((c ||| 1#1) != 0#1) = true then t else f) = t := by
  have h : ((c ||| 1#1) != 0#1) = true := by revert c; decide
  rw [h]; rfl

private theorem bv1_and_10_and (x y : BitVec 1) : ((1#1 &&& (0#1 &&& x)) &&& y) = 0#1 := by
  revert x y; decide

/-- Disabled cycles (`en = 0`, `rstN = 1`) are an exact no-op stutter on `qTv0CoreV3`. -/
theorem qTv0CoreV3_stutter_disabled (st : tv0CoreStateTy.interp) (inp : Tv0CoreV3In)
    (hRst : inp.rstN = 1#1) (hEn : inp.en = 0#1) :
    (qTv0CoreV3.interp (st, inp.toQ)).1 = st := by
  rcases st with ⟨regs, pcHi, halted, bioOut, bioDir, bioMask, qwaitReq, qwaitMsk, ⟨⟩⟩
  rcases inp with ⟨rn, en, instr, iv, ic, rdata, mulRes, bioIn, cyc⟩
  dsimp only at hRst hEn ⊢
  subst hRst; subst hEn
  exact bv1_if_or_left halted _ _

/-- Sticky `HALT` is absorbing: once `halted = 1` (with `rstN = 1`), state never changes and
no memory load, memory store, or multiply request can ever be issued. -/
theorem qTv0CoreV3_halt_absorbing (st : tv0CoreStateTy.interp) (inp : Tv0CoreV3In)
    (hRst : inp.rstN = 1#1) (hHalt : st.2.2.1 = 1#1) :
    let res := qTv0CoreV3.interp (st, inp.toQ)
    let out := Tv0CoreV3Out.ofQ res.2
    res.1 = st ∧ out.memIsLoad = 0#1 ∧ out.memIsStore = 0#1 ∧
    out.mulReq = 0#1 ∧ out.halted = 1#1 := by
  rcases st with ⟨regs, pcHi, halted, bioOut, bioDir, bioMask, qwaitReq, qwaitMsk, ⟨⟩⟩
  rcases inp with ⟨rn, en, instr, iv, ic, rdata, mulRes, bioIn, cyc⟩
  dsimp only at hRst hHalt ⊢
  subst hRst; subst hHalt
  exact ⟨bv1_if_or_right _ _ _, bv1_and_10_and _ _, bv1_and_10_and _ _, bv1_and_10_and _ _, rfl⟩

/-! ## 6. Bit-Exact `qClz32Body` & `qRv32ZbbAluBody` Equivalence Proofs (`<= std3`) -/

private def clzWNat : (w : Nat) → BitVec w → Nat
  | w, x =>
    let rec go : Nat → Nat
      | 0 => w
      | k + 1 => if x.getLsbD k then w - 1 - k else go k
    go w

private theorem clzWNat_go_shift {w : Nat} (x : BitVec w) (m : Nat) (y : BitVec m) :
    ∀ k, k ≤ m → m + m ≤ w → (∀ j, j < k → x.getLsbD (m + j) = y.getLsbD j) →
      (∃ j, j < k ∧ y.getLsbD j = true) →
      clzWNat.go w x (m + k) = (w - m - m) + clzWNat.go m y k := by
  intro k
  induction k with
  | zero =>
    intro _ _ _ ⟨j, hj, _⟩; omega
  | succ k ih =>
    intro hkm hmk hEq hEx
    have hm1 : m + (k + 1) = (m + k) + 1 := by omega
    rw [hm1]
    unfold clzWNat.go
    rw [hEq k (Nat.lt_succ_self k)]
    cases hy : y.getLsbD k
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hEx' : ∃ j, j < k ∧ y.getLsbD j = true := by
        obtain ⟨j, hjk, hyt⟩ := hEx
        by_cases hjeq : j = k
        · subst hjeq; rw [hy] at hyt; cases hyt
        · exact ⟨j, by omega, hyt⟩
      exact ih (by omega) (by omega) (fun j hj => hEq j (by omega)) hEx'
    · simp only [↓reduceIte]; omega

private theorem clzWNat_go_lo {w : Nat} (x : BitVec w) (m : Nat) (y : BitVec m) :
    ∀ k, k ≤ m → m ≤ w → (∀ j, j < k → x.getLsbD j = y.getLsbD j) →
      (∃ j, j < k ∧ y.getLsbD j = true) →
      clzWNat.go w x k = (w - m) + clzWNat.go m y k := by
  intro k
  induction k with
  | zero =>
    intro _ _ _ ⟨j, hj, _⟩; omega
  | succ k ih =>
    intro hkm hmw hEq hEx
    unfold clzWNat.go
    rw [hEq k (Nat.lt_succ_self k)]
    cases hy : y.getLsbD k
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hEx' : ∃ j, j < k ∧ y.getLsbD j = true := by
        obtain ⟨j, hjk, hyt⟩ := hEx
        by_cases hjeq : j = k
        · subst hjeq; rw [hy] at hyt; cases hyt
        · exact ⟨j, by omega, hyt⟩
      exact ih (by omega) hmw (fun j hj => hEq j (by omega)) hEx'
    · simp only [↓reduceIte]; omega

private theorem bv_ne_zero_exists_bit {w : Nat} (x : BitVec w) (hne : x ≠ 0#w) :
    ∃ j, j < w ∧ x.getLsbD j = true := by
  suffices ∀ n, n ≤ w → (∀ j, j < n → x.getLsbD j = false) ∨ (∃ j, j < n ∧ x.getLsbD j = true) by
    rcases this w (Nat.le_refl w) with hall | hex
    · exfalso
      apply hne
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp [hall i hi]
    · exact hex
  intro n
  induction n with
  | zero => intro _; left; intro j hj; omega
  | succ k ih =>
    intro hkw
    cases hbit : x.getLsbD k
    · rcases ih (by omega) with hall | hex
      · left; intro j hj
        by_cases hjeq : j = k
        · subst hjeq; exact hbit
        · exact hall j (by omega)
      · right; obtain ⟨j, hj, hjt⟩ := hex; exact ⟨j, by omega, hjt⟩
    · right; exact ⟨k, Nat.lt_succ_self k, hbit⟩

private theorem clzWNat_go_succ (w k : Nat) (x : BitVec w) :
    clzWNat.go w x (k + 1) = if x.getLsbD k then w - 1 - k else clzWNat.go w x k := rfl

private theorem clzWNat_split (m : Nat) (x : BitVec (m + m)) (hne : x ≠ 0#(m + m)) :
    let hi := x.extractLsb' m m
    let lo := x.extractLsb' 0 m
    ((hi == 0#m) = true → lo ≠ 0#m ∧ clzWNat (m + m) x = m + clzWNat m lo) ∧
    ((hi == 0#m) = false → hi ≠ 0#m ∧ clzWNat (m + m) x = clzWNat m hi) := by
  dsimp only [clzWNat]
  constructor
  · intro hhi0
    have hhiEq : x.extractLsb' m m = 0#m := beq_iff_eq.mp hhi0
    have htopZ : ∀ j, j < m → x.getLsbD (m + j) = false := by
      intro j hj
      have h := congrArg (fun v : BitVec m => v.getLsbD j) hhiEq
      simpa [BitVec.getLsbD_extractLsb', hj] using h
    have hloNe : x.extractLsb' 0 m ≠ 0#m := by
      intro hlo0
      apply hne
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      by_cases him : i < m
      · have h := congrArg (fun v : BitVec m => v.getLsbD i) hlo0
        simpa [BitVec.getLsbD_extractLsb', him] using h
      · have h := htopZ (i - m) (by omega)
        have heq : m + (i - m) = i := by omega
        rw [heq] at h; simpa using h
    refine ⟨hloNe, ?_⟩
    have hgoTop : ∀ k, k ≤ m → clzWNat.go (m + m) x (m + k) = clzWNat.go (m + m) x m := by
      intro k
      induction k with
      | zero => intro _; rfl
      | succ k ih =>
        intro hk
        have hm1 : m + (k + 1) = (m + k) + 1 := by omega
        rw [hm1, clzWNat_go_succ, htopZ k (by omega)]
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact ih (by omega)
    rw [hgoTop m (Nat.le_refl m)]
    have hEx := bv_ne_zero_exists_bit (x.extractLsb' 0 m) hloNe
    have hres := clzWNat_go_lo x m (x.extractLsb' 0 m) m (Nat.le_refl m) (by omega)
      (fun j hj => by simp [hj]) hEx
    simpa [Nat.add_sub_cancel] using hres
  · intro hhiNe
    have hhiNe' : x.extractLsb' m m ≠ 0#m := by
      intro heq; rw [heq] at hhiNe; simp at hhiNe
    refine ⟨hhiNe', ?_⟩
    have hEx := bv_ne_zero_exists_bit (x.extractLsb' m m) hhiNe'
    have hres := clzWNat_go_shift x m (x.extractLsb' m m) m (Nat.le_refl m) (Nat.le_refl _)
      (fun j hj => by simp [hj]) hEx
    have hsub : m + m - m - m = 0 := by omega
    rw [hsub, Nat.zero_add] at hres
    exact hres

private theorem clzWNat_2_eq (v : BitVec 2) (hne : v ≠ 0#2) :
    clzWNat 2 v = if (v.extractLsb' 1 1 == 0#1) = true then 1 else 0 := by
  have hv : v = 0#2 ∨ v = 1#2 ∨ v = 2#2 ∨ v = 3#2 := by revert v; decide
  rcases hv with rfl | rfl | rfl | rfl
  · exact absurd rfl hne
  · rfl
  · rfl
  · rfl

private theorem bv5_pack_bits_toNat (b4 b3 b2 b1 b0 : Bool) :
    (((((BitVec.ofBool b4 ++ BitVec.ofBool b3) ++ BitVec.ofBool b2) ++
       BitVec.ofBool b1) ++ BitVec.ofBool b0 : BitVec 5).setWidth 32) =
    BitVec.ofNat 32
      ((if b4 then 16 else 0) + (if b3 then 8 else 0) +
       (if b2 then 4 else 0) + (if b1 then 2 else 0) + (if b0 then 1 else 0)) := by
  cases b4 <;> cases b3 <;> cases b2 <;> cases b1 <;> cases b0 <;> decide

private theorem bv_cast_eq {n : Nat} {h : n = n} (x : BitVec n) : x.cast h = x := rfl

private theorem bv1_ofBool_bne0 (b : Bool) : (BitVec.ofBool b != 0#1) = b := by
  cases b <;> rfl

/-- Exact denotational equivalence of the 5-stage binary tree `qClz32Body` with `SpecV3.clz32`. -/
theorem qClz32Body_eq_spec (ex : QExpr QType.interp QType.interpFn (.bits 32)) :
    (qClz32Body ex).interp = SpecV3.clz32 ex.interp := by
  dsimp only [qClz32Body, QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp]
  simp only [bv_cast_eq, bv1_ofBool_bne0]
  generalize ex.interp = x
  by_cases hz : x = 0#32
  · subst hz; rfl
  · have hEqF : (x == 0#32) = false := beq_false_of_ne hz
    simp only [hEqF, Bool.false_eq_true, ↓reduceIte]
    have hclz : SpecV3.clz32 x = BitVec.ofNat 32 (clzWNat 32 x) := rfl
    rw [hclz, bv5_pack_bits_toNat]
    congr 1
    have h16 := clzWNat_split 16 x hz
    dsimp only at h16
    cases h16c : (x.extractLsb' 16 16 == 0#16)
    · obtain ⟨hne16, hval16⟩ := h16.2 h16c
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
      rw [hval16]
      generalize x.extractLsb' 16 16 = v16 at hne16 ⊢
      have h8 := clzWNat_split 8 v16 hne16
      dsimp only at h8
      cases h8c : (v16.extractLsb' 8 8 == 0#8)
      · obtain ⟨hne8, hval8⟩ := h8.2 h8c
        simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]; rw [hval8]
        generalize v16.extractLsb' 8 8 = v8 at hne8 ⊢
        have h4 := clzWNat_split 4 v8 hne8; dsimp only at h4
        cases h4c : (v8.extractLsb' 4 4 == 0#4)
        · obtain ⟨hne4, hval4⟩ := h4.2 h4c
          simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]; rw [hval4]
          generalize v8.extractLsb' 4 4 = v4 at hne4 ⊢
          have h2 := clzWNat_split 2 v4 hne4; dsimp only at h2
          cases h2c : (v4.extractLsb' 2 2 == 0#2)
          · obtain ⟨hne2, hval2⟩ := h2.2 h2c
            simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
            rw [hval2, clzWNat_2_eq _ hne2]
          · obtain ⟨hne2, hval2⟩ := h2.1 h2c
            simp only [↓reduceIte]; rw [hval2, clzWNat_2_eq _ hne2]
        · obtain ⟨hne4, hval4⟩ := h4.1 h4c
          simp only [↓reduceIte]; rw [hval4]
          generalize v8.extractLsb' 0 4 = v4 at hne4 ⊢
          have h2 := clzWNat_split 2 v4 hne4; dsimp only at h2
          cases h2c : (v4.extractLsb' 2 2 == 0#2)
          · obtain ⟨hne2, hval2⟩ := h2.2 h2c
            simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
            rw [hval2, clzWNat_2_eq _ hne2]
          · obtain ⟨hne2, hval2⟩ := h2.1 h2c
            simp only [↓reduceIte]; rw [hval2, clzWNat_2_eq _ hne2]; omega
      · obtain ⟨hne8, hval8⟩ := h8.1 h8c
        simp only [↓reduceIte]; rw [hval8]
        generalize v16.extractLsb' 0 8 = v8 at hne8 ⊢
        have h4 := clzWNat_split 4 v8 hne8; dsimp only at h4
        cases h4c : (v8.extractLsb' 4 4 == 0#4)
        · obtain ⟨hne4, hval4⟩ := h4.2 h4c
          simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]; rw [hval4]
          generalize v8.extractLsb' 4 4 = v4 at hne4 ⊢
          have h2 := clzWNat_split 2 v4 hne4; dsimp only at h2
          cases h2c : (v4.extractLsb' 2 2 == 0#2)
          · obtain ⟨hne2, hval2⟩ := h2.2 h2c
            simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
            rw [hval2, clzWNat_2_eq _ hne2]
          · obtain ⟨hne2, hval2⟩ := h2.1 h2c
            simp only [↓reduceIte]; rw [hval2, clzWNat_2_eq _ hne2]; omega
        · obtain ⟨hne4, hval4⟩ := h4.1 h4c
          simp only [↓reduceIte]; rw [hval4]
          generalize v8.extractLsb' 0 4 = v4 at hne4 ⊢
          have h2 := clzWNat_split 2 v4 hne4; dsimp only at h2
          cases h2c : (v4.extractLsb' 2 2 == 0#2)
          · obtain ⟨hne2, hval2⟩ := h2.2 h2c
            simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
            rw [hval2, clzWNat_2_eq _ hne2]
            omega
          · obtain ⟨hne2, hval2⟩ := h2.1 h2c
            simp only [↓reduceIte]; rw [hval2, clzWNat_2_eq _ hne2]; omega
    · obtain ⟨hne16, hval16⟩ := h16.1 h16c
      simp only [↓reduceIte]; rw [hval16]
      generalize x.extractLsb' 0 16 = v16 at hne16 ⊢
      have h8 := clzWNat_split 8 v16 hne16; dsimp only at h8
      cases h8c : (v16.extractLsb' 8 8 == 0#8)
      · obtain ⟨hne8, hval8⟩ := h8.2 h8c
        simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]; rw [hval8]
        generalize v16.extractLsb' 8 8 = v8 at hne8 ⊢
        have h4 := clzWNat_split 4 v8 hne8; dsimp only at h4
        cases h4c : (v8.extractLsb' 4 4 == 0#4)
        · obtain ⟨hne4, hval4⟩ := h4.2 h4c
          simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]; rw [hval4]
          generalize v8.extractLsb' 4 4 = v4 at hne4 ⊢
          have h2 := clzWNat_split 2 v4 hne4; dsimp only at h2
          cases h2c : (v4.extractLsb' 2 2 == 0#2)
          · obtain ⟨hne2, hval2⟩ := h2.2 h2c
            simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
            rw [hval2, clzWNat_2_eq _ hne2]
          · obtain ⟨hne2, hval2⟩ := h2.1 h2c
            simp only [↓reduceIte]; rw [hval2, clzWNat_2_eq _ hne2]; omega
        · obtain ⟨hne4, hval4⟩ := h4.1 h4c
          simp only [↓reduceIte]; rw [hval4]
          generalize v8.extractLsb' 0 4 = v4 at hne4 ⊢
          have h2 := clzWNat_split 2 v4 hne4; dsimp only at h2
          cases h2c : (v4.extractLsb' 2 2 == 0#2)
          · obtain ⟨hne2, hval2⟩ := h2.2 h2c
            simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
            rw [hval2, clzWNat_2_eq _ hne2]
            omega
          · obtain ⟨hne2, hval2⟩ := h2.1 h2c
            simp only [↓reduceIte]; rw [hval2, clzWNat_2_eq _ hne2]; omega
      · obtain ⟨hne8, hval8⟩ := h8.1 h8c
        simp only [↓reduceIte]; rw [hval8]
        generalize v16.extractLsb' 0 8 = v8 at hne8 ⊢
        have h4 := clzWNat_split 4 v8 hne8; dsimp only at h4
        cases h4c : (v8.extractLsb' 4 4 == 0#4)
        · obtain ⟨hne4, hval4⟩ := h4.2 h4c
          simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]; rw [hval4]
          generalize v8.extractLsb' 4 4 = v4 at hne4 ⊢
          have h2 := clzWNat_split 2 v4 hne4; dsimp only at h2
          cases h2c : (v4.extractLsb' 2 2 == 0#2)
          · obtain ⟨hne2, hval2⟩ := h2.2 h2c
            simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
            rw [hval2, clzWNat_2_eq _ hne2]
            omega
          · obtain ⟨hne2, hval2⟩ := h2.1 h2c
            simp only [↓reduceIte]; rw [hval2, clzWNat_2_eq _ hne2]; omega
        · obtain ⟨hne4, hval4⟩ := h4.1 h4c
          simp only [↓reduceIte]; rw [hval4]
          generalize v8.extractLsb' 0 4 = v4 at hne4 ⊢
          have h2 := clzWNat_split 2 v4 hne4; dsimp only at h2
          cases h2c : (v4.extractLsb' 2 2 == 0#2)
          · obtain ⟨hne2, hval2⟩ := h2.2 h2c
            simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
            rw [hval2, clzWNat_2_eq _ hne2]
            omega
          · obtain ⟨hne2, hval2⟩ := h2.1 h2c
            simp only [↓reduceIte]; rw [hval2, clzWNat_2_eq _ hne2]; omega

private theorem qBitrev8_getLsbD (b : BitVec 8) (j : Nat) (hj : j < 8) :
    ((qBitrev8 (var := QType.interp) (fn := QType.interpFn) (.const b)).interp).getLsbD j =
      b.getLsbD (7 - j) := by
  dsimp only [qBitrev8, QExpr.interp, QUnop.interp, QBinop.interp]
  simp only [bv_cast_eq, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  match j, hj with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => simp
  | _ + 8, hj => omega

private theorem qBitrev32_eq_spec (a : BitVec 32) :
    let b0 := a.extractLsb' 0 8
    let b1 := a.extractLsb' 8 8
    let b2 := a.extractLsb' 16 8
    let b3 := a.extractLsb' 24 8
    let r (b : BitVec 8) :=
      (qBitrev8 (var := QType.interp) (fn := QType.interpFn) (.const b)).interp
    ((((r b0 ++ r b1) ++ r b2) ++ r b3 : BitVec 32)) = SpecV3.bitrev32 a := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [bitrev32_getLsbD a i hi]
  simp only [BitVec.getLsbD_append]
  by_cases h8 : i < 8
  · simp only [h8, ↓reduceIte, qBitrev8_getLsbD _ i h8, BitVec.getLsbD_extractLsb']
    have hlt : 7 - i < 8 := by omega
    simp only [hlt, decide_true, Bool.true_and]; congr 1; omega
  · by_cases h16 : i < 16
    · have hlt8 : i - 8 < 8 := by omega
      simp only [h8, hlt8, ↓reduceIte, qBitrev8_getLsbD _ (i - 8) hlt8, BitVec.getLsbD_extractLsb']
      have hlt : 7 - (i - 8) < 8 := by omega
      simp only [hlt, decide_true, Bool.true_and]; congr 1; omega
    · by_cases h24 : i < 24
      · have hlt16 : ¬(i - 8 < 8) := by omega
        have hlt8 : i - 8 - 8 < 8 := by omega
        simp only [h8, hlt16, hlt8, ↓reduceIte, qBitrev8_getLsbD _ (i - 8 - 8) hlt8,
          BitVec.getLsbD_extractLsb']
        have hlt : 7 - (i - 8 - 8) < 8 := by omega
        simp only [hlt, decide_true, Bool.true_and]; congr 1; omega
      · have hlt16 : ¬(i - 8 < 8) := by omega
        have hlt24 : ¬(i - 8 - 8 < 8) := by omega
        have hlt8 : i - 8 - 8 - 8 < 8 := by omega
        simp only [h8, hlt16, hlt24, ↓reduceIte, qBitrev8_getLsbD _ (i - 8 - 8 - 8) hlt8,
          BitVec.getLsbD_extractLsb']
        have hlt : 7 - (i - 8 - 8 - 8) < 8 := by omega
        simp only [hlt, decide_true, Bool.true_and]; congr 1; omega

private theorem qBitrev32_expr_eq_spec (ea : QExpr QType.interp QType.interpFn (.bits 32)) :
    (qBitrev32 ea).interp = SpecV3.bitrev32 ea.interp := by
  have h := qBitrev32_eq_spec ea.interp
  simpa [qBitrev32, qBitrev8, QExpr.interp, QUnop.interp, QBinop.interp, bv_cast_eq] using h

private theorem bv32_and31_eq_extract5 (b : BitVec 32) :
    (b &&& 31#32).toNat = (b.extractLsb' 0 5).toNat := by
  have h1 : (b &&& 31#32) = (b.extractLsb' 0 5).setWidth 32 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb']
    by_cases hi5 : i < 5
    · have h31 : (31#32 : BitVec 32).getLsbD i = true := by
        match i, hi5 with
        | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ => decide
        | _ + 5, hi5 => omega
      simp [hi5, hi, h31]
    · have h31 : (31#32 : BitVec 32).getLsbD i = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : 31 < 2 ^ 5)
          (Nat.pow_le_pow_right (by omega) (by omega)))
      simp [hi5, h31]
  rw [h1, BitVec.toNat_setWidth]
  exact Nat.mod_eq_of_lt (Nat.lt_trans (b.extractLsb' 0 5).isLt (by decide))

private theorem mkSll5_interp_eq (a sh : BitVec 32) {t : QType}
    (cont : QExpr QType.interp QType.interpFn (.bits 32) → QEExpr QType.interp QType.interpFn t)
    (hcont : ∀ x y : QExpr QType.interp QType.interpFn (.bits 32),
      x.interp = y.interp → (cont x).interp = (cont y).interp) :
    (mkSll5 (.const a) (.const sh) cont).interp =
      (cont (.const (a <<< (sh &&& 31#32).toNat))).interp := by
  have h := rv32iAluFns_equiv_ofBv 1#4 a sh
  dsimp only [rv32iAluFns, rv32iAluBody, QFns.interp, mkAluIn, mkSll5, mkShr5,
    QEExpr.interp, QExpr.interp, QPath.get, QType.structGetAt, QUnop.interp, QBinop.interp,
    AluOp.ofBv, AluOp.eval] at h
  simp only [show (BitVec.ofBool (1#4 == 8#4) != 0#1) = false from rfl,
    show (BitVec.ofBool (1#4 == 1#4) != 0#1) = true from rfl,
    Bool.false_eq_true, ↓reduceIte] at h
  dsimp only [mkSll5, QEExpr.interp]
  apply hcont
  dsimp only [QExpr.interp]
  exact h

private theorem mkShr5_interp_srl (a sh : BitVec 32) {t : QType}
    (cont : QExpr QType.interp QType.interpFn (.bits 32) → QEExpr QType.interp QType.interpFn t)
    (hcont : ∀ x y : QExpr QType.interp QType.interpFn (.bits 32),
      x.interp = y.interp → (cont x).interp = (cont y).interp) :
    (mkShr5 (.const 0#1) (.const a) (.const sh) cont).interp =
      (cont (.const (a >>> (sh &&& 31#32).toNat))).interp := by
  have h := rv32iAluFns_equiv_ofBv 5#4 a sh
  dsimp only [rv32iAluFns, rv32iAluBody, QFns.interp, mkAluIn, mkSll5, mkShr5,
    QEExpr.interp, QExpr.interp, QPath.get, QType.structGetAt, QUnop.interp, QBinop.interp,
    AluOp.ofBv, AluOp.eval] at h
  simp only [show (BitVec.ofBool (5#4 == 8#4) != 0#1) = false from rfl,
    show (BitVec.ofBool (5#4 == 1#4) != 0#1) = false from rfl,
    show (BitVec.ofBool (5#4 == 2#4) != 0#1) = false from rfl,
    show (BitVec.ofBool (5#4 == 3#4) != 0#1) = false from rfl,
    show (BitVec.ofBool (5#4 == 4#4) != 0#1) = false from rfl,
    show BitVec.ofBool (5#4 == 13#4) = 0#1 from rfl,
    Bool.false_eq_true, ↓reduceIte] at h
  dsimp only [mkShr5, QEExpr.interp]
  apply hcont
  dsimp only [QExpr.interp, QUnop.interp, QBinop.interp]
  exact h

private theorem mkShr5_interp_sra (a sh : BitVec 32) {t : QType}
    (cont : QExpr QType.interp QType.interpFn (.bits 32) → QEExpr QType.interp QType.interpFn t)
    (hcont : ∀ x y : QExpr QType.interp QType.interpFn (.bits 32),
      x.interp = y.interp → (cont x).interp = (cont y).interp) :
    (mkShr5 (.const 1#1) (.const a) (.const sh) cont).interp =
      (cont (.const (a.sshiftRight (sh &&& 31#32).toNat))).interp := by
  have h := rv32iAluFns_equiv_ofBv 0xD#4 a sh
  dsimp only [rv32iAluFns, rv32iAluBody, QFns.interp, mkAluIn, mkSll5, mkShr5,
    QEExpr.interp, QExpr.interp, QPath.get, QType.structGetAt, QUnop.interp, QBinop.interp,
    AluOp.ofBv, AluOp.eval] at h
  simp only [show (BitVec.ofBool (13#4 == 8#4) != 0#1) = false from rfl,
    show (BitVec.ofBool (13#4 == 1#4) != 0#1) = false from rfl,
    show (BitVec.ofBool (13#4 == 2#4) != 0#1) = false from rfl,
    show (BitVec.ofBool (13#4 == 3#4) != 0#1) = false from rfl,
    show (BitVec.ofBool (13#4 == 4#4) != 0#1) = false from rfl,
    show BitVec.ofBool (13#4 == 13#4) = 1#1 from rfl,
    Bool.false_eq_true, ↓reduceIte] at h
  dsimp only [mkShr5, QEExpr.interp]
  apply hcont
  dsimp only [QExpr.interp, QUnop.interp, QBinop.interp]
  exact h

private theorem mkSll5_expr_eq (ea esh : QExpr QType.interp QType.interpFn (.bits 32)) {t : QType}
    (cont : QExpr QType.interp QType.interpFn (.bits 32) → QEExpr QType.interp QType.interpFn t)
    (hcont : ∀ x y : QExpr QType.interp QType.interpFn (.bits 32),
      x.interp = y.interp → (cont x).interp = (cont y).interp) :
    (mkSll5 ea esh cont).interp =
      (cont (.const (ea.interp <<< (esh.interp &&& 31#32).toNat))).interp := by
  have h := mkSll5_interp_eq ea.interp esh.interp cont hcont
  have hsll : ∀ k rest (b1 b2 : QExpr QType.interp QType.interpFn .bool)
      (c1 c2 : QExpr QType.interp QType.interpFn (.bits (k + rest))),
      b1.interp = b2.interp → c1.interp = c2.interp →
      (sllStageExpr k rest b1 c1).interp = (sllStageExpr k rest b2 c2).interp := by
    intro k rest b1 b2 c1 c2 hb hc
    dsimp only [sllStageExpr, QExpr.interp, QUnop.interp, QBinop.interp]
    rw [hb, hc]
  dsimp only [mkSll5, QEExpr.interp] at h ⊢
  rw [← h]
  apply hcont
  dsimp only [QExpr.interp]
  refine hsll 16 16 _ _ _ _ (by rfl) ?_
  dsimp only [QExpr.interp]
  refine hsll 8 24 _ _ _ _ (by rfl) ?_
  dsimp only [QExpr.interp]
  refine hsll 4 28 _ _ _ _ (by rfl) ?_
  dsimp only [QExpr.interp]
  refine hsll 2 30 _ _ _ _ (by rfl) ?_
  dsimp only [QExpr.interp]
  exact hsll 1 31 _ _ _ _ (by rfl) (by rfl)

private theorem mkShr5_expr_srl (eArith : QExpr QType.interp QType.interpFn .bool)
    (hz : eArith.interp = 0#1)
    (ea esh : QExpr QType.interp QType.interpFn (.bits 32)) {t : QType}
    (cont : QExpr QType.interp QType.interpFn (.bits 32) → QEExpr QType.interp QType.interpFn t)
    (hcont : ∀ x y : QExpr QType.interp QType.interpFn (.bits 32),
      x.interp = y.interp → (cont x).interp = (cont y).interp) :
    (mkShr5 eArith ea esh cont).interp =
      (cont (.const (ea.interp >>> (esh.interp &&& 31#32).toNat))).interp := by
  have h := mkShr5_interp_srl ea.interp esh.interp cont hcont
  have hshr : ∀ k rest (f1 f2 b1 b2 : QExpr QType.interp QType.interpFn .bool)
      (c1 c2 : QExpr QType.interp QType.interpFn (.bits (rest + k))),
      f1.interp = f2.interp → b1.interp = b2.interp → c1.interp = c2.interp →
      (shrStageExpr k rest f1 b1 c1).interp = (shrStageExpr k rest f2 b2 c2).interp := by
    intro k rest f1 f2 b1 b2 c1 c2 hf hb hc
    dsimp only [shrStageExpr, QExpr.interp, QUnop.interp, QBinop.interp]
    rw [hf, hb, hc]
  have hfill : (eArith.interp &&& ea.interp.extractLsb' 31 1) =
      (0#1 &&& ea.interp.extractLsb' 31 1) := by rw [hz]
  dsimp only [mkShr5, QEExpr.interp] at h ⊢
  rw [← h]
  apply hcont
  dsimp only [QExpr.interp, QUnop.interp, QBinop.interp]
  refine hshr 16 16 _ _ _ _ _ _ hfill (by rfl) ?_
  dsimp only [QExpr.interp]
  refine hshr 8 24 _ _ _ _ _ _ hfill (by rfl) ?_
  dsimp only [QExpr.interp]
  refine hshr 4 28 _ _ _ _ _ _ hfill (by rfl) ?_
  dsimp only [QExpr.interp]
  refine hshr 2 30 _ _ _ _ _ _ hfill (by rfl) ?_
  dsimp only [QExpr.interp]
  exact hshr 1 31 _ _ _ _ _ _ hfill (by rfl) (by rfl)

private theorem mkShr5_expr_sra (eArith : QExpr QType.interp QType.interpFn .bool)
    (ho : eArith.interp = 1#1)
    (ea esh : QExpr QType.interp QType.interpFn (.bits 32)) {t : QType}
    (cont : QExpr QType.interp QType.interpFn (.bits 32) → QEExpr QType.interp QType.interpFn t)
    (hcont : ∀ x y : QExpr QType.interp QType.interpFn (.bits 32),
      x.interp = y.interp → (cont x).interp = (cont y).interp) :
    (mkShr5 eArith ea esh cont).interp =
      (cont (.const (ea.interp.sshiftRight (esh.interp &&& 31#32).toNat))).interp := by
  have h := mkShr5_interp_sra ea.interp esh.interp cont hcont
  have hshr : ∀ k rest (f1 f2 b1 b2 : QExpr QType.interp QType.interpFn .bool)
      (c1 c2 : QExpr QType.interp QType.interpFn (.bits (rest + k))),
      f1.interp = f2.interp → b1.interp = b2.interp → c1.interp = c2.interp →
      (shrStageExpr k rest f1 b1 c1).interp = (shrStageExpr k rest f2 b2 c2).interp := by
    intro k rest f1 f2 b1 b2 c1 c2 hf hb hc
    dsimp only [shrStageExpr, QExpr.interp, QUnop.interp, QBinop.interp]
    rw [hf, hb, hc]
  have hfill : (eArith.interp &&& ea.interp.extractLsb' 31 1) =
      (1#1 &&& ea.interp.extractLsb' 31 1) := by rw [ho]
  dsimp only [mkShr5, QEExpr.interp] at h ⊢
  rw [← h]
  apply hcont
  dsimp only [QExpr.interp, QUnop.interp, QBinop.interp]
  refine hshr 16 16 _ _ _ _ _ _ hfill (by rfl) ?_
  dsimp only [QExpr.interp]
  refine hshr 8 24 _ _ _ _ _ _ hfill (by rfl) ?_
  dsimp only [QExpr.interp]
  refine hshr 4 28 _ _ _ _ _ _ hfill (by rfl) ?_
  dsimp only [QExpr.interp]
  refine hshr 2 30 _ _ _ _ _ _ hfill (by rfl) ?_
  dsimp only [QExpr.interp]
  exact hshr 1 31 _ _ _ _ _ _ hfill (by rfl) (by rfl)

private theorem resize_bool_eq (b : Bool) :
    (BitVec.ofBool b).setWidth 32 = if b then 1#32 else 0#32 := by
  cases b <;> decide

private theorem bv1_ofBool_or (a b : Bool) :
    (BitVec.ofBool a ||| BitVec.ofBool b) = BitVec.ofBool (a || b) := by
  cases a <;> cases b <;> rfl

private theorem bv5_extract5_setWidth32 (s5 : BitVec 5) :
    (s5.setWidth 32).extractLsb' 0 5 = s5 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [hi, show i < 32 by omega]

private theorem aluZbb_sra_eq (op : BitVec 5) (a b : BitVec 32) (hsra : op = 13#5) :
    let shL := ((if (op == 20#5) = true then 0#5 - b.extractLsb' 0 5
                 else b.extractLsb' 0 5).setWidth 32 &&& 31#32).toNat
    let shR := ((if (op == 19#5) = true then 0#5 - b.extractLsb' 0 5
                 else b.extractLsb' 0 5).setWidth 32 &&& 31#32).toNat
    (if (op == 8#5) = true then a - b
     else if (op == 1#5) = true then a <<< shL
     else if (op == 2#5) = true then (BitVec.ofBool (a.slt b)).setWidth 32
     else if (op == 3#5) = true then (BitVec.ofBool (a.ult b)).setWidth 32
     else if (op == 4#5 || op == 18#5) = true then
       if (op == 18#5) = true then ~~~(a ^^^ b) else a ^^^ b
     else if (op == 5#5 || op == 13#5) = true then a.sshiftRight shR
     else if (op == 6#5 || op == 17#5) = true then
       a ||| if (op == 16#5 || op == 17#5) = true then ~~~b else b
     else if (op == 7#5 || op == 16#5) = true then
       a &&& if (op == 16#5 || op == 17#5) = true then ~~~b else b
     else if (op == 19#5 || op == 20#5) = true then a <<< shL ||| a.sshiftRight shR
     else if (op == 21#5 || op == 22#5) = true then
       clz32 (if (op == 22#5) = true then bitrev32 a else a)
     else if (op == 23#5) = true then (a.extractLsb' 0 8).signExtend 32
     else if (op == 24#5) = true then (a.extractLsb' 0 16).signExtend 32
     else if (op == 25#5) = true then
       a.extractLsb' 0 8 ++ a.extractLsb' 8 8 ++ a.extractLsb' 16 8 ++ a.extractLsb' 24 8
     else a + b) = evalAluZbb op a b := by
  subst hsra
  dsimp only [evalAluZbb, AluOp.ofBv, AluOp.eval]
  simp only [bv32_and31_eq_extract5, bv5_extract5_setWidth32]
  simp

private theorem aluZbb_nonSra_eq (op : BitVec 5) (a b : BitVec 32) (hsra : op ≠ 13#5) :
    let shL := ((if (op == 20#5) = true then 0#5 - b.extractLsb' 0 5
                 else b.extractLsb' 0 5).setWidth 32 &&& 31#32).toNat
    let shR := ((if (op == 19#5) = true then 0#5 - b.extractLsb' 0 5
                 else b.extractLsb' 0 5).setWidth 32 &&& 31#32).toNat
    (if (op == 8#5) = true then a - b
     else if (op == 1#5) = true then a <<< shL
     else if (op == 2#5) = true then (BitVec.ofBool (a.slt b)).setWidth 32
     else if (op == 3#5) = true then (BitVec.ofBool (a.ult b)).setWidth 32
     else if (op == 4#5 || op == 18#5) = true then
       if (op == 18#5) = true then ~~~(a ^^^ b) else a ^^^ b
     else if (op == 5#5 || op == 13#5) = true then a >>> shR
     else if (op == 6#5 || op == 17#5) = true then
       a ||| if (op == 16#5 || op == 17#5) = true then ~~~b else b
     else if (op == 7#5 || op == 16#5) = true then
       a &&& if (op == 16#5 || op == 17#5) = true then ~~~b else b
     else if (op == 19#5 || op == 20#5) = true then a <<< shL ||| a >>> shR
     else if (op == 21#5 || op == 22#5) = true then
       clz32 (if (op == 22#5) = true then bitrev32 a else a)
     else if (op == 23#5) = true then (a.extractLsb' 0 8).signExtend 32
     else if (op == 24#5) = true then (a.extractLsb' 0 16).signExtend 32
     else if (op == 25#5) = true then
       a.extractLsb' 0 8 ++ a.extractLsb' 8 8 ++ a.extractLsb' 16 8 ++ a.extractLsb' 24 8
     else a + b) = evalAluZbb op a b := by
  have hOpCases :=
    (show ∀ x : BitVec 5,
      x = 0#5 ∨ x = 1#5 ∨ x = 2#5 ∨ x = 3#5 ∨ x = 4#5 ∨ x = 5#5 ∨ x = 6#5 ∨ x = 7#5 ∨
      x = 8#5 ∨ x = 9#5 ∨ x = 10#5 ∨ x = 11#5 ∨ x = 12#5 ∨ x = 13#5 ∨ x = 14#5 ∨ x = 15#5 ∨
      x = 16#5 ∨ x = 17#5 ∨ x = 18#5 ∨ x = 19#5 ∨ x = 20#5 ∨ x = 21#5 ∨ x = 22#5 ∨ x = 23#5 ∨
      x = 24#5 ∨ x = 25#5 ∨ x = 26#5 ∨ x = 27#5 ∨ x = 28#5 ∨ x = 29#5 ∨ x = 30#5 ∨ x = 31#5
      by decide) op
  rcases hOpCases with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    first
    | exact absurd rfl hsra
    | (dsimp only [evalAluZbb, AluOp.ofBv, AluOp.eval, andn32, orn32, xnor32,
         sextB32, sextH32, rev8_32]
       simp only [bv32_and31_eq_extract5, bv5_extract5_setWidth32, resize_bool_eq]
       try (simp; done))
  · simp only [show (19#5 == 8#5) = false from rfl, show (19#5 == 1#5) = false from rfl,
      show (19#5 == 2#5) = false from rfl, show (19#5 == 3#5) = false from rfl,
      show (19#5 == 4#5) = false from rfl, show (19#5 == 5#5) = false from rfl,
      show (19#5 == 6#5) = false from rfl, show (19#5 == 7#5) = false from rfl,
      show (19#5 == 13#5) = false from rfl, show (19#5 == 16#5) = false from rfl,
      show (19#5 == 17#5) = false from rfl, show (19#5 == 18#5) = false from rfl,
      show (19#5 == 19#5) = true from rfl, show (19#5 == 20#5) = false from rfl,
      show (19#5 : BitVec 5).getLsbD 4 = true from rfl,
      Bool.or_self, Bool.true_or, Bool.false_eq_true, ↓reduceIte]
    exact (rol32_eq_or_shifts a b).symm
  · simp only [show (20#5 == 8#5) = false from rfl, show (20#5 == 1#5) = false from rfl,
      show (20#5 == 2#5) = false from rfl, show (20#5 == 3#5) = false from rfl,
      show (20#5 == 4#5) = false from rfl, show (20#5 == 5#5) = false from rfl,
      show (20#5 == 6#5) = false from rfl, show (20#5 == 7#5) = false from rfl,
      show (20#5 == 13#5) = false from rfl, show (20#5 == 16#5) = false from rfl,
      show (20#5 == 17#5) = false from rfl, show (20#5 == 18#5) = false from rfl,
      show (20#5 == 19#5) = false from rfl, show (20#5 == 20#5) = true from rfl,
      show (20#5 : BitVec 5).getLsbD 4 = true from rfl,
      Bool.or_self, Bool.or_true, Bool.false_eq_true, ↓reduceIte]
    rw [BitVec.or_comm]
    exact (ror32_eq_or_shifts a b).symm
  · simp [ctz32_eq_clz32_bitrev]

/-- **Exact `RV32I + Zbb` ALU Equivalence (`qRv32ZbbAluBody_eq_spec`, `<= std3`):**
For EVERY 5-bit `op` and arbitrary 32-bit `a, b`, the shared barrel-shifter & binary-tree Quartz
circuit `qRv32ZbbAluBody` evaluates identically to `evalAluZbb`. -/
theorem qRv32ZbbAluBody_eq_spec
    (eOp : QExpr QType.interp QType.interpFn (.bits 5))
    (eA eB : QExpr QType.interp QType.interpFn (.bits 32)) :
    (qRv32ZbbAluBody eOp eA eB).interp = evalAluZbb eOp.interp eA.interp eB.interp := by
  dsimp only [qRv32ZbbAluBody, QEExpr.interp]
  rw [qClz32Body_eq_spec]
  rw [mkSll5_expr_eq eA _ _ (fun x y hxy => by
    by_cases hsra : (eOp.interp == 13#5) = true
    · have ho : (qEqConst eOp 13#5).interp = 1#1 := by
        dsimp only [QExpr.interp, QBinop.interp]; rw [hsra]; rfl
      rw [mkShr5_expr_sra _ ho eA _ _ (fun z w hzw => by
        dsimp only [QEExpr.interp, QExpr.interp, QBinop.interp]; rw [hxy, hzw])]
      rw [mkShr5_expr_sra _ ho eA _ _ (fun z w hzw => by
        dsimp only [QEExpr.interp, QExpr.interp, QBinop.interp]; rw [hzw])]
      dsimp only [QEExpr.interp, QExpr.interp, QBinop.interp]; rw [hxy]
    · have hf : (eOp.interp == 13#5) = false := Bool.eq_false_iff.mpr hsra
      have hz : (qEqConst eOp 13#5).interp = 0#1 := by
        dsimp only [QExpr.interp, QBinop.interp]; rw [hf]; rfl
      rw [mkShr5_expr_srl _ hz eA _ _ (fun z w hzw => by
        dsimp only [QEExpr.interp, QExpr.interp, QBinop.interp]; rw [hxy, hzw])]
      rw [mkShr5_expr_srl _ hz eA _ _ (fun z w hzw => by
        dsimp only [QEExpr.interp, QExpr.interp, QBinop.interp]; rw [hzw])]
      dsimp only [QEExpr.interp, QExpr.interp, QBinop.interp]; rw [hxy])]
  by_cases hsra : eOp.interp = 13#5
  · have ho : (qEqConst eOp 13#5).interp = 1#1 := by
      dsimp only [QExpr.interp, QBinop.interp]; rw [hsra]; rfl
    rw [mkShr5_expr_sra _ ho eA _ _ (fun z w hzw => by
      dsimp only [QEExpr.interp, QExpr.interp, QBinop.interp]; rw [hzw])]
    dsimp only [QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp]
    rw [qBitrev32_expr_eq_spec]
    simp only [bv_cast_eq, bv1_ofBool_or, bv1_ofBool_bne0]
    exact aluZbb_sra_eq eOp.interp eA.interp eB.interp hsra
  · have hz : (qEqConst eOp 13#5).interp = 0#1 := by
      dsimp only [QExpr.interp, QBinop.interp]; rw [beq_false_of_ne hsra]; rfl
    rw [mkShr5_expr_srl _ hz eA _ _ (fun z w hzw => by
      dsimp only [QEExpr.interp, QExpr.interp, QBinop.interp]; rw [hzw])]
    dsimp only [QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp]
    rw [qBitrev32_expr_eq_spec]
    simp only [bv_cast_eq, bv1_ofBool_or, bv1_ofBool_bne0]
    exact aluZbb_nonSra_eq eOp.interp eA.interp eB.interp hsra

#assert_std3 coreV3_sizes
#assert_std3 qTv0CoreV3_wf
#assert_std3 qTv0CoreV3_reset_clears
#assert_std3 qTv0CoreV3_stutter_disabled
#assert_std3 qTv0CoreV3_halt_absorbing
#assert_std3 qClz32Body_eq_spec
#assert_std3 qRv32ZbbAluBody_eq_spec

end

end LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioV3.CoreV3
