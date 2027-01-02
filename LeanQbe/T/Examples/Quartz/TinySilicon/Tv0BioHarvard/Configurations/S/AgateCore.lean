/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioHarvard.Configurations.S.AgateTypes
meta import LeanQbe.T.Examples.Quartz.Agate.DslElab
meta import LeanQbe.T.Examples.Quartz.Elab.EnumElab
meta import LeanQbe.T.Examples.Quartz.Elab.StructElab
meta import LeanQbe.T.Native.Std3Guard

/-!
# `RV32EMC + Zbb/Zba/Zbs/Zbkb/Zbkc/Zicond + BIO-Light` Core (`AgateCore`)

Single-cycle `533`-FF execution core (`x1..x15`, 21-bit halfword PC, sticky `halted` fault latch):
- **Declarative ALU (`aSimpleAlu`):** zero `doSub` / `addLhs` / `sum33` carry-borrow tricks —
  every op is written directly by what it computes (`av + bv`, `av - bv`, `av.toInt < bv.toInt`,
  `av.toNat < bv.toNat`, `(2 * av.toNat + bv.toNat).toBv(32)`), preserving unconstrained 1-cycle
  CEC on the shared `mulBusy` adder path.
- **Agate Wins:** branch-refined 1-based register file indexing (`st.regs[rn - 1]` &
  `st.regs[rdN - 1 := wbVal]`), `Nat` shift amounts, and zero-`zext` `aCpop32`.
-/

set_option autoImplicit false
namespace LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioHarvard.Configurations.S
open LeanQbe.T.Examples.Quartz.Agate LeanQbe.T.Examples.Quartz

public section
quartz_enum! (width := 6) AluOp where
  | add := 0 | sll := 1 | slt := 2 | sltu := 3 | xor := 4 | srl := 5 | or := 6 | and := 7
  | sub := 8 | sra := 13 | andn := 16 | orn := 17 | xnor := 18 | rol := 19 | ror := 20
  | clz := 21 | ctz := 22 | sextB := 23 | sextH := 24 | rev8 := 25 | cpop := 26
  | min := 27 | minu := 28 | max := 29 | maxu := 30 | orcB := 31
  | sh1add := 32 | sh2add := 33 | sh3add := 34 | bset := 35 | bclr := 36 | binv := 37 | bext := 38
  | brev8 := 39 | zip := 40 | unzip := 41 | pack := 42 | packh := 43
  | czeroEqz := 44 | czeroNez := 45
quartz_struct! AgateCoreIn where
  (rstN en instrValid isComp mulBusy irqTake dbgEn csrKnown : BitVec 1)
  (instr rdata cycleCnt trapTarget mepc csrRdata : BitVec 32)
  (mulShared33 : BitVec 33) (bioIn : BitVec 24)
quartz_struct! AgateCoreState where
  (regs : QVec (BitVec 32) 15) (pcHi : BitVec 20) (halted : BitVec 1) (bioOut : BitVec 11)
  (bioDir bioMask : BitVec 8) (qwaitReq : BitVec 1) (qwaitMsk : BitVec 4)
quartz_struct! AgateCoreOut where
  (effAddr storeWdata rawV1 rawV2 csrWdata : BitVec 32)
  (memIsLoad memIsStore mulDivReq mulDivIsClmul : BitVec 1)
  (fenceI isMret isEbreakTrap isWfi csrWe brTaken : BitVec 1)
  (memWstrb : BitVec 4) (mulDivF3 : BitVec 3)
end

@[expose] public section
def agateCoreReset : AgateCoreState where
  regs := QVec.replicate 15 0#32; pcHi := 0#20; halted := 0#1
  bioOut := 0#11; bioDir := 0#8; bioMask := 0xFF#8; qwaitReq := 0#1; qwaitMsk := 0#4

@[reducible] def aRegOk (r : AB 5) : ABool :=
  (agate| ($r < 16) || ((BioReg.qwait <= $r) && ($r <= BioReg.mask)))

def aReadReg (st : AExpr (.base AgateCoreState.qtype)) (bioIn : AB 24) (cyc : AB 32) (r : AB 5) :
    AEExpr (.base (.bits 32)) :=
  (agate|
    let st := $st; let r := $r; let rn := r.toNat
    if rn == 0 then 0
    else if rn < 16 then st.regs[rn - 1]
    else match r with
      | BioReg.qwait => $cyc         | BioReg.data => zext($bioIn)
      | BioReg.set | BioReg.clr => zext(st.bioOut)
      | BioReg.dir => zext(st.bioDir) | BioReg.mask => zext(st.bioMask)
      | _ => 0)

/-- Declarative ALU covering `RV32I + Zbb + Zba + Zbs + Zbkb + Zicond`. -/
def aSimpleAlu (op : AB 6) (a b : AB 32) (mulBusy : ABool) (mulShared33 : AB 33) :
    AEExpr (.base (.bits 32)) :=
  (agate|
    let opv := $op; let av := $a; let bv := $b
    let sh := bv[4:0].toNat; let bitMask := 1#32 <<< sh
    let ltU := if $mulBusy then $mulShared33[32] else av.toNat < bv.toNat
    let ltS := if $mulBusy then (if av[31] == bv[31] then $mulShared33[32] else av[31])
               else av.toInt < bv.toInt
    let addRes := if $mulBusy then $mulShared33[31:0] else match opv with
      | AluOp.sub    => av - bv
      | AluOp.sh1add => wrap(2 * av.toNat + bv.toNat)
      | AluOp.sh2add => wrap(4 * av.toNat + bv.toNat)
      | AluOp.sh3add => wrap(8 * av.toNat + bv.toNat)
      | _            => av + bv
    let clzR := $aClz32(if opv == AluOp.ctz then $aBitRev32(av) else av)
    match opv with
    | AluOp.sll   => av <<< sh            | AluOp.slt  => zext(ltS)
    | AluOp.sltu  => zext(ltU)            | AluOp.xor  => av ^^^ bv
    | AluOp.srl   => av >>> sh            | AluOp.or   => av ||| bv
    | AluOp.and   => av &&& bv            | AluOp.sra  => av .>>> sh
    | AluOp.andn  => av &&& ~~~bv         | AluOp.orn  => av ||| ~~~bv
    | AluOp.xnor  => ~~~(av ^^^ bv)       | AluOp.clz | AluOp.ctz => clzR
    | AluOp.rol   => if sh == 0 then av else (av <<< sh) ||| (av >>> (32 - sh))
    | AluOp.ror   => if sh == 0 then av else (av >>> sh) ||| (av <<< (32 - sh))
    | AluOp.sextB => sext(av[7:0])        | AluOp.sextH => sext(av[15:0])
    | AluOp.rev8  => $aByteSwap32(av)     | AluOp.cpop => $aCpop32(av)
    | AluOp.min   => if ltS then av else bv | AluOp.minu => if ltU then av else bv
    | AluOp.max   => if ltS then bv else av | AluOp.maxu => if ltU then bv else av
    | AluOp.orcB  => $aOrcB32(av)
    | AluOp.bset  => av ||| bitMask       | AluOp.bclr => av &&& ~~~bitMask
    | AluOp.binv  => av ^^^ bitMask       | AluOp.bext => zext((av >>> sh)[0])
    | AluOp.brev8 => $aBrev8_32(av)       | AluOp.zip  => $aZip32(av)
    | AluOp.unzip => $aUnzip32(av)        | AluOp.pack => bv[15:0] ++ av[15:0]
    | AluOp.packh => 0#16 ++ bv[7:0] ++ av[7:0]
    | AluOp.czeroEqz => if bv == 0 then 0 else av
    | AluOp.czeroNez => if bv != 0 then 0 else av
    | _ => addRes)

/-- Table-driven `(funct3, funct7, optional rs2) → AluOp` bitmanip decoder. -/
@[reducible] def aDecAlu (f3 : AB 3) (f7 : AB 7) (rs2 : AB 5)
    (tbl : List (BitVec 3 × BitVec 7 × Option (BitVec 5) × AluOp)) : AB 6 :=
  tbl.foldr (fun (k3, k7, k2?, op) acc => match k2? with
    | some k2 => (agate| if ($f3 == const(k3)) && ($f7 == const(k7)) && ($rs2 == const(k2))
                         then const(op.toQ) else $acc)
    | none    => (agate| if ($f3 == const(k3)) && ($f7 == const(k7)) then const(op.toQ) else $acc))
    (agate| 0#6)

def zbbImmTbl : List (BitVec 3 × BitVec 7 × Option (BitVec 5) × AluOp) :=
  [ (1#3, 0x30#7, some 0#5, .clz),   (1#3, 0x30#7, some 1#5, .ctz),   (1#3, 0x30#7, some 2#5, .cpop)
  , (1#3, 0x30#7, some 4#5, .sextB), (1#3, 0x30#7, some 5#5, .sextH), (1#3, 0x04#7, some 15#5, .zip)
  , (1#3, 0x14#7, none, .bset),      (1#3, 0x24#7, none, .bclr),      (1#3, 0x34#7, none, .binv)
  , (5#3, 0x30#7, none, .ror),       (5#3, 0x24#7, none, .bext),      (5#3, 0x14#7, some 7#5, .orcB)
  , (5#3, 0x34#7, some 24#5, .rev8), (5#3, 0x34#7, some 7#5, .brev8)
  , (5#3, 0x04#7, some 15#5, .unzip) ]

def zbbRegTbl : List (BitVec 3 × BitVec 7 × Option (BitVec 5) × AluOp) :=
  [ (7#3, 0x20#7, none, .andn),   (6#3, 0x20#7, none, .orn),    (4#3, 0x20#7, none, .xnor)
  , (4#3, 0x05#7, none, .min),    (5#3, 0x05#7, none, .minu),   (6#3, 0x05#7, none, .max)
  , (7#3, 0x05#7, none, .maxu),   (1#3, 0x30#7, none, .rol),    (5#3, 0x30#7, none, .ror)
  , (4#3, 0x04#7, none, .pack),   (7#3, 0x04#7, none, .packh),  (2#3, 0x10#7, none, .sh1add)
  , (4#3, 0x10#7, none, .sh2add), (6#3, 0x10#7, none, .sh3add), (1#3, 0x14#7, none, .bset)
  , (1#3, 0x24#7, none, .bclr),   (5#3, 0x24#7, none, .bext),   (1#3, 0x34#7, none, .binv)
  , (5#3, 0x07#7, none, .czeroEqz), (7#3, 0x07#7, none, .czeroNez) ]

/-- Single-cycle processor core (`533` FFs, zero bridge callbacks). -/
def aCore : ASeqFns AgateCoreState.qtype AgateCoreIn.qtype AgateCoreOut.qtype :=
  (agate|
    fn simple_core_step (arg) :=
      let (st, inp) := arg
      let pc := 0#11 ++ st.pcHi ++ 0#1; let instr := inp.instr
      let opc := instr[6:0]; let rd := instr[11:7]; let f3 := instr[14:12]
      let rs1 := instr[19:15]; let rs2 := instr[24:20]; let f7 := instr[31:25]
      let immI := sext(32, instr[31:20]); let immS := sext(32, f7 ++ rd)
      let immU := instr[31:12] ++ 0#12
      let immB := sext(32, instr[31] ++ instr[7] ++ instr[30:25] ++ instr[11:8] ++ 0#1)
      let immJ := sext(32, instr[31] ++ instr[19:12] ++ instr[20] ++ instr[30:21] ++ 0#1)
      let v1 := $aReadReg(st, inp.bioIn, inp.cycleCnt, rs1)
      let v2 := $aReadReg(st, inp.bioIn, inp.cycleCnt, rs2)
      let rdOk := $aRegOk(rd); let rs1Ok := $aRegOk(rs1); let rs2Ok := $aRegOk(rs2)
      -- 1. Opcode, ALU, & bitmanip decode
      let isOpImm := opc == RvOpc.opImm; let isOp := opc == RvOpc.op
      let zbbImmOp := $aDecAlu(f3, f7, rs2, zbbImmTbl)
      let zbbRegOp := $aDecAlu(f3, f7, rs2, zbbRegTbl)
      let isClmul := $aIsClmulOp(f3, f7); let isMulOp := $aIsMulDivOp(f3, f7)
      let aluOp6 := if opc == RvOpc.branch then AluOp.sub
                    else if isOpImm && (zbbImmOp != 0) then zbbImmOp
                    else if isOp && (zbbRegOp != 0) then zbbRegOp
                    else 0#2 ++ (if isOp || (isOpImm && (f3 == 5)) then f7[5] else false) ++ f3
      let aluRes := $aSimpleAlu(aluOp6, v1, if isOpImm then immI else v2,
                                inp.mulBusy, inp.mulShared33)
      -- 2. Branch, effective address, alignment, & instruction legality
      let brCond := (if f3[2] then (if f3[1] then v1.toNat < v2.toNat else v1.toInt < v2.toInt)
                     else v1 == v2) ^^^ f3[0]
      let pcNextSeq := 0#11 ++ (st.pcHi.toNat + (if inp.isComp then 1 else 2)).toBv(20) ++ 0#1
      let effAddr := (match opc with | RvOpc.auipc | RvOpc.jal | RvOpc.branch => pc | _ => v1) +
                     (match opc with | RvOpc.auipc => immU | RvOpc.jal => immJ
                                     | RvOpc.branch => immB | RvOpc.store => immS | _ => immI)
      let memOff := effAddr[1:0]
      let memAlOk := match f3 with
        | 0 | 4 => true | 1 | 5 => !memOff[0] | 2 => memOff == 0 | _ => false
      let okMret := (instr == SysInst.mret) && (!inp.mepc[0])
      let okEbrk := (instr == SysInst.ebreak) && inp.dbgEn && (!inp.trapTarget[0])
      let isWfi  := instr == SysInst.wfi
      let okCsr  := (opc == RvOpc.system) && (f3 != 0) && (f3 != 4) &&
                    inp.csrKnown && rdOk && (f3[2] || rs1Ok)
      let instrOk := inp.instrValid && (match opc with
        | RvOpc.lui | RvOpc.auipc | RvOpc.jal => rdOk
        | RvOpc.jalr   => (f3 == 0) && rs1Ok && rdOk
        | RvOpc.branch => (f3 != 2) && (f3 != 3) && rs1Ok && rs2Ok
        | RvOpc.load   => rs1Ok && rdOk && memAlOk
        | RvOpc.store  => (!f3[2]) && rs1Ok && rs2Ok && memAlOk
        | RvOpc.opImm  => rs1Ok && rdOk && (((f3 != 1) && (f3 != 5)) || (zbbImmOp != 0) ||
                            (f7 == 0) || ((f3 == 5) && (f7 == 0x20)))
        | RvOpc.op     => ((f7 == 0) || ((f7 == 0x20) && ((f3 == 0) || (f3 == 5))) ||
                           (zbbRegOp != 0) || isMulOp) && rdOk && rs1Ok && rs2Ok
        | RvOpc.fence  => (f3 == 0) || (f3 == 1)
        | RvOpc.system => okMret || okEbrk || isWfi || okCsr
        | _ => false)
      let csrSrc := if f3[2] then zext(32, rs1) else v1
      let csrLo  := zext(32, inp.csrRdata[20:0])
      -- 3. Load/store alignment, writeback, & architectural state update
      let byteSh := 8 * memOff.toNat; let ldSh := inp.rdata >>> byteSh
      let okMulDiv := isOp && isMulOp && instrOk
      let doWb := (!inp.irqTake) && instrOk && (match opc with
        | RvOpc.lui | RvOpc.auipc | RvOpc.jal | RvOpc.jalr
        | RvOpc.load | RvOpc.opImm | RvOpc.op => true
        | RvOpc.system => okCsr | _ => false)
      let wbVal := match opc with
        | RvOpc.lui => immU | RvOpc.auipc => effAddr | RvOpc.jal | RvOpc.jalr => pcNextSeq
        | RvOpc.load => (match f3 with
            | 0 => sext(ldSh[7:0]) | 1 => sext(ldSh[15:0])
            | 4 => zext(ldSh[7:0]) | 5 => zext(ldSh[15:0]) | _ => inp.rdata)
        | RvOpc.system => inp.csrRdata
        | _ => if okMulDiv then (if inp.mulBusy then inp.mulShared33[31:0] else 0) else aluRes
      let nextPc := if inp.irqTake then inp.trapTarget &&& 0xFFFFFFFE
        else match opc with
          | RvOpc.jal => effAddr | RvOpc.jalr => effAddr &&& 0xFFFFFFFE
          | RvOpc.branch => if brCond then effAddr else pcNextSeq
          | RvOpc.system => if okMret then inp.mepc else if okEbrk then inp.trapTarget
                            else pcNextSeq
          | _ => pcNextSeq
      let wb8 := wbVal[7:0]; let lo8 := st.bioOut[7:0]; let hi3 := st.bioOut[10:8]
      let m := st.bioMask; let rdN := rd.toNat
      let stNext :=
        if !inp.rstN then const(agateCoreReset.toQ)
        else if (!inp.en) || st.halted then st
        else if (!inp.irqTake) && (!instrOk) then { st with halted := true, qwaitReq := false }
        else { regs := if doWb && (rdN != 0) && (rdN < 16) then st.regs[rdN - 1 := wbVal]
                       else st.regs
             , pcHi := nextPc[20:1], halted := false
             , bioOut := if !doWb then st.bioOut else match rd with
                 | BioReg.data => wbVal[10:8] ++ ((lo8 &&& ~~~m) ||| (wb8 &&& m))
                 | BioReg.set  => (hi3 ||| wbVal[10:8]) ++ (lo8 ||| (wb8 &&& m))
                 | BioReg.clr  => (hi3 &&& wbVal[10:8]) ++ (lo8 &&& (wb8 ||| ~~~m))
                 | _ => st.bioOut
             , bioDir := if doWb && (rd == BioReg.dir) then wb8 else st.bioDir
             , bioMask := if doWb && (rd == BioReg.mask) then wb8 else st.bioMask
             , qwaitReq := doWb && (rd == BioReg.qwait)
             , qwaitMsk := if doWb && (rd == BioReg.qwait) then wbVal[3:0] else st.qwaitMsk }
      let active := inp.rstN && (!st.halted) && (!inp.irqTake) && instrOk
      let isSt   := active && (opc == RvOpc.store)
      let mulGo  := active && okMulDiv
      (stNext,
        { memIsLoad := active && (opc == RvOpc.load), memIsStore := isSt, effAddr := effAddr
        , storeWdata := match f3 with | 0 => zext(v2[7:0]) <<< byteSh
                                      | 1 => zext(v2[15:0]) <<< byteSh | _ => v2
        , memWstrb := if !isSt then 0 else match f3 with
            | 0 => $aOneHot4(memOff) | 1 => 3#4 <<< memOff | _ => 0xF
        , mulDivReq := mulGo, mulDivIsClmul := mulGo && isClmul
        , mulDivF3 := if mulGo then f3 else 0, rawV1 := v1, rawV2 := v2
        , fenceI := active && (opc == RvOpc.fence) && (f3 == 1), isMret := active && okMret
        , isEbreakTrap := active && okEbrk, isWfi := active && isWfi
        , csrWe := active && okCsr && ((f3[1:0] == 1) || (rs1 != 0))
        , csrWdata := match f3[1:0] with
            | 1 => csrSrc | 2 => csrLo ||| csrSrc | _ => csrLo &&& ~~~csrSrc
        , brTaken := (opc == RvOpc.branch) && brCond }))
end

agate_lower qAgateCore := aCore

public section
theorem agateCore_sizes :
    AgateCoreState.qtype.size = 533 ∧ AgateCoreState.qtype.hasNoPadding = true := ⟨rfl, rfl⟩
#assert_std3 agateCore_sizes
end
end LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioHarvard.Configurations.S
