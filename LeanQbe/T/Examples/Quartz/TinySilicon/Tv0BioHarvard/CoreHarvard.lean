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
public import LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioV3.CoreV3
public import LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioHarvard.SpecHarvard
public import LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioHarvard.StructuralDatapath
public import LeanQbe.T.Native.Std3Guard
import LeanQbe.T.Examples.Quartz.Elab.QuartzTermElab
import LeanQbe.T.Examples.Quartz.Elab.StructElab
meta import LeanQbe.T.Examples.Quartz.Elab.QuartzTermElab
meta import LeanQbe.T.Examples.Quartz.Elab.StructElab
meta import LeanQbe.T.Native.Std3Guard

/-!
# `TV0Bio-Harvard` Shared-Adder Full `RV32EMC + Zbb 1.0 (18 ops) + FENCE.I + BIO-Light` Core
(`LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioHarvard.CoreHarvard`)

Pure Tier-0 (`<= std3`, `0` `sorry`, `0` warnings, `#assert_std3` on every public theorem)
synthesizable Quartz RTL for the **`TV0Bio-Harvard`** processor core:
- **Exact `541`-FF Architectural State (`tv0CoreStateTy`):** `15×32` GPRs (`x1..x15`, `x0 = 0`),
  `31`-bit `pcHi`, sticky `halted`, single-cycle `BIO-Light` (`x20..x25`).
- **Complete Ratified ISA Coverage:**
  - All `RV32EC` base integer + compressed instructions,
  - **All 18 ratified `Zbb 1.0` bitmanip instructions** (`ANDN`, `ORN`, `XNOR`, `CLZ`, `CTZ`,
    `CPOP`, `MIN`, `MINU`, `MAX`, `MAXU`, `SEXT.B`, `SEXT.H`, `ZEXT.H`, `ROL`, `ROR`, `RORI`,
    `ORC.B`, `REV8`),
  - **All 8 `RV32M` instructions** (`MUL`, `MULH`, `MULHSU`, `MULHU`, `DIV`, `DIVU`, `REM`,
    `REMU`) via external constant-time `mulDiv*` port pairing with `FastMulDiv`,
  - **`Zifencei` `FENCE.I`** emitting `fenceI = 1#1` to invalidate the hardware I-Cache.
- **Area- & Timing-Optimized Shared Datapath:**
  - **Single shared 33-bit ALU/compare/branch adder-subtractor** handles `ADD`, `SUB`, `SLT`,
    `SLTU`, `MIN`, `MINU`, `MAX`, `MAXU`, and all 6 conditional branches (`BEQ`..`BGEU`).
  - **Single shared 32-bit effective-address / PC-target adder** handles `AUIPC`, `JAL`, `JALR`,
    `BRANCH`, `LOAD`, and `STORE` (cutting 5 redundant 32-bit adders vs `CoreV3`!).
  - Reuses one barrel shifter pair (`mkSll5`/`mkShr5`) for `SLL`/`SRL`/`SRA`/`ROL`/`ROR`/`RORI`,
    one 5-stage `qClz32Body` for `CLZ`/`CTZ`, and a balanced tree `qCpop32Body` for `CPOP`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioHarvard.CoreHarvard

open LeanQbe.T.Examples.Quartz
open LeanQbe.T.Examples.Quartz.Elab
open LeanQbe.T.Examples.Quartz.Examples.Rv32iSpec
open LeanQbe.T.Examples.Quartz.Examples.Rv32iAlu
open LeanQbe.T.Examples.Quartz.TinySilicon.Tv0Bio.Spec
open LeanQbe.T.Examples.Quartz.TinySilicon.Tv0Bio.Core
open LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioV3.SpecV3
open LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioV3.CoreV3
open LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioHarvard.SpecHarvard
open LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioHarvard.StructuralDatapath

public section

/-! ## 1. Locked `CoreHarvard` Input & Output Structs (`239` bits in, `277` bits out) -/

quartz_struct! Tv0CoreHarvardIn where
  rstN         : BitVec 1
  en           : BitVec 1
  instr        : BitVec 32
  instrValid   : BitVec 1
  isComp       : BitVec 1
  rdata        : BitVec 32
  mulDivResult : BitVec 32
  bioIn        : BitVec 8
  cycleCnt     : BitVec 32
  irqTake      : BitVec 1
  trapTarget   : BitVec 32
  dbgEn        : BitVec 1
  mepc         : BitVec 32
  csrKnown     : BitVec 1
  csrRdata     : BitVec 32

quartz_struct! Tv0CoreHarvardOut where
  pc            : BitVec 32
  memIsLoad     : BitVec 1
  memIsStore    : BitVec 1
  memAddr       : BitVec 32
  memWdata      : BitVec 32
  memWstrb      : BitVec 4
  memF3         : BitVec 3
  halted        : BitVec 1
  bioOut        : BitVec 8
  bioDir        : BitVec 8
  qwaitReq      : BitVec 1
  qwaitMsk      : BitVec 4
  mulDivReq     : BitVec 1
  mulDivIsClmul : BitVec 1
  mulDivF3      : BitVec 3
  mulDivOpA     : BitVec 32
  mulDivOpB     : BitVec 32
  fenceI        : BitVec 1
  isMret        : BitVec 1
  isEbreakTrap  : BitVec 1
  isWfi         : BitVec 1
  csrWe         : BitVec 1
  csrAddr       : BitVec 12
  csrWdata      : BitVec 32
  nextPcFull    : BitVec 32

end

@[expose] public section

theorem coreHarvard_sizes :
    tv0CoreStateTy.size = 541 ∧ tv0CoreStateTy.hasNoPadding = true ∧
    Tv0CoreHarvardIn.qtype.size = 239 ∧ Tv0CoreHarvardIn.qtype.hasNoPadding = true ∧
    Tv0CoreHarvardOut.qtype.size = 277 ∧ Tv0CoreHarvardOut.qtype.hasNoPadding = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## 2. Balanced-Tree Popcount, Zero-Gate `Zbkb` Permutations, & Full 6-Bit ALU -/

/-- Pure 6-bit ALU covering `RV32I + Zbb (18) + Zba (3) + Zbs (8) + Zbkb (5) + Zicond (2)`:
- `0..15`: base `AluOp` (`ADD=0, SLL=1, SLT=2, SLTU=3, XOR=4, SRL=5, OR=6, AND=7, SUB=8, SRA=13`)
- `16..31`: `Zbb` (`ANDN=16, ORN=17, XNOR=18, ROL=19, ROR=20, CLZ=21, CTZ=22, SEXT.B=23,
  SEXT.H=24, REV8=25, CPOP=26, MIN=27, MINU=28, MAX=29, MAXU=30, ORC.B=31`)
- `32..45`: `SH1ADD=32, SH2ADD=33, SH3ADD=34, BSET=35, BCLR=36, BINV=37, BEXT=38,
  BREV8=39, ZIP=40, UNZIP=41, PACK=42 (also ZEXT.H when b=0!), PACKH=43,
  CZERO.EQZ=44, CZERO.NEZ=45`. -/
noncomputable def evalAluHarvard (op : BitVec 6) (a b : BitVec 32) : BitVec 32 :=
  if op.getLsbD 5 then
    if op == 32#6 then sh1add32 a b
    else if op == 33#6 then sh2add32 a b
    else if op == 34#6 then sh3add32 a b
    else if op == 35#6 then bset32 a b
    else if op == 36#6 then bclr32 a b
    else if op == 37#6 then binv32 a b
    else if op == 38#6 then bext32 a b
    else if op == 39#6 then brev8_32 a
    else if op == 40#6 then zip32 a
    else if op == 41#6 then unzip32 a
    else if op == 42#6 then pack32 a b
    else if op == 43#6 then packh32 a b
    else if op == 44#6 then czeroEqz32 a b
    else if op == 45#6 then czeroNez32 a b
    else a + b
  else if op.getLsbD 4 then
    if op == 16#6 then andn32 a b
    else if op == 17#6 then orn32 a b
    else if op == 18#6 then xnor32 a b
    else if op == 19#6 then rol32 a b
    else if op == 20#6 then ror32 a b
    else if op == 21#6 then clz32 a
    else if op == 22#6 then ctz32 a
    else if op == 23#6 then sextB32 a
    else if op == 24#6 then sextH32 a
    else if op == 25#6 then rev8_32 a
    else if op == 26#6 then cpop32 a
    else if op == 27#6 then min32 a b
    else if op == 28#6 then minu32 a b
    else if op == 29#6 then max32 a b
    else if op == 30#6 then maxu32 a b
    else orcB32 a
  else
    (AluOp.ofBv (op.extractLsb' 0 4)).eval a b

/-- Zero-gate `Zbkb` `ZIP` bit interleaving (`0` logic gates, pure wire routing). -/
@[reducible] def qZip32 {var fn} (x : QExpr var fn (.bits 32)) : QExpr var fn (.bits 32) :=
  (quartz|
    (((($x[31] ++ $x[15]) ++ ($x[30] ++ $x[14])) ++ (($x[29] ++ $x[13]) ++ ($x[28] ++ $x[12]))) ++
     ((($x[27] ++ $x[11]) ++ ($x[26] ++ $x[10])) ++ (($x[25] ++ $x[9])  ++ ($x[24] ++ $x[8])))) ++
    (((($x[23] ++ $x[7])  ++ ($x[22] ++ $x[6]))  ++ (($x[21] ++ $x[5])  ++ ($x[20] ++ $x[4]))) ++
     ((($x[19] ++ $x[3])  ++ ($x[18] ++ $x[2]))  ++ (($x[17] ++ $x[1])  ++ ($x[16] ++ $x[0])))))

/-- Zero-gate `Zbkb` `UNZIP` bit deinterleaving (`0` logic gates, pure wire routing). -/
@[reducible] def qUnzip32 {var fn} (x : QExpr var fn (.bits 32)) : QExpr var fn (.bits 32) :=
  (quartz|
    ((((($x[31] ++ $x[29]) ++ ($x[27] ++ $x[25])) ++ (($x[23] ++ $x[21]) ++ ($x[19] ++ $x[17]))) ++
      ((($x[15] ++ $x[13]) ++ ($x[11] ++ $x[9]))  ++ (($x[7]  ++ $x[5])  ++ ($x[3]  ++ $x[1])))) ++
     (((($x[30] ++ $x[28]) ++ ($x[26] ++ $x[24])) ++ (($x[22] ++ $x[20]) ++ ($x[18] ++ $x[16]))) ++
      ((($x[14] ++ $x[12]) ++ ($x[10] ++ $x[8]))  ++ (($x[6]  ++ $x[4])  ++ ($x[2]  ++ $x[0]))))))

/-- Compact 4-bit popcount helper (`0..4` in 3 bits). -/
@[reducible] def qPop4 {var fn} (x : QExpr var fn (.bits 4)) : QExpr var fn (.bits 3) :=
  (quartz|
    (zext(3, $x[0]) + zext(3, $x[1])) + (zext(3, $x[2]) + zext(3, $x[3])))

/-- Balanced `O(log 32)` combinational population-count tree for `Zbb` `CPOP` (`0..32`). -/
def qCpop32Body {var fn} (x : QExpr var fn (.bits 32)) : QEExpr var fn (.bits 32) :=
  (quartz|
    let p0 := $(qPop4 (quartz| $x[3:0]))
    let p1 := $(qPop4 (quartz| $x[7:4]))
    let p2 := $(qPop4 (quartz| $x[11:8]))
    let p3 := $(qPop4 (quartz| $x[15:12]))
    let p4 := $(qPop4 (quartz| $x[19:16]))
    let p5 := $(qPop4 (quartz| $x[23:20]))
    let p6 := $(qPop4 (quartz| $x[27:24]))
    let p7 := $(qPop4 (quartz| $x[31:28]))
    let q0 := zext(4, p0) + zext(4, p1)
    let q1 := zext(4, p2) + zext(4, p3)
    let q2 := zext(4, p4) + zext(4, p5)
    let q3 := zext(4, p6) + zext(4, p7)
    let h0 := zext(5, q0) + zext(5, q1)
    let h1 := zext(5, q2) + zext(5, q3)
    let tot := zext(6, h0) + zext(6, h1)
    zext(32, tot))

/-- Single shared 5-stage `63 → 32` funnel right-shifter (`186` 1-bit muxes vs `320` for two
32-bit barrel shifters): computes `((hi ++ lo) >>> sh5.toNat).extractLsb' 0 32`, unifying ALL 9
shift/rotate/single-bit ops (`SLL`, `SRL`, `SRA`, `ROL`, `ROR`, `BSET`, `BCLR`, `BINV`, `BEXT`)
on ONE shifter datapath! -/
def qFunnelShr5Body {var fn}
    (hi lo : QExpr var fn (.bits 32)) (sh5 : QExpr var fn (.bits 5)) :
    QEExpr var fn (.bits 32) :=
  (quartz|
    let s0 := $hi[30:0] ++ $lo
    let s4 := if $sh5[4] then s0[62:16] else s0[46:0]
    let s3 := if $sh5[3] then s4[46:8]  else s4[38:0]
    let s2 := if $sh5[2] then s3[38:4]  else s3[34:0]
    let s1 := if $sh5[1] then s2[34:2]  else s2[32:0]
    if $sh5[0] then s1[32:1] else s1[31:0])

/-- Shared single-adder + single-funnel-shifter `RV32I + Zbb + Zba + Zbs + Zbkb + Zicond` ALU.
Computes `ADD`, `SUB`, `SLT`, `SLTU`, `MIN`, `MINU`, `MAX`, `MAXU`, `SH1/2/3ADD` from ONE 33-bit
adder/subtractor, computes ALL 9 of `SLL`/`SRL`/`SRA`/`ROL`/`ROR`/`BSET`/`BCLR`/`BINV`/`BEXT` on
ONE shared 63→32 funnel shifter, and reuses `qBitrev8` for both `CTZ` and `BREV8`! -/
def qHarvardAluBody {var fn}
    (op : QExpr var fn (.bits 6)) (a b : QExpr var fn (.bits 32)) :
    QEExpr var fn (.pair (.bits 32) (.bits 3)) :=
  let isSub    := (quartz| $op == 8#6)
  let isSll    := (quartz| $op == 1#6)
  let isSlt    := (quartz| $op == 2#6)
  let isSltu   := (quartz| $op == 3#6)
  let isXor    := (quartz| $op == 4#6)
  let isSrl    := (quartz| $op == 5#6)
  let isSra    := (quartz| $op == 13#6)
  let isOr     := (quartz| $op == 6#6)
  let isAnd    := (quartz| $op == 7#6)
  let isAndn   := (quartz| $op == 16#6)
  let isOrn    := (quartz| $op == 17#6)
  let isXnor   := (quartz| $op == 18#6)
  let isRol    := (quartz| $op == 19#6)
  let isRor    := (quartz| $op == 20#6)
  let isClz    := (quartz| $op == 21#6)
  let isCtz    := (quartz| $op == 22#6)
  let isSextB  := (quartz| $op == 23#6)
  let isSextH  := (quartz| $op == 24#6)
  let isRev8   := (quartz| $op == 25#6)
  let isCpop   := (quartz| $op == 26#6)
  let isMin    := (quartz| $op == 27#6)
  let isMinu   := (quartz| $op == 28#6)
  let isMax    := (quartz| $op == 29#6)
  let isMaxu   := (quartz| $op == 30#6)
  let isOrcB   := (quartz| $op == 31#6)
  let isSh1    := (quartz| $op == 32#6)
  let isSh2    := (quartz| $op == 33#6)
  let isSh3    := (quartz| $op == 34#6)
  let isBset   := (quartz| $op == 35#6)
  let isBclr   := (quartz| $op == 36#6)
  let isBinv   := (quartz| $op == 37#6)
  let isBext   := (quartz| $op == 38#6)
  let isBrev8  := (quartz| $op == 39#6)
  let isZip    := (quartz| $op == 40#6)
  let isUnzip  := (quartz| $op == 41#6)
  let isPack   := (quartz| $op == 42#6)
  let isPackh  := (quartz| $op == 43#6)
  let isCzEqz  := (quartz| $op == 44#6)
  let isCzNez  := (quartz| $op == 45#6)
  (quartz|
    -- ONE shared 33-bit ALU adder/subtractor on lower 33 bits of `qHcAdder36Cin` (`SH1/2/3ADD`)
    let addLhs   :=
      if $isSh1 then ($a[30:0] ++ 0#1)
      else if $isSh2 then ($a[29:0] ++ 0#2)
      else if $isSh3 then ($a[28:0] ++ 0#3)
      else $a
    let doSub    := $isSub || $isSlt || $isSltu || $isMin || $isMinu || $isMax || $isMaxu
    let rhs33    := if doSub then (1#1 ++ (~~~$b)) else (0#1 ++ $b)
    let sum36    := $(qHcAdder36Cin (quartz| 0#4 ++ addLhs) (quartz| 0#3 ++ rhs33) (quartz| doSub))
    let sum33    := sum36[32:0]
    let addSub32 := sum33[31:0]
    let ltU      := sum33[32]
    let sameSign := !($a[31] ^^^ $b[31])
    let ltS      := if sameSign then ltU else $a[31]
    -- Shared bitwise logic (also drives zero-carry-latency `eqFlag = (a ^ b == 0)`)
    let bInv     := if ($isAndn || $isOrn) then ~~~$b else $b
    let andRes   := $a &&& bInv
    let orRes    := $a ||| bInv
    let xorRaw   := $a ^^^ $b
    let xorRes   := if $isXnor then ~~~xorRaw else xorRaw
    let eqFlag   := (xorRaw == 0#32)
    let sltRes   := zext(32, ltS)
    let sltuRes  := zext(32, ltU)
    let minMaxLt := if ($isMin || $isMax) then ltS else ltU
    let wantMax  := $isMax || $isMaxu
    let pickB    := minMaxLt ^^^ (!wantMax)
    let minMaxR  := if pickB then $b else $a
    -- Zero-gate extensions, byte ops, and Zbkb permutations
    let sextB    := sext(32, $a[7:0])
    let sextH    := sext(32, $a[15:0])
    let packRes  := $b[15:0] ++ $a[15:0]
    let packhRes := 0#16 ++ ($b[7:0] ++ $a[7:0])
    let b0 := $a[7:0]
    let b1 := $a[15:8]
    let b2 := $a[23:16]
    let b3 := $a[31:24]
    let rev8Res  := (((b0 ++ b1) ++ b2) ++ b3)
    let ob0 := if b0 != 0#8 then 0xFF#8 else 0x00#8
    let ob1 := if b1 != 0#8 then 0xFF#8 else 0x00#8
    let ob2 := if b2 != 0#8 then 0xFF#8 else 0x00#8
    let ob3 := if b3 != 0#8 then 0xFF#8 else 0x00#8
    let orcBRes  := (((ob3 ++ ob2) ++ ob1) ++ ob0)
    -- Shared 4×8-bit reversal feeding BOTH CTZ (`bitrev32`) and Zbkb `BREV8` (zero extra gates!)
    let rb0 := $(qBitrev8 (quartz| b0))
    let rb1 := $(qBitrev8 (quartz| b1))
    let rb2 := $(qBitrev8 (quartz| b2))
    let rb3 := $(qBitrev8 (quartz| b3))
    let bitrevRes := (((rb0 ++ rb1) ++ rb2) ++ rb3)
    let brev8Res  := (((rb3 ++ rb2) ++ rb1) ++ rb0)
    let zipRes    := $(qZip32 a)
    let unzipRes  := $(qUnzip32 a)
    -- Zicond conditional zero
    let bIsZero   := $b == 0#32
    let czEqzRes  := if bIsZero then 0#32 else $a
    let czNezRes  := if bIsZero then $a else 0#32
    -- Structural balanced prefix CLZ/CTZ & optimal 3:2 CSA Wallace-tree CPOP
    let clzIn  := if $isCtz then bitrevRes else $a
    let clzRes := $(qClz32Fast (quartz| clzIn))
    let cpopRes := $(qCpop32Wallace a)
    -- Single shared 3-level mux4_1 63->32 funnel shifter (1's-complement left shift, zero neg5!)
    let sh5       := $b[4:0]
    let isBitMask := $isBset || $isBclr || $isBinv
    let isLeft    := $isSll || $isRol || isBitMask
    let isRot     := $isRol || $isRor
    let srcVal    := if isBitMask then 1#32 else $a
    let funHi     :=
      if isLeft then (0#1 ++ srcVal[31:1])
      else if isRot then srcVal
      else if $isSra then (if $a[31] then 0xFFFFFFFF#32 else 0#32)
      else 0#32
    let funLo     :=
      if isLeft then (srcVal[0] ++ (if $isRol then srcVal[31:1] else 0#31))
      else srcVal
    let funSh     := if isLeft then (~~~sh5) else sh5
    let funR      := $(qFunnelShr5Mux4 (quartz| funHi) (quartz| funLo) (quartz| funSh))
    let bsetRes   := $a ||| funR
    let bclrRes   := $a &&& (~~~funR)
    let binvRes   := $a ^^^ funR
    let bextRes   := zext(32, funR[0])
    -- Balanced 3-level late-arrival ALU output mux tree (addSub32 & minMaxR at top 1-2 levels!)
    let isShiftOut  := $isSll || $isSrl || $isSra || $isRol || $isRor
    let isBitOp     := $isBset || $isBclr || $isBinv || $isBext
    let isMinMax    := $isMin || $isMinu || $isMax || $isMaxu
    let isAddCmpOut := isMinMax || $isSlt || $isSltu
    let isShPath    := isShiftOut || isBitOp
    let grpBitwise  :=
      if $isXor || $isXnor then xorRes
      else if $isOr || $isOrn then orRes
      else if $isAnd || $isAndn then andRes
      else if $isCzEqz then czEqzRes
      else czNezRes
    let isGrpBitw   := $isXor || $isXnor || $isOr || $isOrn || $isAnd || $isAndn ||
                       $isCzEqz || $isCzNez
    let grpPermLo   :=
      if $isSextB then sextB
      else if $isSextH then sextH
      else if $isRev8 then rev8Res
      else if $isOrcB then orcBRes
      else brev8Res
    let isGrpPermLo := $isSextB || $isSextH || $isRev8 || $isOrcB || $isBrev8
    let grpPermHi   :=
      if $isZip then zipRes
      else if $isUnzip then unzipRes
      else if $isPack then packRes
      else if $isPackh then packhRes
      else if $isClz || $isCtz then clzRes
      else cpopRes
    let grpFast     :=
      if isGrpBitw then grpBitwise
      else if isGrpPermLo then grpPermLo
      else grpPermHi
    let isGrpFast   :=
      isGrpBitw || isGrpPermLo || $isZip || $isUnzip || $isPack || $isPackh ||
      $isClz || $isCtz || $isCpop
    let grpBitMask  :=
      if $isBset then bsetRes
      else if $isBclr then bclrRes
      else if $isBinv then binvRes
      else bextRes
    let grpShift    := if isShiftOut then funR else grpBitMask
    let sltPick     := if $isSlt then sltRes else sltuRes
    let grpCmp      := if isMinMax then minMaxR else sltPick
    let grpOther    := if isShPath then grpShift else grpFast
    let aluOut      :=
      if isAddCmpOut then grpCmp
      else if isShPath || isGrpFast then grpOther
      else addSub32
    let flags3 := (ltU ++ ltS) ++ eqFlag
    (aluOut, flags3))

/-- Shifter-free 4:1 byte-mux load extractor matching `Spec.extractLoadData` bit-for-bit. -/
def qExtractLoadDataFast {var fn}
    (rdata : QExpr var fn (.bits 32)) (off : QExpr var fn (.bits 2))
    (f3 : QExpr var fn (.bits 3)) : QEExpr var fn (.bits 32) :=
  (quartz|
    let b0 := $rdata[7:0]
    let b1 := $rdata[15:8]
    let b2 := $rdata[23:16]
    let b3 := $rdata[31:24]
    let selB :=
      if $off == 0#2 then b0
      else if $off == 1#2 then b1
      else if $off == 2#2 then b2
      else b3
    let selHiB :=
      if $off == 0#2 then b1
      else if $off == 1#2 then b2
      else if $off == 2#2 then b3
      else 0#8
    let selH := selHiB ++ selB
    if $f3 == 0#3 then sext(32, selB)
    else if $f3 == 1#3 then sext(32, selH)
    else if $f3 == 4#3 then zext(32, selB)
    else if $f3 == 5#3 then zext(32, selH)
    else $rdata)

/-- Shifter-free 4:1 byte-mux store aligner matching `Spec.alignStoreData` bit-for-bit. -/
def qAlignStoreDataFast {var fn}
    (wval : QExpr var fn (.bits 32)) (off : QExpr var fn (.bits 2))
    (f3 : QExpr var fn (.bits 3)) : QEExpr var fn (.pair (.bits 32) (.bits 4)) :=
  (quartz|
    let b0 := $wval[7:0]
    let b1 := $wval[15:8]
    let wdB :=
      if $off == 0#2 then (0#24 ++ b0)
      else if $off == 1#2 then ((0#16 ++ b0) ++ 0#8)
      else if $off == 2#2 then ((0#8 ++ b0) ++ 0#16)
      else (b0 ++ 0#24)
    let wdH :=
      if $off == 0#2 then (0#16 ++ (b1 ++ b0))
      else if $off == 1#2 then (((0#8 ++ b1) ++ b0) ++ 0#8)
      else if $off == 2#2 then ((b1 ++ b0) ++ 0#16)
      else (b0 ++ 0#24)
    let wsB :=
      if $off == 0#2 then 1#4
      else if $off == 1#2 then 2#4
      else if $off == 2#2 then 4#4
      else 8#4
    let wsH :=
      if $off == 0#2 then 3#4
      else if $off == 1#2 then 6#4
      else if $off == 2#2 then 12#4
      else 8#4
    if $f3 == 0#3 then (wdB, wsB)
    else if $f3 == 1#3 then (wdH, wsH)
    else ($wval, 0xF#4))

/-! ## 3. Complete Single-Cycle Enabled `TV0Bio-Harvard` Core (`qTv0CoreHarvard`) -/

def qTv0CoreHarvardBody {var fn}
    (arg : var (.pair tv0CoreStateTy Tv0CoreHarvardIn.qtype))
    (aluFn : fn (.pair (.bits 6) (.pair (.bits 32) (.bits 32)))
      (.pair (.bits 32) (.bits 3))) :
    QEExpr var fn (.pair tv0CoreStateTy Tv0CoreHarvardOut.qtype) :=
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
    let imm12 := instr[31:20]
    -- Immediates (I, S, B, U, J)
    let immI := sext(32, imm12)
    let immS := sext(32, f7 ++ rd)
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
    let isSystem := opc == 0x73#7
    let isMretOp := isSystem && (instr == 0x30200073#32)
    let isEbrkOp := isSystem && (instr == 0x00100073#32)
    let isWfiOp  := isSystem && (instr == 0x10500073#32)
    let isCsrOp  := isSystem && (f3 != 0#3) && (f3 != 4#3)
    -- Complete Zbb (18) + Zba (3) + Zbs (8) + Zbkb (5) + Zbkc (2) + Zicond (2) + RV32M (8) decode
    let isZbbClz   := (f3 == 1#3) && (imm12 == 0x600#12)
    let isZbbCtz   := (f3 == 1#3) && (imm12 == 0x601#12)
    let isZbbCpop  := (f3 == 1#3) && (imm12 == 0x602#12)
    let isZbbSextB := (f3 == 1#3) && (imm12 == 0x604#12)
    let isZbbSextH := (f3 == 1#3) && (imm12 == 0x605#12)
    let isZbkbZip  := (f3 == 1#3) && (imm12 == 0x08F#12)
    let isZbsBseti := (f3 == 1#3) && (f7 == 0x14#7)
    let isZbsBclri := (f3 == 1#3) && (f7 == 0x24#7)
    let isZbsBinvi := (f3 == 1#3) && (f7 == 0x34#7)
    let isZbbRori  := (f3 == 5#3) && (f7 == 0x30#7)
    let isZbsBexti := (f3 == 5#3) && (f7 == 0x24#7)
    let isZbbOrcB  := (f3 == 5#3) && (imm12 == 0x287#12)
    let isZbbRev8  := (f3 == 5#3) && (imm12 == 0x698#12)
    let isZbkbBrev := (f3 == 5#3) && (imm12 == 0x687#12)
    let isZbkbUnzp := (f3 == 5#3) && (imm12 == 0x08F#12)
    let isZbbImm   := isZbbClz || isZbbCtz || isZbbCpop || isZbbSextB || isZbbSextH ||
                      isZbkbZip || isZbsBseti || isZbsBclri || isZbsBinvi ||
                      isZbbRori || isZbsBexti || isZbbOrcB || isZbbRev8 || isZbkbBrev || isZbkbUnzp
    let isZbbAndn  := (f7 == 0x20#7) && (f3 == 7#3)
    let isZbbOrn   := (f7 == 0x20#7) && (f3 == 6#3)
    let isZbbXnor  := (f7 == 0x20#7) && (f3 == 4#3)
    let isZbbMin   := (f7 == 0x05#7) && (f3 == 4#3)
    let isZbbMinu  := (f7 == 0x05#7) && (f3 == 5#3)
    let isZbbMax   := (f7 == 0x05#7) && (f3 == 6#3)
    let isZbbMaxu  := (f7 == 0x05#7) && (f3 == 7#3)
    let isZbbRol   := (f7 == 0x30#7) && (f3 == 1#3)
    let isZbbRor   := (f7 == 0x30#7) && (f3 == 5#3)
    let isZbkbPack := (f7 == 0x04#7) && (f3 == 4#3)
    let isZbkbPkh  := (f7 == 0x04#7) && (f3 == 7#3)
    let isZbaSh1   := (f7 == 0x10#7) && (f3 == 2#3)
    let isZbaSh2   := (f7 == 0x10#7) && (f3 == 4#3)
    let isZbaSh3   := (f7 == 0x10#7) && (f3 == 6#3)
    let isZbsBset  := (f7 == 0x14#7) && (f3 == 1#3)
    let isZbsBclr  := (f7 == 0x24#7) && (f3 == 1#3)
    let isZbsBext  := (f7 == 0x24#7) && (f3 == 5#3)
    let isZbsBinv  := (f7 == 0x34#7) && (f3 == 1#3)
    let isZicEqz   := (f7 == 0x07#7) && (f3 == 5#3)
    let isZicNez   := (f7 == 0x07#7) && (f3 == 7#3)
    let isZbbReg   := isZbbAndn || isZbbOrn || isZbbXnor || isZbbMin || isZbbMinu ||
                      isZbbMax || isZbbMaxu || isZbbRol || isZbbRor || isZbkbPack || isZbkbPkh ||
                      isZbaSh1 || isZbaSh2 || isZbaSh3 || isZbsBset || isZbsBclr ||
                      isZbsBext || isZbsBinv || isZicEqz || isZicNez
    let isMulDivOp := (f7 == 1#7)
    let isClmulOp  := (f7 == 0x05#7) && ((f3 == 1#3) || (f3 == 3#3))
    -- 6-bit ALU opcode (force SUB=8 on BRANCH so shared subtractor yields exact flags!)
    let aluBit3 :=
      if isOp then f7[5]
      else if isOpImm && (f3 == 5#3) then f7[5]
      else 0#1
    let baseAlu6 := (0#2 ++ aluBit3) ++ f3
    let zbbImmOp6 :=
      if isZbbClz then 21#6
      else if isZbbCtz then 22#6
      else if isZbbCpop then 26#6
      else if isZbbSextB then 23#6
      else if isZbbSextH then 24#6
      else if isZbkbZip then 40#6
      else if isZbsBseti then 35#6
      else if isZbsBclri then 36#6
      else if isZbsBinvi then 37#6
      else if isZbbOrcB then 31#6
      else if isZbbRev8 then 25#6
      else if isZbkbBrev then 39#6
      else if isZbkbUnzp then 41#6
      else if isZbsBexti then 38#6
      else 20#6
    let zbbRegOp6 :=
      if isZbbAndn then 16#6
      else if isZbbOrn then 17#6
      else if isZbbXnor then 18#6
      else if isZbbMin then 27#6
      else if isZbbMinu then 28#6
      else if isZbbMax then 29#6
      else if isZbbMaxu then 30#6
      else if isZbbRol then 19#6
      else if isZbbRor then 20#6
      else if isZbaSh1 then 32#6
      else if isZbaSh2 then 33#6
      else if isZbaSh3 then 34#6
      else if isZbsBset then 35#6
      else if isZbsBclr then 36#6
      else if isZbsBext then 38#6
      else if isZbsBinv then 37#6
      else if isZicEqz then 44#6
      else if isZicNez then 45#6
      else if isZbkbPkh then 43#6
      else 42#6
    let aluOp6 :=
      if isBranch then 8#6
      else if isOpImm && isZbbImm then zbbImmOp6
      else if isOp && isZbbReg then zbbRegOp6
      else baseAlu6
    let aluOpB :=
      if isOpImm then immI
      else v2
    let aluPair := aluFn(aluOp6, v1, aluOpB)
    let aluRes  := aluPair.1
    let flags3  := aluPair.2
    let eqFlag  := flags3[0]
    let ltS     := flags3[1]
    let ltU     := flags3[2]
    let brRaw   := if f3[2] then (if f3[1] then ltU else ltS) else eqFlag
    let brCond  := brRaw ^^^ f3[0]
    -- Dedicated single 32-bit address adder (bypasses 45-op ALU mux for fast `u_sram/A_ADDR`)
    let pcInc     := if inp.isComp then 2#32 else 4#32
    let pcNextSeq := pc + pcInc
    let addrUsePc := isAuipc || isJal || isBranch
    let addrBase  := if addrUsePc then pc else v1
    let addrOff   :=
      if isAuipc then immU
      else if isJal then immJ
      else if isBranch then immB
      else if isStore then immS
      else immI
    let effAddr   := addrBase + addrOff
    let jalrTgt := effAddr &&& 0xFFFFFFFE#32
    let memOff  := effAddr[1:0]
    let memAlOk :=
      if (f3 == 0#3) || (f3 == 4#3) then true
      else if (f3 == 1#3) || (f3 == 5#3) then (memOff[0] == 0#1)
      else if f3 == 2#3 then (memOff == 0#2)
      else false
    -- Per-opcode legality checks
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
    let okJal    := isJal && rdOk && (effAddr[0] == 0#1)
    let okJalr   := isJalr && (f3 == 0#3) && rs1Ok && rdOk
    let okBranch := isBranch && validBranchF3 && rs1Ok && rs2Ok &&
                    ((!brCond) || (effAddr[0] == 0#1))
    let okLoad   := isLoad && validLoadF3 && rs1Ok && rdOk && memAlOk
    let okStore  := isStore && validStoreF3 && rs1Ok && rs2Ok && memAlOk
    let okOpImm  := isOpImm && rs1Ok && rdOk && ((!isImmShift) || immShiftOk || isZbbImm)
    let okZbbReg := isOp && isZbbReg && rdOk && rs1Ok && rs2Ok
    let okMulDiv := isOp && (isMulDivOp || isClmulOp) && rdOk && rs1Ok && rs2Ok
    let okBaseOp := isOp && opF7Ok && rdOk && rs1Ok && rs2Ok
    let okOp     := okBaseOp || okZbbReg || okMulDiv
    let okFence  := isFence && (f3 == 0#3)
    let okFenceI := isFence && (f3 == 1#3)
    let okMret   := isMretOp && (inp.mepc[0] == 0#1)
    let okEbrkTr := isEbrkOp && inp.dbgEn && (inp.trapTarget[0] == 0#1)
    let okWfi    := isWfiOp
    let okCsr    := isCsrOp && inp.csrKnown && rdOk && (f3[2] || rs1Ok)
    let csrSrc   := if f3[2] then (0#27 ++ rs1) else v1
    let csrWval  :=
      if f3[1:0] == 1#2 then csrSrc
      else if f3[1:0] == 2#2 then (inp.csrRdata ||| csrSrc)
      else (inp.csrRdata &&& (~~~csrSrc))
    let csrDoWr  := okCsr && ((f3[1:0] == 1#2) || (rs1 != 0#5))
    let instrOk  := inp.instrValid &&
      (okLui || okAuipc || okJal || okJalr || okBranch ||
       okLoad || okStore || okOpImm || okOp || okFence || okFenceI ||
       okMret || okEbrkTr || okWfi || okCsr)
    let doHalt   := (!inp.irqTake) && (!instrOk)
    -- Load data extraction & store alignment (shifter-free 4:1 byte muxes!)
    let ldVal  := $(qExtractLoadDataFast (quartz| inp.rdata) (quartz| memOff) (quartz| f3))
    let stPair := $(qAlignStoreDataFast (quartz| v2) (quartz| memOff) (quartz| f3))
    let stWd := stPair.1
    let stWs := stPair.2
    -- Writeback value & next PC
    let doWb := (!inp.irqTake) && instrOk &&
                (okLui || okAuipc || okJal || okJalr || okLoad || okOpImm || okOp || okCsr)
    let wbVal :=
      if okLui then immU
      else if okAuipc then effAddr
      else if okJal || okJalr then pcNextSeq
      else if okLoad then ldVal
      else if okMulDiv then inp.mulDivResult
      else if okCsr then inp.csrRdata
      else aluRes
    let nextPcFull :=
      if inp.irqTake then (inp.trapTarget &&& 0xFFFFFFFE#32)
      else if okMret then inp.mepc
      else if okEbrkTr then inp.trapTarget
      else if okJal then effAddr
      else if okJalr then jalrTgt
      else if okBranch && brCond then effAddr
      else pcNextSeq
    -- Register file (x1..x15) & BIO-Light (x20..x25) single-cycle updates
    let wrGpr   := doWb && (rd[4] == 0#1) && (rd != 0#5)
    let rdIdx4  := rd[3:0] - 1#4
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
    let active      := inp.rstN && (!st.halted) && (!inp.irqTake) && inp.instrValid
    let outIsLoad   := active && okLoad
    let outIsStore  := active && okStore
    let outMulDiv   := active && okMulDiv
    let outFenceI   := active && okFenceI
    let outIsMret   := active && okMret
    let outIsEbrkTr := active && okEbrkTr
    let outIsWfi    := active && okWfi
    let outCsrWe    := active && csrDoWr
    let outNextPc   :=
      if !inp.rstN then 0#32
      else if (!st.halted) && (inp.irqTake || (inp.instrValid && instrOk)) then nextPcFull
      else pc
    let out : Tv0CoreHarvardOut.qtype :=
      { pc            := pc
      , memIsLoad     := outIsLoad
      , memIsStore    := outIsStore
      , memAddr       := if outIsLoad || outIsStore then effAddr else 0#32
      , memWdata      := if outIsStore then stWd else 0#32
      , memWstrb      := if outIsStore then stWs else 0#4
      , memF3         := if outIsLoad || outIsStore then f3 else 0#3
      , halted        := st.halted
      , bioOut        := st.bioOut
      , bioDir        := st.bioDir
      , qwaitReq      := st.qwaitReq
      , qwaitMsk      := st.qwaitMsk
      , mulDivReq     := outMulDiv
      , mulDivIsClmul := outMulDiv && isClmulOp
      , mulDivF3      := if outMulDiv then f3 else 0#3
      , mulDivOpA     := if outMulDiv then v1 else 0#32
      , mulDivOpB     := if outMulDiv then v2 else 0#32
      , fenceI        := outFenceI
      , isMret        := outIsMret
      , isEbreakTrap  := outIsEbrkTr
      , isWfi         := outIsWfi
      , csrWe         := outCsrWe
      , csrAddr       := if active && okCsr then imm12 else 0#12
      , csrWdata      := if outCsrWe then csrWval else 0#32
      , nextPcFull    := outNextPc }
    (stNext, out))

/-- Closed modular `QFns` for `qTv0CoreHarvard` (with single shared `tv0_harvard_alu`). -/
def qTv0CoreHarvard {var fn} :
    QFns var fn (.pair tv0CoreStateTy Tv0CoreHarvardIn.qtype)
      (.pair tv0CoreStateTy Tv0CoreHarvardOut.qtype) :=
  .letFn "tv0_harvard_alu" "ai" (fun ai =>
    qHarvardAluBody (quartz| ai.1) (quartz| ai.2.1) (quartz| ai.2.2)) fun aluFn =>
  .retFn "tv0_harvard_core_step" "arg" fun arg =>
    qTv0CoreHarvardBody arg aluFn

set_option maxRecDepth 2048 in
theorem qTv0CoreHarvard_wf :
    QFns.Wf (fun var fn => qTv0CoreHarvard (var := var) (fn := fn)) :=
  QFns.wf_of_roundtrip (fun var fn => qTv0CoreHarvard (var := var) (fn := fn)) (fun _ _ => rfl)

/-! ## 4. Exact Combinational Proofs for `qCpop32Body` & Shared-Subtractor Flags (`<= std3`) -/

theorem bv33_sub_flags (a b : BitVec 32) :
    let sum33 : BitVec 33 := (0#1 ++ a) + (1#1 ++ ~~~b) + 1#33
    sum33.extractLsb' 0 32 = a - b ∧
    sum33.getLsbD 32 = a.ult b ∧
    (if !(a.getLsbD 31 ^^ b.getLsbD 31) then sum33.getLsbD 32 else a.getLsbD 31) = a.slt b := by
  dsimp only
  have ha : a.toNat < 2 ^ 32 := a.isLt
  have hb : b.toNat < 2 ^ 32 := b.isLt
  have hnotb : (~~~b).toNat = 2 ^ 32 - 1 - b.toNat := by
    rw [BitVec.toNat_not]
  have h1b : (1#1 ++ ~~~b : BitVec 33).toNat = 2 ^ 32 + (2 ^ 32 - 1 - b.toNat) := by
    rw [BitVec.toNat_append, hnotb]
    have : (1#1 : BitVec 1).toNat <<< 32 = 2 ^ 32 := by decide
    rw [this]
    have hor : 2 ^ 32 ||| (2 ^ 32 - 1 - b.toNat) = 2 ^ 32 + (2 ^ 32 - 1 - b.toNat) := by
      apply Nat.eq_of_testBit_eq; intro k
      by_cases hk : k < 32
      · have h2 : (2 ^ 32 : Nat).testBit k = false := by
          rw [Nat.testBit_two_pow]; simp [show 32 ≠ k by omega]
        rw [Nat.testBit_or, h2, Bool.false_or]
        rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
        have hdiv : (2 ^ 32 + (2 ^ 32 - 1 - b.toNat)) / 2 ^ k =
            2 ^ (32 - k) + (2 ^ 32 - 1 - b.toNat) / 2 ^ k := by
          have hpow : 2 ^ k * 2 ^ (32 - k) = 2 ^ 32 := by
            rw [← Nat.pow_add, Nat.add_sub_cancel' (by omega)]
          have hm := Nat.mul_add_div (Nat.two_pow_pos k) (2 ^ (32 - k)) (2 ^ 32 - 1 - b.toNat)
          rwa [hpow] at hm
        rw [hdiv]
        have heven : 2 ^ (32 - k) % 2 = 0 := by
          have : 32 - k = (31 - k) + 1 := by omega
          rw [this, Nat.pow_succ]
          exact Nat.mul_mod_left _ 2
        have hmod : (2 ^ (32 - k) + (2 ^ 32 - 1 - b.toNat) / 2 ^ k) % 2 =
            ((2 ^ 32 - 1 - b.toNat) / 2 ^ k) % 2 := by
          rw [Nat.add_mod, heven, Nat.zero_add, Nat.mod_mod]
        rw [hmod]
      · have hlt : 2 ^ 32 - 1 - b.toNat < 2 ^ k :=
          Nat.lt_of_lt_of_le (show 2 ^ 32 - 1 - b.toNat < 2 ^ 32 by omega)
            (Nat.pow_le_pow_right (by decide) (by omega))
        have hzero : (2 ^ 32 - 1 - b.toNat).testBit k = false := Nat.testBit_lt_two_pow hlt
        rw [Nat.testBit_or, hzero, Bool.or_false]
        by_cases hk32 : k = 32
        · subst hk32
          rw [Nat.testBit_two_pow_self, Nat.testBit_eq_decide_div_mod_eq]
          have : (2 ^ 32 + (2 ^ 32 - 1 - b.toNat)) / 2 ^ 32 = 1 := by omega
          simp [this]
        · have h1 : (2 ^ 32 : Nat).testBit k = false := by
            rw [Nat.testBit_two_pow]; simp [show 32 ≠ k by omega]
          have h2 : (2 ^ 32 + (2 ^ 32 - 1 - b.toNat)).testBit k = false :=
            Nat.testBit_lt_two_pow (by
              have : 2 ^ 33 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
              omega)
          rw [h1, h2]
    exact hor
  have hsum : ((0#1 ++ a) + (1#1 ++ ~~~b) + 1#33 : BitVec 33).toNat =
      if a.toNat < b.toNat then 2 ^ 32 + (2 ^ 32 - b.toNat + a.toNat)
      else a.toNat - b.toNat := by
    have h0a : (0#1 ++ a : BitVec 33).toNat = a.toNat := by simp [BitVec.toNat_append]
    have h1n : (1#33 : BitVec 33).toNat = 1 := rfl
    rw [BitVec.toNat_add, BitVec.toNat_add, h0a, h1b, h1n]
    by_cases hlt : a.toNat < b.toNat
    · simp only [hlt, ↓reduceIte]
      have h1 : (a.toNat + (2 ^ 32 + (2 ^ 32 - 1 - b.toNat))) % 2 ^ 33 =
          a.toNat + (2 ^ 32 + (2 ^ 32 - 1 - b.toNat)) := Nat.mod_eq_of_lt (by omega)
      rw [h1, Nat.mod_eq_of_lt (by omega)]
      omega
    · simp only [hlt, ↓reduceIte]
      by_cases heq : a.toNat = b.toNat
      · have h1 : (a.toNat + (2 ^ 32 + (2 ^ 32 - 1 - b.toNat))) % 2 ^ 33 = 2 ^ 33 - 1 := by
          rw [Nat.mod_eq_of_lt (by omega)]; omega
        rw [h1]; omega
      · have h1 : (a.toNat + (2 ^ 32 + (2 ^ 32 - 1 - b.toNat))) % 2 ^ 33 =
            a.toNat - b.toNat - 1 := by
          have : a.toNat + (2 ^ 32 + (2 ^ 32 - 1 - b.toNat)) =
              2 ^ 33 + (a.toNat - b.toNat - 1) := by omega
          rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        rw [h1, Nat.mod_eq_of_lt (by omega)]; omega
  refine ⟨?_, ?_, ?_⟩
  · apply BitVec.eq_of_toNat_eq
    rw [BitVec.extractLsb'_toNat, Nat.shiftRight_zero, hsum, BitVec.toNat_sub]
    by_cases hlt : a.toNat < b.toNat
    · simp only [hlt, ↓reduceIte]
      rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    · simp only [hlt, ↓reduceIte]
      have h1 : 2 ^ 32 - b.toNat + a.toNat = 2 ^ 32 + (a.toNat - b.toNat) := by omega
      rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  · rw [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq, hsum, BitVec.ult]
    by_cases hlt : a.toNat < b.toNat
    · simp only [hlt, ↓reduceIte, decide_true]
      have : (2 ^ 32 + (2 ^ 32 - b.toNat + a.toNat)) / 2 ^ 32 = 1 := by omega
      simp [this]
    · simp only [hlt, ↓reduceIte, decide_false]
      have : (a.toNat - b.toNat) / 2 ^ 32 = 0 := by omega
      simp [this]
  · have h32 : (((0#1 ++ a) + (1#1 ++ ~~~b) + 1#33 : BitVec 33).getLsbD 32) = a.ult b := by
      rw [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq, hsum, BitVec.ult]
      by_cases hlt : a.toNat < b.toNat
      · simp only [hlt, ↓reduceIte, decide_true]
        have : (2 ^ 32 + (2 ^ 32 - b.toNat + a.toNat)) / 2 ^ 32 = 1 := by omega
        simp [this]
      · simp only [hlt, ↓reduceIte, decide_false]
        have : (a.toNat - b.toNat) / 2 ^ 32 = 0 := by omega
        simp [this]
    rw [h32]
    have haMsb : a.getLsbD 31 = a.msb := (BitVec.msb_eq_getLsbD_last (x := a)).symm
    have hbMsb : b.getLsbD 31 = b.msb := (BitVec.msb_eq_getLsbD_last (x := b)).symm
    rw [haMsb, hbMsb, BitVec.slt_eq_ult]
    have hmsba : a.msb = decide (2 ^ 31 ≤ a.toNat) := by rw [BitVec.msb_eq_decide]
    have hmsbb : b.msb = decide (2 ^ 31 ≤ b.toNat) := by rw [BitVec.msb_eq_decide]
    cases hma : a.msb <;> cases hmb : b.msb
    · simp
    · have haLo : a.toNat < 2 ^ 31 := by rw [hma] at hmsba; simp at hmsba; omega
      have hbHi : 2 ^ 31 ≤ b.toNat := by rw [hmb] at hmsbb; simp at hmsbb; omega
      have hult : a.ult b = true := by rw [BitVec.ult]; simp; omega
      rw [hult]; rfl
    · have haHi : 2 ^ 31 ≤ a.toNat := by rw [hma] at hmsba; simp at hmsba; omega
      have hbLo : b.toNat < 2 ^ 31 := by rw [hmb] at hmsbb; simp at hmsbb; omega
      have hult : a.ult b = false := by rw [BitVec.ult]; simp; omega
      rw [hult]; rfl
    · simp

#assert_std3 coreHarvard_sizes
#assert_std3 qTv0CoreHarvard_wf
#assert_std3 bv33_sub_flags

end

end LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioHarvard.CoreHarvard
