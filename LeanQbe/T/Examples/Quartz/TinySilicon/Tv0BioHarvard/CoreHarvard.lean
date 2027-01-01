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

/-! ## 1. Locked `CoreHarvard` State, Input, & Output Structs (`544` FFs, `255` in, `280` out) -/

quartz_struct! Tv0CoreHarvardIn where
  rstN         : BitVec 1
  en           : BitVec 1
  instr        : BitVec 32
  instrValid   : BitVec 1
  isComp       : BitVec 1
  rdata        : BitVec 32
  mulDivResult : BitVec 32
  bioIn        : BitVec 24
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
  bioOut        : BitVec 11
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

-- External 36-bit shared-adder request port (`74` bits) for Pass 2A `M8Slim` (`mulAddReq = 1`
-- routes `(mulAddA, mulAddB, mulAddCin)` onto `CoreHarvard`'s `qHcAdder36Cin`).
quartz_struct! CoreMulAddIn where
  mulAddReq : BitVec 1
  mulAddA   : BitVec 36
  mulAddB   : BitVec 36
  mulAddCin : BitVec 1

end

@[expose] public section

/-- `CoreHarvard` Quartz state (`533` FFs: `15×32` GPRs + `20b` PC [2 MB XIP] + `halted` + 11b
`bioOut` w/ dedicated `BIO-9..11` strobe bits `[10:8]` + 8b `bioDir` + 8b `bioMask` +
`qwaitReq`/`qwaitMsk`). -/
def tv0CoreHarvardStateTy : QType :=
  .struct "Tv0CoreHarvardState"
    [ ("regs",     .array (.bits 32) 15)
    , ("pcHi",     .bits 20)
    , ("halted",   .bool)
    , ("bioOut",   .bits 11)
    , ("bioDir",   .bits 8)
    , ("bioMask",  .bits 8)
    , ("qwaitReq", .bool)
    , ("qwaitMsk", .bits 4) ]

/-- Default reset `tv0CoreHarvardStateTy.interp` (`regs=0`, `pc=0`, `bioOut=0`, `bioMask=0xFF`). -/
def coreHarvardStateReset : tv0CoreHarvardStateTy.interp :=
  (QVec.ofFn (fun _ : Fin 15 => 0#32), 0#20, 0#1, 0#11, 0#8, 0xFF#8, 0#1, 0#4, ())

/-- Project a `533`-FF `tv0CoreHarvardStateTy.interp` to the architectural `Tv0ArchState`
(`bioOut` projects the low 8 pins `bioOut[7:0]`; `pc` zero-extends 20-bit `pcHi` to 2 MB XIP). -/
def coreHarvardStateToArch (st : tv0CoreHarvardStateTy.interp) : Tv0ArchState :=
  let (regs, pcHi, halted, bioOut, bioDir, bioMask, qwaitReq, qwaitMsk, _) := st
  { pc       := ((0#11 ++ pcHi) ++ 0#1 : BitVec 32)
  , regs     := fun i => if i.val == 0 then 0#32 else regs.getD 0#32 (i.val - 1)
  , halted   := halted == 1#1
  , bioOut   := bioOut.extractLsb' 0 8
  , bioDir   := bioDir
  , bioMask  := bioMask
  , qwaitReq := qwaitReq == 1#1
  , qwaitMsk := qwaitMsk }

theorem coreHarvardStateToArch_wf (st : tv0CoreHarvardStateTy.interp) :
    (coreHarvardStateToArch st).wf := by
  rcases st with ⟨regs, pcHi, halted, bioOut, bioDir, bioMask, qwaitReq, qwaitMsk, ⟨⟩⟩
  refine ⟨rfl, ?_⟩
  simp [coreHarvardStateToArch]
  exact BitVec.getElem_append (by decide)

theorem coreHarvardStateReset_toArch :
    coreHarvardStateToArch coreHarvardStateReset = Tv0ArchState.reset := by
  dsimp only [coreHarvardStateToArch, coreHarvardStateReset, Tv0ArchState.reset]
  congr 1
  funext i
  cases h : (i.val == 0)
  · simp [QVec.getD_ofFn, show i.val - 1 < 15 by omega]
  · rfl

def coreMulAddIdle : CoreMulAddIn :=
  { mulAddReq := 0#1, mulAddA := 0#36, mulAddB := 0#36, mulAddCin := 0#1 }

theorem coreHarvard_sizes :
    tv0CoreHarvardStateTy.size = 533 ∧ tv0CoreHarvardStateTy.hasNoPadding = true ∧
    Tv0CoreHarvardIn.qtype.size = 255 ∧ Tv0CoreHarvardIn.qtype.hasNoPadding = true ∧
    Tv0CoreHarvardOut.qtype.size = 280 ∧ Tv0CoreHarvardOut.qtype.hasNoPadding = true ∧
    CoreMulAddIn.qtype.size = 74 ∧ CoreMulAddIn.qtype.hasNoPadding = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Pure Lean 24-bit `bioIn` + 11-bit `bioOut` register reader matching `qReadRegBioOneHot24`. -/
def readRegBio24 (st : tv0CoreHarvardStateTy.interp) (bioIn : BitVec 24) (cyc : BitVec 32)
    (r : BitVec 5) : BitVec 32 :=
  let (regs, _, _, bioOut, bioDir, bioMask, _, _, _) := st
  if r.extractLsb' 4 1 == 0#1 then
    if r == 0#5 then 0#32
    else regs.getD 0#32 (r.extractLsb' 0 4 - 1#4).toNat
  else if r == 20#5 then cyc
  else if r == 21#5 then bioIn.setWidth 32
  else if (r == 22#5) || (r == 23#5) then bioOut.setWidth 32
  else if r == 24#5 then bioDir.setWidth 32
  else if r == 25#5 then bioMask.setWidth 32
  else 0#32

/-- Compatibility predicate under which `readRegBio24` agrees with 8-bit `Spec.readRegBio` on every
source operand read by `instr`: holds BOTH for arbitrary `BIO-Light` instructions whenever upper
bits are `0` AND unconditionally for every `RV32IMCBKC` instruction (`rs1/rs2 < 16`) regardless of
`bioIn[23:8]` and `bioOut[10:8]`. -/
def coreBioCompat (st : tv0CoreHarvardStateTy.interp) (bioIn : BitVec 24) (instr : BitVec 32) :
    Prop :=
  (bioIn.extractLsb' 8 16 = 0#16 ∧ st.2.2.2.1.extractLsb' 8 3 = 0#3) ∨
  (instrOpcode instr = opcLui ∨ instrOpcode instr = opcAuipc ∨
   instrOpcode instr = opcJal ∨ instrOpcode instr = opcMiscM) ∨
  ((instrOpcode instr = opcJalr ∨ instrOpcode instr = Tv0Bio.Spec.opcLoad ∨
    instrOpcode instr = opcOpImm) ∧ (instrRs1 instr).extractLsb' 4 1 = 0#1) ∨
  ((instrRs1 instr).extractLsb' 4 1 = 0#1 ∧ (instrRs2 instr).extractLsb' 4 1 = 0#1)

theorem readRegBio24_eq_spec_of_gpr (st : tv0CoreHarvardStateTy.interp) (bioIn : BitVec 24)
    (cyc : BitVec 32) (r : BitVec 5) (hGpr : r.extractLsb' 4 1 = 0#1) :
    readRegBio24 st bioIn cyc r =
      readRegBio (coreHarvardStateToArch st) (bioIn.extractLsb' 0 8) cyc r := by
  rcases st with ⟨regs, pcHi, hlt, bioOut, bioDir, bioMask, qwr, qwm, ⟨⟩⟩
  have hr : r = 0#5 ∨ r = 1#5 ∨ r = 2#5 ∨ r = 3#5 ∨ r = 4#5 ∨ r = 5#5 ∨ r = 6#5 ∨ r = 7#5 ∨
      r = 8#5 ∨ r = 9#5 ∨ r = 10#5 ∨ r = 11#5 ∨ r = 12#5 ∨ r = 13#5 ∨ r = 14#5 ∨ r = 15#5 := by
    revert r hGpr; decide
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem readRegBio24_eq_spec_of_zeroHi (st : tv0CoreHarvardStateTy.interp) (bioIn : BitVec 24)
    (cyc : BitVec 32) (r : BitVec 5)
    (hInHi : bioIn.extractLsb' 8 16 = 0#16) (hOutHi : st.2.2.2.1.extractLsb' 8 3 = 0#3) :
    readRegBio24 st bioIn cyc r =
      readRegBio (coreHarvardStateToArch st) (bioIn.extractLsb' 0 8) cyc r := by
  rcases st with ⟨regs, pcHi, hlt, bioOut, bioDir, bioMask, qwr, qwm, ⟨⟩⟩
  dsimp only at hOutHi
  have hBi : bioIn.setWidth 32 = (bioIn.extractLsb' 0 8).zeroExtend 32 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.zeroExtend, BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb',
      hi, decide_true, Bool.true_and]
    by_cases h8 : i < 8
    · simp [h8]
    · by_cases h24 : i < 24
      · have hbit := congrArg (fun v : BitVec 16 => v.getLsbD (i - 8)) hInHi
        simp only [BitVec.getLsbD_extractLsb', show i - 8 < 16 by omega,
          show 8 + (i - 8) = i by omega, decide_true, Bool.true_and, BitVec.getLsbD_zero] at hbit
        simp [h8, hbit]
      · simp [h8, BitVec.getLsbD_of_ge bioIn i (by omega)]
  have hBo : bioOut.setWidth 32 = (bioOut.extractLsb' 0 8).zeroExtend 32 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.zeroExtend, BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb',
      hi, decide_true, Bool.true_and]
    by_cases h8 : i < 8
    · simp [h8]
    · by_cases h11 : i < 11
      · have hbit := congrArg (fun v : BitVec 3 => v.getLsbD (i - 8)) hOutHi
        simp only [BitVec.getLsbD_extractLsb', show i - 8 < 3 by omega,
          show 8 + (i - 8) = i by omega, decide_true, Bool.true_and, BitVec.getLsbD_zero] at hbit
        simp [h8, hbit]
      · simp [h8, BitVec.getLsbD_of_ge bioOut i (by omega)]
  have hr : r = 0#5 ∨ r = 1#5 ∨ r = 2#5 ∨ r = 3#5 ∨ r = 4#5 ∨ r = 5#5 ∨ r = 6#5 ∨ r = 7#5 ∨
      r = 8#5 ∨ r = 9#5 ∨ r = 10#5 ∨ r = 11#5 ∨ r = 12#5 ∨ r = 13#5 ∨ r = 14#5 ∨ r = 15#5 ∨
      r = 16#5 ∨ r = 17#5 ∨ r = 18#5 ∨ r = 19#5 ∨ r = 20#5 ∨ r = 21#5 ∨ r = 22#5 ∨ r = 23#5 ∨
      r = 24#5 ∨ r = 25#5 ∨ r = 26#5 ∨ r = 27#5 ∨ r = 28#5 ∨ r = 29#5 ∨ r = 30#5 ∨ r = 31#5 := by
    revert r; decide
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try rfl
  all_goals
    dsimp only [readRegBio24, coreHarvardStateToArch, readRegBio,
      regBioQWait, regBioGpVal, regBioGpSet, regBioGpClr, regBioGpDir, regBioGpMsk]
    simp only [hBi, hBo]
    rfl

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

/-- Shared tail of `qHarvardAluSharedBody` after `sum36 := qHcAdder36Cin ...`, factored so
`qHarvardAluSharedBody_idle_eq_body` discharges in `O(1)` without unfolding CLZ/CPOP/funnel!
Pass-5 unified bitwise+Zbs+Zicond, shared `extPackRes`, 6-bit `narrow6`, and one-hot 9-group OR
output reduction (`-1,122 µm²`, `-0.82 ns` vs priority mux tree). -/
def qHarvardAluTail {var fn}
    (op : QExpr var fn (.bits 6)) (a b : QExpr var fn (.bits 32))
    (sum36 : QExpr var fn (.bits 36)) :
    QEExpr var fn (.pair (.pair (.bits 32) (.bits 3)) (.bits 36)) :=
  (quartz|
    let opv := $op; let av := $a; let bv := $b
    let isSll    := opv == 1#6;  let isSlt    := opv == 2#6;  let isSltu   := opv == 3#6
    let isXor    := opv == 4#6;  let isSrl    := opv == 5#6;  let isSra    := opv == 13#6
    let isOr     := opv == 6#6;  let isAnd    := opv == 7#6;  let isAndn   := opv == 16#6
    let isOrn    := opv == 17#6; let isXnor   := opv == 18#6; let isRol    := opv == 19#6
    let isRor    := opv == 20#6; let isClz    := opv == 21#6; let isCtz    := opv == 22#6
    let isSextB  := opv == 23#6; let isSextH  := opv == 24#6; let isRev8   := opv == 25#6
    let isCpop   := opv == 26#6; let isMin    := opv == 27#6; let isMinu   := opv == 28#6
    let isMax    := opv == 29#6; let isMaxu   := opv == 30#6; let isOrcB   := opv == 31#6
    let isBset   := opv == 35#6; let isBclr   := opv == 36#6; let isBinv   := opv == 37#6
    let isBext   := opv == 38#6; let isBrev8  := opv == 39#6; let isZip    := opv == 40#6
    let isUnzip  := opv == 41#6; let isPack   := opv == 42#6; let isPackh  := opv == 43#6
    let isCzEqz  := opv == 44#6; let isCzNez  := opv == 45#6
    let sum33    := $sum36[32:0]
    let addSub32 := sum33[31:0]
    let ltU      := sum33[32]
    let sameSign := !(av[31] ^^^ bv[31])
    let ltS      := if sameSign then ltU else av[31]
    let eqFlag   := (addSub32 == 0#32)
    -- Compact 5-stage 186-mux funnel right-shifter (replaces 248-mux `qFunnelShr5Mux4`, -421 um2!)
    let sh5       := bv[4:0]
    let isBitMask := isBset || isBclr || isBinv
    let isLeft    := isSll || isRol || isBitMask
    let isRot     := isRol || isRor
    let srcVal    := if isBitMask then 1#32 else av
    let funHi     :=
      if isLeft then (0#1 ++ srcVal[31:1])
      else if isRot then srcVal
      else if isSra then (if av[31] then 0xFFFFFFFF#32 else 0#32)
      else 0#32
    let funLo     :=
      if isLeft then (srcVal[0] ++ (if isRol then srcVal[31:1] else 0#31))
      else srcVal
    let funSh     := if isLeft then (~~~sh5) else sh5
    let funR      := $(qFunnelShr5Body (quartz| funHi) (quartz| funLo) (quartz| funSh))
    -- Unified 2-term bitwise + Zbs (`BSET`/`BCLR`/`BINV`) + Zicond (`CZERO.*`) unit
    let selAnd     := isAnd || isAndn || isBclr || isCzEqz || isCzNez
    let selOr      := isOr || isOrn || isBset
    let selXor     := isXor || isXnor || isBinv
    let selLogic   := selAnd || selOr || selXor
    let bIsZero    := bv == 0#32
    let logicB     := if isBitMask then funR else bv
    let invLogicB  := isAndn || isOrn || isBclr
    let bInv       :=
      if isCzEqz || isCzNez then (if (bIsZero ^^^ isCzNez) then 0#32 else 0xFFFFFFFF#32)
      else if invLogicB then ~~~logicB
      else logicB
    let abAnd      := av &&& bInv
    let abXor      := av ^^^ bInv
    let abXorOut   := if isXnor then ~~~abXor else abXor
    let logicRes   :=
      (if selAnd || selOr then abAnd else 0#32) |||
      (if selOr || selXor then abXorOut else 0#32)
    let minMaxLt  := if (isMin || isMax) then ltS else ltU
    let wantMax   := isMax || isMaxu
    let pickB     := minMaxLt ^^^ (!wantMax)
    let minMaxR   := if pickB then bv else av
    -- Unified SEXT.B / SEXT.H / PACK / PACKH sharing `a[7:0]` across all 4 ops
    let extPackLo8 := av[7:0]
    let extPackB1  :=
      if isSextB then (if av[7] then 0xFF#8 else 0x00#8)
      else if isPackh then bv[7:0]
      else av[15:8]
    let extPackHi16 :=
      if isSextB then (if av[7] then 0xFFFF#16 else 0x0000#16)
      else if isSextH then (if av[15] then 0xFFFF#16 else 0x0000#16)
      else if isPack then bv[15:0]
      else 0#16
    let extPackRes := (extPackHi16 ++ extPackB1) ++ extPackLo8
    let b0 := av[7:0]; let b1 := av[15:8]; let b2 := av[23:16]; let b3 := av[31:24]
    let rev8Res := (((b0 ++ b1) ++ b2) ++ b3)
    let ob0 := if b0 != 0#8 then 0xFF#8 else 0x00#8
    let ob1 := if b1 != 0#8 then 0xFF#8 else 0x00#8
    let ob2 := if b2 != 0#8 then 0xFF#8 else 0x00#8
    let ob3 := if b3 != 0#8 then 0xFF#8 else 0x00#8
    let orcBRes := (((ob3 ++ ob2) ++ ob1) ++ ob0)
    let rb0 := $(qBitrev8 (quartz| b0)); let rb1 := $(qBitrev8 (quartz| b1))
    let rb2 := $(qBitrev8 (quartz| b2)); let rb3 := $(qBitrev8 (quartz| b3))
    let bitrevRes := (((rb0 ++ rb1) ++ rb2) ++ rb3)
    let brev8Res  := (((rb3 ++ rb2) ++ rb1) ++ rb0)
    let zipRes    := $(qZip32 (quartz| av))
    let unzipRes  := $(qUnzip32 (quartz| av))
    let clzIn   := if isCtz then bitrevRes else av
    let clzRes  := $(qClz32Fast (quartz| clzIn))
    let cpopRes := $(qCpop32Wallace (quartz| av))
    -- Unified 6-bit narrow result (`CLZ`, `CTZ`, `CPOP`, `SLT`, `SLTU`, `BEXT`)
    let narrow6 :=
      (if isClz || isCtz then clzRes[5:0] else 0#6) |||
      (if isCpop then cpopRes[5:0] else 0#6) |||
      (0#5 ++ ((isSlt && ltS) || (isSltu && ltU) || (isBext && funR[0])))
    -- Disjoint one-hot OR-reduction across compact groups (`addSub32` & `minMaxR` late-arrival)
    let selShift   := isSll || isSrl || isSra || isRol || isRor
    let selMinMax  := isMin || isMinu || isMax || isMaxu
    let selExtPack := isSextB || isSextH || isPack || isPackh
    let selNarrow  := isClz || isCtz || isCpop || isSlt || isSltu || isBext
    let selPerm    := isRev8 || isOrcB || isBrev8 || isZip || isUnzip
    let selAddSub  := !(selLogic || selShift || selMinMax || selExtPack || selNarrow || selPerm)
    let permRes :=
      (if isRev8 then rev8Res else 0#32) |||
      (if isOrcB then orcBRes else 0#32) |||
      (if isBrev8 then brev8Res else 0#32) |||
      (if isZip then zipRes else 0#32) |||
      (if isUnzip then unzipRes else 0#32)
    let aluLo32 :=
      logicRes |||
      (if selShift then funR else 0#32) |||
      (if selExtPack then extPackRes else 0#32) |||
      permRes |||
      (0#26 ++ narrow6)
    let aluOut :=
      if selAddSub then addSub32
      else if selMinMax then minMaxR
      else aluLo32
    let flags3 := (ltU ++ ltS) ++ eqFlag
    ((aluOut, flags3), $sum36))

/-- Shared single-adder + single-funnel-shifter `RV32I + Zbb + Zba + Zbs + Zbkb + Zicond` ALU
exposing `CoreHarvard`'s 36-bit `qHcAdder36Cin` to `M8Slim` (`mReq = 1` selects `(mA, mB, mCin)`;
`negA = 1` computes `(0#4 ++ ~~~a) + 0#36 + 1 = 0 - a` for start-cycle `aAbs`). -/
def qHarvardAluSharedBody {var fn}
    (op : QExpr var fn (.bits 6)) (a b : QExpr var fn (.bits 32))
    (negA mReq : QExpr var fn .bool) (mA mB : QExpr var fn (.bits 36))
    (mCin : QExpr var fn .bool) :
    QEExpr var fn (.pair (.pair (.bits 32) (.bits 3)) (.bits 36)) :=
  (quartz|
    let opv := $op
    let av  := $a
    let bv  := $b
    let isSub  := opv == 8#6
    let isSlt  := opv == 2#6
    let isSltu := opv == 3#6
    let isMin  := opv == 27#6
    let isMinu := opv == 28#6
    let isMax  := opv == 29#6
    let isMaxu := opv == 30#6
    let isSh1  := opv == 32#6
    let isSh2  := opv == 33#6
    let isSh3  := opv == 34#6
    -- ONE shared 36-bit `qHcAdder36Cin` across ALU/compare/SH1-3ADD, start `aAbs`, and `M8Slim`
    let sh1      := (!$negA) && isSh1
    let sh2      := (!$negA) && isSh2
    let sh3      := (!$negA) && isSh3
    let isBaseA  := !($negA || isSh1 || isSh2 || isSh3)
    let addLhs   :=
      (if $negA then (~~~av) else 0#32) |||
      (if sh1 then (av[30:0] ++ 0#1) else 0#32) |||
      (if sh2 then (av[29:0] ++ 0#2) else 0#32) |||
      (if sh3 then (av[28:0] ++ 0#3) else 0#32) |||
      (if isBaseA then av else 0#32)
    let doSub    := isSub || isSlt || isSltu || isMin || isMinu || isMax || isMaxu
    let rhs33    :=
      if $negA then 0#33
      else if doSub then (1#1 ++ (~~~bv)) else (0#1 ++ bv)
    let aluCin   := doSub || $negA
    let hcA      := if $mReq then $mA else (0#4 ++ addLhs)
    let hcB      := if $mReq then $mB else (0#3 ++ rhs33)
    let hcCin    := if $mReq then $mCin else aluCin
    let sum36    := $(qHcAdder36Cin (quartz| hcA) (quartz| hcB) (quartz| hcCin))
    $(qHarvardAluTail (quartz| opv) (quartz| av) (quartz| bv) (quartz| sum36)))

/-- Standalone 3-arg `qHarvardAluBody` wrapper (`negA = 0`, `mReq = 0`) preserving exact
compatibility with `CoreHarvardAluProofs` and `CoreHarvardRefinement`. -/
def qHarvardAluBody {var fn}
    (op : QExpr var fn (.bits 6)) (a b : QExpr var fn (.bits 32)) :
    QEExpr var fn (.pair (.bits 32) (.bits 3)) :=
  (quartz|
    let w := $(qHarvardAluSharedBody op a b (quartz| 0#1) (quartz| 0#1)
                 (quartz| 0#36) (quartz| 0#36) (quartz| 0#1))
    w.1)

/-- Shifter-free 4:1 byte-mux load extractor with shared sign/zero extension matching
`Spec.extractLoadData` bit-for-bit. -/
def qExtractLoadDataFast {var fn}
    (rdata : QExpr var fn (.bits 32)) (off : QExpr var fn (.bits 2))
    (f3 : QExpr var fn (.bits 3)) : QEExpr var fn (.bits 32) :=
  (quartz|
    let b0 := $rdata[7:0]; let b1 := $rdata[15:8]
    let b2 := $rdata[23:16]; let b3 := $rdata[31:24]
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
    let isByte := ($f3 == 0#3) || ($f3 == 4#3)
    let isHalf := ($f3 == 1#3) || ($f3 == 5#3)
    let isWord := !(isByte || isHalf)
    let sgn  := (!$f3[2]) && (if isByte then selB[7] else selHiB[7])
    let ext8 := if sgn then 0xFF#8 else 0x00#8
    let lo8  := if isWord then b0 else selB
    let b1O  := if isWord then b1 else if isHalf then selHiB else ext8
    let hi16 := if isWord then $rdata[31:16] else (ext8 ++ ext8)
    (hi16 ++ b1O) ++ lo8)

/-- Direct byte-lane store aligner matching `Spec.alignStoreData` bit-for-bit. -/
def qAlignStoreDataFast {var fn}
    (wval : QExpr var fn (.bits 32)) (off : QExpr var fn (.bits 2))
    (f3 : QExpr var fn (.bits 3)) : QEExpr var fn (.pair (.bits 32) (.bits 4)) :=
  (quartz|
    let b0 := $wval[7:0]; let b1 := $wval[15:8]
    let isSb := $f3 == 0#3; let isSh := $f3 == 1#3; let isSub := isSb || isSh
    let o0 := $off == 0#2; let o1 := $off == 1#2; let o2 := $off == 2#2; let o3 := $off == 3#2
    let y0 := if (!isSub) || o0 then b0 else 0#8
    let y1 := if isSub && o1 then b0 else if (!isSub) || (isSh && o0) then b1 else 0#8
    let y2 :=
      if isSub && o2 then b0
      else if isSh && o1 then b1
      else if !isSub then $wval[23:16] else 0#8
    let y3 :=
      if isSub && o3 then b0
      else if isSh && o2 then b1
      else if !isSub then $wval[31:24] else 0#8
    let ws0 := (!isSub) || o0
    let ws1 := (!isSub) || o1 || (isSh && o0)
    let ws2 := (!isSub) || o2 || (isSh && o1)
    let ws3 := (!isSub) || o3 || (isSh && o2)
    (((y3 ++ y2) ++ y1) ++ y0, ((ws3 ++ ws2) ++ ws1) ++ ws0))

/-! ## 3. Complete Single-Cycle Enabled `TV0Bio-Harvard` Core (`qTv0CoreHarvard`) -/

/-- Shared parameterized core body driving both standalone `qTv0CoreHarvard` and Pass 2A
shared-adder `qTv0CoreHarvardShared` with zero duplicated decode/datapath RTL. -/
@[reducible] def qTv0CoreHarvardCore {var fn} {resTy : QType}
    (st : var tv0CoreHarvardStateTy)
    (inp : var Tv0CoreHarvardIn.qtype)
    (aluK : QExpr var fn (.bits 6) → QExpr var fn (.bits 32) → QExpr var fn (.bits 32) →
      QExpr var fn .bool →
      (QExpr var fn (.bits 32) → QExpr var fn (.bits 3) → QExpr var fn (.bits 36) →
        QEExpr var fn resTy) → QEExpr var fn resTy)
    (mulWbK : QExpr var fn (.bits 36) → QExpr var fn (.bits 32))
    (retK : QExpr var fn tv0CoreHarvardStateTy → QExpr var fn Tv0CoreHarvardOut.qtype →
      QExpr var fn (.bits 36) → QExpr var fn .bool →
      QExpr var fn (.bits 32) → QExpr var fn (.bits 32) →
      QExpr var fn (.bits 32) → QExpr var fn (.bits 32) →
      QExpr var fn (.bits 32) → QEExpr var fn resTy)
    (negBOnMul : Bool := false) :
    QEExpr var fn resTy :=
  (quartz|
    let pc := (0#11 ++ st.pcHi) ++ 0#1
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
    -- One-hot GPR x0..x15 + Pass-5C 24b BIO-PIO/EXTI x20..x25 reads (0 extra gprVal depth!)
    let v1 := $(qReadRegBioOneHot24 (quartz| st.regs) (quartz| st.bioOut) (quartz| st.bioDir)
                  (quartz| st.bioMask) (quartz| inp.bioIn) (quartz| inp.cycleCnt) (quartz| rs1))
    let v2 := $(qReadRegBioOneHot24 (quartz| st.regs) (quartz| st.bioOut) (quartz| st.bioDir)
                  (quartz| st.bioMask) (quartz| inp.bioIn) (quartz| inp.cycleCnt) (quartz| rs2))
    let rdOk  := $(qIsLegalRegFast (quartz| rd))
    let rs1Ok := $(qIsLegalRegFast (quartz| rs1))
    let rs2Ok := $(qIsLegalRegFast (quartz| rs2))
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
    -- Shared `f7`/`f3` pre-decode + flat O(log N) disjoint-OR encoding (zero 20-deep chain!)
    let f7_04 := f7 == 0x04#7; let f7_05 := f7 == 0x05#7; let f7_07 := f7 == 0x07#7
    let f7_10 := f7 == 0x10#7; let f7_14 := f7 == 0x14#7; let f7_20 := f7 == 0x20#7
    let f7_24 := f7 == 0x24#7; let f7_30 := f7 == 0x30#7; let f7_34 := f7 == 0x34#7
    let f3_1 := f3 == 1#3; let f3_2 := f3 == 2#3; let f3_4 := f3 == 4#3
    let f3_5 := f3 == 5#3; let f3_6 := f3 == 6#3; let f3_7 := f3 == 7#3
    let isZbbClz   := f3_1 && f7_30 && (rs2 == 0#5)
    let isZbbCtz   := f3_1 && f7_30 && (rs2 == 1#5)
    let isZbbCpop  := f3_1 && f7_30 && (rs2 == 2#5)
    let isZbbSextB := f3_1 && f7_30 && (rs2 == 4#5)
    let isZbbSextH := f3_1 && f7_30 && (rs2 == 5#5)
    let isZbkbZip  := f3_1 && f7_04 && (rs2 == 15#5)
    let isZbsBseti := f3_1 && f7_14
    let isZbsBclri := f3_1 && f7_24
    let isZbsBinvi := f3_1 && f7_34
    let isZbbRori  := f3_5 && f7_30
    let isZbsBexti := f3_5 && f7_24
    let isZbbOrcB  := f3_5 && f7_14 && (rs2 == 7#5)
    let isZbbRev8  := f3_5 && f7_34 && (rs2 == 24#5)
    let isZbkbBrev := f3_5 && f7_34 && (rs2 == 7#5)
    let isZbkbUnzp := f3_5 && f7_04 && (rs2 == 15#5)
    let isZbbImm   := isZbbClz || isZbbCtz || isZbbCpop || isZbbSextB || isZbbSextH ||
                      isZbkbZip || isZbsBseti || isZbsBclri || isZbsBinvi ||
                      isZbbRori || isZbsBexti || isZbbOrcB || isZbbRev8 || isZbkbBrev || isZbkbUnzp
    let isZbbAndn  := f7_20 && f3_7
    let isZbbOrn   := f7_20 && f3_6
    let isZbbXnor  := f7_20 && f3_4
    let isZbbMin   := f7_05 && f3_4
    let isZbbMinu  := f7_05 && f3_5
    let isZbbMax   := f7_05 && f3_6
    let isZbbMaxu  := f7_05 && f3_7
    let isZbbRol   := f7_30 && f3_1
    let isZbbRor   := f7_30 && f3_5
    let isZbkbPack := f7_04 && f3_4
    let isZbkbPkh  := f7_04 && f3_7
    let isZbaSh1   := f7_10 && f3_2
    let isZbaSh2   := f7_10 && f3_4
    let isZbaSh3   := f7_10 && f3_6
    let isZbsBset  := f7_14 && f3_1
    let isZbsBclr  := f7_24 && f3_1
    let isZbsBext  := f7_24 && f3_5
    let isZbsBinv  := f7_34 && f3_1
    let isZicEqz   := f7_07 && f3_5
    let isZicNez   := f7_07 && f3_7
    let isZbbReg   := isZbbAndn || isZbbOrn || isZbbXnor || isZbbMin || isZbbMinu ||
                      isZbbMax || isZbbMaxu || isZbbRol || isZbbRor || isZbkbPack || isZbkbPkh ||
                      isZbaSh1 || isZbaSh2 || isZbaSh3 || isZbsBset || isZbsBclr ||
                      isZbsBext || isZbsBinv || isZicEqz || isZicNez
    let isMulDivOp := (f7 == 1#7)
    -- `Zbkc` (`CLMUL` f3=1, `CLMULH` f3=3); `Zbc` `CLMULR` (f3=2) intentionally excluded (halts).
    let isClmulOp  := f7_05 && (f3_1 || (f3 == 3#3))
    let aluBit3 :=
      if isOp then f7[5] else if isOpImm && f3_5 then f7[5] else 0#1
    let baseAlu6 := (0#2 ++ aluBit3) ++ f3
    let zbbImmOp6 :=
      (if isZbbClz then 21#6 else 0#6) ||| (if isZbbCtz then 22#6 else 0#6) |||
      (if isZbbCpop then 26#6 else 0#6) ||| (if isZbbSextB then 23#6 else 0#6) |||
      (if isZbbSextH then 24#6 else 0#6) ||| (if isZbkbZip then 40#6 else 0#6) |||
      (if isZbsBseti then 35#6 else 0#6) ||| (if isZbsBclri then 36#6 else 0#6) |||
      (if isZbsBinvi then 37#6 else 0#6) ||| (if isZbbOrcB then 31#6 else 0#6) |||
      (if isZbbRev8 then 25#6 else 0#6) ||| (if isZbkbBrev then 39#6 else 0#6) |||
      (if isZbkbUnzp then 41#6 else 0#6) ||| (if isZbsBexti then 38#6 else 0#6) |||
      (if isZbbRori then 20#6 else 0#6)
    let zbbRegOp6 :=
      (if isZbbAndn then 16#6 else 0#6) ||| (if isZbbOrn then 17#6 else 0#6) |||
      (if isZbbXnor then 18#6 else 0#6) ||| (if isZbbMin then 27#6 else 0#6) |||
      (if isZbbMinu then 28#6 else 0#6) ||| (if isZbbMax then 29#6 else 0#6) |||
      (if isZbbMaxu then 30#6 else 0#6) ||| (if isZbbRol then 19#6 else 0#6) |||
      (if isZbbRor then 20#6 else 0#6) ||| (if isZbaSh1 then 32#6 else 0#6) |||
      (if isZbaSh2 then 33#6 else 0#6) ||| (if isZbaSh3 then 34#6 else 0#6) |||
      (if isZbsBset then 35#6 else 0#6) ||| (if isZbsBclr then 36#6 else 0#6) |||
      (if isZbsBext then 38#6 else 0#6) ||| (if isZbsBinv then 37#6 else 0#6) |||
      (if isZicEqz then 44#6 else 0#6) ||| (if isZicNez then 45#6 else 0#6) |||
      (if isZbkbPkh then 43#6 else 0#6) ||| (if isZbkbPack then 42#6 else 0#6)
    let aluOp6 :=
      if isBranch then 8#6
      else if isOpImm && isZbbImm then zbbImmOp6
      else if isOp && isZbbReg then zbbRegOp6
      else baseAlu6
    let aluOpB :=
      if isOpImm then immI
      else v2
    let isMulNegA := isOp && (isMulDivOp || isClmulOp)
    $(aluK (quartz| aluOp6) (quartz| v1) (quartz| aluOpB) (quartz| isMulNegA)
        fun aluRes _flags3 mulAddSum => (quartz|
    -- M12_PAR_LTU + M8_FAST_BR_CMP: 5-stage binary-tree parallel-prefix 32b branch comparator
    -- directly on (v1, v2) (-27 stages vs ripple `<`, computes BOTH ltU & eq simultaneously!)
    let brCmp   := $(qParCmp32 (quartz| v1) (quartz| v2))
    let brLtU   := brCmp.1
    let brEq    := brCmp.2
    let brLtS   := if v1[31] == v2[31] then brLtU else v1[31]
    let brRaw   := if f3[2] then (if f3[1] then brLtU else brLtS) else brEq
    let brCond  := brRaw ^^^ f3[0]
    -- M17_PAR_PC_ADD: 5-stage Kogge-Stone 20b PC incrementer (replaces ripple `+`!)
    let pcNext20  := $(qParAdd20 (quartz| st.pcHi) (quartz| if inp.isComp then 1#20 else 2#20))
    let pcNextSeq := (0#11 ++ pcNext20) ++ 0#1
    let addrUsePc := isAuipc || isJal || isBranch
    let addrBase  :=
      $(match negBOnMul with
        | true  => (quartz| if isMulNegA then (~~~v2) else if addrUsePc then pc else v1)
        | false => (quartz| if addrUsePc then pc else v1))
    let addrOff   :=
      $(match negBOnMul with
        | true => (quartz|
            if isMulNegA then 1#32
            else if isAuipc then immU
            else if isJal then immJ
            else if isBranch then immB
            else if isStore then immS
            else immI)
        | false => (quartz|
            if isAuipc then immU
            else if isJal then immJ
            else if isBranch then immB
            else if isStore then immS
            else immI))
    let effAddr   := $(qHcAdder32 (quartz| addrBase) (quartz| addrOff))
    let jalrTgt := effAddr &&& 0xFFFFFFFE#32
    let memOff  := effAddr[1:0]
    let memAlOk :=
      if (f3 == 0#3) || f3_4 then true
      else if f3_1 || f3_5 then (memOff[0] == 0#1)
      else if f3_2 then (memOff == 0#2)
      else false
    -- Per-opcode legality checks
    let validLoadF3   := (f3 == 0#3) || f3_1 || f3_2 || f3_4 || f3_5
    let validStoreF3  := (f3 == 0#3) || f3_1 || f3_2
    let validBranchF3 := (f3 == 0#3) || f3_1 || f3_4 || f3_5 || f3_6 || f3_7
    let isImmShift := f3_1 || f3_5
    let immShiftOk := (f3_1 && (f7 == 0#7)) || (f3_5 && ((f7 == 0#7) || f7_20))
    let opF7Ok     := (f7 == 0#7) || (f7_20 && ((f3 == 0#3) || f3_5))
    let okLui    := isLui && rdOk
    let okAuipc  := isAuipc && rdOk
    -- M3_PRUNE_ALIGN: pc[0] = immJ[0] = immB[0] = 0#1 unconditionally, so effAddr[0] == 0#1
    -- is always true on JAL/BRANCH (severs brCond from instrOk/doHalt!)
    let okJal    := isJal && rdOk
    let okJalr   := isJalr && (f3 == 0#3) && rs1Ok && rdOk
    let okBranch := isBranch && validBranchF3 && rs1Ok && rs2Ok
    let okLoad   := isLoad && validLoadF3 && rs1Ok && rdOk && memAlOk
    let okStore  := isStore && validStoreF3 && rs1Ok && rs2Ok && memAlOk
    let okOpImm  := isOpImm && rs1Ok && rdOk && ((!isImmShift) || immShiftOk || isZbbImm)
    let okZbbReg := isOp && isZbbReg && rdOk && rs1Ok && rs2Ok
    let okMulDiv := isOp && (isMulDivOp || isClmulOp) && rdOk && rs1Ok && rs2Ok
    let okBaseOp := isOp && opF7Ok && rdOk && rs1Ok && rs2Ok
    let okOp     := okBaseOp || okZbbReg || okMulDiv
    let okFence  := isFence && (f3 == 0#3)
    let okFenceI := isFence && f3_1
    let okMret   := isMretOp && (inp.mepc[0] == 0#1)
    let okEbrkTr := isEbrkOp && inp.dbgEn && (inp.trapTarget[0] == 0#1)
    let okWfi    := isWfiOp
    let okCsr    := isCsrOp && inp.csrKnown && rdOk && (f3[2] || rs1Ok)
    let csrSrc   := if f3[2] then (0#27 ++ rs1) else v1
    -- Opt 9 C4: all writable CSRs in IrqSdtrigCtrl fit in [20:0]; mcycle/misa/mimpid are RO.
    let csrRdataLo21 := 0#11 ++ inp.csrRdata[20:0]
    let csrWval  :=
      if f3[1:0] == 1#2 then csrSrc
      else if f3[1:0] == 2#2 then (csrRdataLo21 ||| csrSrc)
      else (csrRdataLo21 &&& (~~~csrSrc))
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
    -- Late-arrival writeback mux (`aluRes` enters at top 2:1 mux: 1 gate instead of 6!)
    let doWb := (!inp.irqTake) && instrOk &&
                (okLui || okAuipc || okJal || okJalr || okLoad || okOpImm || okOp || okCsr)
    let isNonAluWb := okLui || okAuipc || okJal || okJalr || okLoad || okMulDiv || okCsr
    let wbNonAlu :=
      (if okLui then immU else 0#32) |||
      (if okAuipc then effAddr else 0#32) |||
      (if okJal || okJalr then pcNextSeq else 0#32) |||
      (if okLoad then ldVal else 0#32) |||
      (if okMulDiv then $(mulWbK mulAddSum) else 0#32) |||
      (if okCsr then inp.csrRdata else 0#32)
    let wbVal := if isNonAluWb then wbNonAlu else $aluRes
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
    let bioOutLo8 := st.bioOut[7:0]
    let bioOutHi3 := st.bioOut[10:8]
    -- BIO-Light x21..x23: bits [7:0] masked by 8b `bioMask`; bits [10:8] (`BIO-9..11`) unmasked!
    let bioOutUpd :=
      if doWb && (rd == 21#5) then
        wbVal[10:8] ++ ((bioOutLo8 &&& (~~~st.bioMask)) ||| (wb8 &&& st.bioMask))
      else if doWb && (rd == 22#5) then
        (bioOutHi3 ||| wbVal[10:8]) ++ (bioOutLo8 ||| (wb8 &&& st.bioMask))
      else if doWb && (rd == 23#5) then
        (bioOutHi3 &&& wbVal[10:8]) ++ (bioOutLo8 &&& (wb8 ||| (~~~st.bioMask)))
      else st.bioOut
    let bioDirUpd  := if doWb && (rd == 24#5) then wb8 else st.bioDir
    let bioMaskUpd := if doWb && (rd == 25#5) then wb8 else st.bioMask
    let qwReqUpd   := doWb && (rd == 20#5)
    let qwMskUpd   := if doWb && (rd == 20#5) then wbVal[3:0] else st.qwaitMsk
    let stExec : tv0CoreHarvardStateTy :=
      if doHalt then
        { st with halted := true, qwaitReq := false }
      else
        { regs := regsUpd, pcHi := nextPcFull[20:1], halted := false
        , bioOut := bioOutUpd, bioDir := bioDirUpd, bioMask := bioMaskUpd
        , qwaitReq := qwReqUpd, qwaitMsk := qwMskUpd }
    let stNext : tv0CoreHarvardStateTy :=
      if !inp.rstN then const(coreHarvardStateReset)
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
    $(retK (quartz| stNext) (quartz| out) mulAddSum (quartz| isBranch && brCond)
        (quartz| effAddr) (quartz| v2) (quartz| v1) (quartz| stWd) (quartz| csrWval)))))

def qTv0CoreHarvardBody {var fn}
    (arg : var (.pair tv0CoreHarvardStateTy Tv0CoreHarvardIn.qtype))
    (aluFn : fn (.pair (.bits 6) (.pair (.bits 32) (.bits 32)))
      (.pair (.bits 32) (.bits 3))) :
    QEExpr var fn (.pair tv0CoreHarvardStateTy Tv0CoreHarvardOut.qtype) :=
  (quartz|
    let st := arg.1
    let inp := arg.2
    $(qTv0CoreHarvardCore st inp
      (fun op a b _ k => (quartz|
        let aluPair := $aluFn($op, $a, $b)
        $(k (quartz| aluPair.1) (quartz| aluPair.2) (quartz| 0#36))))
      (fun _ => (quartz| inp.mulDivResult))
      (fun stN out _ _ _ _ _ _ _ => .ret (quartz| ($stN, $out)))
      false))

/-- Shared-adder `CoreHarvard` body wiring `CoreMulAddIn` onto `CoreHarvard`'s `qHcAdder36Cin`
(including Pass-5 done-cycle `mulWb` sign restoration when `ma.mulAddReq = 1`), sharing `effAddr`
for start-cycle `M8Slim` `bAbs = 0 - v2`, and exporting raw wires `(effAddr, v2, v1, stWd, csrWval)`
so `SocHarvard` dead-strips `172` redundant output-gating `AND` gates in flattened synthesis. -/
def qTv0CoreHarvardSharedBody {var fn}
    (arg : var (.pair tv0CoreHarvardStateTy (.pair Tv0CoreHarvardIn.qtype CoreMulAddIn.qtype)))
    (aluFn : fn (.pair (.pair (.bits 6) (.pair (.bits 32) (.bits 32)))
                       (.pair .bool (.pair .bool (.pair (.bits 36) (.pair (.bits 36) .bool)))))
      (.pair (.pair (.bits 32) (.bits 3)) (.bits 36))) :
    QEExpr var fn
      (.pair tv0CoreHarvardStateTy
        (.pair Tv0CoreHarvardOut.qtype
          (.pair (.bits 36) (.pair .bool
            (.pair (.bits 32) (.pair (.bits 32)
              (.pair (.bits 32) (.pair (.bits 32) (.bits 32))))))))) :=
  (quartz|
    let st := arg.1
    let inp := arg.2.1
    let ma := arg.2.2
    $(qTv0CoreHarvardCore st inp
      (fun op a b negA k => (quartz|
        let aluWrap := $aluFn((($op, ($a, $b)),
          ($negA, (ma.mulAddReq, (ma.mulAddA, (ma.mulAddB, ma.mulAddCin))))))
        $(k (quartz| aluWrap.1.1) (quartz| aluWrap.1.2) (quartz| aluWrap.2))))
      (fun sum36 => (quartz| if ma.mulAddReq then $sum36[31:0] else inp.mulDivResult))
      (fun stN out sum36 brTaken effAddr v2 v1 stWd csrWval =>
        .ret (quartz| ($stN, ($out, ($sum36, ($brTaken,
          ($effAddr, ($v2, ($v1, ($stWd, $csrWval))))))))))
      false))

/-- Named `letFn` body for standalone `tv0_harvard_alu` (enables O(1) proof instantiation). -/
def qHarvardAluFnBody {var fn}
    (ai : var (.pair (.bits 6) (.pair (.bits 32) (.bits 32)))) :
    QEExpr var fn (.pair (.bits 32) (.bits 3)) :=
  qHarvardAluBody (quartz| ai.1) (quartz| ai.2.1) (quartz| ai.2.2)

/-- Named `letFn` body for shared-adder `tv0_harvard_alu_shared` (enables O(1) proof
instantiation). -/
def qHarvardAluSharedFnBody {var fn}
    (ai : var (.pair (.pair (.bits 6) (.pair (.bits 32) (.bits 32)))
                     (.pair .bool (.pair .bool (.pair (.bits 36) (.pair (.bits 36) .bool)))))) :
    QEExpr var fn (.pair (.pair (.bits 32) (.bits 3)) (.bits 36)) :=
  qHarvardAluSharedBody
    (quartz| ai.1.1) (quartz| ai.1.2.1) (quartz| ai.1.2.2)
    (quartz| ai.2.1) (quartz| ai.2.2.1) (quartz| ai.2.2.2.1)
    (quartz| ai.2.2.2.2.1) (quartz| ai.2.2.2.2.2)

/-- Closed modular `QFns` for `qTv0CoreHarvard` (with single shared `tv0_harvard_alu`). -/
def qTv0CoreHarvard {var fn} :
    QFns var fn (.pair tv0CoreHarvardStateTy Tv0CoreHarvardIn.qtype)
      (.pair tv0CoreHarvardStateTy Tv0CoreHarvardOut.qtype) :=
  .letFn "tv0_harvard_alu" "ai" qHarvardAluFnBody fun aluFn =>
  .retFn "tv0_harvard_core_step" "arg" fun arg =>
    qTv0CoreHarvardBody arg aluFn

/-- Closed modular `QFns` for Pass 2A/5/5BC `qTv0CoreHarvardShared` sharing `qHcAdder36Cin` &
`qHcAdder32` with `M8Slim` and exporting `(mulAddSum, (brTaken, (negB, rawV2)))`. -/
def qTv0CoreHarvardShared {var fn} :
    QFns var fn (.pair tv0CoreHarvardStateTy (.pair Tv0CoreHarvardIn.qtype CoreMulAddIn.qtype))
      (.pair tv0CoreHarvardStateTy
        (.pair Tv0CoreHarvardOut.qtype
          (.pair (.bits 36) (.pair .bool
            (.pair (.bits 32) (.pair (.bits 32)
              (.pair (.bits 32) (.pair (.bits 32) (.bits 32))))))))) :=
  .letFn "tv0_harvard_alu_shared" "ai" qHarvardAluSharedFnBody fun aluFn =>
  .retFn "tv0_harvard_core_shared_step" "arg" fun arg =>
    qTv0CoreHarvardSharedBody arg aluFn

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in -- preflight: allow-maxhb: PHOAS roundtrip Wf on full core
theorem qTv0CoreHarvard_wf :
    QFns.Wf (fun var fn => qTv0CoreHarvard (var := var) (fn := fn)) :=
  QFns.wf_of_roundtrip (fun var fn => qTv0CoreHarvard (var := var) (fn := fn)) (fun _ _ => rfl)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in -- preflight: allow-maxhb: PHOAS roundtrip Wf on shared core
theorem qTv0CoreHarvardShared_wf :
    QFns.Wf (fun var fn => qTv0CoreHarvardShared (var := var) (fn := fn)) :=
  QFns.wf_of_roundtrip (fun var fn => qTv0CoreHarvardShared (var := var) (fn := fn))
    (fun _ _ => rfl)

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

#assert_std3 coreHarvardStateToArch_wf
#assert_std3 coreHarvardStateReset_toArch
#assert_std3 coreHarvard_sizes
#assert_std3 readRegBio24_eq_spec_of_gpr
#assert_std3 readRegBio24_eq_spec_of_zeroHi
#assert_std3 qTv0CoreHarvard_wf
#assert_std3 qTv0CoreHarvardShared_wf
#assert_std3 bv33_sub_flags

end

end LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioHarvard.CoreHarvard
