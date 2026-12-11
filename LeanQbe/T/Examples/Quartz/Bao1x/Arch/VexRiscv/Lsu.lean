/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.Prelude
meta import LeanQbe.T.Examples.Quartz.Elab.QuartzTermElab
meta import LeanQbe.T.Examples.Quartz.Elab.StructElab

/-!
# VexRiscv Load/Store Unit Pure Combinational Kernels
(`LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv.Lsu`)

Single-source pure RTL + `.Wf` combinational kernels for the `VexRiscvAxi4` Load/Store Unit
following the 3-tier `QExpr`/`QEExpr`/`QFns` canon:
- **Tier 1 (`QExpr` linear leaf operators):** `lsuByteMask`, `lsuIsMisaligned`, `lsuScResult`,
  `lsuTrapCode`, `wrCollides`.
- **Tier 2 (`QEExpr` ANF-sharing bodies):** `lsuStoreAlignBody`, `lsuLoadFormatBody`,
  `amoAluBody` (clean `<` / `.<` matching silicon's 9-op RV32A AMO ALU bit-for-bit),
  `dcReqOfCtrlBody`.
- **Tier 3 (`QFns` / `QCombModule` reusable architectural kernels):** `lsuStoreAlignFn`,
  `lsuLoadFormatFn`, `amoAluFn`, plus standalone `QCombModule`s (`lsuStoreAlignMod`,
  `lsuLoadFormatMod`, `amoAluMod`, `lsuByteMaskMod`, `lsuIsMisalignedMod`) with zero-axiom
  `.Wf` proofs (`<= std3`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv.Lsu

open LeanQbe.T.Examples.Quartz
open LeanQbe.T.Examples.Quartz.Backend (QCombModule)
open LeanQbe.T.Examples.Quartz.Elab
open LeanQbe.T.Examples.Quartz.Bao1x.Arch

public section

-- 1. Structured LSU Kernel Boundary Types (`quartz_struct!`)

quartz_struct! LsuStoreAlignInRec where
  size : BitVec 2
  rs2  : BitVec 32

quartz_struct! LsuLoadFormatInRec where
  memWord : BitVec 32
  vaLo2   : BitVec 2
  funct3  : BitVec 3

quartz_struct! LsuAddrSizeInRec where
  vaLo2 : BitVec 2
  size  : BitVec 2

quartz_struct! AmoAluInRec where
  storeData : BitVec 32
  memData   : BitVec 32
  amoSwap   : BitVec 1
  amoAlu    : BitVec 3

quartz_struct! LsuDcReqRec where
  wr      : BitVec 1
  size    : BitVec 2
  isLrsc  : BitVec 1
  isAmo   : BitVec 1
  amoSwap : BitVec 1
  amoAlu  : BitVec 3

quartz_struct! LsuCtrlInRec where
  memWr   : BitVec 1
  memLrsc : BitVec 1
  memAmo  : BitVec 1
  size    : BitVec 2
  funct5  : BitVec 5

end

@[expose] public section

abbrev LsuStoreAlignIn : QType := LsuStoreAlignInRec.qtype
abbrev LsuLoadFormatIn : QType := LsuLoadFormatInRec.qtype
abbrev LsuAddrSizeIn   : QType := LsuAddrSizeInRec.qtype
abbrev AmoAluIn        : QType := AmoAluInRec.qtype
abbrev LsuDcReq        : QType := LsuDcReqRec.qtype
abbrev LsuCtrlIn       : QType := LsuCtrlInRec.qtype

/-! ## 2. Tier-1 Leaf `QExpr` Operators & Tier-2 `QEExpr` Kernels -/

section LsuCore
variable {var : QType → Type} {fn : QType → QType → Type}

/-- Stage-0 (`Execute`) 4-bit byte-write strobe: `(size[1] ? 0xF: size[0] ? 0x3: 0x1) <<<
  va[1:0]`.
-/
@[reducible] def lsuByteMask (vaLo2 size : QExpr var fn (.bits 2)) : QExpr var fn (.bits 4) :=
  (quartz| (if $size[1] then 0xF#4 else if $size[0] then 0x3#4 else 0x1#4) <<< zext(4, $vaLo2))

/-- Stage-A (`Memory`) natural alignment checker (`SW` requires `va[1:0]==0`; `SH` requires
  `va[0]==0`). -/
@[reducible] def lsuIsMisaligned (vaLo2 size : QExpr var fn (.bits 2)) : QExpr var fn .bool :=
  (quartz| (($size == 2#2) && ($vaLo2 != 0#2)) || (($size == 1#2) && $vaLo2[0]))

/-- WriteBack `SC.W` result selector: returns `0` on `exclusiveOk`, `1` on reservation failure,
or `loadVal` for non-`SC.W` memory operations. -/
@[reducible] def lsuScResult (memWr memLrsc exclusiveOk : QExpr var fn .bool)
    (loadVal : QExpr var fn (.bits 32)) : QExpr var fn (.bits 32) :=
  (quartz| if $memWr && $memLrsc then zext(32, !$exclusiveOk) else $loadVal)

/-- RISC-V Privileged Table 3.6 LSU `mcause` priority encoder
(`Misaligned 4/6 > PageFault 13/15 > AccessFault 5/7`). -/
@[reducible] def lsuTrapCode (unaligned mmuExc isWrite : QExpr var fn .bool) :
    QExpr var fn (.bits 4) :=
  (quartz| ($mmuExc && !$unaligned) ++ 1#1 ++ $isWrite ++ !$unaligned)

/-- DataCache write-to-read SRAM collision detector (shared by Stage-0 and Stage-A). -/
@[reducible] def wrCollides (wrValid : QExpr var fn .bool)
    (wrAddr rdAddr : QExpr var fn (.bits 10))
    (rdMask wrMask : QExpr var fn (.bits 4)) : QExpr var fn .bool :=
  (quartz| $wrValid && ($wrAddr == $rdAddr) && (($rdMask &&& $wrMask) != 0#4))

/-- RV32I `SB`/`SH`/`SW` store-data lane replicator (`execute_MEMORY_STORE_DATA_RF[31:0]`). -/
def lsuStoreAlignBody (rs2 : QExpr var fn (.bits 32)) (size : QExpr var fn (.bits 2)) :
    QEExpr var fn (.bits 32) :=
  (quartz|
    let d  := $rs2
    let sz := $size
    let b0 := d[7:0]
    let b1 := if sz[1] || sz[0] then d[15:8] else b0
    let b2 := if sz[1] then d[23:16] else b0
    let b3 := if sz[1] then d[31:24] else b1
    (b3 ++ b2) ++ (b1 ++ b0))

/-- SSA-shared WriteBack `LB`/`LH`/`LW`/`LBU`/`LHU` lane extractor & sign/zero-extender. -/
def lsuLoadFormatBody (memWord : QExpr var fn (.bits 32))
    (vaLo2 : QExpr var fn (.bits 2)) (funct3 : QExpr var fn (.bits 3)) :
    QEExpr var fn (.bits 32) :=
  (quartz|
    let w       := $memWord
    let va      := $vaLo2
    let f3      := $funct3
    let byte0   := $qMux4(va, w[7:0], w[15:8], w[23:16], w[31:24])
    let byte1   := if va[1] then w[31:24] else w[15:8]
    let isByte  := f3[1:0] == 0#2
    let signBit := !f3[2] && (if isByte then byte0[7] else byte1[7])
    let outB1   := if isByte then sext(8, signBit) else byte1
    let outHi16 := if f3[1] then w[31:16] else sext(16, signBit)
    outHi16 ++ (outB1 ++ byte0))

/-- Clean 9-op RV32A Atomic Memory Operation ALU (`ADD`, `XOR`, `OR`, `AND`, `SWAP`,
`MIN`, `MAX`, `MINU`, `MAXU`) using direct `<` / `.<` matching silicon bit-for-bit. -/
def amoAluBody (inp : QExpr var fn AmoAluIn) : QEExpr var fn (.bits 32) :=
  (quartz|
    let x        := $inp
    let storeDat := x.storeData
    let memDat   := x.memData
    let isLess   := if x.amoAlu[1] then storeDat < memDat else storeDat .< memDat
    let pickSt   := x.amoSwap || (x.amoAlu[0] ^^^ isLess)
    match x.amoAlu ||| (x.amoSwap ++ 0#2) with
    | 0#3 => storeDat + memDat
    | 1#3 => storeDat ^^^ memDat
    | 2#3 => storeDat ||| memDat
    | 3#3 => storeDat &&& memDat
    | _   => if pickSt then storeDat else memDat)

/-- Construct a `LsuDcReq` bundle from decoded LSU control flags and RV32A `funct5`. -/
def dcReqOfCtrlBody (inp : QExpr var fn LsuCtrlIn) : QEExpr var fn LsuDcReq :=
  (quartz|
    let c := $inp
    { wr      := c.memWr
    , size    := c.size
    , isLrsc  := c.memLrsc
    , isAmo   := c.memAmo
    , amoSwap := c.funct5[0]
    , amoAlu  := c.funct5[4:2] : LsuDcReq })

/-- Build a DataCache Execute-stage `LsuDcReq` from decoded LSU flags, PTW DBus-sharing override
`forcePtw`, and the 32-bit Execute instruction word. -/
def mkDcExecReq (memWr memLrsc memAmo forcePtw : QExpr var fn .bool)
    (inst : QExpr var fn (.bits 32)) : QEExpr var fn LsuDcReq :=
  (quartz|
    let fdp := $forcePtw
    let ins := $inst
    $dcReqOfCtrlBody({
      memWr   := $memWr && !fdp
    , memLrsc := $memLrsc && !fdp
    , memAmo  := $memAmo && !fdp
    , size    := if fdp then 2#2 else ins[13:12]
    , funct5  := ins[31:27] : LsuCtrlIn }))

end LsuCore

/-! ## 3. Tier-3 `QFns` Kernels, Standalone `QCombModule`s & Zero-Axiom `.Wf` Proofs -/

def lsuStoreAlignFn {var fn} : QFns var fn LsuStoreAlignIn (.bits 32) :=
  (quartz| fn lsuStoreAlign (inp : LsuStoreAlignIn) : .bits 32 := $lsuStoreAlignBody(inp.rs2,
    inp.size))

def lsuLoadFormatFn {var fn} : QFns var fn LsuLoadFormatIn (.bits 32) :=
  (quartz| fn lsuLoadFormat (inp : LsuLoadFormatIn) : .bits 32 := $lsuLoadFormatBody(inp.memWord,
    inp.vaLo2, inp.funct3))

def amoAluFn {var fn} : QFns var fn AmoAluIn (.bits 32) :=
  (quartz| fn amoAlu (inp : AmoAluIn) : .bits 32 := $amoAluBody(inp))

def dcReqOfCtrlFn {var fn} : QFns var fn LsuCtrlIn LsuDcReq :=
  (quartz| fn dcReqOfCtrl (inp : LsuCtrlIn) : LsuDcReq := $dcReqOfCtrlBody(inp))

def lsuStoreAlignMod : QCombModule LsuStoreAlignIn (.bits 32) where
  name := "lsuStoreAlign"
  body := fun _ _ => lsuStoreAlignFn

def lsuLoadFormatMod : QCombModule LsuLoadFormatIn (.bits 32) where
  name := "lsuLoadFormat"
  body := fun _ _ => lsuLoadFormatFn

def amoAluMod : QCombModule AmoAluIn (.bits 32) where
  name := "amoAlu"
  body := fun _ _ => amoAluFn

def dcReqOfCtrlMod : QCombModule LsuCtrlIn LsuDcReq where
  name := "dcReqOfCtrl"
  body := fun _ _ => dcReqOfCtrlFn

def lsuByteMaskMod : QCombModule LsuAddrSizeIn (.bits 4) :=
  mkComb "lsuByteMask" fun inp => lsuByteMask (quartz| inp.vaLo2) (quartz| inp.size)

def lsuIsMisalignedMod : QCombModule LsuAddrSizeIn .bool :=
  mkComb "lsuIsMisaligned" fun inp => lsuIsMisaligned (quartz| inp.vaLo2) (quartz| inp.size)

theorem lsuStoreAlignMod_wf : lsuStoreAlignMod.Wf := QFns.wf_of_roundtrip _ (fun _ _ => rfl)
theorem lsuLoadFormatMod_wf : lsuLoadFormatMod.Wf := QFns.wf_of_roundtrip _ (fun _ _ => rfl)
theorem amoAluMod_wf : amoAluMod.Wf := QFns.wf_of_roundtrip _ (fun _ _ => rfl)
theorem dcReqOfCtrlMod_wf : dcReqOfCtrlMod.Wf := QFns.wf_of_roundtrip _ (fun _ _ => rfl)
theorem lsuByteMaskMod_wf : lsuByteMaskMod.Wf := QFns.wf_of_roundtrip _ (fun _ _ => rfl)
theorem lsuIsMisalignedMod_wf : lsuIsMisalignedMod.Wf :=
  QFns.wf_of_roundtrip _ (fun _ _ => rfl)

end

end LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv.Lsu
