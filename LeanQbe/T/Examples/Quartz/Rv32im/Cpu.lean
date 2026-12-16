/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Syntax
public import LeanQbe.T.Examples.Quartz.Transform
public import LeanQbe.T.Examples.Quartz.Wf
import LeanQbe.T.Examples.Quartz.DbWf
public import LeanQbe.T.Examples.Quartz.Examples.Rv32iSpec
public import LeanQbe.T.Examples.Quartz.Examples.Rv32iAlu
public import LeanQbe.T.Examples.Quartz.Examples.Rv32iCore
public import LeanQbe.T.Examples.Quartz.Backend.BitsPack
public import LeanQbe.T.Examples.Quartz.Backend.WordNetlist
public import LeanQbe.T.Examples.Quartz.Backend.Flatten
public import LeanQbe.T.Examples.Quartz.Backend.FlattenLemmas
public import LeanQbe.T.Examples.Cec.Netlist.Syntax
public import LeanQbe.T.Examples.Quartz.Rv32im.Isa
public import LeanQbe.T.Examples.Quartz.Rv32im.MulDiv
import LeanQbe.T.Examples.Quartz.Elab.QuartzTermElab
meta import LeanQbe.T.Examples.Quartz.Elab.QuartzTermElab

/-!
# Complete RV32IM Hardware CPU, Decoder, and Silicon-Ready Netlists (`Rv32im.Cpu`)

Composes the RV32M multiply/divide unit (`Rv32im.MulDiv`) directly with the merged PR-QZ-5-RV32I
base pipeline (`Rv32iSpec`, `Rv32iAlu`, `Rv32iCore` — strictly additive, zero edits to `Rv32i*`):
1. **RV32M Control Decoder (`rv32imMDecFns`, `rv32imMDecElab`)**: recognizes `opcode == 0x33`
   with `funct7 == 0x01` and extracts `mulDivOp = instr[14:12]`, together with a structural
   standard-cell `ElabNetlist` (`26` standard cells: `INV`, `AND2`, `BUF`).
2. **Full RV32IM Instruction Decoder (`rv32imDecodeFns`)**: wraps `rv32iDecodeBody` with
   `isMulDiv` and `mulDivOp` fields.
3. **Full 32-Register RV32IM Single-Cycle & EX/WB-Bypass Cores (`rv32imCore`, `rv32imFwdCore`)**:
   reuses `rv32iCoreInTy`, `rv32iFwdInTy`, `rv32iCoreStateTy`, `rv32iCoreOutTy`, `rv32iCoreReset`,
   `rv32iCoreBadX0`, and `rv32iFwdBadX0`, wiring `rv32imMulDivBody` alongside `rv32iAluBody` and
   `rv32iBranchBody`.
4. **Silicon-Ready Flattened `WordModule` Netlists**: `rv32imMDecWordNetlist`,
   `rv32imDecodeWordNetlist`, `rv32imMulDivWordNetlist`, `rv32imCoreWordNetlist`, and
   `rv32imFwdCoreWordNetlist`, each with symbolic `checkWf = true` proofs (`<= std3`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Rv32im.Cpu

open LeanQbe.T.Examples.Cec.Netlist
open LeanQbe.T.Examples.Quartz
open LeanQbe.T.Examples.Quartz.Backend
open LeanQbe.T.Examples.Quartz.Examples.Rv32iSpec
open LeanQbe.T.Examples.Quartz.Examples.Rv32iAlu
open LeanQbe.T.Examples.Quartz.Examples.Rv32iCore
open LeanQbe.T.Examples.Quartz.Rv32im.Isa
open LeanQbe.T.Examples.Quartz.Rv32im.MulDiv

@[expose] public section

/-! ## 1. RV32M Control Decoder & Structural Standard-Cell Netlist -/

/-- Compact RV32M control output bundle `(isMulDiv, mulDivOp[2:0])`. -/
def rv32imMDecOutTy : QType :=
  .struct "Rv32imMDec" [("isMulDiv", .bool), ("mulDivOp", .bits 3)]

/-- Structural path to `Rv32imMDec.isMulDiv`. -/
def pMDecIsMulDiv : QPath :=
  .struct "Rv32imMDec" [] "isMulDiv" .hole [("mulDivOp", .bits 3)]

/-- Structural path to `Rv32imMDec.mulDivOp`. -/
def pMDecOp : QPath :=
  .struct "Rv32imMDec" [("isMulDiv", .bool)] "mulDivOp" .hole []

/-- Convert Quartz `rv32imMDecOutTy.interp` into `(isMulDiv, MulDivOp)`. -/
def rv32imMDecToSpec (v : rv32imMDecOutTy.interp) : Bool × MulDivOp :=
  (v.1 != 0#1, MulDivOp.ofBv v.2.1)

/-- Combinational Quartz body recognizing RV32M instructions (`opcode=0x33, funct7=0x01`). -/
def rv32imMDecBody {var fn} (instr : QExpr var fn (.bits 32)) :
    QEExpr var fn rv32imMDecOutTy :=
  (quartz|
    let opc := $instr[6:0]
    let f7 := $instr[31:25]
    let f3 := $instr[14:12]
    let isM := (opc == const(opcOp)) && (f7 == const(funct7MulDiv))
    { isMulDiv := isM, mulDivOp := f3 })

/-- Packable `QFns` package for the RV32M control decoder (`32 → 4`). -/
def rv32imMDecFns {var fn} : QFns var fn (.bits 32) rv32imMDecOutTy :=
  .retFn "rv32imMDec" "instr" fun instr => rv32imMDecBody (quartz| instr)

def mgB (y a : Nat) : CombNetDriver := ⟨y, .net a⟩
def mgN (y a : Nat) : CombNetDriver := ⟨y, .not (.net a)⟩
def mgA (y a b : Nat) : CombNetDriver := ⟨y, .and (.net a) (.net b)⟩

/-- Structural standard-cell drivers (`26` cells: `9 INV`, `13 AND2`, `4 BUF`) implementing
`rv32imMDecFns`: `po[2:0] = instr[14:12]` and `po[3] = (instr[6:0]==0x33 && instr[31:25]==0x01)`. -/
def mdecDrvs : List CombNetDriver :=
  [ mgN 36 2, mgN 37 3, mgN 38 6
  , mgN 39 26, mgN 40 27, mgN 41 28, mgN 42 29, mgN 43 30, mgN 44 31
  , mgA 45 0 1, mgA 46 45 36, mgA 47 46 37, mgA 48 47 4, mgA 49 48 5, mgA 50 49 38
  , mgA 51 25 39, mgA 52 51 40, mgA 53 52 41, mgA 54 53 42, mgA 55 54 43, mgA 56 55 44
  , mgA 57 50 56
  , mgB 32 12, mgB 33 13, mgB 34 14, mgB 35 57 ]

/-- Structural standard-cell `ElabNetlist` (`26` gate drivers, `32` PIs, `4` POs) for
`rv32imMDecFns`. -/
def rv32imMDecElab : ElabNetlist :=
  { numNets := 58
    piIds := (List.range 32).toArray
    poSigs := ((List.range 4).map fun j => NetSig.net (32 + j)).toArray
    flops := #[]
    drivers := mdecDrvs }

/-! ## 2. Complete RV32IM Instruction Decoder Composing with `rv32iDecodeBody` -/

/-- Decoded RV32IM instruction struct composing `rv32iDecOutTy` with RV32M control. -/
def rv32imDecOutTy : QType :=
  .struct "Rv32imDec"
    [ ("base", rv32iDecOutTy)
    , ("isMulDiv", .bool)
    , ("mulDivOp", .bits 3) ]

/-- Convert Quartz `rv32imDecOutTy.interp` into pure `Rv32im.Isa.DecodedRv32im`. -/
def rv32imDecToSpec (v : rv32imDecOutTy.interp) : DecodedRv32im :=
  { base := rv32iDecToSpec v.1, isMulDiv := v.2.1 != 0#1, mulDivOp := MulDivOp.ofBv v.2.2.1 }

/-- Complete RV32IM combinational decoder calling `rv32iDecodeBody` and `rv32imMDecBody`. -/
def rv32imDecodeBody {var fn} (instr : QExpr var fn (.bits 32)) :
    QEExpr var fn rv32imDecOutTy :=
  (quartz|
    let iv := $instr
    let baseDec := $(rv32iDecodeBody (quartz| iv))
    let mDec := $(rv32imMDecBody (quartz| iv))
    { base := baseDec, isMulDiv := mDec.isMulDiv, mulDivOp := mDec.mulDivOp })

/-- Packable `QFns` package for the complete RV32IM instruction decoder. -/
def rv32imDecodeFns {var fn} : QFns var fn (.bits 32) rv32imDecOutTy :=
  .retFn "rv32imDecode" "instr" fun instr => rv32imDecodeBody (quartz| instr)

/-! ## 3. Full 32-Register RV32IM Single-Cycle & EX/WB-Bypass Cores -/

/-- Shared combinational/state-update RV32IM step body composing PR-QZ-5 RV32I subunits
(`decFn`, `aluFn`, `brFn`) with RV32M subunits (`mdecFn`, `mulDivFn`). -/
def rv32imExecStepBody {var fn}
    (st : var rv32iCoreStateTy) (rst : var .bool) (instr : var (.bits 32))
    (fwdWe : QExpr var fn .bool) (fwdRd : QExpr var fn (.bits 5))
    (fwdData : QExpr var fn (.bits 32))
    (decFn : fn (.bits 32) rv32iDecOutTy)
    (mdecFn : fn (.bits 32) rv32imMDecOutTy)
    (aluFn : fn (.pair (.bits 4) (.pair (.bits 32) (.bits 32))) (.bits 32))
    (brFn : fn (.pair (.bits 3) (.pair (.bits 32) (.bits 32))) .bool)
    (mulDivFn : fn (.pair (.bits 3) (.pair (.bits 32) (.bits 32))) (.bits 32)) :
    QEExpr var fn (.pair rv32iCoreStateTy rv32iCoreOutTy) :=
  (quartz|
    let pc := st.pc
    let regs := st.regs
    let dec := decFn(instr)
    let mdec := mdecFn(instr)
    let rs1 := dec.rs1
    let rs2 := dec.rs2
    let rd := dec.rd
    let imm := dec.imm
    let fwdValid := $fwdWe && ~~~($fwdRd == 0#5)
    let rv1 := $(qReadRegFwd32 regs rs1 (quartz| fwdValid) fwdRd fwdData)
    let rv2 := $(qReadRegFwd32 regs rs2 (quartz| fwdValid) fwdRd fwdData)
    let opB := if dec.useImm then imm else rv2
    let aluOut := aluFn(dec.aluOp, rv1, opB)
    let mdOut := mulDivFn(mdec.mulDivOp, rv1, rv2)
    let execRes := if mdec.isMulDiv then mdOut else aluOut
    let brCond := brFn(dec.branchOp, rv1, rv2)
    let brTaken := dec.isBranch && brCond
    let pc4 := pc + 4#32
    let pcImm := pc + imm
    let jalrTgt := (rv1 + imm) &&& 0xFFFFFFFE#32
    let nextPcStep :=
      if dec.isJal then pcImm
      else if dec.isJalr then jalrTgt
      else if brTaken then pcImm
      else pc4
    let wbDataStep :=
      if dec.isLui then imm
      else if dec.isAuipc then pcImm
      else if (dec.isJal || dec.isJalr) then pc4
      else execRes
    let regWe := dec.regWe
    let nextPc := if rst then 0#32 else nextPcStep
    let aluOutOut := if rst then 0#32 else execRes
    let wbDataOut := if rst then 0#32 else wbDataStep
    let brTakenOut := if rst then 0#1 else brTaken
    let wbRdOut := if rst then 0#5 else rd
    let wbWeOut := if rst then 0#1 else regWe
    let stNext :=
      if rst then const(rv32iCoreStateTy.default)
      else
        let st1 := { st with pc := nextPcStep }
        if regWe then
          let regs1 := st1.regs[rd := wbDataStep]
          { st1 with regs := regs1 }
        else st1
    let out := $(qMkCoreOut32 (quartz| aluOutOut) (quartz| wbDataOut) (quartz| nextPc)
      (quartz| pc) (quartz| brTakenOut) (quartz| wbRdOut) (quartz| wbWeOut))
    (stNext, out))

/-- Next-state + output `QFns` for the architectural 32-register RV32IM single-cycle core. -/
def rv32imCoreStep (var : QType → Type) (fn : QType → QType → Type) :
    QFns var fn (.pair rv32iCoreStateTy rv32iCoreInTy)
      (.pair rv32iCoreStateTy rv32iCoreOutTy) :=
  .letFn "dec" "i" (fun i => rv32iDecodeBody (quartz| i)) fun decFn =>
  .letFn "mdec" "mi" (fun mi => rv32imMDecBody (quartz| mi)) fun mdecFn =>
  .letFn "alu" "ai" (fun (ai : var (.pair (.bits 4) (.pair (.bits 32) (.bits 32)))) =>
    rv32iAluBody (quartz| ai.1) (quartz| ai.2.1) (quartz| ai.2.2))
    fun aluFn =>
  .letFn "br" "bi" (fun (bi : var (.pair (.bits 3) (.pair (.bits 32) (.bits 32)))) =>
    rv32iBranchBody (quartz| bi.1) (quartz| bi.2.1) (quartz| bi.2.2))
    fun brFn =>
  .letFn "muldiv" "mdi" (fun (mdi : var (.pair (.bits 3) (.pair (.bits 32) (.bits 32)))) =>
    rv32imMulDivBody (quartz| mdi.1) (quartz| mdi.2.1) (quartz| mdi.2.2))
    fun mulDivFn =>
  .retFn "rv32im_core_step" "si" fun si =>
    (quartz|
      let st := si.1
      let inp := si.2
      let rst := inp.rst
      let instr := inp.instr
      $(rv32imExecStepBody st rst instr (quartz| 0#1) (quartz| 0#5) (quartz| 0#32)
        decFn mdecFn aluFn brFn mulDivFn))

/-- Next-state + output `QFns` for the 32-register EX/WB-bypass forwarding RV32IM core. -/
def rv32imFwdCoreStep (var : QType → Type) (fn : QType → QType → Type) :
    QFns var fn (.pair rv32iCoreStateTy rv32iFwdInTy)
      (.pair rv32iCoreStateTy rv32iCoreOutTy) :=
  .letFn "dec" "i" (fun i => rv32iDecodeBody (quartz| i)) fun decFn =>
  .letFn "mdec" "mi" (fun mi => rv32imMDecBody (quartz| mi)) fun mdecFn =>
  .letFn "alu" "ai" (fun (ai : var (.pair (.bits 4) (.pair (.bits 32) (.bits 32)))) =>
    rv32iAluBody (quartz| ai.1) (quartz| ai.2.1) (quartz| ai.2.2))
    fun aluFn =>
  .letFn "br" "bi" (fun (bi : var (.pair (.bits 3) (.pair (.bits 32) (.bits 32)))) =>
    rv32iBranchBody (quartz| bi.1) (quartz| bi.2.1) (quartz| bi.2.2))
    fun brFn =>
  .letFn "muldiv" "mdi" (fun (mdi : var (.pair (.bits 3) (.pair (.bits 32) (.bits 32)))) =>
    rv32imMulDivBody (quartz| mdi.1) (quartz| mdi.2.1) (quartz| mdi.2.2))
    fun mulDivFn =>
  .retFn "rv32im_fwd_core_step" "si" fun si =>
    (quartz|
      let st := si.1
      let inp := si.2
      let rst := inp.rst
      let instr := inp.instr
      $(rv32imExecStepBody st rst instr (quartz| inp.fwdWe) (quartz| inp.fwdRd)
        (quartz| inp.fwdData) decFn mdecFn aluFn brFn mulDivFn))

/-- Full 32-register RV32IM single-cycle Quartz `QSeqModule`. -/
def rv32imCore : QSeqModule rv32iCoreInTy rv32iCoreStateTy rv32iCoreOutTy where
  name := "Rv32imCore"
  initState := rv32iCoreReset
  step := rv32imCoreStep
  bads := [rv32iCoreBadX0]

/-- Full 32-register RV32IM EX/WB-bypass forwarding Quartz `QSeqModule`. -/
def rv32imFwdCore : QSeqModule rv32iFwdInTy rv32iCoreStateTy rv32iCoreOutTy where
  name := "Rv32imFwdCore"
  initState := rv32iCoreReset
  step := rv32imFwdCoreStep
  bads := [rv32iFwdBadX0]

/-! ## 4. Silicon-Ready Flattened `WordModule` Netlists -/

/-- Flattened silicon-ready `WordModule` netlist for `rv32imMDecFns`. -/
def rv32imMDecWordNetlist : WordModule [32] [] [rv32imMDecOutTy.size] :=
  flattenQFns (fun _ _ => rv32imMDecFns)

/-- Flattened silicon-ready `WordModule` netlist for `rv32imDecodeFns`. -/
def rv32imDecodeWordNetlist : WordModule [32] [] [rv32imDecOutTy.size] :=
  flattenQFns (fun _ _ => rv32imDecodeFns)

/-- Flattened silicon-ready `WordModule` netlist for the 8-op RV32M unit `rv32imMulDivFns`. -/
def rv32imMulDivWordNetlist : WordModule [rv32imMulDivInTy.size] [] [32] :=
  flattenQFns (fun _ _ => rv32imMulDivFns)

/-- Flattened silicon-ready sequential `WordModule` netlist for `rv32imCore`. -/
def rv32imCoreWordNetlist :
    WordModule [rv32iCoreInTy.size] [rv32iCoreStateTy.size] [rv32iCoreOutTy.size] :=
  flattenQSeq rv32imCore

/-- Flattened silicon-ready sequential `WordModule` netlist for `rv32imFwdCore`. -/
def rv32imFwdCoreWordNetlist :
    WordModule [rv32iFwdInTy.size] [rv32iCoreStateTy.size] [rv32iCoreOutTy.size] :=
  flattenQSeq rv32imFwdCore

/-! ## 4b. Strict Full RV32IM Hardware Decoder, Memory-Bus & Trap CPU (`rv32imFullCore`) -/

/-- Strict RV32IM control flags sub-struct (zero illegal instruction aliasing). -/
def rv32imStrictCtrlTy : QType :=
  .struct "Rv32imSCtrl"
    [ ("aluOp", .bits 4), ("branchOp", .bits 3), ("useImm", .bool), ("isBranch", .bool)
    , ("isLui", .bool), ("isAuipc", .bool), ("isJal", .bool), ("isJalr", .bool)
    , ("isLoad", .bool), ("isStore", .bool), ("isFence", .bool), ("isEcall", .bool)
    , ("isEbreak", .bool), ("isIllegal", .bool), ("regWe", .bool)
    , ("isMulDiv", .bool), ("mulDivOp", .bits 3) ]

/-- Strict RV32IM operand & immediate sub-struct (including S-type store immediate). -/
def rv32imStrictOpsTy : QType :=
  .struct "Rv32imSOps"
    [ ("memFunct3", .bits 3), ("rd", .bits 5), ("rs1", .bits 5)
    , ("rs2", .bits 5), ("imm", .bits 32) ]

/-- Complete strict RV32IM decoded bundle `(ctrl, ops)`. -/
def rv32imStrictDecOutTy : QType :=
  .struct "Rv32imStrictDec" [("ctrl", rv32imStrictCtrlTy), ("ops", rv32imStrictOpsTy)]

def pSDecCtrl : QPath :=
  .struct "Rv32imStrictDec" [] "ctrl" .hole [("ops", rv32imStrictOpsTy)]
def pSDecOps : QPath :=
  .struct "Rv32imStrictDec" [("ctrl", rv32imStrictCtrlTy)] "ops" .hole []

def pSCtrlAluOp : QPath :=
  .struct "Rv32imSCtrl" [] "aluOp" .hole
    [ ("branchOp", .bits 3), ("useImm", .bool), ("isBranch", .bool), ("isLui", .bool)
    , ("isAuipc", .bool), ("isJal", .bool), ("isJalr", .bool), ("isLoad", .bool)
    , ("isStore", .bool), ("isFence", .bool), ("isEcall", .bool), ("isEbreak", .bool)
    , ("isIllegal", .bool), ("regWe", .bool), ("isMulDiv", .bool), ("mulDivOp", .bits 3) ]
def pSCtrlBrOp : QPath :=
  .struct "Rv32imSCtrl" [("aluOp", .bits 4)] "branchOp" .hole
    [ ("useImm", .bool), ("isBranch", .bool), ("isLui", .bool), ("isAuipc", .bool)
    , ("isJal", .bool), ("isJalr", .bool), ("isLoad", .bool), ("isStore", .bool)
    , ("isFence", .bool), ("isEcall", .bool), ("isEbreak", .bool), ("isIllegal", .bool)
    , ("regWe", .bool), ("isMulDiv", .bool), ("mulDivOp", .bits 3) ]
def pSCtrlUseImm : QPath :=
  .struct "Rv32imSCtrl" [("aluOp", .bits 4), ("branchOp", .bits 3)] "useImm" .hole
    [ ("isBranch", .bool), ("isLui", .bool), ("isAuipc", .bool), ("isJal", .bool)
    , ("isJalr", .bool), ("isLoad", .bool), ("isStore", .bool), ("isFence", .bool)
    , ("isEcall", .bool), ("isEbreak", .bool), ("isIllegal", .bool), ("regWe", .bool)
    , ("isMulDiv", .bool), ("mulDivOp", .bits 3) ]
def pSCtrlIsBranch : QPath :=
  .struct "Rv32imSCtrl"
    [("aluOp", .bits 4), ("branchOp", .bits 3), ("useImm", .bool)] "isBranch" .hole
    [ ("isLui", .bool), ("isAuipc", .bool), ("isJal", .bool), ("isJalr", .bool)
    , ("isLoad", .bool), ("isStore", .bool), ("isFence", .bool), ("isEcall", .bool)
    , ("isEbreak", .bool), ("isIllegal", .bool), ("regWe", .bool)
    , ("isMulDiv", .bool), ("mulDivOp", .bits 3) ]
def pSCtrlIsLui : QPath :=
  .struct "Rv32imSCtrl"
    [("aluOp", .bits 4), ("branchOp", .bits 3), ("useImm", .bool), ("isBranch", .bool)]
    "isLui" .hole
    [ ("isAuipc", .bool), ("isJal", .bool), ("isJalr", .bool), ("isLoad", .bool)
    , ("isStore", .bool), ("isFence", .bool), ("isEcall", .bool), ("isEbreak", .bool)
    , ("isIllegal", .bool), ("regWe", .bool), ("isMulDiv", .bool), ("mulDivOp", .bits 3) ]
def pSCtrlIsAuipc : QPath :=
  .struct "Rv32imSCtrl"
    [ ("aluOp", .bits 4), ("branchOp", .bits 3), ("useImm", .bool)
    , ("isBranch", .bool), ("isLui", .bool) ] "isAuipc" .hole
    [ ("isJal", .bool), ("isJalr", .bool), ("isLoad", .bool), ("isStore", .bool)
    , ("isFence", .bool), ("isEcall", .bool), ("isEbreak", .bool), ("isIllegal", .bool)
    , ("regWe", .bool), ("isMulDiv", .bool), ("mulDivOp", .bits 3) ]
def pSCtrlIsJal : QPath :=
  .struct "Rv32imSCtrl"
    [ ("aluOp", .bits 4), ("branchOp", .bits 3), ("useImm", .bool)
    , ("isBranch", .bool), ("isLui", .bool), ("isAuipc", .bool) ] "isJal" .hole
    [ ("isJalr", .bool), ("isLoad", .bool), ("isStore", .bool), ("isFence", .bool)
    , ("isEcall", .bool), ("isEbreak", .bool), ("isIllegal", .bool), ("regWe", .bool)
    , ("isMulDiv", .bool), ("mulDivOp", .bits 3) ]
def pSCtrlIsJalr : QPath :=
  .struct "Rv32imSCtrl"
    [ ("aluOp", .bits 4), ("branchOp", .bits 3), ("useImm", .bool), ("isBranch", .bool)
    , ("isLui", .bool), ("isAuipc", .bool), ("isJal", .bool) ] "isJalr" .hole
    [ ("isLoad", .bool), ("isStore", .bool), ("isFence", .bool), ("isEcall", .bool)
    , ("isEbreak", .bool), ("isIllegal", .bool), ("regWe", .bool)
    , ("isMulDiv", .bool), ("mulDivOp", .bits 3) ]
def pSCtrlIsLoad : QPath :=
  .struct "Rv32imSCtrl"
    [ ("aluOp", .bits 4), ("branchOp", .bits 3), ("useImm", .bool), ("isBranch", .bool)
    , ("isLui", .bool), ("isAuipc", .bool), ("isJal", .bool), ("isJalr", .bool) ]
    "isLoad" .hole
    [ ("isStore", .bool), ("isFence", .bool), ("isEcall", .bool), ("isEbreak", .bool)
    , ("isIllegal", .bool), ("regWe", .bool), ("isMulDiv", .bool), ("mulDivOp", .bits 3) ]
def pSCtrlIsStore : QPath :=
  .struct "Rv32imSCtrl"
    [ ("aluOp", .bits 4), ("branchOp", .bits 3), ("useImm", .bool), ("isBranch", .bool)
    , ("isLui", .bool), ("isAuipc", .bool), ("isJal", .bool), ("isJalr", .bool)
    , ("isLoad", .bool) ] "isStore" .hole
    [ ("isFence", .bool), ("isEcall", .bool), ("isEbreak", .bool), ("isIllegal", .bool)
    , ("regWe", .bool), ("isMulDiv", .bool), ("mulDivOp", .bits 3) ]
def pSCtrlIsFence : QPath :=
  .struct "Rv32imSCtrl"
    [ ("aluOp", .bits 4), ("branchOp", .bits 3), ("useImm", .bool), ("isBranch", .bool)
    , ("isLui", .bool), ("isAuipc", .bool), ("isJal", .bool), ("isJalr", .bool)
    , ("isLoad", .bool), ("isStore", .bool) ] "isFence" .hole
    [ ("isEcall", .bool), ("isEbreak", .bool), ("isIllegal", .bool), ("regWe", .bool)
    , ("isMulDiv", .bool), ("mulDivOp", .bits 3) ]
def pSCtrlIsEcall : QPath :=
  .struct "Rv32imSCtrl"
    [ ("aluOp", .bits 4), ("branchOp", .bits 3), ("useImm", .bool), ("isBranch", .bool)
    , ("isLui", .bool), ("isAuipc", .bool), ("isJal", .bool), ("isJalr", .bool)
    , ("isLoad", .bool), ("isStore", .bool), ("isFence", .bool) ] "isEcall" .hole
    [ ("isEbreak", .bool), ("isIllegal", .bool), ("regWe", .bool)
    , ("isMulDiv", .bool), ("mulDivOp", .bits 3) ]
def pSCtrlIsEbreak : QPath :=
  .struct "Rv32imSCtrl"
    [ ("aluOp", .bits 4), ("branchOp", .bits 3), ("useImm", .bool), ("isBranch", .bool)
    , ("isLui", .bool), ("isAuipc", .bool), ("isJal", .bool), ("isJalr", .bool)
    , ("isLoad", .bool), ("isStore", .bool), ("isFence", .bool), ("isEcall", .bool) ]
    "isEbreak" .hole
    [("isIllegal", .bool), ("regWe", .bool), ("isMulDiv", .bool), ("mulDivOp", .bits 3)]
def pSCtrlIsIllegal : QPath :=
  .struct "Rv32imSCtrl"
    [ ("aluOp", .bits 4), ("branchOp", .bits 3), ("useImm", .bool), ("isBranch", .bool)
    , ("isLui", .bool), ("isAuipc", .bool), ("isJal", .bool), ("isJalr", .bool)
    , ("isLoad", .bool), ("isStore", .bool), ("isFence", .bool), ("isEcall", .bool)
    , ("isEbreak", .bool) ] "isIllegal" .hole
    [("regWe", .bool), ("isMulDiv", .bool), ("mulDivOp", .bits 3)]
def pSCtrlRegWe : QPath :=
  .struct "Rv32imSCtrl"
    [ ("aluOp", .bits 4), ("branchOp", .bits 3), ("useImm", .bool), ("isBranch", .bool)
    , ("isLui", .bool), ("isAuipc", .bool), ("isJal", .bool), ("isJalr", .bool)
    , ("isLoad", .bool), ("isStore", .bool), ("isFence", .bool), ("isEcall", .bool)
    , ("isEbreak", .bool), ("isIllegal", .bool) ] "regWe" .hole
    [("isMulDiv", .bool), ("mulDivOp", .bits 3)]
def pSCtrlIsMulDiv : QPath :=
  .struct "Rv32imSCtrl"
    [ ("aluOp", .bits 4), ("branchOp", .bits 3), ("useImm", .bool), ("isBranch", .bool)
    , ("isLui", .bool), ("isAuipc", .bool), ("isJal", .bool), ("isJalr", .bool)
    , ("isLoad", .bool), ("isStore", .bool), ("isFence", .bool), ("isEcall", .bool)
    , ("isEbreak", .bool), ("isIllegal", .bool), ("regWe", .bool) ] "isMulDiv" .hole
    [("mulDivOp", .bits 3)]
def pSCtrlMulDivOp : QPath :=
  .struct "Rv32imSCtrl"
    [ ("aluOp", .bits 4), ("branchOp", .bits 3), ("useImm", .bool), ("isBranch", .bool)
    , ("isLui", .bool), ("isAuipc", .bool), ("isJal", .bool), ("isJalr", .bool)
    , ("isLoad", .bool), ("isStore", .bool), ("isFence", .bool), ("isEcall", .bool)
    , ("isEbreak", .bool), ("isIllegal", .bool), ("regWe", .bool), ("isMulDiv", .bool) ]
    "mulDivOp" .hole []

def pSOpsMemF3 : QPath :=
  .struct "Rv32imSOps" [] "memFunct3" .hole
    [("rd", .bits 5), ("rs1", .bits 5), ("rs2", .bits 5), ("imm", .bits 32)]
def pSOpsRd : QPath :=
  .struct "Rv32imSOps" [("memFunct3", .bits 3)] "rd" .hole
    [("rs1", .bits 5), ("rs2", .bits 5), ("imm", .bits 32)]
def pSOpsRs1 : QPath :=
  .struct "Rv32imSOps" [("memFunct3", .bits 3), ("rd", .bits 5)] "rs1" .hole
    [("rs2", .bits 5), ("imm", .bits 32)]
def pSOpsRs2 : QPath :=
  .struct "Rv32imSOps" [("memFunct3", .bits 3), ("rd", .bits 5), ("rs1", .bits 5)] "rs2" .hole
    [("imm", .bits 32)]
def pSOpsImm : QPath :=
  .struct "Rv32imSOps"
    [("memFunct3", .bits 3), ("rd", .bits 5), ("rs1", .bits 5), ("rs2", .bits 5)] "imm" .hole []

/-- Convert Quartz `rv32imStrictDecOutTy.interp` into pure `StrictDecodedRv32im`. -/
def rv32imStrictDecToSpec (v : rv32imStrictDecOutTy.interp) : StrictDecodedRv32im :=
  let c := v.1; let o := v.2.1
  let c4 := c.2.2.2.2; let c8 := c4.2.2.2.2; let c12 := c8.2.2.2.2
  { base :=
      { aluOp := AluOp.ofBv c.1, branchOp := BranchOp.ofBv c.2.1
        useImm := c.2.2.1 != 0#1, isBranch := c.2.2.2.1 != 0#1
        isLui := c4.1 != 0#1, isAuipc := c4.2.1 != 0#1
        isJal := c4.2.2.1 != 0#1, isJalr := c4.2.2.2.1 != 0#1
        isLoad := c8.1 != 0#1, isStore := c8.2.1 != 0#1
        isFence := c8.2.2.1 != 0#1, isEcall := c8.2.2.2.1 != 0#1
        isEbreak := c12.1 != 0#1, isIllegal := c12.2.1 != 0#1, regWe := c12.2.2.1 != 0#1
        memFunct3 := o.1, rd := o.2.1, rs1 := o.2.2.1, rs2 := o.2.2.2.1, imm := o.2.2.2.2.1 }
    isMulDiv := c12.2.2.2.1 != 0#1, mulDivOp := MulDivOp.ofBv c12.2.2.2.2.1 }

/-- Strict combinational Quartz RV32IM control-flag decoder body (`32 → rv32imStrictCtrlTy`). -/
def rv32imStrictCtrlBody {var fn} (instr : QExpr var fn (.bits 32)) :
    QEExpr var fn rv32imStrictCtrlTy :=
  (quartz|
    let iv := $instr
    let opc := iv[6:0]
    let rdF := iv[11:7]
    let f3F := iv[14:12]
    let f7F := iv[31:25]
    $(let f7z := (quartz| f7F == 0x00#7)
      let f7a := (quartz| f7F == 0x20#7)
      let f7za := (quartz| $f7z || $f7a)
      let isOp := (quartz| opc == const(opcOp))
      let isOpI := (quartz| opc == const(opcOpImm))
      let f3_0 := (quartz| f3F == 0#3)
      let f3_1 := (quartz| f3F == 1#3)
      let f3_2 := (quartz| f3F == 2#3)
      let f3_3 := (quartz| f3F == 3#3)
      let f3_4 := (quartz| f3F == 4#3)
      let f3_5 := (quartz| f3F == 5#3)
      let isOpV := (quartz|
        $isOp && ((($f3_0 || $f3_5) && $f7za) || ((~~~$f3_0 && ~~~$f3_5) && $f7z)))
      let isOpIV := (quartz|
        $isOpI && (if $f3_1 then $f7z else if $f3_5 then $f7za else 1#1))
      let isBr := (quartz| ((opc == const(opcBranch)) && ~~~$f3_2) && ~~~$f3_3)
      let isLui := (quartz| opc == const(opcLui))
      let isAuipc := (quartz| opc == const(opcAuipc))
      let isJal := (quartz| opc == const(opcJal))
      let isJalr := (quartz| (opc == const(opcJalr)) && $f3_0)
      let isLoad := (quartz|
        (opc == const(opcLoad)) && ($f3_0 || $f3_1 || $f3_2 || $f3_4 || $f3_5))
      let isStore := (quartz| (opc == const(opcStore)) && ($f3_0 || $f3_1 || $f3_2))
      let isFence := (quartz| (opc == const(opcMiscMem)) && $f3_0)
      let isEcall := (quartz| iv == const(instrEcall))
      let isEbreak := (quartz| iv == const(instrEbreak))
      let isM := (quartz| $isOp && (f7F == const(funct7MulDiv)))
      let isValid := (quartz|
        $isOpV || $isOpIV || $isBr || $isLui || $isAuipc || $isJal ||
        $isJalr || $isLoad || $isStore || $isFence || $isEcall || $isEbreak || $isM)
      let isIll := (quartz| ~~~$isValid)
      let opOrImm := (quartz| $isOpV || $isOpIV)
      let useAlt := (quartz| (($isOpV && $f3_0) || ($opOrImm && $f3_5)) && $f7a)
      let aluOpV := (quartz| if $opOrImm then ($useAlt ++ f3F) else 0#4)
      let brOpV := (quartz| if $isBr then f3F else 0#3)
      let regWeV := (quartz|
        ($opOrImm || $isLui || $isAuipc || $isJal || $isJalr || $isLoad || $isM) &&
        ~~~(rdF == 0#5))
      (quartz|
        { aluOp := $aluOpV, branchOp := $brOpV, useImm := $isOpIV, isBranch := $isBr,
          isLui := $isLui, isAuipc := $isAuipc, isJal := $isJal, isJalr := $isJalr,
          isLoad := $isLoad, isStore := $isStore, isFence := $isFence,
          isEcall := $isEcall, isEbreak := $isEbreak, isIllegal := $isIll,
          regWe := $regWeV, isMulDiv := $isM, mulDivOp := f3F })))

/-- Strict combinational Quartz RV32IM operand/immediate decoder body (`32 → rv32imStrictOpsTy`). -/
def rv32imStrictOpsBody {var fn} (instr : QExpr var fn (.bits 32)) :
    QEExpr var fn rv32imStrictOpsTy :=
  (quartz|
    let iv := $instr
    let opc := iv[6:0]
    let rdF := iv[11:7]
    let f3F := iv[14:12]
    let rs1F := iv[19:15]
    let rs2F := iv[24:20]
    let f7F := iv[31:25]
    $(let f3_0 := (quartz| f3F == 0#3)
      let f3_1 := (quartz| f3F == 1#3)
      let f3_2 := (quartz| f3F == 2#3)
      let f3_3 := (quartz| f3F == 3#3)
      let isLui := (quartz| opc == const(opcLui))
      let isAuipc := (quartz| opc == const(opcAuipc))
      let isJal := (quartz| opc == const(opcJal))
      let isBr := (quartz| ((opc == const(opcBranch)) && ~~~$f3_2) && ~~~$f3_3)
      let isStore := (quartz| (opc == const(opcStore)) && ($f3_0 || $f3_1 || $f3_2))
      let immIExpr := (quartz| sext(32, iv[31:20]))
      let immSExpr := (quartz| sext(32, f7F ++ rdF))
      let immBExpr := (quartz|
        sext(32, ((((iv[31] ++ iv[7]) ++ iv[30:25]) ++ iv[11:8]) ++ 0#1)))
      let immUExpr := (quartz| iv[31:12] ++ 0#12)
      let immJExpr := (quartz|
        sext(32, ((((iv[31] ++ iv[19:12]) ++ iv[20]) ++ iv[30:21]) ++ 0#1)))
      let immV := (quartz|
        if ($isLui || $isAuipc) then $immUExpr
        else if $isJal then $immJExpr
        else if $isBr then $immBExpr
        else if $isStore then $immSExpr
        else $immIExpr)
      (quartz|
        { memFunct3 := f3F, rd := rdF, rs1 := rs1F, rs2 := rs2F, imm := $immV })))

/-- Packable `QFns` package for the strict RV32IM decoder (modular `.letFn` ctrl + ops). -/
def rv32imStrictDecodeFns {var fn} : QFns var fn (.bits 32) rv32imStrictDecOutTy :=
  .letFn "sdec_ctrl" "i" (fun i => rv32imStrictCtrlBody (quartz| i)) fun ctrlFn =>
  .letFn "sdec_ops" "i" (fun i => rv32imStrictOpsBody (quartz| i)) fun opsFn =>
  .retFn "rv32imStrictDecode" "instr" fun instr =>
    (quartz| { ctrl := ctrlFn(instr), ops := opsFn(instr) })

/-- Input port type for the full memory-bus & trap-equipped RV32IM CPU. -/
def rv32imFullInTy : QType :=
  .struct "Rv32imFullIn"
    [("instr", .bits 32), ("memRData", .bits 32), ("rst", .bool), ("clk", .bool)]

def pFullInInstr : QPath :=
  .struct "Rv32imFullIn" [] "instr" .hole
    [("memRData", .bits 32), ("rst", .bool), ("clk", .bool)]
def pFullInMemRData : QPath :=
  .struct "Rv32imFullIn" [("instr", .bits 32)] "memRData" .hole [("rst", .bool), ("clk", .bool)]
def pFullInRst : QPath :=
  .struct "Rv32imFullIn" [("instr", .bits 32), ("memRData", .bits 32)] "rst" .hole [("clk", .bool)]

/-- Construct an `rv32imFullInTy.interp` input value. -/
def mkFullIn (instr memRData : BitVec 32) (rst : Bool) : rv32imFullInTy.interp :=
  (instr, memRData, BitVec.ofBool rst, 0#1, ())

/-- Architectural state type for `rv32imFullCore` (32 GPRs + PC + trap CSRs). -/
def rv32imFullStateTy : QType :=
  .struct "Rv32imFullState"
    [ ("regs", .array (.bits 32) 32), ("pc", .bits 32), ("mtvec", .bits 32)
    , ("mepc", .bits 32), ("mcause", .bits 4), ("mtval", .bits 32), ("trapped", .bool) ]

def pFStRegs : QPath :=
  .struct "Rv32imFullState" [] "regs" .hole
    [ ("pc", .bits 32), ("mtvec", .bits 32), ("mepc", .bits 32)
    , ("mcause", .bits 4), ("mtval", .bits 32), ("trapped", .bool) ]
def pFStRegElem : QPath :=
  .struct "Rv32imFullState" [] "regs" (.array 32 .hole 5)
    [ ("pc", .bits 32), ("mtvec", .bits 32), ("mepc", .bits 32)
    , ("mcause", .bits 4), ("mtval", .bits 32), ("trapped", .bool) ]
def pFStPc : QPath :=
  .struct "Rv32imFullState" [("regs", .array (.bits 32) 32)] "pc" .hole
    [ ("mtvec", .bits 32), ("mepc", .bits 32), ("mcause", .bits 4)
    , ("mtval", .bits 32), ("trapped", .bool) ]
def pFStMtvec : QPath :=
  .struct "Rv32imFullState" [("regs", .array (.bits 32) 32), ("pc", .bits 32)] "mtvec" .hole
    [("mepc", .bits 32), ("mcause", .bits 4), ("mtval", .bits 32), ("trapped", .bool)]
def pFStMepc : QPath :=
  .struct "Rv32imFullState"
    [("regs", .array (.bits 32) 32), ("pc", .bits 32), ("mtvec", .bits 32)] "mepc" .hole
    [("mcause", .bits 4), ("mtval", .bits 32), ("trapped", .bool)]
def pFStMcause : QPath :=
  .struct "Rv32imFullState"
    [("regs", .array (.bits 32) 32), ("pc", .bits 32), ("mtvec", .bits 32), ("mepc", .bits 32)]
    "mcause" .hole [("mtval", .bits 32), ("trapped", .bool)]
def pFStMtval : QPath :=
  .struct "Rv32imFullState"
    [ ("regs", .array (.bits 32) 32), ("pc", .bits 32), ("mtvec", .bits 32)
    , ("mepc", .bits 32), ("mcause", .bits 4) ] "mtval" .hole [("trapped", .bool)]
def pFStTrapped : QPath :=
  .struct "Rv32imFullState"
    [ ("regs", .array (.bits 32) 32), ("pc", .bits 32), ("mtvec", .bits 32)
    , ("mepc", .bits 32), ("mcause", .bits 4), ("mtval", .bits 32) ] "trapped" .hole []

/-- Memory-bus and trap side-band output sub-struct for `rv32imFullCore`. -/
def rv32imMemTrapOutTy : QType :=
  .struct "Rv32imMemTrap"
    [ ("memReq", .bool), ("memWe", .bool), ("memAddr", .bits 32), ("memWData", .bits 32)
    , ("memWidth", .bits 2), ("trap", .bool), ("trapCause", .bits 4), ("trapVal", .bits 32) ]

def pMTMemReq : QPath :=
  .struct "Rv32imMemTrap" [] "memReq" .hole
    [ ("memWe", .bool), ("memAddr", .bits 32), ("memWData", .bits 32)
    , ("memWidth", .bits 2), ("trap", .bool), ("trapCause", .bits 4), ("trapVal", .bits 32) ]
def pMTMemWe : QPath :=
  .struct "Rv32imMemTrap" [("memReq", .bool)] "memWe" .hole
    [ ("memAddr", .bits 32), ("memWData", .bits 32), ("memWidth", .bits 2)
    , ("trap", .bool), ("trapCause", .bits 4), ("trapVal", .bits 32) ]
def pMTMemAddr : QPath :=
  .struct "Rv32imMemTrap" [("memReq", .bool), ("memWe", .bool)] "memAddr" .hole
    [("memWData", .bits 32), ("memWidth", .bits 2), ("trap", .bool),
     ("trapCause", .bits 4), ("trapVal", .bits 32)]
def pMTMemWData : QPath :=
  .struct "Rv32imMemTrap"
    [("memReq", .bool), ("memWe", .bool), ("memAddr", .bits 32)] "memWData" .hole
    [("memWidth", .bits 2), ("trap", .bool), ("trapCause", .bits 4), ("trapVal", .bits 32)]
def pMTMemWidth : QPath :=
  .struct "Rv32imMemTrap"
    [("memReq", .bool), ("memWe", .bool), ("memAddr", .bits 32), ("memWData", .bits 32)]
    "memWidth" .hole [("trap", .bool), ("trapCause", .bits 4), ("trapVal", .bits 32)]
def pMTTrap : QPath :=
  .struct "Rv32imMemTrap"
    [ ("memReq", .bool), ("memWe", .bool), ("memAddr", .bits 32)
    , ("memWData", .bits 32), ("memWidth", .bits 2) ] "trap" .hole
    [("trapCause", .bits 4), ("trapVal", .bits 32)]
def pMTTrapCause : QPath :=
  .struct "Rv32imMemTrap"
    [ ("memReq", .bool), ("memWe", .bool), ("memAddr", .bits 32)
    , ("memWData", .bits 32), ("memWidth", .bits 2), ("trap", .bool) ] "trapCause" .hole
    [("trapVal", .bits 32)]
def pMTTrapVal : QPath :=
  .struct "Rv32imMemTrap"
    [ ("memReq", .bool), ("memWe", .bool), ("memAddr", .bits 32)
    , ("memWData", .bits 32), ("memWidth", .bits 2), ("trap", .bool)
    , ("trapCause", .bits 4) ] "trapVal" .hole []

/-- Complete output port type for `rv32imFullCore` (base core outputs + memory/trap bus). -/
def rv32imFullOutTy : QType :=
  .struct "Rv32imFullOut" [("core", rv32iCoreOutTy), ("bus", rv32imMemTrapOutTy)]

def pFOutCore : QPath :=
  .struct "Rv32imFullOut" [] "core" .hole [("bus", rv32imMemTrapOutTy)]
def pFOutBus : QPath :=
  .struct "Rv32imFullOut" [("core", rv32iCoreOutTy)] "bus" .hole []

/-- Convert `rv32imFullStateTy.interp` + external memory `mem` into `Rv32FullState`. -/
def fullStateToSpec (st : rv32imFullStateTy.interp) (mem : Mem32) : Rv32FullState :=
  let t := st.2.2.2
  { pc := st.2.1, regs := fun i => st.1.getD 0#32 i.val, mem := mem, mtvec := st.2.2.1
    mepc := t.1, mcause := t.2.1, mtval := t.2.2.1, trapped := t.2.2.2.1 != 0#1 }

/-- Convert `Rv32FullState` into `rv32imFullStateTy.interp`. -/
def specToFullState (s : Rv32FullState) : rv32imFullStateTy.interp :=
  (QVec.ofFn s.regs, s.pc, s.mtvec, s.mepc, s.mcause, s.mtval, BitVec.ofBool s.trapped, ())

/-- Convert `rv32imFullOutTy.interp` into pure `Rv32FullOut`. -/
def fullOutToSpec (o : rv32imFullOutTy.interp) : Rv32FullOut :=
  let baseO := coreOutToSpec o.1; let b := o.2.1; let b4 := b.2.2.2.2
  { pc := baseO.pc, nextPc := baseO.nextPc, aluOut := baseO.aluOut, wbData := baseO.wbData
    wbWe := baseO.wbWe, wbRd := baseO.wbRd, branchTaken := baseO.branchTaken
    memReq := b.1 != 0#1, memWe := b.2.1 != 0#1, memAddr := b.2.2.1, memWData := b.2.2.2.1
    memWidth := b4.1, trap := b4.2.1 != 0#1, trapCause := b4.2.2.1, trapVal := b4.2.2.2.1 }

/-- Apply a hardware memory-bus write driven by `o : Rv32FullOut` to external memory `mem`. -/
def applyMemBusWrite (mem : Mem32) (o : Rv32FullOut) : Mem32 :=
  if o.memWe then memStoreWrite mem o.memWidth o.memAddr o.memWData else mem

/-- Hardware `memLoadExtract` circuit formatting a 32-bit `memRData` word per `funct3`. -/
def qMemLoadExtract {var fn} (f3 : QExpr var fn (.bits 3)) (w : QExpr var fn (.bits 32)) :
    QExpr var fn (.bits 32) :=
  (quartz|
    match $f3 with
    | 0#3 => sext(32, $w[7:0])
    | 1#3 => sext(32, $w[15:0])
    | 4#3 => zext(32, $w[7:0])
    | 5#3 => zext(32, $w[15:0])
    | _ => $w)

/-- Hardware natural-alignment checker matching `Rv32iSpec.memAddrMisaligned`. -/
def qMemAddrMisaligned {var fn} (width : QExpr var fn (.bits 2)) (addr : QExpr var fn (.bits 32)) :
    QExpr var fn .bool :=
  (quartz|
    (($width == 1#2) && ~~~($addr[0] == 0#1)) ||
    (($width == 2#2) && ~~~($addr[1:0] == 0#2)))

/-- Hardware `rv32imMemTrapOutTy` builder. -/
def qMkMemTrapOut {var fn}
    (memReq memWe : QExpr var fn .bool) (memAddr memWData : QExpr var fn (.bits 32))
    (memWidth : QExpr var fn (.bits 2)) (trap : QExpr var fn .bool)
    (trapCause : QExpr var fn (.bits 4)) (trapVal : QExpr var fn (.bits 32)) :
    QEExpr var fn rv32imMemTrapOutTy :=
  (quartz|
    { memReq := $memReq, memWe := $memWe, memAddr := $memAddr, memWData := $memWData,
      memWidth := $memWidth, trap := $trap, trapCause := $trapCause, trapVal := $trapVal })

/-- Input bundle for the modular RV32IM trap detection subunit `rv32imTrapBody`. -/
def rv32imTrapInTy : QType :=
  .struct "Rv32imTrapIn"
    [ ("pc", .bits 32), ("instr", .bits 32), ("memAddr", .bits 32), ("rawNextPc", .bits 32)
    , ("memWidth", .bits 2), ("isIll", .bool), ("isEcall", .bool), ("isEbreak", .bool)
    , ("isLoad", .bool), ("isStore", .bool), ("isJumpOrBr", .bool) ]

/-- Output bundle for `rv32imTrapBody`: `(trap, trapCause[3:0], trapVal[31:0])`. -/
def rv32imTrapOutTy : QType :=
  .struct "Rv32imTrapOut"
    [("trap", .bool), ("trapCause", .bits 4), ("trapVal", .bits 32)]

def pTInPc : QPath :=
  .struct "Rv32imTrapIn" [] "pc" .hole
    [ ("instr", .bits 32), ("memAddr", .bits 32), ("rawNextPc", .bits 32), ("memWidth", .bits 2)
    , ("isIll", .bool), ("isEcall", .bool), ("isEbreak", .bool), ("isLoad", .bool)
    , ("isStore", .bool), ("isJumpOrBr", .bool) ]
def pTInInstr : QPath :=
  .struct "Rv32imTrapIn" [("pc", .bits 32)] "instr" .hole
    [ ("memAddr", .bits 32), ("rawNextPc", .bits 32), ("memWidth", .bits 2), ("isIll", .bool)
    , ("isEcall", .bool), ("isEbreak", .bool), ("isLoad", .bool), ("isStore", .bool)
    , ("isJumpOrBr", .bool) ]
def pTInMemAddr : QPath :=
  .struct "Rv32imTrapIn" [("pc", .bits 32), ("instr", .bits 32)] "memAddr" .hole
    [ ("rawNextPc", .bits 32), ("memWidth", .bits 2), ("isIll", .bool), ("isEcall", .bool)
    , ("isEbreak", .bool), ("isLoad", .bool), ("isStore", .bool), ("isJumpOrBr", .bool) ]
def pTInRawNextPc : QPath :=
  .struct "Rv32imTrapIn" [("pc", .bits 32), ("instr", .bits 32), ("memAddr", .bits 32)]
    "rawNextPc" .hole
    [ ("memWidth", .bits 2), ("isIll", .bool), ("isEcall", .bool), ("isEbreak", .bool)
    , ("isLoad", .bool), ("isStore", .bool), ("isJumpOrBr", .bool) ]
def pTInMemWidth : QPath :=
  .struct "Rv32imTrapIn"
    [("pc", .bits 32), ("instr", .bits 32), ("memAddr", .bits 32), ("rawNextPc", .bits 32)]
    "memWidth" .hole
    [ ("isIll", .bool), ("isEcall", .bool), ("isEbreak", .bool), ("isLoad", .bool)
    , ("isStore", .bool), ("isJumpOrBr", .bool) ]
def pTInIsIll : QPath :=
  .struct "Rv32imTrapIn"
    [ ("pc", .bits 32), ("instr", .bits 32), ("memAddr", .bits 32)
    , ("rawNextPc", .bits 32), ("memWidth", .bits 2) ] "isIll" .hole
    [ ("isEcall", .bool), ("isEbreak", .bool), ("isLoad", .bool), ("isStore", .bool)
    , ("isJumpOrBr", .bool) ]
def pTInIsEcall : QPath :=
  .struct "Rv32imTrapIn"
    [ ("pc", .bits 32), ("instr", .bits 32), ("memAddr", .bits 32), ("rawNextPc", .bits 32)
    , ("memWidth", .bits 2), ("isIll", .bool) ] "isEcall" .hole
    [("isEbreak", .bool), ("isLoad", .bool), ("isStore", .bool), ("isJumpOrBr", .bool)]
def pTInIsEbreak : QPath :=
  .struct "Rv32imTrapIn"
    [ ("pc", .bits 32), ("instr", .bits 32), ("memAddr", .bits 32), ("rawNextPc", .bits 32)
    , ("memWidth", .bits 2), ("isIll", .bool), ("isEcall", .bool) ] "isEbreak" .hole
    [("isLoad", .bool), ("isStore", .bool), ("isJumpOrBr", .bool)]
def pTInIsLoad : QPath :=
  .struct "Rv32imTrapIn"
    [ ("pc", .bits 32), ("instr", .bits 32), ("memAddr", .bits 32), ("rawNextPc", .bits 32)
    , ("memWidth", .bits 2), ("isIll", .bool), ("isEcall", .bool), ("isEbreak", .bool) ]
    "isLoad" .hole [("isStore", .bool), ("isJumpOrBr", .bool)]
def pTInIsStore : QPath :=
  .struct "Rv32imTrapIn"
    [ ("pc", .bits 32), ("instr", .bits 32), ("memAddr", .bits 32), ("rawNextPc", .bits 32)
    , ("memWidth", .bits 2), ("isIll", .bool), ("isEcall", .bool), ("isEbreak", .bool)
    , ("isLoad", .bool) ] "isStore" .hole [("isJumpOrBr", .bool)]
def pTInIsJumpOrBr : QPath :=
  .struct "Rv32imTrapIn"
    [ ("pc", .bits 32), ("instr", .bits 32), ("memAddr", .bits 32), ("rawNextPc", .bits 32)
    , ("memWidth", .bits 2), ("isIll", .bool), ("isEcall", .bool), ("isEbreak", .bool)
    , ("isLoad", .bool), ("isStore", .bool) ] "isJumpOrBr" .hole []

def pTOutTrap : QPath :=
  .struct "Rv32imTrapOut" [] "trap" .hole [("trapCause", .bits 4), ("trapVal", .bits 32)]
def pTOutCause : QPath :=
  .struct "Rv32imTrapOut" [("trap", .bool)] "trapCause" .hole [("trapVal", .bits 32)]
def pTOutVal : QPath :=
  .struct "Rv32imTrapOut" [("trap", .bool), ("trapCause", .bits 4)] "trapVal" .hole []

/-- Modular RV32IM precise trap priority encoder (`rv32imTrapInTy → rv32imTrapOutTy`). -/
def rv32imTrapBody {var fn} (ti : var rv32imTrapInTy) : QEExpr var fn rv32imTrapOutTy :=
  (quartz|
    let pcMis := ~~~(ti.pc[1:0] == 0#2)
    let addrMis := $(qMemAddrMisaligned (quartz| ti.memWidth) (quartz| ti.memAddr))
    let loadMis := ti.isLoad && addrMis
    let storeMis := ti.isStore && addrMis
    let tgtMis := ti.isJumpOrBr && ~~~(ti.rawNextPc[1:0] == 0#2)
    $(let trapRaw := (quartz|
        pcMis || ti.isIll || ti.isEcall || ti.isEbreak || loadMis || storeMis || tgtMis)
      let cMis : QExpr var fn (.bits 4) := (quartz| const(mcauseInstrAddrMisaligned))
      let cIll : QExpr var fn (.bits 4) := (quartz| const(mcauseIllegalInstr))
      let cEcall : QExpr var fn (.bits 4) := (quartz| const(mcauseEcallM))
      let cEbreak : QExpr var fn (.bits 4) := (quartz| const(mcauseBreakpoint))
      let cLoad : QExpr var fn (.bits 4) := (quartz| const(mcauseLoadAddrMisaligned))
      let cStore : QExpr var fn (.bits 4) := (quartz| const(mcauseStoreAddrMisaligned))
      let trapCause : QExpr var fn (.bits 4) := (quartz|
        if pcMis then $cMis
        else if ti.isIll then $cIll
        else if ti.isEcall then $cEcall
        else if ti.isEbreak then $cEbreak
        else if loadMis then $cLoad
        else if storeMis then $cStore
        else if tgtMis then $cMis
        else 0#4)
      let trapVal : QExpr var fn (.bits 32) := (quartz|
        if pcMis then ti.pc
        else if ti.isIll then ti.instr
        else if ti.isEcall then 0#32
        else if ti.isEbreak then ti.pc
        else if (loadMis || storeMis) then ti.memAddr
        else if tgtMis then ti.rawNextPc
        else 0#32)
      (quartz| { trap := $trapRaw, trapCause := $trapCause, trapVal := $trapVal })))

/-- Pack `rv32imTrapInTy` fields. -/
def qMkTrapIn {var fn}
    (pc instr memAddr rawNextPc : QExpr var fn (.bits 32))
    (memWidth : QExpr var fn (.bits 2))
    (isIll isEcall isEbreak isLoad isStore isJumpOrBr : QExpr var fn .bool) :
    QEExpr var fn rv32imTrapInTy :=
  (quartz|
    { pc := $pc, instr := $instr, memAddr := $memAddr, rawNextPc := $rawNextPc,
      memWidth := $memWidth, isIll := $isIll, isEcall := $isEcall, isEbreak := $isEbreak,
      isLoad := $isLoad, isStore := $isStore, isJumpOrBr := $isJumpOrBr })

/-- Full strict memory-bus & trap-equipped RV32IM single-cycle execution body (shallow PHOAS
depth via modular `ctrlFn`/`opsFn`/`aluFn`/`brFn`/`mulDivFn`/`trapFn` helpers). -/
def rv32imFullExecStepBody {var fn}
    (st : var rv32imFullStateTy) (rst : var .bool)
    (instr memRData : var (.bits 32))
    (ctrlFn : fn (.bits 32) rv32imStrictCtrlTy)
    (opsFn : fn (.bits 32) rv32imStrictOpsTy)
    (aluFn : fn (.pair (.bits 4) (.pair (.bits 32) (.bits 32))) (.bits 32))
    (brFn : fn (.pair (.bits 3) (.pair (.bits 32) (.bits 32))) .bool)
    (mulDivFn : fn (.pair (.bits 3) (.pair (.bits 32) (.bits 32))) (.bits 32))
    (trapFn : fn rv32imTrapInTy rv32imTrapOutTy) :
    QEExpr var fn (.pair rv32imFullStateTy rv32imFullOutTy) :=
  (quartz|
    let pc := st.pc
    let regs := st.regs
    let ctrl := ctrlFn(instr)
    let ops := opsFn(instr)
    let rs1 := ops.rs1
    let rs2 := ops.rs2
    let rd := ops.rd
    let imm := ops.imm
    let rv1 := $(qReadRegFwd32 regs rs1 (quartz| 0#1) (quartz| 0#5) (quartz| 0#32))
    let rv2 := $(qReadRegFwd32 regs rs2 (quartz| 0#1) (quartz| 0#5) (quartz| 0#32))
    $(let opB := (quartz| if ctrl.useImm then imm else rv2)
      let aluOut := (quartz| aluFn(ctrl.aluOp, rv1, $opB))
      let mdOut := (quartz| mulDivFn(ctrl.mulDivOp, rv1, rv2))
      let brCond := (quartz| brFn(ctrl.branchOp, rv1, rv2))
      let pc4 := (quartz| pc + 4#32)
      let pcImm := (quartz| pc + imm)
      let memAddr := (quartz| rv1 + imm)
      let memF3 := (quartz| ops.memFunct3)
      let memWidth := (quartz| $memF3[1:0])
      let jalrTgt := (quartz| $memAddr &&& 0xFFFFFFFE#32)
      (quartz|
        let execRes := if ctrl.isMulDiv then $mdOut else $aluOut
        let brTakenRaw := ctrl.isBranch && $brCond
        let rawNextPc :=
          if ctrl.isJal then $pcImm
          else if ctrl.isJalr then $jalrTgt
          else if brTakenRaw then $pcImm
          else $pc4
        $(let isJumpOrBr := (quartz| ctrl.isJal || ctrl.isJalr || brTakenRaw)
          (quartz|
            let trapIn := $(qMkTrapIn (quartz| pc) (quartz| instr) memAddr
              (quartz| rawNextPc) memWidth (quartz| ctrl.isIllegal) (quartz| ctrl.isEcall)
              (quartz| ctrl.isEbreak) (quartz| ctrl.isLoad) (quartz| ctrl.isStore) isJumpOrBr)
            let trOut := trapFn(trapIn)
            $(let trapRaw := (quartz| trOut.trap)
              let trapCauseRaw := (quartz| trOut.trapCause)
              let trapValRaw := (quartz| trOut.trapVal)
              let loadData := (quartz| $(qMemLoadExtract memF3 (quartz| memRData)))
              let notTrap := (quartz| ~~~$trapRaw)
              let effMemReq := (quartz| $notTrap && (ctrl.isLoad || ctrl.isStore))
              let effMemWe := (quartz| $notTrap && ctrl.isStore)
              let effBrTaken := (quartz| $notTrap && brTakenRaw)
              let mtvec := (quartz| st.mtvec)
              let nextPcStep := (quartz| if $trapRaw then $mtvec else rawNextPc)
              let nextMepc := (quartz| if $trapRaw then pc else st.mepc)
              let nextMcause := (quartz| if $trapRaw then $trapCauseRaw else st.mcause)
              let nextMtval := (quartz| if $trapRaw then $trapValRaw else st.mtval)
              (quartz|
                let wbDataStep :=
                  if ctrl.isLui then imm
                  else if ctrl.isAuipc then $pcImm
                  else if (ctrl.isJal || ctrl.isJalr) then $pc4
                  else if ctrl.isLoad then $loadData
                  else execRes
                let effRegWe := $notTrap && ctrl.regWe
                let stNext :=
                  if rst then { const(rv32imFullStateTy.default) with mtvec := $mtvec }
                  else
                    let st1 := { st with pc := $nextPcStep, mepc := $nextMepc,
                      mcause := $nextMcause, mtval := $nextMtval, trapped := $trapRaw }
                    if effRegWe then
                      let regs1 := st1.regs[rd := wbDataStep]
                      { st1 with regs := regs1 }
                    else st1
                let coreOut := $(qMkCoreOut32
                  (quartz| if rst then 0#32 else execRes)
                  (quartz| if rst then 0#32 else wbDataStep)
                  (quartz| if rst then 0#32 else $nextPcStep)
                  (quartz| pc)
                  (quartz| if rst then 0#1 else $effBrTaken)
                  (quartz| if rst then 0#5 else rd)
                  (quartz| if rst then 0#1 else effRegWe))
                let busOut := $(qMkMemTrapOut
                  (quartz| if rst then 0#1 else $effMemReq)
                  (quartz| if rst then 0#1 else $effMemWe)
                  (quartz| if rst then 0#32 else $memAddr)
                  (quartz| if rst then 0#32 else rv2)
                  (quartz| if rst then 0#2 else $memWidth)
                  (quartz| if rst then 0#1 else $trapRaw)
                  (quartz| if rst then 0#4 else $trapCauseRaw)
                  (quartz| if rst then 0#32 else $trapValRaw))
                let outV : rv32imFullOutTy := { core := coreOut, bus := busOut }
                (stNext, outV))))))))

/-- Synchronous all-zero reset tree for `rv32imFullCore`. -/
def rv32imFullReset : QResetTree rv32imFullStateTy :=
  .struct "Rv32imFullState"
    (.cons (.array (qResetArrayReplicate (.det (t := .bits 32) 0#32) 32))
      (.cons (.det (t := .bits 32) 0#32)
        (.cons (.det (t := .bits 32) 0#32)
          (.cons (.det (t := .bits 32) 0#32)
            (.cons (.det (t := .bits 4) 0#4)
              (.cons (.det (t := .bits 32) 0#32)
                (.cons (.det (t := .bool) 0#1) .nil)))))))

/-- Safety monitor (`bad`) asserting `x0 != 0` on `rv32imFullCore`. -/
def rv32imFullBadX0 (var : QType → Type) (fn : QType → QType → Type) :
    QFns var fn (.pair rv32imFullStateTy rv32imFullInTy) .bool :=
  .retFn "rv32im_full_bad_x0" "si" fun si =>
    (quartz|
      let st := si.1
      let x0 := st.regs[0#5]
      ~~~(x0 == 0#32))

/-- Next-state + output `QFns` for the full memory-bus & trap-equipped RV32IM CPU. -/
def rv32imFullCoreStep (var : QType → Type) (fn : QType → QType → Type) :
    QFns var fn (.pair rv32imFullStateTy rv32imFullInTy)
      (.pair rv32imFullStateTy rv32imFullOutTy) :=
  .letFn "sdec_ctrl" "i" (fun i => rv32imStrictCtrlBody (quartz| i)) fun ctrlFn =>
  .letFn "sdec_ops" "i" (fun i => rv32imStrictOpsBody (quartz| i)) fun opsFn =>
  .letFn "alu" "ai" (fun (ai : var (.pair (.bits 4) (.pair (.bits 32) (.bits 32)))) =>
    rv32iAluBody (quartz| ai.1) (quartz| ai.2.1) (quartz| ai.2.2))
    fun aluFn =>
  .letFn "br" "bi" (fun (bi : var (.pair (.bits 3) (.pair (.bits 32) (.bits 32)))) =>
    rv32iBranchBody (quartz| bi.1) (quartz| bi.2.1) (quartz| bi.2.2))
    fun brFn =>
  .letFn "muldiv" "mdi" (fun (mdi : var (.pair (.bits 3) (.pair (.bits 32) (.bits 32)))) =>
    rv32imMulDivBody (quartz| mdi.1) (quartz| mdi.2.1) (quartz| mdi.2.2))
    fun mulDivFn =>
  .letFn "trapu" "ti" (fun ti => rv32imTrapBody ti) fun trapFn =>
  .retFn "rv32im_full_core_step" "si" fun si =>
    (quartz|
      let st := si.1
      let inp := si.2
      let rst := inp.rst
      let instr := inp.instr
      let memRData := inp.memRData
      $(rv32imFullExecStepBody st rst instr memRData
        ctrlFn opsFn aluFn brFn mulDivFn trapFn))

/-- Full strict memory-bus & trap-equipped 32-register RV32IM Quartz `QSeqModule`. -/
def rv32imFullCore : QSeqModule rv32imFullInTy rv32imFullStateTy rv32imFullOutTy where
  name := "Rv32imFullCore"
  initState := rv32imFullReset
  step := rv32imFullCoreStep
  bads := [rv32imFullBadX0]

/-- Flattened silicon-ready `WordModule` netlist for `rv32imStrictDecodeFns`. -/
def rv32imStrictDecodeWordNetlist : WordModule [32] [] [rv32imStrictDecOutTy.size] :=
  flattenQFns (fun _ _ => rv32imStrictDecodeFns)

/-- Flattened silicon-ready sequential `WordModule` netlist for `rv32imFullCore`. -/
def rv32imFullCoreWordNetlist :
    WordModule [rv32imFullInTy.size] [rv32imFullStateTy.size] [rv32imFullOutTy.size] :=
  flattenQSeq rv32imFullCore

end

public section

/-! ## 5. Well-Formedness & Decoder Equivalence Theorems (`<= std3`) -/

theorem rv32imMDecOutTy_wf : rv32imMDecOutTy.wf = true := rfl
theorem rv32imDecOutTy_wf : rv32imDecOutTy.wf = true := rfl

theorem rv32imMDecFns_wf : QFns.Wf (fun _ _ => rv32imMDecFns) :=
  QFns.wf_of_roundtrip _ fun _ _ => rfl

theorem rv32imDecodeFns_wf : QFns.Wf (fun _ _ => rv32imDecodeFns) :=
  QFns.wf_of_roundtrip _ fun _ _ => rfl

private theorem letFn_closed {var1 var2 : QType → Type} {fn1 fn2 : QType → QType → Type}
    {Γf : QFnCtx fn1 fn2} {fa fb a b : QType} (fnH argH : String)
    (body : ∀ var fn, var fa → QEExpr var fn fb)
    (hb : ∀ var fn x,
      (FlatQEExpr.ofPhoas 1 0 (body QLevelVar QLevelFn 0)).toPhoas
        (var := var) (fn := fn) [⟨fa, x⟩] [] = body var fn x)
    {c1 : fn1 fa fb → QFns var1 fn1 a b} {c2 : fn2 fa fb → QFns var2 fn2 a b}
    (hc : ∀ f1 f2, QFnsRel (⟨(fa, fb), (f1, f2)⟩ :: Γf) (c1 f1) (c2 f2)) :
    QFnsRel Γf (.letFn fnH argH (body var1 fn1) c1) (.letFn fnH argH (body var2 fn2) c2) :=
  .letFn fnH argH (fun x1 x2 => by
    rw [← hb var1 fn1 x1, ← hb var2 fn2 x2]
    exact (FlatQEExpr.toPhoas_rel (.cons .nil) .nil _).mono
      (fun _ h => h) (fun _ h => nomatch h)) hc

private theorem muldiv_letFn_rel {var1 var2 : QType → Type} {fn1 fn2 : QType → QType → Type}
    {Γf : QFnCtx fn1 fn2} {a b : QType}
    {c1 : fn1 (.pair (.bits 3) (.pair (.bits 32) (.bits 32))) (.bits 32) → QFns var1 fn1 a b}
    {c2 : fn2 (.pair (.bits 3) (.pair (.bits 32) (.bits 32))) (.bits 32) → QFns var2 fn2 a b}
    (hc : ∀ f1 f2,
      QFnsRel (⟨(.pair (.bits 3) (.pair (.bits 32) (.bits 32)), .bits 32), (f1, f2)⟩ :: Γf)
        (c1 f1) (c2 f2)) :
    QFnsRel Γf
      (.letFn "muldiv" "mdi" (fun mdi =>
        rv32imMulDivBody (quartz| mdi.1) (quartz| mdi.2.1) (quartz| mdi.2.2)) c1)
      (.letFn "muldiv" "mdi" (fun mdi =>
        rv32imMulDivBody (quartz| mdi.1) (quartz| mdi.2.1) (quartz| mdi.2.2)) c2) :=
  .letFn _ _ (fun _ _ => rv32imMulDivBody_rel (.get _ (.var (.head _)) (.const _))
    (.get _ (.get _ (.var (.head _)) (.const _)) (.const _))
    (.get _ (.get _ (.var (.head _)) (.const _)) (.const _))) hc

theorem rv32imCore_wf : rv32imCore.Wf :=
  ⟨fun _ _ _ _ =>
    letFn_closed _ _ (fun _ _ i => rv32iDecodeBody (quartz| i)) (fun _ _ _ => rfl) fun _ _ =>
    letFn_closed _ _ (fun _ _ mi => rv32imMDecBody (quartz| mi)) (fun _ _ _ => rfl) fun _ _ =>
    letFn_closed _ _ (fun _ _ ai => rv32iAluBody (quartz| ai.1) (quartz| ai.2.1) (quartz| ai.2.2))
      (fun _ _ _ => rfl) fun _ _ =>
    letFn_closed _ _ (fun _ _ b => rv32iBranchBody (quartz| b.1) (quartz| b.2.1) (quartz| b.2.2))
      (fun _ _ _ => rfl) fun _ _ =>
    muldiv_letFn_rel fun _ _ =>
      QFnsRel.of_roundtrip (.cons (.cons (.cons (.cons (.cons .nil)))))
        (.retFn "rv32im_core_step" "si"
          fun (si : QLevelVar (.pair rv32iCoreStateTy rv32iCoreInTy)) =>
          (quartz|
            let st := si.1; let inp := si.2; let rst := inp.rst; let instr := inp.instr
            $(rv32imExecStepBody (var := QLevelVar) (fn := QLevelFn) st rst instr
              (quartz| 0#1) (quartz| 0#5) (quartz| 0#32) 0 1 2 3 4))) rfl rfl,
    QSeqModule.wf_bads_cons (QFns.wf_of_roundtrip _ fun _ _ => rfl) QSeqModule.wf_bads_nil⟩

theorem rv32imFwdCore_wf : rv32imFwdCore.Wf :=
  ⟨fun _ _ _ _ =>
    letFn_closed _ _ (fun _ _ i => rv32iDecodeBody (quartz| i)) (fun _ _ _ => rfl) fun _ _ =>
    letFn_closed _ _ (fun _ _ mi => rv32imMDecBody (quartz| mi)) (fun _ _ _ => rfl) fun _ _ =>
    letFn_closed _ _ (fun _ _ ai => rv32iAluBody (quartz| ai.1) (quartz| ai.2.1) (quartz| ai.2.2))
      (fun _ _ _ => rfl) fun _ _ =>
    letFn_closed _ _ (fun _ _ b => rv32iBranchBody (quartz| b.1) (quartz| b.2.1) (quartz| b.2.2))
      (fun _ _ _ => rfl) fun _ _ =>
    muldiv_letFn_rel fun _ _ =>
      QFnsRel.of_roundtrip (.cons (.cons (.cons (.cons (.cons .nil)))))
        (.retFn "rv32im_fwd_core_step" "si"
          fun (si : QLevelVar (.pair rv32iCoreStateTy rv32iFwdInTy)) =>
          (quartz|
            let st := si.1; let inp := si.2; let rst := inp.rst; let instr := inp.instr
            $(rv32imExecStepBody (var := QLevelVar) (fn := QLevelFn) st rst instr
              (quartz| inp.fwdWe) (quartz| inp.fwdRd) (quartz| inp.fwdData) 0 1 2 3 4))) rfl rfl,
    QSeqModule.wf_bads_cons (QFns.wf_of_roundtrip _ fun _ _ => rfl) QSeqModule.wf_bads_nil⟩

theorem rv32imMDecWordNetlist_wf : rv32imMDecWordNetlist.checkWf = true :=
  flattenQFns_checkWf (fun _ _ => rv32imMDecFns) rv32imMDecFns_wf

theorem rv32imDecodeWordNetlist_wf : rv32imDecodeWordNetlist.checkWf = true :=
  flattenQFns_checkWf (fun _ _ => rv32imDecodeFns) rv32imDecodeFns_wf

theorem rv32imMulDivWordNetlist_wf : rv32imMulDivWordNetlist.checkWf = true :=
  flattenQFns_checkWf (fun _ _ => rv32imMulDivFns) rv32imMulDivFns_wf

theorem rv32imCoreWordNetlist_wf : rv32imCoreWordNetlist.checkWf = true :=
  flattenQSeq_checkWf rv32imCore rv32imCore_wf

theorem rv32imFwdCoreWordNetlist_wf : rv32imFwdCoreWordNetlist.checkWf = true :=
  flattenQSeq_checkWf rv32imFwdCore rv32imFwdCore_wf

theorem rv32imMDecBody_equiv_spec (instr : BitVec 32) :
    rv32imMDecToSpec ((rv32imMDecBody (var := QType.interp) (fn := QType.interpFn)
      (.var instr)).interp) = (isMulDivInstr instr, MulDivOp.ofBv (instrFunct3 instr)) := by
  dsimp only [rv32imMDecBody, rv32imMDecToSpec, isMulDivInstr, instrOpcode, instrFunct7,
    instrFunct3, QEExpr.interp, QExpr.interp, QPath.upd, QType.structUpdAt, rv32imMDecOutTy,
    QType.default, QType.defaultStruct, QUnop.interp, QBinop.interp]
  rw [bv1_and_ofBool, ofBool_bne_zero]

theorem rv32imMDecFns_equiv_spec (instr : BitVec 32) :
    rv32imMDecToSpec ((@rv32imMDecFns QType.interp QType.interpFn).interp instr) =
      (isMulDivInstr instr, MulDivOp.ofBv (instrFunct3 instr)) :=
  rv32imMDecBody_equiv_spec instr

theorem rv32imDecodeFns_equiv_spec (instr : BitVec 32) :
    rv32imDecToSpec ((@rv32imDecodeFns QType.interp QType.interpFn).interp instr) =
      decodeRv32im instr := by
  have hbase := rv32iDecodeBody_interp_spec instr
  have hm := rv32imMDecBody_equiv_spec instr
  dsimp only [rv32imDecodeFns, rv32imDecodeBody, rv32imDecToSpec, decodeRv32im, QFns.interp,
    QEExpr.interp, QExpr.interp, QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt,
    rv32imDecOutTy, QType.default, QType.defaultStruct]
  rcases hmd : (rv32imMDecBody (var := QType.interp) (fn := QType.interpFn) (.var instr)).interp
    with ⟨isM, opBv, u⟩; cases u
  rw [hmd] at hm; dsimp only [rv32imMDecToSpec] at hm; dsimp only [QType.structGetAt]
  have hisM : (isM != 0#1) = isMulDivInstr instr := congrArg Prod.fst hm
  have hop : MulDivOp.ofBv opBv = MulDivOp.ofBv (instrFunct3 instr) := congrArg Prod.snd hm
  simp only [hbase, hisM, hop]

theorem rv32imStrictDecOutTy_wf : rv32imStrictDecOutTy.wf = true := rfl
theorem rv32imFullStateTy_wf : rv32imFullStateTy.wf = true := rfl
theorem rv32imFullOutTy_wf : rv32imFullOutTy.wf = true := rfl

theorem rv32imStrictDecodeFns_wf : QFns.Wf (fun _ _ => rv32imStrictDecodeFns) :=
  QFns.wf_of_roundtrip _ fun _ _ => rfl

theorem rv32imFullCore_wf : rv32imFullCore.Wf :=
  ⟨fun _ _ _ _ =>
    letFn_closed _ _ (fun _ _ i => rv32imStrictCtrlBody (quartz| i)) (fun _ _ _ => rfl) fun _ _ =>
    letFn_closed _ _ (fun _ _ i => rv32imStrictOpsBody (quartz| i)) (fun _ _ _ => rfl) fun _ _ =>
    letFn_closed _ _ (fun _ _ ai => rv32iAluBody (quartz| ai.1) (quartz| ai.2.1) (quartz| ai.2.2))
      (fun _ _ _ => rfl) fun _ _ =>
    letFn_closed _ _ (fun _ _ b => rv32iBranchBody (quartz| b.1) (quartz| b.2.1) (quartz| b.2.2))
      (fun _ _ _ => rfl) fun _ _ =>
    muldiv_letFn_rel fun _ _ =>
    letFn_closed _ _ (fun _ _ ti => rv32imTrapBody ti) (fun _ _ _ => rfl) fun _ _ =>
      QFnsRel.of_roundtrip (.cons (.cons (.cons (.cons (.cons (.cons .nil))))))
        (.retFn "rv32im_full_core_step" "si"
          fun (si : QLevelVar (.pair rv32imFullStateTy rv32imFullInTy)) =>
          (quartz|
            let st := si.1; let inp := si.2; let rst := inp.rst
            let instr := inp.instr; let memRData := inp.memRData
            $(rv32imFullExecStepBody (var := QLevelVar) (fn := QLevelFn) st rst instr memRData
              0 1 2 3 4 5))) rfl rfl,
    QSeqModule.wf_bads_cons (QFns.wf_of_roundtrip _ fun _ _ => rfl) QSeqModule.wf_bads_nil⟩

theorem rv32imStrictDecodeWordNetlist_wf : rv32imStrictDecodeWordNetlist.checkWf = true :=
  flattenQFns_checkWf (fun _ _ => rv32imStrictDecodeFns) rv32imStrictDecodeFns_wf

theorem rv32imFullCoreWordNetlist_wf : rv32imFullCoreWordNetlist.checkWf = true :=
  flattenQSeq_checkWf rv32imFullCore rv32imFullCore_wf

theorem rv32imStrictDecodeFns_equiv_spec (instr : BitVec 32) :
    rv32imStrictDecToSpec ((@rv32imStrictDecodeFns QType.interp QType.interpFn).interp instr) =
      decodeRv32imStrict instr := by
  have hIteB (c a b : Bool) :
      (if c = true then BitVec.ofBool a else BitVec.ofBool b) =
        BitVec.ofBool (if c = true then a else b) := by cases c <;> rfl
  have hAluIte (c : Bool) (x : BitVec 4) :
      AluOp.ofBv (if c = true then x else 0#4) = if c = true then AluOp.ofBv x else .add := by
    cases c <;> rfl
  have hBrIte (c : Bool) (x : BitVec 3) :
      BranchOp.ofBv (if c = true then x else 0#3) = if c = true then BranchOp.ofBv x else .beq := by
    cases c <;> rfl
  have hNeg3 (x y : BitVec 3) : (!(x == y)) = (x != y) := rfl
  have hNeg5 (x y : BitVec 5) : (!(x == y)) = (x != y) := rfl
  dsimp only [rv32imStrictDecodeFns, rv32imStrictCtrlBody, rv32imStrictOpsBody,
    rv32imStrictDecToSpec, decodeRv32imStrict, decodeRv32iStrict, isMulDivInstr,
    QFns.interp, instrOpcode, instrRd, instrFunct3, instrRs1, instrRs2, instrFunct7,
    immI, immS, immB, immU, immJ,
    QEExpr.interp, QExpr.interp, QPath.upd, QType.structUpdAt,
    rv32imStrictCtrlTy, rv32imStrictOpsTy, rv32imStrictDecOutTy,
    QType.default, QType.defaultStruct, QUnop.interp, QBinop.interp]
  simp only [show (1#1 : BitVec 1) = BitVec.ofBool true from rfl,
    bv1_and_ofBool, bv1_or_ofBool, bv1_not_ofBool, ofBool_bne_zero,
    hIteB, hAluIte, hBrIte, hNeg3, hNeg5, BitVec.cast_eq]
  by_cases hm : (instr.extractLsb' 0 7 == opcOp && instr.extractLsb' 25 7 == funct7MulDiv) = true
  · simp only [hm, ↓reduceIte, Bool.or_true, Bool.not_true, Bool.true_and, Bool.and_assoc,
      Bool.or_assoc]; rfl
  · simp only [Bool.eq_false_iff.mpr hm, Bool.false_eq_true, ↓reduceIte, Bool.or_false,
      Bool.and_assoc, Bool.or_assoc]; rfl

end

end LeanQbe.T.Examples.Quartz.Rv32im.Cpu
