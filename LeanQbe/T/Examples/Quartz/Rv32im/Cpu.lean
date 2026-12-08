/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Syntax
public import LeanQbe.T.Examples.Quartz.Transform
public import LeanQbe.T.Examples.Quartz.Wf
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

@[expose] public section

namespace LeanQbe.T.Examples.Quartz.Rv32im.Cpu

open LeanQbe.T.Examples.Cec.Netlist
open LeanQbe.T.Examples.Quartz
open LeanQbe.T.Examples.Quartz.Backend
open LeanQbe.T.Examples.Quartz.Examples.Rv32iSpec
open LeanQbe.T.Examples.Quartz.Examples.Rv32iAlu
open LeanQbe.T.Examples.Quartz.Examples.Rv32iCore
open LeanQbe.T.Examples.Quartz.Rv32im.Isa
open LeanQbe.T.Examples.Quartz.Rv32im.MulDiv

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
  let (isM, opBv, _) := v
  (isM != 0#1, MulDivOp.ofBv opBv)

/-- Combinational Quartz body recognizing RV32M instructions (`opcode=0x33, funct7=0x01`). -/
def rv32imMDecBody {var fn} (instr : QExpr var fn (.bits 32)) :
    QEExpr var fn rv32imMDecOutTy :=
  .letE "mdec_opc" (qSlice 0 7 instr) fun opc =>
  .letE "mdec_f7" (qSlice 25 7 instr) fun f7 =>
  .letE "mdec_f3" (qSlice 12 3 instr) fun f3 =>
  .letE "mdec_isM"
    (qAnd (qEqConst (.var opc) opcOp) (qEqConst (.var f7) funct7MulDiv)) fun isM =>
  qBindSetField "Rv32imMDec" [] "isMulDiv" [("mulDivOp", .bits 3)]
    (.const rv32imMDecOutTy.default) (.var isM) fun s0 =>
  qBindSetField "Rv32imMDec" [("isMulDiv", .bool)] "mulDivOp" []
    (.var s0) (.var f3) fun s1 =>
  .ret (.var s1)

/-- Packable `QFns` package for the RV32M control decoder (`32 → 4`). -/
def rv32imMDecFns {var fn} : QFns var fn (.bits 32) rv32imMDecOutTy :=
  .retFn "rv32imMDec" "instr" fun instr => rv32imMDecBody (.var instr)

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
  let (baseV, isM, opBv, _) := v
  { base := rv32iDecToSpec baseV
    isMulDiv := isM != 0#1
    mulDivOp := MulDivOp.ofBv opBv }

/-- Complete RV32IM combinational decoder calling `rv32iDecodeBody` and `rv32imMDecBody`. -/
def rv32imDecodeBody {var fn} (instr : QExpr var fn (.bits 32)) :
    QEExpr var fn rv32imDecOutTy :=
  .letE "im_instr" instr fun iv =>
  .bind "im_base" (rv32iDecodeBody (.var iv)) fun baseDec =>
  .bind "im_mdec" (rv32imMDecBody (.var iv)) fun mDec =>
  qBindSetField "Rv32imDec" [] "base" [("isMulDiv", .bool), ("mulDivOp", .bits 3)]
    (.const rv32imDecOutTy.default) (.var baseDec) fun s0 =>
  qBindSetField "Rv32imDec" [("base", rv32iDecOutTy)] "isMulDiv" [("mulDivOp", .bits 3)]
    (.var s0) (.get pMDecIsMulDiv (.var mDec) .tt) fun s1 =>
  qBindSetField "Rv32imDec" [("base", rv32iDecOutTy), ("isMulDiv", .bool)] "mulDivOp" []
    (.var s1) (.get pMDecOp (.var mDec) .tt) fun s2 =>
  .ret (.var s2)

/-- Packable `QFns` package for the complete RV32IM instruction decoder. -/
def rv32imDecodeFns {var fn} : QFns var fn (.bits 32) rv32imDecOutTy :=
  .retFn "rv32imDecode" "instr" fun instr => rv32imDecodeBody (.var instr)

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
  .letE "pc" (.get pStPc (.var st) .tt) fun pc =>
  .letE "regs" (.get pStRegs (.var st) .tt) fun regs =>
  .letE "dec" (.call decFn (.var instr)) fun dec =>
  .letE "mdec" (.call mdecFn (.var instr)) fun mdec =>
  .letE "rs1" (.get pDecRs1 (.var dec) .tt) fun rs1 =>
  .letE "rs2" (.get pDecRs2 (.var dec) .tt) fun rs2 =>
  .letE "rd" (.get pDecRd (.var dec) .tt) fun rd =>
  .letE "imm" (.get pDecImm (.var dec) .tt) fun imm =>
  .letE "fwdValid" (qAnd fwdWe (qNot (qEqConst fwdRd 0#5))) fun fwdValid =>
  .letE "rv1" (qReadRegFwd32 regs rs1 (.var fwdValid) fwdRd fwdData) fun rv1 =>
  .letE "rv2" (qReadRegFwd32 regs rs2 (.var fwdValid) fwdRd fwdData) fun rv2 =>
  .letE "opB" (.ite (.get pDecUseImm (.var dec) .tt) (.var imm) (.var rv2)) fun opB =>
  .letE "aluOut" (.call aluFn
    (.binop .mkPair (.get pDecAluOp (.var dec) .tt) (.binop .mkPair (.var rv1) (.var opB))))
    fun aluOut =>
  .letE "mdOut" (.call mulDivFn
    (.binop .mkPair (.get pMDecOp (.var mdec) .tt) (.binop .mkPair (.var rv1) (.var rv2))))
    fun mdOut =>
  .letE "execRes"
    (.ite (.get pMDecIsMulDiv (.var mdec) .tt) (.var mdOut) (.var aluOut)) fun execRes =>
  .letE "brCond" (.call brFn
    (.binop .mkPair (.get pDecBranchOp (.var dec) .tt) (.binop .mkPair (.var rv1) (.var rv2))))
    fun brCond =>
  .letE "brTaken" (qAnd (.get pDecIsBranch (.var dec) .tt) (.var brCond)) fun brTaken =>
  .letE "pc4" (.binop .add (.var pc) (.const 4#32)) fun pc4 =>
  .letE "pcImm" (.binop .add (.var pc) (.var imm)) fun pcImm =>
  .letE "jalrTgt" (.binop .and (.binop .add (.var rv1) (.var imm)) (.const 0xFFFFFFFE#32))
    fun jalrTgt =>
  .letE "nextPcStep" (.ite (.get pDecIsJal (.var dec) .tt) (.var pcImm)
    (.ite (.get pDecIsJalr (.var dec) .tt) (.var jalrTgt)
    (.ite (.var brTaken) (.var pcImm) (.var pc4)))) fun nextPcStep =>
  .letE "wbDataStep" (.ite (.get pDecIsLui (.var dec) .tt) (.var imm)
    (.ite (.get pDecIsAuipc (.var dec) .tt) (.var pcImm)
    (.ite (qOr (.get pDecIsJal (.var dec) .tt) (.get pDecIsJalr (.var dec) .tt))
      (.var pc4) (.var execRes)))) fun wbDataStep =>
  .letE "regWe" (.get pDecRegWe (.var dec) .tt) fun regWe =>
  .letE "nextPc" (.ite (.var rst) (.const 0#32) (.var nextPcStep)) fun nextPc =>
  .letE "aluOutOut" (.ite (.var rst) (.const 0#32) (.var execRes)) fun aluOutOut =>
  .letE "wbDataOut" (.ite (.var rst) (.const 0#32) (.var wbDataStep)) fun wbDataOut =>
  .letE "brTakenOut" (.ite (.var rst) (.const 0#1) (.var brTaken)) fun brTakenOut =>
  .letE "wbRdOut" (.ite (.var rst) (.const 0#5) (.var rd)) fun wbRdOut =>
  .letE "wbWeOut" (.ite (.var rst) (.const 0#1) (.var regWe)) fun wbWeOut =>
  .bind "stNext"
    (.ite (.var rst)
      (.ret (.const rv32iCoreStateTy.default))
      (.bind "st1" (.upd pStPc .tt (.var st) (.var nextPcStep)) fun st1 =>
       .ite (.var regWe)
         (.upd pStRegElem (.binop .mkPair (.var rd) .tt) (.var st1) (.var wbDataStep))
         (.ret (.var st1))))
    fun stNext =>
  .bind "out" (qMkCoreOut32 (.var aluOutOut) (.var wbDataOut) (.var nextPc) (.var pc)
    (.var brTakenOut) (.var wbRdOut) (.var wbWeOut)) fun out =>
  .ret (.binop .mkPair (.var stNext) (.var out))

/-- Next-state + output `QFns` for the architectural 32-register RV32IM single-cycle core. -/
def rv32imCoreStep (var : QType → Type) (fn : QType → QType → Type) :
    QFns var fn (.pair rv32iCoreStateTy rv32iCoreInTy)
      (.pair rv32iCoreStateTy rv32iCoreOutTy) :=
  .letFn "dec" "i" (fun i => rv32iDecodeBody (.var i)) fun decFn =>
  .letFn "mdec" "mi" (fun mi => rv32imMDecBody (.var mi)) fun mdecFn =>
  .letFn "alu" "ai" (fun (ai : var (.pair (.bits 4) (.pair (.bits 32) (.bits 32)))) =>
    rv32iAluBody (qfst (.var ai)) (qfst (qsnd (.var ai))) (qsnd (qsnd (.var ai))))
    fun aluFn =>
  .letFn "br" "bi" (fun (bi : var (.pair (.bits 3) (.pair (.bits 32) (.bits 32)))) =>
    rv32iBranchBody (qfst (.var bi)) (qfst (qsnd (.var bi))) (qsnd (qsnd (.var bi))))
    fun brFn =>
  .letFn "muldiv" "mdi" (fun (mdi : var (.pair (.bits 3) (.pair (.bits 32) (.bits 32)))) =>
    rv32imMulDivBody (qfst (.var mdi)) (qfst (qsnd (.var mdi))) (qsnd (qsnd (.var mdi))))
    fun mulDivFn =>
  .retFn "rv32im_core_step" "si" fun si =>
    .letE "st" (qfst (.var si)) fun st =>
    .letE "inp" (qsnd (.var si)) fun inp =>
    .letE "rst" (.get pCoreInRst (.var inp) .tt) fun rst =>
    .letE "instr" (.get pCoreInInstr (.var inp) .tt) fun instr =>
    rv32imExecStepBody st rst instr (.const 0#1) (.const 0#5) (.const 0#32)
      decFn mdecFn aluFn brFn mulDivFn

/-- Next-state + output `QFns` for the 32-register EX/WB-bypass forwarding RV32IM core. -/
def rv32imFwdCoreStep (var : QType → Type) (fn : QType → QType → Type) :
    QFns var fn (.pair rv32iCoreStateTy rv32iFwdInTy)
      (.pair rv32iCoreStateTy rv32iCoreOutTy) :=
  .letFn "dec" "i" (fun i => rv32iDecodeBody (.var i)) fun decFn =>
  .letFn "mdec" "mi" (fun mi => rv32imMDecBody (.var mi)) fun mdecFn =>
  .letFn "alu" "ai" (fun (ai : var (.pair (.bits 4) (.pair (.bits 32) (.bits 32)))) =>
    rv32iAluBody (qfst (.var ai)) (qfst (qsnd (.var ai))) (qsnd (qsnd (.var ai))))
    fun aluFn =>
  .letFn "br" "bi" (fun (bi : var (.pair (.bits 3) (.pair (.bits 32) (.bits 32)))) =>
    rv32iBranchBody (qfst (.var bi)) (qfst (qsnd (.var bi))) (qsnd (qsnd (.var bi))))
    fun brFn =>
  .letFn "muldiv" "mdi" (fun (mdi : var (.pair (.bits 3) (.pair (.bits 32) (.bits 32)))) =>
    rv32imMulDivBody (qfst (.var mdi)) (qfst (qsnd (.var mdi))) (qsnd (qsnd (.var mdi))))
    fun mulDivFn =>
  .retFn "rv32im_fwd_core_step" "si" fun si =>
    .letE "st" (qfst (.var si)) fun st =>
    .letE "inp" (qsnd (.var si)) fun inp =>
    .letE "rst" (.get pFwdInRst (.var inp) .tt) fun rst =>
    .letE "instr" (.get pFwdInInstr (.var inp) .tt) fun instr =>
    rv32imExecStepBody st rst instr
      (.get pFwdInWe (.var inp) .tt) (.get pFwdInRd (.var inp) .tt)
      (.get pFwdInData (.var inp) .tt) decFn mdecFn aluFn brFn mulDivFn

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
  let (ctrl, ops, _) := v
  let (aluOp, brOp, useImm, isBr, isLui, isAuipc, isJal, isJalr, isLoad, isStore, isFence,
       isEcall, isEbreak, isIllegal, regWe, isM, mdOp, _) := ctrl
  let (memF3, rd, rs1, rs2, imm, _) := ops
  { base :=
      { aluOp := AluOp.ofBv aluOp
        branchOp := BranchOp.ofBv brOp
        useImm := useImm != 0#1
        isBranch := isBr != 0#1
        isLui := isLui != 0#1
        isAuipc := isAuipc != 0#1
        isJal := isJal != 0#1
        isJalr := isJalr != 0#1
        isLoad := isLoad != 0#1
        isStore := isStore != 0#1
        isFence := isFence != 0#1
        isEcall := isEcall != 0#1
        isEbreak := isEbreak != 0#1
        isIllegal := isIllegal != 0#1
        regWe := regWe != 0#1
        memFunct3 := memF3
        rd := rd
        rs1 := rs1
        rs2 := rs2
        imm := imm }
    isMulDiv := isM != 0#1
    mulDivOp := MulDivOp.ofBv mdOp }

/-- Strict combinational Quartz RV32IM control-flag decoder body (`32 → rv32imStrictCtrlTy`). -/
def rv32imStrictCtrlBody {var fn} (instr : QExpr var fn (.bits 32)) :
    QEExpr var fn rv32imStrictCtrlTy :=
  .letE "sc_i" instr fun iv =>
  .letE "sc_opc" (qSlice 0 7 (.var iv)) fun opc =>
  .letE "sc_rd" (qSlice 7 5 (.var iv)) fun rdF =>
  .letE "sc_f3" (qSlice 12 3 (.var iv)) fun f3F =>
  .letE "sc_f7" (qSlice 25 7 (.var iv)) fun f7F =>
  let f7z := qEqConst (.var f7F) 0x00#7
  let f7a := qEqConst (.var f7F) 0x20#7
  let f7za := qOr f7z f7a
  let isOp := qEqConst (.var opc) opcOp
  let isOpI := qEqConst (.var opc) opcOpImm
  let f3_0 := qEqConst (.var f3F) 0#3
  let f3_1 := qEqConst (.var f3F) 1#3
  let f3_2 := qEqConst (.var f3F) 2#3
  let f3_3 := qEqConst (.var f3F) 3#3
  let f3_4 := qEqConst (.var f3F) 4#3
  let f3_5 := qEqConst (.var f3F) 5#3
  let isOpV := qAnd isOp
    (qOr (qAnd (qOr f3_0 f3_5) f7za) (qAnd (qAnd (qNot f3_0) (qNot f3_5)) f7z))
  let isOpIV := qAnd isOpI (.ite f3_1 f7z (.ite f3_5 f7za (.const 1#1)))
  let isBr := qAnd (qAnd (qEqConst (.var opc) opcBranch) (qNot f3_2)) (qNot f3_3)
  let isLui := qEqConst (.var opc) opcLui
  let isAuipc := qEqConst (.var opc) opcAuipc
  let isJal := qEqConst (.var opc) opcJal
  let isJalr := qAnd (qEqConst (.var opc) opcJalr) f3_0
  let isLoad := qAnd (qEqConst (.var opc) opcLoad)
    (qOr f3_0 (qOr f3_1 (qOr f3_2 (qOr f3_4 f3_5))))
  let isStore := qAnd (qEqConst (.var opc) opcStore) (qOr f3_0 (qOr f3_1 f3_2))
  let isFence := qAnd (qEqConst (.var opc) opcMiscMem) f3_0
  let isEcall := qEqConst (.var iv) instrEcall
  let isEbreak := qEqConst (.var iv) instrEbreak
  let isM := qAnd isOp (qEqConst (.var f7F) funct7MulDiv)
  let isValid := qOr isOpV (qOr isOpIV (qOr isBr (qOr isLui (qOr isAuipc (qOr isJal
    (qOr isJalr (qOr isLoad (qOr isStore (qOr isFence
      (qOr isEcall (qOr isEbreak isM)))))))))))
  let isIll := qNot isValid
  let opOrImm := qOr isOpV isOpIV
  let useAlt := qAnd (qOr (qAnd isOpV f3_0) (qAnd opOrImm f3_5)) f7a
  let aluOpV := .ite opOrImm (qCat useAlt (.var f3F)) (.const 0#4)
  let brOpV := .ite isBr (.var f3F) (.const 0#3)
  let regWeV := qAnd
    (qOr opOrImm (qOr isLui (qOr isAuipc (qOr isJal (qOr isJalr (qOr isLoad isM))))))
    (qNot (qEqConst (.var rdF) 0#5))
  .bind "c0" (.upd pSCtrlAluOp .tt (.const rv32imStrictCtrlTy.default) aluOpV) fun c0 =>
  .bind "c1" (.upd pSCtrlBrOp .tt (.var c0) brOpV) fun c1 =>
  .bind "c2" (.upd pSCtrlUseImm .tt (.var c1) isOpIV) fun c2 =>
  .bind "c3" (.upd pSCtrlIsBranch .tt (.var c2) isBr) fun c3 =>
  .bind "c4" (.upd pSCtrlIsLui .tt (.var c3) isLui) fun c4 =>
  .bind "c5" (.upd pSCtrlIsAuipc .tt (.var c4) isAuipc) fun c5 =>
  .bind "c6" (.upd pSCtrlIsJal .tt (.var c5) isJal) fun c6 =>
  .bind "c7" (.upd pSCtrlIsJalr .tt (.var c6) isJalr) fun c7 =>
  .bind "c8" (.upd pSCtrlIsLoad .tt (.var c7) isLoad) fun c8 =>
  .bind "c9" (.upd pSCtrlIsStore .tt (.var c8) isStore) fun c9 =>
  .bind "c10" (.upd pSCtrlIsFence .tt (.var c9) isFence) fun c10 =>
  .bind "c11" (.upd pSCtrlIsEcall .tt (.var c10) isEcall) fun c11 =>
  .bind "c12" (.upd pSCtrlIsEbreak .tt (.var c11) isEbreak) fun c12 =>
  .bind "c13" (.upd pSCtrlIsIllegal .tt (.var c12) isIll) fun c13 =>
  .bind "c14" (.upd pSCtrlRegWe .tt (.var c13) regWeV) fun c14 =>
  .bind "c15" (.upd pSCtrlIsMulDiv .tt (.var c14) isM) fun c15 =>
  .bind "c16" (.upd pSCtrlMulDivOp .tt (.var c15) (.var f3F)) fun c16 =>
  .ret (.var c16)

/-- Strict combinational Quartz RV32IM operand/immediate decoder body (`32 → rv32imStrictOpsTy`). -/
def rv32imStrictOpsBody {var fn} (instr : QExpr var fn (.bits 32)) :
    QEExpr var fn rv32imStrictOpsTy :=
  .letE "so_i" instr fun iv =>
  .letE "so_opc" (qSlice 0 7 (.var iv)) fun opc =>
  .letE "so_rd" (qSlice 7 5 (.var iv)) fun rdF =>
  .letE "so_f3" (qSlice 12 3 (.var iv)) fun f3F =>
  .letE "so_rs1" (qSlice 15 5 (.var iv)) fun rs1F =>
  .letE "so_rs2" (qSlice 20 5 (.var iv)) fun rs2F =>
  .letE "so_f7" (qSlice 25 7 (.var iv)) fun f7F =>
  let f3_0 := qEqConst (.var f3F) 0#3
  let f3_1 := qEqConst (.var f3F) 1#3
  let f3_2 := qEqConst (.var f3F) 2#3
  let f3_3 := qEqConst (.var f3F) 3#3
  let isLui := qEqConst (.var opc) opcLui
  let isAuipc := qEqConst (.var opc) opcAuipc
  let isJal := qEqConst (.var opc) opcJal
  let isBr := qAnd (qAnd (qEqConst (.var opc) opcBranch) (qNot f3_2)) (qNot f3_3)
  let isStore := qAnd (qEqConst (.var opc) opcStore) (qOr f3_0 (qOr f3_1 f3_2))
  let immIExpr := .unop (.resize true) (qSlice 20 12 (.var iv))
  let immSExpr := .unop (.resize true) (qCat (.var f7F) (.var rdF))
  let immBExpr := .unop (.resize true)
    (qCat (qCat (qCat (qCat (qBit 31 (.var iv)) (qBit 7 (.var iv)))
      (qSlice 25 6 (.var iv))) (qSlice 8 4 (.var iv))) (.const 0#1))
  let immUExpr := qCat (qSlice 12 20 (.var iv)) (.const 0#12)
  let immJExpr := .unop (.resize true)
    (qCat (qCat (qCat (qCat (qBit 31 (.var iv)) (qSlice 12 8 (.var iv)))
      (qBit 20 (.var iv))) (qSlice 21 10 (.var iv))) (.const 0#1))
  let immV := .ite (qOr isLui isAuipc) immUExpr
    (.ite isJal immJExpr (.ite isBr immBExpr (.ite isStore immSExpr immIExpr)))
  .bind "o0" (.upd pSOpsMemF3 .tt (.const rv32imStrictOpsTy.default) (.var f3F)) fun o0 =>
  .bind "o1" (.upd pSOpsRd .tt (.var o0) (.var rdF)) fun o1 =>
  .bind "o2" (.upd pSOpsRs1 .tt (.var o1) (.var rs1F)) fun o2 =>
  .bind "o3" (.upd pSOpsRs2 .tt (.var o2) (.var rs2F)) fun o3 =>
  .bind "o4" (.upd pSOpsImm .tt (.var o3) immV) fun o4 =>
  .ret (.var o4)

/-- Packable `QFns` package for the strict RV32IM decoder (modular `.letFn` ctrl + ops). -/
def rv32imStrictDecodeFns {var fn} : QFns var fn (.bits 32) rv32imStrictDecOutTy :=
  .letFn "sdec_ctrl" "i" (fun i => rv32imStrictCtrlBody (.var i)) fun ctrlFn =>
  .letFn "sdec_ops" "i" (fun i => rv32imStrictOpsBody (.var i)) fun opsFn =>
  .retFn "rv32imStrictDecode" "instr" fun instr =>
    .bind "d0"
      (.upd pSDecCtrl .tt (.const rv32imStrictDecOutTy.default) (.call ctrlFn (.var instr)))
      fun d0 =>
    .bind "d1" (.upd pSDecOps .tt (.var d0) (.call opsFn (.var instr))) fun d1 =>
    .ret (.var d1)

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
  let (regs, pc, mtvec, mepc, mcause, mtval, trapped, _) := st
  { pc := pc
    regs := fun i => regs.getD 0#32 i.val
    mem := mem
    mtvec := mtvec
    mepc := mepc
    mcause := mcause
    mtval := mtval
    trapped := trapped != 0#1 }

/-- Convert `Rv32FullState` into `rv32imFullStateTy.interp`. -/
def specToFullState (s : Rv32FullState) : rv32imFullStateTy.interp :=
  (QVec.ofFn s.regs, s.pc, s.mtvec, s.mepc, s.mcause, s.mtval, BitVec.ofBool s.trapped, ())

/-- Convert `rv32imFullOutTy.interp` into pure `Rv32FullOut`. -/
def fullOutToSpec (o : rv32imFullOutTy.interp) : Rv32FullOut :=
  let (coreO, busO, _) := o
  let baseO := coreOutToSpec coreO
  let (memReq, memWe, memAddr, memWData, memWidth, trap, trapCause, trapVal, _) := busO
  { pc := baseO.pc
    nextPc := baseO.nextPc
    aluOut := baseO.aluOut
    wbData := baseO.wbData
    wbWe := baseO.wbWe
    wbRd := baseO.wbRd
    branchTaken := baseO.branchTaken
    memReq := memReq != 0#1
    memWe := memWe != 0#1
    memAddr := memAddr
    memWData := memWData
    memWidth := memWidth
    trap := trap != 0#1
    trapCause := trapCause
    trapVal := trapVal }

/-- Apply a hardware memory-bus write driven by `o : Rv32FullOut` to external memory `mem`. -/
def applyMemBusWrite (mem : Mem32) (o : Rv32FullOut) : Mem32 :=
  if o.memWe then memStoreWrite mem o.memWidth o.memAddr o.memWData else mem

/-- Hardware `memLoadExtract` circuit formatting a 32-bit `memRData` word per `funct3`. -/
def qMemLoadExtract {var fn} (f3 : QExpr var fn (.bits 3)) (w : QExpr var fn (.bits 32)) :
    QExpr var fn (.bits 32) :=
  .ite (qEqConst f3 0#3) (.unop (.resize true) (qSlice 0 8 w))
    (.ite (qEqConst f3 1#3) (.unop (.resize true) (qSlice 0 16 w))
      (.ite (qEqConst f3 4#3) (.unop (.resize false) (qSlice 0 8 w))
        (.ite (qEqConst f3 5#3) (.unop (.resize false) (qSlice 0 16 w)) w)))

/-- Hardware natural-alignment checker matching `Rv32iSpec.memAddrMisaligned`. -/
def qMemAddrMisaligned {var fn} (width : QExpr var fn (.bits 2)) (addr : QExpr var fn (.bits 32)) :
    QExpr var fn .bool :=
  qOr
    (qAnd (qEqConst width 1#2) (qNot (qEqConst (qSlice 0 1 addr) 0#1)))
    (qAnd (qEqConst width 2#2) (qNot (qEqConst (qSlice 0 2 addr) 0#2)))

/-- Hardware `rv32imMemTrapOutTy` builder. -/
def qMkMemTrapOut {var fn}
    (memReq memWe : QExpr var fn .bool) (memAddr memWData : QExpr var fn (.bits 32))
    (memWidth : QExpr var fn (.bits 2)) (trap : QExpr var fn .bool)
    (trapCause : QExpr var fn (.bits 4)) (trapVal : QExpr var fn (.bits 32)) :
    QEExpr var fn rv32imMemTrapOutTy :=
  .bind "mt0" (.upd pMTMemReq .tt (.const rv32imMemTrapOutTy.default) memReq) fun m0 =>
  .bind "mt1" (.upd pMTMemWe .tt (.var m0) memWe) fun m1 =>
  .bind "mt2" (.upd pMTMemAddr .tt (.var m1) memAddr) fun m2 =>
  .bind "mt3" (.upd pMTMemWData .tt (.var m2) memWData) fun m3 =>
  .bind "mt4" (.upd pMTMemWidth .tt (.var m3) memWidth) fun m4 =>
  .bind "mt5" (.upd pMTTrap .tt (.var m4) trap) fun m5 =>
  .bind "mt6" (.upd pMTTrapCause .tt (.var m5) trapCause) fun m6 =>
  .bind "mt7" (.upd pMTTrapVal .tt (.var m6) trapVal) fun m7 =>
  .ret (.var m7)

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
  let pc := QExpr.get pTInPc (.var ti) .tt
  let instr := QExpr.get pTInInstr (.var ti) .tt
  let memAddr := QExpr.get pTInMemAddr (.var ti) .tt
  let rawNextPc := QExpr.get pTInRawNextPc (.var ti) .tt
  let memWidth := QExpr.get pTInMemWidth (.var ti) .tt
  let isIll := QExpr.get pTInIsIll (.var ti) .tt
  let isEcall := QExpr.get pTInIsEcall (.var ti) .tt
  let isEbreak := QExpr.get pTInIsEbreak (.var ti) .tt
  let isLoad := QExpr.get pTInIsLoad (.var ti) .tt
  let isStore := QExpr.get pTInIsStore (.var ti) .tt
  let isJumpOrBr := QExpr.get pTInIsJumpOrBr (.var ti) .tt
  .letE "tr_pcMis" (qNot (qEqConst (qSlice 0 2 pc) 0#2)) fun pcMis =>
  .letE "tr_addrMis" (qMemAddrMisaligned memWidth memAddr) fun addrMis =>
  .letE "tr_loadMis" (qAnd isLoad (.var addrMis)) fun loadMis =>
  .letE "tr_storeMis" (qAnd isStore (.var addrMis)) fun storeMis =>
  .letE "tr_tgtMis"
    (qAnd isJumpOrBr (qNot (qEqConst (qSlice 0 2 rawNextPc) 0#2))) fun tgtMis =>
  let trapRaw := qOr (.var pcMis) (qOr isIll (qOr isEcall (qOr isEbreak
    (qOr (.var loadMis) (qOr (.var storeMis) (.var tgtMis))))))
  let trapCause :=
    .ite (.var pcMis) (.const mcauseInstrAddrMisaligned)
      (.ite isIll (.const mcauseIllegalInstr)
        (.ite isEcall (.const mcauseEcallM)
          (.ite isEbreak (.const mcauseBreakpoint)
            (.ite (.var loadMis) (.const mcauseLoadAddrMisaligned)
              (.ite (.var storeMis) (.const mcauseStoreAddrMisaligned)
                (.ite (.var tgtMis) (.const mcauseInstrAddrMisaligned) (.const 0#4)))))))
  let trapVal :=
    .ite (.var pcMis) pc
      (.ite isIll instr
        (.ite isEcall (.const 0#32)
          (.ite isEbreak pc
            (.ite (qOr (.var loadMis) (.var storeMis)) memAddr
              (.ite (.var tgtMis) rawNextPc (.const 0#32))))))
  .bind "t0" (.upd pTOutTrap .tt (.const rv32imTrapOutTy.default) trapRaw) fun t0 =>
  .bind "t1" (.upd pTOutCause .tt (.var t0) trapCause) fun t1 =>
  .bind "t2" (.upd pTOutVal .tt (.var t1) trapVal) fun t2 =>
  .ret (.var t2)

/-- Pack `rv32imTrapInTy` fields. -/
def qMkTrapIn {var fn}
    (pc instr memAddr rawNextPc : QExpr var fn (.bits 32))
    (memWidth : QExpr var fn (.bits 2))
    (isIll isEcall isEbreak isLoad isStore isJumpOrBr : QExpr var fn .bool) :
    QEExpr var fn rv32imTrapInTy :=
  .bind "ti0" (.upd pTInPc .tt (.const rv32imTrapInTy.default) pc) fun a0 =>
  .bind "ti1" (.upd pTInInstr .tt (.var a0) instr) fun a1 =>
  .bind "ti2" (.upd pTInMemAddr .tt (.var a1) memAddr) fun a2 =>
  .bind "ti3" (.upd pTInRawNextPc .tt (.var a2) rawNextPc) fun a3 =>
  .bind "ti4" (.upd pTInMemWidth .tt (.var a3) memWidth) fun a4 =>
  .bind "ti5" (.upd pTInIsIll .tt (.var a4) isIll) fun a5 =>
  .bind "ti6" (.upd pTInIsEcall .tt (.var a5) isEcall) fun a6 =>
  .bind "ti7" (.upd pTInIsEbreak .tt (.var a6) isEbreak) fun a7 =>
  .bind "ti8" (.upd pTInIsLoad .tt (.var a7) isLoad) fun a8 =>
  .bind "ti9" (.upd pTInIsStore .tt (.var a8) isStore) fun a9 =>
  .bind "ti10" (.upd pTInIsJumpOrBr .tt (.var a9) isJumpOrBr) fun a10 =>
  .ret (.var a10)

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
  .letE "pc" (.get pFStPc (.var st) .tt) fun pc =>
  .letE "regs" (.get pFStRegs (.var st) .tt) fun regs =>
  .letE "ctrl" (.call ctrlFn (.var instr)) fun ctrl =>
  .letE "ops" (.call opsFn (.var instr)) fun ops =>
  .letE "rs1" (.get pSOpsRs1 (.var ops) .tt) fun rs1 =>
  .letE "rs2" (.get pSOpsRs2 (.var ops) .tt) fun rs2 =>
  .letE "rd" (.get pSOpsRd (.var ops) .tt) fun rd =>
  .letE "imm" (.get pSOpsImm (.var ops) .tt) fun imm =>
  .letE "rv1" (qReadRegFwd32 regs rs1 (.const 0#1) (.const 0#5) (.const 0#32)) fun rv1 =>
  .letE "rv2" (qReadRegFwd32 regs rs2 (.const 0#1) (.const 0#5) (.const 0#32)) fun rv2 =>
  let opB := QExpr.ite (.get pSCtrlUseImm (.var ctrl) .tt) (.var imm) (.var rv2)
  let aluOut := QExpr.call aluFn
    (.binop .mkPair (.get pSCtrlAluOp (.var ctrl) .tt) (.binop .mkPair (.var rv1) opB))
  let mdOut := QExpr.call mulDivFn
    (.binop .mkPair (.get pSCtrlMulDivOp (.var ctrl) .tt)
      (.binop .mkPair (.var rv1) (.var rv2)))
  .letE "execRes"
    (.ite (.get pSCtrlIsMulDiv (.var ctrl) .tt) mdOut aluOut) fun execRes =>
  let brCond := QExpr.call brFn
    (.binop .mkPair (.get pSCtrlBrOp (.var ctrl) .tt) (.binop .mkPair (.var rv1) (.var rv2)))
  .letE "brTakenRaw" (qAnd (.get pSCtrlIsBranch (.var ctrl) .tt) brCond) fun brTakenRaw =>
  let pc4 := QExpr.binop .add (.var pc) (.const 4#32)
  let pcImm := QExpr.binop .add (.var pc) (.var imm)
  let memAddr := QExpr.binop .add (.var rv1) (.var imm)
  let memF3 := QExpr.get pSOpsMemF3 (.var ops) .tt
  let memWidth := qSlice 0 2 memF3
  let jalrTgt := QExpr.binop .and memAddr (.const 0xFFFFFFFE#32)
  .letE "rawNextPc"
    (.ite (.get pSCtrlIsJal (.var ctrl) .tt) pcImm
      (.ite (.get pSCtrlIsJalr (.var ctrl) .tt) jalrTgt
        (.ite (.var brTakenRaw) pcImm pc4))) fun rawNextPc =>
  let isJumpOrBr := qOr (.get pSCtrlIsJal (.var ctrl) .tt)
    (qOr (.get pSCtrlIsJalr (.var ctrl) .tt) (.var brTakenRaw))
  .bind "trapIn"
    (qMkTrapIn (.var pc) (.var instr) memAddr (.var rawNextPc) memWidth
      (.get pSCtrlIsIllegal (.var ctrl) .tt) (.get pSCtrlIsEcall (.var ctrl) .tt)
      (.get pSCtrlIsEbreak (.var ctrl) .tt) (.get pSCtrlIsLoad (.var ctrl) .tt)
      (.get pSCtrlIsStore (.var ctrl) .tt) isJumpOrBr) fun trapIn =>
  .letE "trOut" (.call trapFn (.var trapIn)) fun trOut =>
  let trapRaw := QExpr.get pTOutTrap (.var trOut) .tt
  let trapCauseRaw := QExpr.get pTOutCause (.var trOut) .tt
  let trapValRaw := QExpr.get pTOutVal (.var trOut) .tt
  let loadData := qMemLoadExtract memF3 (.var memRData)
  .letE "wbDataStep"
    (.ite (.get pSCtrlIsLui (.var ctrl) .tt) (.var imm)
      (.ite (.get pSCtrlIsAuipc (.var ctrl) .tt) pcImm
        (.ite (qOr (.get pSCtrlIsJal (.var ctrl) .tt) (.get pSCtrlIsJalr (.var ctrl) .tt))
          pc4 (.ite (.get pSCtrlIsLoad (.var ctrl) .tt) loadData (.var execRes)))))
    fun wbDataStep =>
  let notTrap := qNot trapRaw
  .letE "effRegWe" (qAnd notTrap (.get pSCtrlRegWe (.var ctrl) .tt)) fun effRegWe =>
  let effMemReq := qAnd notTrap
    (qOr (.get pSCtrlIsLoad (.var ctrl) .tt) (.get pSCtrlIsStore (.var ctrl) .tt))
  let effMemWe := qAnd notTrap (.get pSCtrlIsStore (.var ctrl) .tt)
  let effBrTaken := qAnd notTrap (.var brTakenRaw)
  let mtvec := QExpr.get pFStMtvec (.var st) .tt
  let nextPcStep := QExpr.ite trapRaw mtvec (.var rawNextPc)
  let nextMepc := QExpr.ite trapRaw (.var pc) (.get pFStMepc (.var st) .tt)
  let nextMcause := QExpr.ite trapRaw trapCauseRaw (.get pFStMcause (.var st) .tt)
  let nextMtval := QExpr.ite trapRaw trapValRaw (.get pFStMtval (.var st) .tt)
  .bind "stNext"
    (.ite (.var rst)
      (.upd pFStMtvec .tt (.const rv32imFullStateTy.default) mtvec)
      (.bind "s1" (.upd pFStPc .tt (.var st) nextPcStep) fun s1 =>
       .bind "s2" (.upd pFStMepc .tt (.var s1) nextMepc) fun s2 =>
       .bind "s3" (.upd pFStMcause .tt (.var s2) nextMcause) fun s3 =>
       .bind "s4" (.upd pFStMtval .tt (.var s3) nextMtval) fun s4 =>
       .bind "s5" (.upd pFStTrapped .tt (.var s4) trapRaw) fun s5 =>
       .ite (.var effRegWe)
         (.upd pFStRegElem (.binop .mkPair (.var rd) .tt) (.var s5) (.var wbDataStep))
         (.ret (.var s5))))
    fun stNext =>
  .bind "coreOut" (qMkCoreOut32
    (.ite (.var rst) (.const 0#32) (.var execRes))
    (.ite (.var rst) (.const 0#32) (.var wbDataStep))
    (.ite (.var rst) (.const 0#32) nextPcStep)
    (.var pc)
    (.ite (.var rst) (.const 0#1) effBrTaken)
    (.ite (.var rst) (.const 0#5) (.var rd))
    (.ite (.var rst) (.const 0#1) (.var effRegWe))) fun coreOut =>
  .bind "busOut" (qMkMemTrapOut
    (.ite (.var rst) (.const 0#1) effMemReq)
    (.ite (.var rst) (.const 0#1) effMemWe)
    (.ite (.var rst) (.const 0#32) memAddr)
    (.ite (.var rst) (.const 0#32) (.var rv2))
    (.ite (.var rst) (.const 0#2) memWidth)
    (.ite (.var rst) (.const 0#1) trapRaw)
    (.ite (.var rst) (.const 0#4) trapCauseRaw)
    (.ite (.var rst) (.const 0#32) trapValRaw)) fun busOut =>
  .bind "o0" (.upd pFOutCore .tt (.const rv32imFullOutTy.default) (.var coreOut)) fun o0 =>
  .bind "o1" (.upd pFOutBus .tt (.var o0) (.var busOut)) fun outV =>
  .ret (.binop .mkPair (.var stNext) (.var outV))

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
    .ret (qNot (qEqConst (.get pFStRegElem (qfst (.var si)) (.binop .mkPair (.const 0#5) .tt))
      0#32))

/-- Next-state + output `QFns` for the full memory-bus & trap-equipped RV32IM CPU. -/
def rv32imFullCoreStep (var : QType → Type) (fn : QType → QType → Type) :
    QFns var fn (.pair rv32imFullStateTy rv32imFullInTy)
      (.pair rv32imFullStateTy rv32imFullOutTy) :=
  .letFn "sdec_ctrl" "i" (fun i => rv32imStrictCtrlBody (.var i)) fun ctrlFn =>
  .letFn "sdec_ops" "i" (fun i => rv32imStrictOpsBody (.var i)) fun opsFn =>
  .letFn "alu" "ai" (fun (ai : var (.pair (.bits 4) (.pair (.bits 32) (.bits 32)))) =>
    rv32iAluBody (qfst (.var ai)) (qfst (qsnd (.var ai))) (qsnd (qsnd (.var ai))))
    fun aluFn =>
  .letFn "br" "bi" (fun (bi : var (.pair (.bits 3) (.pair (.bits 32) (.bits 32)))) =>
    rv32iBranchBody (qfst (.var bi)) (qfst (qsnd (.var bi))) (qsnd (qsnd (.var bi))))
    fun brFn =>
  .letFn "muldiv" "mdi" (fun (mdi : var (.pair (.bits 3) (.pair (.bits 32) (.bits 32)))) =>
    rv32imMulDivBody (qfst (.var mdi)) (qfst (qsnd (.var mdi))) (qsnd (qsnd (.var mdi))))
    fun mulDivFn =>
  .letFn "trapu" "ti" (fun ti => rv32imTrapBody ti) fun trapFn =>
  .retFn "rv32im_full_core_step" "si" fun si =>
    .letE "st" (qfst (.var si)) fun st =>
    .letE "inp" (qsnd (.var si)) fun inp =>
    .letE "rst" (.get pFullInRst (.var inp) .tt) fun rst =>
    .letE "instr" (.get pFullInInstr (.var inp) .tt) fun instr =>
    .letE "memRData" (.get pFullInMemRData (.var inp) .tt) fun memRData =>
    rv32imFullExecStepBody st rst instr memRData ctrlFn opsFn aluFn brFn mulDivFn trapFn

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

end LeanQbe.T.Examples.Quartz.Rv32im.Cpu

public section

namespace LeanQbe.T.Examples.Quartz.Rv32im.Cpu

open LeanQbe.T.Examples.Quartz
open LeanQbe.T.Examples.Quartz.Backend
open LeanQbe.T.Examples.Quartz.Examples.Rv32iSpec
open LeanQbe.T.Examples.Quartz.Examples.Rv32iAlu
open LeanQbe.T.Examples.Quartz.Examples.Rv32iCore
open LeanQbe.T.Examples.Quartz.Rv32im.Isa
open LeanQbe.T.Examples.Quartz.Rv32im.MulDiv

/-! ## 5. Well-Formedness & Decoder Equivalence Theorems (`<= std3`) -/

theorem rv32imMDecOutTy_wf : rv32imMDecOutTy.wf = true := rfl
theorem rv32imDecOutTy_wf : rv32imDecOutTy.wf = true := rfl

theorem rv32imMDecFns_wf : QFns.Wf (fun _ _ => rv32imMDecFns) := by
  quartz_wf

theorem rv32imDecodeFns_wf : QFns.Wf (fun _ _ => rv32imDecodeFns) := by
  quartz_wf

theorem rv32imCore_wf : rv32imCore.Wf := by
  refine ⟨?_, QSeqModule.wf_bads_cons (by quartz_wf_core) QSeqModule.wf_bads_nil⟩
  intro var1 var2 fn1 fn2
  refine .letFn _ _ (fun _ _ => by quartz_wf_core) fun _ _ =>
    .letFn _ _ (fun _ _ => by quartz_wf_core) fun _ _ =>
    .letFn _ _ (fun _ _ => by quartz_wf_core) fun _ _ =>
    .letFn _ _ (fun _ _ => by quartz_wf_core) fun _ _ =>
    .letFn _ _ (fun _ _ =>
      rv32imMulDivBody_rel
        (.get _ (.var (.head _)) (.const _))
        (.get _ (.get _ (.var (.head _)) (.const _)) (.const _))
        (.get _ (.get _ (.var (.head _)) (.const _)) (.const _))) fun _ _ =>
    .retFn _ _ fun _ _ => by quartz_wf_core

theorem rv32imFwdCore_wf : rv32imFwdCore.Wf := by
  refine ⟨?_, QSeqModule.wf_bads_cons (by quartz_wf_core) QSeqModule.wf_bads_nil⟩
  intro var1 var2 fn1 fn2
  refine .letFn _ _ (fun _ _ => by quartz_wf_core) fun _ _ =>
    .letFn _ _ (fun _ _ => by quartz_wf_core) fun _ _ =>
    .letFn _ _ (fun _ _ => by quartz_wf_core) fun _ _ =>
    .letFn _ _ (fun _ _ => by quartz_wf_core) fun _ _ =>
    .letFn _ _ (fun _ _ =>
      rv32imMulDivBody_rel
        (.get _ (.var (.head _)) (.const _))
        (.get _ (.get _ (.var (.head _)) (.const _)) (.const _))
        (.get _ (.get _ (.var (.head _)) (.const _)) (.const _))) fun _ _ =>
    .retFn _ _ fun _ _ => by quartz_wf_core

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
  have hAndOfBool (x y : Bool) :
      BitVec.ofBool x &&& BitVec.ofBool y = BitVec.ofBool (x && y) := by
    cases x <;> cases y <;> rfl
  dsimp only [rv32imMDecBody, rv32imMDecToSpec, isMulDivInstr,
    instrOpcode, instrFunct7, instrFunct3,
    qBindSetField, qSlice, qAnd, qEqConst, QEExpr.interp, QExpr.interp,
    QPath.upd, QType.structUpdAt, rv32imMDecOutTy, QType.default, QType.defaultStruct,
    QUnop.interp, QBinop.interp]
  rw [hAndOfBool, ofBool_bne_zero]

theorem rv32imMDecFns_equiv_spec (instr : BitVec 32) :
    rv32imMDecToSpec ((@rv32imMDecFns QType.interp QType.interpFn).interp instr) =
      (isMulDivInstr instr, MulDivOp.ofBv (instrFunct3 instr)) :=
  rv32imMDecBody_equiv_spec instr

theorem rv32imDecodeFns_equiv_spec (instr : BitVec 32) :
    rv32imDecToSpec ((@rv32imDecodeFns QType.interp QType.interpFn).interp instr) =
      decodeRv32im instr := by
  have hbase : rv32iDecToSpec ((rv32iDecodeBody (var := QType.interp) (fn := QType.interpFn)
      (.var instr)).interp) = decodeInstr instr := by
    simpa [rv32iDecodeFns, QFns.interp] using rv32iDecodeFns_equiv_spec instr
  have hm := rv32imMDecBody_equiv_spec instr
  dsimp only [rv32imDecodeFns, rv32imDecodeBody, rv32imDecToSpec, decodeRv32im, QFns.interp,
    qBindSetField, QEExpr.interp, QExpr.interp, QPath.get, QPath.upd,
    QType.structGetAt, QType.structUpdAt, pMDecIsMulDiv, pMDecOp,
    rv32imDecOutTy, QType.default, QType.defaultStruct]
  rcases hmd : (rv32imMDecBody (var := QType.interp) (fn := QType.interpFn) (.var instr)).interp
    with ⟨isM, opBv, u⟩
  cases u
  rw [hmd] at hm
  dsimp only [rv32imMDecToSpec] at hm
  have hisM : (isM != 0#1) = isMulDivInstr instr := congrArg Prod.fst hm
  have hop : MulDivOp.ofBv opBv = MulDivOp.ofBv (instrFunct3 instr) := congrArg Prod.snd hm
  dsimp only [QType.structGetAt]
  simp only [hbase, hisM, hop]

theorem rv32imStrictDecOutTy_wf : rv32imStrictDecOutTy.wf = true := rfl
theorem rv32imFullStateTy_wf : rv32imFullStateTy.wf = true := rfl
theorem rv32imFullOutTy_wf : rv32imFullOutTy.wf = true := rfl

theorem rv32imStrictDecodeFns_wf : QFns.Wf (fun _ _ => rv32imStrictDecodeFns) := by
  intro var1 var2 fn1 fn2
  refine .letFn _ _ (fun _ _ => by quartz_wf_core) fun _ _ =>
    .letFn _ _ (fun _ _ => by quartz_wf_core) fun _ _ =>
    .retFn _ _ fun _ _ => by quartz_wf_core

theorem rv32imFullCore_wf : rv32imFullCore.Wf := by
  refine ⟨?_, QSeqModule.wf_bads_cons (by quartz_wf_core) QSeqModule.wf_bads_nil⟩
  intro var1 var2 fn1 fn2
  refine .letFn _ _ (fun _ _ => by quartz_wf_core) fun _ _ =>
    .letFn _ _ (fun _ _ => by quartz_wf_core) fun _ _ =>
    .letFn _ _ (fun _ _ => by quartz_wf_core) fun _ _ =>
    .letFn _ _ (fun _ _ => by quartz_wf_core) fun _ _ =>
    .letFn _ _ (fun _ _ =>
      rv32imMulDivBody_rel
        (.get _ (.var (.head _)) (.const _))
        (.get _ (.get _ (.var (.head _)) (.const _)) (.const _))
        (.get _ (.get _ (.var (.head _)) (.const _)) (.const _))) fun _ _ =>
    .letFn _ _ (fun _ _ => by quartz_wf_core) fun _ _ =>
    .retFn _ _ fun _ _ => by quartz_wf_core

theorem rv32imStrictDecodeWordNetlist_wf : rv32imStrictDecodeWordNetlist.checkWf = true :=
  flattenQFns_checkWf (fun _ _ => rv32imStrictDecodeFns) rv32imStrictDecodeFns_wf

theorem rv32imFullCoreWordNetlist_wf : rv32imFullCoreWordNetlist.checkWf = true :=
  flattenQSeq_checkWf rv32imFullCore rv32imFullCore_wf

theorem rv32imStrictDecodeFns_equiv_spec (instr : BitVec 32) :
    rv32imStrictDecToSpec ((@rv32imStrictDecodeFns QType.interp QType.interpFn).interp instr) =
      decodeRv32imStrict instr := by
  have hAnd (x y : Bool) : BitVec.ofBool x &&& BitVec.ofBool y = BitVec.ofBool (x && y) := by
    cases x <;> cases y <;> rfl
  have hOr (x y : Bool) : BitVec.ofBool x ||| BitVec.ofBool y = BitVec.ofBool (x || y) := by
    cases x <;> cases y <;> rfl
  have hNot (x : Bool) : ~~~BitVec.ofBool x = BitVec.ofBool (!x) := by
    cases x <;> rfl
  have hIteB (c a b : Bool) :
      (if c = true then BitVec.ofBool a else BitVec.ofBool b) =
        BitVec.ofBool (if c = true then a else b) := by
    cases c <;> rfl
  have hAluIte (c : Bool) (x : BitVec 4) :
      AluOp.ofBv (if c = true then x else 0#4) = if c = true then AluOp.ofBv x else .add := by
    cases c <;> rfl
  have hBrIte (c : Bool) (x : BitVec 3) :
      BranchOp.ofBv (if c = true then x else 0#3) = if c = true then BranchOp.ofBv x else .beq := by
    cases c <;> rfl
  have hNegBeq3 (x y : BitVec 3) : (!(x == y)) = (x != y) := rfl
  have hNegBeq5 (x y : BitVec 5) : (!(x == y)) = (x != y) := rfl
  dsimp only [rv32imStrictDecodeFns, rv32imStrictCtrlBody, rv32imStrictOpsBody,
    rv32imStrictDecToSpec, decodeRv32imStrict, decodeRv32iStrict, isMulDivInstr,
    QFns.interp, instrOpcode, instrRd, instrFunct3, instrRs1, instrRs2, instrFunct7,
    immI, immS, immB, immU, immJ, qSlice, qBit, qAnd, qOr, qNot, qEqConst, qCat,
    QEExpr.interp, QExpr.interp, QPath.upd, QType.structUpdAt,
    pSCtrlAluOp, pSCtrlBrOp, pSCtrlUseImm, pSCtrlIsBranch, pSCtrlIsLui, pSCtrlIsAuipc,
    pSCtrlIsJal, pSCtrlIsJalr, pSCtrlIsLoad, pSCtrlIsStore, pSCtrlIsFence, pSCtrlIsEcall,
    pSCtrlIsEbreak, pSCtrlIsIllegal, pSCtrlRegWe, pSCtrlIsMulDiv, pSCtrlMulDivOp,
    pSOpsMemF3, pSOpsRd, pSOpsRs1, pSOpsRs2, pSOpsImm, pSDecCtrl, pSDecOps,
    rv32imStrictCtrlTy, rv32imStrictOpsTy, rv32imStrictDecOutTy,
    QType.default, QType.defaultStruct, QUnop.interp, QBinop.interp]
  simp only [show (1#1 : BitVec 1) = BitVec.ofBool true from rfl,
    hAnd, hOr, hNot, ofBool_bne_zero, hIteB, hAluIte, hBrIte, hNegBeq3, hNegBeq5, BitVec.cast_eq]
  by_cases hm : (instr.extractLsb' 0 7 == opcOp && instr.extractLsb' 25 7 == funct7MulDiv) = true
  · have hmParts := Bool.and_eq_true _ _ |>.mp hm
    have hopc : instr.extractLsb' 0 7 = opcOp := beq_iff_eq.mp hmParts.1
    have hf7 : instr.extractLsb' 25 7 = funct7MulDiv := beq_iff_eq.mp hmParts.2
    have hneEcall : (instr == instrEcall) = false := by
      apply beq_false_of_ne; intro h
      have := congrArg (fun x => x.extractLsb' 0 7) h; rw [hopc] at this; cases this
    have hneEbreak : (instr == instrEbreak) = false := by
      apply beq_false_of_ne; intro h
      have := congrArg (fun x => x.extractLsb' 0 7) h; rw [hopc] at this; cases this
    simp only [hopc, hf7, hneEcall, hneEbreak,
      opcOp, opcOpImm, opcBranch, opcLui, opcAuipc, opcJal, opcJalr, opcLoad, opcStore,
      opcMiscMem, funct7MulDiv]
    simp [Bool.and_false, Bool.false_and, Bool.or_false, Bool.or_true]
  · have hmf : (instr.extractLsb' 0 7 == opcOp && instr.extractLsb' 25 7 == funct7MulDiv) = false :=
      Bool.eq_false_iff.mpr hm
    simp only [hmf, Bool.false_eq_true, ↓reduceIte, Bool.or_false]
    congr 1
    congr 1 <;>
      first
      | rfl
      | (simp only [Bool.and_assoc, Bool.or_assoc]; rfl)
      | (by_cases hf3_1 : (instr.extractLsb' 12 3 == 1#3) = true <;>
         by_cases hf3_5 : (instr.extractLsb' 12 3 == 5#3) = true <;>
         simp [hf3_1, hf3_5, Bool.and_assoc, Bool.or_assoc])

end LeanQbe.T.Examples.Quartz.Rv32im.Cpu
