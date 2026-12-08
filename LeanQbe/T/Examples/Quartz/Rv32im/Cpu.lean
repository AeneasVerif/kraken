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

end LeanQbe.T.Examples.Quartz.Rv32im.Cpu
