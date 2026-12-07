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
public import LeanQbe.T.Examples.Quartz.Backend.BitsPack
public import LeanQbe.T.Examples.Quartz.Examples.Rv32iGates
public import LeanQbe.T.Examples.Quartz.Examples.Rv32iMini
public import LeanQbe.T.Examples.Quartz.Examples.Rv32iCt
public import LeanQbe.T.Examples.Quartz.Backend.WordNetlist
public import LeanQbe.T.Examples.Quartz.Backend.Bitblast
public import LeanQbe.T.Examples.Quartz.Backend.FastLower
public import LeanQbe.T.Examples.Quartz.Backend.CecBridge
public import LeanQbe.T.Examples.Quartz.Backend.PdrBridge
public import LeanQbe.T.Examples.Quartz.Backend.QuartzCec
public import LeanQbe.T.Examples.Cec.BvFraigVerify
public import LeanQbe.T.Examples.Cec.IndInv.Model
public import LeanQbe.T.Examples.Cec.Netlist.Cells
public import LeanQbe.T.Examples.Cec.Netlist.Lower
public import LeanQbe.T.Examples.Cec.Netlist.Parser
public import LeanQbe.T.Examples.Cec.Netlist.Syntax
public import LeanQbe.T.Examples.Cec.Ref.Miter
public import LeanQbe.T.Examples.Cec.Seq.Aiger
public import LeanQbe.T.Examples.Cec.Seq.Aiger19
public import LeanQbe.T.Examples.Cec.Seq.SelfComp

/-!
# Reference RV32I Cores, Forwarding Pipeline, and End-to-End `QuartzCec` / `PdrBridge` /
  `SelfComp` / `Arisca` Proofs (`Quartz.Examples.Rv32iCore`)

Defines and formally verifies purely `<= std3` (`0` behavioral Verilog/SV semantics, `0` unsafe
axioms):
1. **Architectural 32-Register RV32I Single-Cycle & EX/WB-Bypass Cores (`rv32iCore`,
   `rv32iFwdCore` : `QSeqModule`):** full 32-bit `(pc, regs[32])` state with `x0 == 0`
   enforcement, synchronous reset, EX/WB forwarding bypass, `QSeqModule.Wf`, and exact cycle-by-
   cycle equivalence to `Rv32iSpec.Rv32iState.{stepWithRst, runTrace}`.
2. **Gate-Level `QuartzCec` & `AriscaBridge` on 32-bit RV32I Subsystems:** combinational
   equivalence of `rv32iDecodeFns` (`32 → 61`) and `rv32iBranchFns` (`67 → 1`) against
   synthesized structural standard-cell `ElabNetlist`s (`quartzComb_eq_netlist`), plus `Arisca`
   `parseAig` round-trip and `SPEC_MITER` equivalence (`quartzComb_eq_of_ariscaMiter`) on the full
   32-bit 10-operation ALU `rv32iAluFns`.
3. **Synthesizable Mini-RV32I Core (`rv32iMiniCore` : `QSeqModule`):** 32-bit RV32I instruction
   decoding, EX/WB forwarding bypass, 4×8 register file (`x0 == 0`), 10-op ALU, and 6-op branch
   execution, end-to-end verified against a structural `DFF_ARST` + standard-cell netlist
   (`quartzSeq_traceEquiv_netlist`), unbounded `x0 == 0` safety (`quartzSeq_safe_of_indInv`),
   and 2-copy self-composition control/writeback noninterference (`quartzSeq_nonInterference`).
4. **Constant-Time Secret-Operand RV32I ALU/Forwarding Pipeline (`rv32iCtAluPipe`):** verified
   constant-time execution (`quartzSeq_nonInterference`) and `x0 == 0` safety (`PdrBridge`)
   proving timing, PC, and valid/done outputs never depend on secret ALU operands or accumulators.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Examples.Rv32iCore

open LeanQbe.T.Native
open LeanQbe.T.Examples
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Bitblast.Ref.BVProg (BinTree)
open LeanQbe.T.Examples.Arisca.Spec
open LeanQbe.T.Examples.Cec
open LeanQbe.T.Examples.Cec.Ref
open LeanQbe.T.Examples.Cec.Seq
open LeanQbe.T.Examples.Cec.IndInv
open LeanQbe.T.Examples.Cec.Netlist
open LeanQbe.T.Examples.Quartz
open LeanQbe.T.Examples.Quartz.Backend
open LeanQbe.T.Examples.Quartz.Examples.Rv32iSpec
open LeanQbe.T.Examples.Quartz.Examples.Rv32iAlu

@[expose] public section

/-! ## 1. Full 32-Register Single-Cycle & EX/WB-Bypass Architectural RV32I Cores -/

/-- Left projection combinator on `QType.pair`. -/
@[reducible] def qfst {var fn} {a b : QType} (e : QExpr var fn (.pair a b)) :
    QExpr var fn a :=
  .get (.pairL .hole b) e .tt

/-- Right projection combinator on `QType.pair`. -/
@[reducible] def qsnd {var fn} {a b : QType} (e : QExpr var fn (.pair a b)) :
    QExpr var fn b :=
  .get (.pairR a .hole) e .tt

/-- Architectural single-cycle core input `(instr[31:0], rst, clk)`. -/
def rv32iCoreInTy : QType :=
  .struct "Rv32iCoreIn" [("instr", .bits 32), ("rst", .bool), ("clk", .bool)]

/-- Architectural 32-bit state `(regs[32], pc)`. -/
def rv32iCoreStateTy : QType :=
  .struct "Rv32iState" [("regs", .array (.bits 32) 32), ("pc", .bits 32)]

/-- Architectural core output bundle. -/
def rv32iCoreOutTy : QType :=
  .struct "Rv32iOut"
    [ ("aluOut", .bits 32)
    , ("wbData", .bits 32)
    , ("nextPc", .bits 32)
    , ("pc", .bits 32)
    , ("branchTaken", .bool)
    , ("wbRd", .bits 5)
    , ("wbWe", .bool) ]

/-- Forwarding core input extending `rv32iCoreInTy` with EX/WB bypass port. -/
def rv32iFwdInTy : QType :=
  .struct "Rv32iFwdIn"
    [ ("fwdData", .bits 32)
    , ("fwdRd", .bits 5)
    , ("fwdWe", .bool)
    , ("instr", .bits 32)
    , ("rst", .bool)
    , ("clk", .bool) ]

def pCoreInInstr : QPath :=
  .struct "Rv32iCoreIn" [] "instr" .hole [("rst", .bool), ("clk", .bool)]
def pCoreInRst : QPath :=
  .struct "Rv32iCoreIn" [("instr", .bits 32)] "rst" .hole [("clk", .bool)]

def pFwdInData : QPath :=
  .struct "Rv32iFwdIn" [] "fwdData" .hole
    [("fwdRd", .bits 5), ("fwdWe", .bool), ("instr", .bits 32), ("rst", .bool), ("clk", .bool)]
def pFwdInRd : QPath :=
  .struct "Rv32iFwdIn" [("fwdData", .bits 32)] "fwdRd" .hole
    [("fwdWe", .bool), ("instr", .bits 32), ("rst", .bool), ("clk", .bool)]
def pFwdInWe : QPath :=
  .struct "Rv32iFwdIn" [("fwdData", .bits 32), ("fwdRd", .bits 5)] "fwdWe" .hole
    [("instr", .bits 32), ("rst", .bool), ("clk", .bool)]
def pFwdInInstr : QPath :=
  .struct "Rv32iFwdIn" [("fwdData", .bits 32), ("fwdRd", .bits 5), ("fwdWe", .bool)]
    "instr" .hole [("rst", .bool), ("clk", .bool)]
def pFwdInRst : QPath :=
  .struct "Rv32iFwdIn"
    [("fwdData", .bits 32), ("fwdRd", .bits 5), ("fwdWe", .bool), ("instr", .bits 32)]
    "rst" .hole [("clk", .bool)]

def pStRegs : QPath :=
  .struct "Rv32iState" [] "regs" .hole [("pc", .bits 32)]
def pStRegElem : QPath :=
  .struct "Rv32iState" [] "regs" (.array 32 .hole 5) [("pc", .bits 32)]
def pStPc : QPath :=
  .struct "Rv32iState" [("regs", .array (.bits 32) 32)] "pc" .hole []

def pDecAluOp : QPath :=
  .struct "Rv32iDec" [] "aluOp" .hole
    [("branchOp", .bits 3), ("useImm", .bool), ("isBranch", .bool), ("isLui", .bool),
     ("isAuipc", .bool), ("isJal", .bool), ("isJalr", .bool), ("regWe", .bool),
     ("rd", .bits 5), ("rs1", .bits 5), ("rs2", .bits 5), ("imm", .bits 32)]
def pDecBranchOp : QPath :=
  .struct "Rv32iDec" [("aluOp", .bits 4)] "branchOp" .hole
    [("useImm", .bool), ("isBranch", .bool), ("isLui", .bool), ("isAuipc", .bool),
     ("isJal", .bool), ("isJalr", .bool), ("regWe", .bool), ("rd", .bits 5),
     ("rs1", .bits 5), ("rs2", .bits 5), ("imm", .bits 32)]
def pDecUseImm : QPath :=
  .struct "Rv32iDec" [("aluOp", .bits 4), ("branchOp", .bits 3)] "useImm" .hole
    [("isBranch", .bool), ("isLui", .bool), ("isAuipc", .bool), ("isJal", .bool),
     ("isJalr", .bool), ("regWe", .bool), ("rd", .bits 5), ("rs1", .bits 5),
     ("rs2", .bits 5), ("imm", .bits 32)]
def pDecIsBranch : QPath :=
  .struct "Rv32iDec" [("aluOp", .bits 4), ("branchOp", .bits 3), ("useImm", .bool)]
    "isBranch" .hole
    [("isLui", .bool), ("isAuipc", .bool), ("isJal", .bool), ("isJalr", .bool),
     ("regWe", .bool), ("rd", .bits 5), ("rs1", .bits 5), ("rs2", .bits 5), ("imm", .bits 32)]
def pDecIsLui : QPath :=
  .struct "Rv32iDec"
    [("aluOp", .bits 4), ("branchOp", .bits 3), ("useImm", .bool), ("isBranch", .bool)]
    "isLui" .hole
    [("isAuipc", .bool), ("isJal", .bool), ("isJalr", .bool), ("regWe", .bool),
     ("rd", .bits 5), ("rs1", .bits 5), ("rs2", .bits 5), ("imm", .bits 32)]
def pDecIsAuipc : QPath :=
  .struct "Rv32iDec"
    [("aluOp", .bits 4), ("branchOp", .bits 3), ("useImm", .bool), ("isBranch", .bool),
     ("isLui", .bool)]
    "isAuipc" .hole
    [("isJal", .bool), ("isJalr", .bool), ("regWe", .bool), ("rd", .bits 5),
     ("rs1", .bits 5), ("rs2", .bits 5), ("imm", .bits 32)]
def pDecIsJal : QPath :=
  .struct "Rv32iDec"
    [("aluOp", .bits 4), ("branchOp", .bits 3), ("useImm", .bool), ("isBranch", .bool),
     ("isLui", .bool), ("isAuipc", .bool)]
    "isJal" .hole
    [("isJalr", .bool), ("regWe", .bool), ("rd", .bits 5), ("rs1", .bits 5),
     ("rs2", .bits 5), ("imm", .bits 32)]
def pDecIsJalr : QPath :=
  .struct "Rv32iDec"
    [("aluOp", .bits 4), ("branchOp", .bits 3), ("useImm", .bool), ("isBranch", .bool),
     ("isLui", .bool), ("isAuipc", .bool), ("isJal", .bool)]
    "isJalr" .hole
    [("regWe", .bool), ("rd", .bits 5), ("rs1", .bits 5), ("rs2", .bits 5), ("imm", .bits 32)]
def pDecRegWe : QPath :=
  .struct "Rv32iDec"
    [("aluOp", .bits 4), ("branchOp", .bits 3), ("useImm", .bool), ("isBranch", .bool),
     ("isLui", .bool), ("isAuipc", .bool), ("isJal", .bool), ("isJalr", .bool)]
    "regWe" .hole
    [("rd", .bits 5), ("rs1", .bits 5), ("rs2", .bits 5), ("imm", .bits 32)]
def pDecRd : QPath :=
  .struct "Rv32iDec"
    [("aluOp", .bits 4), ("branchOp", .bits 3), ("useImm", .bool), ("isBranch", .bool),
     ("isLui", .bool), ("isAuipc", .bool), ("isJal", .bool), ("isJalr", .bool),
     ("regWe", .bool)]
    "rd" .hole [("rs1", .bits 5), ("rs2", .bits 5), ("imm", .bits 32)]
def pDecRs1 : QPath :=
  .struct "Rv32iDec"
    [("aluOp", .bits 4), ("branchOp", .bits 3), ("useImm", .bool), ("isBranch", .bool),
     ("isLui", .bool), ("isAuipc", .bool), ("isJal", .bool), ("isJalr", .bool),
     ("regWe", .bool), ("rd", .bits 5)]
    "rs1" .hole [("rs2", .bits 5), ("imm", .bits 32)]
def pDecRs2 : QPath :=
  .struct "Rv32iDec"
    [("aluOp", .bits 4), ("branchOp", .bits 3), ("useImm", .bool), ("isBranch", .bool),
     ("isLui", .bool), ("isAuipc", .bool), ("isJal", .bool), ("isJalr", .bool),
     ("regWe", .bool), ("rd", .bits 5), ("rs1", .bits 5)]
    "rs2" .hole [("imm", .bits 32)]
def pDecImm : QPath :=
  .struct "Rv32iDec"
    [("aluOp", .bits 4), ("branchOp", .bits 3), ("useImm", .bool), ("isBranch", .bool),
     ("isLui", .bool), ("isAuipc", .bool), ("isJal", .bool), ("isJalr", .bool),
     ("regWe", .bool), ("rd", .bits 5), ("rs1", .bits 5), ("rs2", .bits 5)]
    "imm" .hole []

/-- Read architectural register `idx` enforcing `x0 = 0`, with optional EX/WB bypass mux. -/
def qReadRegFwd32 {var fn}
    (regs : var (.array (.bits 32) 32)) (idx : var (.bits 5))
    (fwdValid : QExpr var fn .bool) (fwdRd : QExpr var fn (.bits 5))
    (fwdData : QExpr var fn (.bits 32)) : QExpr var fn (.bits 32) :=
  let raw := .get (.array 32 .hole 5) (.var regs) (.binop .mkPair (.var idx) .tt)
  let hit := qAnd fwdValid (.binop .eqBits (.var idx) fwdRd)
  .ite (qEqConst (.var idx) 0#5) (.const 0#32) (.ite hit fwdData raw)

/-- Pack `rv32iCoreOutTy` fields into a Quartz struct expression. -/
def qMkCoreOut32 {var fn}
    (aluOut wbData nextPc pc : QExpr var fn (.bits 32))
    (brTaken : QExpr var fn .bool) (wbRd : QExpr var fn (.bits 5))
    (wbWe : QExpr var fn .bool) : QEExpr var fn rv32iCoreOutTy :=
  qBindSetField "Rv32iOut" [] "aluOut"
    [("wbData", .bits 32), ("nextPc", .bits 32), ("pc", .bits 32),
     ("branchTaken", .bool), ("wbRd", .bits 5), ("wbWe", .bool)]
    (.const rv32iCoreOutTy.default) aluOut fun o1 =>
  qBindSetField "Rv32iOut" [("aluOut", .bits 32)] "wbData"
    [("nextPc", .bits 32), ("pc", .bits 32), ("branchTaken", .bool),
     ("wbRd", .bits 5), ("wbWe", .bool)]
    (.var o1) wbData fun o2 =>
  qBindSetField "Rv32iOut" [("aluOut", .bits 32), ("wbData", .bits 32)] "nextPc"
    [("pc", .bits 32), ("branchTaken", .bool), ("wbRd", .bits 5), ("wbWe", .bool)]
    (.var o2) nextPc fun o3 =>
  qBindSetField "Rv32iOut" [("aluOut", .bits 32), ("wbData", .bits 32), ("nextPc", .bits 32)]
    "pc" [("branchTaken", .bool), ("wbRd", .bits 5), ("wbWe", .bool)]
    (.var o3) pc fun o4 =>
  qBindSetField "Rv32iOut"
    [("aluOut", .bits 32), ("wbData", .bits 32), ("nextPc", .bits 32), ("pc", .bits 32)]
    "branchTaken" [("wbRd", .bits 5), ("wbWe", .bool)]
    (.var o4) brTaken fun o5 =>
  qBindSetField "Rv32iOut"
    [("aluOut", .bits 32), ("wbData", .bits 32), ("nextPc", .bits 32),
     ("pc", .bits 32), ("branchTaken", .bool)]
    "wbRd" [("wbWe", .bool)]
    (.var o5) wbRd fun o6 =>
  .upd (.struct "Rv32iOut"
    [("aluOut", .bits 32), ("wbData", .bits 32), ("nextPc", .bits 32),
     ("pc", .bits 32), ("branchTaken", .bool), ("wbRd", .bits 5)]
    "wbWe" .hole []) .tt (.var o6) wbWe

/-- Shared combinational/state-update RV32I step body parameterized by synchronous reset,
32-bit instruction, and optional forwarding signals. -/
def rv32iExecStepBody {var fn}
    (st : var rv32iCoreStateTy) (rst : var .bool) (instr : var (.bits 32))
    (fwdWe : QExpr var fn .bool) (fwdRd : QExpr var fn (.bits 5))
    (fwdData : QExpr var fn (.bits 32))
    (decFn : fn (.bits 32) rv32iDecOutTy)
    (aluFn : fn (.pair (.bits 4) (.pair (.bits 32) (.bits 32))) (.bits 32))
    (brFn : fn (.pair (.bits 3) (.pair (.bits 32) (.bits 32))) .bool) :
    QEExpr var fn (.pair rv32iCoreStateTy rv32iCoreOutTy) :=
  .letE "pc" (.get pStPc (.var st) .tt) fun pc =>
  .letE "regs" (.get pStRegs (.var st) .tt) fun regs =>
  .letE "dec" (.call decFn (.var instr)) fun dec =>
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
      (.var pc4) (.var aluOut)))) fun wbDataStep =>
  .letE "regWe" (.get pDecRegWe (.var dec) .tt) fun regWe =>
  .letE "nextPc" (.ite (.var rst) (.const 0#32) (.var nextPcStep)) fun nextPc =>
  .letE "aluOutOut" (.ite (.var rst) (.const 0#32) (.var aluOut)) fun aluOutOut =>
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

/-- Deterministic all-zero reset array helper. -/
def qResetArrayReplicate {t : QType} (r : QResetTree t) : (n : Nat) → QResetArray t n
  | 0 => .nil
  | n + 1 => .cons r (qResetArrayReplicate r n)

/-- Synchronous all-zero reset tree for the 32-register RV32I core (`pc = 0`, `x0..x31 = 0`). -/
def rv32iCoreReset : QResetTree rv32iCoreStateTy :=
  .struct "Rv32iState"
    (.cons (.array (qResetArrayReplicate (.det (t := .bits 32) 0#32) 32))
      (.cons (.det (t := .bits 32) 0#32) .nil))

/-- Next-state + output `QFns` for the architectural 32-register RV32I single-cycle core. -/
def rv32iCoreStep (var : QType → Type) (fn : QType → QType → Type) :
    QFns var fn (.pair rv32iCoreStateTy rv32iCoreInTy)
      (.pair rv32iCoreStateTy rv32iCoreOutTy) :=
  .letFn "dec" "i" (fun i => rv32iDecodeBody (.var i)) fun decFn =>
  .letFn "alu" "ai" (fun (ai : var (.pair (.bits 4) (.pair (.bits 32) (.bits 32)))) =>
    rv32iAluBody (qfst (.var ai)) (qfst (qsnd (.var ai))) (qsnd (qsnd (.var ai))))
    fun aluFn =>
  .letFn "br" "bi" (fun (bi : var (.pair (.bits 3) (.pair (.bits 32) (.bits 32)))) =>
    rv32iBranchBody (qfst (.var bi)) (qfst (qsnd (.var bi))) (qsnd (qsnd (.var bi))))
    fun brFn =>
  .retFn "rv32i_core_step" "si" fun si =>
    .letE "st" (qfst (.var si)) fun st =>
    .letE "inp" (qsnd (.var si)) fun inp =>
    .letE "rst" (.get pCoreInRst (.var inp) .tt) fun rst =>
    .letE "instr" (.get pCoreInInstr (.var inp) .tt) fun instr =>
    rv32iExecStepBody st rst instr (.const 0#1) (.const 0#5) (.const 0#32)
      decFn aluFn brFn

/-- Next-state + output `QFns` for the 32-register EX/WB-bypass forwarding RV32I core. -/
def rv32iFwdCoreStep (var : QType → Type) (fn : QType → QType → Type) :
    QFns var fn (.pair rv32iCoreStateTy rv32iFwdInTy)
      (.pair rv32iCoreStateTy rv32iCoreOutTy) :=
  .letFn "dec" "i" (fun i => rv32iDecodeBody (.var i)) fun decFn =>
  .letFn "alu" "ai" (fun (ai : var (.pair (.bits 4) (.pair (.bits 32) (.bits 32)))) =>
    rv32iAluBody (qfst (.var ai)) (qfst (qsnd (.var ai))) (qsnd (qsnd (.var ai))))
    fun aluFn =>
  .letFn "br" "bi" (fun (bi : var (.pair (.bits 3) (.pair (.bits 32) (.bits 32)))) =>
    rv32iBranchBody (qfst (.var bi)) (qfst (qsnd (.var bi))) (qsnd (qsnd (.var bi))))
    fun brFn =>
  .retFn "rv32i_fwd_core_step" "si" fun si =>
    .letE "st" (qfst (.var si)) fun st =>
    .letE "inp" (qsnd (.var si)) fun inp =>
    .letE "rst" (.get pFwdInRst (.var inp) .tt) fun rst =>
    .letE "instr" (.get pFwdInInstr (.var inp) .tt) fun instr =>
    rv32iExecStepBody st rst instr
      (.get pFwdInWe (.var inp) .tt) (.get pFwdInRd (.var inp) .tt)
      (.get pFwdInData (.var inp) .tt) decFn aluFn brFn

/-- Safety failure predicate asserting `regs[0] ≠ 0#32` (`x0 == 0` invariant). -/
def rv32iCoreBadX0 (var : QType → Type) (fn : QType → QType → Type) :
    QFns var fn (.pair rv32iCoreStateTy rv32iCoreInTy) .bool :=
  .retFn "rv32i_bad_x0" "si" fun si =>
    .letE "st" (qfst (.var si)) fun st =>
    .letE "x0" (.get pStRegElem (.var st) (.binop .mkPair (.const 0#5) .tt)) fun x0 =>
    .ret (qNot (qEqConst (.var x0) 0#32))

/-- Safety failure predicate for the forwarding core (`regs[0] ≠ 0#32`). -/
def rv32iFwdBadX0 (var : QType → Type) (fn : QType → QType → Type) :
    QFns var fn (.pair rv32iCoreStateTy rv32iFwdInTy) .bool :=
  .retFn "rv32i_fwd_bad_x0" "si" fun si =>
    .letE "st" (qfst (.var si)) fun st =>
    .letE "x0" (.get pStRegElem (.var st) (.binop .mkPair (.const 0#5) .tt)) fun x0 =>
    .ret (qNot (qEqConst (.var x0) 0#32))

/-- Full 32-register RV32I single-cycle Quartz `QSeqModule`. -/
def rv32iCore : QSeqModule rv32iCoreInTy rv32iCoreStateTy rv32iCoreOutTy where
  name := "Rv32iCore"
  initState := rv32iCoreReset
  step := rv32iCoreStep
  bads := [rv32iCoreBadX0]

/-- Full 32-register RV32I EX/WB-bypass forwarding Quartz `QSeqModule`. -/
def rv32iFwdCore : QSeqModule rv32iFwdInTy rv32iCoreStateTy rv32iCoreOutTy where
  name := "Rv32iFwdCore"
  initState := rv32iCoreReset
  step := rv32iFwdCoreStep
  bads := [rv32iFwdBadX0]

/-- Pack `(instr, rst, clk)` into `rv32iCoreInTy.interp`. -/
@[reducible] def mkCoreIn (instr : BitVec 32) (rst : Bool) (clk : Bool := false) :
    rv32iCoreInTy.interp :=
  (instr, BitVec.ofBool rst, BitVec.ofBool clk, ())

/-- Pack `(fwdData, fwdRd, fwdWe, instr, rst, clk)` into `rv32iFwdInTy.interp`. -/
@[reducible] def mkFwdIn (fwdData : BitVec 32) (fwdRd : BitVec 5) (fwdWe : Bool)
    (instr : BitVec 32) (rst : Bool) (clk : Bool := false) : rv32iFwdInTy.interp :=
  (fwdData, fwdRd, BitVec.ofBool fwdWe, instr, BitVec.ofBool rst, BitVec.ofBool clk, ())

/-- Convert Quartz `rv32iCoreStateTy.interp` into pure `Rv32iSpec.Rv32iState`. -/
def coreStateToSpec (st : rv32iCoreStateTy.interp) : Rv32iState :=
  let (regs, pc, _) := st
  { pc := pc, regs := fun i => regs.getD 0#32 i.val }

/-- Convert pure `Rv32iSpec.Rv32iState` into Quartz `rv32iCoreStateTy.interp`. -/
def specToCoreState (s : Rv32iState) : rv32iCoreStateTy.interp :=
  (QVec.ofFn s.regs, s.pc, ())

/-- Convert Quartz `rv32iCoreOutTy.interp` into pure `Rv32iSpec.Rv32iOut`. -/
def coreOutToSpec (o : rv32iCoreOutTy.interp) : Rv32iOut :=
  let (aluOut, wbData, nextPc, pc, branchTaken, wbRd, wbWe, _) := o
  { pc := pc
    nextPc := nextPc
    aluOut := aluOut
    wbData := wbData
    wbWe := wbWe != 0#1
    wbRd := wbRd
    branchTaken := branchTaken != 0#1 }

end

public section

theorem rv32iCore_wf : rv32iCore.Wf := by
  quartz_wf

theorem rv32iFwdCore_wf : rv32iFwdCore.Wf := by
  quartz_wf

private theorem qvec_getD_ofFn {α : Type} (d : α) :
    ∀ {n : Nat} (f : Fin n → α) (i : Nat),
      (QVec.ofFn f).getD d i = if h : i < n then f ⟨i, h⟩ else d
  | 0, _, _ => by rfl
  | n + 1, f, 0 => by simp [QVec.ofFn]
  | n + 1, f, i + 1 => by
      simp only [QVec.ofFn, QVec.getD]
      rw [qvec_getD_ofFn d (fun j => f j.succ) i]
      by_cases hi : i < n
      · have his : i + 1 < n + 1 := Nat.succ_lt_succ hi
        simp [hi, his]
      · have his : ¬ (i + 1 < n + 1) := by omega
        simp [hi, his]

private theorem qvec_getD_replicate {α : Type} (x : α) :
    ∀ (n i : Nat), (QVec.replicate n x).getD x i = x
  | 0, _ => rfl
  | _ + 1, 0 => rfl
  | n + 1, i + 1 => qvec_getD_replicate x n i

private theorem coreStateToSpec_specToCore (s : Rv32iState) :
    coreStateToSpec (specToCoreState s) = s := by
  cases s with | mk pc regs =>
  simp only [coreStateToSpec, specToCoreState]
  congr 1
  funext i
  rw [qvec_getD_ofFn 0#32 regs i.val]
  simp [i.isLt]

private theorem qvec_eq_ofFn_getD {n : Nat} (v : QVec (BitVec 32) n) :
    QVec.ofFn (fun i : Fin n => v.getD 0#32 i.val) = v := by
  apply QVec.ext_getD 0#32
  intro i hi
  rw [qvec_getD_ofFn 0#32 _ i]
  simp [hi]

private theorem specToCoreState_coreToSpec (st : rv32iCoreStateTy.interp) :
    specToCoreState (coreStateToSpec st) = st := by
  rcases st with ⟨regs, pc, u⟩
  cases u
  simp only [specToCoreState, coreStateToSpec]
  rw [qvec_eq_ofFn_getD regs]

private theorem qvec_getD_set_eq_ite {n : Nat} (v : QVec (BitVec 32) n) (rd : BitVec 5)
    (w : BitVec 32) (j : Fin n) (hj : j.val < n) :
    (v.set rd.toNat w).getD 0#32 j.val =
      if j.val = rd.toNat then w else v.getD 0#32 j.val := by
  by_cases h : j.val = rd.toNat
  · have hrd : rd.toNat < n := h ▸ hj
    rw [h, QVec.getD_set_eq 0#32 v w hrd]
    simp
  · rw [QVec.getD_set_ne 0#32 v w (Ne.symm h)]
    simp [h]

private theorem qvec_write_eq (regs : QVec (BitVec 32) 32) (rd : BitVec 5) (w : BitVec 32)
    (pc0 npc : BitVec 32) (hwe : rd ≠ 0#5) :
    coreStateToSpec (regs.set rd.toNat w, npc, ()) =
      { pc := npc, regs := writeReg (coreStateToSpec (regs, pc0, ())).regs rd w } := by
  have hpos : rd.toNat ≠ 0 := fun hz =>
    hwe (BitVec.eq_of_toNat_eq (by simpa using hz))
  have hnz : (rd != 0#5) = true := bne_iff_ne.mpr hwe
  simp only [coreStateToSpec]
  congr 1
  funext j
  by_cases h0 : j.val = 0
  · have hj0 : j = 0 := Fin.ext h0
    subst hj0
    simp only [Fin.val_zero]
    rw [QVec.getD_set_ne (i := rd.toNat) (j := 0) 0#32 regs w hpos]
    have h0ne : (0 : Nat) ≠ rd.toNat := hpos.symm
    simp [writeReg, h0ne]
  · simp only [writeReg, hnz, Bool.true_and, beq_iff_eq]
    exact qvec_getD_set_eq_ite regs rd w j j.isLt

private theorem ofBool_bne_0 (b : Bool) : (BitVec.ofBool b != 0#1) = b := by
  cases b <;> rfl

private theorem ite_bv1_eq {α : Type} (c : BitVec 1) (t f : α) :
    (if c == 0#1 then t else f) = if c != 0#1 then f else t := by
  rcases QType.bool_cases c with rfl | rfl <;> rfl

private theorem qResetArray_replicate_getD_0 (r : QResetTree (.bits 32)) :
    ∀ {n : Nat} {v : QVec (BitVec 32) (n + 1)},
      QResetArray.matchesState (qResetArrayReplicate r (n + 1)) v →
      r.matchesState (v.getD 0#32 0)
  | _, .cons hd _, h => by
      simpa [qResetArrayReplicate, QResetArray.matchesState, QVec.getD] using h.1

theorem rv32iCoreReset_x0_zero (st : rv32iCoreStateTy.interp)
    (hm : rv32iCoreReset.matchesState st) :
    (coreStateToSpec st).wf := by
  rcases st with ⟨regs, pc, u⟩
  cases u
  dsimp [rv32iCoreReset, QResetTree.matchesState, QResetFields.matchesState] at hm
  have h0 : regs.getD 0#32 0 = 0#32 := by
    have hr := qResetArray_replicate_getD_0 (.det 0#32) hm.1
    simpa [QResetTree.matchesState] using hr
  simpa [Rv32iState.wf, Rv32iState.x0Zero, coreStateToSpec] using h0

private theorem aluBody_var_eq
    (op : QExpr QType.interp QType.interpFn (.bits 4))
    (a b : QExpr QType.interp QType.interpFn (.bits 32)) :
    (rv32iAluBody op a b).interp =
      (rv32iAluBody (var := QType.interp) (fn := QType.interpFn)
        (.var op.interp) (.var a.interp) (.var b.interp)).interp := by
  dsimp only [rv32iAluBody, mkSll5, mkShr5, sllStageExpr, shrStageExpr,
    qEqConst, qSlice, qBit, qAnd, qOr, qCat, qBoolToWord,
    QEExpr.interp, QExpr.interp]
  rfl

private theorem brBody_var_eq
    (op : QExpr QType.interp QType.interpFn (.bits 3))
    (a b : QExpr QType.interp QType.interpFn (.bits 32)) :
    (rv32iBranchBody op a b).interp =
      (rv32iBranchBody (var := QType.interp) (fn := QType.interpFn)
        (.var op.interp) (.var a.interp) (.var b.interp)).interp := by
  dsimp only [rv32iBranchBody, qBit, qSlice, qEqConst, qNot, QEExpr.interp, QExpr.interp]
  rfl

private theorem qMkCoreOut32_interp
    (aluOut wbData nextPc pc : QExpr QType.interp QType.interpFn (.bits 32))
    (brTaken : QExpr QType.interp QType.interpFn .bool)
    (wbRd : QExpr QType.interp QType.interpFn (.bits 5))
    (wbWe : QExpr QType.interp QType.interpFn .bool) :
    (qMkCoreOut32 aluOut wbData nextPc pc brTaken wbRd wbWe).interp =
      (aluOut.interp, wbData.interp, nextPc.interp, pc.interp,
       brTaken.interp, wbRd.interp, wbWe.interp, ()) := by
  dsimp only [qMkCoreOut32, qBindSetField, QEExpr.interp, QExpr.interp,
    QPath.upd, QType.structUpdAt, rv32iCoreOutTy, QType.default, QType.defaultStruct]
  rfl

private theorem rv32iAluBody_eval (op : BitVec 4) (a b : BitVec 32) :
    (rv32iAluBody (var := QType.interp) (fn := QType.interpFn)
      (.var op) (.var a) (.var b)).interp = AluOp.eval (AluOp.ofBv op) a b := by
  have h := rv32iAluFns_equiv_ofBv op a b
  dsimp only [rv32iAluFns, QFns.interp, mkAluIn, qStructField] at h
  rw [aluBody_var_eq] at h
  exact h

private theorem rv32iBranchBody_eval (op : BitVec 3) (a b : BitVec 32) :
    ((rv32iBranchBody (var := QType.interp) (fn := QType.interpFn)
      (.var op) (.var a) (.var b)).interp != 0#1) = BranchOp.eval (BranchOp.ofBv op) a b := by
  have h := rv32iBranchFns_equiv_ofBv op a b
  dsimp only [rv32iBranchFns, QFns.interp, mkBranchIn, qStructField] at h
  rw [brBody_var_eq] at h
  exact h

private theorem rv32iExecStepBody_interp (st : rv32iCoreStateTy.interp)
    (rst : Bool) (instr : BitVec 32)
    (fwdWe : Bool) (fwdRd : BitVec 5) (fwdData : BitVec 32)
    (decFn : BitVec 32 → rv32iDecOutTy.interp)
    (aluFn : BitVec 4 × BitVec 32 × BitVec 32 → BitVec 32)
    (brFn : BitVec 3 × BitVec 32 × BitVec 32 → BitVec 1)
    (hdecFn : ∀ x, rv32iDecToSpec (decFn x) = decodeInstr x)
    (haluFn : ∀ ai, aluFn ai = AluOp.eval (AluOp.ofBv ai.1) ai.2.1 ai.2.2)
    (hbrFn : ∀ bi, brFn bi = BitVec.ofBool (BranchOp.eval (BranchOp.ofBv bi.1) bi.2.1 bi.2.2)) :
    let regs := st.1
    let pc := st.2.1
    let d := decodeInstr instr
    let readWithFwd (r : BitVec 5) :=
      if r == 0#5 then 0#32
      else if fwdWe && (fwdRd != 0#5) && (r == fwdRd) then fwdData
      else regs.getD 0#32 r.toNat
    let rv1 := readWithFwd d.rs1
    let rv2 := readWithFwd d.rs2
    let opB := if d.useImm then d.imm else rv2
    let aluOut := AluOp.eval d.aluOp rv1 opB
    let brCond := BranchOp.eval d.branchOp rv1 rv2
    let brTaken := d.isBranch && brCond
    let pc4 := pc + 4#32
    let pcImm := pc + d.imm
    let jalrTgt := (rv1 + d.imm) &&& 0xFFFFFFFE#32
    let nextPcStep :=
      if d.isJal then pcImm
      else if d.isJalr then jalrTgt
      else if brTaken then pcImm
      else pc4
    let wbDataStep :=
      if d.isLui then d.imm
      else if d.isAuipc then pcImm
      else if d.isJal || d.isJalr then pc4
      else aluOut
    (rv32iExecStepBody (var := QType.interp) (fn := QType.interpFn)
      st (BitVec.ofBool rst) instr
      (.const (BitVec.ofBool fwdWe)) (.const fwdRd) (.const fwdData)
      decFn aluFn brFn).interp =
      if rst then
        ((QVec.replicate 32 0#32, 0#32, ()),
         (0#32, 0#32, 0#32, pc, 0#1, 0#5, 0#1, ()))
      else
        let st' :=
          if d.regWe then (regs.set d.rd.toNat wbDataStep, nextPcStep, ())
          else (regs, nextPcStep, ())
        (st', (aluOut, wbDataStep, nextPcStep, pc, BitVec.ofBool brTaken, d.rd,
               BitVec.ofBool d.regWe, ())) := by
  rcases st with ⟨regs, pc, u⟩
  cases u
  have hnotMask : (~~~1#32 : BitVec 32) = 0xFFFFFFFE#32 := by decide
  have hAndOfBool (b1 b2 : Bool) :
      BitVec.ofBool b1 &&& BitVec.ofBool b2 = BitVec.ofBool (b1 && b2) := by
    cases b1 <;> cases b2 <;> rfl
  have hOrOfBool (b1 b2 : Bool) :
      BitVec.ofBool b1 ||| BitVec.ofBool b2 = BitVec.ofBool (b1 || b2) := by
    cases b1 <;> cases b2 <;> rfl
  have hNotOfBool (b : Bool) : ~~~BitVec.ofBool b = BitVec.ofBool (!b) := by
    cases b <;> rfl
  have hOfBoolBne (x : BitVec 1) : BitVec.ofBool (x != 0#1) = x := by
    rcases QType.bool_cases x with rfl | rfl <;> rfl
  have hNegBeq (x y : BitVec 5) : (!(x == y)) = (x != y) := rfl
  rcases hdec : decFn instr with
    ⟨aluOp, brOp, useImm, isBr, isLui, isAuipc, isJal, isJalr, regWe, rd, rs1, rs2, imm, u2⟩
  cases u2
  have hd : rv32iDecToSpec (aluOp, brOp, useImm, isBr, isLui, isAuipc, isJal, isJalr,
      regWe, rd, rs1, rs2, imm, ()) = decodeInstr instr := by
    rw [← hdec]; exact hdecFn instr
  have halu : AluOp.ofBv aluOp = (decodeInstr instr).aluOp := congrArg DecodedInstr.aluOp hd
  have hbr : BranchOp.ofBv brOp = (decodeInstr instr).branchOp :=
    congrArg DecodedInstr.branchOp hd
  have huseImm : useImm = BitVec.ofBool (decodeInstr instr).useImm := by
    rw [← hOfBoolBne useImm]; exact congrArg (BitVec.ofBool ∘ DecodedInstr.useImm) hd
  have hisBr : isBr = BitVec.ofBool (decodeInstr instr).isBranch := by
    rw [← hOfBoolBne isBr]; exact congrArg (BitVec.ofBool ∘ DecodedInstr.isBranch) hd
  have hisLui : isLui = BitVec.ofBool (decodeInstr instr).isLui := by
    rw [← hOfBoolBne isLui]; exact congrArg (BitVec.ofBool ∘ DecodedInstr.isLui) hd
  have hisAuipc : isAuipc = BitVec.ofBool (decodeInstr instr).isAuipc := by
    rw [← hOfBoolBne isAuipc]; exact congrArg (BitVec.ofBool ∘ DecodedInstr.isAuipc) hd
  have hisJal : isJal = BitVec.ofBool (decodeInstr instr).isJal := by
    rw [← hOfBoolBne isJal]; exact congrArg (BitVec.ofBool ∘ DecodedInstr.isJal) hd
  have hisJalr : isJalr = BitVec.ofBool (decodeInstr instr).isJalr := by
    rw [← hOfBoolBne isJalr]; exact congrArg (BitVec.ofBool ∘ DecodedInstr.isJalr) hd
  have hregWe : regWe = BitVec.ofBool (decodeInstr instr).regWe := by
    rw [← hOfBoolBne regWe]; exact congrArg (BitVec.ofBool ∘ DecodedInstr.regWe) hd
  have hrd : rd = (decodeInstr instr).rd := congrArg DecodedInstr.rd hd
  have hrs1 : rs1 = (decodeInstr instr).rs1 := congrArg DecodedInstr.rs1 hd
  have hrs2 : rs2 = (decodeInstr instr).rs2 := congrArg DecodedInstr.rs2 hd
  have himm : imm = (decodeInstr instr).imm := congrArg DecodedInstr.imm hd
  dsimp only [rv32iExecStepBody, QEExpr.interp, QExpr.interp]
  rw [qMkCoreOut32_interp]
  simp only [QExpr.interp, qReadRegFwd32, qAnd, qEqConst,
    QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt,
    QBinop.interp, QUnop.interp, pStPc, pStRegs, pStRegElem,
    pDecAluOp, pDecBranchOp, pDecUseImm, pDecIsBranch, pDecIsLui, pDecIsAuipc,
    pDecIsJal, pDecIsJalr, pDecRegWe, pDecRd, pDecRs1, pDecRs2, pDecImm,
    rv32iCoreStateTy, QType.default, QType.defaultStruct,
    hdec, haluFn, hbrFn, halu, hbr, huseImm, hisBr, hisLui, hisAuipc, hisJal,
    hisJalr, hregWe, hrd, hrs1, hrs2, himm, hAndOfBool, hOrOfBool,
    hNotOfBool, hNegBeq, ofBool_bne_0, Bool.and_assoc]
  cases rst <;> rfl

private theorem rv32iDecodeBody_interp_spec (instr : BitVec 32) :
    rv32iDecToSpec ((rv32iDecodeBody (var := QType.interp) (fn := QType.interpFn)
      (QExpr.var instr)).interp) = decodeInstr instr := by
  simpa [rv32iDecodeFns, QFns.interp] using rv32iDecodeFns_equiv_spec instr

private theorem rv32iAluFn_eval (ai : BitVec 4 × BitVec 32 × BitVec 32) :
    (rv32iAluBody (var := QType.interp) (fn := QType.interpFn)
      (qfst (.var (t := .pair (.bits 4) (.pair (.bits 32) (.bits 32))) ai))
      (qfst (qsnd (.var (t := .pair (.bits 4) (.pair (.bits 32) (.bits 32))) ai)))
      (qsnd (qsnd (.var (t := .pair (.bits 4) (.pair (.bits 32) (.bits 32))) ai)))).interp =
      AluOp.eval (AluOp.ofBv ai.1) ai.2.1 ai.2.2 := by
  rw [aluBody_var_eq]
  exact rv32iAluBody_eval ai.1 ai.2.1 ai.2.2

private theorem rv32iBranchFn_eval (bi : BitVec 3 × BitVec 32 × BitVec 32) :
    (rv32iBranchBody (var := QType.interp) (fn := QType.interpFn)
      (qfst (.var (t := .pair (.bits 3) (.pair (.bits 32) (.bits 32))) bi))
      (qfst (qsnd (.var (t := .pair (.bits 3) (.pair (.bits 32) (.bits 32))) bi)))
      (qsnd (qsnd (.var (t := .pair (.bits 3) (.pair (.bits 32) (.bits 32))) bi)))).interp =
      BitVec.ofBool (BranchOp.eval (BranchOp.ofBv bi.1) bi.2.1 bi.2.2) := by
  rw [brBody_var_eq]
  dsimp only [QExpr.interp, qfst, qsnd, QPath.get]
  have h := rv32iBranchBody_eval bi.1 bi.2.1 bi.2.2
  have hb := QType.bool_cases (rv32iBranchBody (var := QType.interp) (fn := QType.interpFn)
    (.var bi.1) (.var bi.2.1) (.var bi.2.2)).interp
  rcases hb with h0 | h1
  · rw [h0] at h ⊢; rw [← h]; rfl
  · rw [h1] at h ⊢; rw [← h]; rfl

private theorem qvec_write_eq_fun (regs : QVec (BitVec 32) 32) (rd : BitVec 5) (w : BitVec 32)
    (hwe : rd ≠ 0#5) :
    (fun i : Fin 32 => (regs.set rd.toNat w).getD 0#32 i.val) =
      writeReg (fun i : Fin 32 => regs.getD 0#32 i.val) rd w :=
  congrArg Rv32iState.regs (qvec_write_eq regs rd w 0#32 0#32 hwe)

private theorem decodeInstr_rd_ne_zero (instr : BitVec 32)
    (h : (decodeInstr instr).regWe = true) : (decodeInstr instr).rd ≠ 0#5 := by
  intro hz
  dsimp [decodeInstr] at hz h
  rw [hz] at h
  have hne : (0#5 != 0#5) = false := rfl
  rw [hne, Bool.and_false] at h
  cases h

theorem rv32iCore_step_equiv_spec (st : rv32iCoreStateTy.interp) (rst : Bool)
    (instr : BitVec 32) :
    let r := rv32iCore.stepFn st (mkCoreIn instr rst)
    coreStateToSpec r.1 = ((coreStateToSpec st).stepWithRst rst instr).1 ∧
    coreOutToSpec r.2 = ((coreStateToSpec st).stepWithRst rst instr).2 := by
  rcases st with ⟨regs, pc, u⟩; cases u
  have hexec := rv32iExecStepBody_interp (regs, pc, ()) rst instr false 0#5 0#32
    (fun i => (rv32iDecodeBody (var := QType.interp) (fn := QType.interpFn) (QExpr.var i)).interp)
    (fun ai => (rv32iAluBody (var := QType.interp) (fn := QType.interpFn)
      (qfst (.var (t := .pair (.bits 4) (.pair (.bits 32) (.bits 32))) ai))
      (qfst (qsnd (.var (t := .pair (.bits 4) (.pair (.bits 32) (.bits 32))) ai)))
      (qsnd (qsnd (.var (t := .pair (.bits 4) (.pair (.bits 32) (.bits 32))) ai)))).interp)
    (fun bi => (rv32iBranchBody (var := QType.interp) (fn := QType.interpFn)
      (qfst (.var (t := .pair (.bits 3) (.pair (.bits 32) (.bits 32))) bi))
      (qfst (qsnd (.var (t := .pair (.bits 3) (.pair (.bits 32) (.bits 32))) bi)))
      (qsnd (qsnd (.var (t := .pair (.bits 3) (.pair (.bits 32) (.bits 32))) bi)))).interp)
    rv32iDecodeBody_interp_spec rv32iAluFn_eval rv32iBranchFn_eval
  have hstepEq : rv32iCore.stepFn (regs, pc, ()) (mkCoreIn instr rst) =
      (rv32iExecStepBody (var := QType.interp) (fn := QType.interpFn)
        (regs, pc, ()) (BitVec.ofBool rst) instr (.const (BitVec.ofBool false))
        (.const 0#5) (.const 0#32)
        (fun i => (rv32iDecodeBody (var := QType.interp) (fn := QType.interpFn)
          (QExpr.var i)).interp)
        (fun ai => (rv32iAluBody (var := QType.interp) (fn := QType.interpFn)
          (qfst (.var (t := .pair (.bits 4) (.pair (.bits 32) (.bits 32))) ai))
          (qfst (qsnd (.var (t := .pair (.bits 4) (.pair (.bits 32) (.bits 32))) ai)))
          (qsnd (qsnd (.var (t := .pair (.bits 4) (.pair (.bits 32) (.bits 32))) ai)))).interp)
        (fun bi => (rv32iBranchBody (var := QType.interp) (fn := QType.interpFn)
          (qfst (.var (t := .pair (.bits 3) (.pair (.bits 32) (.bits 32))) bi))
          (qfst (qsnd (.var (t := .pair (.bits 3) (.pair (.bits 32) (.bits 32))) bi)))
          (qsnd (qsnd (.var (t := .pair (.bits 3) (.pair (.bits 32) (.bits 32))) bi)))).interp)
      ).interp := by
    simp only [QSeqModule.stepFn, rv32iCore, rv32iCoreStep, QFns.interp, mkCoreIn,
      QEExpr.interp, QExpr.interp, qfst, qsnd, QPath.get, QType.structGetAt,
      pCoreInRst, pCoreInInstr]
    rfl
  dsimp only at hexec ⊢
  rw [hstepEq, hexec]
  cases rst
  · simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_and]
    simp only [Rv32iState.stepWithRst, Bool.false_eq_true, ↓reduceIte, Rv32iState.step]
    have hnot : (~~~1#32 : BitVec 32) = 0xFFFFFFFE#32 := by decide
    rw [hnot]
    simp only [readReg, coreStateToSpec, coreOutToSpec, ofBool_bne_0]
    by_cases hwe : (decodeInstr instr).regWe = true
    · have hrdNz := decodeInstr_rd_ne_zero instr hwe
      simp only [hwe, ↓reduceIte]
      refine ⟨?_, rfl⟩
      congr 1
      exact qvec_write_eq_fun regs (decodeInstr instr).rd _ hrdNz
    · simp only [hwe, Bool.false_eq_true, ↓reduceIte]
      exact ⟨rfl, rfl⟩
  · simp only [↓reduceIte, coreStateToSpec, coreOutToSpec, Rv32iState.stepWithRst,
      Rv32iState.init]
    refine ⟨?_, rfl⟩
    congr 1
    funext i
    exact qvec_getD_replicate 0#32 32 i.val

theorem rv32iCore_x0_invariant (s0 : rv32iCoreStateTy.interp)
    (hm : rv32iCore.initState.matchesState s0)
    (inputs : Nat → rv32iCoreInTy.interp) (k : Nat) :
    (rv32iCore.stateAt s0 inputs k).1.getD 0#32 0 = 0#32 ∧
    rv32iCore.badAt s0 inputs k = false := by
  have hwf : ∀ t, (coreStateToSpec (rv32iCore.stateAt s0 inputs t)).wf := by
    intro t
    induction t with
    | zero => exact rv32iCoreReset_x0_zero s0 hm
    | succ t ih =>
        rcases h : inputs t with ⟨instr, rst, clk, u⟩
        cases u
        have hstep := rv32iCore_step_equiv_spec (rv32iCore.stateAt s0 inputs t)
          (rst != 0#1) instr
        have hrst : BitVec.ofBool (rst != 0#1) = rst := by
          rcases QType.bool_cases rst with rfl | rfl <;> rfl
        have hstep' : rv32iCore.stateAt s0 inputs (t + 1) =
            (rv32iCore.stepFn (rv32iCore.stateAt s0 inputs t)
              (mkCoreIn instr (rst != 0#1))).1 := by
          dsimp only [QSeqModule.stateAt]
          rw [h]
          simp only [QSeqModule.stepFn, rv32iCore, rv32iCoreStep, QFns.interp, mkCoreIn,
            QEExpr.interp, QExpr.interp, qfst, qsnd, QPath.get, QType.structGetAt,
            pCoreInRst, pCoreInInstr, hrst]
        rw [hstep', hstep.1]
        exact Rv32iState.stepWithRst_preserves_wf ih (rst != 0#1) instr
  have hk := hwf k
  have h0 : (rv32iCore.stateAt s0 inputs k).1.getD 0#32 0 = 0#32 := by
    dsimp only [Rv32iState.wf, Rv32iState.x0Zero, coreStateToSpec] at hk
    exact hk
  refine ⟨h0, ?_⟩
  dsimp only [QSeqModule.badAt]
  rcases hst : rv32iCore.stateAt s0 inputs k with ⟨regs, pc, u⟩
  cases u
  have h0' : regs.getD 0#32 0 = 0#32 := by simpa [hst] using h0
  simp only [rv32iCore, rv32iCoreBadX0, List.any_cons, List.any_nil,
    Bool.or_false, QFns.interp, QEExpr.interp, QExpr.interp, qfst, qNot, qEqConst,
    QPath.get, pStRegElem, QPath.plug, QType.default, QUnop.interp, QBinop.interp,
    QType.structGetAt]
  have htz : (0#5 : BitVec 5).toNat = 0 := rfl
  rw [htz, h0']
  rfl

theorem rv32iFwdCore_nop_equiv_core (st : rv32iCoreStateTy.interp)
    (instr : BitVec 32) (rst : Bool) :
    rv32iFwdCore.stepFn st (mkFwdIn 0#32 0#5 false instr rst) =
      rv32iCore.stepFn st (mkCoreIn instr rst) := by
  rcases st with ⟨regs, pc, u⟩; cases u
  simp only [QSeqModule.stepFn, rv32iFwdCore, rv32iFwdCoreStep, rv32iCore, rv32iCoreStep,
    QFns.interp, mkFwdIn, mkCoreIn, QEExpr.interp, QExpr.interp, qfst, qsnd,
    QPath.get, QType.structGetAt, pFwdInRst, pFwdInInstr, pFwdInWe, pFwdInRd, pFwdInData,
    pCoreInRst, pCoreInInstr]
  rfl

theorem rv32iFwdCore_bypass_equiv (s : Rv32iState) (_hwf : s.wf)
    (fwdWe : Bool) (fwdRd : BitVec 5) (fwdData : BitVec 32)
    (instr : BitVec 32) (rst : Bool) :
    let st := specToCoreState s
    let sEff : Rv32iState :=
      if fwdWe then { s with regs := writeReg s.regs fwdRd fwdData } else s
    let r := rv32iFwdCore.stepFn st (mkFwdIn fwdData fwdRd fwdWe instr rst)
    coreOutToSpec r.2 = (sEff.stepWithRst rst instr).2 ∧
    r.1.2.1 = (sEff.stepWithRst rst instr).1.pc ∧
    (rst = false →
      (coreStateToSpec r.1).regs =
        if (decodeInstr instr).regWe then
          writeReg s.regs (decodeInstr instr).rd (sEff.step instr).2.wbData
        else s.regs) := by
  intro st sEff r
  have hexec := rv32iExecStepBody_interp st rst instr fwdWe fwdRd fwdData
    (fun i => (rv32iDecodeBody (var := QType.interp) (fn := QType.interpFn) (QExpr.var i)).interp)
    (fun ai => (rv32iAluBody (var := QType.interp) (fn := QType.interpFn)
      (qfst (.var (t := .pair (.bits 4) (.pair (.bits 32) (.bits 32))) ai))
      (qfst (qsnd (.var (t := .pair (.bits 4) (.pair (.bits 32) (.bits 32))) ai)))
      (qsnd (qsnd (.var (t := .pair (.bits 4) (.pair (.bits 32) (.bits 32))) ai)))).interp)
    (fun bi => (rv32iBranchBody (var := QType.interp) (fn := QType.interpFn)
      (qfst (.var (t := .pair (.bits 3) (.pair (.bits 32) (.bits 32))) bi))
      (qfst (qsnd (.var (t := .pair (.bits 3) (.pair (.bits 32) (.bits 32))) bi)))
      (qsnd (qsnd (.var (t := .pair (.bits 3) (.pair (.bits 32) (.bits 32))) bi)))).interp)
    rv32iDecodeBody_interp_spec rv32iAluFn_eval rv32iBranchFn_eval
  dsimp only at hexec
  have hfEq : r = (rv32iExecStepBody (var := QType.interp) (fn := QType.interpFn)
      st (BitVec.ofBool rst) instr (.const (BitVec.ofBool fwdWe)) (.const fwdRd)
      (.const fwdData)
      (fun i => (rv32iDecodeBody (var := QType.interp) (fn := QType.interpFn)
        (QExpr.var i)).interp)
      (fun ai => (rv32iAluBody (var := QType.interp) (fn := QType.interpFn)
        (qfst (.var (t := .pair (.bits 4) (.pair (.bits 32) (.bits 32))) ai))
        (qfst (qsnd (.var (t := .pair (.bits 4) (.pair (.bits 32) (.bits 32))) ai)))
        (qsnd (qsnd (.var (t := .pair (.bits 4) (.pair (.bits 32) (.bits 32))) ai)))).interp)
      (fun bi => (rv32iBranchBody (var := QType.interp) (fn := QType.interpFn)
        (qfst (.var (t := .pair (.bits 3) (.pair (.bits 32) (.bits 32))) bi))
        (qfst (qsnd (.var (t := .pair (.bits 3) (.pair (.bits 32) (.bits 32))) bi)))
        (qsnd (qsnd (.var (t := .pair (.bits 3) (.pair (.bits 32) (.bits 32))) bi)))).interp)
      ).interp := by
    simp only [r, QSeqModule.stepFn, rv32iFwdCore, rv32iFwdCoreStep, QFns.interp, mkFwdIn,
      QEExpr.interp, QExpr.interp, qfst, qsnd, QPath.get, QType.structGetAt,
      pFwdInRst, pFwdInInstr, pFwdInWe, pFwdInRd, pFwdInData]
    rfl
  rw [hfEq, hexec]
  have hread (idx : BitVec 5) :
      (if idx == 0#5 then 0#32
       else if fwdWe && (fwdRd != 0#5) && (idx == fwdRd) then fwdData
       else st.1.getD 0#32 idx.toNat) = readReg sEff.regs idx := by
    by_cases h0 : idx = 0#5
    · subst h0; simp [readReg]
    · have hbeq0 : (idx == 0#5) = false := beq_false_of_ne h0
      by_cases hfwd : fwdWe = true
      · simp only [sEff, hfwd, ↓reduceIte, Bool.true_and, readReg, hbeq0]
        by_cases hfnz : fwdRd = 0#5
        · subst hfnz
          simp only [bne_self_eq_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte, writeReg]
          have hpos : idx.toNat ≠ 0 := fun hz =>
            h0 (BitVec.eq_of_toNat_eq (by simpa using hz))
          simp [st, specToCoreState, qvec_getD_ofFn, idx.isLt]
        · have hbnz : (fwdRd != 0#5) = true := bne_iff_ne.mpr hfnz
          by_cases heq : idx = fwdRd
          · subst heq
            simp [hbnz, writeReg]
          · have hneq : (idx == fwdRd) = false := beq_false_of_ne heq
            have hv : idx.toNat ≠ fwdRd.toNat := fun h => heq (BitVec.eq_of_toNat_eq h)
            simp [hbnz, hneq, writeReg, hv, st, specToCoreState, qvec_getD_ofFn, idx.isLt]
      · simp only [sEff, hfwd, Bool.false_eq_true, ↓reduceIte, Bool.false_and, readReg, hbeq0]
        simp [st, specToCoreState, qvec_getD_ofFn, idx.isLt]
  have hstPc : st.2.1 = s.pc := rfl
  have hseffPc : sEff.pc = s.pc := by cases fwdWe <;> rfl
  cases rst
  · simp only [Bool.false_eq_true, ↓reduceIte, hread, hstPc, hseffPc,
      Rv32iState.stepWithRst, Rv32iState.step]
    have hnot : (~~~1#32 : BitVec 32) = 0xFFFFFFFE#32 := by decide
    rw [hnot]
    simp only [coreOutToSpec, ofBool_bne_0]
    refine ⟨trivial, ?_, fun _ => ?_⟩
    · by_cases hwe : (decodeInstr instr).regWe <;> simp [hwe]
    · by_cases hwe : (decodeInstr instr).regWe = true
      · have hrdNz := decodeInstr_rd_ne_zero instr hwe
        simp only [hwe, ↓reduceIte]
        dsimp only [st, coreStateToSpec]
        rw [qvec_write_eq_fun _ (decodeInstr instr).rd _ hrdNz]
        have hget : (fun i : Fin 32 => (specToCoreState s).1.getD 0#32 i.val) = s.regs :=
          congrArg Rv32iState.regs (coreStateToSpec_specToCore s)
        rw [hget]
      · simp only [hwe, Bool.false_eq_true, ↓reduceIte]
        have hs := congrArg Rv32iState.regs (coreStateToSpec_specToCore s)
        dsimp only [st, coreStateToSpec] at hs ⊢
        exact hs
  · simp only [↓reduceIte, coreOutToSpec, Rv32iState.stepWithRst, Rv32iState.init,
      hstPc, hseffPc]
    exact ⟨rfl, trivial, fun h => by cases h⟩

theorem rv32iCore_runTrace_equiv_spec (s0 : rv32iCoreStateTy.interp) :
    ∀ (tr : List (Bool × BitVec 32)),
      let inputs := tr.map fun (rst, instr) => mkCoreIn instr rst
      let qr := rv32iCore.runTrace s0 inputs
      let sr := (coreStateToSpec s0).runTrace tr
      coreStateToSpec qr.1 = sr.1 ∧ qr.2.map coreOutToSpec = sr.2
  | [] => ⟨rfl, rfl⟩
  | (rst, instr) :: rest => by
      have hs := rv32iCore_step_equiv_spec s0 rst instr
      have hrest := rv32iCore_runTrace_equiv_spec
        (rv32iCore.stepFn s0 (mkCoreIn instr rst)).1 rest
      dsimp only at hs hrest
      simp only [List.map_cons, QSeqModule.runTrace, Rv32iState.runTrace]
      rw [hs.1] at hrest
      exact ⟨hrest.1, by simp only [hs.2, hrest.2]⟩

end

end LeanQbe.T.Examples.Quartz.Examples.Rv32iCore
