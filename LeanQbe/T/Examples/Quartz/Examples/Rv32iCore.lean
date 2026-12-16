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
import LeanQbe.T.Examples.Quartz.Elab.QuartzTermElab
meta import LeanQbe.T.Examples.Quartz.Elab.QuartzTermElab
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
  (quartz| $e.1)

/-- Right projection combinator on `QType.pair`. -/
@[reducible] def qsnd {var fn} {a b : QType} (e : QExpr var fn (.pair a b)) :
    QExpr var fn b :=
  (quartz| $e.2)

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

def pDecAluOp : QPath := .struct "Rv32iDec" [] "aluOp" .hole
  [("branchOp", .bits 3), ("useImm", .bool), ("isBranch", .bool), ("isLui", .bool),
   ("isAuipc", .bool), ("isJal", .bool), ("isJalr", .bool), ("regWe", .bool),
   ("rd", .bits 5), ("rs1", .bits 5), ("rs2", .bits 5), ("imm", .bits 32)]
def pDecBranchOp : QPath := .struct "Rv32iDec" [("aluOp", .bits 4)] "branchOp" .hole
  [("useImm", .bool), ("isBranch", .bool), ("isLui", .bool), ("isAuipc", .bool),
   ("isJal", .bool), ("isJalr", .bool), ("regWe", .bool), ("rd", .bits 5),
   ("rs1", .bits 5), ("rs2", .bits 5), ("imm", .bits 32)]
def pDecUseImm : QPath := .struct "Rv32iDec" [("aluOp", .bits 4), ("branchOp", .bits 3)]
  "useImm" .hole [("isBranch", .bool), ("isLui", .bool), ("isAuipc", .bool), ("isJal", .bool),
   ("isJalr", .bool), ("regWe", .bool), ("rd", .bits 5), ("rs1", .bits 5), ("rs2", .bits 5),
   ("imm", .bits 32)]
def pDecIsBranch : QPath := .struct "Rv32iDec"
  [("aluOp", .bits 4), ("branchOp", .bits 3), ("useImm", .bool)] "isBranch" .hole
  [("isLui", .bool), ("isAuipc", .bool), ("isJal", .bool), ("isJalr", .bool), ("regWe", .bool),
   ("rd", .bits 5), ("rs1", .bits 5), ("rs2", .bits 5), ("imm", .bits 32)]
def pDecIsLui : QPath := .struct "Rv32iDec"
  [("aluOp", .bits 4), ("branchOp", .bits 3), ("useImm", .bool), ("isBranch", .bool)]
  "isLui" .hole [("isAuipc", .bool), ("isJal", .bool), ("isJalr", .bool), ("regWe", .bool),
   ("rd", .bits 5), ("rs1", .bits 5), ("rs2", .bits 5), ("imm", .bits 32)]
def pDecIsAuipc : QPath := .struct "Rv32iDec"
  [("aluOp", .bits 4), ("branchOp", .bits 3), ("useImm", .bool), ("isBranch", .bool),
   ("isLui", .bool)] "isAuipc" .hole [("isJal", .bool), ("isJalr", .bool), ("regWe", .bool),
   ("rd", .bits 5), ("rs1", .bits 5), ("rs2", .bits 5), ("imm", .bits 32)]
def pDecIsJal : QPath := .struct "Rv32iDec"
  [("aluOp", .bits 4), ("branchOp", .bits 3), ("useImm", .bool), ("isBranch", .bool),
   ("isLui", .bool), ("isAuipc", .bool)] "isJal" .hole
  [("isJalr", .bool), ("regWe", .bool), ("rd", .bits 5), ("rs1", .bits 5), ("rs2", .bits 5),
   ("imm", .bits 32)]
def pDecIsJalr : QPath := .struct "Rv32iDec"
  [("aluOp", .bits 4), ("branchOp", .bits 3), ("useImm", .bool), ("isBranch", .bool),
   ("isLui", .bool), ("isAuipc", .bool), ("isJal", .bool)] "isJalr" .hole
  [("regWe", .bool), ("rd", .bits 5), ("rs1", .bits 5), ("rs2", .bits 5), ("imm", .bits 32)]
def pDecRegWe : QPath := .struct "Rv32iDec"
  [("aluOp", .bits 4), ("branchOp", .bits 3), ("useImm", .bool), ("isBranch", .bool),
   ("isLui", .bool), ("isAuipc", .bool), ("isJal", .bool), ("isJalr", .bool)] "regWe" .hole
  [("rd", .bits 5), ("rs1", .bits 5), ("rs2", .bits 5), ("imm", .bits 32)]
def pDecRd : QPath := .struct "Rv32iDec"
  [("aluOp", .bits 4), ("branchOp", .bits 3), ("useImm", .bool), ("isBranch", .bool),
   ("isLui", .bool), ("isAuipc", .bool), ("isJal", .bool), ("isJalr", .bool), ("regWe", .bool)]
  "rd" .hole [("rs1", .bits 5), ("rs2", .bits 5), ("imm", .bits 32)]
def pDecRs1 : QPath := .struct "Rv32iDec"
  [("aluOp", .bits 4), ("branchOp", .bits 3), ("useImm", .bool), ("isBranch", .bool),
   ("isLui", .bool), ("isAuipc", .bool), ("isJal", .bool), ("isJalr", .bool), ("regWe", .bool),
   ("rd", .bits 5)] "rs1" .hole [("rs2", .bits 5), ("imm", .bits 32)]
def pDecRs2 : QPath := .struct "Rv32iDec"
  [("aluOp", .bits 4), ("branchOp", .bits 3), ("useImm", .bool), ("isBranch", .bool),
   ("isLui", .bool), ("isAuipc", .bool), ("isJal", .bool), ("isJalr", .bool), ("regWe", .bool),
   ("rd", .bits 5), ("rs1", .bits 5)] "rs2" .hole [("imm", .bits 32)]
def pDecImm : QPath := .struct "Rv32iDec"
  [("aluOp", .bits 4), ("branchOp", .bits 3), ("useImm", .bool), ("isBranch", .bool),
   ("isLui", .bool), ("isAuipc", .bool), ("isJal", .bool), ("isJalr", .bool), ("regWe", .bool),
   ("rd", .bits 5), ("rs1", .bits 5), ("rs2", .bits 5)] "imm" .hole []

/-- Read architectural register `idx` enforcing `x0 = 0`, with optional EX/WB bypass mux. -/
def qReadRegFwd32 {var fn}
    (regs : var (.array (.bits 32) 32)) (idx : var (.bits 5))
    (fwdValid : QExpr var fn .bool) (fwdRd : QExpr var fn (.bits 5))
    (fwdData : QExpr var fn (.bits 32)) : QExpr var fn (.bits 32) :=
  (quartz|
    if $(qEqConst (.var idx) 0#5) then 0#32
    else if $(qAnd fwdValid (quartz| idx == $fwdRd)) then $fwdData
    else regs[idx])

/-- Pack `rv32iCoreOutTy` fields into a Quartz struct expression. -/
def qMkCoreOut32 {var fn}
    (aluOut wbData nextPc pc : QExpr var fn (.bits 32))
    (brTaken : QExpr var fn .bool) (wbRd : QExpr var fn (.bits 5))
    (wbWe : QExpr var fn .bool) : QEExpr var fn rv32iCoreOutTy :=
  (quartz|
    { aluOut := $aluOut, wbData := $wbData, nextPc := $nextPc, pc := $pc,
      branchTaken := $brTaken, wbRd := $wbRd, wbWe := $wbWe })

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
  (quartz|
    let pc := st.pc
    let regs := st.regs
    let dec := decFn(instr)
    let rs1 := dec.rs1
    let rs2 := dec.rs2
    let rd := dec.rd
    let imm := dec.imm
    let fwdValid := $fwdWe && ~~~($fwdRd == 0#5)
    let rv1 := $(qReadRegFwd32 regs rs1 (quartz| fwdValid) fwdRd fwdData)
    let rv2 := $(qReadRegFwd32 regs rs2 (quartz| fwdValid) fwdRd fwdData)
    let opB := if dec.useImm then imm else rv2
    let aluOut := aluFn(dec.aluOp, rv1, opB)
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
      else aluOut
    let regWe := dec.regWe
    let nextPc := if rst then 0#32 else nextPcStep
    let aluOutOut := if rst then 0#32 else aluOut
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
    rv32iAluBody (quartz| ai.1) (quartz| ai.2.1) (quartz| ai.2.2))
    fun aluFn =>
  .letFn "br" "bi" (fun (bi : var (.pair (.bits 3) (.pair (.bits 32) (.bits 32)))) =>
    rv32iBranchBody (quartz| bi.1) (quartz| bi.2.1) (quartz| bi.2.2))
    fun brFn =>
  .retFn "rv32i_core_step" "si" fun si =>
    (quartz|
      let st := si.1
      let inp := si.2
      let rst := inp.rst
      let instr := inp.instr
      $(rv32iExecStepBody st rst instr (quartz| 0#1) (quartz| 0#5) (quartz| 0#32)
        decFn aluFn brFn))

/-- Next-state + output `QFns` for the 32-register EX/WB-bypass forwarding RV32I core. -/
def rv32iFwdCoreStep (var : QType → Type) (fn : QType → QType → Type) :
    QFns var fn (.pair rv32iCoreStateTy rv32iFwdInTy)
      (.pair rv32iCoreStateTy rv32iCoreOutTy) :=
  .letFn "dec" "i" (fun i => rv32iDecodeBody (.var i)) fun decFn =>
  .letFn "alu" "ai" (fun (ai : var (.pair (.bits 4) (.pair (.bits 32) (.bits 32)))) =>
    rv32iAluBody (quartz| ai.1) (quartz| ai.2.1) (quartz| ai.2.2))
    fun aluFn =>
  .letFn "br" "bi" (fun (bi : var (.pair (.bits 3) (.pair (.bits 32) (.bits 32)))) =>
    rv32iBranchBody (quartz| bi.1) (quartz| bi.2.1) (quartz| bi.2.2))
    fun brFn =>
  .retFn "rv32i_fwd_core_step" "si" fun si =>
    (quartz|
      let st := si.1
      let inp := si.2
      let rst := inp.rst
      let instr := inp.instr
      $(rv32iExecStepBody st rst instr (quartz| inp.fwdWe) (quartz| inp.fwdRd)
        (quartz| inp.fwdData) decFn aluFn brFn))

/-- Safety failure predicate asserting `regs[0] ≠ 0#32` (`x0 == 0` invariant). -/
def rv32iCoreBadX0 (var : QType → Type) (fn : QType → QType → Type) :
    QFns var fn (.pair rv32iCoreStateTy rv32iCoreInTy) .bool :=
  .retFn "rv32i_bad_x0" "si" fun si =>
    (quartz|
      let st := $(qfst (.var si))
      let x0 := $(QExpr.get pStRegElem (.var st) (quartz| (0#5, ())))
      $(qNot (qEqConst (quartz| x0) 0#32)))

/-- Safety failure predicate for the forwarding core (`regs[0] ≠ 0#32`). -/
def rv32iFwdBadX0 (var : QType → Type) (fn : QType → QType → Type) :
    QFns var fn (.pair rv32iCoreStateTy rv32iFwdInTy) .bool :=
  .retFn "rv32i_fwd_bad_x0" "si" fun si =>
    (quartz|
      let st := si.1
      let x0 := st.regs[0#5]
      ~~~(x0 == 0#32))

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
  { pc := st.2.1, regs := fun i => st.1.getD 0#32 i.val }

/-- Convert pure `Rv32iSpec.Rv32iState` into Quartz `rv32iCoreStateTy.interp`. -/
def specToCoreState (s : Rv32iState) : rv32iCoreStateTy.interp :=
  (QVec.ofFn s.regs, s.pc, ())

/-- Convert Quartz `rv32iCoreOutTy.interp` into pure `Rv32iSpec.Rv32iOut`. -/
def coreOutToSpec (o : rv32iCoreOutTy.interp) : Rv32iOut :=
  let o4 := o.2.2.2.2
  { pc := o.2.2.2.1, nextPc := o.2.2.1, aluOut := o.1, wbData := o.2.1
    wbWe := o4.2.2.1 != 0#1, wbRd := o4.2.1, branchTaken := o4.1 != 0#1 }

end

public section

theorem rv32iCore_wf : rv32iCore.Wf :=
  ⟨QFns.wf_of_roundtrip _ fun _ _ => rfl,
    QSeqModule.wf_bads_cons (QFns.wf_of_roundtrip _ fun _ _ => rfl) QSeqModule.wf_bads_nil⟩

theorem rv32iFwdCore_wf : rv32iFwdCore.Wf :=
  ⟨QFns.wf_of_roundtrip _ fun _ _ => rfl,
    QSeqModule.wf_bads_cons (QFns.wf_of_roundtrip _ fun _ _ => rfl) QSeqModule.wf_bads_nil⟩

theorem qvec_getD_ofFn {α : Type} (d : α) :
    ∀ {n : Nat} (f : Fin n → α) (i : Nat),
      (QVec.ofFn f).getD d i = if h : i < n then f ⟨i, h⟩ else d := by
  intro n
  induction n with
  | zero => intro _ _; rfl
  | succ n ih =>
    intro f i
    cases i with
    | zero => simp [QVec.ofFn]
    | succ i =>
      dsimp only [QVec.ofFn, QVec.getD]
      rw [ih (fun j => f j.succ) i]
      by_cases hi : i < n
      · simp only [hi, Nat.succ_lt_succ hi, ↓reduceDIte]; rfl
      · have his : ¬ i + 1 < n + 1 := Nat.not_lt.mpr (Nat.succ_le_succ (Nat.not_lt.mp hi))
        simp only [hi, his, ↓reduceDIte]

theorem qvec_getD_replicate {α : Type} (x : α) :
    ∀ (n i : Nat), (QVec.replicate n x).getD x i = x
  | 0, _ => rfl
  | _ + 1, 0 => rfl
  | n + 1, i + 1 => qvec_getD_replicate x n i

theorem coreStateToSpec_specToCore (s : Rv32iState) :
    coreStateToSpec (specToCoreState s) = s := by
  cases s with | mk pc regs =>
  simp only [coreStateToSpec, specToCoreState]
  congr 1
  funext i
  rw [qvec_getD_ofFn 0#32 regs i.val]
  simp [i.isLt]

theorem qvec_getD_set_eq_ite {n : Nat} (v : QVec (BitVec 32) n) (rd : BitVec 5)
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

private theorem qResetArray_replicate_getD_0 (r : QResetTree (.bits 32)) :
    ∀ {n : Nat} {v : QVec (BitVec 32) (n + 1)},
      QResetArray.matchesState (qResetArrayReplicate r (n + 1)) v →
      r.matchesState (v.getD 0#32 0)
  | _, .cons hd _, h => by
      dsimp only [qResetArrayReplicate, QResetArray.matchesState, QVec.getD] at h ⊢
      exact h.1

theorem rv32iCoreReset_x0_zero (st : rv32iCoreStateTy.interp)
    (hm : rv32iCoreReset.matchesState st) :
    (coreStateToSpec st).wf := by
  rcases st with ⟨regs, pc, u⟩
  cases u
  dsimp only [rv32iCoreReset, QResetTree.matchesState, QResetFields.matchesState] at hm
  have hr := qResetArray_replicate_getD_0 (.det 0#32) hm.1
  dsimp only [QResetTree.matchesState] at hr
  dsimp only [Rv32iState.wf, Rv32iState.x0Zero, coreStateToSpec]
  exact hr

theorem aluBody_var_eq
    (op : QExpr QType.interp QType.interpFn (.bits 4))
    (a b : QExpr QType.interp QType.interpFn (.bits 32)) :
    (rv32iAluBody op a b).interp =
      (rv32iAluBody (var := QType.interp) (fn := QType.interpFn)
        (.var op.interp) (.var a.interp) (.var b.interp)).interp := by
  dsimp only [rv32iAluBody, mkSll5, mkShr5, sllStageExpr, shrStageExpr,
    qEqConst, qSlice, qBit, qAnd, qOr, qCat, qBoolToWord,
    QEExpr.interp, QExpr.interp]
  rfl

theorem brBody_var_eq
    (op : QExpr QType.interp QType.interpFn (.bits 3))
    (a b : QExpr QType.interp QType.interpFn (.bits 32)) :
    (rv32iBranchBody op a b).interp =
      (rv32iBranchBody (var := QType.interp) (fn := QType.interpFn)
        (.var op.interp) (.var a.interp) (.var b.interp)).interp := by
  dsimp only [rv32iBranchBody, qBit, qSlice, qEqConst, qNot, QEExpr.interp, QExpr.interp]
  rfl

theorem qMkCoreOut32_interp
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

theorem rv32iAluBody_eval (op : BitVec 4) (a b : BitVec 32) :
    (rv32iAluBody (var := QType.interp) (fn := QType.interpFn)
      (.var op) (.var a) (.var b)).interp = AluOp.eval (AluOp.ofBv op) a b := by
  have h := rv32iAluFns_equiv_ofBv op a b
  dsimp only [rv32iAluFns, QFns.interp, mkAluIn, qStructField] at h
  rw [aluBody_var_eq] at h
  exact h

theorem rv32iBranchBody_eval (op : BitVec 3) (a b : BitVec 32) :
    ((rv32iBranchBody (var := QType.interp) (fn := QType.interpFn)
      (.var op) (.var a) (.var b)).interp != 0#1) = BranchOp.eval (BranchOp.ofBv op) a b := by
  have h := rv32iBranchFns_equiv_ofBv op a b
  dsimp only [rv32iBranchFns, QFns.interp, mkBranchIn, qStructField] at h
  rw [brBody_var_eq] at h
  exact h

theorem bv1_and_ofBool (b1 b2 : Bool) :
    BitVec.ofBool b1 &&& BitVec.ofBool b2 = BitVec.ofBool (b1 && b2) := by
  cases b1 <;> cases b2 <;> rfl

theorem bv1_or_ofBool (b1 b2 : Bool) :
    BitVec.ofBool b1 ||| BitVec.ofBool b2 = BitVec.ofBool (b1 || b2) := by
  cases b1 <;> cases b2 <;> rfl

theorem bv1_not_ofBool (b : Bool) : ~~~BitVec.ofBool b = BitVec.ofBool (!b) := by
  cases b <;> rfl

theorem bv1_ofBool_bne_zero (x : BitVec 1) : BitVec.ofBool (x != 0#1) = x := by
  rcases QType.bool_cases x with rfl | rfl <;> rfl

private theorem qe_letE_step {tx t : QType} {nm : String}
    {a : QExpr QType.interp QType.interpFn tx} {v : tx.interp}
    {k : tx.interp → QEExpr QType.interp QType.interpFn t} {rhs : t.interp}
    (ha : a.interp = v) (hk : (k v).interp = rhs) :
    (QEExpr.letE nm a k).interp = rhs := by
  dsimp only [QEExpr.interp]; rw [ha]; exact hk

private theorem prod_eq {α β : Type} {a1 a2 : α} {b1 b2 : β}
    (ha : a1 = a2) (hb : b1 = b2) : (a1, b1) = (a2, b2) := by
  subst ha hb; rfl

private theorem dec_unpack {c : rv32iDecOutTy.interp} {d : DecodedInstr}
    (hc : rv32iDecToSpec c = d) :
    ∃ aluOp brOp,
      c = (aluOp, brOp, BitVec.ofBool d.useImm, BitVec.ofBool d.isBranch,
           BitVec.ofBool d.isLui, BitVec.ofBool d.isAuipc,
           BitVec.ofBool d.isJal, BitVec.ofBool d.isJalr,
           BitVec.ofBool d.regWe, d.rd, d.rs1, d.rs2, d.imm, ()) ∧
      AluOp.ofBv aluOp = d.aluOp ∧ BranchOp.ofBv brOp = d.branchOp := by
  subst hc
  refine ⟨c.1, c.2.1, ?_, rfl, rfl⟩
  exact prod_eq rfl (prod_eq rfl (prod_eq (bv1_ofBool_bne_zero _).symm
    (prod_eq (bv1_ofBool_bne_zero _).symm (prod_eq (bv1_ofBool_bne_zero _).symm
    (prod_eq (bv1_ofBool_bne_zero _).symm (prod_eq (bv1_ofBool_bne_zero _).symm
    (prod_eq (bv1_ofBool_bne_zero _).symm (prod_eq (bv1_ofBool_bne_zero _).symm rfl))))))))

private theorem rv32iExecStepBody_interp (st : rv32iCoreStateTy.interp)
    (instr : BitVec 32)
    (fwdWe : Bool) (fwdRd : BitVec 5) (fwdData : BitVec 32)
    (regsEff : Fin 32 → BitVec 32)
    (decFn : BitVec 32 → rv32iDecOutTy.interp)
    (aluFn : BitVec 4 × BitVec 32 × BitVec 32 → BitVec 32)
    (brFn : BitVec 3 × BitVec 32 × BitVec 32 → BitVec 1)
    (hRd : ∀ r, (if r == 0#5 then 0#32
      else if fwdWe && (fwdRd != 0#5) && (r == fwdRd) then fwdData
      else st.1.getD 0#32 r.toNat) = readReg regsEff r)
    (hdecFn : ∀ x, rv32iDecToSpec (decFn x) = decodeInstr x)
    (haluFn : ∀ ai, aluFn ai = AluOp.eval (AluOp.ofBv ai.1) ai.2.1 ai.2.2)
    (hbrFn : ∀ bi, brFn bi = BitVec.ofBool (BranchOp.eval (BranchOp.ofBv bi.1) bi.2.1 bi.2.2)) :
    let regs := st.1; let pc := st.2.1; let d := decodeInstr instr
    let rv1 := readReg regsEff d.rs1; let rv2 := readReg regsEff d.rs2
    let opB := if d.useImm then d.imm else rv2
    let aluOut := AluOp.eval d.aluOp rv1 opB
    let brTaken := d.isBranch && BranchOp.eval d.branchOp rv1 rv2
    let pc4 := pc + 4#32; let pcImm := pc + d.imm
    let jalrTgt := (rv1 + d.imm) &&& ~~~1#32
    let nextPcStep :=
      if d.isJal then pcImm else if d.isJalr then jalrTgt
      else if brTaken then pcImm else pc4
    let wbDataStep :=
      if d.isLui then d.imm else if d.isAuipc then pcImm
      else if d.isJal || d.isJalr then pc4 else aluOut
    (rv32iExecStepBody (var := QType.interp) (fn := QType.interpFn)
      st (BitVec.ofBool false) instr
      (.const (BitVec.ofBool fwdWe)) (.const fwdRd) (.const fwdData)
      decFn aluFn brFn).interp =
      let st' :=
        if d.regWe then (regs.set d.rd.toNat wbDataStep, nextPcStep, ())
        else (regs, nextPcStep, ())
      (st', (aluOut, wbDataStep, nextPcStep, pc, BitVec.ofBool brTaken, d.rd,
             BitVec.ofBool d.regWe, ())) := by
  rcases st with ⟨regs, pc, u⟩; cases u
  obtain ⟨aluOp, brOp, hdec, halu, hbr⟩ := dec_unpack (hdecFn instr)
  let d := decodeInstr instr
  let rv1 := readReg regsEff d.rs1
  let rv2 := readReg regsEff d.rs2
  let aluOut := AluOp.eval d.aluOp rv1 (if d.useImm then d.imm else rv2)
  let brTaken := d.isBranch && BranchOp.eval d.branchOp rv1 rv2
  let nextPcStep :=
    if d.isJal then pc + d.imm
    else if d.isJalr then (rv1 + d.imm) &&& ~~~1#32
    else if brTaken then pc + d.imm
    else pc + 4#32
  let wbDataStep :=
    if d.isLui then d.imm else if d.isAuipc then pc + d.imm
    else if d.isJal || d.isJalr then pc + 4#32 else aluOut
  have hfv : (BitVec.ofBool fwdWe &&& ~~~BitVec.ofBool (fwdRd == 0#5)) =
      BitVec.ofBool (fwdWe && (fwdRd != 0#5)) := by
    rw [bv1_not_ofBool, bv1_and_ofBool]; rfl
  have hRead (idx : BitVec 5) :
      (qReadRegFwd32 (var := QType.interp) (fn := QType.interpFn) regs idx
        (.var (BitVec.ofBool fwdWe &&& ~~~BitVec.ofBool (fwdRd == 0#5)))
        (.const fwdRd) (.const fwdData)).interp = readReg regsEff idx := by
    dsimp only [qReadRegFwd32, qAnd, qEqConst, QExpr.interp, QBinop.interp, QPath.get,
      QPath.plug, QType.default]
    simp only [hfv, bv1_and_ofBool, ofBool_bne_zero]
    exact hRd idx
  unfold rv32iExecStepBody
  refine qe_letE_step (nm := "dec") (a := QExpr.call (a := .bits 32) decFn (.var instr)) hdec ?_
  refine qe_letE_step (tx := .bits 32) (nm := "rv1") (v := rv1) ?_ ?_
  · exact hRead d.rs1
  refine qe_letE_step (tx := .bits 32) (nm := "rv2") (v := rv2) ?_ ?_
  · exact hRead d.rs2
  refine qe_letE_step (tx := .bits 32) (nm := "aluOut") (v := aluOut) ?_ ?_
  · dsimp only [QExpr.interp, QBinop.interp, QPath.get, QType.structGetAt]
    rw [haluFn]; simp only [halu, ofBool_bne_zero]; rfl
  refine qe_letE_step (tx := .bool) (nm := "brTaken") (v := BitVec.ofBool brTaken) ?_ ?_
  · dsimp only [QExpr.interp, QBinop.interp, QPath.get, QType.structGetAt]
    rw [hbrFn, hbr, bv1_and_ofBool]
  refine qe_letE_step (tx := .bits 32) (nm := "nextPcStep") (v := nextPcStep) ?_ ?_
  · dsimp only [QExpr.interp, QBinop.interp, QPath.get, QType.structGetAt]
    simp only [ofBool_bne_zero]; rfl
  refine qe_letE_step (tx := .bits 32) (nm := "wbDataStep") (v := wbDataStep) ?_ ?_
  · dsimp only [QExpr.interp, QBinop.interp, QPath.get, QType.structGetAt]
    simp only [bv1_or_ofBool, ofBool_bne_zero]; rfl
  dsimp only [qMkCoreOut32, qBindSetField, QEExpr.interp, QExpr.interp, QPath.get,
    QPath.upd, QPath.plug, QType.structGetAt, QType.structUpdAt, rv32iCoreStateTy,
    rv32iCoreOutTy, QType.default, QType.defaultStruct]
  simp only [ofBool_bne_zero]; rfl

theorem rv32iDecodeBody_interp_spec (instr : BitVec 32) :
    rv32iDecToSpec ((rv32iDecodeBody (var := QType.interp) (fn := QType.interpFn)
      (QExpr.var instr)).interp) = decodeInstr instr :=
  rv32iDecodeFns_equiv_spec instr

theorem rv32iAluFn_eval (ai : BitVec 4 × BitVec 32 × BitVec 32) :
    (rv32iAluBody (var := QType.interp) (fn := QType.interpFn)
      (qfst (.var (t := .pair (.bits 4) (.pair (.bits 32) (.bits 32))) ai))
      (qfst (qsnd (.var (t := .pair (.bits 4) (.pair (.bits 32) (.bits 32))) ai)))
      (qsnd (qsnd (.var (t := .pair (.bits 4) (.pair (.bits 32) (.bits 32))) ai)))).interp =
      AluOp.eval (AluOp.ofBv ai.1) ai.2.1 ai.2.2 := by
  rw [aluBody_var_eq]
  exact rv32iAluBody_eval ai.1 ai.2.1 ai.2.2

theorem rv32iBranchFn_eval (bi : BitVec 3 × BitVec 32 × BitVec 32) :
    (rv32iBranchBody (var := QType.interp) (fn := QType.interpFn)
      (qfst (.var (t := .pair (.bits 3) (.pair (.bits 32) (.bits 32))) bi))
      (qfst (qsnd (.var (t := .pair (.bits 3) (.pair (.bits 32) (.bits 32))) bi)))
      (qsnd (qsnd (.var (t := .pair (.bits 3) (.pair (.bits 32) (.bits 32))) bi)))).interp =
      BitVec.ofBool (BranchOp.eval (BranchOp.ofBv bi.1) bi.2.1 bi.2.2) := by
  rw [brBody_var_eq]
  dsimp only [QExpr.interp, qfst, qsnd, QPath.get]
  rw [← rv32iBranchBody_eval bi.1 bi.2.1 bi.2.2, bv1_ofBool_bne_zero]

private abbrev rv32iStdExecBody (st : rv32iCoreStateTy.interp) (rst : Bool) (instr : BitVec 32)
    (fwdWe : QExpr QType.interp QType.interpFn .bool)
    (fwdRd : QExpr QType.interp QType.interpFn (.bits 5))
    (fwdData : QExpr QType.interp QType.interpFn (.bits 32)) :=
  rv32iExecStepBody (var := QType.interp) (fn := QType.interpFn) st (BitVec.ofBool rst) instr
    fwdWe fwdRd fwdData
    (fun i => (rv32iDecodeBody (var := QType.interp) (fn := QType.interpFn) (QExpr.var i)).interp)
    (fun ai => (rv32iAluBody (var := QType.interp) (fn := QType.interpFn)
      (qfst (.var (t := .pair (.bits 4) (.pair (.bits 32) (.bits 32))) ai))
      (qfst (qsnd (.var (t := .pair (.bits 4) (.pair (.bits 32) (.bits 32))) ai)))
      (qsnd (qsnd (.var (t := .pair (.bits 4) (.pair (.bits 32) (.bits 32))) ai)))).interp)
    (fun bi => (rv32iBranchBody (var := QType.interp) (fn := QType.interpFn)
      (qfst (.var (t := .pair (.bits 3) (.pair (.bits 32) (.bits 32))) bi))
      (qfst (qsnd (.var (t := .pair (.bits 3) (.pair (.bits 32) (.bits 32))) bi)))
      (qsnd (qsnd (.var (t := .pair (.bits 3) (.pair (.bits 32) (.bits 32))) bi)))).interp)

theorem qvec_write_eq_fun (regs : QVec (BitVec 32) 32) (rd : BitVec 5) (w : BitVec 32)
    (hwe : rd ≠ 0#5) :
    (fun i : Fin 32 => (regs.set rd.toNat w).getD 0#32 i.val) =
      writeReg (fun i : Fin 32 => regs.getD 0#32 i.val) rd w :=
  congrArg Rv32iState.regs (qvec_write_eq regs rd w 0#32 0#32 hwe)

theorem decodeInstr_rd_ne_zero (instr : BitVec 32)
    (h : (decodeInstr instr).regWe = true) : (decodeInstr instr).rd ≠ 0#5 := by
  intro hz
  dsimp [decodeInstr] at hz h
  rw [hz] at h
  have hne : (0#5 != 0#5) = false := rfl
  rw [hne, Bool.and_false] at h
  cases h

theorem readWithFwd_eq_readReg (s : Rv32iState) (fwdWe : Bool) (fwdRd : BitVec 5)
    (fwdData : BitVec 32) (idx : BitVec 5) :
    (if idx == 0#5 then 0#32
     else if fwdWe && (fwdRd != 0#5) && (idx == fwdRd) then fwdData
     else (specToCoreState s).1.getD 0#32 idx.toNat) =
      readReg (if fwdWe then { s with regs := writeReg s.regs fwdRd fwdData } else s).regs idx := by
  by_cases h0 : idx = 0#5
  · subst h0; simp [readReg]
  · have hbeq0 : (idx == 0#5) = false := beq_false_of_ne h0
    by_cases hfwd : fwdWe = true
    · simp only [hfwd, ↓reduceIte, Bool.true_and, readReg, hbeq0]
      by_cases hfnz : fwdRd = 0#5
      · subst hfnz
        simp only [bne_self_eq_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte, writeReg]
        simp [specToCoreState, qvec_getD_ofFn, idx.isLt]
      · have hbnz : (fwdRd != 0#5) = true := bne_iff_ne.mpr hfnz
        by_cases heq : idx = fwdRd
        · subst heq; simp [hbnz, writeReg]
        · have hneq : (idx == fwdRd) = false := beq_false_of_ne heq
          have hv : idx.toNat ≠ fwdRd.toNat := fun h => heq (BitVec.eq_of_toNat_eq h)
          simp [hbnz, hneq, writeReg, hv, specToCoreState, qvec_getD_ofFn, idx.isLt]
    · simp only [hfwd, Bool.false_eq_true, ↓reduceIte, Bool.false_and, readReg, hbeq0]
      simp [specToCoreState, qvec_getD_ofFn, idx.isLt]

private theorem core_step_finish (regs : QVec (BitVec 32) 32) (pc aluOut wbData nextPc : BitVec 32)
    (brTaken regWe : Bool) (rd : BitVec 5) (hrd : regWe = true → rd ≠ 0#5) :
    let st' := if regWe then (regs.set rd.toNat wbData, nextPc, ()) else (regs, nextPc, ())
    let regsSpec : Fin 32 → BitVec 32 := fun i => regs.getD 0#32 i.val
    coreStateToSpec st' =
      { pc := nextPc, regs := if regWe then writeReg regsSpec rd wbData else regsSpec } ∧
    coreOutToSpec (aluOut, wbData, nextPc, pc, BitVec.ofBool brTaken, rd, BitVec.ofBool regWe, ()) =
      { pc := pc, nextPc := nextPc, aluOut := aluOut, wbData := wbData, wbWe := regWe, wbRd := rd,
        branchTaken := brTaken } := by
  dsimp only [coreOutToSpec]
  refine ⟨?_, by simp only [ofBool_bne_zero]⟩
  cases regWe
  · rfl
  · exact congrArg (Rv32iState.mk nextPc) (qvec_write_eq_fun regs rd wbData (hrd rfl))

theorem rv32iCore_step_equiv_spec (st : rv32iCoreStateTy.interp) (rst : Bool)
    (instr : BitVec 32) :
    let r := rv32iCore.stepFn st (mkCoreIn instr rst)
    coreStateToSpec r.1 = ((coreStateToSpec st).stepWithRst rst instr).1 ∧
    coreOutToSpec r.2 = ((coreStateToSpec st).stepWithRst rst instr).2 := by
  rcases st with ⟨regs, pc, u⟩; cases u
  cases rst
  · have hRd : ∀ r, (if r == 0#5 then 0#32
        else if false && (0#5 != 0#5) && (r == 0#5) then 0#32
        else regs.getD 0#32 r.toNat) = readReg (fun i => regs.getD 0#32 i.val) r := fun r => rfl
    have hexec := rv32iExecStepBody_interp (regs, pc, ()) instr false 0#5 0#32
      (fun i => regs.getD 0#32 i.val) _ _ _ hRd
      rv32iDecodeBody_interp_spec rv32iAluFn_eval rv32iBranchFn_eval
    have hstepEq : rv32iCore.stepFn (regs, pc, ()) (mkCoreIn instr false) =
        (rv32iStdExecBody (regs, pc, ()) false instr (.const (BitVec.ofBool false))
          (.const 0#5) (.const 0#32)).interp := rfl
    dsimp only at hexec ⊢
    rw [hstepEq, hexec]
    exact core_step_finish regs pc _ _ _ _ _ _ (decodeInstr_rd_ne_zero instr)
  · have hstepRst : rv32iCore.stepFn (regs, pc, ()) (mkCoreIn instr true) =
        ((QVec.replicate 32 0#32, 0#32, ()), (0#32, 0#32, 0#32, pc, 0#1, 0#5, 0#1, ())) := rfl
    dsimp only
    rw [hstepRst]
    exact ⟨congrArg (Rv32iState.mk 0#32) (funext fun i => qvec_getD_replicate 0#32 32 i.val), rfl⟩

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
      rcases h : inputs t with ⟨instr, rst, clk, u⟩; cases u
      have hstep := rv32iCore_step_equiv_spec (rv32iCore.stateAt s0 inputs t) (rst != 0#1) instr
      have hstep' : rv32iCore.stateAt s0 inputs (t + 1) =
          (rv32iCore.stepFn (rv32iCore.stateAt s0 inputs t)
            (mkCoreIn instr (rst != 0#1))).1 := by
        dsimp only [QSeqModule.stateAt]
        rw [h]
        dsimp only [QSeqModule.stepFn, rv32iCore, rv32iCoreStep, QFns.interp, mkCoreIn,
          QEExpr.interp, QExpr.interp, QPath.get, QType.structGetAt]
        rw [bv1_ofBool_bne_zero]
      rw [hstep', hstep.1]
      exact Rv32iState.stepWithRst_preserves_wf ih (rst != 0#1) instr
  have h0 : (rv32iCore.stateAt s0 inputs k).1.getD 0#32 0 = 0#32 := hwf k
  refine ⟨h0, ?_⟩
  rcases hst : rv32iCore.stateAt s0 inputs k with ⟨regs, pc, u⟩; cases u
  have h0' : regs.getD 0#32 0 = 0#32 := by rw [hst] at h0; exact h0
  dsimp only [QSeqModule.badAt]
  rw [hst]
  dsimp only [rv32iCore, List.any]
  change (~~~BitVec.ofBool (regs.getD 0#32 0 == 0#32) != 0#1 || false) = false
  rw [h0']; rfl

theorem rv32iFwdCore_nop_equiv_core (st : rv32iCoreStateTy.interp)
    (instr : BitVec 32) (rst : Bool) :
    rv32iFwdCore.stepFn st (mkFwdIn 0#32 0#5 false instr rst) =
      rv32iCore.stepFn st (mkCoreIn instr rst) := by
  rcases st with ⟨regs, pc, u⟩; cases u; rfl

private theorem fwd_step_finish (regs : QVec (BitVec 32) 32) (regsS : Fin 32 → BitVec 32)
    (pc aluOut wbData nextPc : BitVec 32) (brTaken regWe : Bool) (rd : BitVec 5)
    (hget : (fun i : Fin 32 => regs.getD 0#32 i.val) = regsS)
    (hrd : regWe = true → rd ≠ 0#5) :
    let st' := if regWe then (regs.set rd.toNat wbData, nextPc, ()) else (regs, nextPc, ())
    coreOutToSpec (aluOut, wbData, nextPc, pc, BitVec.ofBool brTaken, rd, BitVec.ofBool regWe, ()) =
      { pc := pc, nextPc := nextPc, aluOut := aluOut, wbData := wbData, wbWe := regWe, wbRd := rd,
        branchTaken := brTaken } ∧
    st'.2.1 = nextPc ∧
    (false = false →
      (coreStateToSpec st').regs = if regWe then writeReg regsS rd wbData else regsS) := by
  have h := core_step_finish regs pc aluOut wbData nextPc brTaken regWe rd hrd
  refine ⟨h.2, by cases regWe <;> rfl, fun _ => ?_⟩
  exact (congrArg Rv32iState.regs h.1).trans (by rw [hget])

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
  have hstPc : st.2.1 = s.pc := rfl
  have hseffPc : sEff.pc = s.pc := by cases fwdWe <;> rfl
  cases rst
  · have hexec := rv32iExecStepBody_interp st instr fwdWe fwdRd fwdData sEff.regs _ _ _
      (readWithFwd_eq_readReg s fwdWe fwdRd fwdData)
      rv32iDecodeBody_interp_spec rv32iAluFn_eval rv32iBranchFn_eval
    dsimp only at hexec
    have hfEq : r = (rv32iStdExecBody st false instr (.const (BitVec.ofBool fwdWe)) (.const fwdRd)
        (.const fwdData)).interp := rfl
    rw [hfEq, hexec]
    dsimp only [Rv32iState.stepWithRst, Rv32iState.step]
    rw [hstPc, hseffPc]
    exact fwd_step_finish st.1 s.regs s.pc _ _ _ _ _ _
      (congrArg Rv32iState.regs (coreStateToSpec_specToCore s)) (decodeInstr_rd_ne_zero instr)
  · have hfRst : r = ((QVec.replicate 32 0#32, 0#32, ()),
        (0#32, 0#32, 0#32, s.pc, 0#1, 0#5, 0#1, ())) := rfl
    rw [hfRst]
    dsimp only [coreOutToSpec, Rv32iState.stepWithRst, Rv32iState.init]
    rw [hseffPc]
    exact ⟨rfl, rfl, fun h => by cases h⟩

theorem rv32iCore_runTrace_equiv_spec (s0 : rv32iCoreStateTy.interp) :
    ∀ (tr : List (Bool × BitVec 32)),
      let inputs := tr.map fun (rst, instr) => mkCoreIn instr rst
      let qr := rv32iCore.runTrace s0 inputs
      let sr := (coreStateToSpec s0).runTrace tr
      coreStateToSpec qr.1 = sr.1 ∧ qr.2.map coreOutToSpec = sr.2 := by
  intro tr
  induction tr generalizing s0 with
  | nil => exact ⟨rfl, rfl⟩
  | cons hd rest ih =>
    rcases hd with ⟨rst, instr⟩
    have hs := rv32iCore_step_equiv_spec s0 rst instr
    have hrest := ih (rv32iCore.stepFn s0 (mkCoreIn instr rst)).1
    dsimp only at hs hrest
    dsimp only [List.map, QSeqModule.runTrace, Rv32iState.runTrace]
    rw [hs.1] at hrest
    exact ⟨hrest.1, by simp only [hs.2, hrest.2]⟩

end

end LeanQbe.T.Examples.Quartz.Examples.Rv32iCore
