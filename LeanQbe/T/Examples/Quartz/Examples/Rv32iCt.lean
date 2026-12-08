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
import LeanQbe.T.Examples.Quartz.Elab.QuartzTermElab
meta import LeanQbe.T.Examples.Quartz.Elab.QuartzTermElab
public import LeanQbe.T.Examples.Quartz.Backend.BitsPack
public import LeanQbe.T.Examples.Quartz.Backend.WordNetlist
public import LeanQbe.T.Examples.Quartz.Backend.Bitblast
public import LeanQbe.T.Examples.Quartz.Backend.FastLower
public import LeanQbe.T.Examples.Quartz.Backend.CecBridge
public import LeanQbe.T.Examples.Quartz.Backend.PdrBridge
public import LeanQbe.T.Examples.Quartz.Backend.QuartzCec
public import LeanQbe.T.Examples.Cec.BvFraigVerify
public import LeanQbe.T.Examples.Cec.IndInv.Model
public import LeanQbe.T.Examples.Cec.Ref.Miter
public import LeanQbe.T.Examples.Cec.Seq.Aiger
public import LeanQbe.T.Examples.Cec.Seq.Aiger19
public import LeanQbe.T.Examples.Cec.Seq.SelfComp

/-!
# Constant-Time 10-Op RV32I ALU Pipeline (`Quartz.Examples.Rv32iCt`)

Proves `<= std3` (`0` behavioral Verilog/SV semantics, `0` unsafe axioms) unbounded `x0 == 0`
inductive safety (`rv32iCtAluPipe_x0_safe`) and 2-copy self-composition constant-time hardware
noninterference (`rv32iCtAluPipe_nonInterference`) for `rv32iCtAluPipe`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Examples.Rv32iCore

open LeanQbe.T.Examples
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Cec
open LeanQbe.T.Examples.Cec.Ref
open LeanQbe.T.Examples.Cec.Seq
open LeanQbe.T.Examples.Cec.IndInv
open LeanQbe.T.Examples.Quartz
open LeanQbe.T.Examples.Quartz.Backend
open FraigDSL
open LeanQbe.T.Examples.Quartz.Examples.Rv32iSpec
open LeanQbe.T.Examples.Quartz.Examples.Rv32iAlu

section CtAluVerification

set_option maxRecDepth 262144

@[expose] public section

@[reducible] def cqf {var fn} {a b : QType} (e : QExpr var fn (.pair a b)) :
    QExpr var fn a :=
  (quartz| $e.1)

@[reducible] def cqs {var fn} {a b : QType} (e : QExpr var fn (.pair a b)) :
    QExpr var fn b :=
  (quartz| $e.2)


def rv32iCtInTy : QType :=
  .struct "CtIn"
    [ ("secB", .bits 4), ("secA", .bits 4), ("op", .bits 4)
    , ("opValid", .bool), ("rst", .bool), ("clk", .bool) ]

def rv32iCtStateTy : QType :=
  .struct "CtState"
    [ ("secAcc", .bits 4), ("x0", .bits 4), ("pc", .bits 4)
    , ("cycleCnt", .bits 4), ("doneReg", .bool) ]

def rv32iCtOutTy : QType :=
  .struct "CtOut" [("secRes", .bits 4), ("pc", .bits 4), ("cycleCnt", .bits 4), ("done", .bool)]

def pCtInSecB : QPath := .struct "CtIn" [] "secB" .hole
  [("secA", .bits 4), ("op", .bits 4), ("opValid", .bool), ("rst", .bool), ("clk", .bool)]
def pCtInSecA : QPath := .struct "CtIn" [("secB", .bits 4)] "secA" .hole
  [("op", .bits 4), ("opValid", .bool), ("rst", .bool), ("clk", .bool)]
def pCtInOp : QPath := .struct "CtIn" [("secB", .bits 4), ("secA", .bits 4)] "op" .hole
  [("opValid", .bool), ("rst", .bool), ("clk", .bool)]
def pCtInVal : QPath := .struct "CtIn"
  [("secB", .bits 4), ("secA", .bits 4), ("op", .bits 4)] "opValid" .hole
  [("rst", .bool), ("clk", .bool)]
def pCtInRst : QPath := .struct "CtIn"
  [("secB", .bits 4), ("secA", .bits 4), ("op", .bits 4), ("opValid", .bool)] "rst" .hole
  [("clk", .bool)]
def pCtStAcc : QPath := .struct "CtState" [] "secAcc" .hole
  [("x0", .bits 4), ("pc", .bits 4), ("cycleCnt", .bits 4), ("doneReg", .bool)]
def pCtStX0 : QPath := .struct "CtState" [("secAcc", .bits 4)] "x0" .hole
  [("pc", .bits 4), ("cycleCnt", .bits 4), ("doneReg", .bool)]
def pCtStPc : QPath := .struct "CtState" [("secAcc", .bits 4), ("x0", .bits 4)] "pc" .hole
  [("cycleCnt", .bits 4), ("doneReg", .bool)]
def pCtStCnt : QPath := .struct "CtState"
  [("secAcc", .bits 4), ("x0", .bits 4), ("pc", .bits 4)] "cycleCnt" .hole [("doneReg", .bool)]

def ctAlu4 {var fn} (op : QExpr var fn (.bits 4)) (a b : QExpr var fn (.bits 4)) :
    QEExpr var fn (.bits 4) :=
  let isSub := (quartz| $op == 0x8#4)
  let isSll := (quartz| $op == 0x1#4)
  let isSlt := (quartz| $op == 0x2#4)
  let isSltu := (quartz| $op == 0x3#4)
  let isXor := (quartz| $op == 0x4#4)
  let isSrl := (quartz| $op == 0x5#4)
  let isSra := (quartz| $op == 0xD#4)
  let isOr := (quartz| $op == 0x6#4)
  let isAnd := (quartz| $op == 0x7#4)
  (quartz|
    let addR := $a + $b
    let subR := $a - $b
    let sltR := zext(4, $a .< $b)
    let sltuR := zext(4, $a < $b)
    let xorR := $a ^^^ $b
    let orR := $a ||| $b
    let andR := $a &&& $b
    let sll0 := $(sllStageExpr 1 3 (quartz| $b[0]) a)
    let sll1 := $(sllStageExpr 2 2 (quartz| $b[1]) (quartz| sll0))
    let fill := $isSra && $a[3]
    let shr0 := $(shrStageExpr 1 3 (quartz| fill) (quartz| $b[0]) a)
    let shr1 := $(shrStageExpr 2 2 (quartz| fill) (quartz| $b[1]) (quartz| shr0))
    if $isSub then subR
    else if $isSll then sll1
    else if $isSlt then sltR
    else if $isSltu then sltuR
    else if $isXor then xorR
    else if ($isSrl || $isSra) then shr1
    else if $isOr then orR
    else if $isAnd then andR
    else addR)

def ctAluPipeStep (var : QType → Type) (fn : QType → QType → Type) :
    QFns var fn (.pair rv32iCtStateTy rv32iCtInTy) (.pair rv32iCtStateTy rv32iCtOutTy) :=
  .retFn "ct_alu_step" "si" fun si =>
    (quartz|
      let st := si.1
      let inp := si.2
      let acc := st.secAcc
      let x0 := st.x0
      let pc := st.pc
      let cnt := st.cycleCnt
      let rst := inp.rst
      let opVal := inp.opValid
      let op := inp.op
      let sa := inp.secA
      let sb := inp.secB
      let opA := sa ^^^ acc
      let res := $(ctAlu4 (quartz| op) (quartz| opA) (quartz| sb))
      let nacc := if rst then 0#4 else if opVal then res else acc
      let nx0 := if rst then 0#4 else x0
      let npc := if rst then 0#4 else pc + 1#4
      let ncnt := if rst then 0#4 else cnt + 1#4
      let ndone := if rst then 0#1 else opVal
      let s5 : rv32iCtStateTy :=
        { secAcc := nacc, x0 := nx0, pc := npc, cycleCnt := ncnt, doneReg := ndone }
      let o4 : rv32iCtOutTy :=
        { secRes := res, pc := pc, cycleCnt := cnt, done := ndone }
      (s5, o4))

def ctBadX0 (var : QType → Type) (fn : QType → QType → Type) :
    QFns var fn (.pair rv32iCtStateTy rv32iCtInTy) .bool :=
  .retFn "ct_bad_x0" "si" fun si =>
    (quartz|
      let st := si.1
      let x0 := st.x0
      ~~~(x0 == 0#4))

def ctReset : QResetTree rv32iCtStateTy :=
  .struct "CtState"
    (.cons (.det (t := .bits 4) 0#4) (.cons (.det (t := .bits 4) 0#4)
      (.cons (.det (t := .bits 4) 0#4) (.cons (.det (t := .bits 4) 0#4)
        (.cons (.det (t := .bool) 0#1) .nil)))))

/-- Constant-time 10-op RV32I ALU secret-data execution pipeline (`QSeqModule`, `ADD`/`SUB`/
`SLL`/`SLT`/`SLTU`/`XOR`/`SRL`/`SRA`/`OR`/`AND`, `x0 == 0` invariant, public timing telemetry). -/
def rv32iCtAluPipe : QSeqModule rv32iCtInTy rv32iCtStateTy rv32iCtOutTy where
  name := "Rv32iCtAluPipe"
  initState := ctReset
  step := ctAluPipeStep
  bads := [ctBadX0]

def rv32iCtInv : IndInv where
  prop := 0
  clauses := (List.range 4).map fun j => [UInt32.ofNat (2 * (9 + j) + 1)]

def rv32iCtQp : QSecPartition rv32iCtInTy rv32iCtStateTy rv32iCtOutTy :=
  { pubPI := fun i => i.val < 7, obsPO := fun j => j.val < 9, pubReg := fun k => k.val < 13 }

end


public section

theorem rv32iCtAluPipe_wf : rv32iCtAluPipe.Wf := by quartz_wf

private def ctInvSteps : List FraigStep := [
  fsS 386 (
    z 15 ++ [45] ++ z 6 ++ [48,51] ++ z 7 ++ [55,58] ++ z 7 ++ [62,65] ++ z 4 ++ [69] ++ z 7
    ++ [73,76] ++ z 7 ++ [80,83] ++ z 7 ++ [87,90,0,69,70,71,69,72,73,74,75,76]
    ++ [77,78,73,76,79,80,81,82,83,84,85,80] ++ [83,86,88,87,89,90,91,92,88,90,0,69]
    ++ [70,71,69,72,73,74,75,76,77,78,73,76] ++ [79,80,81,82,83,84,85,80,83,86,87,88]
    ++ [89,90,91,92,87,90,93,45,46,47,48,49] ++ [50,55,56,57,62,63,64,46,49,56,63,45]
    ++ [48,55,62,69,45] ++ z 20 ++ [97,69,0,100,95] ++ z 2 ++ [98] ++ z 2 ++ [101] ++ z 10
    ++ [127] ++ z 5 ++ [111] ++ z 8 ++ [132] ++ z 2 ++ [111,112,0,111,112,113,0,137] ++ z 2
    ++ [140] ++ z 109 ++ [255] ++ z 3 ++ [258] ++ z 3 ++ [261] ++ z 7 ++ [268] ++ z 3 ++ [271]
    ++ z 3 ++ [274] ++ z 11 ++ [282,0,283,0,284] ++ z 5)
  , fsO (r 251 254 ++ r 282 291)
]

private def ctScHints0 : List Nat :=
  z 15 ++ [77] ++ z 6 ++ [80,83] ++ z 7 ++ [87,90] ++ z 7 ++ [94,97] ++ z 4 ++ [101] ++ z 7
  ++ [105,108] ++ z 7 ++ [112,115] ++ z 7 ++ [119,122,0,101,102,103,101,104,105,106,107,108]
  ++ [109,110,105,108,111,112,113,114,115,116,117,112]
  ++ [115,118,120,119,121,122,123,124,120,122,0,101]
  ++ [102,103,101,104,105,106,107,108,109,110,105,108]
  ++ [111,112,113,114,115,116,117,112,115,118,119,120]
  ++ [121,122,123,124,119,122,125,77,78,79,80,81] ++ [82,87,88,89,94,95,96,78,81,88,95,77]
  ++ [80,87,94,101,77] ++ z 20 ++ [129,101,0,132,127] ++ z 2 ++ [130] ++ z 2 ++ [133] ++ z 10
  ++ [159] ++ z 5 ++ [143] ++ z 8 ++ [164] ++ z 2 ++ [143,144,0,143,144,145,0,169] ++ z 2
  ++ [172] ++ z 109 ++ [287] ++ z 3 ++ [290] ++ z 3 ++ [293] ++ z 7 ++ [300] ++ z 3 ++ [303]
  ++ z 3 ++ [306] ++ z 23

private def ctScHints1 : List Nat :=
  [329] ++ z 6 ++ [332,335] ++ z 7 ++ [339,342] ++ z 7 ++ [346,349]
  ++ z 4 ++ [353] ++ z 7 ++ [357,360] ++ z 7 ++ [364,367] ++ z 7
  ++ [371,374,0,353,354,355,353,356,357,358,359,360]
  ++ [361,362,357,360,363,364,365,366,367,368,369,364]
  ++ [367,370,372,371,373,374,375,376,372,374,0,353]
  ++ [354,355,353,356,357,358,359,360,361,362,357,360]
  ++ [363,364,365,366,367,368,369,364,367,370,371,372]
  ++ [373,374,375,376,371,374,377,329,330,331,332,333]
  ++ [334,339,340,341,346,347,348,330,333,340,347,329] ++ [332,339,346,353,329] ++ z 16
  ++ [143,144,145,0,381,353,0,384,379] ++ z 2 ++ [382] ++ z 2 ++ [385] ++ z 10 ++ [408] ++ z 2
  ++ [164,165,166,143,167,168,169,170,171,172,173,174]
  ++ [164,175,176,143,144,177,143,144,145,178,169,179] ++ [180,172,181,182] ++ z 100
  ++ [283,284,285,286,287,288,289,287,290,291,292,290]
  ++ [293,294,295,293,296,297,298,299,300,301,302,300]
  ++ [303,304,305,303,306,307,308,306,309,310,311,312] ++ [313,314,315,316] ++ z 47

private def ctScSteps : List FraigStep := [
  fsS 793 (ctScHints0 ++ ctScHints1)
  , fsO []
]

private def ctOpt := fastCompileQSeqToAigSeq rv32iCtAluPipe
private theorem ctOpt_ok : ctOpt.isSome = true := by decide +kernel
private theorem ct_compile :
    compileWordToAigSeq (flattenQSeq rv32iCtAluPipe) = some (optGet ctOpt ctOpt_ok) :=
  fastCompileQSeqToAigSeq_eq _ (optGet_eq ctOpt ctOpt_ok)

private theorem ct_inv_ok :
    runIndInvCec (fastCompileQSeqToAig19 rv32iCtAluPipe)
      checkIndInvWf indInvProb rv32iCtInv 64 ctInvSteps = true := by
  decide +kernel

/-- Unbounded `<= std3` inductive safety (`PdrBridge`) for `rv32iCtAluPipe`: `x0 == 0` holds
at all cycles along all traces from reset. -/
theorem rv32iCtAluPipe_x0_safe :
    (flattenQSeq rv32iCtAluPipe).Safe 0 ∧
    (∀ (k : Nat) (s0 : rv32iCtStateTy.interp) (inputs : Nat → rv32iCtInTy.interp),
      rv32iCtAluPipe.initState.matchesState s0 → rv32iCtAluPipe.badAt s0 inputs k = false) := by
  obtain ⟨g19, p, hg, hwf, hp, hver⟩ := runIndInvCec_sound ct_inv_ok
  exact quartzSeq_safe_of_indInv rv32iCtAluPipe rv32iCtAluPipe_wf rfl
    (fastCompileQSeqToAig19_eq _ hg) rfl hwf hp 64 ctInvSteps hver

private theorem ct_sc_bound :
    2 * scNodeBound (wordToSeqAig (flattenQSeq rv32iCtAluPipe)
      (flattenQSeq_checkWf _ rv32iCtAluPipe_wf) ct_compile
      (rv32iCtQp.toSecPartition rv32iCtAluPipe) (fun _ _ => trivial)) 0 < 4294967296 := by
  decide +kernel

private theorem ct_sc_wf :
    checkCecProbWf (cecProbOfMiter (selfCompMiter (wordToSeqAig (flattenQSeq rv32iCtAluPipe)
      (flattenQSeq_checkWf _ rv32iCtAluPipe_wf) ct_compile
      (rv32iCtQp.toSecPartition rv32iCtAluPipe) (fun _ _ => trivial)))) = true := by
  decide +kernel

private theorem ct_sc_fraig :
    verifyCecFraig 64 (cecProbOfMiter (selfCompMiter (wordToSeqAig (flattenQSeq rv32iCtAluPipe)
      (flattenQSeq_checkWf _ rv32iCtAluPipe_wf) ct_compile
      (rv32iCtQp.toSecPartition rv32iCtAluPipe) (fun _ _ => trivial)))) ctScSteps = true := by
  decide +kernel

/-- Unbounded `<= std3` 2-copy self-composition constant-time hardware noninterference
(`SelfComp`) for `rv32iCtAluPipe`: secret ALU operands (`secA`, `secB`) and accumulator
(`secAcc`) never leak into observable `pc`, `cycleCnt`, or `done` timing outputs. -/
theorem rv32iCtAluPipe_nonInterference :
    TraceNonInterference ((flattenQSeq rv32iCtAluPipe).toSeqCircuit [])
      (rv32iCtQp.toSecPartition rv32iCtAluPipe) ∧
    QuartzNonInterference rv32iCtAluPipe rv32iCtQp :=
  quartzSeq_nonInterference rv32iCtAluPipe rv32iCtAluPipe_wf ct_compile rv32iCtQp
    ct_sc_bound ct_sc_wf 64 ctScSteps ct_sc_fraig

end

end CtAluVerification

end LeanQbe.T.Examples.Quartz.Examples.Rv32iCore
