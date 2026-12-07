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
open LeanQbe.T.Examples.Quartz.Examples.Rv32iSpec
open LeanQbe.T.Examples.Quartz.Examples.Rv32iAlu

section CtAluVerification

set_option maxRecDepth 262144
set_option maxHeartbeats 2000000

@[expose] public section

@[reducible] def cqf {var fn} {a b : QType} (e : QExpr var fn (.pair a b)) :
    QExpr var fn a :=
  .get (.pairL .hole b) e .tt

@[reducible] def cqs {var fn} {a b : QType} (e : QExpr var fn (.pair a b)) :
    QExpr var fn b :=
  .get (.pairR a .hole) e .tt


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
  let isSub := qEqConst op 0x8#4; let isSll := qEqConst op 0x1#4
  let isSlt := qEqConst op 0x2#4; let isSltu := qEqConst op 0x3#4
  let isXor := qEqConst op 0x4#4; let isSrl := qEqConst op 0x5#4
  let isSra := qEqConst op 0xD#4; let isOr := qEqConst op 0x6#4; let isAnd := qEqConst op 0x7#4
  .letE "addR" (.binop .add a b) fun addR => .letE "subR" (.binop .sub a b) fun subR =>
  .letE "sltR" (.unop (.resize false) (.binop (.compare true .lt) a b)) fun sltR =>
  .letE "sltuR" (.unop (.resize false) (.binop (.compare false .lt) a b)) fun sltuR =>
  .letE "xorR" (.binop .xor a b) fun xorR =>
  .letE "orR" (.binop .or a b) fun orR => .letE "andR" (.binop .and a b) fun andR =>
  .letE "sll0" (sllStageExpr 1 3 (qBit 0 b) a) fun l0 =>
  .letE "sll1" (sllStageExpr 2 2 (qBit 1 b) (.var l0)) fun l1 =>
  .letE "fill" (qAnd isSra (qBit 3 a)) fun fill =>
  .letE "shr0" (shrStageExpr 1 3 (.var fill) (qBit 0 b) a) fun r0 =>
  .letE "shr1" (shrStageExpr 2 2 (.var fill) (qBit 1 b) (.var r0)) fun r1 =>
    .ret (.ite isSub (.var subR) (.ite isSll (.var l1) (.ite isSlt (.var sltR)
      (.ite isSltu (.var sltuR) (.ite isXor (.var xorR) (.ite (qOr isSrl isSra) (.var r1)
        (.ite isOr (.var orR) (.ite isAnd (.var andR) (.var addR)))))))))

def ctAluPipeStep (var : QType → Type) (fn : QType → QType → Type) :
    QFns var fn (.pair rv32iCtStateTy rv32iCtInTy) (.pair rv32iCtStateTy rv32iCtOutTy) :=
  .retFn "ct_alu_step" "si" fun si =>
    .letE "st" (cqf (.var si)) fun st => .letE "inp" (cqs (.var si)) fun inp =>
    .letE "acc" (.get pCtStAcc (.var st) .tt) fun acc =>
    .letE "x0" (.get pCtStX0 (.var st) .tt) fun x0 =>
    .letE "pc" (.get pCtStPc (.var st) .tt) fun pc =>
    .letE "cnt" (.get pCtStCnt (.var st) .tt) fun cnt =>
    .letE "rst" (.get pCtInRst (.var inp) .tt) fun rst =>
    .letE "opVal" (.get pCtInVal (.var inp) .tt) fun opVal =>
    .letE "op" (.get pCtInOp (.var inp) .tt) fun op =>
    .letE "sa" (.get pCtInSecA (.var inp) .tt) fun sa =>
    .letE "sb" (.get pCtInSecB (.var inp) .tt) fun sb =>
    .letE "opA" (.binop .xor (.var sa) (.var acc)) fun opA =>
    .bind "res" (ctAlu4 (.var op) (.var opA) (.var sb)) fun res =>
    .letE "nacc" (.ite (.var rst) (.const 0#4)
      (.ite (.var opVal) (.var res) (.var acc))) fun nacc =>
    .letE "nx0" (.ite (.var rst) (.const 0#4) (.var x0)) fun nx0 =>
    .letE "npc" (.ite (.var rst) (.const 0#4) (.binop .add (.var pc) (.const 1#4))) fun npc =>
    .letE "ncnt" (.ite (.var rst) (.const 0#4) (.binop .add (.var cnt) (.const 1#4))) fun ncnt =>
    .letE "ndone" (.ite (.var rst) (.const 0#1) (.var opVal)) fun ndone =>
    qBindSetField "CtState" [] "secAcc"
      [("x0", .bits 4), ("pc", .bits 4), ("cycleCnt", .bits 4), ("doneReg", .bool)]
      (.const rv32iCtStateTy.default) (.var nacc) fun s1 =>
    qBindSetField "CtState" [("secAcc", .bits 4)] "x0"
      [("pc", .bits 4), ("cycleCnt", .bits 4), ("doneReg", .bool)] (.var s1) (.var nx0) fun s2 =>
    qBindSetField "CtState" [("secAcc", .bits 4), ("x0", .bits 4)] "pc"
      [("cycleCnt", .bits 4), ("doneReg", .bool)] (.var s2) (.var npc) fun s3 =>
    qBindSetField "CtState" [("secAcc", .bits 4), ("x0", .bits 4), ("pc", .bits 4)] "cycleCnt"
      [("doneReg", .bool)] (.var s3) (.var ncnt) fun s4 =>
    qBindSetField "CtState" [("secAcc", .bits 4), ("x0", .bits 4), ("pc", .bits 4),
      ("cycleCnt", .bits 4)] "doneReg" [] (.var s4) (.var ndone) fun s5 =>
    qBindSetField "CtOut" [] "secRes" [("pc", .bits 4), ("cycleCnt", .bits 4), ("done", .bool)]
      (.const rv32iCtOutTy.default) (.var res) fun o1 =>
    qBindSetField "CtOut" [("secRes", .bits 4)] "pc" [("cycleCnt", .bits 4), ("done", .bool)]
      (.var o1) (.var pc) fun o2 =>
    qBindSetField "CtOut" [("secRes", .bits 4), ("pc", .bits 4)] "cycleCnt" [("done", .bool)]
      (.var o2) (.var cnt) fun o3 =>
    qBindSetField "CtOut" [("secRes", .bits 4), ("pc", .bits 4), ("cycleCnt", .bits 4)] "done" []
      (.var o3) (.var ndone) fun o4 =>
    .ret (.binop .mkPair (.var s5) (.var o4))

def ctBadX0 (var : QType → Type) (fn : QType → QType → Type) :
    QFns var fn (.pair rv32iCtStateTy rv32iCtInTy) .bool :=
  .retFn "ct_bad_x0" "si" fun si =>
    .letE "st" (cqf (.var si)) fun st => .letE "x0" (.get pCtStX0 (.var st) .tt) fun x0 =>
    .ret (qNot (qEqConst (.var x0) 0#4))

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

private def gRangeGo (cur : Nat) : Nat → List Nat
  | 0 => [] | k + 1 => cur :: gRangeGo (cur + 1) k
private def z (n : Nat) : List Nat := List.replicate n 0
private def r (lo hi : Nat) : List Nat := if lo ≤ hi then gRangeGo lo (hi - lo + 1) else []
private def fsS (c : Nat) (hs : List Nat) : FraigStep := .strash c hs
private def fsO (cs : List Nat) : FraigStep := .outputSat cs

private def runIndInvCec {In State Out : QType}
    (m : QSeqModule In State Out) (inv : IndInv)
    (lim : Nat) (steps : List FraigStep) : Bool :=
  match fastCompileQSeqToAig19 m with
  | none => false
  | some g19 =>
    checkIndInvWf g19.base.L inv &&
    match indInvProb g19 inv with
    | none => false
    | some p => verifyCecFraig lim p steps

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

private def ctScSteps : List FraigStep := [
  fsS 793 (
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
    ++ z 3 ++ [306] ++ z 23 ++ [329] ++ z 6 ++ [332,335] ++ z 7 ++ [339,342] ++ z 7 ++ [346,349]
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
    ++ [303,304,305,303,306,307,308,306,309,310,311,312] ++ [313,314,315,316] ++ z 47)
  , fsO []
]


private def ctOptGet {α : Type} : (o : Option α) → o.isSome = true → α
  | some a, _ => a

private theorem ctOptGet_eq {α : Type} :
    ∀ (o : Option α) (h : o.isSome = true), o = some (ctOptGet o h)
  | some _, _ => rfl

private def ctOpt := fastCompileQSeqToAigSeq rv32iCtAluPipe
private theorem ctOpt_ok : ctOpt.isSome = true := by decide +kernel
private theorem ct_compile :
    compileWordToAigSeq (flattenQSeq rv32iCtAluPipe) = some (ctOptGet ctOpt ctOpt_ok) :=
  fastCompileQSeqToAigSeq_eq _ (ctOptGet_eq ctOpt ctOpt_ok)

private theorem ct_inv_ok :
    runIndInvCec rv32iCtAluPipe rv32iCtInv 64 ctInvSteps = true := by decide +kernel

/-- Unbounded `<= std3` inductive safety (`PdrBridge`) for `rv32iCtAluPipe`: `x0 == 0` holds
at all cycles along all traces from reset. -/
theorem rv32iCtAluPipe_x0_safe :
    (flattenQSeq rv32iCtAluPipe).Safe 0 ∧
    (∀ (k : Nat) (s0 : rv32iCtStateTy.interp) (inputs : Nat → rv32iCtInTy.interp),
      rv32iCtAluPipe.initState.matchesState s0 → rv32iCtAluPipe.badAt s0 inputs k = false) := by
  have h := ct_inv_ok
  unfold runIndInvCec at h
  cases hg : fastCompileQSeqToAig19 rv32iCtAluPipe with
  | none => simp [hg] at h
  | some g19 =>
    cases hp : indInvProb g19 rv32iCtInv with
    | none => simp [hg, hp] at h
    | some p =>
      simp only [hg, hp, Bool.and_eq_true] at h
      exact quartzSeq_safe_of_indInv rv32iCtAluPipe rv32iCtAluPipe_wf rfl
        (fastCompileQSeqToAig19_eq _ hg) rfl h.1 hp 64 ctInvSteps h.2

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
