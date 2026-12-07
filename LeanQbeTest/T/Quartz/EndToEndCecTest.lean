/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Native.Std3Guard
import LeanQbe.T.Native.NatBytes
import LeanQbe.T.Examples.Bitblast.Ref.Aig
import LeanQbe.T.Examples.Bitblast.Ref.BVProg
import LeanQbe.T.Examples.Arisca.ArtCore
import LeanQbe.T.Examples.Arisca.ArtSound
import LeanQbe.T.Examples.Arisca.Spec.Sem
import LeanQbe.T.Examples.Cec.Ref.Miter
import LeanQbe.T.Examples.Cec.Ref.Wire
import LeanQbe.T.Examples.Cec.BvFraigVerify
import LeanQbe.T.Examples.Cec.Seq.Model
import LeanQbe.T.Examples.Cec.Seq.Aiger
import LeanQbe.T.Examples.Cec.Seq.Aiger19
import LeanQbe.T.Examples.Cec.Seq.AigerMiter
import LeanQbe.T.Examples.Cec.Seq.AigerEncode
import LeanQbe.T.Examples.Cec.Seq.SelfComp
import LeanQbe.T.Examples.Cec.IndInv.Model
import LeanQbe.T.Examples.Cec.Netlist.Syntax
import LeanQbe.T.Examples.Cec.Netlist.Parser
import LeanQbe.T.Examples.Cec.Netlist.Cells
import LeanQbe.T.Examples.Cec.Netlist.AigLower
import LeanQbe.T.Examples.Cec.Netlist.Lower
import LeanQbe.T.Examples.Quartz.Syntax
import LeanQbe.T.Examples.Quartz.Transform
import LeanQbe.T.Examples.Quartz.Wf
import LeanQbe.T.Examples.Quartz.Backend.BitsPack
import LeanQbe.T.Examples.Quartz.Backend.WordNetlist
import LeanQbe.T.Examples.Quartz.Backend.Bitblast
import LeanQbe.T.Examples.Quartz.Backend.BitblastLemmas
import LeanQbe.T.Examples.Quartz.Backend.FastEncode
import LeanQbe.T.Examples.Quartz.Backend.FastLower
import LeanQbe.T.Examples.Quartz.Backend.CecBridge
import LeanQbe.T.Examples.Quartz.Backend.PdrBridge
import LeanQbe.T.Examples.Quartz.Backend.Flatten
import LeanQbe.T.Examples.Quartz.Backend.FlattenLemmas
import LeanQbe.T.Examples.Quartz.Backend.QuartzCec
meta import LeanQbe.T.Examples.Bitblast.Ref.Aig
meta import LeanQbe.T.Examples.Cec.Ref.Miter
meta import LeanQbe.T.Examples.Cec.BvFraigVerify
meta import LeanQbe.T.Examples.Cec.Seq.Aiger
meta import LeanQbe.T.Examples.Cec.Seq.Aiger19
meta import LeanQbe.T.Examples.Cec.Seq.AigerMiter
meta import LeanQbe.T.Examples.Cec.Seq.AigerEncode
meta import LeanQbe.T.Examples.Cec.IndInv.Model
meta import LeanQbe.T.Examples.Cec.Netlist.Syntax
meta import LeanQbe.T.Examples.Cec.Netlist.Parser
meta import LeanQbe.T.Examples.Cec.Netlist.Cells
meta import LeanQbe.T.Examples.Cec.Netlist.AigLower
meta import LeanQbe.T.Examples.Cec.Netlist.Lower
meta import LeanQbe.T.Examples.Quartz.Syntax
meta import LeanQbe.T.Examples.Quartz.Transform
meta import LeanQbe.T.Examples.Quartz.Backend.BitsPack
meta import LeanQbe.T.Examples.Quartz.Backend.WordNetlist
meta import LeanQbe.T.Examples.Quartz.Backend.Bitblast
meta import LeanQbe.T.Examples.Quartz.Backend.FastEncode
meta import LeanQbe.T.Examples.Quartz.Backend.FastLower
meta import LeanQbe.T.Examples.Quartz.Backend.CecBridge
meta import LeanQbe.T.Examples.Quartz.Backend.PdrBridge
meta import LeanQbe.T.Examples.Quartz.Backend.Flatten
meta import LeanQbe.T.Examples.Quartz.Backend.QuartzCec

/-!
# End-to-End `Quartz` Reference HDL → `Cec.Netlist` / `Arisca` / `Pdr` / `SelfComp` Proofs
  (`LeanQbeTest.T.Quartz.EndToEndCecTest`)

Closed `<= std3` (`0` sorry, `0` behavioral Verilog/SystemVerilog RTL semantics, `0` custom axioms)
end-to-end hardware verification suite checking real typed `Quartz` reference circuits against
structural gate-level standard-cell & DFF netlists (`Cec.Netlist`), inductive invariants
(`Cec.IndInv`), algebraic multiplier specs (`Arisca`), and 2-copy self-composition noninterference
(`Cec.Seq.SelfComp`):

1. **`Counter` (`quartzCounter8 : QSeqModule`):**
   - `quartzCounter8_traceEquiv_netlist` (`quartzSeq_traceEquiv_netlist` against `ICG_POS` + `FA` +
     `DFF_ARST` structural netlist) & `quartzCounter8_safe` (`quartzSeq_safe_of_indInv`).
2. **`Fifo1` (`quartzFifo1 : QSeqModule`):**
   - Modular `QFns.letFn` `full`/`empty`/`enq`/`deq` + mixed `QResetTree` (`valid := 0#1`,
     `payload := undef`), `quartzFifo1_traceEquiv_netlist` against mixed `DFF_ARST` + `DFF_EN`
     structural gate-level netlist, and `quartzFifo1_safe` across all mixed-reset states.
3. **`Alu` (`quartzAlu8 : QFns`, 7-op `ADD / SUB / SLT / SLTU / XOR / OR / AND`):**
   - `quartzAlu8_eq_netlist` & `quartzAlu8_netlist_spec` (`quartzComb_eq_netlist` against a
     shared-subtractor + overflow-`SLT` + De Morgan structural gate-level netlist).
4. **`Mul` (`quartzMul4Spec` & `quartzMul4ShiftAdd : QFns`):**
   - `quartzMul4_eq_shiftAdd` (`quartzComb_eq_of_fraig`), `quartzMul4_eq_netlist`
     (`quartzComb_eq_netlist` against a 4×4 `AND2`+`HA`+`FA` structural array multiplier),
     `quartzMul4_arisca_parse_roundtrip`, and `quartzMul4_eq_of_arisca` (`quartzMul_eq_of_arisca`).
5. **`SecPipe` (`quartzSecPipe : QSeqModule`):**
   - Rich `Struct` + `Array` + asymmetric `Either` (`QEExpr.case` + `QPath.array` `.upd`) + mixed
     reset pipeline proved noninterfering (`quartzSecPipe_nonInterference`) via
     `quartzSeq_nonInterference`.
6. **Asymmetric `Either` `canonicalizeSlot`, Diamond `QFns.letFn` Memoization & `#assert_std3`.**
-/

set_option autoImplicit false

namespace LeanQbeTest.T.Quartz.EndToEndCecTest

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

section
set_option maxRecDepth 16384

/-! ## 0. Pure Kernel-Reducible Simulation-Guided FRAIG Witness Builder -/

private def piSimBase : Nat → UInt32
  | 0 => 0xaaaaaaaa
  | 1 => 0xcccccccc
  | 2 => 0xf0f0f0f0
  | 3 => 0xff00ff00
  | 4 => 0xffff0000
  | 5 => 0x69969669
  | 6 => 0xa55a5aa5
  | 7 => 0x3c3cc3c3
  | 8 => 0x55aa55aa
  | 9 => 0x33cc33cc
  | 10 => 0x0f0ff0f0
  | 11 => 0x96696996
  | 12 => 0xc33c3cc3
  | 13 => 0x71d2b4e8
  | 14 => 0x1b4e87d2
  | _ => 0x2d4eb178

private def piSimPattern (i : Nat) : UInt32 :=
  let b := piSimBase (i % 16)
  let s := UInt32.ofNat ((i / 16) * 7 + (i % 5))
  (b <<< (s &&& 15)) ^^^ (b >>> ((32 - s) &&& 15)) ^^^ UInt32.ofNat (i * 2654435761 % 65536)

private def evalSimNode (nPi : Nat) (sim : BinTree UInt32) (nd : Nat) : UInt32 :=
  if nd == 0 then 0
  else if nd ≤ nPi then piSimPattern nd
  else (sim.get? nd).getD 0

private def evalSimLit (nPi : Nat) (sim : BinTree UInt32) (l : UInt32) : UInt32 :=
  let v := evalSimNode nPi sim (l >>> 1).toNat
  if (l &&& 1) == 0 then v else ~~~v

private def expandBfsCone (nPi : Nat) (ng : BinTree (UInt32 × UInt32)) :
    Nat → List Nat → List Nat → List Nat
  | 0, _, vis => vis
  | _ + 1, [], vis => vis
  | d + 1, frontier, vis =>
    let (nextF, vis') := frontier.foldl (fun (nf, v) nd =>
      if nd ≤ nPi || v.contains nd then (nf, v)
      else
        match ng.get? nd with
        | none => (nf, v)
        | some (l, r) => ((l >>> 1).toNat :: (r >>> 1).toNat :: nf, nd :: v)) ([], vis)
    expandBfsCone nPi ng d nextF vis'

private def tryEquivMerge (fuel nPi nc : Nat) (ng : BinTree (UInt32 × UInt32))
    (nid : Nat) (refLit : UInt32) (depth : Nat) : Option (List Nat) :=
  let refNd := (refLit >>> 1).toNat
  let seeds := if refNd ≤ nPi then [nid] else [nid, refNd]
  let raw := expandBfsCone nPi ng depth seeds []
  let cone := (List.range' (nPi + 1) nc).filter raw.contains
  match fraigConeClauses nPi nc ng cone with
  | none => none
  | some cs =>
    let tLit := UInt32.ofNat (2 * nid)
    let xorCs := [fraigPosLit tLit, fraigPosLit refLit] ::
      [fraigNegLit tLit, fraigNegLit refLit] :: cs
    if dpllRefuteClauses fuel xorCs then some cone else none

private def flushStrashStep (hintsRev : List Nat) (stepsRev : List FraigStep) : List FraigStep :=
  match hintsRev with
  | [] => stepsRev
  | _ => .strash hintsRev.length hintsRev.reverse :: stepsRev

private def autoFraigSweep (fuel nPi : Nat) :
    Nat → List (UInt32 × UInt32) → Nat → BinTree (UInt32 × UInt32) → BinTree UInt32 →
    BinTree UInt32 → List ((UInt32 × UInt32) × Nat) → List (UInt32 × Nat) →
    List Nat → List FraigStep →
    List FraigStep × BinTree (UInt32 × UInt32) × Nat × BinTree UInt32
  | _, [], nc, ng, subst, _, _, _, hintsRev, stepsRev =>
    ((flushStrashStep hintsRev stepsRev).reverse, ng, nc, subst)
  | cur, (g0, g1) :: rest, nc, ng, subst, sim, seen, simClasses, hintsRev, stepsRev =>
    let lhs := fraigSubstLit nPi subst g0
    let rhs := fraigSubstLit nPi subst g1
    if lhs == 0 || rhs == 0 then
      autoFraigSweep fuel nPi (cur + 1) rest nc ng (subst.insert cur 0) sim seen simClasses
        (0 :: hintsRev) stepsRev
    else if lhs == 1 then
      autoFraigSweep fuel nPi (cur + 1) rest nc ng (subst.insert cur rhs) sim seen simClasses
        (0 :: hintsRev) stepsRev
    else if rhs == 1 then
      autoFraigSweep fuel nPi (cur + 1) rest nc ng (subst.insert cur lhs) sim seen simClasses
        (0 :: hintsRev) stepsRev
    else if lhs == rhs then
      autoFraigSweep fuel nPi (cur + 1) rest nc ng (subst.insert cur lhs) sim seen simClasses
        (0 :: hintsRev) stepsRev
    else if lhs == (rhs ^^^ 1) then
      autoFraigSweep fuel nPi (cur + 1) rest nc ng (subst.insert cur 0) sim seen simClasses
        (0 :: hintsRev) stepsRev
    else
      let pair := if lhs > rhs then (rhs, lhs) else (lhs, rhs)
      match seen.find? (fun p => p.1 == pair) with
      | some (_, hid) =>
        autoFraigSweep fuel nPi (cur + 1) rest nc ng
          (subst.insert cur (UInt32.ofNat (2 * hid))) sim seen simClasses
          (hid :: hintsRev) stepsRev
      | none =>
        let nid := nPi + 1 + nc
        let ng' := ng.insert nid pair
        let nc' := nc + 1
        let sVal := evalSimLit nPi sim pair.1 &&& evalSimLit nPi sim pair.2
        let sim' := sim.insert nid sVal
        let seen' := (pair, nid) :: seen
        let canon := if (sVal &&& 1) == 0 then sVal else ~~~sVal
        let candLits : List UInt32 :=
          if sVal == 0 then [0]
          else if sVal == ~~~0 then [1]
          else
            simClasses.filterMap fun (c, refId) =>
              if c != canon then none
              else
                let rSim := evalSimNode nPi sim' refId
                if sVal == rSim then some (UInt32.ofNat (2 * refId))
                else if sVal == ~~~rSim then some (UInt32.ofNat (2 * refId + 1))
                else none
        let merged? := candLits.findSome? fun refLit =>
          (tryEquivMerge fuel nPi nc' ng' nid refLit 8).map fun cone => (refLit, cone)
        match merged? with
        | some (refLit, cone) =>
          let steps1 := flushStrashStep (0 :: hintsRev) stepsRev
          let steps2 := .equivSat cur refLit cone :: steps1
          autoFraigSweep fuel nPi (cur + 1) rest nc' ng' (subst.insert cur refLit) sim' seen'
            simClasses [] steps2
        | none =>
          let simClasses' := (canon, nid) :: simClasses
          autoFraigSweep fuel nPi (cur + 1) rest nc' ng'
            (subst.insert cur (UInt32.ofNat (2 * nid))) sim' seen' simClasses'
            (0 :: hintsRev) stepsRev

private def autoStrashOnlySweep (nPi : Nat) :
    Nat → List (UInt32 × UInt32) → Nat → BinTree (UInt32 × UInt32) → BinTree UInt32 →
    List ((UInt32 × UInt32) × Nat) → List Nat →
    List Nat × BinTree (UInt32 × UInt32) × Nat × BinTree UInt32
  | _, [], nc, ng, subst, _, hintsRev => (hintsRev.reverse, ng, nc, subst)
  | cur, (g0, g1) :: rest, nc, ng, subst, seen, hintsRev =>
    let lhs := fraigSubstLit nPi subst g0
    let rhs := fraigSubstLit nPi subst g1
    if lhs == 0 || rhs == 0 then
      autoStrashOnlySweep nPi (cur + 1) rest nc ng (subst.insert cur 0) seen (0 :: hintsRev)
    else if lhs == 1 then
      autoStrashOnlySweep nPi (cur + 1) rest nc ng (subst.insert cur rhs) seen (0 :: hintsRev)
    else if rhs == 1 then
      autoStrashOnlySweep nPi (cur + 1) rest nc ng (subst.insert cur lhs) seen (0 :: hintsRev)
    else if lhs == rhs then
      autoStrashOnlySweep nPi (cur + 1) rest nc ng (subst.insert cur lhs) seen (0 :: hintsRev)
    else if lhs == (rhs ^^^ 1) then
      autoStrashOnlySweep nPi (cur + 1) rest nc ng (subst.insert cur 0) seen (0 :: hintsRev)
    else
      let pair := if lhs > rhs then (rhs, lhs) else (lhs, rhs)
      match seen.find? (fun p => p.1 == pair) with
      | some (_, hid) =>
        autoStrashOnlySweep nPi (cur + 1) rest nc ng
          (subst.insert cur (UInt32.ofNat (2 * hid))) seen (hid :: hintsRev)
      | none =>
        let nid := nPi + 1 + nc
        autoStrashOnlySweep nPi (cur + 1) rest (nc + 1) (ng.insert nid pair)
          (subst.insert cur (UInt32.ofNat (2 * nid))) ((pair, nid) :: seen) (0 :: hintsRev)

/-- Fast structural-hashing + ascending-cone witness builder for compact sequential/multiplier
miters (`0` intermediate DPLL calls during witness generation). -/
private def autoStrashSteps (prob : CecProb) : List FraigStep :=
  let nPi := prob.orig.A
  let gs := prob.orig.nodes.toList
  let (hints, ng, nc, subst) := autoStrashOnlySweep nPi (nPi + 1) gs 0 .empty .empty [] []
  match fraigFoldMiterOuts nPi ng nc subst 0 prob.outs with
  | none => []
  | some (ng', nc', root) =>
    let cone :=
      if root == 0 then []
      else
        let vis := expandBfsCone nPi ng' (nc' + 1) [(root >>> 1).toNat] []
        (List.range' (nPi + 1) nc').filter vis.contains
    [.strash gs.length hints, .outputSat cone]

/-- Simulation-guided `.equivSat` FRAIG witness builder (used in `#guard` netlist checks). -/
private def autoFraigSteps (prob : CecProb) (fuel : Nat := 64) : List FraigStep :=
  let nPi := prob.orig.A
  let gs := prob.orig.nodes.toList
  let (steps, ng, nc, subst) := autoFraigSweep fuel nPi (nPi + 1) gs 0 .empty .empty .empty [] []
    [] []
  match fraigFoldMiterOuts nPi ng nc subst 0 prob.outs with
  | none => []
  | some (ng', nc', root) =>
    let cone :=
      if root == 0 then []
      else
        let vis := expandBfsCone nPi ng' (nc' + 1) [(root >>> 1).toNat] []
        (List.range' (nPi + 1) nc').filter vis.contains
    steps ++ [.outputSat cone]

private abbrev qfst {var : QType → Type} {fn : QType → QType → Type} {a b : QType}
    (e : QExpr var fn (.pair a b)) : QExpr var fn a :=
  .get (.pairL .hole b) e .tt

private abbrev qsnd {var : QType → Type} {fn : QType → QType → Type} {a b : QType}
    (e : QExpr var fn (.pair a b)) : QExpr var fn b :=
  .get (.pairR a .hole) e .tt

private def emptyAigerSeq : AigerSeq where
  I := 0
  L := 0
  O := 0
  A := 0
  latchNext := #[]
  latchReset := #[]
  outs := #[]
  ands := #[]

/-! ## 1. Quartz 8-Bit Even Counter (`quartzCounter8` → `Cec.Netlist` + `IndInv` Safety) -/

/-- Packed layout: bit `0 = clk`, bit `1 = rst`, bit `2 = en`. -/
def counter8InTy : QType :=
  .struct "Counter8In" [("en", .bool), ("rst", .bool), ("clk", .bool)]

private def c8PathEn : QPath :=
  .struct "Counter8In" [] "en" .hole [("rst", .bool), ("clk", .bool)]
private def c8PathRst : QPath :=
  .struct "Counter8In" [("en", .bool)] "rst" .hole [("clk", .bool)]

def counter8Step (var : QType → Type) (fn : QType → QType → Type) :
    QFns var fn (.pair (.bits 8) counter8InTy) (.pair (.bits 8) (.bits 8)) :=
  .retFn "counter8_step" "si" fun si =>
    .letE "cnt" (qfst (.var si)) fun cnt =>
    .letE "inp" (qsnd (.var si)) fun inp =>
    .letE "en" (.get c8PathEn (.var inp) .tt) fun en =>
    .letE "rst" (.get c8PathRst (.var inp) .tt) fun rst =>
    .letE "inc" (.binop .add (.var cnt) (.const (t := .bits 8) 2#8)) fun inc =>
    .letE "nxt" (.ite (.var rst) (.const (t := .bits 8) 0#8)
      (.ite (.var en) (.var inc) (.var cnt))) fun nxt =>
    .ret (.binop .mkPair (.var nxt) (.var cnt))

def counter8BadOdd (var : QType → Type) (fn : QType → QType → Type) :
    QFns var fn (.pair (.bits 8) counter8InTy) .bool :=
  .retFn "counter8_bad_odd" "si" fun si =>
    .ret (.unop (.slice 0 1) (qfst (.var si)))

def quartzCounter8 : QSeqModule counter8InTy (.bits 8) (.bits 8) where
  name := "QuartzEvenCounter8"
  initState := .det 0#8
  step := counter8Step
  bads := [counter8BadOdd]

theorem quartzCounter8_wf : quartzCounter8.Wf := by
  quartz_wf

private def counter8NetlistSrc : String := Id.run do
  let mut lines : Array String := #[
    "module quartz_counter8 (",
    "  input clk,",
    "  input rst,",
    "  input en,",
    "  output [0:7] q",
    ");",
    "  wire gclk, zero_b, one_b;",
    "  wire [0:8] c;",
    "  wire [0:7] sum, cnt;",
    "  ICG_POS u_icg (.CLK(clk), .EN(en), .TE(1'b0), .GCLK(gclk));",
    "  TIE0 u_z (.Y(zero_b));",
    "  TIE1 u_o (.Y(one_b));",
    "  TIE0 u_c0 (.Y(c[0]));"
  ]
  for i in List.range 8 do
    let bPin := if i == 1 then "one_b" else "zero_b"
    lines := lines.push
      s!"  FA u_fa_{i} (.A(cnt[{i}]), .B({bPin}), .CI(c[{i}]), .SUM(sum[{i}]), .CO(c[{i+1}]));"
    lines := lines.push
      s!"  DFF_ARST u_ff_{i} (.CLK(gclk), .D(sum[{i}]), .RST(rst), .Q(cnt[{i}]), .QN());"
    lines := lines.push s!"  BUF u_q_{i} (.A(cnt[{i}]), .Y(q[{i}]));"
  lines := lines.push "endmodule"
  return String.intercalate "\n" lines.toList

def counter8Elab : ElabNetlist :=
  let piIds : Array NetId := #[0, 1, 2]
  let poSigs : Array NetSig := ((List.range 8).map fun i => .net (3 + i)).toArray
  let flops : Array ElabFlop := ((List.range 8).map fun i =>
    { instName := "u_ff", laneIdx := i, qId := 11 + i, dSig := .net (19 + i)
    , enConds := [{ enSig := .net 2, enActive := true, teSig? := some (.const false) }]
    , rst := { kind := .async, sig? := some (.net 1), active := true, resetVal := false }
    , rootClock := .net 0, clkPol := .posedge }).toArray
  let c0Drv : CombNetDriver := { outId := 27, expr := .const false }
  let faDrvs : List CombNetDriver := (List.range 8).flatMap fun i =>
    let a := CombNetExpr.net (11 + i)
    let b := CombNetExpr.const (i == 1)
    let ci := CombNetExpr.net (27 + i)
    [ { outId := 19 + i, expr := .xor (.xor a b) ci }
    , { outId := 27 + i + 1, expr := .or (.and a b) (.and ci (.xor a b)) } ]
  let qDrvs : List CombNetDriver := (List.range 8).map fun i =>
    { outId := 3 + i, expr := .net (11 + i) }
  { numNets := 36, piIds := piIds, poSigs := poSigs, flops := flops
  , drivers := c0Drv :: (faDrvs ++ qDrvs) }

private def counter8RawSeq : AigerSeq :=
  (fastCompileQSeqToAigSeq quartzCounter8).getD emptyAigerSeq

private def counter8GoldAig : AigerSeq where
  I := 3
  L := 8
  O := 8
  A := counter8RawSeq.A
  latchNext := counter8RawSeq.latchNext
  latchReset := (flattenQSeq quartzCounter8).latchReset
  outs := counter8RawSeq.outs
  ands := counter8RawSeq.ands

private def counter8LowTriple : Aig × Array UInt32 × Array UInt32 :=
  match fastLowerElabToAig counter8Elab with
  | .ok t => t
  | .error _ => ({ A := 0, nodes := #[] }, #[], #[])

private def counter8ImplAig : Aig := { A := 11, nodes := counter8LowTriple.1.nodes }
private def counter8ImplNext : Array UInt32 := counter8LowTriple.2.1
private def counter8ImplOuts : Array UInt32 := counter8LowTriple.2.2

private def counter8ParsedMatchesElab : Bool :=
  match parseModule counter8NetlistSrc >>= (lowerNetlist · genericCellLib) with
  | .ok lc =>
    let p := fastMergeMiterProb
      lc.aig (lc.outLits.toList ++ lc.nextLits.toList)
      counter8ImplAig (counter8ImplOuts.toList ++ counter8ImplNext.toList)
    lc.elabNet.piIds.size == 3 && lc.elabNet.flops.size == 8 && lc.elabNet.poSigs.size == 8 &&
      verifyCecFraig 64 p (autoStrashSteps p)
  | .error _ => false

#guard counter8ParsedMatchesElab

private theorem counter8_compile_seq :
    compileWordToAigSeq (flattenQSeq quartzCounter8) = some counter8GoldAig :=
  fastCompileQSeqToAigSeq_eq quartzCounter8
    (checkAigSeqEq_sound
      (rfl : checkAigSeqEq (fastCompileQSeqToAigSeq quartzCounter8) counter8GoldAig = true))

private theorem counter8_elab_wf : checkElabWf counter8Elab = true :=
  fastCheckElabWf_sound rfl

private theorem counter8_lower_ok :
    lowerElabToAig counter8Elab = .ok (counter8ImplAig, counter8ImplNext, counter8ImplOuts) :=
  fastLowerElabToAig_eq (by decide)
    (checkLowerEq_sound
      (rfl : checkLowerEq (fastLowerElabToAig counter8Elab)
        counter8ImplAig counter8ImplNext counter8ImplOuts = true))

private def counter8MiterProb : CecProb :=
  fastMergeMiterProb counter8GoldAig.toAig
    (counter8GoldAig.outs.toList ++ counter8GoldAig.latchNext.toList)
    counter8ImplAig (counter8ImplOuts.toList ++ counter8ImplNext.toList)

private def counter8Steps : List FraigStep := autoStrashSteps counter8MiterProb

private theorem counter8_fraig_ok :
    verifyCecFraig 64
      (mergeMiterProb counter8GoldAig.toAig
        (counter8GoldAig.outs.toList ++ counter8GoldAig.latchNext.toList)
        counter8ImplAig (counter8ImplOuts.toList ++ counter8ImplNext.toList))
      counter8Steps = true := by
  rw [(fastMergeMiterProb_eq _ _ _ _).symm]; rfl

private theorem counter8_in_sz : counter8Elab.piIds.size = counter8InTy.size := rfl
private theorem counter8_reg_sz : counter8Elab.flops.size = (QType.bits 8).size := rfl
private theorem counter8_out_sz : counter8Elab.poSigs.size = (QType.bits 8).size := rfl

set_option maxHeartbeats 800000 in
/-- End-to-end `<= std3` equivalence between `quartzCounter8 : QSeqModule` and the structural
gate-level cell & DFF netlist `counter8Elab`. -/
theorem quartzCounter8_traceEquiv_netlist :
    let circ := mkElabSeqCircuit counter8Elab counter8ImplAig counter8ImplNext counter8ImplOuts
    (∀ (st : BitVec 8) (inp : counter8InTy.interp),
      qtypeOfBits (.bits 8) (Bits.cast counter8_reg_sz (evalNetlistNext true counter8Elab
        (Bits.cast counter8_in_sz.symm (qtypeToBits counter8InTy inp))
        (Bits.cast counter8_reg_sz.symm (qtypeToBits (.bits 8) st)))) =
        (quartzCounter8.stepFn st inp).1 ∧
      qtypeOfBits (.bits 8) (Bits.cast counter8_out_sz (evalNetlistOut counter8Elab
        (Bits.cast counter8_in_sz.symm (qtypeToBits counter8InTy inp))
        (Bits.cast counter8_reg_sz.symm (qtypeToBits (.bits 8) st)))) =
        (quartzCounter8.stepFn st inp).2) ∧
    TraceEquiv ((flattenQSeq quartzCounter8).toSeqCircuit []) circ
      (counter8_in_sz.trans (sum_singleton counter8InTy.size).symm)
      (counter8_out_sz.trans (sum_singleton (QType.bits 8).size).symm)
      (fun sG sI =>
        Bits.cast (counter8_reg_sz.trans (sum_singleton (QType.bits 8).size).symm) sI = sG) ∧
    (∀ (s0 : BitVec 8) (inputs : Nat → counter8InTy.interp) (k : Nat),
      qtypeOfBits (.bits 8) (Bits.cast counter8_reg_sz (Cec.Seq.stateAt circ
        (Bits.cast counter8_reg_sz.symm (qtypeToBits (.bits 8) s0))
        (fun t => Bits.cast counter8_in_sz.symm (qtypeToBits counter8InTy (inputs t))) k)) =
        quartzCounter8.stateAt s0 inputs k ∧
      qtypeOfBits (.bits 8) (Bits.cast counter8_out_sz (Cec.Seq.runTrace circ
        (Bits.cast counter8_reg_sz.symm (qtypeToBits (.bits 8) s0))
        (fun t => Bits.cast counter8_in_sz.symm (qtypeToBits counter8InTy (inputs t))) k).2) =
        quartzCounter8.outAt s0 inputs k) :=
  quartzSeq_traceEquiv_netlist quartzCounter8 quartzCounter8_wf counter8_compile_seq
    counter8_elab_wf counter8_lower_ok counter8_in_sz counter8_reg_sz counter8_out_sz
    rfl rfl rfl 64 counter8Steps counter8_fraig_ok

private def counter8Raw19 : Aiger19 :=
  (fastCompileQSeqToAig19 quartzCounter8).getD (Aiger19.ofSeq counter8GoldAig)

private def counter8Aig19 : Aiger19 where
  base := counter8GoldAig
  bad := counter8Raw19.bad
  cons := #[]
  justice := #[]
  fair := #[]
  nFields := 6

private theorem counter8_compile_19 :
    compileWordToAig19 (flattenQSeq quartzCounter8) = some counter8Aig19 :=
  fastCompileQSeqToAig19_eq quartzCounter8
    (checkAig19Eq_sound
      (rfl : checkAig19Eq (fastCompileQSeqToAig19 quartzCounter8) counter8Aig19 = true))

def counter8Inv : IndInv where
  prop := 0
  clauses := [[1]]

private def counter8InvProb : CecProb :=
  (indInvProb counter8Aig19 counter8Inv).getD { orig := { A := 0, nodes := #[] }, outs := [] }

private def counter8InvSteps : List FraigStep := autoStrashSteps counter8InvProb

private theorem counter8_inv_prob_ok :
    indInvProb counter8Aig19 counter8Inv = some counter8InvProb :=
  checkOptCecProbEq_sound
    (rfl : checkOptCecProbEq (indInvProb counter8Aig19 counter8Inv) counter8InvProb = true)

/-- End-to-end `<= std3` unbounded safety of `quartzCounter8` via `Cec.IndInv`:
for every cycle `k`, reset-valid initial state `s0`, and input stream `inputs`,
`quartzCounter8.badAt s0 inputs k = false`. -/
theorem quartzCounter8_safe :
    (flattenQSeq quartzCounter8).Safe 0 ∧
    (∀ (k : Nat) (s0 : BitVec 8) (inputs : Nat → counter8InTy.interp),
      quartzCounter8.initState.matchesState s0 →
      quartzCounter8.badAt s0 inputs k = false) :=
  quartzSeq_safe_of_indInv quartzCounter8 quartzCounter8_wf rfl counter8_compile_19
    rfl rfl counter8_inv_prob_ok 64 counter8InvSteps rfl

/-! ## 2. Quartz 1-Element FIFO (`quartzFifo1` → Mixed-Reset `Cec.Netlist` + `IndInv` Safety) -/

/-- Packed layout: `0 = clk`, `1 = rst`, `2..9 = enq_d[0..7]`, `10 = deq_en`, `11 = enq_en`. -/
def fifo1InTy : QType :=
  .struct "Fifo1In"
    [("enq_en", .bool), ("deq_en", .bool), ("enq_d", .bits 8), ("rst", .bool), ("clk", .bool)]

/-- Packed layout: `0..7 = payload[0..7]`, `8 = valid`. -/
def fifo1StateTy : QType :=
  .struct "Fifo1State" [("valid", .bool), ("payload", .bits 8)]

/-- Packed layout: `0..7 = deq_d[0..7]`, `8 = empty`, `9 = full`. -/
def fifo1OutTy : QType :=
  .struct "Fifo1Out" [("full", .bool), ("empty", .bool), ("deq_d", .bits 8)]

private def f1PathEnqEn : QPath :=
  .struct "Fifo1In" [] "enq_en" .hole
    [("deq_en", .bool), ("enq_d", .bits 8), ("rst", .bool), ("clk", .bool)]
private def f1PathDeqEn : QPath :=
  .struct "Fifo1In" [("enq_en", .bool)] "deq_en" .hole
    [("enq_d", .bits 8), ("rst", .bool), ("clk", .bool)]
private def f1PathEnqD : QPath :=
  .struct "Fifo1In" [("enq_en", .bool), ("deq_en", .bool)] "enq_d" .hole
    [("rst", .bool), ("clk", .bool)]
private def f1PathRst : QPath :=
  .struct "Fifo1In" [("enq_en", .bool), ("deq_en", .bool), ("enq_d", .bits 8)] "rst" .hole
    [("clk", .bool)]

private def f1PathValid : QPath :=
  .struct "Fifo1State" [] "valid" .hole [("payload", .bits 8)]
private def f1PathPayload : QPath :=
  .struct "Fifo1State" [("valid", .bool)] "payload" .hole []

private def f1OutPathFull : QPath :=
  .struct "Fifo1Out" [] "full" .hole [("empty", .bool), ("deq_d", .bits 8)]
private def f1OutPathEmpty : QPath :=
  .struct "Fifo1Out" [("full", .bool)] "empty" .hole [("deq_d", .bits 8)]
private def f1OutPathDeqD : QPath :=
  .struct "Fifo1Out" [("full", .bool), ("empty", .bool)] "deq_d" .hole []

/-- Mixed reset tree: `valid := 0#1` (deterministic), `payload := undef` (unreset). -/
def fifo1ResetTree : QResetTree fifo1StateTy :=
  .struct "Fifo1State" (.cons (.det (t := .bool) 0#1) (.cons (.undef (.bits 8)) .nil))

def fifo1Step (var : QType → Type) (fn : QType → QType → Type) :
    QFns var fn (.pair fifo1StateTy fifo1InTy) (.pair fifo1StateTy fifo1OutTy) :=
  .letFn "full" "st" (fun st =>
    .ret (.get f1PathValid (.var st) .tt)) fun fullFn =>
  .letFn "empty" "st" (fun st =>
    .ret (.unop .isZero (.get f1PathValid (.var st) .tt))) fun emptyFn =>
  .letFn "enq" "p" (fun p =>
    .letE "st" (qfst (.var p)) fun st =>
    .letE "d" (qsnd (.var p)) fun d =>
    .bind "st1" (.upd f1PathValid .tt (.var st) .btrue) fun st1 =>
    .bind "st2" (.upd f1PathPayload .tt (.var st1) (.var d)) fun st2 =>
    .ret (.var st2)) fun enqFn =>
  .letFn "deq" "st" (fun st =>
    .letE "out_d" (.get f1PathPayload (.var st) .tt) fun outD =>
    .bind "st_new" (.upd f1PathValid .tt (.var st) .bfalse) fun stNew =>
    .ret (.binop .mkPair (.var stNew) (.var outD))) fun deqFn =>
  .retFn "fifo1_step" "si" fun si =>
    .letE "st" (qfst (.var si)) fun st =>
    .letE "inp" (qsnd (.var si)) fun inp =>
    .letE "enq_en" (.get f1PathEnqEn (.var inp) .tt) fun enqEn =>
    .letE "deq_en" (.get f1PathDeqEn (.var inp) .tt) fun deqEn =>
    .letE "enq_d" (.get f1PathEnqD (.var inp) .tt) fun enqD =>
    .letE "rst" (.get f1PathRst (.var inp) .tt) fun rst =>
    .letE "is_full" (.call fullFn (.var st)) fun isFull =>
    .letE "is_empty" (.call emptyFn (.var st)) fun isEmpty =>
    .letE "do_deq" (.binop .and (.var deqEn) (.var isFull)) fun doDeq =>
    .letE "do_enq" (.binop .and (.var enqEn) (.var isEmpty)) fun doEnq =>
    .letE "deq_res" (.call deqFn (.var st)) fun deqRes =>
    .letE "st_deq" (qfst (.var deqRes)) fun stDeq =>
    .letE "deq_d" (qsnd (.var deqRes)) fun deqD =>
    .letE "st_enq" (.call enqFn (.binop .mkPair (.var st) (.var enqD))) fun stEnq =>
    .bind "st_rst" (.upd f1PathValid .tt (.var st) .bfalse) fun stRst =>
    .letE "nxt_st" (.ite (.var rst) (.var stRst)
      (.ite (.var doDeq) (.var stDeq) (.ite (.var doEnq) (.var stEnq) (.var st)))) fun nxtSt =>
    .bind "o1" (.upd f1OutPathFull .tt (.const fifo1OutTy.default) (.var isFull)) fun o1 =>
    .bind "o2" (.upd f1OutPathEmpty .tt (.var o1) (.var isEmpty)) fun o2 =>
    .bind "o3" (.upd f1OutPathDeqD .tt (.var o2) (.var deqD)) fun o3 =>
    .ret (.binop .mkPair (.var nxtSt) (.var o3))

def fifo1BadFullAndEmpty (var : QType → Type) (fn : QType → QType → Type) :
    QFns var fn (.pair fifo1StateTy fifo1InTy) .bool :=
  .retFn "bad_full_and_empty" "si" fun si =>
    .letE "st" (qfst (.var si)) fun st =>
    .letE "v" (.get f1PathValid (.var st) .tt) fun v =>
    .ret (.binop .and (.var v) (.unop .isZero (.var v)))

def quartzFifo1 : QSeqModule fifo1InTy fifo1StateTy fifo1OutTy where
  name := "QuartzFifo1"
  initState := fifo1ResetTree
  step := fifo1Step
  bads := [fifo1BadFullAndEmpty]

theorem quartzFifo1_wf : quartzFifo1.Wf := by
  quartz_wf

/-- Structural gate-level netlist for `quartzFifo1`:
unreset `DFF_EN` for 8-bit `payload` + async-reset `DFF_ARST` for `valid`. -/
private def fifo1NetlistSrc : String := Id.run do
  let mut lines : Array String := #[
    "module quartz_fifo1 (",
    "  input clk,",
    "  input rst,",
    "  input [0:7] enq_d,",
    "  input deq_en,",
    "  input enq_en,",
    "  output [0:7] deq_d,",
    "  output empty,",
    "  output full",
    ");",
    "  wire valid, n_valid, n_rst, n_deq, do_enq, pay_we, keep_val, val_next;",
    "  wire [0:7] payload;",
    "  INV u_nval (.A(valid), .Y(n_valid));",
    "  INV u_nrst (.A(rst), .Y(n_rst));",
    "  INV u_ndeq (.A(deq_en), .Y(n_deq));",
    "  AND2 u_do_enq (.A(enq_en), .B(n_valid), .Y(do_enq));",
    "  AND2 u_pay_we (.A(n_rst), .B(do_enq), .Y(pay_we));",
    "  AND2 u_keep (.A(valid), .B(n_deq), .Y(keep_val));",
    "  OR2 u_vnxt (.A(keep_val), .B(do_enq), .Y(val_next));"
  ]
  for i in List.range 8 do
    lines := lines.push (
      s!"  DFF_EN u_pay_{i} (.CLK(clk), .EN(pay_we), " ++
      s!".D(enq_d[{i}]), .Q(payload[{i}]), .QN());")
    lines := lines.push s!"  BUF u_dout_{i} (.A(payload[{i}]), .Y(deq_d[{i}]));"
  lines := lines.push
    "  DFF_ARST u_val (.CLK(clk), .RST(rst), .D(val_next), .Q(valid), .QN());"
  lines := lines.push "  BUF u_emp (.A(n_valid), .Y(empty));"
  lines := lines.push "  BUF u_ful (.A(valid), .Y(full));"
  lines := lines.push "endmodule"
  return String.intercalate "\n" lines.toList

def fifo1Elab : ElabNetlist :=
  -- PIs: 0=clk, 1=rst, 2..9=enq_d[0..7], 10=deq_en, 11=enq_en
  let piIds : Array NetId := ((List.range 12).map id).toArray
  -- POs: 12..19=deq_d[0..7], 20=empty, 21=full
  let poSigs : Array NetSig := ((List.range 10).map fun i => .net (12 + i)).toArray
  -- Flop Q nets: 22..29=payload[0..7], 30=valid; internal nets: 31=pay_we, 32=val_next
  let payFlops : List ElabFlop := (List.range 8).map fun i =>
    { instName := "u_pay", laneIdx := i, qId := 22 + i, dSig := .net (2 + i)
    , enConds := [{ enSig := .net 31, enActive := true, teSig? := none }]
    , rst := {}
    , rootClock := .net 0, clkPol := .posedge }
  let valFlop : ElabFlop :=
    { instName := "u_val", laneIdx := 0, qId := 30, dSig := .net 32
    , enConds := []
    , rst := { kind := .async, sig? := some (.net 1), active := true, resetVal := false }
    , rootClock := .net 0, clkPol := .posedge }
  let payWeDrv : CombNetDriver :=
    { outId := 31
    , expr := .and (.not (.net 1)) (.and (.net 11) (.not (.net 30))) }
  let valNextDrv : CombNetDriver :=
    { outId := 32
    , expr := .or (.and (.net 30) (.not (.net 10))) (.and (.net 11) (.not (.net 30))) }
  let doutDrvs : List CombNetDriver := (List.range 8).map fun i =>
    { outId := 12 + i, expr := .net (22 + i) }
  let statusDrvs : List CombNetDriver :=
    [ { outId := 20, expr := .not (.net 30) }
    , { outId := 21, expr := .net 30 } ]
  { numNets := 33
  , piIds := piIds
  , poSigs := poSigs
  , flops := (payFlops ++ [valFlop]).toArray
  , drivers := payWeDrv :: valNextDrv :: (doutDrvs ++ statusDrvs) }

private def fifo1RawSeq : AigerSeq :=
  (fastCompileQSeqToAigSeq quartzFifo1).getD emptyAigerSeq

private def fifo1GoldAig : AigerSeq where
  I := 12
  L := 9
  O := 10
  A := fifo1RawSeq.A
  latchNext := fifo1RawSeq.latchNext
  latchReset := (flattenQSeq quartzFifo1).latchReset
  outs := fifo1RawSeq.outs
  ands := fifo1RawSeq.ands

private def fifo1LowTriple : Aig × Array UInt32 × Array UInt32 :=
  match fastLowerElabToAig fifo1Elab with
  | .ok t => t
  | .error _ => ({ A := 0, nodes := #[] }, #[], #[])

private def fifo1ImplAig : Aig := { A := 21, nodes := fifo1LowTriple.1.nodes }
private def fifo1ImplNext : Array UInt32 := fifo1LowTriple.2.1
private def fifo1ImplOuts : Array UInt32 := fifo1LowTriple.2.2

private def fifo1ParsedMatchesElab : Bool :=
  match parseModule fifo1NetlistSrc >>= (lowerNetlist · genericCellLib) with
  | .ok lc =>
    let p := fastMergeMiterProb
      lc.aig (lc.outLits.toList ++ lc.nextLits.toList)
      fifo1ImplAig (fifo1ImplOuts.toList ++ fifo1ImplNext.toList)
    lc.elabNet.piIds.size == 12 && lc.elabNet.flops.size == 9 && lc.elabNet.poSigs.size == 10 &&
      verifyCecFraig 64 p (autoStrashSteps p)
  | .error _ => false

#guard fifo1ParsedMatchesElab

private theorem fifo1_compile_seq :
    compileWordToAigSeq (flattenQSeq quartzFifo1) = some fifo1GoldAig :=
  fastCompileQSeqToAigSeq_eq quartzFifo1
    (checkAigSeqEq_sound
      (rfl : checkAigSeqEq (fastCompileQSeqToAigSeq quartzFifo1) fifo1GoldAig = true))

private theorem fifo1_elab_wf : checkElabWf fifo1Elab = true :=
  fastCheckElabWf_sound rfl

private theorem fifo1_lower_ok :
    lowerElabToAig fifo1Elab = .ok (fifo1ImplAig, fifo1ImplNext, fifo1ImplOuts) :=
  fastLowerElabToAig_eq (by decide)
    (checkLowerEq_sound
      (rfl : checkLowerEq (fastLowerElabToAig fifo1Elab)
        fifo1ImplAig fifo1ImplNext fifo1ImplOuts = true))

private def fifo1MiterProb : CecProb :=
  fastMergeMiterProb fifo1GoldAig.toAig
    (fifo1GoldAig.outs.toList ++ fifo1GoldAig.latchNext.toList)
    fifo1ImplAig (fifo1ImplOuts.toList ++ fifo1ImplNext.toList)

private def fifo1Steps : List FraigStep := [
  .strash 31 [
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0],
  .equivSat 52 52 [22, 23, 24, 25, 26, 50, 51, 52],
  .strash 3 [0, 0, 0],
  .equivSat 55 58 [22, 23, 27, 28, 29, 53, 54, 55],
  .strash 3 [0, 0, 0],
  .equivSat 58 64 [22, 23, 30, 31, 32, 56, 57, 58],
  .strash 3 [0, 0, 0],
  .equivSat 61 70 [22, 23, 33, 34, 35, 59, 60, 61],
  .strash 3 [0, 0, 0],
  .equivSat 64 76 [22, 23, 36, 37, 38, 62, 63, 64],
  .strash 3 [0, 0, 0],
  .equivSat 67 82 [22, 23, 39, 40, 41, 65, 66, 67],
  .strash 3 [0, 0, 0],
  .equivSat 70 88 [22, 23, 42, 43, 44, 68, 69, 70],
  .strash 3 [0, 0, 0],
  .equivSat 73 94 [22, 23, 45, 46, 47, 71, 72, 73],
  .strash 31 [
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 23, 0, 0,
    23, 0],
  .equivSat 104 149 [22, 23, 48, 49, 74, 101, 102],
  .strash 3 [0, 0, 0],
  .equivSat 107 154 [23, 24, 25, 26, 75, 76, 77, 100, 103, 104, 105],
  .strash 3 [0, 0, 0],
  .equivSat 110 160 [23, 27, 28, 29, 78, 79, 80, 100, 106, 107, 108],
  .strash 3 [0, 0, 0],
  .equivSat 113 166 [23, 30, 31, 32, 81, 82, 83, 100, 109, 110, 111],
  .strash 3 [0, 0, 0],
  .equivSat 116 172 [23, 33, 34, 35, 84, 85, 86, 100, 112, 113, 114],
  .strash 3 [0, 0, 0],
  .equivSat 119 178 [23, 36, 37, 38, 87, 88, 89, 100, 115, 116, 117],
  .strash 3 [0, 0, 0],
  .equivSat 122 184 [23, 39, 40, 41, 90, 91, 92, 100, 118, 119, 120],
  .strash 3 [0, 0, 0],
  .equivSat 125 190 [23, 42, 43, 44, 93, 94, 95, 100, 121, 122, 123],
  .strash 3 [0, 0, 0],
  .equivSat 128 196 [23, 45, 46, 47, 96, 97, 98, 100, 124, 125, 126],
  .strash 1 [99],
  .outputSat []
]

private theorem fifo1_fraig_ok :
    verifyCecFraig 32
      (mergeMiterProb fifo1GoldAig.toAig
        (fifo1GoldAig.outs.toList ++ fifo1GoldAig.latchNext.toList)
        fifo1ImplAig (fifo1ImplOuts.toList ++ fifo1ImplNext.toList))
      fifo1Steps = true := by
  rw [(fastMergeMiterProb_eq _ _ _ _).symm]; rfl

private theorem fifo1_in_sz : fifo1Elab.piIds.size = fifo1InTy.size := rfl
private theorem fifo1_reg_sz : fifo1Elab.flops.size = fifo1StateTy.size := rfl
private theorem fifo1_out_sz : fifo1Elab.poSigs.size = fifo1OutTy.size := rfl

set_option maxHeartbeats 800000 in
/-- End-to-end `<= std3` equivalence between `quartzFifo1 : QSeqModule` (with modular `letFn`
methods and mixed reset) and the structural `DFF_EN` + `DFF_ARST` netlist `fifo1Elab`. -/
theorem quartzFifo1_traceEquiv_netlist :
    let circ := mkElabSeqCircuit fifo1Elab fifo1ImplAig fifo1ImplNext fifo1ImplOuts
    (∀ (st : fifo1StateTy.interp) (inp : fifo1InTy.interp),
      qtypeOfBits fifo1StateTy (Bits.cast fifo1_reg_sz (evalNetlistNext true fifo1Elab
        (Bits.cast fifo1_in_sz.symm (qtypeToBits fifo1InTy inp))
        (Bits.cast fifo1_reg_sz.symm (qtypeToBits fifo1StateTy st)))) =
        (quartzFifo1.stepFn st inp).1 ∧
      qtypeOfBits fifo1OutTy (Bits.cast fifo1_out_sz (evalNetlistOut fifo1Elab
        (Bits.cast fifo1_in_sz.symm (qtypeToBits fifo1InTy inp))
        (Bits.cast fifo1_reg_sz.symm (qtypeToBits fifo1StateTy st)))) =
        (quartzFifo1.stepFn st inp).2) ∧
    TraceEquiv ((flattenQSeq quartzFifo1).toSeqCircuit []) circ
      (fifo1_in_sz.trans (sum_singleton fifo1InTy.size).symm)
      (fifo1_out_sz.trans (sum_singleton fifo1OutTy.size).symm)
      (fun sG sI => Bits.cast (fifo1_reg_sz.trans (sum_singleton fifo1StateTy.size).symm) sI = sG) ∧
    (∀ (s0 : fifo1StateTy.interp) (inputs : Nat → fifo1InTy.interp) (k : Nat),
      qtypeOfBits fifo1StateTy (Bits.cast fifo1_reg_sz (Cec.Seq.stateAt circ
        (Bits.cast fifo1_reg_sz.symm (qtypeToBits fifo1StateTy s0))
        (fun t => Bits.cast fifo1_in_sz.symm (qtypeToBits fifo1InTy (inputs t))) k)) =
        quartzFifo1.stateAt s0 inputs k ∧
      qtypeOfBits fifo1OutTy (Bits.cast fifo1_out_sz (Cec.Seq.runTrace circ
        (Bits.cast fifo1_reg_sz.symm (qtypeToBits fifo1StateTy s0))
        (fun t => Bits.cast fifo1_in_sz.symm (qtypeToBits fifo1InTy (inputs t))) k).2) =
        quartzFifo1.outAt s0 inputs k) :=
  quartzSeq_traceEquiv_netlist quartzFifo1 quartzFifo1_wf fifo1_compile_seq
    fifo1_elab_wf fifo1_lower_ok fifo1_in_sz fifo1_reg_sz fifo1_out_sz
    rfl rfl rfl 32 fifo1Steps fifo1_fraig_ok

private def fifo1Raw19 : Aiger19 :=
  (fastCompileQSeqToAig19 quartzFifo1).getD (Aiger19.ofSeq fifo1GoldAig)

private def fifo1Aig19 : Aiger19 where
  base := fifo1GoldAig
  bad := fifo1Raw19.bad
  cons := #[]
  justice := #[]
  fair := #[]
  nFields := 6

private theorem fifo1_compile_19 :
    compileWordToAig19 (flattenQSeq quartzFifo1) = some fifo1Aig19 :=
  fastCompileQSeqToAig19_eq quartzFifo1
    (checkAig19Eq_sound
      (rfl : checkAig19Eq (fastCompileQSeqToAig19 quartzFifo1) fifo1Aig19 = true))

def fifo1Inv : IndInv where
  prop := 0
  clauses := []

private def fifo1InvProb : CecProb :=
  (indInvProb fifo1Aig19 fifo1Inv).getD { orig := { A := 0, nodes := #[] }, outs := [] }

private def fifo1InvSteps : List FraigStep := autoStrashSteps fifo1InvProb

private theorem fifo1_inv_prob_ok :
    indInvProb fifo1Aig19 fifo1Inv = some fifo1InvProb :=
  checkOptCecProbEq_sound
    (rfl : checkOptCecProbEq (indInvProb fifo1Aig19 fifo1Inv) fifo1InvProb = true)

/-- End-to-end `<= std3` unbounded safety of `quartzFifo1` across all mixed-reset initial states
(`valid = 0#1`, arbitrary 8-bit `payload`). -/
theorem quartzFifo1_safe :
    (flattenQSeq quartzFifo1).Safe 0 ∧
    (∀ (k : Nat) (s0 : fifo1StateTy.interp) (inputs : Nat → fifo1InTy.interp),
      quartzFifo1.initState.matchesState s0 →
      quartzFifo1.badAt s0 inputs k = false) :=
  quartzSeq_safe_of_indInv quartzFifo1 quartzFifo1_wf rfl fifo1_compile_19
    rfl rfl fifo1_inv_prob_ok 64 fifo1InvSteps rfl

/-! ## 3. Quartz 7-Op 8-Bit ALU (`quartzAlu8` → Shared-Subtractor + De Morgan `Cec.Netlist`) -/

/-- Packed layout: `0..7 = a[0..7]`, `8..15 = b[0..7]`, `16..18 = op[0..2]`. -/
def alu8InTy : QType :=
  .struct "Alu8In" [("op", .bits 3), ("b", .bits 8), ("a", .bits 8)]

private def aluPathOp : QPath :=
  .struct "Alu8In" [] "op" .hole [("b", .bits 8), ("a", .bits 8)]
private def aluPathB : QPath :=
  .struct "Alu8In" [("op", .bits 3)] "b" .hole [("a", .bits 8)]
private def aluPathA : QPath :=
  .struct "Alu8In" [("op", .bits 3), ("b", .bits 8)] "a" .hole []

/-- 7-operation 8-bit Quartz ALU (`0=ADD, 1=SUB, 2=SLT, 3=SLTU, 4=XOR, 5=OR, 6=AND, 7=0`). -/
def quartzAlu8 (var : QType → Type) (fn : QType → QType → Type) :
    QFns var fn alu8InTy (.bits 8) :=
  .retFn "alu8" "inp" fun inp =>
    .letE "op" (.get aluPathOp (.var inp) .tt) fun op =>
    .letE "b" (.get aluPathB (.var inp) .tt) fun b =>
    .letE "a" (.get aluPathA (.var inp) .tt) fun a =>
    .letE "op0" (.unop (.slice 0 1) (.var op)) fun op0 =>
    .letE "op1" (.unop (.slice 1 1) (.var op)) fun op1 =>
    .letE "op2" (.unop (.slice 2 1) (.var op)) fun op2 =>
    .letE "lo0" (.ite (.var op0) (.binop .sub (.var a) (.var b))
      (.binop .add (.var a) (.var b))) fun lo0 =>
    .letE "lo1" (.unop (.resize false) (.ite (.var op0)
      (.binop (.compare false .lt) (.var a) (.var b))
      (.binop (.compare true .lt) (.var a) (.var b)))) fun lo1 =>
    .letE "lo" (.ite (.var op1) (.var lo1) (.var lo0)) fun lo =>
    .letE "hi0" (.ite (.var op0) (.binop .or (.var a) (.var b))
      (.binop .xor (.var a) (.var b))) fun hi0 =>
    .letE "hi1" (.ite (.var op0) (.const (t := .bits 8) 0#8)
      (.binop .and (.var a) (.var b))) fun hi1 =>
    .letE "hi" (.ite (.var op1) (.var hi1) (.var hi0)) fun hi =>
    .ret (.ite (.var op2) (.var hi) (.var lo))

theorem quartzAlu8_wf : QFns.Wf quartzAlu8 := by
  quartz_wf

/-- Structural gate-level cell netlist for `quartzAlu8`:
- 8-bit `FA` adder (`c[0] = 0`)
- **Shared** 8-bit 2's-complement `INV`+`FA` subtractor (`sc[0] = 1`) reused across `SUB`,
  `SLTU` (`!sc[8]`), and overflow-mux `SLT` (`(a[7] ^ b[7]) ? a[7] : dif[7]`)
- De Morgan logic cells (`XNOR2+INV`, `NOR2+INV`, `NAND2+INV`) + 3-level `MUX2` tree. -/
private def alu8NetlistSrc : String := Id.run do
  let mut lines : Array String := #[
    "module quartz_alu8 (",
    "  input [0:7] a,",
    "  input [0:7] b,",
    "  input [0:2] op,",
    "  output [0:7] y",
    ");",
    "  wire zero_b, sltu_b, ovf, slts_b;",
    "  wire [0:8] ac, sc;",
    "  wire [0:7] nb, sum, dif, xnr, xw, nr, ow, nd, aw, m00, m01, m02, m03, m10, m11;",
    "  TIE0 u_z (.Y(zero_b));",
    "  TIE0 u_ac0 (.Y(ac[0]));",
    "  TIE1 u_sc0 (.Y(sc[0]));"
  ]
  for i in List.range 8 do
    lines := lines.push s!"  INV u_nb_{i} (.A(b[{i}]), .Y(nb[{i}]));"
    lines := lines.push
      s!"  FA u_add_{i} (.A(a[{i}]), .B(b[{i}]), .CI(ac[{i}]), .SUM(sum[{i}]), .CO(ac[{i+1}]));"
    lines := lines.push
      s!"  FA u_sub_{i} (.A(a[{i}]), .B(nb[{i}]), .CI(sc[{i}]), .SUM(dif[{i}]), .CO(sc[{i+1}]));"
    lines := lines.push s!"  XNOR2 u_xn_{i} (.A(a[{i}]), .B(b[{i}]), .Y(xnr[{i}]));"
    lines := lines.push s!"  INV u_xi_{i} (.A(xnr[{i}]), .Y(xw[{i}]));"
    lines := lines.push s!"  NOR2 u_nr_{i} (.A(a[{i}]), .B(b[{i}]), .Y(nr[{i}]));"
    lines := lines.push s!"  INV u_oi_{i} (.A(nr[{i}]), .Y(ow[{i}]));"
    lines := lines.push s!"  NAND2 u_nd_{i} (.A(a[{i}]), .B(b[{i}]), .Y(nd[{i}]));"
    lines := lines.push s!"  INV u_ai_{i} (.A(nd[{i}]), .Y(aw[{i}]));"
  lines := lines.push "  INV u_sltu (.A(sc[8]), .Y(sltu_b));"
  lines := lines.push "  XOR2 u_ovf (.A(a[7]), .B(b[7]), .Y(ovf));"
  lines := lines.push "  MUX2 u_slts (.A(dif[7]), .B(a[7]), .S(ovf), .Y(slts_b));"
  for i in List.range 8 do
    let sltPin := if i == 0 then "slts_b" else "zero_b"
    let sltuPin := if i == 0 then "sltu_b" else "zero_b"
    lines := lines.push
      s!"  MUX2 u_m00_{i} (.A(sum[{i}]), .B(dif[{i}]), .S(op[0]), .Y(m00[{i}]));"
    lines := lines.push
      s!"  MUX2 u_m01_{i} (.A({sltPin}), .B({sltuPin}), .S(op[0]), .Y(m01[{i}]));"
    lines := lines.push
      s!"  MUX2 u_m02_{i} (.A(xw[{i}]), .B(ow[{i}]), .S(op[0]), .Y(m02[{i}]));"
    lines := lines.push
      s!"  MUX2 u_m03_{i} (.A(aw[{i}]), .B(zero_b), .S(op[0]), .Y(m03[{i}]));"
    lines := lines.push
      s!"  MUX2 u_m10_{i} (.A(m00[{i}]), .B(m01[{i}]), .S(op[1]), .Y(m10[{i}]));"
    lines := lines.push
      s!"  MUX2 u_m11_{i} (.A(m02[{i}]), .B(m03[{i}]), .S(op[1]), .Y(m11[{i}]));"
    lines := lines.push
      s!"  MUX2 u_m2_{i} (.A(m10[{i}]), .B(m11[{i}]), .S(op[2]), .Y(y[{i}]));"
  lines := lines.push "endmodule"
  return String.intercalate "\n" lines.toList

def alu8Elab : ElabNetlist :=
  -- PIs: 0..7=a[0..7], 8..15=b[0..7], 16..18=op[0..2]; POs: 19..26=y[0..7]
  -- ac: 27..35, sc: 36..44, sum: 45..52, dif: 53..60, sltu_b: 61, slts_b: 62
  let piIds : Array NetId := ((List.range 19).map id).toArray
  let poSigs : Array NetSig := ((List.range 8).map fun i => .net (19 + i)).toArray
  let tieDrvs : List CombNetDriver :=
    [ { outId := 27, expr := .const false }
    , { outId := 36, expr := .const true } ]
  let arithDrvs : List CombNetDriver := (List.range 8).flatMap fun i =>
    let a := CombNetExpr.net i
    let b := CombNetExpr.net (8 + i)
    let nb := CombNetExpr.not b
    let aci := CombNetExpr.net (27 + i)
    let sci := CombNetExpr.net (36 + i)
    [ { outId := 45 + i, expr := .xor (.xor a b) aci }
    , { outId := 27 + i + 1, expr := .or (.and a b) (.and aci (.xor a b)) }
    , { outId := 53 + i, expr := .xor (.xor a nb) sci }
    , { outId := 36 + i + 1, expr := .or (.and a nb) (.and sci (.xor a nb)) } ]
  let cmpDrvs : List CombNetDriver :=
    [ { outId := 61, expr := .not (.net 44) }
    , { outId := 62, expr := .ite (.xor (.net 7) (.net 15)) (.net 7) (.net 60) } ]
  let muxDrvs : List CombNetDriver := (List.range 8).map fun i =>
    let a := CombNetExpr.net i
    let b := CombNetExpr.net (8 + i)
    let op0 := CombNetExpr.net 16
    let op1 := CombNetExpr.net 17
    let op2 := CombNetExpr.net 18
    let xw := CombNetExpr.not (.not (.xor a b))
    let ow := CombNetExpr.not (.not (.or a b))
    let aw := CombNetExpr.not (.not (.and a b))
    let sltBit := if i == 0 then CombNetExpr.net 62 else .const false
    let sltuBit := if i == 0 then CombNetExpr.net 61 else .const false
    let m00 := CombNetExpr.ite op0 (.net (53 + i)) (.net (45 + i))
    let m01 := CombNetExpr.ite op0 sltuBit sltBit
    let m02 := CombNetExpr.ite op0 ow xw
    let m03 := CombNetExpr.ite op0 (.const false) aw
    let m10 := CombNetExpr.ite op1 m01 m00
    let m11 := CombNetExpr.ite op1 m03 m02
    { outId := 19 + i, expr := .ite op2 m11 m10 }
  { numNets := 63
  , piIds := piIds
  , poSigs := poSigs
  , flops := #[]
  , drivers := tieDrvs ++ arithDrvs ++ cmpDrvs ++ muxDrvs }

private def alu8RawSeq : AigerSeq :=
  (fastCompileQFnsToAigSeq quartzAlu8).getD emptyAigerSeq

private def alu8GoldAig : AigerSeq where
  I := 19
  L := 0
  O := 8
  A := alu8RawSeq.A
  latchNext := #[]
  latchReset := #[]
  outs := alu8RawSeq.outs
  ands := alu8RawSeq.ands

private def alu8LowTriple : Aig × Array UInt32 × Array UInt32 :=
  match fastLowerElabToAig alu8Elab with
  | .ok t => t
  | .error _ => ({ A := 0, nodes := #[] }, #[], #[])

private def alu8ImplAig : Aig := { A := 19, nodes := alu8LowTriple.1.nodes }
private def alu8ImplNext : Array UInt32 := alu8LowTriple.2.1
private def alu8ImplOuts : Array UInt32 := alu8LowTriple.2.2

private def alu8ParsedMatchesElab : Bool :=
  match parseModule alu8NetlistSrc >>= (lowerNetlist · genericCellLib) with
  | .ok lc =>
    let p := fastMergeMiterProb lc.aig lc.outLits.toList alu8ImplAig alu8ImplOuts.toList
    lc.elabNet.piIds.size == 19 && lc.elabNet.flops.size == 0 && lc.elabNet.poSigs.size == 8 &&
      verifyCecFraig 256 p (autoFraigSteps p)
  | .error _ => false

#guard alu8ParsedMatchesElab

private theorem alu8_compile_seq :
    compileWordToAigSeq (flattenQFns quartzAlu8) = some alu8GoldAig :=
  fastCompileQFnsToAigSeq_eq quartzAlu8
    (checkAigSeqEq_sound
      (rfl : checkAigSeqEq (fastCompileQFnsToAigSeq quartzAlu8) alu8GoldAig = true))

private theorem alu8_elab_wf : checkElabWf alu8Elab = true :=
  fastCheckElabWf_sound rfl

private theorem alu8_lower_ok :
    lowerElabToAig alu8Elab = .ok (alu8ImplAig, alu8ImplNext, alu8ImplOuts) :=
  fastLowerElabToAig_eq (by decide)
    (checkLowerEq_sound
      (rfl : checkLowerEq (fastLowerElabToAig alu8Elab)
        alu8ImplAig alu8ImplNext alu8ImplOuts = true))

private def alu8MiterProb : CecProb :=
  fastMergeMiterProb alu8GoldAig.toAig alu8GoldAig.outs.toList alu8ImplAig alu8ImplOuts.toList

private def alu8Steps : List FraigStep := [
  .strash 5 [0, 0, 0, 20, 0],
  .equivSat 24 42 [20, 21, 22, 23],
  .strash 66 [
    0, 0, 0, 0, 0, 0, 24, 27, 0, 0, 0, 0, 0, 0, 0, 31, 34, 0, 0, 0, 0, 0, 0, 0, 38, 41, 0,
    0, 0, 0, 0, 0, 0, 45, 48, 0, 0, 0, 0, 0, 0, 0, 52, 55, 0, 0, 0, 0, 0, 0, 0, 59, 62, 0,
    0, 0, 0, 0, 0, 0, 66, 69, 0, 0, 0, 0],
  .equivSat 90 45 [20, 21, 22, 73, 74, 75],
  .strash 4 [73, 0, 0, 0],
  .equivSat 94 53 [24, 25, 26, 76, 77, 78],
  .strash 9 [0, 0, 0, 76, 79, 0, 0, 0, 0],
  .equivSat 103 67 [31, 32, 33, 83, 84, 85],
  .strash 9 [0, 0, 0, 83, 86, 0, 0, 0, 0],
  .equivSat 112 81 [38, 39, 40, 90, 91, 92],
  .strash 9 [0, 0, 0, 90, 93, 0, 0, 0, 0],
  .equivSat 121 95 [45, 46, 47, 97, 98, 99],
  .strash 9 [0, 0, 0, 97, 100, 0, 0, 0, 0],
  .equivSat 130 109 [52, 53, 54, 104, 105, 106],
  .strash 9 [0, 0, 0, 104, 107, 0, 0, 0, 0],
  .equivSat 139 123 [59, 60, 61, 111, 112, 113],
  .strash 9 [0, 0, 0, 111, 114, 0, 0, 0, 0],
  .equivSat 148 137 [66, 67, 68, 118, 119, 120],
  .strash 9 [0, 0, 0, 118, 121, 0, 0, 0, 0],
  .equivSat 157 44 [125, 126, 127],
  .strash 30 [
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 20, 21, 22, 20, 23, 24,
    25, 26, 0],
  .equivSat 187 54 [20, 21, 22, 23, 27, 149],
  .strash 1 [0],
  .equivSat 188 56 [20, 21, 22, 23, 28, 150],
  .strash 4 [29, 24, 149, 0],
  .equivSat 192 60 [20, 21, 22, 23, 27, 30, 149, 151],
  .strash 65 [
    31, 32, 33, 34, 35, 36, 31, 34, 37, 38, 39, 40, 41, 42, 43, 38, 41, 44, 45, 46, 47, 48,
    49, 50, 45, 48, 51, 52, 53, 54, 55, 56, 57, 52, 55, 58, 59, 60, 61, 62, 63, 64, 59, 62,
    65, 66, 67, 68, 69, 70, 71, 66, 69, 72, 20, 21, 22, 20, 23, 24, 25, 26, 149, 150, 0],
  .equivSat 257 58 [20, 21, 22, 23, 27, 28, 29, 149, 150, 152],
  .strash 7 [24, 149, 151, 31, 32, 33, 0],
  .equivSat 264 68 [20, 21, 22, 23, 27, 30, 34, 149, 151, 153],
  .strash 1 [0],
  .equivSat 265 70 [20, 21, 22, 23, 27, 30, 35, 149, 151, 154],
  .strash 4 [36, 31, 153, 0],
  .equivSat 269 74 [20, 21, 22, 23, 27, 30, 34, 37, 149, 151, 153, 155],
  .strash 92 [
    38, 39, 40, 41, 42, 43, 38, 41, 44, 45, 46, 47, 48, 49, 50, 45, 48, 51, 52, 53, 54, 55,
    56, 57, 52, 55, 58, 59, 60, 61, 62, 63, 64, 59, 62, 65, 67, 66, 68, 69, 70, 71, 67, 69,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 74, 77, 84, 91, 98, 105, 112, 119, 73, 74, 75,
    76, 77, 78, 83, 84, 85, 90, 91, 92, 97, 98, 99, 104, 105, 106, 111, 112, 113, 118, 119,
    120, 0, 0],
  .equivSat 361 252 [20, 21, 22, 73, 74, 75, 126, 171],
  .strash 105 [
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 73, 76, 83, 90, 97,
    104, 111, 118, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 73, 74, 75, 73, 73, 74, 75, 20, 21, 22, 20, 20, 21, 22, 23, 76, 77, 78, 0],
  .equivSat 466 158 [24, 25, 26, 76, 77, 78, 79, 250],
  .strash 1 [0],
  .equivSat 467 160 [24, 25, 26, 76, 77, 78, 80, 251],
  .strash 7 [81, 76, 76, 77, 78, 250, 0],
  .equivSat 474 164 [24, 25, 26, 76, 77, 78, 79, 82, 250, 252],
  .strash 16 [24, 25, 26, 149, 150, 152, 24, 24, 25, 26, 149, 151, 83, 84, 85, 0],
  .equivSat 490 172 [31, 32, 33, 83, 84, 85, 86, 253],
  .strash 1 [0],
  .equivSat 491 174 [31, 32, 33, 83, 84, 85, 87, 254],
  .strash 7 [88, 83, 83, 84, 85, 253, 0],
  .equivSat 498 178 [31, 32, 33, 83, 84, 85, 86, 89, 253, 255],
  .strash 6 [31, 32, 33, 153, 154, 0],
  .equivSat 504 72 [20, 21, 22, 23, 27, 30, 34, 35, 36, 149, 151, 153, 154, 256],
  .strash 10 [31, 31, 32, 33, 153, 155, 90, 91, 92, 0],
  .equivSat 514 186 [38, 39, 40, 90, 91, 92, 93, 257],
  .strash 1 [0],
  .equivSat 515 188 [38, 39, 40, 90, 91, 92, 94, 258],
  .strash 7 [95, 90, 90, 91, 92, 257, 0],
  .equivSat 522 192 [38, 39, 40, 90, 91, 92, 93, 96, 257, 259],
  .strash 4 [38, 39, 40, 0],
  .equivSat 526 82 [20, 21, 22, 23, 27, 30, 34, 37, 41, 149, 151, 153, 155, 260],
  .strash 1 [0],
  .equivSat 527 84 [20, 21, 22, 23, 27, 30, 34, 37, 42, 149, 151, 153, 155, 261],
  .strash 7 [43, 38, 38, 39, 40, 260, 0],
  .equivSat 534 88 [20, 21, 22, 23, 27, 30, 34, 37, 41, 44, 149, 151, 153, 155, 260, 262],
  .strash 4 [97, 98, 99, 0],
  .equivSat 538 200 [45, 46, 47, 97, 98, 99, 100, 263],
  .strash 1 [0],
  .equivSat 539 202 [45, 46, 47, 97, 98, 99, 101, 264],
  .strash 7 [102, 97, 97, 98, 99, 263, 0],
  .equivSat 546 206 [45, 46, 47, 97, 98, 99, 100, 103, 263, 265],
  .strash 16 [45, 46, 47, 48, 49, 50, 45, 45, 46, 47, 48, 51, 104, 105, 106, 0],
  .equivSat 562 214 [52, 53, 54, 104, 105, 106, 107, 266],
  .strash 1 [0],
  .equivSat 563 216 [52, 53, 54, 104, 105, 106, 108, 267],
  .strash 7 [109, 104, 104, 105, 106, 266, 0],
  .equivSat 570 220 [52, 53, 54, 104, 105, 106, 107, 110, 266, 268],
  .strash 16 [52, 53, 54, 55, 56, 57, 52, 52, 53, 54, 55, 58, 111, 112, 113, 0],
  .equivSat 586 228 [59, 60, 61, 111, 112, 113, 114, 269],
  .strash 1 [0],
  .equivSat 587 230 [59, 60, 61, 111, 112, 113, 115, 270],
  .strash 7 [116, 111, 111, 112, 113, 269, 0],
  .equivSat 594 234 [59, 60, 61, 111, 112, 113, 114, 117, 269, 271],
  .strash 16 [59, 60, 61, 62, 63, 64, 59, 59, 60, 61, 62, 65, 118, 119, 120, 0],
  .equivSat 610 242 [66, 67, 68, 118, 119, 120, 121, 272],
  .strash 1 [0],
  .equivSat 611 244 [66, 67, 68, 118, 119, 120, 122, 273],
  .strash 7 [123, 118, 118, 119, 120, 272, 0],
  .equivSat 618 248 [66, 67, 68, 118, 119, 120, 121, 124, 272, 274],
  .strash 16 [66, 67, 68, 69, 70, 71, 66, 66, 67, 68, 69, 72, 118, 119, 120, 0],
  .equivSat 634 132 [66, 118, 119, 120, 275],
  .strash 2 [0, 0],
  .equivSat 636 313 [66, 67, 68, 69, 70, 71, 118, 119, 120, 156, 276, 277],
  .strash 9 [73, 194, 74, 73, 74, 75, 170, 171, 0],
  .equivSat 645 344 [20, 21, 22, 73, 74, 75, 126, 171, 172, 278],
  .strash 9 [202, 203, 204, 157, 158, 159, 125, 171, 0],
  .equivSat 654 44 [20, 21, 22, 73, 74, 75, 125, 171, 279],
  .strash 19 [
    160, 161, 162, 226, 227, 228, 76, 195, 77, 76, 77, 78, 173, 174, 175, 205, 206, 207, 0],
  .equivSat 673 256 [20, 21, 22, 23, 27, 28, 29, 128, 149, 150, 152, 280],
  .strash 120 [
    129, 130, 163, 229, 230, 231, 83, 196, 84, 83, 84, 85, 176, 177, 178, 208, 209, 210,
    131, 132, 133, 164, 232, 233, 234, 90, 197, 91, 90, 91, 92, 179, 180, 181, 211, 212,
    213, 134, 135, 136, 165, 235, 236, 237, 97, 198, 98, 97, 98, 99, 182, 183, 184, 214,
    215, 216, 137, 138, 139, 166, 238, 239, 240, 104, 199, 105, 104, 105, 106, 185, 186,
    187, 217, 218, 219, 140, 141, 142, 167, 241, 242, 243, 111, 200, 112, 111, 112, 113,
    188, 189, 190, 220, 221, 222, 143, 144, 145, 168, 244, 245, 246, 118, 201, 119, 118,
    119, 120, 191, 192, 193, 223, 224, 225, 146, 147, 148, 169, 247, 248, 249],
  .outputSat []
]

set_option maxHeartbeats 1600000 in
private theorem alu8_fraig_ok :
    verifyCecFraig 32
      (mergeMiterProb alu8GoldAig.toAig alu8GoldAig.outs.toList alu8ImplAig alu8ImplOuts.toList)
      alu8Steps = true := by
  rw [(fastMergeMiterProb_eq _ _ _ _).symm]; rfl

private theorem alu8_in_sz : alu8Elab.piIds.size = alu8InTy.size := rfl
private theorem alu8_reg_sz : alu8Elab.flops.size = 0 := rfl
private theorem alu8_out_sz : alu8Elab.poSigs.size = (QType.bits 8).size := rfl

set_option maxHeartbeats 800000 in
/-- End-to-end `<= std3` combinational equivalence between `quartzAlu8 : QFns` and the structural
shared-subtractor + De Morgan gate-level standard-cell netlist `alu8Elab`. -/
theorem quartzAlu8_eq_netlist (x : alu8InTy.interp) (st : Bits alu8Elab.flops.size) :
    qtypeOfBits (.bits 8) (Bits.cast alu8_out_sz
      (evalNetlistOut alu8Elab (Bits.cast alu8_in_sz.symm (qtypeToBits alu8InTy x)) st)) =
      (quartzAlu8 QType.interp QType.interpFn).interp x :=
  quartzComb_eq_netlist quartzAlu8 quartzAlu8_wf alu8_compile_seq alu8_elab_wf alu8_lower_ok
    alu8_in_sz alu8_reg_sz alu8_out_sz rfl 32 alu8Steps alu8_fraig_ok x st

/-- Direct closed `BitVec 8` arithmetic & signed/unsigned comparison specification of the
gate-level ALU netlist `alu8Elab` (`<= std3`). -/
theorem quartzAlu8_netlist_spec (op : BitVec 3) (a b : BitVec 8)
    (st : Bits alu8Elab.flops.size) :
    qtypeOfBits (.bits 8) (Bits.cast alu8_out_sz
      (evalNetlistOut alu8Elab
        (Bits.cast alu8_in_sz.symm (qtypeToBits alu8InTy (op, (b, (a, ()))))) st)) =
      if op == 0#3 then a + b
      else if op == 1#3 then a - b
      else if op == 2#3 then (BitVec.ofBool (a.slt b)).setWidth 8
      else if op == 3#3 then (BitVec.ofBool (a.ult b)).setWidth 8
      else if op == 4#3 then a ^^^ b
      else if op == 5#3 then a ||| b
      else if op == 6#3 then a &&& b
      else 0#8 := by
  rw [quartzAlu8_eq_netlist (x := (op, (b, (a, ())))) st]
  have hop : op = 0#3 ∨ op = 1#3 ∨ op = 2#3 ∨ op = 3#3 ∨
      op = 4#3 ∨ op = 5#3 ∨ op = 6#3 ∨ op = 7#3 := by
    have hlt : op.toNat < 8 := op.isLt
    have hmk : ∀ n (hn : n < 8), op.toNat = n → op = BitVec.ofNat 3 n := by
      intro n hn heq; apply BitVec.eq_of_toNat_eq
      rw [heq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h7 | h7
    · rcases Nat.lt_succ_iff_lt_or_eq.mp h7 with h6 | h6
      · rcases Nat.lt_succ_iff_lt_or_eq.mp h6 with h5 | h5
        · rcases Nat.lt_succ_iff_lt_or_eq.mp h5 with h4 | h4
          · rcases Nat.lt_succ_iff_lt_or_eq.mp h4 with h3 | h3
            · rcases Nat.lt_succ_iff_lt_or_eq.mp h3 with h2 | h2
              · rcases Nat.lt_succ_iff_lt_or_eq.mp h2 with h1 | h1
                · exact Or.inl (hmk 0 (by decide) (by omega))
                · exact Or.inr (Or.inl (hmk 1 (by decide) h1))
              · exact Or.inr (Or.inr (Or.inl (hmk 2 (by decide) h2)))
            · exact Or.inr (Or.inr (Or.inr (Or.inl (hmk 3 (by decide) h3))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hmk 4 (by decide) h4)))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hmk 5 (by decide) h5))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hmk 6 (by decide) h6)))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (hmk 7 (by decide) h7)))))))
  rcases hop with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [quartzAlu8, QFns.interp, QEExpr.interp, QExpr.interp, QPath.get,
      QType.structGetAt, QUnop.interp, QBinop.interp, aluPathOp, aluPathB, aluPathA,
      BitVec.extractLsb']

/-! ## 4. Quartz 4×4→8 Multiplier (`quartzMul4Spec`, `quartzMul4ShiftAdd`, `Cec.Netlist` &
  `Arisca`) -/

def mul4InTy : QType := .pair (.bits 4) (.bits 4)

/-- Reference Quartz unsigned 4×4→8 multiplier (`QBinop.mul`). -/
def quartzMul4Spec (var : QType → Type) (fn : QType → QType → Type) :
    QFns var fn mul4InTy (.bits 8) :=
  .retFn "mul4_spec" "ab" fun ab =>
    .ret (.binop .mul (qfst (.var ab)) (qsnd (.var ab)))

/-- Quartz shift-and-add 4×4→8 multiplier using `QFns.letFn` + `QUnop.slice` + `QBinop.app`. -/
def quartzMul4ShiftAdd (var : QType → Type) (fn : QType → QType → Type) :
    QFns var fn mul4InTy (.bits 8) :=
  .letFn "mux_pp" "p" (fun p =>
    .ret (.ite (qfst (.var p)) (qsnd (.var p)) (.const (t := .bits 8) 0#8))) fun ppFn =>
  .retFn "mul4_shift_add" "ab" fun ab =>
    .letE "a" (qfst (.var ab)) fun a =>
    .letE "b" (qsnd (.var ab)) fun b =>
    .letE "ea" (.unop (.resize false) (.var a)) fun ea =>
    .letE "ea1" (.binop .app (.const (t := .bits 1) 0#1) (.unop (.slice 0 7) (.var ea))) fun ea1 =>
    .letE "ea2" (.binop .app (.const (t := .bits 2) 0#2) (.unop (.slice 0 6) (.var ea))) fun ea2 =>
    .letE "ea3" (.binop .app (.const (t := .bits 3) 0#3) (.unop (.slice 0 5) (.var ea))) fun ea3 =>
    .letE "p0" (.call ppFn (.binop .mkPair (.unop (.slice 0 1) (.var b)) (.var ea))) fun p0 =>
    .letE "p1" (.call ppFn (.binop .mkPair (.unop (.slice 1 1) (.var b)) (.var ea1))) fun p1 =>
    .letE "p2" (.call ppFn (.binop .mkPair (.unop (.slice 2 1) (.var b)) (.var ea2))) fun p2 =>
    .letE "p3" (.call ppFn (.binop .mkPair (.unop (.slice 3 1) (.var b)) (.var ea3))) fun p3 =>
    .ret (.binop .add (.binop .add (.binop .add (.var p0) (.var p1)) (.var p2)) (.var p3))

theorem quartzMul4Spec_wf : QFns.Wf quartzMul4Spec := by quartz_wf
theorem quartzMul4ShiftAdd_wf : QFns.Wf quartzMul4ShiftAdd := by quartz_wf

/-- Structural gate-level 4×4 Braun array multiplier (`AND2` partial products + `HA`/`FA` array).
Note `mul4InTy = .pair (.bits 4) (.bits 4)` packs `b` (`snd`) in bits `0..3` and `a` (`fst`) in
bits `4..7`! -/
private def mul4NetlistSrc : String := String.intercalate "\n" [
  "module quartz_mul4 (",
  "  input [0:3] b,",
  "  input [0:3] a,",
  "  output [0:7] p",
  ");",
  "  wire pp00, pp01, pp02, pp03, pp10, pp11, pp12, pp13;",
  "  wire pp20, pp21, pp22, pp23, pp30, pp31, pp32, pp33;",
  "  wire r1_c0, r1_s1, r1_c1, r1_s2, r1_c2, r1_s3, r1_c3;",
  "  wire r2_c0, r2_s1, r2_c1, r2_s2, r2_c2, r2_s3, r2_c3;",
  "  wire r3_c0, r3_c1, r3_c2;",
  "  AND2 u_p00 (.A(a[0]), .B(b[0]), .Y(pp00));",
  "  AND2 u_p10 (.A(a[1]), .B(b[0]), .Y(pp10));",
  "  AND2 u_p20 (.A(a[2]), .B(b[0]), .Y(pp20));",
  "  AND2 u_p30 (.A(a[3]), .B(b[0]), .Y(pp30));",
  "  AND2 u_p01 (.A(a[0]), .B(b[1]), .Y(pp01));",
  "  AND2 u_p11 (.A(a[1]), .B(b[1]), .Y(pp11));",
  "  AND2 u_p21 (.A(a[2]), .B(b[1]), .Y(pp21));",
  "  AND2 u_p31 (.A(a[3]), .B(b[1]), .Y(pp31));",
  "  AND2 u_p02 (.A(a[0]), .B(b[2]), .Y(pp02));",
  "  AND2 u_p12 (.A(a[1]), .B(b[2]), .Y(pp12));",
  "  AND2 u_p22 (.A(a[2]), .B(b[2]), .Y(pp22));",
  "  AND2 u_p32 (.A(a[3]), .B(b[2]), .Y(pp32));",
  "  AND2 u_p03 (.A(a[0]), .B(b[3]), .Y(pp03));",
  "  AND2 u_p13 (.A(a[1]), .B(b[3]), .Y(pp13));",
  "  AND2 u_p23 (.A(a[2]), .B(b[3]), .Y(pp23));",
  "  AND2 u_p33 (.A(a[3]), .B(b[3]), .Y(pp33));",
  "  BUF u_y0 (.A(pp00), .Y(p[0]));",
  "  HA u_r1_0 (.A(pp10), .B(pp01), .SUM(p[1]), .CO(r1_c0));",
  "  FA u_r1_1 (.A(pp20), .B(pp11), .CI(r1_c0), .SUM(r1_s1), .CO(r1_c1));",
  "  FA u_r1_2 (.A(pp30), .B(pp21), .CI(r1_c1), .SUM(r1_s2), .CO(r1_c2));",
  "  HA u_r1_3 (.A(pp31), .B(r1_c2), .SUM(r1_s3), .CO(r1_c3));",
  "  HA u_r2_0 (.A(r1_s1), .B(pp02), .SUM(p[2]), .CO(r2_c0));",
  "  FA u_r2_1 (.A(r1_s2), .B(pp12), .CI(r2_c0), .SUM(r2_s1), .CO(r2_c1));",
  "  FA u_r2_2 (.A(r1_s3), .B(pp22), .CI(r2_c1), .SUM(r2_s2), .CO(r2_c2));",
  "  FA u_r2_3 (.A(r1_c3), .B(pp32), .CI(r2_c2), .SUM(r2_s3), .CO(r2_c3));",
  "  HA u_r3_0 (.A(r2_s1), .B(pp03), .SUM(p[3]), .CO(r3_c0));",
  "  FA u_r3_1 (.A(r2_s2), .B(pp13), .CI(r3_c0), .SUM(p[4]), .CO(r3_c1));",
  "  FA u_r3_2 (.A(r2_s3), .B(pp23), .CI(r3_c1), .SUM(p[5]), .CO(r3_c2));",
  "  FA u_r3_3 (.A(r2_c3), .B(pp33), .CI(r3_c2), .SUM(p[6]), .CO(p[7]));",
  "endmodule"
]

def mul4Elab : ElabNetlist :=
  -- PIs: 0..3 = b[0..3], 4..7 = a[0..3]; POs: 8..15 = p[0..7]
  -- pp(ia, ib) at 16 + 4*ib + ia (16..31)
  -- r1: c0=32, s1=33, c1=34, s2=35, c2=36, s3=37, c3=38
  -- r2: c0=39, s1=40, c1=41, s2=42, c2=43, s3=44, c3=45
  -- r3: c0=46, c1=47, c2=48
  let ppId (ia ib : Nat) : NetId := 16 + 4 * ib + ia
  let pp (ia ib : Nat) : CombNetExpr := .net (ppId ia ib)
  let faSum (x y c : CombNetExpr) : CombNetExpr := .xor (.xor x y) c
  let faCo (x y c : CombNetExpr) : CombNetExpr := .or (.and x y) (.and c (.xor x y))
  let ppDrvs : List CombNetDriver := (List.range 4).flatMap fun ib =>
    (List.range 4).map fun ia =>
      { outId := ppId ia ib, expr := .and (.net (4 + ia)) (.net ib) }
  let arrayDrvs : List CombNetDriver :=
    [ { outId := 8, expr := pp 0 0 }
    , { outId := 9, expr := .xor (pp 1 0) (pp 0 1) }
    , { outId := 32, expr := .and (pp 1 0) (pp 0 1) }
    , { outId := 33, expr := faSum (pp 2 0) (pp 1 1) (.net 32) }
    , { outId := 34, expr := faCo (pp 2 0) (pp 1 1) (.net 32) }
    , { outId := 35, expr := faSum (pp 3 0) (pp 2 1) (.net 34) }
    , { outId := 36, expr := faCo (pp 3 0) (pp 2 1) (.net 34) }
    , { outId := 37, expr := .xor (pp 3 1) (.net 36) }
    , { outId := 38, expr := .and (pp 3 1) (.net 36) }
    , { outId := 10, expr := .xor (.net 33) (pp 0 2) }
    , { outId := 39, expr := .and (.net 33) (pp 0 2) }
    , { outId := 40, expr := faSum (.net 35) (pp 1 2) (.net 39) }
    , { outId := 41, expr := faCo (.net 35) (pp 1 2) (.net 39) }
    , { outId := 42, expr := faSum (.net 37) (pp 2 2) (.net 41) }
    , { outId := 43, expr := faCo (.net 37) (pp 2 2) (.net 41) }
    , { outId := 44, expr := faSum (.net 38) (pp 3 2) (.net 43) }
    , { outId := 45, expr := faCo (.net 38) (pp 3 2) (.net 43) }
    , { outId := 11, expr := .xor (.net 40) (pp 0 3) }
    , { outId := 46, expr := .and (.net 40) (pp 0 3) }
    , { outId := 12, expr := faSum (.net 42) (pp 1 3) (.net 46) }
    , { outId := 47, expr := faCo (.net 42) (pp 1 3) (.net 46) }
    , { outId := 13, expr := faSum (.net 44) (pp 2 3) (.net 47) }
    , { outId := 48, expr := faCo (.net 44) (pp 2 3) (.net 47) }
    , { outId := 14, expr := faSum (.net 45) (pp 3 3) (.net 48) }
    , { outId := 15, expr := faCo (.net 45) (pp 3 3) (.net 48) } ]
  { numNets := 49
  , piIds := ((List.range 8).map id).toArray
  , poSigs := ((List.range 8).map fun i => .net (8 + i)).toArray
  , flops := #[]
  , drivers := ppDrvs ++ arrayDrvs }

private def mul4SpecRaw : AigerSeq :=
  (fastCompileQFnsToAigSeq quartzMul4Spec).getD emptyAigerSeq
private def mul4SpecAig : AigerSeq :=
  { I := 8, L := 0, O := 8, A := mul4SpecRaw.A
  , latchNext := #[], latchReset := #[], outs := mul4SpecRaw.outs, ands := mul4SpecRaw.ands }

private def mul4ShiftRaw : AigerSeq :=
  (fastCompileQFnsToAigSeq quartzMul4ShiftAdd).getD emptyAigerSeq
private def mul4ShiftAig : AigerSeq :=
  { I := 8, L := 0, O := 8, A := mul4ShiftRaw.A
  , latchNext := #[], latchReset := #[], outs := mul4ShiftRaw.outs, ands := mul4ShiftRaw.ands }

private def mul4LowTriple : Aig × Array UInt32 × Array UInt32 :=
  match fastLowerElabToAig mul4Elab with
  | .ok t => t
  | .error _ => ({ A := 0, nodes := #[] }, #[], #[])

private def mul4ImplAig : Aig := { A := 8, nodes := mul4LowTriple.1.nodes }
private def mul4ImplNext : Array UInt32 := mul4LowTriple.2.1
private def mul4ImplOuts : Array UInt32 := mul4LowTriple.2.2

private def mul4ParsedMatchesElab : Bool :=
  match parseModule mul4NetlistSrc >>= (lowerNetlist · genericCellLib) with
  | .ok lc =>
    let p := fastMergeMiterProb lc.aig lc.outLits.toList mul4ImplAig mul4ImplOuts.toList
    lc.elabNet.piIds.size == 8 && lc.elabNet.flops.size == 0 && lc.elabNet.poSigs.size == 8 &&
      verifyCecFraig 128 p (autoStrashSteps p)
  | .error _ => false

#guard mul4ParsedMatchesElab

private theorem mul4_spec_compile :
    compileWordToAigSeq (flattenQFns quartzMul4Spec) = some mul4SpecAig :=
  fastCompileQFnsToAigSeq_eq quartzMul4Spec
    (checkAigSeqEq_sound
      (rfl : checkAigSeqEq (fastCompileQFnsToAigSeq quartzMul4Spec) mul4SpecAig = true))

private theorem mul4_shift_compile :
    compileWordToAigSeq (flattenQFns quartzMul4ShiftAdd) = some mul4ShiftAig :=
  fastCompileQFnsToAigSeq_eq quartzMul4ShiftAdd
    (checkAigSeqEq_sound
      (rfl : checkAigSeqEq (fastCompileQFnsToAigSeq quartzMul4ShiftAdd) mul4ShiftAig = true))

private theorem mul4_elab_wf : checkElabWf mul4Elab = true :=
  fastCheckElabWf_sound rfl

private theorem mul4_lower_ok :
    lowerElabToAig mul4Elab = .ok (mul4ImplAig, mul4ImplNext, mul4ImplOuts) :=
  fastLowerElabToAig_eq (by decide)
    (checkLowerEq_sound
      (rfl : checkLowerEq (fastLowerElabToAig mul4Elab)
        mul4ImplAig mul4ImplNext mul4ImplOuts = true))

private def mul4ShiftMiter : CecProb :=
  fastMergeMiterProb mul4SpecAig.toAig mul4SpecAig.outs.toList
    mul4ShiftAig.toAig mul4ShiftAig.outs.toList
private def mul4ShiftSteps : List FraigStep := autoStrashSteps mul4ShiftMiter

private theorem mul4_shift_fraig_ok :
    verifyCecFraig 64
      (mergeMiterProb mul4SpecAig.toAig mul4SpecAig.outs.toList
        mul4ShiftAig.toAig mul4ShiftAig.outs.toList) mul4ShiftSteps = true := by
  rw [(fastMergeMiterProb_eq _ _ _ _).symm]; rfl

/-- End-to-end `<= std3` equivalence between `quartzMul4Spec` (`QBinop.mul`) and
`quartzMul4ShiftAdd` (`QFns.letFn` shift-and-add). -/
theorem quartzMul4_eq_shiftAdd (x : mul4InTy.interp) :
    (quartzMul4Spec QType.interp QType.interpFn).interp x =
      (quartzMul4ShiftAdd QType.interp QType.interpFn).interp x :=
  quartzComb_eq_of_fraig quartzMul4Spec quartzMul4ShiftAdd quartzMul4Spec_wf quartzMul4ShiftAdd_wf
    mul4_spec_compile mul4_shift_compile rfl 64 mul4ShiftSteps mul4_shift_fraig_ok x

private def mul4NetMiter : CecProb :=
  fastMergeMiterProb mul4SpecAig.toAig mul4SpecAig.outs.toList mul4ImplAig mul4ImplOuts.toList
private def mul4NetSteps : List FraigStep := autoStrashSteps mul4NetMiter

private theorem mul4_net_fraig_ok :
    verifyCecFraig 128
      (mergeMiterProb mul4SpecAig.toAig mul4SpecAig.outs.toList mul4ImplAig mul4ImplOuts.toList)
      mul4NetSteps = true := by
  rw [(fastMergeMiterProb_eq _ _ _ _).symm]; rfl

private theorem mul4_in_sz : mul4Elab.piIds.size = mul4InTy.size := rfl
private theorem mul4_reg_sz : mul4Elab.flops.size = 0 := rfl
private theorem mul4_out_sz : mul4Elab.poSigs.size = (QType.bits 8).size := rfl

set_option maxHeartbeats 800000 in
/-- End-to-end `<= std3` combinational equivalence between `quartzMul4Spec` and the structural
gate-level 4×4 `AND2`+`HA`+`FA` Braun array multiplier `mul4Elab`. -/
theorem quartzMul4_eq_netlist (x : mul4InTy.interp) (st : Bits mul4Elab.flops.size) :
    qtypeOfBits (.bits 8) (Bits.cast mul4_out_sz
      (evalNetlistOut mul4Elab (Bits.cast mul4_in_sz.symm (qtypeToBits mul4InTy x)) st)) =
      (quartzMul4Spec QType.interp QType.interpFn).interp x :=
  quartzComb_eq_netlist quartzMul4Spec quartzMul4Spec_wf mul4_spec_compile mul4_elab_wf
    mul4_lower_ok mul4_in_sz mul4_reg_sz mul4_out_sz rfl 128 mul4NetSteps mul4_net_fraig_ok x st

set_option maxHeartbeats 800000 in
/-- Symbolic `Arisca.parseAig` round-trip on `encodeAigerSeq mul4SpecAig` (`<= std3`). -/
theorem quartzMul4_arisca_parse_roundtrip :
    Arisca.parseAig ((encodeAigerSeq mul4SpecAig).map UInt8.toNat) = some mul4SpecAig.toArisca :=
  arisca_parseAig_encode_compileWordToAigSeq (flattenQFns quartzMul4Spec)
    (flattenQFns_checkWf quartzMul4Spec quartzMul4Spec_wf) mul4_spec_compile (by decide)

/-- End-to-end `<= std3` instantiation of `quartzMul_eq_of_arisca` on `quartzMul4Spec`. -/
theorem quartzMul4_eq_of_arisca {g : AigerSeq}
    (hwf : g.Wf) (hL : g.L = 0) (hI : g.I = 4 + 4) (hO : g.O = 8)
    (har : ariscaCircuitProp 0#32 g.toArisca) (x : mul4InTy.interp) :
    qtypeOfBits (.bits 8) (Bits.cast hO
      (evalCombBits g (Bits.cast hI.symm (qtypeToBits mul4InTy x)))) =
      (quartzMul4Spec QType.interp QType.interpFn).interp x :=
  quartzMul_eq_of_arisca quartzMul4Spec (fun _ _ => rfl) hwf hL hI hO har x

/-! ## 5. Quartz Tagged-Command Security Pipeline (`quartzSecPipe` → `SelfComp` Noninterference) -/

/-- Asymmetric `Either Unit (Bits 1 × Bits 4)` (`hasNoPadding = false`, 6 bits total):
`Left ()` = no-op, `Right (idx, val)` = write `val` into secret register array slot `idx`. -/
def secCmdTy : QType := .either .unit (.pair (.bits 1) (.bits 4))

/-- Packed layout: bits `0..3 = pub_in` (public), bits `4..9 = sec_cmd` (secret). -/
def secPipeInTy : QType :=
  .struct "SecPipeIn" [("sec_cmd", secCmdTy), ("pub_in", .bits 4)]

/-- Packed layout: bits `0..3 = pub_reg` (public, reset `0#4`),
bits `4..11 = sec_arr` (secret 2-element array, unreset `undef`). -/
def secPipeStateTy : QType :=
  .struct "SecPipeState" [("sec_arr", .array (.bits 4) 2), ("pub_reg", .bits 4)]

/-- Packed layout: bits `0..3 = pub_out` (observable), bits `4..7 = sec_out` (secret). -/
def secPipeOutTy : QType :=
  .struct "SecPipeOut" [("sec_out", .bits 4), ("pub_out", .bits 4)]

private def spInSecCmd : QPath :=
  .struct "SecPipeIn" [] "sec_cmd" .hole [("pub_in", .bits 4)]
private def spInPub : QPath :=
  .struct "SecPipeIn" [("sec_cmd", secCmdTy)] "pub_in" .hole []

private def spStSecArr : QPath :=
  .struct "SecPipeState" [] "sec_arr" .hole [("pub_reg", .bits 4)]
private def spStSecElem : QPath :=
  .struct "SecPipeState" [] "sec_arr" (.array 2 .hole 1) [("pub_reg", .bits 4)]
private def spStPub : QPath :=
  .struct "SecPipeState" [("sec_arr", .array (.bits 4) 2)] "pub_reg" .hole []

private def spOutSec : QPath :=
  .struct "SecPipeOut" [] "sec_out" .hole [("pub_out", .bits 4)]
private def spOutPub : QPath :=
  .struct "SecPipeOut" [("sec_out", .bits 4)] "pub_out" .hole []

def secPipeReset : QResetTree secPipeStateTy :=
  .struct "SecPipeState"
    (.cons (.undef (.array (.bits 4) 2)) (.cons (.det (t := .bits 4) 0#4) .nil))

def secPipeStep (var : QType → Type) (fn : QType → QType → Type) :
    QFns var fn (.pair secPipeStateTy secPipeInTy) (.pair secPipeStateTy secPipeOutTy) :=
  .retFn "sec_pipe_step" "si" fun si =>
    .letE "st" (qfst (.var si)) fun st =>
    .letE "inp" (qsnd (.var si)) fun inp =>
    .letE "pub_in" (.get spInPub (.var inp) .tt) fun pubIn =>
    .letE "sec_cmd" (.get spInSecCmd (.var inp) .tt) fun secCmd =>
    .letE "pub_reg" (.get spStPub (.var st) .tt) fun pubReg =>
    .letE "pub_nxt" (.binop .xor (.var pubReg) (.var pubIn)) fun pubNxt =>
    .letE "s0" (.get spStSecElem (.var st) (.binop .mkPair (.const (t := .bits 1) 0#1) .tt))
      fun s0 =>
    .letE "s1" (.get spStSecElem (.var st) (.binop .mkPair (.const (t := .bits 1) 1#1) .tt))
      fun s1 =>
    .letE "sec_out" (.binop .add (.var s0) (.var s1)) fun secOut =>
    .bind "st1" (.upd spStPub .tt (.var st) (.var pubNxt)) fun st1 =>
    .bind "st2"
      (.case (.var secCmd)
        (fun _ => .ret (.var st1))
        (fun iv =>
          .upd spStSecElem (.binop .mkPair (qfst (.var iv)) .tt) (.var st1) (qsnd (.var iv))))
      fun st2 =>
    .bind "o1" (.upd spOutPub .tt (.const secPipeOutTy.default) (.var pubNxt)) fun o1 =>
    .bind "o2" (.upd spOutSec .tt (.var o1) (.var secOut)) fun o2 =>
    .ret (.binop .mkPair (.var st2) (.var o2))

def quartzSecPipe : QSeqModule secPipeInTy secPipeStateTy secPipeOutTy where
  name := "QuartzSecPipe"
  initState := secPipeReset
  step := secPipeStep

theorem quartzSecPipe_wf : quartzSecPipe.Wf := by
  quartz_wf

private def secPipeRawSeq : AigerSeq :=
  (fastCompileQSeqToAigSeq quartzSecPipe).getD emptyAigerSeq

private def secPipeGoldAig : AigerSeq where
  I := 10
  L := 12
  O := 8
  A := secPipeRawSeq.A
  latchNext := secPipeRawSeq.latchNext
  latchReset := (flattenQSeq quartzSecPipe).latchReset
  outs := secPipeRawSeq.outs
  ands := secPipeRawSeq.ands

private theorem secPipe_compile_seq :
    compileWordToAigSeq (flattenQSeq quartzSecPipe) = some secPipeGoldAig :=
  fastCompileQSeqToAigSeq_eq quartzSecPipe
    (checkAigSeqEq_sound
      (rfl : checkAigSeqEq (fastCompileQSeqToAigSeq quartzSecPipe) secPipeGoldAig = true))

/-- Security partition marking low 4 bits of `In`, `State`, and `Out` public/observable, and all
high bits (`sec_cmd`, `sec_arr`, `sec_out`) secret. -/
def secPipePart : QSecPartition secPipeInTy secPipeStateTy secPipeOutTy where
  pubPI i := decide (i.val < 4)
  obsPO j := decide (j.val < 4)
  pubReg r := decide (r.val < 4)

private def secPipeScProb : CecProb :=
  cecProbOfMiter (selfCompMiter
    (wordToSeqAig (flattenQSeq quartzSecPipe) (flattenQSeq_checkWf quartzSecPipe quartzSecPipe_wf)
      secPipe_compile_seq (secPipePart.toSecPartition quartzSecPipe) (fun _ _ => trivial)))

private def secPipeScSteps : List FraigStep := [
  .strash 75 [
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 62, 0, 0, 0, 0, 0, 0, 65,
    68, 0, 0, 0, 0, 0, 0, 0, 72, 75, 0, 0, 0, 0, 0, 0, 0, 79, 82, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  .equivSat 119 105 [50, 51, 52, 110, 111, 112],
  .strash 3 [0, 0, 0],
  .equivSat 122 111 [53, 54, 55, 113, 114, 115],
  .strash 3 [0, 0, 0],
  .equivSat 125 117 [56, 57, 58, 116, 117, 118],
  .strash 3 [0, 0, 0],
  .equivSat 128 123 [59, 60, 61, 119, 120, 121],
  .strash 1 [0],
  .equivSat 129 177 [45, 49, 86, 87, 88, 122],
  .strash 3 [0, 0, 0],
  .equivSat 132 183 [46, 49, 89, 90, 91, 125],
  .strash 3 [0, 0, 0],
  .equivSat 135 189 [47, 49, 92, 93, 94, 128],
  .strash 3 [0, 0, 0],
  .equivSat 138 195 [48, 49, 95, 96, 97, 131],
  .strash 5 [0, 0, 0, 0, 0],
  .equivSat 143 200 [45, 49, 98, 99, 100, 134, 135, 136],
  .strash 3 [0, 0, 0],
  .equivSat 146 206 [46, 49, 101, 102, 103, 137, 138, 139],
  .strash 3 [0, 0, 0],
  .equivSat 149 212 [47, 49, 104, 105, 106, 140, 141, 142],
  .strash 3 [0, 0, 0],
  .equivSat 152 218 [48, 49, 107, 108, 109, 143, 144, 145],
  .strash 75 [
    0, 0, 0, 0, 0, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 0, 0, 0, 151, 0, 0, 0, 0,
    0, 0, 154, 157, 0, 0, 0, 0, 0, 0, 0, 161, 164, 0, 0, 0, 0, 0, 0, 0, 168, 171, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  .equivSat 227 105 [50, 51, 52, 199, 200, 201],
  .strash 3 [0, 0, 0],
  .equivSat 230 111 [53, 54, 55, 202, 203, 204],
  .strash 3 [0, 0, 0],
  .equivSat 233 117 [56, 57, 58, 205, 206, 207],
  .strash 3 [0, 0, 0],
  .equivSat 236 123 [59, 60, 61, 208, 209, 210],
  .strash 1 [0],
  .equivSat 237 355 [146, 150, 175, 176, 177, 211],
  .strash 3 [0, 0, 0],
  .equivSat 240 361 [147, 150, 178, 179, 180, 214],
  .strash 3 [0, 0, 0],
  .equivSat 243 367 [148, 150, 181, 182, 183, 217],
  .strash 3 [0, 0, 0],
  .equivSat 246 373 [149, 150, 184, 185, 186, 220],
  .strash 5 [0, 0, 0, 0, 0],
  .equivSat 251 378 [146, 150, 187, 188, 189, 223, 224, 225],
  .strash 3 [0, 0, 0],
  .equivSat 254 384 [147, 150, 190, 191, 192, 226, 227, 228],
  .strash 3 [0, 0, 0],
  .equivSat 257 390 [148, 150, 193, 194, 195, 229, 230, 231],
  .strash 3 [0, 0, 0],
  .equivSat 260 396 [149, 150, 196, 197, 198, 232, 233, 234],
  .strash 19 [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  .outputSat []
]

set_option maxHeartbeats 800000 in
/-- End-to-end `<= std3` unbounded hardware noninterference for `quartzSecPipe` (proving both
`TraceNonInterference` on the lowered `SeqCircuit` and typed `QuartzNonInterference`). -/
theorem quartzSecPipe_nonInterference :
    TraceNonInterference ((flattenQSeq quartzSecPipe).toSeqCircuit [])
      (secPipePart.toSecPartition quartzSecPipe) ∧
    QuartzNonInterference quartzSecPipe secPipePart :=
  quartzSeq_nonInterference quartzSecPipe quartzSecPipe_wf secPipe_compile_seq secPipePart
    (by decide) rfl 64 secPipeScSteps rfl

/-! ## 6. Catch C3 Asymmetric `Either` Padding & Diamond `QFns.letFn` DAG Memoization -/

def asymEitherTy : QType := .either .unit (.bits 4)

def asymEitherIdFns (var : QType → Type) (fn : QType → QType → Type) :
    QFns var fn asymEitherTy asymEitherTy :=
  .retFn "asym_id" "x" fun x => .ret (.var x)

theorem asymEitherIdFns_wf : QFns.Wf asymEitherIdFns := by quartz_wf

/-- Catch C3 verification: feeding raw non-canonical `0b0_1011#5` (`tag = 0` for `Unit`, dirty
payload bits `1011`) into `flattenQFns asymEitherIdFns` masks the unused payload bits to canonical
`0b0_0000#5` (`Sum.inl ()`). -/
theorem asymEither_raw_canonicalized :
    (flattenQFns asymEitherIdFns).evalComb (0b0_1011#5, ()) = (0b0_0000#5, ()) :=
  flattenQFns_sound_raw asymEitherIdFns asymEitherIdFns_wf 0b0_1011#5

/-- 3-level diamond `QFns.letFn` call DAG: `dbl1` called twice on the same argument in `dbl2`,
`dbl2` called twice on the same argument in `dbl3`, and `dbl3` called twice in `main` (`x * 16`).
Memoization keeps the emitted `WordOp` count linear (`4` adds total instead of `15`!). -/
def diamondDblFns (var : QType → Type) (fn : QType → QType → Type) :
    QFns var fn (.bits 8) (.bits 8) :=
  .letFn "dbl1" "x" (fun x => .ret (.binop .add (.var x) (.var x))) fun dbl1 =>
  .letFn "dbl2" "x" (fun x =>
    .ret (.binop .add (.call dbl1 (.var x)) (.call dbl1 (.var x)))) fun dbl2 =>
  .letFn "dbl3" "x" (fun x =>
    .ret (.binop .add (.call dbl2 (.var x)) (.call dbl2 (.var x)))) fun dbl3 =>
  .retFn "dbl4" "x" fun x =>
    .ret (.binop .add (.call dbl3 (.var x)) (.call dbl3 (.var x)))

def directShl4Fns (var : QType → Type) (fn : QType → QType → Type) :
    QFns var fn (.bits 8) (.bits 8) :=
  .retFn "shl4" "x" fun x =>
    .ret (.binop .slu (.var x) (.const (t := .bits 8) 4#8))

#guard (flattenQFns diamondDblFns).stmts.size == 4

theorem diamondDblFns_wf : QFns.Wf diamondDblFns := by quartz_wf
theorem directShl4Fns_wf : QFns.Wf directShl4Fns := by quartz_wf

private def diamondRaw : AigerSeq := (fastCompileQFnsToAigSeq diamondDblFns).getD emptyAigerSeq
private def diamondAig : AigerSeq :=
  { I := 8, L := 0, O := 8, A := diamondRaw.A
  , latchNext := #[], latchReset := #[], outs := diamondRaw.outs, ands := diamondRaw.ands }

private def shl4Raw : AigerSeq := (fastCompileQFnsToAigSeq directShl4Fns).getD emptyAigerSeq
private def shl4Aig : AigerSeq :=
  { I := 8, L := 0, O := 8, A := shl4Raw.A
  , latchNext := #[], latchReset := #[], outs := shl4Raw.outs, ands := shl4Raw.ands }

private theorem diamond_compile :
    compileWordToAigSeq (flattenQFns diamondDblFns) = some diamondAig :=
  fastCompileQFnsToAigSeq_eq diamondDblFns
    (checkAigSeqEq_sound
      (rfl : checkAigSeqEq (fastCompileQFnsToAigSeq diamondDblFns) diamondAig = true))

private theorem shl4_compile :
    compileWordToAigSeq (flattenQFns directShl4Fns) = some shl4Aig :=
  fastCompileQFnsToAigSeq_eq directShl4Fns
    (checkAigSeqEq_sound
      (rfl : checkAigSeqEq (fastCompileQFnsToAigSeq directShl4Fns) shl4Aig = true))

private def diamondMiter : CecProb :=
  fastMergeMiterProb diamondAig.toAig diamondAig.outs.toList shl4Aig.toAig shl4Aig.outs.toList
private def diamondSteps : List FraigStep := autoStrashSteps diamondMiter

private theorem diamond_fraig_ok :
    verifyCecFraig 64
      (mergeMiterProb diamondAig.toAig diamondAig.outs.toList shl4Aig.toAig shl4Aig.outs.toList)
      diamondSteps = true := by
  rw [(fastMergeMiterProb_eq _ _ _ _).symm]; rfl

theorem diamondDbl_eq_shl4 (x : BitVec 8) :
    (diamondDblFns QType.interp QType.interpFn).interp x =
      (directShl4Fns QType.interp QType.interpFn).interp x :=
  quartzComb_eq_of_fraig diamondDblFns directShl4Fns diamondDblFns_wf directShl4Fns_wf
    diamond_compile shl4_compile rfl 64 diamondSteps diamond_fraig_ok x

/-! ## 7. Strict `<= std3` Kernel Axiom Audits Across All PR-QZ-4 Deliverables -/

#assert_std3 LeanQbe.T.Examples.Quartz.Backend.canonicalizeSlot_ok
#assert_std3 LeanQbe.T.Examples.Quartz.Backend.flattenExpr_ok
#assert_std3 LeanQbe.T.Examples.Quartz.Backend.flattenEExpr_ok
#assert_std3 LeanQbe.T.Examples.Quartz.Backend.flattenQFns_checkWf
#assert_std3 LeanQbe.T.Examples.Quartz.Backend.flattenQFns_sound_raw
#assert_std3 LeanQbe.T.Examples.Quartz.Backend.flattenQFns_sound
#assert_std3 LeanQbe.T.Examples.Quartz.Backend.flattenQSeq_checkWf
#assert_std3 LeanQbe.T.Examples.Quartz.Backend.flattenQSeq_sound_raw
#assert_std3 LeanQbe.T.Examples.Quartz.Backend.flattenQSeq_sound
#assert_std3 LeanQbe.T.Examples.Quartz.Backend.flattenQSeq_stateAt
#assert_std3 LeanQbe.T.Examples.Quartz.Backend.flattenQSeq_outAt
#assert_std3 LeanQbe.T.Examples.Quartz.Backend.flattenQSeq_badAt
#assert_std3 LeanQbe.T.Examples.Quartz.Backend.QResetTree.initOk_of_matchesState
#assert_std3 LeanQbe.T.Examples.Quartz.Backend.QResetTree.matchesState_of_initOk
#assert_std3 LeanQbe.T.Examples.Quartz.Backend.qtypeOfBits_qtypeToBits
#assert_std3 LeanQbe.T.Examples.Quartz.Backend.quartzComb_eq_of_fraig
#assert_std3 LeanQbe.T.Examples.Quartz.Backend.quartzComb_eq_netlist
#assert_std3 LeanQbe.T.Examples.Quartz.Backend.quartzComb_eq_loweredNetlist
#assert_std3 LeanQbe.T.Examples.Quartz.Backend.quartzSeq_traceEquiv_netlist
#assert_std3 LeanQbe.T.Examples.Quartz.Backend.quartzSeq_traceEquiv_loweredNetlist
#assert_std3 LeanQbe.T.Examples.Quartz.Backend.quartzSeq_traceEquiv_of_fraig
#assert_std3 LeanQbe.T.Examples.Quartz.Backend.quartzSeq_traceEquiv_from_reset_of_fd19Accept
#assert_std3 LeanQbe.T.Examples.Quartz.Backend.quartzSeq_safeProp_of_indInv
#assert_std3 LeanQbe.T.Examples.Quartz.Backend.quartzSeq_safe_of_indInv
#assert_std3 LeanQbe.T.Examples.Quartz.Backend.quartzSeq_safeProp_of_indInv_cecAccept
#assert_std3 LeanQbe.T.Examples.Quartz.Backend.quartzSeq_nonInterference
#assert_std3 LeanQbe.T.Examples.Quartz.Backend.quartzSeq_nonInterference_with_inv
#assert_std3 LeanQbe.T.Examples.Quartz.Backend.quartzMul_eq_of_arisca
#assert_std3 LeanQbe.T.Examples.Quartz.Backend.quartzComb_eq_of_ariscaMiter
#assert_std3 quartzCounter8_traceEquiv_netlist
#assert_std3 quartzCounter8_safe
#assert_std3 quartzFifo1_traceEquiv_netlist
#assert_std3 quartzFifo1_safe
#assert_std3 quartzAlu8_eq_netlist
#assert_std3 quartzAlu8_netlist_spec
#assert_std3 quartzMul4_eq_shiftAdd
#assert_std3 quartzMul4_eq_netlist
#assert_std3 quartzMul4_arisca_parse_roundtrip
#assert_std3 quartzMul4_eq_of_arisca
#assert_std3 quartzSecPipe_nonInterference
#assert_std3 asymEither_raw_canonicalized
#assert_std3 diamondDbl_eq_shl4

end

end LeanQbeTest.T.Quartz.EndToEndCecTest
