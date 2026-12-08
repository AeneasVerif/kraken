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
import LeanQbe.T.Examples.Arisca.ArtCoreB
import LeanQbe.T.Examples.Arisca.ArtSound
import LeanQbe.T.Examples.Arisca.ArtSoundB
import LeanQbe.T.Examples.Arisca.Spec.Sem
import LeanQbe.T.Examples.Cec.Ref.Miter
import LeanQbe.T.Examples.Cec.Ref.Wire
import LeanQbe.T.Examples.Cec.BvFraigVerify
import LeanQbe.T.Examples.Cec.Seq.Model
import LeanQbe.T.Examples.Cec.Seq.Aiger
import LeanQbe.T.Examples.Cec.Seq.Aiger19
import LeanQbe.T.Examples.Cec.Seq.AigerEncode
import LeanQbe.T.Examples.Cec.Seq.Aiger19Arisca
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
import LeanQbe.T.Examples.Quartz.Backend.AriscaBridge
import LeanQbe.T.Examples.Quartz.Backend.SelfCompBridge
meta import LeanQbe.T.Examples.Bitblast.Ref.Aig
meta import LeanQbe.T.Examples.Arisca.ArtCore
meta import LeanQbe.T.Examples.Cec.Ref.Miter
meta import LeanQbe.T.Examples.Cec.BvFraigVerify
meta import LeanQbe.T.Examples.Cec.Seq.Aiger
meta import LeanQbe.T.Examples.Cec.Seq.Aiger19
meta import LeanQbe.T.Examples.Cec.Seq.AigerEncode
meta import LeanQbe.T.Examples.Cec.Seq.Aiger19Arisca
meta import LeanQbe.T.Examples.Cec.Seq.SelfComp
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
meta import LeanQbe.T.Examples.Quartz.Backend.AriscaBridge
meta import LeanQbe.T.Examples.Quartz.Backend.SelfCompBridge

/-!
# End-to-End Clean-Room Bridge Tests (`AriscaBridge` + `SelfCompBridge`, `<= std3`)

Concrete end-to-end kernel-checked tests covering:
1. `AriscaBridge` unsigned square multipliers (`mul2`, `mul4`) vs structural gate-level netlists;
2. `AriscaBridge` `SPEC_MITER` (`spec = 2`) on Karatsuba GF($2^2$) multiplication, a non-square
   rectangular `2 × 3 → 5` multiplier, and a sequential output cone;
3. `SelfCompBridge` positive combinational constant-time proof and `QuartzCec` netlist transfer;
4. `SelfCompBridge` positive sequential constant-time proofs (unbounded, `K`-step unrolled,
   inductive invariant, and `QuartzCec` netlist transfer);
5. `SelfCompBridge` negative secret-leak detection via `checkMiterCexBool` & `MiterNonEquiv`;
6. `#assert_std3` kernel axiom audits across `AriscaBridge`, `SelfCompBridge`, and test theorems.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.Quartz.AriscaSelfCompBridgeTest

open LeanQbe.T.Native
open LeanQbe.T.Examples.Quartz
open LeanQbe.T.Examples.Quartz.Backend
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Bitblast.Ref.BVProg (BinTree)
open LeanQbe.T.Examples.Arisca.Spec
open LeanQbe.T.Examples.Cec
open LeanQbe.T.Examples.Cec.Ref
open LeanQbe.T.Examples.Cec.Seq
open LeanQbe.T.Examples.Cec.IndInv
open LeanQbe.T.Examples.Cec.Netlist

section

private def emptyAigSeq : AigerSeq where
  I := 0
  L := 0
  O := 0
  A := 0
  latchNext := #[]
  latchReset := #[]
  outs := #[]
  ands := #[]

/-! ## 0. Kernel-Reducible FRAIG Witness Builders & Quartz Projection Shorthands -/

private def qfst {var : QType → Type} {fn : QType → QType → Type} {a b : QType}
    (x : QExpr var fn (.pair a b)) : QExpr var fn a :=
  .get (.pairL .hole b) x .tt

private def qsnd {var : QType → Type} {fn : QType → QType → Type} {a b : QType}
    (x : QExpr var fn (.pair a b)) : QExpr var fn b :=
  .get (.pairR a .hole) x .tt

private def qpairTy (w0 w1 : Nat) : QType := .pair (.bits w0) (.bits w1)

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
  (b <<< (s &&& 15)) ^^^ (b >>> ((32 - s) &&& 15)) ^^^
    UInt32.ofNat (i * 2654435761 % 65536)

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

private def flushStrashStep (hintsRev : List Nat) (stepsRev : List FraigStep) :
    List FraigStep :=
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
          (tryEquivMerge fuel nPi nc' ng' nid refLit 12).map fun cone => (refLit, cone)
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

private def autoFraigSteps (prob : CecProb) (fuel : Nat := 128) : List FraigStep :=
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

/-! ## 1. `AriscaBridge` Circuits (`mul2`, `mul4`, `gf22`, `rect23`, `seqAcc`) -/

/-- Clean-room 2×2 Quartz unsigned multiplier specification. -/
def mul2QSpec : QCombModule (qpairTy 2 2) (.bits 4) where
  name := "QuartzMul2"
  body _ _ := .retFn "mul2" "ab" fun ab =>
    .ret (.binop .mul (qfst (.var ab)) (qsnd (.var ab)))

theorem mul2QSpec_wf : mul2QSpec.Wf := by
  unfold QCombModule.Wf mul2QSpec qfst qsnd
  quartz_wf

/-- Structural 2×2 gate-level array multiplier (`AND2` + `HA`: `0..1=b`, `2..3=a`, `4..7=p`). -/
def mul2Elab : ElabNetlist :=
  { numNets := 12
  , piIds := #[0, 1, 2, 3]
  , poSigs := #[.net 4, .net 5, .net 6, .net 7]
  , flops := #[]
  , drivers :=
      [ { outId := 4, expr := .and (.net 2) (.net 0) }
      , { outId := 8, expr := .and (.net 3) (.net 0) }
      , { outId := 9, expr := .and (.net 2) (.net 1) }
      , { outId := 10, expr := .and (.net 3) (.net 1) }
      , { outId := 5, expr := .xor (.net 8) (.net 9) }
      , { outId := 11, expr := .and (.net 8) (.net 9) }
      , { outId := 6, expr := .xor (.net 10) (.net 11) }
      , { outId := 7, expr := .and (.net 10) (.net 11) } ] }

/-- Structural Verilog-syntax netlist matching `mul2Elab`. -/
def mul2NetlistSrc : String := String.intercalate "\n" [
  "module mul2_arr (",
  "  input [0:1] b,",
  "  input [0:1] a,",
  "  output [0:3] p",
  ");",
  "  wire pp10, pp01, pp11, c1;",
  "  AND2 u_p00 (.A(a[0]), .B(b[0]), .Y(p[0]));",
  "  AND2 u_p10 (.A(a[1]), .B(b[0]), .Y(pp10));",
  "  AND2 u_p01 (.A(a[0]), .B(b[1]), .Y(pp01));",
  "  AND2 u_p11 (.A(a[1]), .B(b[1]), .Y(pp11));",
  "  HA u_h0 (.A(pp10), .B(pp01), .SUM(p[1]), .CO(c1));",
  "  HA u_h1 (.A(pp11), .B(c1), .SUM(p[2]), .CO(p[3]));",
  "endmodule"
]

private theorem mulSpec_eq_evalMulBv (w : Nat) (a b : BitVec w) :
    BitVec.ofNat (w + w) (a.toNat * b.toNat) = evalMulBv false w w (w + w) a b := by
  apply BitVec.eq_of_toNat_eq
  have ha : a.toNat % 2 ^ (w + w) = a.toNat :=
    Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le a.isLt (Nat.pow_le_pow_right (by omega) (by omega)))
  have hb : b.toNat % 2 ^ (w + w) = b.toNat :=
    Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le b.isLt (Nat.pow_le_pow_right (by omega) (by omega)))
  simp [evalMulBv, BitVec.toNat_mul, ha, hb]

private def mul2AigLit : Aig where
  A := 4
  nodes := #[(6, 2), (8, 2), (6, 4), (8, 4),
    (12, 14), (13, 15), (19, 21), (12, 14), (16, 24), (17, 25), (27, 29), (16, 24)]

private def mul2SeqLit : AigerSeq where
  I := 4
  L := 0
  O := 4
  A := 12
  latchNext := #[]
  latchReset := #[]
  outs := #[10, 22, 30, 32]
  ands := #[
    (2, 6), (2, 8), (4, 6), (4, 8), (12, 14), (13, 15), (19, 21), (12, 14), (16, 24),
    (17, 25), (27, 29), (16, 24)]

private def mul2ArtWords : List Nat := [827609665, 1, 0, 4, 4, 16, 12, 0, 12, 94, 2, 4, 6, 8,
    10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 0, 1, 2, 3, 8, 20, 28, 30, 1, 4, 4, 0, 1,
    5, 6, 0, 1, 6, 4, 2, 1, 7, 6, 2, 1, 8, 12, 10, 1, 9, 13, 11, 1, 10, 19, 17, 1, 11, 12,
    10, 1, 12, 22, 14, 1, 13, 23, 15, 1, 14, 27, 25, 1, 15, 22, 14, 30, 28, 26, 24, 22, 20,
    18, 16, 14, 12, 10, 8]

private def mul2ParsedMatchesElab : Bool :=
  match parseModule mul2NetlistSrc >>= (lowerNetlist · genericCellLib) with
  | .ok lc =>
    let p := fastMergeMiterProb lc.aig lc.outLits.toList mul2AigLit #[10, 22, 30, 32].toList
    lc.elabNet.piIds.size == 4 && lc.elabNet.flops.size == 0 && lc.elabNet.poSigs.size == 4 &&
      verifyCecFraig 64 p (autoFraigSteps p)
  | .error _ => false

#guard mul2ParsedMatchesElab

/-- Clean-room 4×4 Quartz unsigned multiplier specification. -/
def mul4QSpec : QCombModule (qpairTy 4 4) (.bits 8) where
  name := "QuartzMul4"
  body _ _ := .retFn "mul4" "ab" fun ab =>
    .ret (.binop .mul (qfst (.var ab)) (qsnd (.var ab)))

theorem mul4QSpec_wf : mul4QSpec.Wf := by
  unfold QCombModule.Wf mul4QSpec qfst qsnd
  quartz_wf

/-- Structural 4×4 Braun array multiplier netlist (`AND2` + `HA` + `FA`). -/
def mul4Elab : ElabNetlist :=
  let ppId (ia ib : Nat) : NetId := 16 + 4 * ib + ia
  let pp (ia ib : Nat) : CombNetExpr := .net (ppId ia ib)
  let faSum (x y c : CombNetExpr) : CombNetExpr := .xor (.xor x y) c
  let faCo (x y c : CombNetExpr) : CombNetExpr := .or (.and x y) (.and c (.xor x y))
  let ppDrvs : List CombNetDriver := (List.range 4).flatMap fun ib =>
    (List.range 4).map fun ia =>
      { outId := ppId ia ib, expr := .and (.net (4 + ia)) (.net ib) }
  let arrDrvs : List CombNetDriver :=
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
  , drivers := ppDrvs ++ arrDrvs }

private def mul4AigLit : Aig where
  A := 8
  nodes := #[(10, 2), (12, 2), (14, 2), (16, 2),
    (10, 4), (12, 4), (14, 4), (16, 4), (10, 6), (12, 6), (14, 6), (16, 6), (10, 8), (12, 8),
    (14, 8), (16, 8), (20, 26), (21, 27), (51, 53), (20, 26), (22, 28), (23, 29), (59, 61),
    (62, 56), (63, 57), (65, 67), (22, 28), (22, 28), (23, 29), (73, 75), (56, 76), (71, 79),
    (24, 30), (25, 31), (83, 85), (86, 81), (87, 80), (89, 91), (24, 30), (24, 30), (25, 31),
    (97, 99), (81, 100), (95, 103), (32, 105), (33, 104), (107, 109), (32, 105), (68, 34),
    (69, 35), (115, 117), (68, 34), (92, 36), (93, 37), (123, 125), (126, 120), (127, 121),
    (129, 131), (92, 36), (92, 36), (93, 37), (137, 139), (120, 140), (135, 143), (110, 38),
    (111, 39), (147, 149), (150, 145), (151, 144), (153, 155), (110, 38), (110, 38),
    (111, 39), (161, 163), (145, 164), (159, 167), (112, 40), (113, 41), (171, 173),
    (174, 169), (175, 168), (177, 179), (112, 40), (112, 40), (113, 41), (185, 187),
    (169, 188), (183, 191), (132, 42), (133, 43), (195, 197), (132, 42), (156, 44),
    (157, 45), (203, 205), (206, 200), (207, 201), (209, 211), (156, 44), (156, 44),
    (157, 45), (217, 219), (200, 220), (215, 223), (180, 46), (181, 47), (227, 229),
    (230, 225), (231, 224), (233, 235), (180, 46), (180, 46), (181, 47), (241, 243),
    (225, 244), (239, 247), (193, 48), (192, 49), (251, 253), (254, 249), (255, 248),
    (257, 259), (193, 48), (193, 48), (192, 49), (265, 267), (249, 268), (263, 271)]

private def mul4SeqLit : AigerSeq where
  I := 8
  L := 0
  O := 8
  A := 128
  latchNext := #[]
  latchReset := #[]
  outs := #[18, 54, 118, 198, 212, 236, 260, 273]
  ands := #[
    (2, 10), (2, 12), (2, 14), (2, 16), (4, 10), (4, 12), (4, 14), (4, 16), (6, 10), (6, 12),
    (6, 14), (6, 16), (8, 10), (8, 12), (8, 14), (8, 16), (20, 26), (21, 27), (51, 53),
    (20, 26), (22, 28), (23, 29), (59, 61), (56, 62), (57, 63), (65, 67), (22, 28), (22, 28),
    (23, 29), (73, 75), (56, 76), (71, 79), (24, 30), (25, 31), (83, 85), (81, 86), (80, 87),
    (89, 91), (24, 30), (24, 30), (25, 31), (97, 99), (81, 100), (95, 103), (32, 105),
    (33, 104), (107, 109), (32, 105), (34, 68), (35, 69), (115, 117), (34, 68), (36, 92),
    (37, 93), (123, 125), (120, 126), (121, 127), (129, 131), (36, 92), (36, 92), (37, 93),
    (137, 139), (120, 140), (135, 143), (38, 110), (39, 111), (147, 149), (145, 150),
    (144, 151), (153, 155), (38, 110), (38, 110), (39, 111), (161, 163), (145, 164),
    (159, 167), (40, 112), (41, 113), (171, 173), (169, 174), (168, 175), (177, 179),
    (40, 112), (40, 112), (41, 113), (185, 187), (169, 188), (183, 191), (42, 132),
    (43, 133), (195, 197), (42, 132), (44, 156), (45, 157), (203, 205), (200, 206),
    (201, 207), (209, 211), (44, 156), (44, 156), (45, 157), (217, 219), (200, 220),
    (215, 223), (46, 180), (47, 181), (227, 229), (225, 230), (224, 231), (233, 235),
    (46, 180), (46, 180), (47, 181), (241, 243), (225, 244), (239, 247), (48, 193),
    (49, 192), (251, 253), (249, 254), (248, 255), (257, 259), (48, 193), (48, 193),
    (49, 192), (265, 267), (249, 268), (263, 271)]

private def mul4ArtWords : List Nat := [827609665, 1, 0, 8, 8, 136, 128, 0, 128, 802, 2, 4,
    6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36, 38, 40, 42, 44, 46, 48, 50,
    52, 54, 56, 58, 60, 62, 64, 66, 68, 70, 72, 74, 76, 78, 80, 82, 84, 86, 88, 90, 92, 94,
    96, 98, 100, 102, 104, 106, 108, 110, 112, 114, 116, 118, 120, 122, 124, 126, 128, 130,
    132, 134, 136, 138, 140, 142, 144, 146, 148, 150, 152, 154, 156, 158, 160, 162, 164, 166,
    168, 170, 172, 174, 176, 178, 180, 182, 184, 186, 188, 190, 192, 194, 196, 198, 200, 202,
    204, 206, 208, 210, 212, 214, 216, 218, 220, 222, 224, 226, 228, 230, 232, 234, 236, 238,
    240, 242, 244, 246, 248, 250, 252, 254, 256, 258, 260, 262, 264, 266, 268, 270, 272, 0,
    1, 2, 3, 4, 5, 6, 7, 16, 52, 116, 196, 210, 234, 258, 271, 1, 8, 8, 0, 1, 9, 10, 0, 1,
    10, 12, 0, 1, 11, 14, 0, 1, 12, 8, 2, 1, 13, 10, 2, 1, 14, 12, 2, 1, 15, 14, 2, 1, 16, 8,
    4, 1, 17, 10, 4, 1, 18, 12, 4, 1, 19, 14, 4, 1, 20, 8, 6, 1, 21, 10, 6, 1, 22, 12, 6, 1,
    23, 14, 6, 1, 24, 24, 18, 1, 25, 25, 19, 1, 26, 51, 49, 1, 27, 24, 18, 1, 28, 26, 20, 1,
    29, 27, 21, 1, 30, 59, 57, 1, 31, 60, 54, 1, 32, 61, 55, 1, 33, 65, 63, 1, 34, 26, 20, 1,
    35, 26, 20, 1, 36, 27, 21, 1, 37, 73, 71, 1, 38, 74, 54, 1, 39, 77, 69, 1, 40, 28, 22, 1,
    41, 29, 23, 1, 42, 83, 81, 1, 43, 84, 79, 1, 44, 85, 78, 1, 45, 89, 87, 1, 46, 28, 22, 1,
    47, 28, 22, 1, 48, 29, 23, 1, 49, 97, 95, 1, 50, 98, 79, 1, 51, 101, 93, 1, 52, 103, 30,
    1, 53, 102, 31, 1, 54, 107, 105, 1, 55, 103, 30, 1, 56, 66, 32, 1, 57, 67, 33, 1, 58,
    115, 113, 1, 59, 66, 32, 1, 60, 90, 34, 1, 61, 91, 35, 1, 62, 123, 121, 1, 63, 124, 118,
    1, 64, 125, 119, 1, 65, 129, 127, 1, 66, 90, 34, 1, 67, 90, 34, 1, 68, 91, 35, 1, 69,
    137, 135, 1, 70, 138, 118, 1, 71, 141, 133, 1, 72, 108, 36, 1, 73, 109, 37, 1, 74, 147,
    145, 1, 75, 148, 143, 1, 76, 149, 142, 1, 77, 153, 151, 1, 78, 108, 36, 1, 79, 108, 36,
    1, 80, 109, 37, 1, 81, 161, 159, 1, 82, 162, 143, 1, 83, 165, 157, 1, 84, 110, 38, 1, 85,
    111, 39, 1, 86, 171, 169, 1, 87, 172, 167, 1, 88, 173, 166, 1, 89, 177, 175, 1, 90, 110,
    38, 1, 91, 110, 38, 1, 92, 111, 39, 1, 93, 185, 183, 1, 94, 186, 167, 1, 95, 189, 181, 1,
    96, 130, 40, 1, 97, 131, 41, 1, 98, 195, 193, 1, 99, 130, 40, 1, 100, 154, 42, 1, 101,
    155, 43, 1, 102, 203, 201, 1, 103, 204, 198, 1, 104, 205, 199, 1, 105, 209, 207, 1, 106,
    154, 42, 1, 107, 154, 42, 1, 108, 155, 43, 1, 109, 217, 215, 1, 110, 218, 198, 1, 111,
    221, 213, 1, 112, 178, 44, 1, 113, 179, 45, 1, 114, 227, 225, 1, 115, 228, 223, 1, 116,
    229, 222, 1, 117, 233, 231, 1, 118, 178, 44, 1, 119, 178, 44, 1, 120, 179, 45, 1, 121,
    241, 239, 1, 122, 242, 223, 1, 123, 245, 237, 1, 124, 191, 46, 1, 125, 190, 47, 1, 126,
    251, 249, 1, 127, 252, 247, 1, 128, 253, 246, 1, 129, 257, 255, 1, 130, 191, 46, 1, 131,
    191, 46, 1, 132, 190, 47, 1, 133, 265, 263, 1, 134, 266, 247, 1, 135, 269, 261, 270, 268,
    266, 264, 262, 260, 258, 256, 254, 252, 250, 248, 246, 244, 242, 240, 238, 236, 234, 232,
    230, 228, 226, 224, 222, 220, 218, 216, 214, 212, 210, 208, 206, 204, 202, 200, 198, 196,
    194, 192, 190, 188, 186, 184, 182, 180, 178, 176, 174, 172, 170, 168, 166, 164, 162, 160,
    158, 156, 154, 152, 150, 148, 146, 144, 142, 140, 138, 136, 134, 132, 130, 128, 126, 124,
    122, 120, 118, 116, 114, 112, 110, 108, 106, 104, 102, 100, 98, 96, 94, 92, 90, 88, 86,
    84, 82, 80, 78, 76, 74, 72, 70, 68, 66, 64, 62, 60, 58, 56, 54, 52, 50, 48, 46, 44, 42,
    40, 38, 36, 34, 32, 30, 28, 26, 24, 22, 20, 18, 16]

/-- Clean-room GF($2^2$) polynomial multiplier modulo $x^2 + x + 1$ in Quartz (direct formula):
`c0 = (a0 & b0) ^ (a1 & b1)`, `c1 = (a0 & b1) ^ (a1 & b0) ^ (a1 & b1)`. -/
def gf22QSpec : QCombModule (qpairTy 2 2) (.bits 2) where
  name := "QuartzGf22Mul"
  body _ _ := .retFn "gf22" "ab" fun ab =>
    .letE "a0" (.unop (.slice 0 1) (qfst (.var ab))) fun a0 =>
    .letE "a1" (.unop (.slice 1 1) (qfst (.var ab))) fun a1 =>
    .letE "b0" (.unop (.slice 0 1) (qsnd (.var ab))) fun b0 =>
    .letE "b1" (.unop (.slice 1 1) (qsnd (.var ab))) fun b1 =>
    .letE "m00" (.binop .and (.var a0) (.var b0)) fun m00 =>
    .letE "m11" (.binop .and (.var a1) (.var b1)) fun m11 =>
    .letE "m01" (.binop .and (.var a0) (.var b1)) fun m01 =>
    .letE "m10" (.binop .and (.var a1) (.var b0)) fun m10 =>
    .letE "c0" (.binop .xor (.var m00) (.var m11)) fun c0 =>
    .letE "c1" (.binop .xor (.binop .xor (.var m01) (.var m10)) (.var m11)) fun c1 =>
    .ret (.binop .app (.var c0) (.var c1))

theorem gf22QSpec_wf : gf22QSpec.Wf := by
  unfold QCombModule.Wf gf22QSpec qfst qsnd
  quartz_wf

/-- Structural Karatsuba GF($2^2$) gate-level netlist (`AND2` + `XOR2` sharing
`t = (a0^a1)&(b0^b1)`), algebraically equivalent to `gf22QSpec` with distinct gate topology. -/
def gf22KaraElab : ElabNetlist :=
  -- PIs: 0=b0, 1=b1, 2=a0, 3=a1; POs: 4=c0, 5=c1
  -- internal: 6=sa=a0^a1, 7=sb=b0^b1, 8=m00=a0&b0, 9=m11=a1&b1, 10=m2=sa&sb
  { numNets := 11
  , piIds := #[0, 1, 2, 3]
  , poSigs := #[.net 4, .net 5]
  , flops := #[]
  , drivers :=
      [ { outId := 6, expr := .xor (.net 2) (.net 3) }
      , { outId := 7, expr := .xor (.net 0) (.net 1) }
      , { outId := 8, expr := .and (.net 2) (.net 0) }
      , { outId := 9, expr := .and (.net 3) (.net 1) }
      , { outId := 10, expr := .and (.net 6) (.net 7) }
      , { outId := 4, expr := .xor (.net 8) (.net 9) }
      , { outId := 5, expr := .xor (.net 10) (.net 8) } ] }

/-- Parsed Verilog-syntax netlist for Karatsuba GF($2^2$) multiplier. -/
def gf22KaraSrc : String := String.intercalate "\n" [
  "module gf22_kara (",
  "  input [0:1] b,",
  "  input [0:1] a,",
  "  output [0:1] c",
  ");",
  "  wire sa, sb, m00, m11, m2;",
  "  XOR2 u_sa (.A(a[0]), .B(a[1]), .Y(sa));",
  "  XOR2 u_sb (.A(b[0]), .B(b[1]), .Y(sb));",
  "  AND2 u_m0 (.A(a[0]), .B(b[0]), .Y(m00));",
  "  AND2 u_m1 (.A(a[1]), .B(b[1]), .Y(m11));",
  "  AND2 u_m2 (.A(sa), .B(sb), .Y(m2));",
  "  XOR2 u_c0 (.A(m00), .B(m11), .Y(c[0]));",
  "  XOR2 u_c1 (.A(m2), .B(m00), .Y(c[1]));",
  "endmodule"
]

private def gf22SpecLit : AigerSeq where
  I := 4
  L := 0
  O := 2
  A := 13
  latchNext := #[]
  latchReset := #[]
  outs := #[22, 34]
  ands := #[
    (2, 6), (4, 8), (4, 6), (2, 8), (10, 12), (11, 13), (19, 21), (14, 16), (15, 17),
    (25, 27), (12, 28), (13, 29), (31, 33)]

private def gf22ImplAigLit : Aig where
  A := 4
  nodes := #[(6, 8), (7, 9), (11, 13),
    (2, 4), (3, 5), (17, 19), (6, 2), (8, 4), (14, 20), (22, 24), (23, 25), (29, 31),
    (26, 22), (27, 23), (35, 37)]

private def gf22ImplSeqLit : AigerSeq where
  I := 4
  L := 0
  O := 2
  A := 15
  latchNext := #[]
  latchReset := #[]
  outs := #[32, 38]
  ands := #[
    (6, 8), (7, 9), (11, 13), (2, 4), (3, 5), (17, 19), (2, 6), (4, 8), (14, 20), (22, 24),
    (23, 25), (29, 31), (22, 26), (23, 27), (35, 37)]

private def gf22MiterLit : AigerSeq where
  I := 4
  L := 0
  O := 4
  A := 28
  latchNext := #[]
  latchReset := #[]
  outs := #[22, 34, 58, 64]
  ands := #[
    (2, 6), (4, 8), (4, 6), (2, 8), (10, 12), (11, 13), (19, 21), (14, 16), (15, 17),
    (25, 27), (12, 28), (13, 29), (31, 33), (6, 8), (7, 9), (37, 39), (2, 4), (3, 5),
    (43, 45), (2, 6), (4, 8), (40, 46), (48, 50), (49, 51), (55, 57), (48, 52), (49, 53),
    (61, 63)]

private def gf22ArtWords : List Nat := [827609665, 1, 2, 4, 4, 32, 28, 0, 28, 190, 2, 4, 6,
    8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36, 38, 40, 42, 44, 46, 48, 50,
    52, 54, 56, 58, 60, 62, 64, 0, 1, 2, 3, 20, 32, 56, 62, 1, 4, 4, 0, 1, 5, 6, 2, 1, 6, 4,
    2, 1, 7, 6, 0, 1, 8, 10, 8, 1, 9, 11, 9, 1, 10, 19, 17, 1, 11, 14, 12, 1, 12, 15, 13, 1,
    13, 25, 23, 1, 14, 26, 10, 1, 15, 27, 11, 1, 16, 31, 29, 1, 17, 6, 4, 1, 18, 7, 5, 1, 19,
    37, 35, 1, 20, 2, 0, 1, 21, 3, 1, 1, 22, 43, 41, 1, 23, 4, 0, 1, 24, 6, 2, 1, 25, 44, 38,
    1, 26, 48, 46, 1, 27, 49, 47, 1, 28, 55, 53, 1, 29, 50, 46, 1, 30, 51, 47, 1, 31, 61, 59,
    62, 60, 58, 56, 54, 52, 50, 48, 46, 44, 42, 40, 38, 36, 34, 32, 30, 28, 26, 24, 22, 20,
    18, 16, 14, 12, 10, 8]

private def gf22ParsedMatchesElab : Bool :=
  match parseModule gf22KaraSrc >>= (lowerNetlist · genericCellLib) with
  | .ok lc =>
    let p := fastMergeMiterProb lc.aig lc.outLits.toList gf22ImplAigLit #[32, 38].toList
    lc.elabNet.piIds.size == 4 && lc.elabNet.flops.size == 0 && lc.elabNet.poSigs.size == 2 &&
      verifyCecFraig 64 p (autoFraigSteps p)
  | .error _ => false

#guard gf22ParsedMatchesElab

/-- Non-square rectangular `2 × 3 → 5` unsigned Quartz multiplier specification. -/
def rectMul23QSpec : QCombModule (qpairTy 2 3) (.bits 5) where
  name := "QuartzRectMul23"
  body _ _ := .retFn "rect_mul23" "ab" fun ab =>
    .ret (.binop .mul (qfst (.var ab)) (qsnd (.var ab)))

theorem rectMul23QSpec_wf : rectMul23QSpec.Wf := by
  unfold QCombModule.Wf rectMul23QSpec qfst qsnd
  quartz_wf

/-- Structural `2 × 3 → 5` rectangular array multiplier netlist (`AND2` + `HA` + `FA`). -/
def rectMul23Elab : ElabNetlist :=
  let faSum (x y c : CombNetExpr) : CombNetExpr := .xor (.xor x y) c
  let faCo (x y c : CombNetExpr) : CombNetExpr := .or (.and x y) (.and c (.xor x y))
  { numNets := 18
  , piIds := #[0, 1, 2, 3, 4]
  , poSigs := #[.net 5, .net 6, .net 7, .net 8, .net 9]
  , flops := #[]
  , drivers :=
      [ { outId := 5, expr := .and (.net 3) (.net 0) }
      , { outId := 10, expr := .and (.net 4) (.net 0) }
      , { outId := 11, expr := .and (.net 3) (.net 1) }
      , { outId := 12, expr := .and (.net 4) (.net 1) }
      , { outId := 13, expr := .and (.net 3) (.net 2) }
      , { outId := 14, expr := .and (.net 4) (.net 2) }
      , { outId := 6, expr := .xor (.net 10) (.net 11) }
      , { outId := 15, expr := .and (.net 10) (.net 11) }
      , { outId := 7, expr := faSum (.net 12) (.net 13) (.net 15) }
      , { outId := 16, expr := faCo (.net 12) (.net 13) (.net 15) }
      , { outId := 8, expr := .xor (.net 14) (.net 16) }
      , { outId := 9, expr := .and (.net 14) (.net 16) } ] }

private def rect23SpecLit : AigerSeq where
  I := 5
  L := 0
  O := 5
  A := 27
  latchNext := #[]
  latchReset := #[]
  outs := #[12, 24, 44, 58, 65]
  ands := #[
    (2, 8), (2, 10), (4, 8), (4, 10), (14, 16), (15, 17), (21, 23), (14, 16), (18, 26),
    (19, 27), (29, 31), (18, 26), (6, 8), (6, 10), (32, 36), (33, 37), (41, 43), (32, 36),
    (34, 38), (35, 39), (49, 51), (46, 52), (47, 53), (55, 57), (34, 38), (46, 52), (61, 63)]

private def rect23ImplAigLit : Aig where
  A := 5
  nodes := #[(8, 2), (10, 2), (8, 4),
    (10, 4), (8, 6), (10, 6), (14, 16), (15, 17), (25, 27), (14, 16), (18, 20), (19, 21),
    (33, 35), (36, 30), (37, 31), (39, 41), (18, 20), (18, 20), (19, 21), (47, 49), (30, 50),
    (45, 53), (22, 55), (23, 54), (57, 59), (22, 55)]

private def rect23ImplSeqLit : AigerSeq where
  I := 5
  L := 0
  O := 5
  A := 26
  latchNext := #[]
  latchReset := #[]
  outs := #[12, 28, 42, 60, 62]
  ands := #[
    (2, 8), (2, 10), (4, 8), (4, 10), (6, 8), (6, 10), (14, 16), (15, 17), (25, 27),
    (14, 16), (18, 20), (19, 21), (33, 35), (30, 36), (31, 37), (39, 41), (18, 20), (18, 20),
    (19, 21), (47, 49), (30, 50), (45, 53), (22, 55), (23, 54), (57, 59), (22, 55)]

private def rect23MiterLit : AigerSeq where
  I := 5
  L := 0
  O := 10
  A := 53
  latchNext := #[]
  latchReset := #[]
  outs := #[12, 24, 44, 58, 65, 66, 82, 96, 114, 116]
  ands := #[
    (2, 8), (2, 10), (4, 8), (4, 10), (14, 16), (15, 17), (21, 23), (14, 16), (18, 26),
    (19, 27), (29, 31), (18, 26), (6, 8), (6, 10), (32, 36), (33, 37), (41, 43), (32, 36),
    (34, 38), (35, 39), (49, 51), (46, 52), (47, 53), (55, 57), (34, 38), (46, 52), (61, 63),
    (2, 8), (2, 10), (4, 8), (4, 10), (6, 8), (6, 10), (68, 70), (69, 71), (79, 81),
    (68, 70), (72, 74), (73, 75), (87, 89), (84, 90), (85, 91), (93, 95), (72, 74), (72, 74),
    (73, 75), (101, 103), (84, 104), (99, 107), (76, 109), (77, 108), (111, 113), (76, 109)]

private def rect23ArtWords : List Nat := [827609665, 1, 2, 5, 10, 58, 53, 0, 53, 348, 2, 4,
    6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36, 38, 40, 42, 44, 46, 48, 50,
    52, 54, 56, 58, 60, 62, 64, 66, 68, 70, 72, 74, 76, 78, 80, 82, 84, 86, 88, 90, 92, 94,
    96, 98, 100, 102, 104, 106, 108, 110, 112, 114, 116, 0, 1, 2, 3, 4, 10, 22, 42, 56, 63,
    64, 80, 94, 112, 114, 1, 5, 6, 0, 1, 6, 8, 0, 1, 7, 6, 2, 1, 8, 8, 2, 1, 9, 14, 12, 1,
    10, 15, 13, 1, 11, 21, 19, 1, 12, 14, 12, 1, 13, 24, 16, 1, 14, 25, 17, 1, 15, 29, 27, 1,
    16, 24, 16, 1, 17, 6, 4, 1, 18, 8, 4, 1, 19, 34, 30, 1, 20, 35, 31, 1, 21, 41, 39, 1, 22,
    34, 30, 1, 23, 36, 32, 1, 24, 37, 33, 1, 25, 49, 47, 1, 26, 50, 44, 1, 27, 51, 45, 1, 28,
    55, 53, 1, 29, 36, 32, 1, 30, 50, 44, 1, 31, 61, 59, 1, 32, 6, 0, 1, 33, 8, 0, 1, 34, 6,
    2, 1, 35, 8, 2, 1, 36, 6, 4, 1, 37, 8, 4, 1, 38, 68, 66, 1, 39, 69, 67, 1, 40, 79, 77, 1,
    41, 68, 66, 1, 42, 72, 70, 1, 43, 73, 71, 1, 44, 87, 85, 1, 45, 88, 82, 1, 46, 89, 83, 1,
    47, 93, 91, 1, 48, 72, 70, 1, 49, 72, 70, 1, 50, 73, 71, 1, 51, 101, 99, 1, 52, 102, 82,
    1, 53, 105, 97, 1, 54, 107, 74, 1, 55, 106, 75, 1, 56, 111, 109, 1, 57, 107, 74, 114,
    112, 110, 108, 106, 104, 102, 100, 98, 96, 94, 92, 90, 88, 86, 84, 82, 80, 78, 76, 74,
    72, 70, 68, 66, 64, 62, 60, 58, 56, 54, 52, 50, 48, 46, 44, 42, 40, 38, 36, 34, 32, 30,
    28, 26, 24, 22, 20, 18, 16, 14, 12, 10]

/-- Clean-room 2-bit sequential XOR-accumulator (`In = (x : Bits 2, clk : Bits 1)`,
`State = Bits 2`, `Out = Bits 2`): `next = st ^ x`, `out = st ^ x`. -/
def seqAccQSeq : QSeqModule (qpairTy 2 1) (.bits 2) (.bits 2) where
  name := "QuartzSeqAcc"
  initState := .det (t := .bits 2) 0#2
  step _ _ := .retFn "seq_acc" "si" fun si =>
    .letE "nxt" (.binop .xor (qfst (.var si)) (qfst (qsnd (.var si)))) fun nxt =>
    .ret (.binop .mkPair (.var nxt) (.var nxt))

theorem seqAccQSeq_wf : seqAccQSeq.Wf := by
  unfold QSeqModule.Wf seqAccQSeq qfst qsnd
  quartz_wf

/-- Structural sequential gate-level netlist matching `seqAccQSeq` (`PIs = clk, x[0], x[1]`,
flops `st[0], st[1]`, outputs `y = st ^ x`). -/
def seqAccElab : ElabNetlist :=
  let mkFlop (nm : String) (lane : Nat) (q d : NetId) : ElabFlop :=
    { instName := nm, laneIdx := lane, qId := q, dSig := .net d
    , enConds := []
    , rst := { kind := .none, sig? := none, active := true, resetVal := false }
    , rootClock := .net 0, clkPol := .posedge }
  { numNets := 7
  , piIds := #[0, 1, 2]
  , poSigs := #[.net 5, .net 6]
  , flops := #[mkFlop "u_f0" 0 3 5, mkFlop "u_f1" 1 4 6]
  , drivers :=
      [ { outId := 5, expr := .xor (.net 1) (.net 3) }
      , { outId := 6, expr := .xor (.net 2) (.net 4) } ] }

/-- Structural sequential Verilog-syntax module matching `seqAccElab`. -/
def seqAccNetMod : NetlistModule :=
  match parseModule (String.intercalate "\n" [
    "module seq_acc (",
    "  input clk,",
    "  input [0:1] x,",
    "  output [0:1] y",
    ");",
    "  wire [0:1] st;",
    "  XOR2 u_x0 (.A(x[0]), .B(st[0]), .Y(y[0]));",
    "  XOR2 u_x1 (.A(x[1]), .B(st[1]), .Y(y[1]));",
    "  DFF u_f0 (.CLK(clk), .D(y[0]), .Q(st[0]));",
    "  DFF u_f1 (.CLK(clk), .D(y[1]), .Q(st[1]));",
    "endmodule"
  ]) with
  | .ok m => m
  | .error _ => { name := "err" }

private def seqAccSpecLit : AigerSeq where
  I := 5
  L := 0
  O := 2
  A := 6
  latchNext := #[]
  latchReset := #[]
  outs := #[16, 22]
  ands := #[
    (4, 8), (5, 9), (13, 15), (6, 10), (7, 11), (19, 21)]

private def seqAccAigLit : Aig where
  A := 5
  nodes := #[(4, 8), (5, 9), (13, 15), (6, 10),
    (7, 11), (19, 21)]

private def seqAccSeqLit : AigerSeq where
  I := 3
  L := 2
  O := 2
  A := 6
  latchNext := #[16, 22]
  latchReset := #[LatchReset.zero, LatchReset.zero]
  outs := #[16, 22]
  ands := #[
    (4, 8), (5, 9), (13, 15), (6, 10), (7, 11), (19, 21)]

private def seqAccMiterLit : AigerSeq where
  I := 5
  L := 0
  O := 4
  A := 12
  latchNext := #[]
  latchReset := #[]
  outs := #[16, 22, 28, 34]
  ands := #[
    (4, 8), (5, 9), (13, 15), (6, 10), (7, 11), (19, 21), (4, 8), (5, 9), (25, 27), (6, 10),
    (7, 11), (31, 33)]

private def seqaccArtWords : List Nat := [827609665, 1, 2, 5, 4, 17, 12, 0, 12, 96, 2, 4, 6,
    8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 0, 1, 2, 3, 4, 14, 20, 26, 32, 1,
    5, 6, 2, 1, 6, 7, 3, 1, 7, 13, 11, 1, 8, 8, 4, 1, 9, 9, 5, 1, 10, 19, 17, 1, 11, 6, 2, 1,
    12, 7, 3, 1, 13, 25, 23, 1, 14, 8, 4, 1, 15, 9, 5, 1, 16, 31, 29, 32, 30, 28, 26, 24, 22,
    20, 18, 16, 14, 12, 10]

private def seqAccParsedMatchesElab : Bool :=
  match lowerNetlist seqAccNetMod genericCellLib with
  | .ok lc =>
    let p := fastMergeMiterProb lc.aig (lc.outLits.toList ++ lc.nextLits.toList)
      seqAccAigLit (#[16, 22].toList ++ #[16, 22].toList)
    lc.elabNet.piIds.size == 3 && lc.elabNet.flops.size == 2 && lc.elabNet.poSigs.size == 2 &&
      verifyCecFraig 64 p (autoFraigSteps p)
  | .error _ => false

#guard seqAccParsedMatchesElab

private theorem elabToAigerSeq_check (nl : ElabNetlist) (aig : Aig)
    (nextLits outLits : Array UInt32) (resets : Array LatchReset) (g : AigerSeq)
    (h : (match elabToAigerSeq nl aig nextLits outLits resets with
      | .ok g' => g' == g
      | .error _ => false) = true) :
    elabToAigerSeq nl aig nextLits outLits resets = .ok g := by
  cases he : elabToAigerSeq nl aig nextLits outLits resets with
  | error _ => simp [he] at h
  | ok g' =>
    simp only [he] at h
    rw [beq_iff_eq.mp h]

private theorem mul2_elab_wf : checkElabWf mul2Elab = true :=
  fastCheckElabWf_sound rfl

private theorem mul2_lower_ok :
    lowerElabToAig mul2Elab = .ok (mul2AigLit, #[], #[10, 22, 30, 32]) :=
  fastLowerElabToAig_eq (by decide) (checkLowerEq_sound (rfl : checkLowerEq
    (fastLowerElabToAig mul2Elab) mul2AigLit #[] #[10, 22, 30, 32] = true))

private theorem mul2_toSeq_ok :
    elabToAigerSeq mul2Elab mul2AigLit #[] #[10, 22, 30, 32] #[] = .ok mul2SeqLit :=
  elabToAigerSeq_check _ _ _ _ _ _ (by decide +kernel)

private theorem mul2_art_ok :
    LeanQbe.T.Examples.Arisca.checkWords false mul2SeqLit.toArisca mul2ArtWords = true := by
  decide +kernel

/-- End-to-end `<= std3` `AriscaBridge` unsigned 2×2 multiplier equivalence (`mul2QSpec` vs
structural `AND2`+`HA` netlist `mul2Elab` via `Arisca.checkWords`). -/
theorem quartzMul2_eq_netlist_of_arisca (x : (qpairTy 2 2).interp) (st : Bits mul2Elab.flops.size) :
    qtypeOfBits (.bits 4) (Bits.cast (by rfl : mul2Elab.poSigs.size = 4)
      (evalNetlistOut mul2Elab (Bits.cast (by rfl : (4 : Nat) = mul2Elab.piIds.size)
        (qtypeToBits (qpairTy 2 2) x)) st)) = mul2QSpec.eval x := by
  have hspec : ∀ a b : BitVec 2, mul2QSpec.eval (a, b) = evalMulBv false 2 2 4 a b :=
    fun a b => mulSpec_eq_evalMulBv 2 a b
  exact quartzMul_eq_elabNetlist_of_arisca false mul2QSpec (Or.inl rfl) hspec mul2_elab_wf rfl
    mul2_lower_ok mul2_toSeq_ok rfl rfl (ariscaProp_of_checkWords false mul2SeqLit mul2ArtWords
      mul2_art_ok) x st

private theorem mul4_elab_wf : checkElabWf mul4Elab = true :=
  fastCheckElabWf_sound rfl

set_option maxRecDepth 16384 in
private theorem mul4_lower_ok :
    lowerElabToAig mul4Elab = .ok (mul4AigLit, #[], #[18, 54, 118, 198, 212, 236, 260, 273]) :=
  fastLowerElabToAig_eq (by decide) (checkLowerEq_sound (rfl : checkLowerEq
    (fastLowerElabToAig mul4Elab) mul4AigLit #[] #[18, 54, 118, 198, 212, 236, 260, 273] = true))

private theorem mul4_toSeq_ok :
    elabToAigerSeq mul4Elab mul4AigLit #[] #[18, 54, 118, 198, 212, 236, 260, 273] #[] =
      .ok mul4SeqLit :=
  elabToAigerSeq_check _ _ _ _ _ _ (by decide +kernel)

private theorem mul4_art_ok :
    LeanQbe.T.Examples.Arisca.checkWords false mul4SeqLit.toArisca mul4ArtWords = true := by
  decide +kernel

/-- End-to-end `<= std3` `AriscaBridge` unsigned 4×4 multiplier equivalence (`mul4QSpec` vs
128-gate structural Braun array netlist `mul4Elab` via `Arisca.checkWords`). -/
theorem quartzMul4_eq_netlist_of_arisca (x : (qpairTy 4 4).interp) (st : Bits mul4Elab.flops.size) :
    qtypeOfBits (.bits 8) (Bits.cast (by rfl : mul4Elab.poSigs.size = 8)
      (evalNetlistOut mul4Elab (Bits.cast (by rfl : (8 : Nat) = mul4Elab.piIds.size)
        (qtypeToBits (qpairTy 4 4) x)) st)) = mul4QSpec.eval x := by
  have hspec : ∀ a b : BitVec 4, mul4QSpec.eval (a, b) = evalMulBv false 4 4 8 a b :=
    fun a b => mulSpec_eq_evalMulBv 4 a b
  exact quartzMul_eq_elabNetlist_of_arisca false mul4QSpec (Or.inl rfl) hspec mul4_elab_wf rfl
    mul4_lower_ok mul4_toSeq_ok rfl rfl (ariscaProp_of_checkWords false mul4SeqLit mul4ArtWords
      mul4_art_ok) x st

private theorem gf22_spec_compile :
    compileWordToAigSeq gf22QSpec.flatten = some gf22SpecLit :=
  fastCompileQFnsToAigSeq_eq gf22QSpec.body
    (checkAigSeqEq_sound (rfl : checkAigSeqEq
      (fastCompileQFnsToAigSeq gf22QSpec.body) gf22SpecLit = true))

private theorem gf22_elab_wf : checkElabWf gf22KaraElab = true :=
  fastCheckElabWf_sound rfl

private theorem gf22_lower_ok :
    lowerElabToAig gf22KaraElab = .ok (gf22ImplAigLit, #[], #[32, 38]) :=
  fastLowerElabToAig_eq (by decide) (checkLowerEq_sound (rfl : checkLowerEq
    (fastLowerElabToAig gf22KaraElab) gf22ImplAigLit #[] #[32, 38] = true))

private theorem gf22_toSeq_ok :
    elabToAigerSeq gf22KaraElab gf22ImplAigLit #[] #[32, 38] #[] = .ok gf22ImplSeqLit :=
  elabToAigerSeq_check _ _ _ _ _ _ (by decide +kernel)

private theorem gf22_miter_ok :
    buildAriscaMiterAiger gf22SpecLit gf22ImplSeqLit = some gf22MiterLit := by
  decide +kernel

private theorem gf22_art_ok :
    LeanQbe.T.Examples.Arisca.checkWordsMiter gf22MiterLit.toArisca gf22ArtWords = true := by
  decide +kernel

/-- End-to-end `<= std3` `AriscaBridge` `SPEC_MITER` (`spec = 2`) equivalence for GF($2^2$)
multiplication: direct Quartz polynomial spec vs structural Karatsuba netlist `gf22KaraElab`. -/
theorem quartzGf22_eq_netlist_of_ariscaMiter :
    ∃ (hIn : gf22KaraElab.piIds.size = (qpairTy 2 2).size)
      (hOut : gf22KaraElab.poSigs.size = (QType.bits 2).size),
      ∀ (x : (qpairTy 2 2).interp) (st : Bits gf22KaraElab.flops.size),
        qtypeOfBits (.bits 2) (Bits.cast hOut
          (evalNetlistOut gf22KaraElab (Bits.cast hIn.symm (qtypeToBits (qpairTy 2 2) x)) st)) =
          gf22QSpec.eval x :=
  quartzComb_eq_elabNetlist_of_ariscaMiter gf22QSpec gf22QSpec_wf (by decide) gf22_elab_wf rfl
    gf22_lower_ok gf22_spec_compile gf22_toSeq_ok gf22_miter_ok
    (ariscaPropMiter_of_checkWordsMiter gf22MiterLit gf22ArtWords gf22_art_ok)

private theorem rect23_spec_compile :
    compileWordToAigSeq rectMul23QSpec.flatten = some rect23SpecLit :=
  fastCompileQFnsToAigSeq_eq rectMul23QSpec.body
    (checkAigSeqEq_sound (rfl : checkAigSeqEq
      (fastCompileQFnsToAigSeq rectMul23QSpec.body) rect23SpecLit = true))

private theorem rect23_elab_wf : checkElabWf rectMul23Elab = true :=
  fastCheckElabWf_sound rfl

private theorem rect23_lower_ok :
    lowerElabToAig rectMul23Elab = .ok (rect23ImplAigLit, #[], #[12, 28, 42, 60, 62]) :=
  fastLowerElabToAig_eq (by decide) (checkLowerEq_sound (rfl : checkLowerEq
    (fastLowerElabToAig rectMul23Elab) rect23ImplAigLit #[] #[12, 28, 42, 60, 62] = true))

private theorem rect23_toSeq_ok :
    elabToAigerSeq rectMul23Elab rect23ImplAigLit #[] #[12, 28, 42, 60, 62] #[] =
      .ok rect23ImplSeqLit :=
  elabToAigerSeq_check _ _ _ _ _ _ (by decide +kernel)

private theorem rect23_miter_ok :
    buildAriscaMiterAiger rect23SpecLit rect23ImplSeqLit = some rect23MiterLit := by
  decide +kernel

private theorem rect23_art_ok :
    LeanQbe.T.Examples.Arisca.checkWordsMiter rect23MiterLit.toArisca rect23ArtWords = true := by
  decide +kernel

/-- End-to-end `<= std3` `AriscaBridge` `SPEC_MITER` equivalence for a non-square rectangular
`2 × 3 → 5` unsigned multiplier (`rectMul23QSpec` vs structural array netlist `rectMul23Elab`). -/
theorem quartzRectMul23_eq_netlist_of_ariscaMiter :
    ∃ (hIn : rectMul23Elab.piIds.size = (qpairTy 2 3).size)
      (hOut : rectMul23Elab.poSigs.size = (QType.bits 5).size),
      ∀ (x : (qpairTy 2 3).interp) (st : Bits rectMul23Elab.flops.size),
        qtypeOfBits (.bits 5) (Bits.cast hOut
          (evalNetlistOut rectMul23Elab (Bits.cast hIn.symm (qtypeToBits (qpairTy 2 3) x)) st)) =
          rectMul23QSpec.eval x :=
  quartzComb_eq_elabNetlist_of_ariscaMiter rectMul23QSpec rectMul23QSpec_wf (by decide)
    rect23_elab_wf rfl rect23_lower_ok rect23_spec_compile rect23_toSeq_ok rect23_miter_ok
    (ariscaPropMiter_of_checkWordsMiter rect23MiterLit rect23ArtWords rect23_art_ok)

private theorem seqAcc_spec_compile :
    compileWordToAigSeq (qseqOutConeComb seqAccQSeq).flatten = some seqAccSpecLit :=
  fastCompileQFnsToAigSeq_eq (qseqOutConeComb seqAccQSeq).body
    (checkAigSeqEq_sound (rfl : checkAigSeqEq
      (fastCompileQFnsToAigSeq (qseqOutConeComb seqAccQSeq).body) seqAccSpecLit = true))

private theorem seqAcc_elab_wf : checkElabWf seqAccElab = true :=
  fastCheckElabWf_sound rfl

private theorem seqAcc_lower_ok :
    lowerElabToAig seqAccElab = .ok (seqAccAigLit, #[16, 22], #[16, 22]) :=
  fastLowerElabToAig_eq (by decide) (checkLowerEq_sound (rfl : checkLowerEq
    (fastLowerElabToAig seqAccElab) seqAccAigLit #[16, 22] #[16, 22] = true))

private theorem seqAcc_toSeq_ok :
    elabToAigerSeq seqAccElab seqAccAigLit #[16, 22] #[16, 22] #[LatchReset.zero, LatchReset.zero] =
      .ok seqAccSeqLit :=
  elabToAigerSeq_check _ _ _ _ _ _ (by decide +kernel)

private theorem seqAcc_miter_ok :
    buildAriscaMiterAiger seqAccSpecLit (combOutConeAig seqAccSeqLit) = some seqAccMiterLit := by
  decide +kernel

private theorem seqAcc_art_ok :
    LeanQbe.T.Examples.Arisca.checkWordsMiter seqAccMiterLit.toArisca seqaccArtWords = true := by
  decide +kernel

/-- End-to-end `<= std3` `AriscaBridge` sequential output-cone bridge (`SPEC_MITER` on
`qseqOutConeComb seqAccQSeq` vs sequential netlist `seqAccElab`). -/
theorem quartzSeqAcc_outCone_eq_netlist_of_ariscaMiter :
    ∃ (hPiFlop : seqAccElab.piIds.size + seqAccElab.flops.size =
        (QType.bits 2).size + (qpairTy 2 1).size)
      (hOut : seqAccElab.poSigs.size = (QType.bits 2).size),
      ∀ (s : BitVec 2) (i : (qpairTy 2 1).interp)
        (inpBits : Bits seqAccElab.piIds.size) (stBits : Bits seqAccElab.flops.size),
        Bits.cast hPiFlop (appendBitsLoHi inpBits stBits) =
          qtypeToBits (.pair (.bits 2) (qpairTy 2 1)) (s, i) →
        qtypeOfBits (.bits 2) (Bits.cast hOut (evalNetlistOut seqAccElab inpBits stBits)) =
          ((seqAccQSeq.step QType.interp QType.interpFn).interp (s, i)).2 :=
  quartzSeq_outCone_eq_elabNetlist_of_ariscaMiter seqAccQSeq seqAccQSeq_wf (by decide)
    seqAcc_elab_wf seqAcc_lower_ok seqAcc_spec_compile seqAcc_toSeq_ok seqAcc_miter_ok
    (ariscaPropMiter_of_checkWordsMiter seqAccMiterLit seqaccArtWords seqAcc_art_ok)

/-! ## 2. `SelfCompBridge` Circuits (Masked Comb, CT Sequential Pipe, Leaky Negative) -/

/-- Constant-time masked combinational gadget (`In = (sec, pub)`, `Out = (sec_out, pub_out)`):
`pub_out = ((pub ^ sec) ^ sec) ^ 1#2` structurally uses `sec` while cancelling it bit-for-bit;
`sec_out = sec + pub` genuinely depends on `sec`. -/
def ctMaskComb : QCombModule (qpairTy 2 2) (qpairTy 2 2) where
  name := "QuartzCtMaskComb"
  body _ _ := .retFn "ct_mask_comb" "inp" fun inp =>
    .letE "sec" (qfst (.var inp)) fun sec =>
    .letE "pub" (qsnd (.var inp)) fun pub =>
    .letE "masked" (.binop .xor (.var pub) (.var sec)) fun masked =>
    .letE "unmasked" (.binop .xor (.var masked) (.var sec)) fun unmasked =>
    .letE "pubOut" (.binop .xor (.var unmasked) (.const (t := .bits 2) 1#2)) fun pubOut =>
    .letE "secOut" (.binop .add (.var sec) (.var pub)) fun secOut =>
    .ret (.binop .mkPair (.var secOut) (.var pubOut))

theorem ctMaskComb_wf : ctMaskComb.Wf := by
  unfold QCombModule.Wf ctMaskComb qfst qsnd
  quartz_wf

/-- Security partition marking low 2 bits (`pub`) public and high 2 bits (`sec`) secret. -/
def ctMaskPart : QCombSecPartition (qpairTy 2 2) (qpairTy 2 2) :=
  QCombSecPartition.ofMasks (fun i => decide (i.val < 2)) (fun j => decide (j.val < 2))

/-- Optimized unmasked structural gate-level netlist equivalent to `ctMaskComb`: computes
`pub_out = { pub[1], ~pub[0] }` without blinding shares, and `sec_out = sec + pub`. -/
def ctMaskElab : ElabNetlist :=
  -- PIs: 0=pub0, 1=pub1, 2=sec0, 3=sec1; POs: 4=pubOut0, 5=pubOut1, 6=secOut0, 7=secOut1
  { numNets := 9
  , piIds := #[0, 1, 2, 3]
  , poSigs := #[.net 4, .net 5, .net 6, .net 7]
  , flops := #[]
  , drivers :=
      [ { outId := 4, expr := .not (.net 0) }
      , { outId := 5, expr := .net 1 }
      , { outId := 6, expr := .xor (.net 2) (.net 0) }
      , { outId := 8, expr := .and (.net 2) (.net 0) }
      , { outId := 7, expr := .xor (.xor (.net 3) (.net 1)) (.net 8) } ] }

/-- Clean-room sequential constant-time masked pipeline:
`State = (sec_reg, pub_reg)` with `pub_reg` reset `0#2` and `sec_reg` unreset;
`pub_nxt = ((pub_reg ^ sec_in) ^ sec_in) ^ pub_in`, `sec_nxt = (sec_reg + sec_in) ^ pub_reg`. -/
def ctPipeSeq : QSeqModule (qpairTy 2 2) (qpairTy 2 2) (qpairTy 2 2) where
  name := "QuartzCtPipeSeq"
  initState := .pair (.undef (.bits 2)) (.det (t := .bits 2) 0#2)
  step _ _ := .retFn "ct_pipe_step" "si" fun si =>
    .letE "st" (qfst (.var si)) fun st =>
    .letE "inp" (qsnd (.var si)) fun inp =>
    .letE "sReg" (qfst (.var st)) fun sReg =>
    .letE "pReg" (qsnd (.var st)) fun pReg =>
    .letE "sIn" (qfst (.var inp)) fun sIn =>
    .letE "pIn" (qsnd (.var inp)) fun pIn =>
    .letE "m" (.binop .xor (.var pReg) (.var sIn)) fun m =>
    .letE "u" (.binop .xor (.var m) (.var sIn)) fun u =>
    .letE "pNxt" (.binop .xor (.var u) (.var pIn)) fun pNxt =>
    .letE "sNxt" (.binop .xor (.binop .add (.var sReg) (.var sIn)) (.var pReg)) fun sNxt =>
    .letE "sOut" (.binop .xor (.var sNxt) (.var sIn)) fun sOut =>
    .ret (.binop .mkPair (.binop .mkPair (.var sNxt) (.var pNxt))
      (.binop .mkPair (.var sOut) (.var pNxt)))

theorem ctPipeSeq_wf : ctPipeSeq.Wf := by
  unfold QSeqModule.Wf ctPipeSeq qfst qsnd
  quartz_wf

/-- Partition for `ctPipeSeq`: low 2 bits public in `In`/`State`/`Out`, high 2 bits secret. -/
def ctPipePart : QSeqSecPartition (qpairTy 2 2) (qpairTy 2 2) (qpairTy 2 2) where
  publicInMask i := decide (i.val < 2)
  secretInMask i := !decide (i.val < 2)
  publicOutMask j := decide (j.val < 2)
  pubRegMask r := decide (r.val < 2)

/-- Optimized sequential gate-level netlist equivalent to `ctPipeSeq` (without redundant
blinding shares). Flops `4..5 = pReg[0..1]`, `6..7 = sReg[0..1]`, PIs `0..1 = pIn`, `2..3 = sIn`. -/
def ctPipeElab : ElabNetlist :=
  -- POs: 8..9 = pOut (pNxt), 10..11 = sOut
  -- Nexts: 12..13 = pNxt, 14..15 = sNxt; carry: 16
  let mkFlop (nm : String) (lane : Nat) (q d : NetId) : ElabFlop :=
    { instName := nm, laneIdx := lane, qId := q, dSig := .net d
    , enConds := []
    , rst := { kind := .none, sig? := none, active := true, resetVal := false }
    , rootClock := .const false, clkPol := .posedge }
  { numNets := 17
  , piIds := #[0, 1, 2, 3]
  , poSigs := #[.net 8, .net 9, .net 10, .net 11]
  , flops :=
      #[ mkFlop "u_p0" 0 4 12
       , mkFlop "u_p1" 1 5 13
       , mkFlop "u_s0" 0 6 14
       , mkFlop "u_s1" 1 7 15 ]
  , drivers :=
      [ { outId := 12, expr := .xor (.net 4) (.net 0) }
      , { outId := 13, expr := .xor (.net 5) (.net 1) }
      , { outId := 8, expr := .net 12 }
      , { outId := 9, expr := .net 13 }
      , { outId := 14, expr := .xor (.xor (.net 6) (.net 2)) (.net 4) }
      , { outId := 16, expr := .and (.net 6) (.net 2) }
      , { outId := 15, expr := .xor (.xor (.xor (.net 7) (.net 3)) (.net 16)) (.net 5) }
      , { outId := 10, expr := .xor (.net 14) (.net 2) }
      , { outId := 11, expr := .xor (.net 15) (.net 3) } ] }

/-- Leaky combinational Quartz mux (negative test): leaks secret bits when `pub == 3#2`. -/
def leakyMuxComb : QCombModule (qpairTy 2 2) (.bits 2) where
  name := "QuartzLeakyMuxComb"
  body _ _ := .retFn "leaky_mux" "inp" fun inp =>
    .letE "sec" (qfst (.var inp)) fun sec =>
    .letE "pub" (qsnd (.var inp)) fun pub =>
    .ite (.binop .eqBits (.var pub) (.const (t := .bits 2) 3#2))
      (.ret (.var sec))
      (.ret (.var pub))

theorem leakyMuxComb_wf : leakyMuxComb.Wf := by
  unfold QCombModule.Wf leakyMuxComb qfst qsnd
  quartz_wf

/-- Partition for `leakyMuxComb`: `pub` is public input, full 2-bit output is observable. -/
def leakyMuxPart : QCombSecPartition (qpairTy 2 2) (.bits 2) :=
  QCombSecPartition.ofMasks (fun i => decide (i.val < 2)) (fun _ => true)

/-- Leaky sequential Quartz step (negative test): leaks secret into public register on
`pub == 3#2`. -/
def leakyStepSeq : QSeqModule (qpairTy 2 2) (.bits 2) (.bits 2) where
  name := "QuartzLeakyStepSeq"
  initState := .det (t := .bits 2) 0#2
  step _ _ := .retFn "leaky_step" "si" fun si =>
    .letE "st" (qfst (.var si)) fun st =>
    .letE "inp" (qsnd (.var si)) fun inp =>
    .letE "sec" (qfst (.var inp)) fun sec =>
    .letE "pub" (qsnd (.var inp)) fun pub =>
    .bind "v" (.ite (.binop .eqBits (.var pub) (.const (t := .bits 2) 3#2))
      (.ret (.var sec)) (.ret (.var pub))) fun v =>
    .letE "nxt" (.binop .xor (.var st) (.var v)) fun nxt =>
    .ret (.binop .mkPair (.var nxt) (.var nxt))

theorem leakyStepSeq_wf : leakyStepSeq.Wf := by
  unfold QSeqModule.Wf leakyStepSeq qfst qsnd
  quartz_wf

/-- Partition for `leakyStepSeq`: all state and output bits public, low 2 input bits public. -/
def leakyStepPart : QSeqSecPartition (qpairTy 2 2) (.bits 2) (.bits 2) where
  publicInMask i := decide (i.val < 2)
  secretInMask i := !decide (i.val < 2)
  publicOutMask _ := true
  pubRegMask _ := true

private def ctMaskGoldLit : AigerSeq where
  I := 4
  L := 0
  O := 4
  A := 25
  latchNext := #[]
  latchReset := #[]
  outs := #[27, 32, 38, 52]
  ands := #[
    (2, 6), (3, 7), (11, 13), (4, 8), (5, 9), (17, 19), (6, 14), (7, 15), (23, 25), (8, 20),
    (9, 21), (29, 31), (2, 6), (3, 7), (35, 37), (2, 6), (4, 8), (5, 9), (43, 45), (40, 46),
    (41, 47), (49, 51), (4, 8), (40, 46), (55, 57)]

private def ctMaskImplAigLit : Aig where
  A := 4
  nodes := #[(6, 2), (7, 3), (11, 13),
    (6, 2), (8, 4), (9, 5), (19, 21), (22, 16), (23, 17), (25, 27)]

private theorem ctMask_gold_compile :
    compileWordToAigSeq ctMaskComb.flatten = some ctMaskGoldLit :=
  fastCompileQFnsToAigSeq_eq ctMaskComb.body
    (checkAigSeqEq_sound (rfl : checkAigSeqEq
      (fastCompileQFnsToAigSeq ctMaskComb.body) ctMaskGoldLit = true))

private theorem ctMask_gold_cec_compile :
    compileWordToAigSeq (flattenQFns ctMaskComb.body) = some ctMaskGoldLit :=
  ctMask_gold_compile

private theorem ctMask_elab_wf : checkElabWf ctMaskElab = true :=
  fastCheckElabWf_sound rfl

private theorem ctMask_lower_ok :
    lowerElabToAig ctMaskElab = .ok (ctMaskImplAigLit, #[], #[3, 4, 14, 28]) :=
  fastLowerElabToAig_eq (by decide) (checkLowerEq_sound (rfl : checkLowerEq
    (fastLowerElabToAig ctMaskElab) ctMaskImplAigLit #[] #[3, 4, 14, 28] = true))

private def ctPipeGoldLit : AigerSeq where
  I := 4
  L := 4
  O := 4
  A := 43
  latchNext := #[46, 52, 84, 90]
  latchReset := (flattenQSeq ctPipeSeq).latchReset
  outs := #[46, 52, 96, 102]
  ands := #[
    (6, 10), (7, 11), (19, 21), (8, 12), (9, 13), (25, 27), (6, 22), (7, 23), (31, 33),
    (8, 28), (9, 29), (37, 39), (2, 34), (3, 35), (43, 45), (4, 40), (5, 41), (49, 51),
    (6, 14), (7, 15), (55, 57), (6, 14), (8, 16), (9, 17), (63, 65), (60, 66), (61, 67),
    (69, 71), (8, 16), (60, 66), (75, 77), (10, 58), (11, 59), (81, 83), (12, 72), (13, 73),
    (87, 89), (6, 84), (7, 85), (93, 95), (8, 90), (9, 91), (99, 101)]

private def ctPipeImplAigLit : Aig where
  A := 8
  nodes := #[(10, 2), (11, 3), (19, 21),
    (12, 4), (13, 5), (25, 27), (14, 6), (15, 7), (31, 33), (34, 10), (35, 11), (37, 39),
    (14, 6), (16, 8), (17, 9), (45, 47), (48, 42), (49, 43), (51, 53), (54, 12), (55, 13),
    (57, 59), (40, 6), (41, 7), (63, 65), (60, 8), (61, 9), (69, 71)]

private theorem ctPipe_compile_seq :
    compileWordToAigSeq (flattenQSeq ctPipeSeq) = some ctPipeGoldLit :=
  fastCompileQSeqToAigSeq_eq ctPipeSeq
    (checkAigSeqEq_sound (rfl : checkAigSeqEq
      (fastCompileQSeqToAigSeq ctPipeSeq) ctPipeGoldLit = true))

private theorem ctPipe_elab_wf : checkElabWf ctPipeElab = true :=
  fastCheckElabWf_sound rfl

private theorem ctPipe_lower_ok :
    lowerElabToAig ctPipeElab =
      .ok (ctPipeImplAigLit, #[22, 28, 40, 60], #[22, 28, 66, 72]) :=
  fastLowerElabToAig_eq (by decide) (checkLowerEq_sound (rfl : checkLowerEq
    (fastLowerElabToAig ctPipeElab) ctPipeImplAigLit
      #[22, 28, 40, 60] #[22, 28, 66, 72] = true))

private def ctPipeUnr2Lit : AigerSeq where
  I := 12
  L := 0
  O := 8
  A := 86
  latchNext := #[]
  latchReset := #[]
  outs := #[140, 146, 190, 196, 54, 60, 104, 110]
  ands := #[
    (14, 18), (15, 19), (27, 29), (16, 20), (17, 21), (33, 35), (14, 30), (15, 31), (39, 41),
    (16, 36), (17, 37), (45, 47), (10, 42), (11, 43), (51, 53), (12, 48), (13, 49), (57, 59),
    (14, 22), (15, 23), (63, 65), (14, 22), (16, 24), (17, 25), (71, 73), (68, 74), (69, 75),
    (77, 79), (16, 24), (68, 74), (83, 85), (18, 66), (19, 67), (89, 91), (20, 80), (21, 81),
    (95, 97), (14, 92), (15, 93), (101, 103), (16, 98), (17, 99), (107, 109), (6, 54),
    (7, 55), (113, 115), (8, 60), (9, 61), (119, 121), (6, 116), (7, 117), (125, 127),
    (8, 122), (9, 123), (131, 133), (2, 128), (3, 129), (137, 139), (4, 134), (5, 135),
    (143, 145), (6, 92), (7, 93), (149, 151), (6, 92), (8, 98), (9, 99), (157, 159),
    (154, 160), (155, 161), (163, 165), (8, 98), (154, 160), (169, 171), (54, 152),
    (55, 153), (175, 177), (60, 166), (61, 167), (181, 183), (6, 178), (7, 179), (187, 189),
    (8, 184), (9, 185), (193, 195)]

private theorem ctPipeUnr2_compile :
    compileWordToAigSeq (qseqUnrollComb ctPipeSeq 2).flatten = some ctPipeUnr2Lit :=
  fastCompileQFnsToAigSeq_eq (qseqUnrollComb ctPipeSeq 2).body
    (checkAigSeqEq_sound (rfl : checkAigSeqEq
      (fastCompileQFnsToAigSeq (qseqUnrollComb ctPipeSeq 2).body) ctPipeUnr2Lit = true))

private def leakyMuxGoldLit : AigerSeq where
  I := 4
  L := 0
  O := 2
  A := 7
  latchNext := #[]
  latchReset := #[]
  outs := #[17, 23]
  ands := #[
    (2, 4), (6, 10), (2, 11), (13, 15), (8, 10), (4, 11), (19, 21)]

private theorem leakyMux_compile :
    compileWordToAigSeq leakyMuxComb.flatten = some leakyMuxGoldLit :=
  fastCompileQFnsToAigSeq_eq leakyMuxComb.body
    (checkAigSeqEq_sound (rfl : checkAigSeqEq
      (fastCompileQFnsToAigSeq leakyMuxComb.body) leakyMuxGoldLit = true))

private def leakyStepGoldLit : AigerSeq where
  I := 4
  L := 2
  O := 2
  A := 13
  latchNext := #[32, 38]
  latchReset := (flattenQSeq leakyStepSeq).latchReset
  outs := #[32, 38]
  ands := #[
    (2, 4), (6, 14), (2, 15), (17, 19), (8, 14), (4, 15), (23, 25), (10, 21), (11, 20),
    (29, 31), (12, 27), (13, 26), (35, 37)]

private theorem leakyStep_compile :
    compileWordToAigSeq (flattenQSeq leakyStepSeq) = some leakyStepGoldLit :=
  fastCompileQSeqToAigSeq_eq leakyStepSeq
    (checkAigSeqEq_sound (rfl : checkAigSeqEq
      (fastCompileQSeqToAigSeq leakyStepSeq) leakyStepGoldLit = true))

/-! ## 3. `SelfCompBridge` Positive Proofs (Comb, Sequential, `K`-Step, Inv, `QuartzCec`) -/

private def ctMaskFraigSteps : List FraigStep := [
  .strash 8 [0, 0, 0, 0, 0, 0, 0, 0],
  .equivSat 16 20 [9, 10, 11, 16],
  .strash 3 [0, 0, 0],
  .equivSat 19 26 [12, 13, 14, 19],
  .strash 22 [0, 9, 10, 11, 9, 12, 13, 14, 0, 0, 0, 12, 21, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  .equivSat 41 52 [25, 26, 27, 32],
  .strash 1 [0],
  .equivSat 42 34 [9, 10, 11, 15, 17, 25, 26, 27, 31, 33],
  .strash 2 [0, 0],
  .equivSat 44 58 [28, 29, 30, 35],
  .strash 1 [0],
  .equivSat 45 40 [12, 13, 14, 18, 20, 28, 29, 30, 34, 36],
  .strash 20 [25, 26, 27, 25, 28, 29, 30, 0, 0, 0, 28, 37, 0, 0, 0, 0, 0, 0, 0, 0],
  .outputSat [] ]

private def ctMaskCecSteps : List FraigStep := [
  .strash 8 [0, 0, 0, 0, 0, 0, 0, 0],
  .equivSat 12 12 [5, 6, 7, 12],
  .strash 3 [0, 0, 0],
  .equivSat 15 18 [8, 9, 10, 15],
  .strash 24 [0, 5, 6, 7, 5, 8, 9, 10, 0, 0, 0, 8, 17, 0, 5, 6, 7, 5, 8, 9, 10, 17, 18, 19],
  .outputSat [5, 6, 7, 8, 9, 10, 11, 13, 14, 16, 21, 22, 23, 24, 25, 26, 27] ]

private def ctPipeFraigSteps : List FraigStep := [
  .strash 8 [0, 0, 0, 0, 0, 0, 0, 0],
  .equivSat 24 36 [17, 18, 19, 24],
  .strash 3 [0, 0, 0],
  .equivSat 27 42 [20, 21, 22, 27],
  .strash 40 [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 35, 0, 0, 0, 0, 0, 0, 38, 41, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  .equivSat 67 116 [57, 58, 59, 64],
  .strash 1 [0],
  .equivSat 68 50 [17, 18, 19, 23, 25, 57, 58, 59, 63, 65],
  .strash 2 [0, 0],
  .equivSat 70 122 [60, 61, 62, 67],
  .strash 1 [0],
  .equivSat 71 56 [20, 21, 22, 26, 28, 60, 61, 62, 66, 68],
  .strash 42 [29, 30, 31, 32, 33, 34, 0, 0, 0, 69, 0, 0, 0, 0, 0, 0, 72, 75, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  .outputSat [] ]

private def ctPipeInvFraigSteps : List FraigStep := [
  .strash 8 [0, 0, 0, 0, 0, 0, 0, 0],
  .equivSat 24 36 [17, 18, 19, 24],
  .strash 3 [0, 0, 0],
  .equivSat 27 42 [20, 21, 22, 27],
  .strash 40 [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 35, 0, 0, 0, 0, 0, 0, 38, 41, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  .equivSat 67 116 [57, 58, 59, 64],
  .strash 1 [0],
  .equivSat 68 50 [17, 18, 19, 23, 25, 57, 58, 59, 63, 65],
  .strash 2 [0, 0],
  .equivSat 70 122 [60, 61, 62, 67],
  .strash 1 [0],
  .equivSat 71 56 [20, 21, 22, 26, 28, 60, 61, 62, 66, 68],
  .strash 44 [29, 30, 31, 32, 33, 34, 0, 0, 0, 69, 0, 0, 0, 0, 0, 0, 72, 75, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  .outputSat [] ]

private def ctPipeUnr2FraigSteps : List FraigStep := [
  .strash 8 [0, 0, 0, 0, 0, 0, 0, 0],
  .equivSat 32 52 [25, 26, 27, 32],
  .strash 3 [0, 0, 0],
  .equivSat 35 58 [28, 29, 30, 35],
  .strash 40 [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 43, 0, 0, 0, 0, 0, 0, 46, 49, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  .equivSat 75 132 [25, 26, 27, 31, 33, 37, 38, 39, 65, 66, 67, 72],
  .strash 1 [0],
  .equivSat 76 78 [25, 26, 27, 31, 33, 37, 38, 39, 65, 66, 67, 71, 73],
  .strash 2 [0, 0],
  .equivSat 78 138 [28, 29, 30, 34, 36, 40, 41, 42, 68, 69, 70, 75],
  .strash 1 [0],
  .equivSat 79 84 [28, 29, 30, 34, 36, 40, 41, 42, 68, 69, 70, 74, 76],
  .strash 39 [0, 0, 0, 0, 0, 0, 0, 0, 0, 83, 0, 0, 0, 0, 0, 0, 86, 89, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  .equivSat 118 212 [105, 106, 107, 112],
  .strash 1 [0],
  .equivSat 119 66 [25, 26, 27, 31, 33, 105, 106, 107, 111, 113],
  .strash 2 [0, 0],
  .equivSat 121 218 [108, 109, 110, 115],
  .strash 1 [0],
  .equivSat 122 72 [28, 29, 30, 34, 36, 108, 109, 110, 114, 116],
  .strash 39 [37, 38, 39, 40, 41, 42, 0, 0, 0, 117, 0, 0, 0, 0, 0, 0, 120, 123, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  .equivSat 161 280 [25, 26, 27, 31, 33, 37, 38, 39, 139, 140, 141, 146],
  .strash 1 [0],
  .equivSat 162 78 [25, 26, 27, 31, 33, 37, 38, 39, 139, 140, 141, 145, 147],
  .strash 2 [0, 0],
  .equivSat 164 286 [28, 29, 30, 34, 36, 40, 41, 42, 142, 143, 144, 149],
  .strash 1 [0],
  .equivSat 165 84 [28, 29, 30, 34, 36, 40, 41, 42, 142, 143, 144, 148, 150],
  .strash 42 [77, 78, 79, 80, 81, 82, 0, 0, 0, 151, 0, 0, 0, 0, 0, 0, 154, 157, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  .outputSat [] ]

private def ctPipeCecSteps : List FraigStep := [
  .strash 8 [0, 0, 0, 0, 0, 0, 0, 0],
  .equivSat 16 20 [9, 10, 11, 16],
  .strash 3 [0, 0, 0],
  .equivSat 19 26 [12, 13, 14, 19],
  .strash 33 [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 27, 0, 0, 0, 0, 0, 0, 30, 33, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0],
  .equivSat 52 42 [9, 10, 11, 15, 17, 21, 49],
  .strash 1 [0],
  .equivSat 53 44 [9, 10, 11, 15, 17, 22, 50],
  .strash 2 [23, 0],
  .equivSat 55 48 [12, 13, 14, 18, 20, 24, 51],
  .strash 1 [0],
  .equivSat 56 50 [12, 13, 14, 18, 20, 25, 52],
  .strash 23 [26, 27, 28, 29, 37, 38, 39, 27, 30, 31, 32, 33, 34, 35, 40, 41, 42, 43, 44, 45,
    46, 47, 48],
  .outputSat [] ]

private def ctPipeTrivialAig : Aig where
  A := 4 + 4
  nodes := #[]

private def ctPipeTrivialInv : InvAig (flattenQSeq ctPipeSeq).toSeqCircuit (fun _ _ => True) where
  aig := ctPipeTrivialAig
  wf := aigWf_of_checkAigWf (by decide)
  atoms_ok := rfl
  invLit := 1
  invLit_wf := by decide
  inv_ok := fun _ _ => by simp [ctPipeTrivialAig, Aig.evalLit_one]

/-- Combinational constant-time proof (`<= std3`) for `ctMaskComb`: blinding shares cancel so
public outputs are independent of secret inputs. -/
theorem ctMask_ct :
    QuartzCombAgreeNonInterference ctMaskComb ctMaskPart ∧
      QuartzCombNonInterference ctMaskComb ctMaskPart :=
  let h := qcomb_ct_of_fraig ctMaskComb ctMaskComb_wf ctMask_gold_compile ctMaskPart
    (by decide) (by decide) 256 ctMaskFraigSteps (by decide)
  ⟨h.2.1, h.2.2 rfl⟩

/-- Combinational `QuartzCec` + `SelfCompBridge` constant-time inheritance (`<= std3`) for the
optimized gate-level netlist `ctMaskElab`. -/
theorem ctMask_elab_ct :
    ∃ (hIn : ctMaskElab.piIds.size = (qpairTy 2 2).size)
      (hOut : ctMaskElab.poSigs.size = (qpairTy 2 2).size),
      QuartzCombAgreeNonInterference ctMaskComb ctMaskPart ∧
      QuartzCombNonInterference ctMaskComb ctMaskPart ∧
      NetlistCombNonInterference ctMaskElab ctMaskPart hIn hOut :=
  ⟨rfl, rfl, elabNetlist_ct_of_quartzCec ctMaskComb ctMaskComb_wf rfl rfl ctMaskPart
    ctMask_gold_compile (by decide) (by decide) 256 ctMaskFraigSteps (by decide)
    ctMask_gold_cec_compile ctMask_elab_wf ctMask_lower_ok rfl rfl rfl (by decide)
    256 ctMaskCecSteps (by decide +kernel)⟩

/-- Direct combinational equality transfer (`elabNetlist_ct_of_combEq`, `<= std3`) onto
`ctMaskElab`. -/
theorem ctMask_elab_combEq_ct :
    ∃ (hIn : ctMaskElab.piIds.size = (qpairTy 2 2).size)
      (hOut : ctMaskElab.poSigs.size = (qpairTy 2 2).size),
      NetlistCombNonInterference ctMaskElab ctMaskPart hIn hOut :=
  ⟨rfl, rfl, elabNetlist_ct_of_combEq ctMaskComb ctMaskPart rfl rfl ctMask_ct.1 rfl rfl
    (quartzComb_eq_netlist ctMaskComb.body ctMaskComb_wf ctMask_gold_cec_compile ctMask_elab_wf
      ctMask_lower_ok rfl rfl rfl (by decide) 256 ctMaskCecSteps (by decide +kernel))⟩

/-- Unbounded sequential constant-time proof (`<= std3`) for `ctPipeSeq`. -/
theorem ctPipe_seq_ct :
    QuartzNonInterference ctPipeSeq ctPipePart.toQSecPartition ∧
      QuartzSeqTraceNonInterference ctPipeSeq ctPipePart :=
  let h := qseq_ct_of_fraig ctPipeSeq ctPipeSeq_wf ctPipe_compile_seq ctPipePart
    (by decide) (by decide +kernel) 256 ctPipeFraigSteps (by decide +kernel)
  ⟨h.2.1, h.2.2 rfl⟩

set_option maxRecDepth 4096 in
/-- Finite `K = 2` step unrolled sequential constant-time proof (`<= std3`) for `ctPipeSeq`. -/
theorem ctPipe_kstep_ct : QuartzSeqTraceNonInterferenceK ctPipeSeq ctPipePart 2 :=
  (qseq_ct_kstep_of_unroll ctPipeSeq ctPipeSeq_wf 2 ctPipeUnr2_compile ctPipePart (by decide)
    (verifyCecFraig_sound (probWf_of_checkCecProbWf (by decide +kernel))
      (by decide +kernel : verifyCecFraig 256 (cecProbOfMiter (selfCompMiter
        (qcombToSeqAig (qseqUnrollComb ctPipeSeq 2) (qseqUnrollComb_wf ctPipeSeq ctPipeSeq_wf 2)
          ctPipeUnr2_compile (qseqUnrollPartition ctPipePart 2))))
        ctPipeUnr2FraigSteps = true))).2 rfl

set_option maxRecDepth 4096 in
/-- Inductive sequential constant-time proof with relational `InvAig` (`<= std3`) for
`ctPipeSeq`. -/
theorem ctPipe_inv_ct :
    TraceNonInterferenceWithInv (flattenQSeq ctPipeSeq).toSeqCircuit
        (ctPipePart.toQSecPartition.toSecPartition ctPipeSeq) (fun _ _ => True) ∧
      QuartzSeqTraceNonInterferenceWithInv ctPipeSeq ctPipePart (fun _ _ => True) :=
  qseq_ct_with_inv_of_miterEquiv ctPipeSeq ctPipeSeq_wf ctPipe_compile_seq ctPipePart
    ctPipeTrivialInv (by decide)
    (verifyCecFraig_sound (probWf_of_checkCecProbWf (by decide +kernel))
      (by decide +kernel : verifyCecFraig 256 (cecProbOfMiter (selfCompMiterWithInv
        (qseqToSeqAig ctPipeSeq ctPipeSeq_wf ctPipe_compile_seq ctPipePart) ctPipeTrivialInv))
        ctPipeInvFraigSteps = true))

/-- Sequential `QuartzCec` + `SelfCompBridge` constant-time inheritance (`<= std3`) onto the
optimized gate-level sequential circuit of `ctPipeElab`. -/
theorem ctPipe_elab_seq_ct :
    let circ := mkElabSeqCircuit ctPipeElab ctPipeImplAigLit #[22, 28, 40, 60] #[22, 28, 66, 72]
    ∃ (hIn : ctPipeElab.piIds.size = (qpairTy 2 2).size)
      (hReg : ctPipeElab.flops.size = (qpairTy 2 2).size)
      (hOut : ctPipeElab.poSigs.size = (qpairTy 2 2).size),
      NetlistSeqTraceNonInterference circ ctPipePart ctPipeSeq hIn hReg hOut ∧
        ∃ hRegTE : (flattenQSeq ctPipeSeq).toSeqCircuit.nReg = circ.nReg,
          TraceNonInterference (withQuartzReset ctPipeSeq circ hRegTE)
            (ctPipePart.toCircuitSecPartition (withQuartzReset ctPipeSeq circ hRegTE)
              hIn hReg hOut) :=
  ⟨rfl, rfl, rfl, elabNetlist_seqCT_of_quartzCec ctPipeSeq ctPipeSeq_wf rfl ctPipePart
    ctPipe_compile_seq (by decide) (by decide +kernel) 256 ctPipeFraigSteps (by decide +kernel)
    ctPipe_compile_seq ctPipe_elab_wf ctPipe_lower_ok rfl rfl rfl rfl rfl (by decide)
    256 ctPipeCecSteps (by decide +kernel)⟩

/-! ## 4. Negative Secret-Leak Witnesses (`<= std3`) -/

private def leakyMuxCexVals : List Bool :=
  [true, true, true, false, false, false, false, false]

private def leakyStepCexVals : List Bool :=
  [true, true, true, false, false, false, false, false, false, false, false, false]

/-- Negative combinational self-composition check (`<= std3`): `leakyMuxComb` fails
self-composition, yielding a `SelfCompLeak`, falsifying `QuartzCombAgreeNonInterference`, and
exhibiting concrete public-agreeing inputs that produce distinct observable outputs. -/
theorem leakyMux_not_ct :
    Nonempty (SelfCompLeak leakyMuxComb.flatten.toSeqCircuit
        (leakyMuxPart.toSecPartition leakyMuxComb)) ∧
      ¬ QuartzCombAgreeNonInterference leakyMuxComb leakyMuxPart ∧
      (∃ x0 x1 : (qpairTy 2 2).interp,
        leakyMuxPart.agreeOnPubIn x0 x1 ∧
          leakyMuxPart.maskPubOut (leakyMuxComb.eval x0) ≠
            leakyMuxPart.maskPubOut (leakyMuxComb.eval x1)) :=
  let h := qcomb_leak_of_checkMiterCexBool leakyMuxComb leakyMuxComb_wf leakyMux_compile
    leakyMuxPart (by decide) leakyMuxCexVals (by decide)
  ⟨h.1, h.2.1 rfl, h.2.2 rfl rfl⟩

/-- Negative merged-input constant-time refutation (`<= std3`) for `leakyMuxComb`. -/
theorem leakyMux_not_combNI : ¬ QuartzCombNonInterference leakyMuxComb leakyMuxPart := by
  have hCov : leakyMuxPart.coversInputs := fun i => by
    dsimp [leakyMuxPart, QCombSecPartition.ofMasks]
    cases decide (i.val < 2) <;> simp
  exact (qcomb_leak_of_selfCompMiter_cex leakyMuxComb leakyMuxComb_wf leakyMux_compile
    leakyMuxPart (by decide)
    (checkMiterCexBool_sound _ leakyMuxCexVals (by decide))).2.2.2.2 rfl rfl hCov

/-- Negative sequential self-composition leak witness (`<= std3`) for `leakyStepSeq`. -/
theorem leakyStep_leak :
    Nonempty (SelfCompLeak (flattenQSeq leakyStepSeq).toSeqCircuit
      (leakyStepPart.toQSecPartition.toSecPartition leakyStepSeq)) :=
  qseq_leak_of_selfCompMiter_cex leakyStepSeq leakyStepSeq_wf leakyStep_compile leakyStepPart
    (by decide) (checkMiterCexBool_sound _ leakyStepCexVals (by decide))

/-- Explicit semantic trace refutation (`<= std3`) confirming `leakyStepSeq` violates
`QuartzSeqTraceNonInterference` when `pub = 3#2`. -/
theorem leakyStep_not_seqTraceNI : ¬ QuartzSeqTraceNonInterference leakyStepSeq leakyStepPart := by
  intro hNI
  have hs0 : leakyStepSeq.initState.matchesState 0#2 := by
    simp [leakyStepSeq, QResetTree.matchesState]
  have hEq := hNI.2 1 0#2 0#2 hs0 hs0 (AgreeOn.refl _ _)
    (fun _ => (0#2, 3#2)) (fun _ => (0#2, 0#2)) (fun _ => (1#2, 0#2)) 0 (Nat.zero_lt_one)
  have hFalse : (leakyStepPart.maskPubOut (leakyStepSeq.outAt 0#2
        (fun _ => leakyStepPart.toCombPartition.mergeInputs (0#2, 3#2) (0#2, 0#2)) 0) ==
      leakyStepPart.maskPubOut (leakyStepSeq.outAt 0#2
        (fun _ => leakyStepPart.toCombPartition.mergeInputs (0#2, 3#2) (1#2, 0#2)) 0)) = true :=
    beq_iff_eq.mpr hEq
  revert hFalse
  decide +kernel

end

/-! ## 5. Kernel Axiom Audits (`#assert_std3`) -/

#assert_std3 LeanQbe.T.Examples.Quartz.Backend.quartzMul_eq_aiger_of_arisca
#assert_std3 LeanQbe.T.Examples.Quartz.Backend.quartzMul_eq_aiger_of_checkWords
#assert_std3 LeanQbe.T.Examples.Quartz.Backend.quartzMul_eq_elabNetlist_of_arisca
#assert_std3 LeanQbe.T.Examples.Quartz.Backend.quartzMul_eq_loweredNetlist_of_arisca
#assert_std3 LeanQbe.T.Examples.Quartz.Backend.quartzComb_eq_aiger_of_ariscaMiter
#assert_std3 LeanQbe.T.Examples.Quartz.Backend.quartzComb_eq_elabNetlist_of_ariscaMiter
#assert_std3 LeanQbe.T.Examples.Quartz.Backend.quartzComb_eq_loweredNetlist_of_ariscaMiter
#assert_std3 LeanQbe.T.Examples.Quartz.Backend.quartzSeq_outCone_eq_elabNetlist_of_ariscaMiter
#assert_std3 LeanQbe.T.Examples.Quartz.Backend.quartzSeq_outCone_eq_loweredNetlist_of_ariscaMiter
#assert_std3 quartzSeq_nextStateCone_eq_loweredNetlist_of_ariscaMiter

#assert_std3 LeanQbe.T.Examples.Quartz.Backend.qcomb_ct_of_selfCompMiter
#assert_std3 LeanQbe.T.Examples.Quartz.Backend.qcomb_ct_of_fraig
#assert_std3 LeanQbe.T.Examples.Quartz.Backend.qseq_ct_of_fraig
#assert_std3 LeanQbe.T.Examples.Quartz.Backend.qseq_ct_with_inv_of_miterEquiv
#assert_std3 LeanQbe.T.Examples.Quartz.Backend.qseq_ct_kstep_of_unroll
#assert_std3 LeanQbe.T.Examples.Quartz.Backend.qcomb_leak_of_selfCompMiter_cex
#assert_std3 LeanQbe.T.Examples.Quartz.Backend.qcomb_leak_of_checkMiterCexBool
#assert_std3 LeanQbe.T.Examples.Quartz.Backend.qseq_leak_of_selfCompMiter_cex
#assert_std3 LeanQbe.T.Examples.Quartz.Backend.qseq_leak_of_selfCompMiterWithInv_cex
#assert_std3 LeanQbe.T.Examples.Quartz.Backend.elabNetlist_ct_of_combEq
#assert_std3 LeanQbe.T.Examples.Quartz.Backend.elabNetlist_ct_of_quartzCec
#assert_std3 LeanQbe.T.Examples.Quartz.Backend.loweredNetlist_ct_of_quartzCec
#assert_std3 LeanQbe.T.Examples.Quartz.Backend.seqCircuit_traceNI_of_traceEquiv
#assert_std3 LeanQbe.T.Examples.Quartz.Backend.elabNetlist_seqCT_of_quartzCec
#assert_std3 LeanQbe.T.Examples.Quartz.Backend.loweredNetlist_seqCT_of_quartzCec

#assert_std3 quartzMul2_eq_netlist_of_arisca
#assert_std3 quartzMul4_eq_netlist_of_arisca
#assert_std3 quartzGf22_eq_netlist_of_ariscaMiter
#assert_std3 quartzRectMul23_eq_netlist_of_ariscaMiter
#assert_std3 quartzSeqAcc_outCone_eq_netlist_of_ariscaMiter
#assert_std3 ctMask_ct
#assert_std3 ctMask_elab_ct
#assert_std3 ctMask_elab_combEq_ct
#assert_std3 ctPipe_seq_ct
#assert_std3 ctPipe_kstep_ct
#assert_std3 ctPipe_inv_ct
#assert_std3 ctPipe_elab_seq_ct
#assert_std3 leakyMux_not_ct
#assert_std3 leakyMux_not_combNI
#assert_std3 leakyStep_leak
#assert_std3 leakyStep_not_seqTraceNI

end LeanQbeTest.T.Quartz.AriscaSelfCompBridgeTest
