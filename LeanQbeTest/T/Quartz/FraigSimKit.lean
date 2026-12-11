/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cec.BvFraigVerify
public import LeanQbe.T.Examples.Cec.Ref.Wire
public import LeanQbe.T.Examples.Bitblast.Ref.BVProg

/-!
# Shared Kernel-Reducible FRAIG Simulation Witness Kit (`LeanQbeTest.T.Quartz.FraigSimKit`)

Simulation-guided `.equivSat` FRAIG witness builder shared by
`LeanQbeTest.T.Quartz.EndToEndCecTest` and `LeanQbeTest.T.Quartz.AriscaSelfCompBridgeTest`.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.Quartz.FraigSimKit

open LeanQbe.T.Examples.Bitblast.Ref.BVProg (BinTree)
open LeanQbe.T.Examples.Cec
open LeanQbe.T.Examples.Cec.Ref

/-- Base 32-bit simulation seed words for primary inputs `0..15`. -/
@[expose] public def piSimBase : Nat → UInt32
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

/-- Deterministic 32-bit simulation pattern for primary input `i`. -/
@[expose] public def piSimPattern (i : Nat) : UInt32 :=
  let b := piSimBase (i % 16)
  let s := UInt32.ofNat ((i / 16) * 7 + (i % 5))
  (b <<< (s &&& 15)) ^^^ (b >>> ((32 - s) &&& 15)) ^^^
    UInt32.ofNat (i * 2654435761 % 65536)

/-- Look up the 32-bit simulation signature of AIG node `nd`. -/
@[expose] public def evalSimNode (nPi : Nat) (sim : BinTree UInt32) (nd : Nat) : UInt32 :=
  if nd == 0 then 0
  else if nd ≤ nPi then piSimPattern nd
  else (sim.get? nd).getD 0

/-- Evaluate the 32-bit simulation signature of AIG literal `l`. -/
@[expose] public def evalSimLit (nPi : Nat) (sim : BinTree UInt32) (l : UInt32) : UInt32 :=
  let v := evalSimNode nPi sim (l >>> 1).toNat
  if (l &&& 1) == 0 then v else ~~~v

/-- Breadth-first fanin cone expansion up to depth `d`. -/
@[expose] public def expandBfsCone (nPi : Nat) (ng : BinTree (UInt32 × UInt32)) :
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

/-- Attempt bounded-cone DPLL equivalence proof merging `nid` with `refLit`. -/
@[expose] public def tryEquivMerge (fuel nPi nc : Nat) (ng : BinTree (UInt32 × UInt32))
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

/-- Flush pending structural-hashing hints into a `.strash` `FraigStep`. -/
@[expose] public def flushStrashStep (hintsRev : List Nat) (stepsRev : List FraigStep) :
    List FraigStep :=
  match hintsRev with
  | [] => stepsRev
  | _ => .strash hintsRev.length hintsRev.reverse :: stepsRev

/-- Simulation-guided FRAIG sweep emitting `.strash` and `.equivSat` steps. -/
@[expose] public def autoFraigSweep (fuel nPi mergeDepth : Nat) :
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
      autoFraigSweep fuel nPi mergeDepth (cur + 1) rest nc ng (subst.insert cur 0)
        sim seen simClasses (0 :: hintsRev) stepsRev
    else if lhs == 1 then
      autoFraigSweep fuel nPi mergeDepth (cur + 1) rest nc ng (subst.insert cur rhs)
        sim seen simClasses (0 :: hintsRev) stepsRev
    else if rhs == 1 then
      autoFraigSweep fuel nPi mergeDepth (cur + 1) rest nc ng (subst.insert cur lhs)
        sim seen simClasses (0 :: hintsRev) stepsRev
    else if lhs == rhs then
      autoFraigSweep fuel nPi mergeDepth (cur + 1) rest nc ng (subst.insert cur lhs)
        sim seen simClasses (0 :: hintsRev) stepsRev
    else if lhs == (rhs ^^^ 1) then
      autoFraigSweep fuel nPi mergeDepth (cur + 1) rest nc ng (subst.insert cur 0)
        sim seen simClasses (0 :: hintsRev) stepsRev
    else
      let pair := if lhs > rhs then (rhs, lhs) else (lhs, rhs)
      match seen.find? (fun p => p.1 == pair) with
      | some (_, hid) =>
        autoFraigSweep fuel nPi mergeDepth (cur + 1) rest nc ng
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
          (tryEquivMerge fuel nPi nc' ng' nid refLit mergeDepth).map fun cone => (refLit, cone)
        match merged? with
        | some (refLit, cone) =>
          let steps1 := flushStrashStep (0 :: hintsRev) stepsRev
          let steps2 := .equivSat cur refLit cone :: steps1
          autoFraigSweep fuel nPi mergeDepth (cur + 1) rest nc' ng' (subst.insert cur refLit)
            sim' seen' simClasses [] steps2
        | none =>
          let simClasses' := (canon, nid) :: simClasses
          autoFraigSweep fuel nPi mergeDepth (cur + 1) rest nc' ng'
            (subst.insert cur (UInt32.ofNat (2 * nid))) sim' seen' simClasses'
            (0 :: hintsRev) stepsRev

/-- Simulation-guided `.equivSat` FRAIG witness builder for a `CecProb`. -/
@[expose] public def autoFraigSteps (prob : CecProb) (fuel : Nat := 64)
    (mergeDepth : Nat := 8) : List FraigStep :=
  let nPi := prob.orig.A
  let gs := prob.orig.nodes.toList
  let (steps, ng, nc, subst) := autoFraigSweep fuel nPi mergeDepth (nPi + 1) gs 0
    .empty .empty .empty [] [] [] []
  match fraigFoldMiterOuts nPi ng nc subst 0 prob.outs with
  | none => []
  | some (ng', nc', root) =>
    let cone :=
      if root == 0 then []
      else
        let vis := expandBfsCone nPi ng' (nc' + 1) [(root >>> 1).toNat] []
        (List.range' (nPi + 1) nc').filter vis.contains
    steps ++ [.outputSat cone]

end LeanQbeTest.T.Quartz.FraigSimKit
