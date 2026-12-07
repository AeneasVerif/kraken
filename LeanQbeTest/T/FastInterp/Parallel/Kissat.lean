/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.FastInterp.ParallelCompile
import LeanQbe.T.FastInterp.Entry
import LeanQbe.T.FastInterp.SlotAllocLemmas
import LeanQbe.T.Examples.FastInterp.KissatFiPrepass
import LeanQbe.T.Examples.FastInterp.Kit
import LeanQbe.T.Examples.FastInterp.KitLemmas
meta import LeanQbe.T.FastInterp.ParallelCompile
meta import LeanQbe.T.FastInterp.Entry
meta import LeanQbe.T.FastInterp.SlotAllocLemmas
meta import LeanQbe.T.Examples.FastInterp.KissatFiPrepass
meta import LeanQbe.T.Examples.FastInterp.Kit
meta import LeanQbe.T.Examples.FastInterp.KitLemmas
meta import LeanQbe.T.Examples.Kissat.Proofs.Full

/-!
# FastInterp Parallel Compilation `419`-Fn Kissat Tests (`Parallel.Kissat`)

Sharded from `FastInterpParallelTest` (Section 3): live differential equality and execution on
`419`-fn `kissatFiMod` + `kissatFiPlan` (`Prog` bit-identity + `sat3` SAT model re-check +
`php(3,2)` UNSAT `rc = 20`).
-/

set_option autoImplicit false

namespace LeanQbeTest.T.FastInterp.Parallel.Kissat

open LeanQbe.T
open LeanQbe.T.FastInterp
open LeanQbe.T.Examples.FastInterp
open LeanQbe.T.Examples.Kissat.Src.Full (kissatModule)
open LeanQbe.T.Examples.Kissat.Proofs.Full

private def extractKissatModelFromMem (len1 len2 : Nat) (mem' : ByteArray) : ByteArray :=
  let workOff := fiInnerWorkPtrNat len1 len2
  if workOff + 2376 > mem'.size then
    ByteArray.empty
  else
    let workPtr := UInt64.ofNat workOff
    let mv := (fiReadU64LEBA mem' (workOff + 2304)).toNat
    let valsPtr := fiReadU64LEBA mem' (workOff + 2368)
    if mv == 0 || valsPtr < workPtr then
      ByteArray.empty
    else
      let valsOff := (valsPtr - workPtr).toNat
      let start := workOff + valsOff
      let stop := start + 2 * mv
      if stop ≤ mem'.size then mem'.extract start stop else ByteArray.empty

private def sat3DimacsStr : String :=
  "p cnf 3 3\n1 2 0\n-1 3 0\n-2 -3 0\n"

private def mkPhpDimacs (pigeons holes : Nat) : String :=
  let nvars := pigeons * holes
  let atLeastOne : List String :=
    (List.range pigeons).map fun i =>
      let lits := (List.range holes).map fun j => s!"{i * holes + j + 1}"
      String.intercalate " " lits ++ " 0"
  let atMostOne : List String :=
    (List.range holes).flatMap fun j =>
      (List.range pigeons).flatMap fun i1 =>
        (List.range pigeons).filterMap fun i2 =>
          if i1 < i2 then
            some s!"-{i1 * holes + j + 1} -{i2 * holes + j + 1} 0"
          else none
  let cls := atLeastOne ++ atMostOne
  s!"p cnf {nvars} {cls.length}\n" ++ String.intercalate "\n" cls ++ "\n"

#guard
  let Mser := fiPrepass kissatFiPlan kissatFiMod
  let Mpar := fiPrepassPar kissatFiPlan kissatFiMod defaultParWorkers defaultParThreshold
  let sameMeta :=
    Mpar.fns.length == kissatModule.fns.length + 1 &&
    Mpar.fns.length == Mser.fns.length &&
    Mpar.fns.map Fn.name == Mser.fns.map Fn.name
  match hC : compilePar Mpar defaultParWorkers defaultParThreshold,
      FastInterp.compile Mser with
  | .ok p0Par, .ok p0Ser =>
    let p1Par := slotAllocPar p0Par defaultParWorkers defaultParThreshold
    let p1Ser := FastInterp.slotAlloc p0Ser
    let p2Par := fusePar p1Par defaultParWorkers defaultParThreshold
    let p2Ser := FastInterp.fuse p1Ser
    let eqProgs := p0Par == p0Ser && p1Par == p1Ser && p2Par == p2Ser &&
      p0Par.code.size == 108077 && p1Par.code.size == 91675 && p2Par.code.size == 62351
    have hM' : Mpar = fiPrepass kissatFiPlan kissatFiMod :=
      fiPrepassPar_eq kissatFiPlan kissatFiMod defaultParWorkers defaultParThreshold
    have hCSeq : FastInterp.compile Mpar = .ok p0Par :=
      (compilePar_eq Mpar defaultParWorkers defaultParThreshold).symm.trans hC
    let V0 := kissatFiOptDual_verified6_of hM' hCSeq
    let V1 := V0.slotAllocWith p1Par (slotAllocPar_eq V0.P defaultParWorkers defaultParThreshold)
    let V2 := V1.fuseWith p2Par (fusePar_eq V1.P defaultParWorkers defaultParThreshold)
    let workLen := 1024 * 1024
    let fuel : UInt64 := 100000000
    let satCnf := sat3DimacsStr.toUTF8
    let satBs1 := kissatFiInput1 fuel satCnf
    let unsatCnf := (mkPhpDimacs 3 2).toUTF8
    let unsatBs1 := kissatFiInput1 fuel unsatCnf
    let satOk :=
      if hSat : satBs1.size + ByteArray.empty.size + workLen < USize.size then
        runFastInterpWith V2 satBs1 ByteArray.empty workLen trivial hSat fun rc mem' =>
          rc == 10 && kissatFiRecheckModelBA satCnf (extractKissatModelFromMem satBs1.size 0 mem')
      else false
    let unsatOk :=
      if hUn : unsatBs1.size + ByteArray.empty.size + workLen < USize.size then
        runFastInterpRc V2 unsatBs1 ByteArray.empty workLen trivial hUn == 20
      else false
    sameMeta && eqProgs && satOk && unsatOk
  | _, _ => false

end LeanQbeTest.T.FastInterp.Parallel.Kissat
