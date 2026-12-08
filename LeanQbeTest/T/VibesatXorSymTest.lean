/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Examples.Vibesat.Sym.Linked
import LeanQbe.T.Examples.Vibesat.Xor.Linked
import LeanQbe.T.PrintCpp
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Examples.Vibesat.Sym.Linked
meta import LeanQbe.T.Examples.Vibesat.Xor.Linked
meta import LeanQbe.T.PrintCpp
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# End-to-End `VXG2` ($\mathbb{F}_2$ / Watched-Gauss) & `VSB1` (BreakID Symmetry) Tests
(`VibesatXorSymTest`)

Verifies:
1. Freestanding C++20 `wasm32` lowering, acyclicity, linkability, `ppTModule` C++ emission, and
   `FastInterp.Verified6` compilation for both `VSB1` and `VXG2` (valid and hostile Wasm guests).
2. End-to-end `FastInterp.runFastInterp` execution on:
   - `VSB1`: Pigeonhole (`PHP(4,3)`, `PHP(5,4)` UNSAT; `PHP(3,3)` SAT), symmetric graph coloring
     (`K_4` + pendant 3-coloring), symmetric bit-slice circuit, and hostile Wasm SFI fallback,
     with concrete DPLL decision-node speedup assertions.
   - `VXG2`: 6-var Tseitin parity ring (`rc == 20` certified UNSAT), width-5 (`k = 5`) XOR system
     (`rc == 20` certified UNSAT), **subsumption-tolerant** vivified/unit-shortened XOR system
     (`rc == 20` certified UNSAT), satisfiable crypto-XOR + CNF hybrid (`rc == 1` with derived
     units/clauses), and hostile Wasm SFI fallback (`rc == 1` with uncorrupted formula).
3. Kernel `#print axioms` audit (`<= std3`: `propext`, `Classical.choice`, `Quot.sound`).
-/

set_option autoImplicit false

namespace LeanQbeTest.T.VibesatXorSymTest

open LeanQbe.T
open LeanQbe.T.Wasm
open LeanQbe.T.PrintCpp
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Vibesat.Ref
open LeanQbe.T.Examples.Vibesat.Xor
open LeanQbe.T.Examples.Vibesat.Sym

/-! ## 1. Pipeline, Linkability, `ppTModule` & `Verified6` Compilation Guards -/

#guard match validSymBreakLoweredRes with
  | .ok (wm, qm) =>
    let linked := vsb1LinkedModOf qm.fns
    validateModule wm && checkVsb1GuestLinkable wm qm.fns &&
    linked.checkAcyclic && linked.externs.isEmpty && linked.exits.isEmpty &&
    (ppTModule linked).isOk
  | .error _ => false

#guard match hostileSymBreakLoweredRes with
  | .ok (wm, qm) =>
    let linked := vsb1LinkedModOf qm.fns
    validateModule wm && checkVsb1GuestLinkable wm qm.fns &&
    linked.checkAcyclic && linked.externs.isEmpty && linked.exits.isEmpty
  | .error _ => false

#guard vsb1HostMod.checkAcyclic && (ppTModule vsb1HostMod).isOk

#guard match validVxg2LoweredRes with
  | .ok (wm, qm) =>
    let linked := vxg2LinkedModOf qm.fns
    validateModule wm && checkVxg2GuestLinkable wm qm.fns &&
    linked.checkAcyclic && linked.externs.isEmpty && linked.exits.isEmpty &&
    (ppTModule linked).isOk
  | .error _ => false

#guard match hostileVxg2LoweredRes with
  | .ok (wm, qm) =>
    let linked := vxg2LinkedModOf qm.fns
    validateModule wm && checkVxg2GuestLinkable wm qm.fns &&
    linked.checkAcyclic && linked.externs.isEmpty && linked.exits.isEmpty
  | .error _ => false

#guard vxg2HostMod.checkAcyclic && (ppTModule vxg2HostMod).isOk

/-! ## 2. Reference Pure DPLL + BCP Decision Counter & Formula Generators -/

/-- Reference literal status under partial assignment `asgn` (`0` = unassigned, `1` = true,
`2` = false). Returns `some true` if satisfied, `some false` if falsified, `none` if open. -/
private def evalLitPartial (asgn : Array UInt8) (l : Nat) : Option Bool :=
  let v := l / 2
  let st := (asgn[v]?).getD 0
  if st == 0 then none
  else
    let val := st == 1
    some (if l % 2 == 0 then val else !val)

/-- Exhaustive unit propagation (`BCP`) to fixpoint. Returns `none` on conflict. -/
private partial def bcpFixpoint (cls : List (List Nat)) (asgn : Array UInt8) :
    Option (Array UInt8 × Bool) := Id.run do
  let mut a := asgn
  let mut changed := true
  while changed do
    changed := false
    for c in cls do
      let mut sat := false
      let mut openLit : Option Nat := none
      let mut openCnt : Nat := 0
      for l in c do
        match evalLitPartial a l with
        | some true => sat := true; break
        | some false => pure ()
        | none =>
          if openLit != some l then
            openLit := some l
            openCnt := openCnt + 1
      if !sat then
        if openCnt == 0 then
          return none
        else if openCnt == 1 then
          if let some ul := openLit then
            let v := ul / 2
            let st : UInt8 := if ul % 2 == 0 then 1 else 2
            if v < a.size then
              a := a.set! v st
              changed := true
  let mut allSat := true
  for c in cls do
    if !(c.any fun l => evalLitPartial a l == some true) then
      allSat := false
      break
  return some (a, allSat)

/-- Pure reference DPLL solver returning `(isSat, decisionBranches)`. -/
private partial def dpllCountAux (nv : Nat) (cls : List (List Nat)) (asgn : Array UInt8) :
    Bool × Nat :=
  match bcpFixpoint cls asgn with
  | none => (false, 0)
  | some (_, true) => (true, 0)
  | some (a1, false) =>
    match (List.range nv).find? (fun v => (a1[v]?).getD 0 == 0) with
    | none => (false, 0)
    | some v =>
      let (sT, nT) := dpllCountAux nv cls (a1.set! v 1)
      if sT then (true, 1 + nT)
      else
        let (sF, nF) := dpllCountAux nv cls (a1.set! v 2)
        (sF, 1 + nT + nF)

private def dpllCount (nv : Nat) (cls : List (List Nat)) : Bool × Nat :=
  dpllCountAux nv cls (Array.replicate nv 0)

/-- Execute a `Verified6` bundle via `Pack64` (`runFastInterpPacked`) on `CNF1` `(nv, cls)`. -/
private def runVibesatPacked (V : FastInterp.Verified6)
    (hPre : V.Pre = fun _ _ _ => True) (pp : FastInterp.PackedProg)
    (nv : Nat) (cls : List (List Nat)) : Option (UInt64 × ByteArray) :=
  let bs1 := encodeCnf1Bytes nv cls
  let bs2 := ByteArray.empty
  let n : Nat := 2097152
  if hFit : bs1.size + bs2.size + n < USize.size then
    some (FastInterp.runFastInterpPacked V pp bs1 bs2 n (hPre ▸ trivial) hFit)
  else
    none

/-- Execute a `Verified6` bundle directly via `FastInterp.runFastInterp` on `CNF1` `(nv, cls)`. -/
private def runVibesatDirect (V : FastInterp.Verified6)
    (hPre : V.Pre = fun _ _ _ => True)
    (nv : Nat) (cls : List (List Nat)) : Option (UInt64 × ByteArray) :=
  let bs1 := encodeCnf1Bytes nv cls
  let bs2 := ByteArray.empty
  let n : Nat := 2097152
  if hFit : bs1.size + bs2.size + n < USize.size then
    some (FastInterp.runFastInterp V bs1 bs2 n (hPre ▸ trivial) hFit)
  else
    none

/-- Pigeonhole principle `PHP(pigeons, holes)` over `pigeons * holes` variables. -/
private def phpClauses (pigeons holes : Nat) : List (List Nat) :=
  let alo := (List.range pigeons).map fun i =>
    (List.range holes).map fun h => 2 * (i * holes + h)
  let amo := (List.range holes).flatMap fun h =>
    (List.range pigeons).flatMap fun i =>
      ((List.range pigeons).filter (fun j => i < j)).map fun j =>
        [2 * (i * holes + h) + 1, 2 * (j * holes + h) + 1]
  alo ++ amo

/-- Graph `k`-coloring clauses for `nVerts` vertices and undirected edge list `edges`. -/
private def graphColorClauses (nVerts nColors : Nat) (edges : List (Nat × Nat)) :
    List (List Nat) :=
  let alo := (List.range nVerts).map fun u =>
    (List.range nColors).map fun c => 2 * (u * nColors + c)
  let edgeCls := edges.flatMap fun (u, v) =>
    (List.range nColors).map fun c =>
      [2 * (u * nColors + c) + 1, 2 * (v * nColors + c) + 1]
  alo ++ edgeCls

/-- Symmetric 2-slice Tseitin AND-XOR bit-circuit (6 vars: slice A `x2 ↔ x0 ∧ x1`, slice B
`x5 ↔ x3 ∧ x4`, output `x2 ⊕ x5 = 1`, SAT). -/
private def symBitSliceClauses : List (List Nat) :=
  [ [1, 3, 4], [0, 5], [2, 5],
    [7, 9, 10], [6, 11], [8, 11],
    [4, 10], [5, 11] ]

/-- Canonical `2^(k-1)` CNF parity clauses for `⊕_{v ∈ vs} v = rhs`. -/
private def encodeXorClauses (vs : List Nat) (rhs : Bool) : List (List Nat) :=
  ((List.range (2 ^ vs.length)).filter (fun m => maskParity vs.length m == !rhs)).map
    (fun m => xorMaskClause vs m)

/-! ## 3. `VSB1` End-to-End `FastInterp` Benchmarks & Hostile Wasm SFI Checks -/

private def k4PendantEdges : List (Nat × Nat) :=
  [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3), (0, 4), (1, 4)]

-- Consolidated `VSB1` compilation (once!) + `FastInterp` (`runFastInterp` & `Pack64`) benchmarks:
-- 1. `PHP(4, 3)` (UNSAT): emits SBPs and reduces DPLL search nodes.
-- 2. `PHP(5, 4)` (UNSAT): achieves > 3x exponential DPLL search-tree reduction!
-- 3. `PHP(3, 3)` (SAT): emits SBPs while preserving satisfiability (tested via `runFastInterp`).
-- 4. Symmetric `K_4` + pendant 3-coloring (15 vars, UNSAT): vertex + color orbits broken cleanly.
-- 5. Symmetric 2-slice bit-circuit (6 vars, SAT): slice swap symmetry broken while preserving SAT.
-- 6. Hostile `VSB1` Wasm guest: C0 verifier rejects bad certificate and preserves original `CNF1`.
#guard
  match validVsb1Verified6?, hostileVsb1Verified6? with
  | .ok ⟨V, hP⟩, .ok ⟨Vh, hPh⟩ =>
    let pp := V.pack64
    let ppH := Vh.pack64
    let okPhp43 := match runVibesatPacked V hP pp 12 (phpClauses 4 3) with
      | some (rc, outBa) =>
        rc == 1 &&
        match decodeCnf1Bytes? outBa with
        | some (outNv, outCls) =>
          let (satIn, nodesIn) := dpllCount 12 (phpClauses 4 3)
          let (satOut, nodesOut) := dpllCount outNv outCls
          outCls.length > (phpClauses 4 3).length && !satIn && !satOut && nodesOut < nodesIn
        | none => false
      | none => false
    let okPhp54 := match runVibesatPacked V hP pp 20 (phpClauses 5 4) with
      | some (rc, outBa) =>
        rc == 1 &&
        match decodeCnf1Bytes? outBa with
        | some (outNv, outCls) =>
          let (satIn, nodesIn) := dpllCount 20 (phpClauses 5 4)
          let (satOut, nodesOut) := dpllCount outNv outCls
          outCls.length > (phpClauses 5 4).length && !satIn && !satOut && nodesOut * 3 < nodesIn
        | none => false
      | none => false
    let okPhp33 := match runVibesatDirect V hP 9 (phpClauses 3 3) with
      | some (rc, outBa) =>
        rc == 1 &&
        match decodeCnf1Bytes? outBa with
        | some (outNv, outCls) =>
          outCls.length > (phpClauses 3 3).length && (dpllCount outNv outCls).1 == true
        | none => false
      | none => false
    let k4Cls := graphColorClauses 5 3 k4PendantEdges
    let okK4 := match runVibesatPacked V hP pp 15 k4Cls with
      | some (rc, outBa) =>
        rc == 1 &&
        match decodeCnf1Bytes? outBa with
        | some (outNv, outCls) =>
          let (satIn, nodesIn) := dpllCount 15 k4Cls
          let (satOut, nodesOut) := dpllCount outNv outCls
          outCls.length > k4Cls.length && !satIn && !satOut && nodesOut < nodesIn
        | none => false
      | none => false
    let okSlice := match runVibesatPacked V hP pp 6 symBitSliceClauses with
      | some (rc, outBa) =>
        rc == 1 &&
        match decodeCnf1Bytes? outBa with
        | some (outNv, outCls) =>
          outCls.length > symBitSliceClauses.length && (dpllCount outNv outCls).1 == true
        | none => false
      | none => false
    let okHostile := match runVibesatPacked Vh hPh ppH 12 (phpClauses 4 3) with
      | some (rc, outBa) => rc == 1 && decodeCnf1Bytes? outBa == some (12, phpClauses 4 3)
      | none => false
    okPhp43 && okPhp54 && okPhp33 && okK4 && okSlice && okHostile
  | _, _ => false

/-! ## 4. `VXG2` End-to-End `FastInterp` Benchmarks & Hostile Wasm SFI Checks -/

private def tseitinParityRing6 : List (List Nat) :=
  encodeXorClauses [0, 1, 2] true ++
  encodeXorClauses [2, 3, 4] true ++
  encodeXorClauses [4, 5, 0] true ++
  encodeXorClauses [1, 3, 5] false

private def width5XorUnsat : List (List Nat) :=
  encodeXorClauses [0, 1, 2, 3, 4] true ++
  encodeXorClauses [0, 1, 2] false ++
  encodeXorClauses [3, 4] false

private def subsumedXorUnsat : List (List Nat) :=
  let base3 := encodeXorClauses [0, 1, 2] true
  let vivified3 := match base3 with
    | (_ :: l1 :: l2 :: _) :: rest => [l1, l2] :: rest
    | _ => base3
  vivified3 ++ encodeXorClauses [1, 2, 3] true ++ encodeXorClauses [0, 3] true

private def satCryptoXorHybrid : List (List Nat) :=
  encodeXorClauses [0, 1, 2] true ++
  encodeXorClauses [1, 2, 3] false ++
  [[0], [6, 8]]

#guard (dpllCount 6 tseitinParityRing6).1 == false
#guard (dpllCount 5 width5XorUnsat).1 == false
#guard (dpllCount 4 subsumedXorUnsat).1 == false
#guard (dpllCount 5 satCryptoXorHybrid).1 == true

-- Consolidated `VXG2` compilation (once!) + `FastInterp` (`runFastInterp` & `Pack64`) benchmarks:
-- 1. 6-var Tseitin parity ring (`0 = 1` over GF(2), UNSAT) -> direct `rc == 20` (`runFastInterp`).
-- 2. Width-5 (`k = 5 <= 6`) XOR system (UNSAT) -> direct `rc == 20` certified UNSAT!
-- 3. Subsumption-tolerant vivified/shortened XOR system (UNSAT) -> direct `rc == 20` UNSAT!
-- 4. Satisfiable crypto-XOR + CNF hybrid (5 vars, SAT) -> `rc == 1`, units/clauses derived!
-- 5. Hostile `VXG2` Wasm guest: C0 verifier rejects bad certificate (`rc == 1`, never false `20`!).
#guard
  match validVxg2Verified6?, hostileVxg2Verified6? with
  | .ok ⟨V, hP⟩, .ok ⟨Vh, hPh⟩ =>
    let pp := V.pack64
    let ppH := Vh.pack64
    let okRing := match runVibesatDirect V hP 6 tseitinParityRing6 with
      | some (rc, _) => rc == 20
      | none => false
    let okW5 := match runVibesatPacked V hP pp 5 width5XorUnsat with
      | some (rc, _) => rc == 20
      | none => false
    let okSub := match runVibesatPacked V hP pp 4 subsumedXorUnsat with
      | some (rc, _) => rc == 20
      | none => false
    let okSat := match runVibesatPacked V hP pp 5 satCryptoXorHybrid with
      | some (rc, outBa) =>
        rc == 1 &&
        match decodeCnf1Bytes? outBa with
        | some (outNv, outCls) =>
          outNv == 5 && outCls.length > satCryptoXorHybrid.length &&
          (dpllCount 5 outCls).1 == true
        | none => false
      | none => false
    let okHostile := match runVibesatPacked Vh hPh ppH 6 tseitinParityRing6 with
      | some (rc, outBa) => rc == 1 && decodeCnf1Bytes? outBa == some (6, tseitinParityRing6)
      | none => false
    okRing && okW5 && okSub && okSat && okHostile
  | _, _ => false

end LeanQbeTest.T.VibesatXorSymTest

/-! ## 5. Kernel `#print axioms` Audit (`<= std3`) -/

#assert_std3 LeanQbe.T.Examples.Vibesat.Sym.vsb1HostMod_ok
#assert_std3 LeanQbe.T.Examples.Vibesat.Sym.validVsb1LinkedMod_ok
#assert_std3 LeanQbe.T.Examples.Vibesat.Sym.hostileVsb1LinkedMod_ok
#assert_std3 LeanQbe.T.Examples.Vibesat.Xor.vxg2HostMod_ok
#assert_std3 LeanQbe.T.Examples.Vibesat.Xor.validVxg2LinkedMod_ok
#assert_std3 LeanQbe.T.Examples.Vibesat.Xor.hostileVxg2LinkedMod_ok
#eval LeanQbeTest.T.Common.AxiomAudit.checkAllowedAxioms [
  ``LeanQbe.T.Examples.Vibesat.Sym.vsb1_runFastInterp_equisat,
  ``LeanQbe.T.Examples.Vibesat.Xor.vxg2_runFastInterp_sound]
