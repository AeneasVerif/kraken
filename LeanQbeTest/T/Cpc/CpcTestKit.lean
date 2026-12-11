/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cpc.Wire.Format
public import LeanQbe.T.Examples.Cpc.Wire.Opcodes
public import LeanQbe.T.Examples.Cpc.Wire.EncodeProb

/-!
# Shared CPC Wire Test Builders (`LeanQbeTest.T.Cpc.CpcTestKit`)

Canonical `mkStep`, `mkRareStep`, `mkProb`, `mkProbWithRom`, `mkCert`, and `emptyCert`
helpers shared across the `LeanQbeTest/T/Cpc/` test suites.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.Cpc.CpcTestKit

open LeanQbe.T.Examples.Cpc.Wire

/-- Build a `StepRec` with derived `nPrem`/`nArg` header counts. -/
public abbrev mkStep (op : StepOp) (concl : TermId)
    (prems : Array FactId := #[]) (args : Array UInt32 := #[])
    (flags : UInt16 := stepFlagNone) : StepRec :=
  { header := { opc := op.toUInt16, flags, concl,
                nPrem := UInt32.ofNat prems.size, nArg := UInt32.ofNat args.size },
    prems, args }

/-- Build a `.rare` `StepRec` prepending `ruleId` before `hints`. -/
public abbrev mkRareStep (concl : TermId) (ruleId : UInt32)
    (prems : Array FactId := #[]) (hints : Array UInt32 := #[])
    (flags : UInt16 := stepFlagNone) : StepRec :=
  mkStep .rare concl prems (#[ruleId] ++ hints) flags

/-- Build a `Prob` with consistent section counts and derived `probBytes`. -/
public abbrev mkProb (sorts : Array SortRec) (syms : Array SymRec) (nodes : Array NodeRec)
    (pool : Array UInt32 := #[]) (lits : Array UInt64 := #[])
    (asserts : Array TermId := #[]) (lemmas : Array TermId := #[])
    (dt : Array UInt32 := #[]) (romBytes : UInt32 := 0) : Prob :=
  let hdr0 : ProbHeader :=
    { magic := probMagic, version := formatVersion,
      nSorts := UInt32.ofNat sorts.size, nSyms := UInt32.ofNat syms.size,
      nNodes := UInt32.ofNat nodes.size, nPool := UInt32.ofNat pool.size,
      nLit := UInt32.ofNat lits.size, nAsserts := UInt32.ofNat asserts.size,
      nLemmas := UInt32.ofNat lemmas.size, nDt := UInt32.ofNat dt.size,
      probBytes := 0, romBytes }
  { header := { hdr0 with probBytes := UInt32.ofNat hdr0.layout.totalBytes },
    sorts, syms, nodes, pool, lits, asserts, lemmas, dt }

/-- Build a `Prob` and its serialized `PROB ‖ ROM` byte buffer. -/
public abbrev mkProbWithRom (sorts : Array SortRec) (syms : Array SymRec)
    (nodes : Array NodeRec) (pool : Array UInt32 := #[]) (lits : Array UInt64 := #[])
    (asserts : Array TermId := #[]) (lemmas : Array TermId := #[])
    (rom : List UInt8 := []) : Prob × ByteArray :=
  let p := mkProb sorts syms nodes pool lits asserts lemmas #[] (UInt32.ofNat rom.length)
  (p, ByteArray.mk (p.toBytes ++ rom).toArray)

/-- Build a `Cert` with derived `stepWords` and section counts. -/
public abbrev mkCert (steps : Array StepRec) (maxDepth : UInt32 := 4)
    (sortsX : Array SortRec := #[]) (symsX : Array SymRec := #[])
    (nodesX : Array NodeRec := #[]) (poolX : Array UInt32 := #[])
    (litsX : Array UInt64 := #[]) (scratchBytes : UInt32 := 0)
    (aux : List UInt8 := []) : Cert :=
  let stepWords : Nat := steps.foldl (fun acc s => acc + 4 + s.prems.size + s.args.size) 0
  let hdr : CertHeader :=
    { magic := certMagic, version := formatVersion,
      nSortsX := UInt32.ofNat sortsX.size, nSymsX := UInt32.ofNat symsX.size,
      nNodesX := UInt32.ofNat nodesX.size, nPoolX := UInt32.ofNat poolX.size,
      nLitX := UInt32.ofNat litsX.size, nSteps := UInt32.ofNat steps.size,
      stepWords := UInt32.ofNat stepWords, maxDepth,
      scratchBytes, auxBytes := UInt32.ofNat aux.length }
  { header := hdr, sortsX, symsX, nodesX, poolX, litsX, steps, aux }

/-- Empty `Cert` with zero steps and `maxDepth = 0`. -/
public abbrev emptyCert : Cert :=
  mkCert #[] (maxDepth := 0)

end LeanQbeTest.T.Cpc.CpcTestKit
