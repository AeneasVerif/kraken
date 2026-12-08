/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Examples.Cpc.Wire.Format
import LeanQbe.T.Examples.Cpc.Wire.Opcodes
import LeanQbe.T.Examples.Cpc.Audit
meta import LeanQbe.T.Examples.Cpc.Wire.Format
meta import LeanQbe.T.Examples.Cpc.Wire.Opcodes
meta import LeanQbe.T.Examples.Cpc.Audit

/-!
# CPC Phase 0.0 Scaffold Tests (`LeanQbeTest.T.Cpc.ScaffoldTest`)

Executable `#guard` regression suite for `CPC1` 16-byte record layouts, header word counts,
8-byte alignment, tag & opcode round-trips, pairwise opcode injectivity, fail-closed invalid
codes, and `Cpc.Audit` Stage-1/arch isolation predicates.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.Cpc.ScaffoldTest

open LeanQbe.T.Examples.Cpc.Wire
open LeanQbe.T.Examples.Cpc.Audit

/-! ## 1. Magic Numbers, Header Sizes, Alignment, and Layouts -/

#guard u32ToBytesLE probMagic == "CPC1".toUTF8.toList
#guard u32ToBytesLE certMagic == "CPCP".toUTF8.toList
#guard u32ToBytesLE romMagic == "CPCR".toUTF8.toList
#guard formatVersion == 1
#guard recordWords == 4
#guard recordBytes == 16
#guard probHeaderWords == 16
#guard probHeaderBytes == 64
#guard certHeaderWords == 16
#guard certHeaderBytes == 64
#guard romHeaderWords == 4
#guard romHeaderBytes == 16
#guard romIndexEntryBytes == 8
#guard scopeEntryBytes == 8
#guard cpcStateHeaderBytes == 128

#guard align8 0 == 0
#guard align8 1 == 8
#guard align8 7 == 8
#guard align8 8 == 8
#guard align8 9 == 16
#guard align8 64 == 64

#guard isProbId 10 0 == true
#guard isProbId 10 9 == true
#guard isProbId 10 10 == false
#guard certLocalIdx 10 9 == none
#guard certLocalIdx 10 10 == some 0
#guard certLocalIdx 10 15 == some 5

private def sampleProbHdr : ProbHeader :=
  { nSorts := 3, nSyms := 2, nNodes := 5, nPool := 3, nLit := 1,
    nAsserts := 1, nLemmas := 0, nDt := 0, probBytes := 256, romBytes := 32 }

#guard sampleProbHdr.headerValid == true
#guard sampleProbHdr.toWords.size == 16
#guard ProbHeader.ofWords? sampleProbHdr.toWords == some sampleProbHdr
#guard ProbHeader.ofWords? #[0, 1, 2] == none
#guard sampleProbHdr.layout.sortOff == 64
#guard sampleProbHdr.layout.symOff % 8 == 0
#guard sampleProbHdr.layout.nodeOff % 8 == 0
#guard sampleProbHdr.layout.poolOff % 8 == 0
#guard sampleProbHdr.layout.litOff % 8 == 0
#guard sampleProbHdr.layout.assertOff % 8 == 0
#guard sampleProbHdr.layout.lemmaOff % 8 == 0
#guard sampleProbHdr.layout.dtOff % 8 == 0
#guard sampleProbHdr.layout.totalBytes % 8 == 0

private def sampleCertHdr : CertHeader :=
  { nSortsX := 1, nSymsX := 0, nNodesX := 12, nPoolX := 5, nLitX := 2,
    nSteps := 9, stepWords := 45, maxDepth := 3, scratchBytes := 4096, auxBytes := 16 }

#guard sampleCertHdr.headerValid == true
#guard sampleCertHdr.toWords.size == 16
#guard CertHeader.ofWords? sampleCertHdr.toWords == some sampleCertHdr
#guard CertHeader.ofWords? #[] == none
#guard sampleCertHdr.layout.sortXOff == 64
#guard sampleCertHdr.layout.stepOff % 8 == 0
#guard sampleCertHdr.layout.auxOff % 8 == 0
#guard sampleCertHdr.layout.totalBytes % 8 == 0

private def sampleWork : WorkLayout := computeWorkLayout 5 sampleCertHdr
#guard sampleWork.factOff == 128
#guard sampleWork.scopeOff == 168
#guard sampleWork.markOff == 192
#guard sampleWork.scratchOff == 264
#guard sampleWork.totalBytes == 4360

private def sampleRomHdr : RomHeader := { nRules := 224, codeWords := 8192 }
#guard sampleRomHdr.toWords.size == 4
#guard RomHeader.ofWords? sampleRomHdr.toWords == some sampleRomHdr

/-! ## 2. Exact 16-Byte Record Round-Trips & Fail-Closed Decoding -/

private def sampleSort : SortRec := { self := 4, kind := .array, a := 1, b := 3 }
#guard sampleSort.toBytesLE.length == 16
#guard SortRec.ofBytesLE? sampleSort.toBytesLE == some sampleSort
#guard SortRec.ofRaw? ⟨0, 99, 0, 0⟩ == none
#guard SortRec.ofBytesLE? [0, 1, 2] == none

private def sampleSym : SymRec :=
  { self := 7, kind := .funSym, arity := 3, retSort := 2, argPoolOff := 12 }
#guard SymRec.arityValid sampleSym.arity == true
#guard sampleSym.toBytesLE.length == 16
#guard SymRec.ofBytesLE? sampleSym.toBytesLE == some sampleSym
#guard SymRec.ofRaw? ⟨0, 0x000000FF, 0, 0⟩ == none

private def sampleNode : NodeRec :=
  { a0 := 11, a1 := 17, op := NodeOp.bvadd.toUInt16, ar := .inline2, sortId := 3 }
#guard sampleNode.toBytesLE.length == 16
-- Low-64-bit entropy rule: children (a0, a1) occupy w0, w1.
#guard sampleNode.toRaw.w0 == 11
#guard sampleNode.toRaw.w1 == 17
#guard NodeRec.ofBytesLE? sampleNode.toBytesLE == some sampleNode
#guard NodeRec.ofRaw? ⟨0, 0, 0x00090000, 0⟩ == none

private def sampleStep : StepHeader :=
  { opc := StepOp.resolution.toUInt16, flags := stepFlagNone, concl := 42, nPrem := 2, nArg := 1 }
#guard sampleStep.toBytesLE.length == 16
#guard sampleStep.bodyWords == 3
#guard sampleStep.totalWords == 7
#guard StepHeader.ofBytesLE? sampleStep.toBytesLE == some sampleStep

private def sampleScope : ScopeEntry := { hypTermId := 19, startStep := 4 }
#guard sampleScope.toBytesLE.length == 8
#guard ScopeEntry.ofBytesLE? sampleScope.toBytesLE == some sampleScope

private def sampleRomIdx : RomIndexEntry := { off := 1024, len := 37, nPrem := 2, nList := 1 }
#guard sampleRomIdx.toBytesLE.length == 8
#guard RomIndexEntry.ofBytesLE? sampleRomIdx.toBytesLE == some sampleRomIdx

/-! ## 3. Exhaustive Tag & Opcode Round-Trip and Pairwise Injectivity -/

#guard SortKind.all.length == 10
#guard SortKind.all.all fun k => SortKind.ofUInt32? k.toUInt32 == some k
#guard (SortKind.all.map SortKind.toUInt32).eraseDups.length == SortKind.all.length
#guard SortKind.ofUInt32? 10 == none

#guard SymKind.all.length == 4
#guard SymKind.all.all fun k => SymKind.ofUInt8? k.toUInt8 == some k
#guard (SymKind.all.map SymKind.toUInt8).eraseDups.length == SymKind.all.length
#guard SymKind.ofUInt8? 4 == none

#guard ArityCode.all.length == 7
#guard ArityCode.all.all fun a => ArityCode.ofUInt16? a.toUInt16 == some a
#guard (ArityCode.all.map ArityCode.toUInt16).eraseDups.length == ArityCode.all.length
#guard ArityCode.ofUInt16? 7 == none

#guard NodeOp.all.all fun op => NodeOp.ofUInt16? op.toUInt16 == some op
#guard (NodeOp.all.map NodeOp.toUInt16).eraseDups.length == NodeOp.all.length
#guard NodeOp.ofUInt16? 0xFFFF == none

#guard StepOp.all.all fun op => StepOp.ofUInt16? op.toUInt16 == some op
#guard (StepOp.all.map StepOp.toUInt16).eraseDups.length == StepOp.all.length
#guard StepOp.ofUInt16? 0x0000 == none
#guard StepOp.ofUInt16? 0xFFFF == none

#guard RareOp.all.length == 17
#guard RareOp.all.all fun op => RareOp.ofUInt8? op.toUInt8 == some op
#guard (RareOp.all.map RareOp.toUInt8).eraseDups.length == RareOp.all.length
#guard RareOp.ofUInt8? 0x11 == none

/-! ## 4. `Cpc.Audit` Import-Graph Isolation Predicates (Positive & Negative) -/

#guard isStage1ModName "LeanQbe.T.Examples.Cpc.Stage1" == true
#guard isStage1ModName "LeanQbe.T.Examples.Cpc.Stage1.Lexer" == true
#guard isStage1ModName "LeanQbe.T.Examples.Cpc.Wire.Format" == false

#guard isVerifiedCpcModName "LeanQbe.T.Examples.Cpc.Wire.Format" == true
#guard isVerifiedCpcModName "LeanQbe.T.Examples.Cpc.Rules.EqCore" == true
#guard isVerifiedCpcModName "LeanQbe.T.Examples.Cpc.Stage1.Lower" == false
#guard isVerifiedCpcModName "LeanQbe.T.Examples.Cpc.Tactic.Qbe" == false
#guard isVerifiedCpcModName "LeanQbe.T.Examples.Cpc.Audit" == false

#guard findStage1Violations [
  ("LeanQbe.T.Examples.Cpc.Wire.Format", ["Init"]),
  ("LeanQbe.T.Examples.Cpc.Tactic.Qbe", ["LeanQbe.T.Examples.Cpc.Stage1.Lower"])
] == []

#guard findStage1Violations [
  ("LeanQbe.T.Examples.Cpc.Rules.EqCore", ["LeanQbe.T.Examples.Cpc.Stage1.Lower"])
] == [("LeanQbe.T.Examples.Cpc.Rules.EqCore", "LeanQbe.T.Examples.Cpc.Stage1.Lower")]

#guard findForbiddenClosureMods [
  "LeanQbe.T.Examples.Cpc.Wire.Format",
  "LeanQbe.T.Examples.Cpc.Wire.Opcodes"
] == []

#guard findForbiddenClosureMods [
  "LeanQbe.T.Examples.Cpc.Wire.Format",
  "LeanQbe.T.Examples.Cpc.Stage1.Emit",
  "Kraken.X64.Syntax"
] == ["LeanQbe.T.Examples.Cpc.Stage1.Emit", "Kraken.X64.Syntax"]

end LeanQbeTest.T.Cpc.ScaffoldTest
