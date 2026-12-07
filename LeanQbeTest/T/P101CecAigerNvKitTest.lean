/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import Std.Tactic.BVDecide.Bitblast.BVExpr.Basic
import LeanQbe.T.NvKit.Shard
import LeanQbe.T.NvKit.SigsCommon
import LeanQbe.T.NvKit.Layout
import LeanQbe.T.Examples.Bitblast.Ref.Aig
import LeanQbe.T.Examples.Bitblast.Ref.BVProg
import LeanQbe.T.Examples.Arisca.ArtCore
import LeanQbe.T.Examples.Cec.Ref.Miter
import LeanQbe.T.Examples.Cec.Ref.Wire
import LeanQbe.T.Examples.Cec.Seq.Model
import LeanQbe.T.Examples.Cec.Seq.Aiger
import LeanQbe.T.Examples.Cec.Seq.Aiger19
import LeanQbe.T.Examples.Cec.Seq.AigerEncode
import LeanQbe.T.Examples.Cec.Seq.AigerUnify
import LeanQbe.T.Examples.Cec.BvAigOps
import LeanQbe.T.Examples.Cec.BvAigBridge
import LeanQbe.T.Examples.Cec.BvFraigVerify
meta import LeanQbe.T.NvKit.Shard
meta import LeanQbe.T.NvKit.SigsCommon
meta import LeanQbe.T.NvKit.Layout
meta import LeanQbe.T.Examples.Bitblast.Ref.BVProg
meta import LeanQbe.T.Examples.Arisca.ArtCore
meta import LeanQbe.T.Examples.Cec.Ref.Wire
meta import LeanQbe.T.Examples.Cec.Seq.Model
meta import LeanQbe.T.Examples.Cec.Seq.Aiger
meta import LeanQbe.T.Examples.Cec.Seq.Aiger19
meta import LeanQbe.T.Examples.Cec.Seq.AigerEncode
meta import LeanQbe.T.Examples.Cec.Seq.AigerUnify
meta import LeanQbe.T.Examples.Cec.BvAigOps
meta import LeanQbe.T.Examples.Cec.BvAigBridge
meta import LeanQbe.T.Examples.Cec.BvFraigVerify

/-!
# Readiness R13 (`P1-01`) End-to-End Verification & Axiom Guard Suite
  (`LeanQbeTest.T.P101CecAigerNvKitTest`)

Tests all three pillars of `P1-01`:
1. **`NvKit.Layout`**: aligned `SolverByteLayout`, `wslab_rel`, `slabMem_rel`, `mem_slots`,
   `post_slots_of_wslab`, disjoint concurrent `MultiWSlab.setSlab_rel`, and `findSigByName` /
   `USlabRun.of_sym`.
2. **`Cec.Seq.AigerEncode` & `Cec.Seq.AigerUnify`**: 3-parser binary AIGER consolidation
   (`parseAigerSeq`, `parseAiger19`, `Arisca.parseAig`), unified `.aig`/`.aag` 1.0/1.9 decoders,
   verified `aig2cec2` converters (`aigerPairBytesToCec2`, `aigerMiterBytesToCec2`), and verified
   `aig_rmap_gen` (`buildRMapBytesFromAiger` + `parseRMap` round-trip).
3. **`Cec.BvAigOps`, `Cec.BvAigBridge`, & `Cec.BvFraigVerify`**: certified 32-op `BVP1` DAG
   bitblasting, zero-custom-axiom `verifyBvpFraig` (`equivSat` + `equivRup` RUP checking),
   `BvpCecAccepted`, and `T2a` `BvpAriscaMiterAccepted` (`<= std3`).
-/

set_option autoImplicit false

namespace P101Test

open Std.Tactic.BVDecide
open LeanQbe.T
open LeanQbe.T.NvKit
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Arisca
open LeanQbe.T.Examples.Cec
open LeanQbe.T.Examples.Cec.Ref
open LeanQbe.T.Examples.Cec.Seq

private def ascii (s : String) : List UInt8 := s.toUTF8.toList

/-! ## 1. Parameterized Multi-Solver `NvKit.Layout` & Disjoint `MultiWSlab` -/

private def solverALayout : SolverByteLayout :=
  SolverByteLayout.mkAligned 0x1000#64 1 8 [
    .imm [0x41, 0x42, 0x43, 0x44],
    .work 16
  ]

private def solverBLayout : SolverByteLayout :=
  SolverByteLayout.mkAligned 0x20000#64 1 8 [
    .imm [0x10, 0x20, 0x30],
    .mutBytes [1, 2, 3, 4, 5, 6, 7, 8],
    .work 16
  ]

#guard solverALayout.checkWf == true
#guard solverBLayout.checkWf == true
#guard (solverALayout.slotPtr 0).toNat % 8 == 0
#guard (solverALayout.slotPtr 1).toNat % 8 == 0
#guard (solverBLayout.slotPtr 0).toNat % 8 == 0
#guard (solverBLayout.slotPtr 1).toNat % 8 == 0
#guard (solverBLayout.slotPtr 2).toNat % 8 == 0
#guard solverALayout.checkPostImm solverALayout.toSlab == true

private def dualSolverSlabs : MultiWSlab :=
  MultiWSlab.ofLayouts [solverALayout, solverBLayout]

#guard dualSolverSlabs.checkWf == true
#guard dualSolverSlabs.loadBytes (solverALayout.slotPtr 0) 4 == some [0x41, 0x42, 0x43, 0x44]
#guard dualSolverSlabs.loadBytes (solverBLayout.slotPtr 0) 3 == some [0x10, 0x20, 0x30]
#guard dualSolverSlabs.loadBytes (solverBLayout.slotPtr 1) 4 == some [1, 2, 3, 4]

private def sampleSigs : List SigEntry :=
  [("cec_check_bytes", [i64, i64, i64, i64, i64, i64], [i64]),
   ("aig_bmc_check", [i64, i64, i64, i64], [i64])]

#guard findSigByName "aig_bmc_check" sampleSigs 0 == some (1, [i64, i64, i64, i64], [i64])

theorem solverA_mem_slots_ok :
    (SolverByteLayout.slotsPred solverALayout.base solverALayout.slots ⋆
      SolverByteLayout.slotsPadsPred solverALayout.base solverALayout.slots)
      solverALayout.toMem :=
  solverALayout.mem_slots (SolverByteLayout.wf_of_checkWf rfl)

theorem dualSolverSlabs_rel_ok :
    dualSolverSlabs.Rel dualSolverSlabs.toMem := by
  refine MultiWSlab.toMem_rel (MultiWSlab.wf_of_checkWf ?_)
  decide

/-! ## 2. Three-Parser Binary AIGER Consolidation, `.aag` 1.9, `aig2cec2`, & `RMAP1` -/

private def sampleCombSeq : AigerSeq where
  I := 2
  L := 0
  O := 1
  A := 1
  latchNext := #[]
  latchReset := #[]
  outs := #[6]
  ands := #[(2, 4)]

private def sampleCombBin : List UInt8 :=
  encodeAigerSeq sampleCombSeq

#guard parseAigerSeq sampleCombBin == some sampleCombSeq
#guard parseAiger19 sampleCombBin == some (Aiger19.ofSeq sampleCombSeq)
#guard sampleCombSeq.toArisca.toAigerSeq == sampleCombSeq

private theorem sampleCombSeq_wf : sampleCombSeq.Wf where
  m_le := by dsimp only [sampleCombSeq, AigerSeq.M, aigerMaxM]; omega
  latchNext_sz := rfl
  latchReset_sz := rfl
  outs_sz := rfl
  ands_sz := rfl
  latchNext_bd := fun _ hi => by simp [sampleCombSeq] at hi
  outs_bd := fun i hi => by
    have hi0 : i = 0 := by simp [sampleCombSeq] at hi; omega
    subst hi0; decide +revert
  ands_wf := fun j hj => by
    have hj0 : j = 0 := by simp [sampleCombSeq] at hj; omega
    subst hj0; decide +revert

theorem sampleCombBin_three_parsers :
    parseAiger19 sampleCombBin = some (Aiger19.ofSeq sampleCombSeq) ∧
    parseAig (sampleCombBin.map UInt8.toNat) = some sampleCombSeq.toArisca := by
  have hp := parseAigerSeq_encodeAigerSeq sampleCombSeq_wf (by decide)
  have h := binaryAiger_three_parsers_unify hp rfl
  exact ⟨h.2.1, h.2.2.1⟩

private def sampleAag19Gold : List UInt8 :=
  ascii "aag 3 2 0 1 1 1 0 1 1\n" ++
  ascii "2\n4\n" ++
  ascii "6\n" ++
  ascii "1\n" ++
  ascii "1\n2\n" ++
  ascii "0\n" ++
  ascii "6 4 2\n"

#guard (parseAnyAiger19 sampleAag19Gold).isSome
#guard (aigerPairBytesToCec2 sampleCombBin sampleAag19Gold).isSome
#guard (aigerMiterBytesToCec2 sampleCombBin false).isSome

private def seqSymGold : List UInt8 :=
  ascii "aag 3 1 2 1 0\n" ++
  ascii "2\n" ++
  ascii "4 2\n" ++
  ascii "6 4 1\n" ++
  ascii "6\n" ++
  ascii "i0 in_a\n" ++
  ascii "l0 st_lo\n" ++
  ascii "l1 st_hi\n" ++
  ascii "o0 out_y\n"

private def seqSymImpl : List UInt8 :=
  ascii "aag 3 1 2 1 0\n" ++
  ascii "2\n" ++
  ascii "4 4 1\n" ++
  ascii "6 2\n" ++
  ascii "4\n" ++
  ascii "i0 in_a\n" ++
  ascii "l0 st_hi\n" ++
  ascii "l1 st_lo\n" ++
  ascii "o0 out_y\n"

private def rmapSwapped? : Option (List UInt8) :=
  buildRMapBytesFromAiger seqSymGold seqSymImpl .byName false [] [(0, true)]

#guard rmapSwapped?.isSome
#guard (rmapSwapped?.bind fun bs => parseRMap bs 1 2 2) ==
  some { entries := #[.goldBit 1 false, .goldBit 0 false], piConsts := [(0, true)] }

/-! ## 3. Certified `BVP1` Bitblaster & Zero-Axiom `verifyBvpFraig` (`equivRup`) -/

-- BVP1 words for `not ((x ^^^ y) + ((x &&& y) <<< 1) == x + y)` on `BitVec 4`:
-- vars: 0=(0,4), 1=(1,4); cwords: [1];
-- nodes:
--   0: var 0 (w=4)
--   1: var 1 (w=4)
--   2: xor 0, 1 (w=4)
--   3: and 0, 1 (w=4)
--   4: const [1] (w=4)
--   5: shl 3, 4 (w=4)
--   6: add 2, 5 (w=4)
--   7: add 0, 1 (w=4)
--   8: eq 6, 7 (w=1)
--   9: not 8 (w=1) [root = 9]
private def addId4Words : List Nat := [
  0x31505642, 1, 2, 10, 1, 9, 0, 0,
  0, 4, 1, 4,
  1,
  0, 4, 0, 0, 0,
  0, 4, 1, 0, 0,
  5, 4, 0, 1, 0,
  3, 4, 0, 1, 0,
  1, 4, 0, 0, 0,
  19, 4, 3, 4, 0,
  6, 4, 2, 5, 0,
  6, 4, 0, 1, 0,
  22, 1, 6, 7, 0,
  26, 1, 8, 0, 0
]

private def addId4Expr : BVLogicalExpr :=
  let x : BVExpr 4 := .var 0
  let y : BVExpr 4 := .var 1
  let one : BVExpr 4 := .const 1#4
  .not (.literal (.bin (.bin (.bin x .xor y) .add (.shiftLeft (.bin x .and y) one))
    .eq (.bin x .add y)))

#guard (blastWordsToCecProb addId4Words).isSome
#guard (blastWordsToAigerMiter addId4Words).isSome
#guard verifyBvpCec 64 addId4Words [] == true

-- BVP1 words for `not ((x ^^^ y) == (y ^^^ x))` on `BitVec 2`:
private def xorComm2Words : List Nat := [
  0x31505642, 1, 2, 6, 0, 5, 0, 0,
  0, 2, 1, 2,
  0, 2, 0, 0, 0,
  0, 2, 1, 0, 0,
  5, 2, 0, 1, 0,
  5, 2, 1, 0, 0,
  22, 1, 2, 3, 0,
  26, 1, 4, 0, 0
]

private def xorComm2Expr : BVLogicalExpr :=
  let x : BVExpr 2 := .var 0
  let y : BVExpr 2 := .var 1
  .not (.literal (.bin (.bin x .xor y) .eq (.bin y .xor x)))

private def xorComm2Steps : List FraigStep :=
  [.strash 19 [0, 0, 0, 0, 0, 0, 5, 6, 7, 8, 9, 10], .outputSat []]

#guard verifyBvpFraig 16 xorComm2Words xorComm2Steps == true

theorem xorComm2_unsat : xorComm2Expr.Unsat :=
  unsat_of_verifyBvpFraig 16 xorComm2Words xorComm2Steps xorComm2Expr rfl rfl

-- Also exercise `equivRup` with explicit RUP conflict checking on a 1-bit `!(x && !x) == 0` miter:
private def rupSampleProb : CecProb where
  orig := { A := 1, nodes := #[(2, 2)] }
  outs := [(4, 2)]

#guard verifyCecFraig 16 rupSampleProb [.strash 1 [], .equivRup 2 2 [2] [[]], .outputSat []] == true

/-! ## 4. Strict `<= std3` Kernel Axiom Guards Across All `P1-01` Deliverables -/

/--
info: '_private.LeanQbeTest.T.P101CecAigerNvKitTest.0.P101Test.xorComm2_unsat' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms xorComm2_unsat

/-- info: 'LeanQbe.T.Examples.Cec.unsat_of_verifyBvpFraig' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.Examples.Cec.unsat_of_verifyBvpFraig

/-- info: 'LeanQbe.T.Examples.Cec.unsat_of_bvpCecAccepted' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.Examples.Cec.unsat_of_bvpCecAccepted

/-- info: 'LeanQbe.T.Examples.Cec.unsat_of_bvpAriscaMiterAccepted' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.Examples.Cec.unsat_of_bvpAriscaMiterAccepted

/-- info: 'LeanQbe.T.Examples.Cec.Seq.binaryAiger_three_parsers_unify' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.Examples.Cec.Seq.binaryAiger_three_parsers_unify

/-- info: 'LeanQbe.T.Examples.Cec.Seq.aigerPairBytesToCec2_sound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.Examples.Cec.Seq.aigerPairBytesToCec2_sound

/-- info: 'LeanQbe.T.Examples.Cec.Seq.parseRMap_buildRMapBytesFromAiger' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.Examples.Cec.Seq.parseRMap_buildRMapBytesFromAiger

/-- info: 'LeanQbe.T.NvKit.SolverByteLayout.post_slots_of_wslab' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.NvKit.SolverByteLayout.post_slots_of_wslab

/-- info: 'LeanQbe.T.NvKit.MultiWSlab.setSlab_rel' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.NvKit.MultiWSlab.setSlab_rel

/-- info: 'LeanQbe.T.NvKit.USlabRun.of_sym' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.NvKit.USlabRun.of_sym

end P101Test
