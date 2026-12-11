/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cec.ElabAigNative.Cert
public import LeanQbe.T.Examples.Cec.ShardCoverNative.Cert
public import LeanQbe.T.Examples.Cec.MulCutNative.Cert
public import LeanQbe.T.Examples.Native.CecProc
public import LeanQbe.T.Examples.Quartz.Backend.FastEncode

/-!
# Baochip-1x Tier-0 Layer-4 Native-Postcondition & `SizedBytes` Bridge Core (`Layer4Core`)

Pure-Lean `<= std3` (`0` `LeanQbeAttest`, `0` `MetaM`, `0` custom axioms) native postcondition
lifting (`trimWitnessOk_of_runExecPost`, `maskCoverOk_of_runExecPost`, `mulCutPost_of_runExecPost`,
`tgt_evalLit_eq_of_mulCutPosts`, `checkElabAigWire_of_runExecPost`, `miterEquiv_of_cecRunExecPost`)
and `SizedBytes` `sbConcat` header-splitting lemmas supporting `ZeroGapCore`.
-/

set_option autoImplicit false

namespace Layer4Core

open LeanQbe.T.Native
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Cec.Ref
open LeanQbe.T.Examples.Cec.ElabAigNative
open LeanQbe.T.Examples.Cec.ShardCoverNative
open LeanQbe.T.Examples.Cec.MulCutNative
open LeanQbe.T.Examples.Native.CecProc
open LeanQbe.T.Examples.Quartz.Backend

/-! ## 1. Native Postcondition Lifters & Symbolic `SizedBytes` Bridge (`<= std3`) -/

public section

/-- Lift a passing `LeanQbe.Attest.runExec` postcondition of `trimWitnessProc` (`rc = 1#64`)
directly to `TrimWitnessOk` (`<= std3`). -/
theorem trimWitnessOk_of_runExecPost {origSb subSb witSb : SizedBytes}
    {origBs subBs witBs : List UInt8} {outs : NativeOutputs}
    (h0 : origSb.toList = origBs) (h1 : subSb.toList = subBs) (h2 : witSb.toList = witBs)
    (hPost : NativeProc.post trimWitnessProc (sizedInputs #[origSb, subSb, witSb])
      (NativeObs.mk 1#64 outs)) :
    TrimWitnessOk origBs subBs witBs := by
  have h : trimWitnessPost #[origSb.toList, subSb.toList, witSb.toList]
      (NativeObs.mk 1#64 outs) := by
    simpa [trimWitnessProc, sizedInputs] using hPost
  rw [h0, h1, h2] at h
  exact trimWitnessOk_of_post h rfl

/-- Lift a passing `LeanQbe.Attest.runExec` postcondition of `maskCoverProc` (`rc = 1#64`)
directly to `MaskCoverOk` (`<= std3`). -/
theorem maskCoverOk_of_runExecPost {covCap : Nat} {covSb : SizedBytes}
    {covBs : List UInt8} {outs : NativeOutputs}
    (h0 : covSb.toList = covBs)
    (hPost : NativeProc.post (maskCoverProc covCap) (sizedInputs #[covSb])
      (NativeObs.mk 1#64 outs)) :
    MaskCoverOk covBs := by
  have h : maskCoverPost #[covSb.toList] (NativeObs.mk 1#64 outs) := by
    simpa [maskCoverProc, sizedInputs] using hPost
  rw [h0] at h
  exact maskCoverOk_of_post h rfl

/-- Lift a passing `LeanQbe.Attest.runExec` postcondition of `aigCutSubstCheckProc` (`rc = 1#64`)
directly to `mulCutPost #[cutBs]` (`<= std3`). -/
theorem mulCutPost_of_runExecPost {cutSb : SizedBytes} {cutBs : List UInt8}
    {outs : NativeOutputs}
    (h0 : cutSb.toList = cutBs)
    (hPost : NativeProc.post aigCutSubstCheckProc (sizedInputs #[cutSb])
      (NativeObs.mk 1#64 outs)) :
    mulCutPost #[cutBs] (NativeObs.mk 1#64 outs) := by
  have h : mulCutPost #[cutSb.toList] (NativeObs.mk 1#64 outs) := by
    simpa [aigCutSubstCheckProc, sizedInputs] using hPost
  rwa [h0] at h

/-- Lift verified Gold + Impl `mulCutPost` (`aigCutSubstCheckProc`, `rc = 1#64`) observations
plus cut-lane equivalence (`hLanes`) and shell equivalence (`hShell`) directly into target AIG
output equivalence (`<= std3`). -/
theorem tgt_evalLit_eq_of_mulCutPosts
    {goldCutBs implCutBs : List UInt8} {goldObs implObs : NativeObs}
    (pG pI : MulCutProblem)
    (hParseG : parseMulCutProblem goldCutBs = some pG)
    (hParseI : parseMulCutProblem implCutBs = some pI)
    (hPi : pG.nPi = pI.nPi) (hCut : pG.nCut = pI.nCut) (hOut : pG.nOut = pI.nOut)
    (hGoldPost : mulCutPost #[goldCutBs] goldObs) (hGoldRc : goldObs.rc = 1#64)
    (hImplPost : mulCutPost #[implCutBs] implObs) (hImplRc : implObs.rc = 1#64)
    (hLanes : ∀ (ρ : Nat → Bool) (c : Nat), c < pG.nCut →
      pG.lanes.evalLit ρ (pG.laneOuts.getD c 0) = pI.lanes.evalLit ρ (pI.laneOuts.getD c 0))
    (hShell : ∀ (σ : Nat → Bool) (o : Nat), o < pG.nOut →
      pG.shell.evalLit σ (pG.shellOuts.getD o 0) = pI.shell.evalLit σ (pI.shellOuts.getD o 0)) :
    ∀ (ρ : Nat → Bool) (o : Nat), o < pG.nOut →
      pG.tgt.evalLit ρ (pG.tgtOuts.getD o 0) = pI.tgt.evalLit ρ (pI.tgtOuts.getD o 0) := by
  obtain ⟨pG', hPG', hChkG'⟩ := hGoldPost hGoldRc
  have hEqG : pG' = pG := by
    have h0 : (#[goldCutBs] : NativeInputs)[0]! = goldCutBs := rfl
    rw [h0, hParseG] at hPG'
    exact Option.some.inj hPG'.symm
  rw [hEqG] at hChkG'
  obtain ⟨pI', hPI', hChkI'⟩ := hImplPost hImplRc
  have hEqI : pI' = pI := by
    have h0 : (#[implCutBs] : NativeInputs)[0]! = implCutBs := rfl
    rw [h0, hParseI] at hPI'
    exact Option.some.inj hPI'.symm
  rw [hEqI] at hChkI'
  exact miterEquiv_of_cutSubst_lanes_shell pG pI hPi hCut hOut hChkG' hChkI' hLanes hShell

/-- Lift a passing `LeanQbe.Attest.runExec` postcondition of `elabAigCheckProc` (`rc = 1#64`)
directly to `checkElabAigWire wireSb.toList = true` (`<= std3`, zero kernel decoding of
`wireSb`). -/
theorem checkElabAigWire_of_runExecPost {wireSb : SizedBytes} {outs : NativeOutputs}
    (hPost : NativeProc.post elabAigCheckProc (sizedInputs #[wireSb])
      (NativeObs.mk 1#64 outs)) :
    checkElabAigWire wireSb.toList = true := by
  have h : elabAigPost #[wireSb.toList] (NativeObs.mk 1#64 outs) := by
    simpa [elabAigCheckProc, sizedInputs] using hPost
  exact (h rfl (by simp)).1

/-- Lift a passing `LeanQbe.Attest.runExec` postcondition of `cecProc` (`rc = 20#64`) on a `CEC2`
`SizedBytes` buffer directly into `∀ subProb, parseCecProb subSb.toList = some subProb →
MiterEquiv subProb.toMiter` (`<= std3`, zero `FDP1`↔`CEC2` gap, zero kernel decoding). -/
theorem miterEquiv_of_cecRunExecPost {workCap : Nat} {subSb hintsSb : SizedBytes}
    {outs : NativeOutputs}
    (hPost : NativeProc.post (cecProc workCap) (sizedInputs #[subSb, hintsSb])
      (NativeObs.mk 20#64 outs)) :
    ∀ subProb : CecProb, parseCecProb subSb.toList = some subProb →
      MiterEquiv subProb.toMiter := by
  intro subProb hParse
  have h : cecPost #[subSb.toList, hintsSb.toList] (NativeObs.mk 20#64 outs) := by
    simpa [cecProc, sizedInputs] using hPost
  obtain ⟨p', hP', hEq⟩ := h.2.1 rfl (by simp)
  have h0 : (#[subSb.toList, hintsSb.toList] : NativeInputs)[0] = subSb.toList := rfl
  rw [h0, hParse] at hP'
  cases Option.some.inj hP'
  exact hEq

/-- `O(1)` symbolic 4-byte alignment of `sb.toList` via `SizedBytes.toList_length` (`<= std3`). -/
theorem sb_toList_len_mod4_eq_zero (sb : SizedBytes) (h : sb.len % 4 = 0) :
    sb.toList.length % 4 = 0 := by
  rw [SizedBytes.toList_length]; exact h

/-- `O(1)` symbolic `origIdx` length check via 20-byte `CEC2` header split (`sbConcat`): proves
`origIdxSb.toList.length = 4 * subProb.orig.nodes.size` without decoding `bodySb` (`<= std3`). -/
theorem origIdx_len_eq_of_cecHdr20 (origIdxSb subSb hdr20Sb bodySb : SizedBytes)
    (hHdrValid : hdr20Sb.Valid) (hBodyValid : bodySb.Valid)
    (hSplit : sbConcat hdr20Sb bodySb = subSb)
    (hHdrLen : 16 ≤ hdr20Sb.len)
    (hMatch : origIdxSb.len = 4 * (rdU32At hdr20Sb.toList 12).toNat) :
    ∀ subProb : CecProb, parseCecProb subSb.toList = some subProb →
      origIdxSb.toList.length = 4 * subProb.orig.nodes.size := by
  intro subProb hParse
  have hLay := parseCecProb_layout hParse
  rw [SizedBytes.toList_length, hMatch, ← hLay.nGates_eq]
  have hList : subSb.toList = hdr20Sb.toList ++ bodySb.toList := by
    rw [← hSplit, toList_sbConcat hHdrValid hBodyValid]
  rw [hList, rdU32At_append_left (by rw [SizedBytes.toList_length]; omega)]

/-- `O(1)` symbolic `trimWitnessProc` split via `sbConcat`: lifts a live `trimWitnessProc`
(`rc = 1#64`) postcondition on `witSb = sbConcat origIdxSb outIdxsSb` without decoding any
`SizedBytes` (`<= std3`). -/
theorem trimWitnessPost_of_sbSplit {origSb subSb witSb origIdxSb outIdxsSb : SizedBytes}
    {outs : NativeOutputs}
    (hV1 : origIdxSb.Valid) (hV2 : outIdxsSb.Valid)
    (hWit : sbConcat origIdxSb outIdxsSb = witSb)
    (hPost : NativeProc.post trimWitnessProc (sizedInputs #[origSb, subSb, witSb])
      (NativeObs.mk 1#64 outs)) :
    ∃ obs : NativeObs,
      trimWitnessPost #[origSb.toList, subSb.toList, origIdxSb.toList ++ outIdxsSb.toList]
        obs ∧ obs.rc = 1#64 := by
  refine ⟨NativeObs.mk 1#64 outs, ?_, rfl⟩
  have h : trimWitnessPost #[origSb.toList, subSb.toList, witSb.toList]
      (NativeObs.mk 1#64 outs) := by
    simpa [trimWitnessProc, sizedInputs] using hPost
  rwa [← hWit, toList_sbConcat hV1 hV2] at h

/-- `O(k)` symbolic `maskCoverProc` bridge via `sbConcat` + `sbConcatList` + 20-byte `origSb`
header split: lifts a live `maskCoverProc` (`rc = 1#64`) postcondition directly to
`baochip1x_silicon_correctness_native_layer4` with zero kernel byte decoding (`<= std3`). -/
theorem maskCoverPost_of_sbList {covCap : Nat}
    {origSb origHdr20Sb origBodySb coverSb : SizedBytes}
    {origProb : CecProb} {outs : NativeOutputs}
    (origOutCount totalEnt : Nat)
    (outIdxsSbs : List SizedBytes)
    (hOrigHdrV : origHdr20Sb.Valid) (hOrigBodyV : origBodySb.Valid)
    (hOrigSplit : sbConcat origHdr20Sb origBodySb = origSb)
    (hOrigHdrLen : 20 ≤ origHdr20Sb.len)
    (hOrigOutEq : (rdU32At origHdr20Sb.toList 16).toNat = origOutCount)
    (hOrigParse : parseCecProb origSb.toList = some origProb)
    (hOutValid : ∀ b ∈ outIdxsSbs, b.Valid)
    (hEntEq : (sbConcatList outIdxsSbs).len / 4 = totalEnt)
    (hCovSplit : sbConcat (SizedBytes.ofList (encodeCoverHdr origOutCount totalEnt))
      (sbConcatList outIdxsSbs) = coverSb)
    (hPost : NativeProc.post (maskCoverProc covCap) (sizedInputs #[coverSb])
      (NativeObs.mk 1#64 outs)) :
    maskCoverPost
      #[encodeCoverHdr origProb.outs.length
          ((outIdxsSbs.map SizedBytes.toList).flatten.length / 4) ++
        (outIdxsSbs.map SizedBytes.toList).flatten]
      (NativeObs.mk 1#64 outs) := by
  have hLay := parseCecProb_layout hOrigParse
  have hOrigList : origSb.toList = origHdr20Sb.toList ++ origBodySb.toList := by
    rw [← hOrigSplit, toList_sbConcat hOrigHdrV hOrigBodyV]
  have hNOut : origProb.outs.length = origOutCount := by
    rw [← hLay.nOut_eq, hOrigList,
        rdU32At_append_left (by rw [SizedBytes.toList_length]; omega), hOrigOutEq]
  have hFlat : (sbConcatList outIdxsSbs).toList =
      (outIdxsSbs.map SizedBytes.toList).flatten :=
    toList_sbConcatList outIdxsSbs hOutValid
  have hNEnt : (outIdxsSbs.map SizedBytes.toList).flatten.length / 4 = totalEnt := by
    rw [← hFlat, SizedBytes.toList_length, hEntEq]
  have hCovList : coverSb.toList =
      encodeCoverHdr origOutCount totalEnt ++ (outIdxsSbs.map SizedBytes.toList).flatten := by
    rw [← hCovSplit, toList_sbConcat (SizedBytes.ofList_valid _)
          (sbConcatList_valid outIdxsSbs hOutValid),
        SizedBytes.toList_ofList, hFlat]
  have hPost' : maskCoverPost #[coverSb.toList] (NativeObs.mk 1#64 outs) := by
    simpa [maskCoverProc, sizedInputs] using hPost
  rw [hNOut, hNEnt, ← hCovList]
  exact hPost'

end

@[expose] public section

/-- Project a `(subSb, origIdxSb, outIdxsSb)` `SizedBytes` triple to `NativeShardEntry`. -/
def sbTripleToShardEntry (t : SizedBytes × SizedBytes × SizedBytes) :
    NativeShardEntry where
  subBs := t.1.toList
  origIdxBs := t.2.1.toList
  outIdxsBs := t.2.2.toList

end

/-! ## 2. Axiom Hygiene Self-Check (`<= std3`, `0` Custom Axioms) -/

/-- info: 'Layer4Core.trimWitnessOk_of_runExecPost' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms trimWitnessOk_of_runExecPost

/-- info: 'Layer4Core.maskCoverOk_of_runExecPost' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms maskCoverOk_of_runExecPost

/-- info: 'Layer4Core.mulCutPost_of_runExecPost' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms mulCutPost_of_runExecPost

/-- info: 'Layer4Core.tgt_evalLit_eq_of_mulCutPosts' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms tgt_evalLit_eq_of_mulCutPosts

/-- info: 'Layer4Core.checkElabAigWire_of_runExecPost' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms checkElabAigWire_of_runExecPost

/-- info: 'Layer4Core.miterEquiv_of_cecRunExecPost' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms miterEquiv_of_cecRunExecPost

end Layer4Core
