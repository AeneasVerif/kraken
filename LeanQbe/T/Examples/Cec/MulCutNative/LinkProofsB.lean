/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cec.MulCutNative.LinkProofsA
import LeanQbe.T.Logic.Rules
import LeanQbe.T.WPGenLemmas
import LeanQbe.T.OpsLemmas

public section

/-!
# Read-Only WP Proofs for `MulCutNative` v2 — Part B (`BVP1` & Lane Embedding)
  (`LeanQbe.T.Examples.Cec.MulCutNative.LinkProofsB`)

Strictly `<= std3` (`0` `sorry`, `0` warnings) WP specifications and proofs for the `12` `BVP1`
well-formedness and lane-embedding functions of `mulCutLinkFns`:
`check_bvp_vars`, `check_bvp_core`, `check_bvp_chains`, `check_bvp_tail`, `check_bvp_wf`,
`bvp_gate_match`, `check_bvp_var_bounds`, `check_bvp_pimap`, `map_bvp_lit`,
`check_lane_gates`, `check_lane_outs`, and `check_one_lane`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cec.MulCutNative

open Std.ExtHashMap
open LeanQbe.T LeanQbe.T.ProofUtil
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Cec.Ref

/-! ## 1. Function Specifications (Part B: 12 Functions) -/

def checkBvpVarsSpec : Spec [i64, i64] [i64] := fun (bvpBuf, nVars, ()) m Q _ =>
  ∃ (bs : List UInt8) (R : Mem 64 → Prop),
    nVars.toNat < mulCutMaxCount ∧
    4 * (8 + 2 * nVars.toNat) ≤ bs.length ∧ bs.length ≤ 2 ^ 64 ∧
    (bytes bvpBuf bs ⋆ R) m ∧
    ∀ rc : BitVec 64,
      (rc = 1#64 → ∀ k < nVars.toNat,
        (word32At bs (8 + 2 * k)).toNat = k ∧ (word32At bs (8 + 2 * k + 1)).toNat = 1) →
      Q (rc, ()) m

def checkBvpCoreSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (bvpBuf, nodesOff, nVars, nCore, ()) m Q _ =>
    ∃ (bs : List UInt8) (R : Mem 64 → Prop),
      nVars.toNat < mulCutMaxCount ∧ nCore.toNat < mulCutMaxCount ∧
      2 ≤ nCore.toNat ∧ nCore.toNat % 2 = 0 ∧
      4 * (nodesOff.toNat + 5 * nCore.toNat) ≤ bs.length ∧ bs.length ≤ 2 ^ 64 ∧
      (bytes bvpBuf bs ⋆ R) m ∧
      ∀ rc : BitVec 64,
        (rc = 1#64 → ∀ p, 1 ≤ p → 2 * p + 1 < nCore.toNat →
          let op := (word32At bs (nodesOff.toNat + 5 * (2 * p))).toNat
          let bw := (word32At bs (nodesOff.toNat + 5 * (2 * p) + 1)).toNat
          let a  := (word32At bs (nodesOff.toNat + 5 * (2 * p) + 2)).toNat
          let b  := (word32At bs (nodesOff.toNat + 5 * (2 * p) + 3)).toNat
          let c  := (word32At bs (nodesOff.toNat + 5 * (2 * p) + 4)).toNat
          bw = 1 ∧ c = 0 ∧
          ((op = BVProgInit.opVar ∧ a < nVars.toNat ∧ b = 0) ∨
           (op = BVProgInit.opAnd ∧ a < 2 * p ∧ b < 2 * p)) ∧
          (word32At bs (nodesOff.toNat + 5 * (2 * p + 1))).toNat = BVProgInit.opNot ∧
          (word32At bs (nodesOff.toNat + 5 * (2 * p + 1) + 1)).toNat = 1 ∧
          (word32At bs (nodesOff.toNat + 5 * (2 * p + 1) + 2)).toNat = 2 * p ∧
          (word32At bs (nodesOff.toNat + 5 * (2 * p + 1) + 3)).toNat = 0 ∧
          (word32At bs (nodesOff.toNat + 5 * (2 * p + 1) + 4)).toNat = 0) →
        Q (rc, ()) m

def checkBvpChainsSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (bvpBuf, nodesOff, nCore, sliceLen, ()) m Q _ =>
    ∃ (bs : List UInt8) (R : Mem 64 → Prop),
      2 ≤ sliceLen.toNat ∧ sliceLen.toNat ≤ mulCutLinkMaxSliceLen ∧
      nCore.toNat < mulCutMaxCount ∧
      4 * (nodesOff.toNat + 5 * (nCore.toNat + 2 * (sliceLen.toNat - 1))) ≤ bs.length ∧
      bs.length ≤ 2 ^ 64 ∧
      (bytes bvpBuf bs ⋆ R) m ∧
      ∀ rc : BitVec 64,
        (rc = 1#64 →
          let baseA := nCore.toNat
          let baseB := nCore.toNat + (sliceLen.toNat - 1)
          let lhs0 := (word32At bs (nodesOff.toNat + 5 * baseA + 3)).toNat
          let rhs0 := (word32At bs (nodesOff.toNat + 5 * baseB + 3)).toNat
          lhs0 < nCore.toNat ∧ rhs0 < nCore.toNat ∧
          ∀ j, 1 ≤ j → j < sliceLen.toNat →
            let nidA := baseA + (j - 1)
            let nidB := baseB + (j - 1)
            (word32At bs (nodesOff.toNat + 5 * nidA)).toNat = BVProgInit.opAppend ∧
            (word32At bs (nodesOff.toNat + 5 * nidA + 1)).toNat = j + 1 ∧
            (word32At bs (nodesOff.toNat + 5 * nidA + 2)).toNat < nCore.toNat ∧
            (word32At bs (nodesOff.toNat + 5 * nidA + 3)).toNat =
              (if j = 1 then lhs0 else nidA - 1) ∧
            (word32At bs (nodesOff.toNat + 5 * nidA + 4)).toNat = 0 ∧
            (word32At bs (nodesOff.toNat + 5 * nidB)).toNat = BVProgInit.opAppend ∧
            (word32At bs (nodesOff.toNat + 5 * nidB + 1)).toNat = j + 1 ∧
            (word32At bs (nodesOff.toNat + 5 * nidB + 2)).toNat < nCore.toNat ∧
            (word32At bs (nodesOff.toNat + 5 * nidB + 3)).toNat =
              (if j = 1 then rhs0 else nidB - 1) ∧
            (word32At bs (nodesOff.toNat + 5 * nidB + 4)).toNat = 0) →
        Q (rc, ()) m

def checkBvpTailSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (bvpBuf, nodesOff, nNodes, nCore, sliceLen, ()) m Q _ =>
    ∃ (bs : List UInt8) (R : Mem 64 → Prop),
      1 ≤ sliceLen.toNat ∧ sliceLen.toNat ≤ mulCutLinkMaxSliceLen ∧
      nNodes.toNat < mulCutMaxCount ∧
      2 + (2 * (sliceLen.toNat - 1) + 2) ≤ nNodes.toNat ∧
      nCore.toNat = nNodes.toNat - (2 * (sliceLen.toNat - 1) + 2) ∧
      4 * (nodesOff.toNat + 5 * nNodes.toNat) ≤ bs.length ∧ bs.length ≤ 2 ^ 64 ∧
      (bytes bvpBuf bs ⋆ R) m ∧
      ∀ rc : BitVec 64,
        (rc = 1#64 →
          (if sliceLen.toNat = 1 then
            (word32At bs (nodesOff.toNat + 5 * (nNodes.toNat - 2))).toNat = BVProgInit.opEq ∧
            (word32At bs (nodesOff.toNat + 5 * (nNodes.toNat - 2) + 1)).toNat = 1 ∧
            (word32At bs (nodesOff.toNat + 5 * (nNodes.toNat - 2) + 2)).toNat < nCore.toNat ∧
            (word32At bs (nodesOff.toNat + 5 * (nNodes.toNat - 2) + 3)).toNat < nCore.toNat ∧
            (word32At bs (nodesOff.toNat + 5 * (nNodes.toNat - 2) + 4)).toNat = 0
          else
            let baseA := nCore.toNat
            let baseB := nCore.toNat + (sliceLen.toNat - 1)
            let lhs0 := (word32At bs (nodesOff.toNat + 5 * baseA + 3)).toNat
            let rhs0 := (word32At bs (nodesOff.toNat + 5 * baseB + 3)).toNat
            lhs0 < nCore.toNat ∧ rhs0 < nCore.toNat ∧
            (∀ j, 1 ≤ j → j < sliceLen.toNat →
              let nidA := baseA + (j - 1)
              let nidB := baseB + (j - 1)
              (word32At bs (nodesOff.toNat + 5 * nidA)).toNat = BVProgInit.opAppend ∧
              (word32At bs (nodesOff.toNat + 5 * nidA + 1)).toNat = j + 1 ∧
              (word32At bs (nodesOff.toNat + 5 * nidA + 2)).toNat < nCore.toNat ∧
              (word32At bs (nodesOff.toNat + 5 * nidA + 3)).toNat =
                (if j = 1 then lhs0 else nidA - 1) ∧
              (word32At bs (nodesOff.toNat + 5 * nidA + 4)).toNat = 0 ∧
              (word32At bs (nodesOff.toNat + 5 * nidB)).toNat = BVProgInit.opAppend ∧
              (word32At bs (nodesOff.toNat + 5 * nidB + 1)).toNat = j + 1 ∧
              (word32At bs (nodesOff.toNat + 5 * nidB + 2)).toNat < nCore.toNat ∧
              (word32At bs (nodesOff.toNat + 5 * nidB + 3)).toNat =
                (if j = 1 then rhs0 else nidB - 1) ∧
              (word32At bs (nodesOff.toNat + 5 * nidB + 4)).toNat = 0) ∧
            (word32At bs (nodesOff.toNat + 5 * (nNodes.toNat - 2))).toNat = BVProgInit.opEq ∧
            (word32At bs (nodesOff.toNat + 5 * (nNodes.toNat - 2) + 1)).toNat = 1 ∧
            (word32At bs (nodesOff.toNat + 5 * (nNodes.toNat - 2) + 2)).toNat =
              baseA + sliceLen.toNat - 2 ∧
            (word32At bs (nodesOff.toNat + 5 * (nNodes.toNat - 2) + 3)).toNat =
              baseB + sliceLen.toNat - 2 ∧
            (word32At bs (nodesOff.toNat + 5 * (nNodes.toNat - 2) + 4)).toNat = 0) ∧
          (word32At bs (nodesOff.toNat + 5 * (nNodes.toNat - 1))).toNat = BVProgInit.opBNot ∧
          (word32At bs (nodesOff.toNat + 5 * (nNodes.toNat - 1) + 1)).toNat = 1 ∧
          (word32At bs (nodesOff.toNat + 5 * (nNodes.toNat - 1) + 2)).toNat = nNodes.toNat - 2 ∧
          (word32At bs (nodesOff.toNat + 5 * (nNodes.toNat - 1) + 3)).toNat = 0 ∧
          (word32At bs (nodesOff.toNat + 5 * (nNodes.toNat - 1) + 4)).toNat = 0) →
        Q (rc, ()) m

@[expose] def checkBvpWfSpec : Spec [i64, i64, i64] [i64] :=
  fun (bvpBuf, bvpLen, sliceLen, ()) m Q _ =>
  ∃ (bs : List UInt8) (R : Mem 64 → Prop),
    bvpLen.toNat = bs.length ∧ bs.length ≤ 2 ^ 64 ∧
    (bytes bvpBuf bs ⋆ R) m ∧
    ∀ rc : BitVec 64, (rc = 1#64 → bvpLaneValidBs bs sliceLen.toNat) → Q (rc, ()) m

def bvpGateMatchSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (bvpBuf, nodesOff, nCore, ma, mb, tl, ()) m Q _ =>
    ∃ (bs : List UInt8) (R : Mem 64 → Prop),
      ma.toNat < 2 ^ 32 ∧ mb.toNat < 2 ^ 32 ∧ tl.toNat < 2 ^ 32 ∧
      nCore.toNat < mulCutMaxCount ∧
      4 * (nodesOff.toNat + 5 * nCore.toNat) ≤ bs.length ∧ bs.length ≤ 2 ^ 64 ∧
      (bytes bvpBuf bs ⋆ R) m ∧
      Q (BitVec.ofNat 64
          (if bvpGateMatch bs nodesOff.toNat nCore.toNat
            (UInt32.ofNat ma.toNat) (UInt32.ofNat mb.toNat) (UInt32.ofNat tl.toNat)
           then 1 else 0), ()) m

def checkBvpVarBoundsSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (witBuf, offVarToPi, nVars, nPi, ()) m Q _ =>
    ∃ (witBs : List UInt8) (R : Mem 64 → Prop),
      nVars.toNat < mulCutMaxCount ∧ nPi.toNat < mulCutMaxCount ∧
      4 * (offVarToPi.toNat + nVars.toNat) ≤ witBs.length ∧ witBs.length ≤ 2 ^ 64 ∧
      (bytes witBuf witBs ⋆ R) m ∧
      ∀ rc : BitVec 64,
        (rc = 1#64 → ∀ k < nVars.toNat,
          1 ≤ (word32At witBs (offVarToPi.toNat + k)).toNat ∧
          (word32At witBs (offVarToPi.toNat + k)).toNat ≤ nPi.toNat) →
        Q (rc, ()) m

def checkBvpPiMapSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (bvpBuf, witBuf, offVarToPi, offPiToBvp, nPi, nCore, ()) m Q _ =>
    ∃ (bvpBs witBs : List UInt8) (Rb Rw : Mem 64 → Prop),
      let nVars := (word32At bvpBs 2).toNat
      32 ≤ bvpBs.length ∧ nVars < mulCutMaxCount ∧ nPi.toNat < mulCutMaxCount ∧
      nCore.toNat < mulCutMaxCount ∧
      4 * (10 + 2 * nVars + 5 * nCore.toNat) ≤ bvpBs.length ∧ bvpBs.length ≤ 2 ^ 64 ∧
      4 * (offVarToPi.toNat + nVars) ≤ witBs.length ∧
      4 * (offPiToBvp.toNat + nPi.toNat) ≤ witBs.length ∧ witBs.length ≤ 2 ^ 64 ∧
      (bytes bvpBuf bvpBs ⋆ Rb) m ∧ (bytes witBuf witBs ⋆ Rw) m ∧
      ∀ rc : BitVec 64,
        (rc = 1#64 → BvpPiMapOk bvpBs nPi.toNat nVars nCore.toNat
          (readWords witBs offVarToPi.toNat nVars)
          (readWords witBs offPiToBvp.toNat nPi.toNat)) →
        Q (rc, ()) m

def mapBvpLitSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (witBuf, offPiToBvp, offLaneMap, nPi, lit, ()) m Q _ =>
    ∃ (witBs : List UInt8) (R : Mem 64 → Prop) (nLane : Nat),
      lit.toNat < 2 ^ 32 ∧ nPi.toNat < mulCutMaxCount ∧ nLane < mulCutMaxCount ∧
      lit.toNat / 2 < nPi.toNat + 1 + nLane ∧
      4 * (offPiToBvp.toNat + nPi.toNat) ≤ witBs.length ∧
      4 * (offLaneMap.toNat + nLane) ≤ witBs.length ∧ witBs.length ≤ 2 ^ 64 ∧
      (bytes witBuf witBs ⋆ R) m ∧
      Q (BitVec.ofNat 64
          (mapLaneToBvpLit nPi.toNat
            (readWords witBs offPiToBvp.toNat nPi.toNat)
            (readWords witBs offLaneMap.toNat nLane)
            (UInt32.ofNat lit.toNat)).toNat, ()) m

def checkLaneGatesSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (bvpBuf, cutBuf, witBuf, offPiToBvp, offLaneMap, nCore, ()) m Q _ =>
    ∃ (bvpBs cutBs witBs : List UInt8) (Rb Rc Rw : Mem 64 → Prop),
      let nPi := (word32At cutBs 0).toNat
      let nOut := (word32At cutBs 2).toNat
      let nTgt := (word32At cutBs 3).toNat
      let nLane := (word32At cutBs 4).toNat
      let offLane := 6 + 2 * nTgt + nOut
      let nVars := (word32At bvpBs 2).toNat
      let nodesOff := 10 + 2 * nVars
      32 ≤ bvpBs.length ∧ 24 ≤ cutBs.length ∧
      nPi < mulCutMaxCount ∧ nOut < mulCutMaxCount ∧ nTgt < mulCutMaxCount ∧
      nLane < mulCutMaxCount ∧ nVars < mulCutMaxCount ∧ nCore.toNat < mulCutMaxCount ∧
      4 * (nodesOff + 5 * nCore.toNat) ≤ bvpBs.length ∧ bvpBs.length ≤ 2 ^ 64 ∧
      4 * (offLane + 2 * nLane) ≤ cutBs.length ∧ cutBs.length ≤ 2 ^ 64 ∧
      4 * (offPiToBvp.toNat + nPi) ≤ witBs.length ∧
      4 * (offLaneMap.toNat + nLane) ≤ witBs.length ∧ witBs.length ≤ 2 ^ 64 ∧
      (bytes bvpBuf bvpBs ⋆ Rb) m ∧ (bytes cutBuf cutBs ⋆ Rc) m ∧ (bytes witBuf witBs ⋆ Rw) m ∧
      ∀ rc : BitVec 64,
        (rc = 1#64 → ∀ i < nLane,
          let piToBvp := readWords witBs offPiToBvp.toNat nPi
          let laneMap := readWords witBs offLaneMap.toNat nLane
          let tl := laneMap.getD i mulCutLinkUnmapped
          tl ≠ mulCutLinkUnmapped →
            let (la, lb) := (readAndPairs cutBs offLane nLane).getD i (0, 0)
            let ma := mapLaneToBvpLit nPi piToBvp laneMap la
            let mb := mapLaneToBvpLit nPi piToBvp laneMap lb
            tl.toNat < nCore.toNat ∧
            (la >>> 1).toNat < nPi + 1 + i ∧ (lb >>> 1).toNat < nPi + 1 + i ∧
            ma ≠ mulCutLinkUnmapped ∧ mb ≠ mulCutLinkUnmapped ∧
            bvpGateMatch bvpBs nodesOff nCore.toNat ma mb tl = true) →
        Q (rc, ()) m

def checkLaneOutsSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (bvpBuf, cutBuf, witBuf, offPiToBvp, offLaneMap, packed, ()) m Q _ =>
    ∃ (bvpBs cutBs witBs : List UInt8) (Rb Rc Rw : Mem 64 → Prop)
      (lo sliceLen side : Nat),
      let nPi := (word32At cutBs 0).toNat
      let nCut := (word32At cutBs 1).toNat
      let nOut := (word32At cutBs 2).toNat
      let nTgt := (word32At cutBs 3).toNat
      let nLane := (word32At cutBs 4).toNat
      let offLaneOuts := 6 + 2 * nTgt + nOut + 2 * nLane
      let nVars := (word32At bvpBs 2).toNat
      let nNodes := (word32At bvpBs 3).toNat
      let nodesOff := 10 + 2 * nVars
      let nCore := nNodes - (2 * (sliceLen - 1) + 2)
      1 ≤ sliceLen ∧ sliceLen ≤ mulCutLinkMaxSliceLen ∧ side ≤ 1 ∧
      lo + sliceLen ≤ nCut ∧
      packed = BitVec.ofNat 64 (lo * 65536 + sliceLen * 2 + side) ∧
      32 ≤ bvpBs.length ∧ 24 ≤ cutBs.length ∧
      nPi < mulCutMaxCount ∧ nCut < mulCutMaxCount ∧ nOut < mulCutMaxCount ∧
      nTgt < mulCutMaxCount ∧ nLane < mulCutMaxCount ∧
      nVars < mulCutMaxCount ∧ nNodes < mulCutMaxCount ∧
      2 + (2 * (sliceLen - 1) + 2) ≤ nNodes ∧
      4 * (nodesOff + 5 * nNodes) ≤ bvpBs.length ∧ bvpBs.length ≤ 2 ^ 64 ∧
      4 * (offLaneOuts + nCut) ≤ cutBs.length ∧ cutBs.length ≤ 2 ^ 64 ∧
      4 * (offPiToBvp.toNat + nPi) ≤ witBs.length ∧
      4 * (offLaneMap.toNat + nLane) ≤ witBs.length ∧ witBs.length ≤ 2 ^ 64 ∧
      (bytes bvpBuf bvpBs ⋆ Rb) m ∧ (bytes cutBuf cutBs ⋆ Rc) m ∧ (bytes witBuf witBs ⋆ Rw) m ∧
      ∀ rc : BitVec 64,
        (rc = 1#64 → ∀ j < sliceLen,
          let piToBvp := readWords witBs offPiToBvp.toNat nPi
          let laneMap := readWords witBs offLaneMap.toNat nLane
          let ol := (readWords cutBs offLaneOuts nCut).getD (lo + j) 0
          let mo := mapLaneToBvpLit nPi piToBvp laneMap ol
          (ol >>> 1).toNat < nPi + 1 + nLane ∧ mo ≠ mulCutLinkUnmapped ∧
          mo.toNat = bvpOutNode bvpBs nodesOff nCore sliceLen side j) →
        Q (rc, ()) m

@[expose] def checkOneLaneSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (bvpPtr, goldBuf, implBuf, witBuf, witCur, slicePacked, ()) m Q _ =>
    ∃ (bvpBs goldBs implBs witBs : List UInt8) (Rb Rg Ri Rw : Mem 64 → Prop)
      (lo sliceLen : Nat),
      let nPi := (word32At goldBs 0).toNat
      let nCut := (word32At goldBs 1).toNat
      let nOutG := (word32At goldBs 2).toNat
      let nTgtG := (word32At goldBs 3).toNat
      let nLaneG := (word32At goldBs 4).toNat
      let nOutI := (word32At implBs 2).toNat
      let nTgtI := (word32At implBs 3).toNat
      let nLaneI := (word32At implBs 4).toNat
      let nVars := (word32At bvpBs 2).toNat
      let nNodes := (word32At bvpBs 3).toNat
      let nCore := nNodes - (2 * (sliceLen - 1) + 2)
      let offLaneG := 6 + 2 * nTgtG + nOutG
      let offLaneOutsG := offLaneG + 2 * nLaneG
      let offLaneI := 6 + 2 * nTgtI + nOutI
      let offLaneOutsI := offLaneI + 2 * nLaneI
      (word32At implBs 0).toNat = nPi ∧ (word32At implBs 1).toNat = nCut ∧
      1 ≤ sliceLen ∧ sliceLen ≤ mulCutLinkMaxSliceLen ∧ lo + sliceLen ≤ nCut ∧
      slicePacked = BitVec.ofNat 64 (lo * 65536 + sliceLen) ∧
      bvpLaneValidBs bvpBs sliceLen ∧
      24 ≤ goldBs.length ∧ 24 ≤ implBs.length ∧
      nPi < mulCutMaxCount ∧ nCut < mulCutMaxCount ∧
      nOutG < mulCutMaxCount ∧ nTgtG < mulCutMaxCount ∧ nLaneG < mulCutMaxCount ∧
      nOutI < mulCutMaxCount ∧ nTgtI < mulCutMaxCount ∧ nLaneI < mulCutMaxCount ∧
      bvpBs.length ≤ 2 ^ 64 ∧
      4 * (offLaneOutsG + nCut) ≤ goldBs.length ∧ goldBs.length ≤ 2 ^ 64 ∧
      4 * (offLaneOutsI + nCut) ≤ implBs.length ∧ implBs.length ≤ 2 ^ 64 ∧
      4 * (witCur.toNat + nVars + nPi + nLaneG + nLaneI) ≤ witBs.length ∧ witBs.length ≤ 2 ^ 64 ∧
      (bytes bvpPtr bvpBs ⋆ Rb) m ∧ (bytes goldBuf goldBs ⋆ Rg) m ∧
      (bytes implBuf implBs ⋆ Ri) m ∧ (bytes witBuf witBs ⋆ Rw) m ∧
      ∀ rc : BitVec 64,
        (rc = 1#64 →
          let varToPi := readWords witBs witCur.toNat nVars
          let piToBvp := readWords witBs (witCur.toNat + nVars) nPi
          let laneGToBvp := readWords witBs (witCur.toNat + nVars + nPi) nLaneG
          let laneIToBvp := readWords witBs (witCur.toNat + nVars + nPi + nLaneG) nLaneI
          BvpPiMapOk bvpBs nPi nVars nCore varToPi piToBvp ∧
          LaneSideOk bvpBs (Aig.mk nPi (readAndPairs goldBs offLaneG nLaneG))
            (readWords goldBs offLaneOutsG nCut) nPi nVars nCore lo sliceLen 0
            piToBvp laneGToBvp ∧
          LaneSideOk bvpBs (Aig.mk nPi (readAndPairs implBs offLaneI nLaneI))
            (readWords implBs offLaneOutsI nCut) nPi nVars nCore lo sliceLen 1
            piToBvp laneIToBvp) →
        Q (rc, ()) m

/-! ## 2. Small `BitVec 64` Helpers for `5 * x` Node Offsets -/

theorem bv64_toNat_1 : (1 : BitVec 64).toNat = 1 := rfl
theorem bv64_toNat_2 : (2 : BitVec 64).toNat = 2 := rfl
theorem bv64_toNat_3 : (3 : BitVec 64).toNat = 3 := rfl
theorem bv64_toNat_4 : (4 : BitVec 64).toNat = 4 := rfl
theorem bv64_toNat_5 : (5 : BitVec 64).toNat = 5 := rfl
theorem bv64_toNat_6 : (6 : BitVec 64).toNat = 6 := rfl
theorem bv64_toNat_8 : (8 : BitVec 64).toNat = 8 := rfl
theorem bv64_toNat_10 : (10 : BitVec 64).toNat = 10 := rfl

macro "bv64_nat" : tactic =>
  `(tactic| repeat first
    | rw [bv64_toNat_1] | rw [bv64_toNat_2] | rw [bv64_toNat_3] | rw [bv64_toNat_4]
    | rw [bv64_toNat_5] | rw [bv64_toNat_6] | rw [bv64_toNat_8] | rw [bv64_toNat_10])

theorem link_bv64_mul5_toNat {x : BitVec 64} (h : 5 * x.toNat < 2 ^ 64) :
    ((x <<< 2) + x).toNat = 5 * x.toNat := by
  have h4 : (x <<< 2).toNat = 4 * x.toNat := by
    rw [link_bv64_shl_toNat (by omega)]; omega
  rw [link_bv64_add_toNat (by bv64_nat; rw [h4]; omega), h4]; omega

theorem link_bv64_shl1_toNat {x : BitVec 64} (h : 2 * x.toNat < 2 ^ 64) :
    (x <<< 1).toNat = 2 * x.toNat := by
  rw [link_bv64_shl_toNat (by omega)]; omega

theorem link_bv64_add_const_toNat {x : BitVec 64} {n c : Nat} (hx : x.toNat = n)
    (h : n + c < 2 ^ 64) :
    (x + BitVec.ofNat 64 c).toNat = n + c := by
  have hc : (BitVec.ofNat 64 c).toNat = c := link_bv64_ofNat_toNat_lt (by omega)
  rw [link_bv64_add_toNat (by bv64_nat; rw [hx, hc]; exact h), hx, hc]

theorem link_bv64_ofNat_shl_eq {x : BitVec 64} {k : Nat} (h : x.toNat * 2 ^ k < 2 ^ 64) :
    BitVec.ofNat 64 (2 ^ k * x.toNat) = x <<< k := by
  apply BitVec.eq_of_toNat_eq
  rw [link_bv64_ofNat_toNat_lt (by rw [Nat.mul_comm]; exact h), link_bv64_shl_toNat h,
      Nat.mul_comm]

private theorem nat_add_mul_two_pow_eq_or :
    ∀ (w a c : Nat), a < 2 ^ w → a + c * 2 ^ w = a ||| (c <<< w)
  | 0, a, c, ha => by
    have : a = 0 := by omega
    subst this; simp
  | w + 1, a, c, ha => by
    have hpow : 2 ^ (w + 1) = 2 * 2 ^ w := by rw [Nat.pow_succ]; omega
    have hmul : c * 2 ^ (w + 1) = 2 * (c * 2 ^ w) := by rw [hpow, Nat.mul_left_comm]
    apply Nat.eq_of_testBit_eq; intro j
    cases j with
    | zero =>
      rw [Nat.testBit_or, Nat.testBit_zero, Nat.testBit_zero, Nat.testBit_zero, Nat.shiftLeft_eq]
      have h1 : (a + c * 2 ^ (w + 1)) % 2 = a % 2 := by rw [hmul]; omega
      have h2 : (c * 2 ^ (w + 1)) % 2 = 0 := by rw [hmul]; omega
      rw [h1, h2]; simp
    | succ j =>
      rw [Nat.testBit_or, Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ, Nat.shiftLeft_eq]
      have h1 : (a + c * 2 ^ (w + 1)) / 2 = a / 2 + c * 2 ^ w := by rw [hmul]; omega
      have h2 : (c * 2 ^ (w + 1)) / 2 = c * 2 ^ w := by rw [hmul]; omega
      rw [h1, h2]
      have hih := nat_add_mul_two_pow_eq_or w (a / 2) c (by omega)
      rw [Nat.shiftLeft_eq] at hih; rw [hih, Nat.testBit_or]

private theorem nat_even_or_one (n : Nat) : (2 * n) ||| 1 = 2 * n + 1 := by
  apply Nat.eq_of_testBit_eq; intro k
  cases k with
  | zero =>
    rw [Nat.testBit_or, Nat.testBit_zero, Nat.testBit_zero, Nat.testBit_zero]
    have h1 : (2 * n) % 2 = 0 := by omega
    have h2 : (2 * n + 1) % 2 = 1 := by omega
    rw [h1, h2]; rfl
  | succ k =>
    rw [Nat.testBit_or, Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ]
    rw [show (2 * n + 1) / 2 = n by omega, show (2 * n) / 2 = n by omega,
        show (1 : Nat) / 2 = 0 by rfl, Nat.zero_testBit, Bool.or_false]

private theorem nat_pk_even_or_one (lo sl : Nat) :
    (lo * 65536 + sl * 2 + 0) ||| 1 = lo * 65536 + sl * 2 + 1 := by
  have h0 : lo * 65536 + sl * 2 = 2 * (lo * 32768 + sl) := by
    rw [show (65536 : Nat) = 32768 * 2 from rfl, ← Nat.mul_assoc, ← Nat.add_mul, Nat.mul_comm]
  rw [Nat.add_zero, h0]; exact nat_even_or_one (lo * 32768 + sl)

/-! ## 3. WP Proofs for Part B (`BVP1` Well-Formedness: 5 Functions) -/

theorem mulCutLinkCheckBvpVars_wp (Γ : Env)
    (hRead : ∀ xs m Q X, readU32Spec xs m Q X → Γ "mul_cut_read_u32" [i64, i64] [i64] xs m Q X) :
    ∀ xs m Q X, checkBvpVarsSpec xs m Q X →
      Func.wp Γ mulCutLinkCheckBvpVarsFn.body xs m Q X := by
  rintro ⟨bvpBuf, nVars, ⟨⟩⟩ m Q X ⟨bs, R, hNV, hLen, hL64, hm, hQ⟩
  have hMC : mulCutMaxCount = 268435456 := rfl
  dsimp only [Func.wp, mulCutLinkCheckBvpVarsFn]
  refine wp_loop_group
    (fun rem (kV, ()) mL => m = mL ∧ ∃ k : Nat, k ≤ nVars.toNat ∧ rem = nVars.toNat - k ∧
      kV = BitVec.ofNat 64 k ∧
      ∀ j < k, (word32At bs (8 + 2 * j)).toNat = j ∧ (word32At bs (8 + 2 * j + 1)).toNat = 1)
    ?_ (fun J hJ => by
      t_wp_unfold
      exact hJ nVars.toNat (0#64, ()) m ⟨rfl, 0, Nat.zero_le _, by omega, rfl, fun _ h => by omega⟩)
  rintro J rem ⟨kV, ⟨⟩⟩ mL hlt ⟨rfl, k, hkLe, hrem, rfl, hPrev⟩
  dsimp only [Blocks.get_here]; t_wp_unfold
  have hkN : (BitVec.ofNat 64 k).toNat = k := link_bv64_ofNat_toNat_lt (by omega)
  refine ⟨fun hDone => ?_, fun hCont => ?_⟩
  · have hGe : nVars.toNat ≤ k := by simp [BitVec.ule, hkN] at hDone; exact hDone
    exact hQ 1#64 fun _ j hj => hPrev j (by omega)
  · have hkLt : k < nVars.toNat := by simp [BitVec.ule, hkN] at hCont; exact hCont
    have hi0 : ((8 : BitVec 64) + ((BitVec.ofNat 64 k) <<< 1)).toNat =
        8 + 2 * k := by
      have h2 : (((BitVec.ofNat 64 k) <<< 1)).toNat = 2 * k := by
        rw [link_bv64_shl1_toNat (by rw [hkN]; omega), hkN]
      rw [link_bv64_add_toNat (by bv64_nat; rw [h2]; simp; omega), h2]; rfl
    have hi1 : ((8 : BitVec 64) + ((BitVec.ofNat 64 k) <<< 1) + 1).toNat =
        8 + 2 * k + 1 := by
      rw [link_bv64_add_toNat (by bv64_nat; rw [hi0]; omega), hi0]; rfl
    refine linkStepRead hRead hm hL64 hi0 (by omega) ?_; t_wp_unfold
    refine linkStepRead hRead hm hL64 hi1 (by omega) ?_; t_wp_unfold
    refine ⟨fun hOk => ?_, fun _ => hQ 0#64 (fun h => by cases h)⟩
    simp only [Bool.and_eq_true, beq_iff_eq] at hOk
    have hv0 : (word32At bs (8 + 2 * k)).toNat = k := by
      have ht := congrArg BitVec.toNat hOk.1
      rw [link_bv64_eq_ofNat_u32, hkN] at ht; exact ht
    have hv1 : (word32At bs (8 + 2 * k + 1)).toNat = 1 := by
      have ht := congrArg BitVec.toNat hOk.2
      rw [link_bv64_eq_ofNat_u32] at ht; exact ht
    have hNext : BitVec.ofNat 64 k + 1 = BitVec.ofNat 64 (k + 1) := by
      apply BitVec.eq_of_toNat_eq
      rw [link_bv64_add_toNat (by bv64_nat; rw [hkN]; omega), hkN,
          link_bv64_ofNat_toNat_lt (by omega)]; rfl
    refine hlt (nVars.toNat - (k + 1)) _ m (by omega)
      ⟨rfl, k + 1, by omega, rfl, hNext, fun j hj => ?_⟩
    by_cases hjk : j < k
    · exact hPrev j hjk
    · have : j = k := by omega
      subst this; exact ⟨hv0, hv1⟩

set_option maxHeartbeats 800000 in
theorem mulCutLinkCheckBvpCore_wp (Γ : Env)
    (hRead : ∀ xs m Q X, readU32Spec xs m Q X → Γ "mul_cut_read_u32" [i64, i64] [i64] xs m Q X) :
    ∀ xs m Q X, checkBvpCoreSpec xs m Q X →
      Func.wp Γ mulCutLinkCheckBvpCoreFn.body xs m Q X := by
  rintro ⟨bvpBuf, nodesOff, nVars, nCore, ⟨⟩⟩ m Q X
    ⟨bs, R, hNV, hNC, hNC2, hNCEv, hLen, hL64, hm, hQ⟩
  have hMC : mulCutMaxCount = 268435456 := rfl
  dsimp only [Func.wp, mulCutLinkCheckBvpCoreFn]
  refine wp_loop_group
    (fun rem (idV, ()) mL => m = mL ∧ ∃ p : Nat, 1 ≤ p ∧ 2 * p ≤ nCore.toNat ∧
      rem = nCore.toNat - 2 * p ∧ idV = BitVec.ofNat 64 (2 * p) ∧
      ∀ q, 1 ≤ q → q < p →
        let op := (word32At bs (nodesOff.toNat + 5 * (2 * q))).toNat
        let bw := (word32At bs (nodesOff.toNat + 5 * (2 * q) + 1)).toNat
        let a  := (word32At bs (nodesOff.toNat + 5 * (2 * q) + 2)).toNat
        let b  := (word32At bs (nodesOff.toNat + 5 * (2 * q) + 3)).toNat
        let c  := (word32At bs (nodesOff.toNat + 5 * (2 * q) + 4)).toNat
        bw = 1 ∧ c = 0 ∧
        ((op = BVProgInit.opVar ∧ a < nVars.toNat ∧ b = 0) ∨
         (op = BVProgInit.opAnd ∧ a < 2 * q ∧ b < 2 * q)) ∧
        (word32At bs (nodesOff.toNat + 5 * (2 * q + 1))).toNat = BVProgInit.opNot ∧
        (word32At bs (nodesOff.toNat + 5 * (2 * q + 1) + 1)).toNat = 1 ∧
        (word32At bs (nodesOff.toNat + 5 * (2 * q + 1) + 2)).toNat = 2 * q ∧
        (word32At bs (nodesOff.toNat + 5 * (2 * q + 1) + 3)).toNat = 0 ∧
        (word32At bs (nodesOff.toNat + 5 * (2 * q + 1) + 4)).toNat = 0)
    ?_ (fun J hJ => by
      t_wp_unfold
      exact hJ (nCore.toNat - 2) (2#64, ()) m
        ⟨rfl, 1, Nat.le_refl 1, by omega, rfl, rfl, fun _ h1 h2 => by omega⟩)
  rintro J rem ⟨idV, ⟨⟩⟩ mL hlt ⟨rfl, p, hp1, hpLe, hrem, rfl, hPrev⟩
  dsimp only [Blocks.get_here]; t_wp_unfold
  have hidN : (BitVec.ofNat 64 (2 * p)).toNat = 2 * p := link_bv64_ofNat_toNat_lt (by omega)
  refine ⟨fun hDone => ?_, fun hCont => ?_⟩
  · have hGe : nCore.toNat ≤ 2 * p := by simp [BitVec.ule, hidN] at hDone; exact hDone
    exact hQ 1#64 fun _ q hq1 hqLt => hPrev q hq1 (by omega)
  · have hpLt : 2 * p < nCore.toNat := by simp [BitVec.ule, hidN] at hCont; exact hCont
    have hpLt2 : 2 * p + 1 < nCore.toNat := by omega
    have hP0 : (nodesOff + (((BitVec.ofNat 64 (2 * p)) <<< 2) +
        BitVec.ofNat 64 (2 * p))).toNat = nodesOff.toNat + 5 * (2 * p) := by
      have h5 := link_bv64_mul5_toNat (x := BitVec.ofNat 64 (2 * p)) (by rw [hidN]; omega)
      rw [hidN] at h5
      rw [link_bv64_add_toNat (by bv64_nat; rw [h5]; omega), h5]
    have hP1 : (nodesOff + (((BitVec.ofNat 64 (2 * p)) <<< 2) +
        BitVec.ofNat 64 (2 * p)) + 1).toNat = nodesOff.toNat + 5 * (2 * p) + 1 := by
      rw [link_bv64_add_toNat (by bv64_nat; rw [hP0]; omega), hP0]; rfl
    have hP2 : (nodesOff + (((BitVec.ofNat 64 (2 * p)) <<< 2) +
        BitVec.ofNat 64 (2 * p)) + 2).toNat = nodesOff.toNat + 5 * (2 * p) + 2 := by
      rw [link_bv64_add_toNat (by bv64_nat; rw [hP0]; omega), hP0]; rfl
    have hP3 : (nodesOff + (((BitVec.ofNat 64 (2 * p)) <<< 2) +
        BitVec.ofNat 64 (2 * p)) + 3).toNat = nodesOff.toNat + 5 * (2 * p) + 3 := by
      rw [link_bv64_add_toNat (by bv64_nat; rw [hP0]; omega), hP0]; rfl
    have hP4 : (nodesOff + (((BitVec.ofNat 64 (2 * p)) <<< 2) +
        BitVec.ofNat 64 (2 * p)) + 4).toNat = nodesOff.toNat + 5 * (2 * p) + 4 := by
      rw [link_bv64_add_toNat (by bv64_nat; rw [hP0]; omega), hP0]; rfl
    refine linkStepRead hRead hm hL64 hP0 (by omega) ?_; t_wp_unfold
    refine linkStepRead hRead hm hL64 hP1 (by omega) ?_; t_wp_unfold
    refine linkStepRead hRead hm hL64 hP2 (by omega) ?_; t_wp_unfold
    refine linkStepRead hRead hm hL64 hP3 (by omega) ?_; t_wp_unfold
    refine linkStepRead hRead hm hL64 hP4 (by omega) ?_; t_wp_unfold
    refine ⟨fun hEvOk => ?_, fun _ => hQ 0#64 (fun h => by cases h)⟩
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, BitVec.ult, decide_eq_true_eq,
      link_bv64_eq_ofNat_u32, hidN] at hEvOk
    rcases hEvOk with ⟨⟨hBw, hC⟩, hOpC⟩
    have hBw1 : (word32At bs (nodesOff.toNat + 5 * (2 * p) + 1)).toNat = 1 := by
      have ht := congrArg BitVec.toNat hBw; rw [link_bv64_eq_ofNat_u32] at ht; exact ht
    have hC0 : (word32At bs (nodesOff.toNat + 5 * (2 * p) + 4)).toNat = 0 := by
      have ht := congrArg BitVec.toNat hC; rw [link_bv64_eq_ofNat_u32] at ht; exact ht
    have hOpCase :
        ((word32At bs (nodesOff.toNat + 5 * (2 * p))).toNat = BVProgInit.opVar ∧
          (word32At bs (nodesOff.toNat + 5 * (2 * p) + 2)).toNat < nVars.toNat ∧
          (word32At bs (nodesOff.toNat + 5 * (2 * p) + 3)).toNat = 0) ∨
        ((word32At bs (nodesOff.toNat + 5 * (2 * p))).toNat = BVProgInit.opAnd ∧
          (word32At bs (nodesOff.toNat + 5 * (2 * p) + 2)).toNat < 2 * p ∧
          (word32At bs (nodesOff.toNat + 5 * (2 * p) + 3)).toNat < 2 * p) := by
      rcases hOpC with ⟨⟨hO, hA⟩, hB⟩ | ⟨⟨hO, hA⟩, hB⟩
      · left
        have hO' : (word32At bs (nodesOff.toNat + 5 * (2 * p))).toNat = 0 := by
          have ht := congrArg BitVec.toNat hO; rw [link_bv64_eq_ofNat_u32] at ht; exact ht
        have hB' : (word32At bs (nodesOff.toNat + 5 * (2 * p) + 3)).toNat = 0 := by
          have ht := congrArg BitVec.toNat hB; rw [link_bv64_eq_ofNat_u32] at ht; exact ht
        exact ⟨hO', hA, hB'⟩
      · right
        have hO' : (word32At bs (nodesOff.toNat + 5 * (2 * p))).toNat = 3 := by
          have ht := congrArg BitVec.toNat hO; rw [link_bv64_eq_ofNat_u32] at ht; exact ht
        exact ⟨hO', hA, hB⟩
    have hQ0 : (nodesOff + (((BitVec.ofNat 64 (2 * p)) <<< 2) +
        BitVec.ofNat 64 (2 * p)) + 5).toNat = nodesOff.toNat + 5 * (2 * p + 1) := by
      rw [link_bv64_add_toNat (by bv64_nat; rw [hP0]; omega), hP0]; simp; omega
    have hQ1 : (nodesOff + (((BitVec.ofNat 64 (2 * p)) <<< 2) +
        BitVec.ofNat 64 (2 * p)) + 5 + 1).toNat = nodesOff.toNat + 5 * (2 * p + 1) + 1 := by
      rw [link_bv64_add_toNat (by bv64_nat; rw [hQ0]; omega), hQ0]; rfl
    have hQ2 : (nodesOff + (((BitVec.ofNat 64 (2 * p)) <<< 2) +
        BitVec.ofNat 64 (2 * p)) + 5 + 2).toNat = nodesOff.toNat + 5 * (2 * p + 1) + 2 := by
      rw [link_bv64_add_toNat (by bv64_nat; rw [hQ0]; omega), hQ0]; rfl
    have hQ3 : (nodesOff + (((BitVec.ofNat 64 (2 * p)) <<< 2) +
        BitVec.ofNat 64 (2 * p)) + 5 + 3).toNat = nodesOff.toNat + 5 * (2 * p + 1) + 3 := by
      rw [link_bv64_add_toNat (by bv64_nat; rw [hQ0]; omega), hQ0]; rfl
    have hQ4 : (nodesOff + (((BitVec.ofNat 64 (2 * p)) <<< 2) +
        BitVec.ofNat 64 (2 * p)) + 5 + 4).toNat = nodesOff.toNat + 5 * (2 * p + 1) + 4 := by
      rw [link_bv64_add_toNat (by bv64_nat; rw [hQ0]; omega), hQ0]; rfl
    refine linkStepRead hRead hm hL64 hQ0 (by omega) ?_; t_wp_unfold
    refine linkStepRead hRead hm hL64 hQ1 (by omega) ?_; t_wp_unfold
    refine linkStepRead hRead hm hL64 hQ2 (by omega) ?_; t_wp_unfold
    refine linkStepRead hRead hm hL64 hQ3 (by omega) ?_; t_wp_unfold
    refine linkStepRead hRead hm hL64 hQ4 (by omega) ?_; t_wp_unfold
    refine ⟨fun hOdOk => ?_, fun _ => hQ 0#64 (fun h => by cases h)⟩
    simp only [Bool.and_eq_true, beq_iff_eq] at hOdOk
    rcases hOdOk with ⟨⟨⟨hN0, hN1⟩, ⟨hN2, hN3⟩⟩, hN4⟩
    have hNOp : (word32At bs (nodesOff.toNat + 5 * (2 * p + 1))).toNat = BVProgInit.opNot := by
      have ht := congrArg BitVec.toNat hN0; rw [link_bv64_eq_ofNat_u32] at ht; exact ht
    have hNBw : (word32At bs (nodesOff.toNat + 5 * (2 * p + 1) + 1)).toNat = 1 := by
      have ht := congrArg BitVec.toNat hN1; rw [link_bv64_eq_ofNat_u32] at ht; exact ht
    have hNA : (word32At bs (nodesOff.toNat + 5 * (2 * p + 1) + 2)).toNat = 2 * p := by
      have ht := congrArg BitVec.toNat hN2; rw [link_bv64_eq_ofNat_u32, hidN] at ht; exact ht
    have hNB : (word32At bs (nodesOff.toNat + 5 * (2 * p + 1) + 3)).toNat = 0 := by
      have ht := congrArg BitVec.toNat hN3; rw [link_bv64_eq_ofNat_u32] at ht; exact ht
    have hNC' : (word32At bs (nodesOff.toNat + 5 * (2 * p + 1) + 4)).toNat = 0 := by
      have ht := congrArg BitVec.toNat hN4; rw [link_bv64_eq_ofNat_u32] at ht; exact ht
    have hNext : BitVec.ofNat 64 (2 * p) + 2 = BitVec.ofNat 64 (2 * (p + 1)) := by
      apply BitVec.eq_of_toNat_eq
      rw [link_bv64_add_toNat (by bv64_nat; rw [hidN]; omega), hidN,
          link_bv64_ofNat_toNat_lt (by omega)]; simp; omega
    refine hlt (nCore.toNat - 2 * (p + 1)) _ m (by omega)
      ⟨rfl, p + 1, by omega, by omega, rfl, hNext, fun q hq1 hqLt => ?_⟩
    by_cases hqp : q < p
    · exact hPrev q hq1 hqp
    · have : q = p := by omega
      subst this; exact ⟨hBw1, hC0, hOpCase, hNOp, hNBw, hNA, hNB, hNC'⟩

set_option maxHeartbeats 800000 in
theorem mulCutLinkCheckBvpChains_wp (Γ : Env)
    (hRead : ∀ xs m Q X, readU32Spec xs m Q X → Γ "mul_cut_read_u32" [i64, i64] [i64] xs m Q X) :
    ∀ xs m Q X, checkBvpChainsSpec xs m Q X →
      Func.wp Γ mulCutLinkCheckBvpChainsFn.body xs m Q X := by
  rintro ⟨bvpBuf, nodesOff, nCore, sliceLen, ⟨⟩⟩ m Q X
    ⟨bs, R, hSL2, hSLM, hNC, hLen, hL64, hm, hQ⟩
  have hMC : mulCutMaxCount = 268435456 := rfl
  have hSM : mulCutLinkMaxSliceLen = 128 := rfl
  dsimp only [Func.wp, mulCutLinkCheckBvpChainsFn]; t_wp_unfold
  have hSm1 : (sliceLen - 1).toNat = sliceLen.toNat - 1 :=
    link_bv64_sub_toNat (by bv64_nat; omega)
  have hBaseB : (nCore + (sliceLen - 1)).toNat = nCore.toNat + (sliceLen.toNat - 1) := by
    rw [link_bv64_add_toNat (by bv64_nat; rw [hSm1]; omega), hSm1]
  have hA0b3 : (nodesOff + ((nCore <<< 2) + nCore) + 3).toNat =
      nodesOff.toNat + 5 * nCore.toNat + 3 := by
    have h5 := link_bv64_mul5_toNat (x := nCore) (by omega)
    have h0 : (nodesOff + ((nCore <<< 2) + nCore)).toNat =
        nodesOff.toNat + 5 * nCore.toNat := by
      rw [link_bv64_add_toNat (by bv64_nat; rw [h5]; omega), h5]
    rw [link_bv64_add_toNat (by bv64_nat; rw [h0]; omega), h0]; rfl
  have hB0b3 : (nodesOff + (((nCore + (sliceLen - 1)) <<< 2) +
      (nCore + (sliceLen - 1))) + 3).toNat =
      nodesOff.toNat + 5 * (nCore.toNat + (sliceLen.toNat - 1)) + 3 := by
    have h5 := link_bv64_mul5_toNat (x := nCore + (sliceLen - 1)) (by rw [hBaseB]; omega)
    rw [hBaseB] at h5
    have h0 : (nodesOff + (((nCore + (sliceLen - 1)) <<< 2) +
        (nCore + (sliceLen - 1)))).toNat =
        nodesOff.toNat + 5 * (nCore.toNat + (sliceLen.toNat - 1)) := by
      rw [link_bv64_add_toNat (by bv64_nat; rw [h5]; omega), h5]
    rw [link_bv64_add_toNat (by bv64_nat; rw [h0]; omega), h0]; rfl
  refine linkStepRead hRead hm hL64 hA0b3 (by omega) ?_; t_wp_unfold
  refine linkStepRead hRead hm hL64 hB0b3 (by omega) ?_; t_wp_unfold
  let lhs0 := (word32At bs (nodesOff.toNat + 5 * nCore.toNat + 3)).toNat
  let rhs0 := (word32At bs (nodesOff.toNat + 5 * (nCore.toNat + (sliceLen.toNat - 1)) + 3)).toNat
  refine ⟨fun hLROk => ?_, fun _ => hQ 0#64 (fun h => by cases h)⟩
  simp only [Bool.and_eq_true, BitVec.ult, decide_eq_true_eq, link_bv64_eq_ofNat_u32] at hLROk
  rcases hLROk with ⟨hLhs0, hRhs0⟩
  refine wp_loop_group
    (fun rem (jV, ()) mL => m = mL ∧ ∃ j : Nat, 1 ≤ j ∧ j ≤ sliceLen.toNat ∧
      rem = sliceLen.toNat - j ∧ jV = BitVec.ofNat 64 j ∧
      ∀ k, 1 ≤ k → k < j →
        let nidA := nCore.toNat + (k - 1)
        let nidB := nCore.toNat + (sliceLen.toNat - 1) + (k - 1)
        (word32At bs (nodesOff.toNat + 5 * nidA)).toNat = BVProgInit.opAppend ∧
        (word32At bs (nodesOff.toNat + 5 * nidA + 1)).toNat = k + 1 ∧
        (word32At bs (nodesOff.toNat + 5 * nidA + 2)).toNat < nCore.toNat ∧
        (word32At bs (nodesOff.toNat + 5 * nidA + 3)).toNat =
          (if k = 1 then lhs0 else nidA - 1) ∧
        (word32At bs (nodesOff.toNat + 5 * nidA + 4)).toNat = 0 ∧
        (word32At bs (nodesOff.toNat + 5 * nidB)).toNat = BVProgInit.opAppend ∧
        (word32At bs (nodesOff.toNat + 5 * nidB + 1)).toNat = k + 1 ∧
        (word32At bs (nodesOff.toNat + 5 * nidB + 2)).toNat < nCore.toNat ∧
        (word32At bs (nodesOff.toNat + 5 * nidB + 3)).toNat =
          (if k = 1 then rhs0 else nidB - 1) ∧
        (word32At bs (nodesOff.toNat + 5 * nidB + 4)).toNat = 0)
    ?_ (fun J hJ => by
      t_wp_unfold
      exact hJ (sliceLen.toNat - 1) (1#64, ()) m
        ⟨rfl, 1, Nat.le_refl 1, by omega, rfl, rfl, fun _ h1 h2 => by omega⟩)
  rintro J rem ⟨jV, ⟨⟩⟩ mL hlt ⟨rfl, j, hj1, hjLe, hrem, rfl, hPrev⟩
  dsimp only [Blocks.get_here]; t_wp_unfold
  have hjN : (BitVec.ofNat 64 j).toNat = j := link_bv64_ofNat_toNat_lt (by omega)
  refine ⟨fun hDone => ?_, fun hCont => ?_⟩
  · have hGe : sliceLen.toNat ≤ j := by simp [BitVec.ule, hjN] at hDone; exact hDone
    exact hQ 1#64 fun _ => ⟨hLhs0, hRhs0, fun k hk1 hkLt => hPrev k hk1 (by omega)⟩
  · have hjLt : j < sliceLen.toNat := by simp [BitVec.ule, hjN] at hCont; exact hCont
    have hJm1 : (BitVec.ofNat 64 j - 1).toNat = j - 1 := by
      rw [link_bv64_sub_toNat (by bv64_nat; rw [hjN]; omega), hjN]; rfl
    let nidA := nCore.toNat + (j - 1)
    let nidB := nCore.toNat + (sliceLen.toNat - 1) + (j - 1)
    have hNidA : (nCore + (BitVec.ofNat 64 j - 1)).toNat = nidA := by
      rw [link_bv64_add_toNat (by bv64_nat; rw [hJm1]; omega), hJm1]
    have hNidB : (nCore + (sliceLen - 1) + (BitVec.ofNat 64 j - 1)).toNat = nidB := by
      rw [link_bv64_add_toNat (by bv64_nat; rw [hBaseB, hJm1]; omega), hBaseB, hJm1]
    have hPa : (nodesOff + (((nCore + (BitVec.ofNat 64 j - 1)) <<< 2) +
        (nCore + (BitVec.ofNat 64 j - 1)))).toNat = nodesOff.toNat + 5 * nidA := by
      have h5 := link_bv64_mul5_toNat (x := nCore + (BitVec.ofNat 64 j - 1))
        (by rw [hNidA]; omega)
      rw [hNidA] at h5
      rw [link_bv64_add_toNat (by bv64_nat; rw [h5]; omega), h5]
    have hPa1 : (nodesOff + (((nCore + (BitVec.ofNat 64 j - 1)) <<< 2) +
        (nCore + (BitVec.ofNat 64 j - 1))) + 1).toNat = nodesOff.toNat + 5 * nidA + 1 := by
      rw [link_bv64_add_toNat (by bv64_nat; rw [hPa]; omega), hPa]; rfl
    have hPa2 : (nodesOff + (((nCore + (BitVec.ofNat 64 j - 1)) <<< 2) +
        (nCore + (BitVec.ofNat 64 j - 1))) + 2).toNat = nodesOff.toNat + 5 * nidA + 2 := by
      rw [link_bv64_add_toNat (by bv64_nat; rw [hPa]; omega), hPa]; rfl
    have hPa3 : (nodesOff + (((nCore + (BitVec.ofNat 64 j - 1)) <<< 2) +
        (nCore + (BitVec.ofNat 64 j - 1))) + 3).toNat = nodesOff.toNat + 5 * nidA + 3 := by
      rw [link_bv64_add_toNat (by bv64_nat; rw [hPa]; omega), hPa]; rfl
    have hPa4 : (nodesOff + (((nCore + (BitVec.ofNat 64 j - 1)) <<< 2) +
        (nCore + (BitVec.ofNat 64 j - 1))) + 4).toNat = nodesOff.toNat + 5 * nidA + 4 := by
      rw [link_bv64_add_toNat (by bv64_nat; rw [hPa]; omega), hPa]; rfl
    refine linkStepRead hRead hm hL64 hPa (by omega) ?_
    refine linkStepRead hRead hm hL64 hPa1 (by omega) ?_
    refine linkStepRead hRead hm hL64 hPa2 (by omega) ?_
    refine linkStepRead hRead hm hL64 hPa3 (by omega) ?_
    refine linkStepRead hRead hm hL64 hPa4 (by omega) ?_; t_wp_unfold
    refine ⟨fun hOkA => ?_, fun _ => hQ 0#64 (fun h => by cases h)⟩
    simp only [Bool.and_eq_true, beq_iff_eq, BitVec.ult, decide_eq_true_eq,
      link_bv64_eq_ofNat_u32] at hOkA
    rcases hOkA with ⟨⟨⟨hOpA, hWA⟩, ⟨hAA, hBA⟩⟩, hCA⟩
    have hJp1 : (BitVec.ofNat 64 j + 1).toNat = j + 1 := by
      rw [link_bv64_add_toNat (by bv64_nat; rw [hjN]; omega), hjN]; rfl
    have hOpA' : (word32At bs (nodesOff.toNat + 5 * nidA)).toNat = BVProgInit.opAppend := by
      have ht := congrArg BitVec.toNat hOpA; rw [link_bv64_eq_ofNat_u32] at ht; exact ht
    have hWA' : (word32At bs (nodesOff.toNat + 5 * nidA + 1)).toNat = j + 1 := by
      have ht := congrArg BitVec.toNat hWA; rw [link_bv64_eq_ofNat_u32, hJp1] at ht; exact ht
    have hBA' : (word32At bs (nodesOff.toNat + 5 * nidA + 3)).toNat =
        (if j = 1 then lhs0 else nidA - 1) := by
      have ht := congrArg BitVec.toNat hBA
      rw [link_bv64_eq_ofNat_u32] at ht
      by_cases hjEq : j = 1
      · subst hjEq
        have hEq1 : (BitVec.ofNat 64 1 = 1) := rfl
        simp only [hEq1, ↓reduceIte, link_bv64_eq_ofNat_u32] at ht ⊢; exact ht
      · have hNe1 : ¬ (BitVec.ofNat 64 j = 1) := fun h => by
          have := congrArg BitVec.toNat h; rw [hjN] at this; exact hjEq this
        simp only [hNe1, hjEq, ↓reduceIte] at ht ⊢
        rw [link_bv64_sub_toNat (by bv64_nat; rw [hNidA]; omega), hNidA] at ht; exact ht
    have hCA' : (word32At bs (nodesOff.toNat + 5 * nidA + 4)).toNat = 0 := by
      have ht := congrArg BitVec.toNat hCA; rw [link_bv64_eq_ofNat_u32] at ht; exact ht
    -- RHS chain node
    let nidBBv := nCore + (sliceLen - 1) + (BitVec.ofNat 64 j - 1)
    have hPbBnd : 4 * (nodesOff.toNat + 5 * nidB + 5) ≤ bs.length := by
      clear hPrev hOpA hWA hAA hBA hCA hOpA' hWA' hBA' hCA'; omega
    have hPbLt : nodesOff.toNat + 5 * nidB + 5 < 2 ^ 64 := by
      clear hPrev hOpA hWA hAA hBA hCA hOpA' hWA' hBA' hCA'; omega
    have hPb : (nodesOff + ((nidBBv <<< 2) + nidBBv)).toNat = nodesOff.toNat + 5 * nidB := by
      have h5 := link_bv64_mul5_toNat (x := nidBBv)
        (by rw [hNidB]; clear hPrev hOpA hWA hAA hBA hCA hOpA' hWA' hBA' hCA'; omega)
      rw [hNidB] at h5
      rw [link_bv64_add_toNat
            (by rw [h5]; exact Nat.lt_trans (Nat.lt_add_of_pos_right (by decide)) hPbLt), h5]
    have hPb1 : (nodesOff + ((nidBBv <<< 2) + nidBBv) + 1).toNat =
        nodesOff.toNat + 5 * nidB + 1 := by
      have h1 : (nodesOff + ((nidBBv <<< 2) + nidBBv)).toNat + (1 : BitVec 64).toNat < 2 ^ 64 := by
        rw [hPb, bv64_toNat_1]
        exact Nat.lt_of_le_of_lt (Nat.add_le_add_left (by decide) _) hPbLt
      rw [link_bv64_add_toNat h1, hPb]; rfl
    have hPb2 : (nodesOff + ((nidBBv <<< 2) + nidBBv) + 2).toNat =
        nodesOff.toNat + 5 * nidB + 2 := by
      have h2 : (nodesOff + ((nidBBv <<< 2) + nidBBv)).toNat + (2 : BitVec 64).toNat < 2 ^ 64 := by
        rw [hPb, bv64_toNat_2]
        exact Nat.lt_of_le_of_lt (Nat.add_le_add_left (by decide) _) hPbLt
      rw [link_bv64_add_toNat h2, hPb]; rfl
    have hPb3 : (nodesOff + ((nidBBv <<< 2) + nidBBv) + 3).toNat =
        nodesOff.toNat + 5 * nidB + 3 := by
      have h3 : (nodesOff + ((nidBBv <<< 2) + nidBBv)).toNat + (3 : BitVec 64).toNat < 2 ^ 64 := by
        rw [hPb, bv64_toNat_3]
        exact Nat.lt_of_le_of_lt (Nat.add_le_add_left (by decide) _) hPbLt
      rw [link_bv64_add_toNat h3, hPb]; rfl
    have hPb4 : (nodesOff + ((nidBBv <<< 2) + nidBBv) + 4).toNat =
        nodesOff.toNat + 5 * nidB + 4 := by
      have h4 : (nodesOff + ((nidBBv <<< 2) + nidBBv)).toNat + (4 : BitVec 64).toNat < 2 ^ 64 := by
        rw [hPb, bv64_toNat_4]
        exact Nat.lt_of_le_of_lt (Nat.add_le_add_left (by decide) _) hPbLt
      rw [link_bv64_add_toNat h4, hPb]; rfl
    have hReadOk : ∀ k ≤ 4, 4 * (nodesOff.toNat + 5 * nidB + k) + 4 ≤ bs.length := fun k hk => by
      have : 4 * (nodesOff.toNat + 5 * nidB + k) + 4 ≤ 4 * (nodesOff.toNat + 5 * nidB + 5) := by
        clear hPrev hOpA hWA hAA hBA hCA hOpA' hWA' hBA' hCA' hPbBnd hPbLt hPb hPb1 hPb2 hPb3 hPb4
        omega
      exact Nat.le_trans this hPbBnd
    refine linkStepRead hRead hm hL64 hPb (by simpa [Nat.add_zero] using hReadOk 0 (by decide)) ?_
    refine linkStepRead hRead hm hL64 hPb1 (hReadOk 1 (by decide)) ?_
    refine linkStepRead hRead hm hL64 hPb2 (hReadOk 2 (by decide)) ?_
    refine linkStepRead hRead hm hL64 hPb3 (hReadOk 3 (by decide)) ?_
    refine linkStepRead hRead hm hL64 hPb4 (hReadOk 4 (by decide)) ?_
    t_wp_unfold
    refine ⟨fun hOkB => ?_, fun _ => hQ 0#64 (fun h => by cases h)⟩
    simp only [Bool.and_eq_true, beq_iff_eq, BitVec.ult, decide_eq_true_eq,
      link_bv64_eq_ofNat_u32] at hOkB
    rcases hOkB with ⟨⟨⟨hOpB, hWB⟩, ⟨hAB, hBB⟩⟩, hCB⟩
    have hOpB' : (word32At bs (nodesOff.toNat + 5 * nidB)).toNat = BVProgInit.opAppend := by
      have ht := congrArg BitVec.toNat hOpB; rw [link_bv64_eq_ofNat_u32] at ht; exact ht
    have hWB' : (word32At bs (nodesOff.toNat + 5 * nidB + 1)).toNat = j + 1 := by
      have ht := congrArg BitVec.toNat hWB; rw [link_bv64_eq_ofNat_u32, hJp1] at ht; exact ht
    have hBB' : (word32At bs (nodesOff.toNat + 5 * nidB + 3)).toNat =
        (if j = 1 then rhs0 else nidB - 1) := by
      have ht := congrArg BitVec.toNat hBB
      rw [link_bv64_eq_ofNat_u32] at ht
      by_cases hjEq : j = 1
      · subst hjEq
        have hEq1 : (BitVec.ofNat 64 1 = 1) := rfl
        simp only [hEq1, ↓reduceIte, link_bv64_eq_ofNat_u32] at ht ⊢; exact ht
      · have hNe1 : ¬ (BitVec.ofNat 64 j = 1) := fun h => by
          have := congrArg BitVec.toNat h; rw [hjN] at this; exact hjEq this
        simp only [hNe1, hjEq, ↓reduceIte] at ht ⊢
        rw [link_bv64_sub_toNat (by bv64_nat; rw [hNidB]; omega), hNidB] at ht; exact ht
    have hCB' : (word32At bs (nodesOff.toNat + 5 * nidB + 4)).toNat = 0 := by
      have ht := congrArg BitVec.toNat hCB; rw [link_bv64_eq_ofNat_u32] at ht; exact ht
    have hNext : BitVec.ofNat 64 j + 1 = BitVec.ofNat 64 (j + 1) := by
      apply BitVec.eq_of_toNat_eq
      rw [hJp1, link_bv64_ofNat_toNat_lt (by
        clear hPrev hOpA hWA hAA hBA hCA hOpA' hWA' hBA' hCA'
        clear hOpB hWB hAB hBB hCB hOpB' hWB' hBB' hCB'; omega)]
    refine hlt (sliceLen.toNat - (j + 1)) _ m (by omega)
      ⟨rfl, j + 1, by omega, by omega, rfl, hNext, fun k hk1 hkLt => ?_⟩
    by_cases hkj : k < j
    · exact hPrev k hk1 hkj
    · have : k = j := by omega
      subst this
      exact ⟨hOpA', hWA', hAA, hBA', hCA', hOpB', hWB', hAB, hBB', hCB'⟩

set_option maxHeartbeats 800000 in
theorem mulCutLinkCheckBvpTail_wp (Γ : Env)
    (hRead : ∀ xs m Q X, readU32Spec xs m Q X → Γ "mul_cut_read_u32" [i64, i64] [i64] xs m Q X)
    (hCh : ∀ xs m Q X, checkBvpChainsSpec xs m Q X →
      Γ "mul_cut_link_check_bvp_chains" [i64, i64, i64, i64] [i64] xs m Q X) :
    ∀ xs m Q X, checkBvpTailSpec xs m Q X →
      Func.wp Γ mulCutLinkCheckBvpTailFn.body xs m Q X := by
  rintro ⟨bvpBuf, nodesOff, nNodes, nCore, sliceLen, ⟨⟩⟩ m Q X
    ⟨bs, R, hSL1, hSLM, hNN, hNMin, hNCEq, hLen, hL64, hm, hQ⟩
  have hMC : mulCutMaxCount = 268435456 := rfl
  have hSM : mulCutLinkMaxSliceLen = 128 := rfl
  dsimp only [Func.wp, mulCutLinkCheckBvpTailFn]; t_wp_unfold
  have hEqIdx : (nNodes - 2).toNat = nNodes.toNat - 2 := link_bv64_sub_toNat (by bv64_nat; omega)
  have hPe : (nodesOff + (((nNodes - 2) <<< 2) + (nNodes - 2))).toNat =
      nodesOff.toNat + 5 * (nNodes.toNat - 2) := by
    have h5 := link_bv64_mul5_toNat (x := nNodes - 2) (by rw [hEqIdx]; omega)
    rw [hEqIdx] at h5
    rw [link_bv64_add_toNat (by bv64_nat; rw [h5]; omega), h5]
  have hPe1 : (nodesOff + (((nNodes - 2) <<< 2) + (nNodes - 2)) + 1).toNat =
      nodesOff.toNat + 5 * (nNodes.toNat - 2) + 1 := by
    rw [link_bv64_add_toNat (by bv64_nat; rw [hPe]; omega), hPe]; rfl
  have hPe2 : (nodesOff + (((nNodes - 2) <<< 2) + (nNodes - 2)) + 2).toNat =
      nodesOff.toNat + 5 * (nNodes.toNat - 2) + 2 := by
    rw [link_bv64_add_toNat (by bv64_nat; rw [hPe]; omega), hPe]; rfl
  have hPe3 : (nodesOff + (((nNodes - 2) <<< 2) + (nNodes - 2)) + 3).toNat =
      nodesOff.toNat + 5 * (nNodes.toNat - 2) + 3 := by
    rw [link_bv64_add_toNat (by bv64_nat; rw [hPe]; omega), hPe]; rfl
  have hPe4 : (nodesOff + (((nNodes - 2) <<< 2) + (nNodes - 2)) + 4).toNat =
      nodesOff.toNat + 5 * (nNodes.toNat - 2) + 4 := by
    rw [link_bv64_add_toNat (by bv64_nat; rw [hPe]; omega), hPe]; rfl
  have hPr : (nodesOff + (((nNodes - 2) <<< 2) + (nNodes - 2)) + 5).toNat =
      nodesOff.toNat + 5 * (nNodes.toNat - 1) := by
    rw [link_bv64_add_toNat (by bv64_nat; rw [hPe]; omega), hPe]; simp; omega
  have hPr1 : (nodesOff + (((nNodes - 2) <<< 2) + (nNodes - 2)) + 5 + 1).toNat =
      nodesOff.toNat + 5 * (nNodes.toNat - 1) + 1 := by
    rw [link_bv64_add_toNat (by bv64_nat; rw [hPr]; omega), hPr]; rfl
  have hPr2 : (nodesOff + (((nNodes - 2) <<< 2) + (nNodes - 2)) + 5 + 2).toNat =
      nodesOff.toNat + 5 * (nNodes.toNat - 1) + 2 := by
    rw [link_bv64_add_toNat (by bv64_nat; rw [hPr]; omega), hPr]; rfl
  have hPr3 : (nodesOff + (((nNodes - 2) <<< 2) + (nNodes - 2)) + 5 + 3).toNat =
      nodesOff.toNat + 5 * (nNodes.toNat - 1) + 3 := by
    rw [link_bv64_add_toNat (by bv64_nat; rw [hPr]; omega), hPr]; rfl
  have hPr4 : (nodesOff + (((nNodes - 2) <<< 2) + (nNodes - 2)) + 5 + 4).toNat =
      nodesOff.toNat + 5 * (nNodes.toNat - 1) + 4 := by
    rw [link_bv64_add_toNat (by bv64_nat; rw [hPr]; omega), hPr]; rfl
  refine linkStepRead hRead hm hL64 hPe (by omega) ?_; t_wp_unfold
  refine linkStepRead hRead hm hL64 hPe1 (by omega) ?_; t_wp_unfold
  refine linkStepRead hRead hm hL64 hPe2 (by omega) ?_; t_wp_unfold
  refine linkStepRead hRead hm hL64 hPe3 (by omega) ?_; t_wp_unfold
  refine linkStepRead hRead hm hL64 hPe4 (by omega) ?_; t_wp_unfold
  refine linkStepRead hRead hm hL64 hPr (by omega) ?_; t_wp_unfold
  refine linkStepRead hRead hm hL64 hPr1 (by omega) ?_; t_wp_unfold
  refine linkStepRead hRead hm hL64 hPr2 (by omega) ?_; t_wp_unfold
  refine linkStepRead hRead hm hL64 hPr3 (by omega) ?_; t_wp_unfold
  refine linkStepRead hRead hm hL64 hPr4 (by omega) ?_; t_wp_unfold
  refine ⟨fun hRtOk => ?_, fun _ => hQ 0#64 (fun h => by cases h)⟩
  simp only [Bool.and_eq_true, beq_iff_eq] at hRtOk
  rcases hRtOk with ⟨⟨⟨hE0, hE1⟩, ⟨hE2, hR0⟩⟩, ⟨⟨hR1, hR2⟩, ⟨hR3, hR4⟩⟩⟩
  have hEop : (word32At bs (nodesOff.toNat + 5 * (nNodes.toNat - 2))).toNat = BVProgInit.opEq := by
    have ht := congrArg BitVec.toNat hE0; rw [link_bv64_eq_ofNat_u32] at ht; exact ht
  have hEbw : (word32At bs (nodesOff.toNat + 5 * (nNodes.toNat - 2) + 1)).toNat = 1 := by
    have ht := congrArg BitVec.toNat hE1; rw [link_bv64_eq_ofNat_u32] at ht; exact ht
  have hEc : (word32At bs (nodesOff.toNat + 5 * (nNodes.toNat - 2) + 4)).toNat = 0 := by
    have ht := congrArg BitVec.toNat hE2; rw [link_bv64_eq_ofNat_u32] at ht; exact ht
  have hRop : (word32At bs (nodesOff.toNat + 5 * (nNodes.toNat - 1))).toNat =
      BVProgInit.opBNot := by
    have ht := congrArg BitVec.toNat hR0; rw [link_bv64_eq_ofNat_u32] at ht; exact ht
  have hRbw : (word32At bs (nodesOff.toNat + 5 * (nNodes.toNat - 1) + 1)).toNat = 1 := by
    have ht := congrArg BitVec.toNat hR1; rw [link_bv64_eq_ofNat_u32] at ht; exact ht
  have hRa : (word32At bs (nodesOff.toNat + 5 * (nNodes.toNat - 1) + 2)).toNat =
      nNodes.toNat - 2 := by
    have ht := congrArg BitVec.toNat hR2; rw [link_bv64_eq_ofNat_u32, hEqIdx] at ht; exact ht
  have hRb : (word32At bs (nodesOff.toNat + 5 * (nNodes.toNat - 1) + 3)).toNat = 0 := by
    have ht := congrArg BitVec.toNat hR3; rw [link_bv64_eq_ofNat_u32] at ht; exact ht
  have hRc : (word32At bs (nodesOff.toNat + 5 * (nNodes.toNat - 1) + 4)).toNat = 0 := by
    have ht := congrArg BitVec.toNat hR4; rw [link_bv64_eq_ofNat_u32] at ht; exact ht
  refine ⟨fun hIs1 => ?_, fun hNe1 => ?_⟩
  · have hSL1Eq : sliceLen.toNat = 1 := by
      have ht := congrArg BitVec.toNat hIs1; exact ht
    refine hQ _ fun hSel => ?_
    by_cases hAB :
        ((BitVec.ofNat 64 (word32At bs (nodesOff.toNat + 5 * (nNodes.toNat - 2) + 2)).toNat).ult
            nCore &&
         (BitVec.ofNat 64 (word32At bs (nodesOff.toNat + 5 * (nNodes.toNat - 2) + 3)).toNat).ult
            nCore) = true
    · simp only [Bool.and_eq_true, BitVec.ult, decide_eq_true_eq, link_bv64_eq_ofNat_u32] at hAB
      refine ⟨?_, hRop, hRbw, hRa, hRb, hRc⟩
      simp only [hSL1Eq, ↓reduceIte]
      exact ⟨hEop, hEbw, hAB.1, hAB.2, hEc⟩
    · simp [hAB] at hSel
  · have hSLNe1 : sliceLen.toNat ≠ 1 := fun h =>
      hNe1 (BitVec.eq_of_toNat_eq h)
    have hSL2 : 2 ≤ sliceLen.toNat := by omega
    refine ⟨fun hAB => ?_, fun _ => hQ 0#64 (fun h => by cases h)⟩
    simp only [Bool.and_eq_true, beq_iff_eq] at hAB
    have hSm1 : (sliceLen - 1).toNat = sliceLen.toNat - 1 :=
      link_bv64_sub_toNat (by bv64_nat; omega)
    have hSm2 : (sliceLen - 2).toNat = sliceLen.toNat - 2 :=
      link_bv64_sub_toNat (by bv64_nat; omega)
    have hWantA : (nCore + (sliceLen - 2)).toNat = nCore.toNat + sliceLen.toNat - 2 := by
      rw [link_bv64_add_toNat (by bv64_nat; rw [hSm2]; omega), hSm2]; omega
    have hWantB : (nCore + (sliceLen - 1) + (sliceLen - 2)).toNat =
        nCore.toNat + (sliceLen.toNat - 1) + sliceLen.toNat - 2 := by
      have h1 : (nCore + (sliceLen - 1)).toNat = nCore.toNat + (sliceLen.toNat - 1) := by
        rw [link_bv64_add_toNat (by bv64_nat; rw [hSm1]; omega), hSm1]
      rw [link_bv64_add_toNat (by bv64_nat; rw [h1, hSm2]; omega), h1, hSm2]; omega
    have hEaEq : (word32At bs (nodesOff.toNat + 5 * (nNodes.toNat - 2) + 2)).toNat =
        nCore.toNat + sliceLen.toNat - 2 := by
      have ht := congrArg BitVec.toNat hAB.1; rw [link_bv64_eq_ofNat_u32, hWantA] at ht; exact ht
    have hEbEq : (word32At bs (nodesOff.toNat + 5 * (nNodes.toNat - 2) + 3)).toNat =
        nCore.toNat + (sliceLen.toNat - 1) + sliceLen.toNat - 2 := by
      have ht := congrArg BitVec.toNat hAB.2; rw [link_bv64_eq_ofNat_u32, hWantB] at ht; exact ht
    refine linkStepCall (fun (rch, ()) m1 => m = m1 ∧
        (rch = 1#64 →
          let baseA := nCore.toNat
          let baseB := nCore.toNat + (sliceLen.toNat - 1)
          let lhs0 := (word32At bs (nodesOff.toNat + 5 * baseA + 3)).toNat
          let rhs0 := (word32At bs (nodesOff.toNat + 5 * baseB + 3)).toNat
          lhs0 < nCore.toNat ∧ rhs0 < nCore.toNat ∧
          ∀ j, 1 ≤ j → j < sliceLen.toNat →
            let nidA := baseA + (j - 1)
            let nidB := baseB + (j - 1)
            (word32At bs (nodesOff.toNat + 5 * nidA)).toNat = BVProgInit.opAppend ∧
            (word32At bs (nodesOff.toNat + 5 * nidA + 1)).toNat = j + 1 ∧
            (word32At bs (nodesOff.toNat + 5 * nidA + 2)).toNat < nCore.toNat ∧
            (word32At bs (nodesOff.toNat + 5 * nidA + 3)).toNat =
              (if j = 1 then lhs0 else nidA - 1) ∧
            (word32At bs (nodesOff.toNat + 5 * nidA + 4)).toNat = 0 ∧
            (word32At bs (nodesOff.toNat + 5 * nidB)).toNat = BVProgInit.opAppend ∧
            (word32At bs (nodesOff.toNat + 5 * nidB + 1)).toNat = j + 1 ∧
            (word32At bs (nodesOff.toNat + 5 * nidB + 2)).toNat < nCore.toNat ∧
            (word32At bs (nodesOff.toNat + 5 * nidB + 3)).toNat =
              (if j = 1 then rhs0 else nidB - 1) ∧
            (word32At bs (nodesOff.toNat + 5 * nidB + 4)).toNat = 0))
      (hCh _ m _ X ?_) ?_
    · dsimp only [vals, Arg.val, checkBvpChainsSpec]
      exact ⟨bs, R, hSL2, hSLM, by omega, by omega, hL64, hm, fun rc hrc => ⟨rfl, hrc⟩⟩
    · rintro ⟨rch, ⟨⟩⟩ m1 ⟨rfl, hRch⟩; t_wp_unfold
      refine hQ rch fun h1 => ?_
      obtain ⟨hL0, hR0', hAllJ⟩ := hRch h1
      refine ⟨?_, hRop, hRbw, hRa, hRb, hRc⟩
      simp only [hSLNe1, ↓reduceIte]
      exact ⟨hL0, hR0', hAllJ, hEop, hEbw, hEaEq, hEbEq, hEc⟩

theorem mulCutLinkCheckBvpWf_wp (Γ : Env)
    (hRead : ∀ xs m Q X, readU32Spec xs m Q X → Γ "mul_cut_read_u32" [i64, i64] [i64] xs m Q X)
    (hVars : ∀ xs m Q X, checkBvpVarsSpec xs m Q X →
      Γ "mul_cut_link_check_bvp_vars" [i64, i64] [i64] xs m Q X)
    (hCore : ∀ xs m Q X, checkBvpCoreSpec xs m Q X →
      Γ "mul_cut_link_check_bvp_core" [i64, i64, i64, i64] [i64] xs m Q X)
    (hTail : ∀ xs m Q X, checkBvpTailSpec xs m Q X →
      Γ "mul_cut_link_check_bvp_tail" [i64, i64, i64, i64, i64] [i64] xs m Q X) :
    ∀ xs m Q X, checkBvpWfSpec xs m Q X →
      Func.wp Γ mulCutLinkCheckBvpWfFn.body xs m Q X := by
  rintro ⟨bvpBuf, bvpLen, sliceLen, ⟨⟩⟩ m Q X ⟨bs, R, hLenEq, hL64, hm, hQ⟩
  have hMC : mulCutMaxCount = 268435456 := rfl
  have hSM : mulCutLinkMaxSliceLen = 128 := rfl
  dsimp only [Func.wp, mulCutLinkCheckBvpWfFn]; t_wp_unfold
  refine ⟨fun hInit => ?_, fun _ => hQ 0#64 (fun h => by cases h)⟩
  simp only [Bool.and_eq_true, BitVec.ule, decide_eq_true_eq, beq_iff_eq] at hInit
  rcases hInit with ⟨⟨hS1, hS2⟩, ⟨hL32, hAl⟩⟩
  have hSL1 : 1 ≤ sliceLen.toNat := hS1
  have hSLM : sliceLen.toNat ≤ mulCutLinkMaxSliceLen := hS2
  have hGe32 : 32 ≤ bs.length := by rw [← hLenEq]; exact hL32
  have hAl4 : bs.length % 4 = 0 := by
    have ht := congrArg BitVec.toNat hAl
    rw [link_bv64_and3_toNat, hLenEq] at ht; exact ht
  refine linkStepRead hRead hm hL64 (n := 0) rfl (by omega) ?_; t_wp_unfold
  refine linkStepRead hRead hm hL64 (n := 1) rfl (by omega) ?_; t_wp_unfold
  refine linkStepRead hRead hm hL64 (n := 2) rfl (by omega) ?_; t_wp_unfold
  refine linkStepRead hRead hm hL64 (n := 3) rfl (by omega) ?_; t_wp_unfold
  refine linkStepRead hRead hm hL64 (n := 4) rfl (by omega) ?_; t_wp_unfold
  refine linkStepRead hRead hm hL64 (n := 5) rfl (by omega) ?_; t_wp_unfold
  refine linkStepRead hRead hm hL64 (n := 6) rfl (by omega) ?_; t_wp_unfold
  refine linkStepRead hRead hm hL64 (n := 7) rfl (by omega) ?_; t_wp_unfold
  refine ⟨fun hHdr => ?_, fun _ => hQ 0#64 (fun h => by cases h)⟩
  let nVars := (word32At bs 2).toNat
  let nNodes := (word32At bs 3).toNat
  let tailNodes := 2 * (sliceLen.toNat - 1) + 2
  have hSm1 : (sliceLen - 1).toNat = sliceLen.toNat - 1 := link_bv64_sub_toNat (by bv64_nat; omega)
  have hTailBv : (((sliceLen - 1) <<< 1) + 2).toNat = tailNodes := by
    have h2 : (((sliceLen - 1) <<< 1)).toNat = 2 * (sliceLen.toNat - 1) := by
      rw [link_bv64_shl1_toNat (by rw [hSm1]; omega), hSm1]
    rw [link_bv64_add_toNat (by bv64_nat; rw [h2]; omega), h2]; rfl
  have hMinBv : ((2 : BitVec 64) + (((sliceLen - 1) <<< 1) + 2)).toNat =
      2 + tailNodes := by
    rw [link_bv64_add_toNat (by bv64_nat; rw [hTailBv]; simp; omega), hTailBv]; rfl
  simp only [Bool.and_eq_true, beq_iff_eq, BitVec.ult, BitVec.ule, decide_eq_true_eq,
    link_bv64_eq_ofNat_u32, hMinBv,
    show (268435456 : BitVec 64).toNat = 268435456 from rfl] at hHdr
  rcases hHdr with ⟨⟨⟨⟨hMag, hVer⟩, ⟨hNV, hNN⟩⟩, ⟨⟨hCw, hRt⟩, ⟨hR0, hR1⟩⟩⟩, hNMin⟩
  have hMagEq : (word32At bs 0).toNat = BVProgInit.bvpMagic := by
    have ht := congrArg BitVec.toNat hMag; rw [link_bv64_eq_ofNat_u32] at ht; exact ht
  have hVerEq : (word32At bs 1).toNat = BVProgInit.bvpVersion := by
    have ht := congrArg BitVec.toNat hVer; rw [link_bv64_eq_ofNat_u32] at ht; exact ht
  have hNV' : nVars < mulCutMaxCount := hNV
  have hNN' : nNodes < mulCutMaxCount := hNN
  have hCwEq : (word32At bs 4).toNat = 2 := by
    have ht := congrArg BitVec.toNat hCw; rw [link_bv64_eq_ofNat_u32] at ht; exact ht
  have hRtEq : (word32At bs 5).toNat + 1 = nNodes := by
    have ht := congrArg BitVec.toNat hRt
    have hlt := (word32At bs 5).toNat_lt
    rw [link_bv64_add_toNat (by bv64_nat; rw [link_bv64_eq_ofNat_u32]; omega),
        link_bv64_eq_ofNat_u32, link_bv64_eq_ofNat_u32] at ht; exact ht
  have hR0Eq : (word32At bs 6).toNat = 0 := by
    have ht := congrArg BitVec.toNat hR0; rw [link_bv64_eq_ofNat_u32] at ht; exact ht
  have hR1Eq : (word32At bs 7).toNat = 0 := by
    have ht := congrArg BitVec.toNat hR1; rw [link_bv64_eq_ofNat_u32] at ht; exact ht
  refine ⟨fun hOk2 => ?_, fun _ => hQ 0#64 (fun h => by cases h)⟩
  simp only [Bool.and_eq_true, beq_iff_eq] at hOk2
  let nCore := nNodes - tailNodes
  let nodesOff := 10 + 2 * nVars
  have hNCBv : (BitVec.ofNat 64 nNodes -
      (((sliceLen - 1) <<< 1) + 2)).toNat = nCore := by
    rw [link_bv64_sub_toNat (by bv64_nat; rw [link_bv64_eq_ofNat_u32, hTailBv]; omega),
        link_bv64_eq_ofNat_u32, hTailBv]
  have hNCEv : nCore % 2 = 0 := by
    have ht := congrArg BitVec.toNat hOk2.1
    rw [link_bv64_and1_toNat, hNCBv] at ht; exact ht
  have hNv2 : (((BitVec.ofNat 64 nVars) <<< 1)).toNat = 2 * nVars := by
    rw [link_bv64_shl1_toNat (by rw [link_bv64_eq_ofNat_u32]; omega), link_bv64_eq_ofNat_u32]
  have hNoBv : ((10 : BitVec 64) +
      ((BitVec.ofNat 64 nVars) <<< 1)).toNat = nodesOff := by
    rw [link_bv64_add_toNat (by bv64_nat; rw [hNv2]; simp; omega), hNv2]; rfl
  have hTotBv : ((10 : BitVec 64) + ((BitVec.ofNat 64 nVars) <<< 1) +
      (((BitVec.ofNat 64 nNodes) <<< 2) + BitVec.ofNat 64 nNodes)).toNat =
      10 + 2 * nVars + 5 * nNodes := by
    have h5 := link_bv64_mul5_toNat (x := BitVec.ofNat 64 nNodes)
      (by rw [link_bv64_eq_ofNat_u32]; omega)
    rw [link_bv64_eq_ofNat_u32] at h5
    rw [link_bv64_add_toNat (by bv64_nat; rw [hNoBv, h5]; omega), hNoBv, h5]
  have hLenExact : bs.length = 4 * (10 + 2 * nVars + 5 * nNodes) := by
    have ht := congrArg BitVec.toNat hOk2.2
    rw [hLenEq, link_bv64_shl_toNat (by rw [hTotBv]; omega), hTotBv] at ht
    omega
  have hCw0 : ((8 : BitVec 64) + ((BitVec.ofNat 64 nVars) <<< 1)).toNat =
      8 + 2 * nVars := by
    rw [link_bv64_add_toNat (by bv64_nat; rw [hNv2]; simp; omega), hNv2]; rfl
  have hCw1 : ((8 : BitVec 64) + ((BitVec.ofNat 64 nVars) <<< 1) + 1).toNat =
      8 + 2 * nVars + 1 := by
    rw [link_bv64_add_toNat (by bv64_nat; rw [hCw0]; omega), hCw0]; rfl
  have hOffK : ∀ c : Nat, c ≤ 9 →
      ((10 : BitVec 64) + ((BitVec.ofNat 64 nVars) <<< 1) +
        BitVec.ofNat 64 c).toNat = nodesOff + c := fun c hc =>
    link_bv64_add_const_toNat hNoBv (by omega)
  refine linkStepRead hRead hm hL64 hCw0 (by omega) ?_; t_wp_unfold
  refine linkStepRead hRead hm hL64 hCw1 (by omega) ?_; t_wp_unfold
  refine linkStepRead hRead hm hL64 hNoBv (by omega) ?_; t_wp_unfold
  refine linkStepRead hRead hm hL64 (hOffK 1 (by decide)) (by omega) ?_; t_wp_unfold
  refine linkStepRead hRead hm hL64 (hOffK 2 (by decide)) (by omega) ?_; t_wp_unfold
  refine linkStepRead hRead hm hL64 (hOffK 3 (by decide)) (by omega) ?_; t_wp_unfold
  refine linkStepRead hRead hm hL64 (hOffK 4 (by decide)) (by omega) ?_; t_wp_unfold
  refine linkStepRead hRead hm hL64 (hOffK 5 (by decide)) (by omega) ?_; t_wp_unfold
  refine linkStepRead hRead hm hL64 (hOffK 6 (by decide)) (by omega) ?_; t_wp_unfold
  refine linkStepRead hRead hm hL64 (hOffK 7 (by decide)) (by omega) ?_; t_wp_unfold
  refine linkStepRead hRead hm hL64 (hOffK 8 (by decide)) (by omega) ?_; t_wp_unfold
  refine linkStepRead hRead hm hL64 (hOffK 9 (by decide)) (by omega) ?_; t_wp_unfold
  refine ⟨fun hCOk => ?_, fun _ => hQ 0#64 (fun h => by cases h)⟩
  simp only [Bool.and_eq_true, beq_iff_eq] at hCOk
  rcases hCOk with ⟨⟨⟨⟨hK0, hK1⟩, ⟨hK2, hK3⟩⟩, ⟨⟨hK4, hK5⟩, ⟨hK6, hK7⟩⟩⟩,
    ⟨⟨hK8, hK9⟩, ⟨hKa, hKb⟩⟩⟩
  have hEx : ∀ {w : UInt32} {v : Nat}, BitVec.ofNat 64 w.toNat = BitVec.ofNat 64 v → v < 2 ^ 64 →
      w.toNat = v := fun h hv => by
    have ht := congrArg BitVec.toNat h
    rw [link_bv64_eq_ofNat_u32, link_bv64_ofNat_toNat_lt hv] at ht; exact ht
  have hCw0E := hEx hK0 (by decide)
  have hCw1E := hEx hK1 (by decide)
  have hN00 := hEx hK2 (by decide)
  have hN01 := hEx hK3 (by decide)
  have hN02 := hEx hK4 (by decide)
  have hN03 := hEx hK5 (by decide)
  have hN04 := hEx hK6 (by decide)
  have hN10 := hEx hK7 (by decide)
  have hN11 := hEx hK8 (by decide)
  have hN12 := hEx hK9 (by decide)
  have hN13 := hEx hKa (by decide)
  have hN14 := hEx hKb (by decide)
  refine linkStepCall (fun (rv, ()) m1 => m = m1 ∧
      (rv = 1#64 → ∀ k < nVars,
        (word32At bs (8 + 2 * k)).toNat = k ∧ (word32At bs (8 + 2 * k + 1)).toNat = 1))
    (hVars _ m _ X ?_) ?_
  · dsimp only [vals, Arg.val, checkBvpVarsSpec]
    exact ⟨bs, R, by rw [link_bv64_eq_ofNat_u32]; exact hNV',
      by rw [link_bv64_eq_ofNat_u32]; omega, hL64, hm, fun rc hrc => ⟨rfl, by
        rw [link_bv64_eq_ofNat_u32] at hrc; exact hrc⟩⟩
  · rintro ⟨rv, ⟨⟩⟩ m1 ⟨rfl, hRv⟩; t_wp_unfold
    refine ⟨fun hRv1 => ?_, fun _ => hQ 0#64 (fun h => by cases h)⟩
    have hVarsOk := hRv hRv1
    refine linkStepCall (fun (rc0, ()) m2 => m = m2 ∧
        (rc0 = 1#64 → ∀ p, 1 ≤ p → 2 * p + 1 < nCore →
          let op := (word32At bs (nodesOff + 5 * (2 * p))).toNat
          let bw := (word32At bs (nodesOff + 5 * (2 * p) + 1)).toNat
          let a  := (word32At bs (nodesOff + 5 * (2 * p) + 2)).toNat
          let b  := (word32At bs (nodesOff + 5 * (2 * p) + 3)).toNat
          let c  := (word32At bs (nodesOff + 5 * (2 * p) + 4)).toNat
          bw = 1 ∧ c = 0 ∧
          ((op = BVProgInit.opVar ∧ a < nVars ∧ b = 0) ∨
           (op = BVProgInit.opAnd ∧ a < 2 * p ∧ b < 2 * p)) ∧
          (word32At bs (nodesOff + 5 * (2 * p + 1))).toNat = BVProgInit.opNot ∧
          (word32At bs (nodesOff + 5 * (2 * p + 1) + 1)).toNat = 1 ∧
          (word32At bs (nodesOff + 5 * (2 * p + 1) + 2)).toNat = 2 * p ∧
          (word32At bs (nodesOff + 5 * (2 * p + 1) + 3)).toNat = 0 ∧
          (word32At bs (nodesOff + 5 * (2 * p + 1) + 4)).toNat = 0))
      (hCore _ m _ X ?_) ?_
    · dsimp only [vals, Arg.val, checkBvpCoreSpec]
      exact ⟨bs, R, by rw [link_bv64_eq_ofNat_u32]; exact hNV',
        by rw [hNCBv]; omega, by rw [hNCBv]; omega, by rw [hNCBv]; exact hNCEv,
        by rw [hNoBv, hNCBv]; omega, hL64, hm, fun rc hrc => ⟨rfl, by
          rw [hNoBv, link_bv64_eq_ofNat_u32, hNCBv] at hrc; exact hrc⟩⟩
    · rintro ⟨rc0, ⟨⟩⟩ m2 ⟨rfl, hRc0⟩; t_wp_unfold
      refine ⟨fun hRc1 => ?_, fun _ => hQ 0#64 (fun h => by cases h)⟩
      have hCoreOk := hRc0 hRc1
      refine linkStepCall (fun (rt, ()) m3 => m = m3 ∧
          (rt = 1#64 →
            (if sliceLen.toNat = 1 then
              (word32At bs (nodesOff + 5 * (nNodes - 2))).toNat = BVProgInit.opEq ∧
              (word32At bs (nodesOff + 5 * (nNodes - 2) + 1)).toNat = 1 ∧
              (word32At bs (nodesOff + 5 * (nNodes - 2) + 2)).toNat < nCore ∧
              (word32At bs (nodesOff + 5 * (nNodes - 2) + 3)).toNat < nCore ∧
              (word32At bs (nodesOff + 5 * (nNodes - 2) + 4)).toNat = 0
            else
              let baseA := nCore
              let baseB := nCore + (sliceLen.toNat - 1)
              let lhs0 := (word32At bs (nodesOff + 5 * baseA + 3)).toNat
              let rhs0 := (word32At bs (nodesOff + 5 * baseB + 3)).toNat
              lhs0 < nCore ∧ rhs0 < nCore ∧
              (∀ j, 1 ≤ j → j < sliceLen.toNat →
                let nidA := baseA + (j - 1)
                let nidB := baseB + (j - 1)
                (word32At bs (nodesOff + 5 * nidA)).toNat = BVProgInit.opAppend ∧
                (word32At bs (nodesOff + 5 * nidA + 1)).toNat = j + 1 ∧
                (word32At bs (nodesOff + 5 * nidA + 2)).toNat < nCore ∧
                (word32At bs (nodesOff + 5 * nidA + 3)).toNat =
                  (if j = 1 then lhs0 else nidA - 1) ∧
                (word32At bs (nodesOff + 5 * nidA + 4)).toNat = 0 ∧
                (word32At bs (nodesOff + 5 * nidB)).toNat = BVProgInit.opAppend ∧
                (word32At bs (nodesOff + 5 * nidB + 1)).toNat = j + 1 ∧
                (word32At bs (nodesOff + 5 * nidB + 2)).toNat < nCore ∧
                (word32At bs (nodesOff + 5 * nidB + 3)).toNat =
                  (if j = 1 then rhs0 else nidB - 1) ∧
                (word32At bs (nodesOff + 5 * nidB + 4)).toNat = 0) ∧
              (word32At bs (nodesOff + 5 * (nNodes - 2))).toNat = BVProgInit.opEq ∧
              (word32At bs (nodesOff + 5 * (nNodes - 2) + 1)).toNat = 1 ∧
              (word32At bs (nodesOff + 5 * (nNodes - 2) + 2)).toNat =
                baseA + sliceLen.toNat - 2 ∧
              (word32At bs (nodesOff + 5 * (nNodes - 2) + 3)).toNat =
                baseB + sliceLen.toNat - 2 ∧
              (word32At bs (nodesOff + 5 * (nNodes - 2) + 4)).toNat = 0) ∧
            (word32At bs (nodesOff + 5 * (nNodes - 1))).toNat = BVProgInit.opBNot ∧
            (word32At bs (nodesOff + 5 * (nNodes - 1) + 1)).toNat = 1 ∧
            (word32At bs (nodesOff + 5 * (nNodes - 1) + 2)).toNat = nNodes - 2 ∧
            (word32At bs (nodesOff + 5 * (nNodes - 1) + 3)).toNat = 0 ∧
            (word32At bs (nodesOff + 5 * (nNodes - 1) + 4)).toNat = 0))
        (hTail _ m _ X ?_) ?_
      · dsimp only [vals, Arg.val, checkBvpTailSpec]
        exact ⟨bs, R, hSL1, hSLM, by rw [link_bv64_eq_ofNat_u32]; exact hNN',
          by rw [link_bv64_eq_ofNat_u32]; exact hNMin,
          by rw [hNCBv, link_bv64_eq_ofNat_u32],
          by rw [hNoBv, link_bv64_eq_ofNat_u32]; omega, hL64, hm, fun rc hrc => ⟨rfl, by
            rw [hNoBv, link_bv64_eq_ofNat_u32, hNCBv] at hrc; exact hrc⟩⟩
      · rintro ⟨rt, ⟨⟩⟩ m3 ⟨rfl, hRt'⟩; t_wp_unfold
        refine hQ rt fun h1 => ?_
        obtain ⟨hTailOk, hRop, hRbw, hRa, hRb, hRc⟩ := hRt' h1
        exact ⟨hSL1, hSLM, hGe32, hAl4, hMagEq, hVerEq, hNV', hNN', hCwEq, hRtEq, hR0Eq, hR1Eq,
          hNMin, hNCEv, hLenExact, hVarsOk, hCw0E, hCw1E,
          hN00, hN01, hN02, hN03, hN04, hN10, hN11, hN12, hN13, hN14,
          hCoreOk, hTailOk, hRop, hRbw, hRa, hRb, hRc⟩

/-! ## 4. WP Proofs for Part B (`BVP1` Gate Match, PI-Map & Lane Embedding: 7 Functions) -/

theorem mulCutLinkBvpGateMatch_wp (Γ : Env)
    (hRead : ∀ xs m Q X, readU32Spec xs m Q X → Γ "mul_cut_read_u32" [i64, i64] [i64] xs m Q X) :
    ∀ xs m Q X, bvpGateMatchSpec xs m Q X →
      Func.wp Γ mulCutLinkBvpGateMatchFn.body xs m Q X := by
  rintro ⟨bvpBuf, nodesOff, nCore, ma, mb, tl, ⟨⟩⟩ m Q X
    ⟨bs, R, hma32, hmb32, htl32, hNC, hLen, hL64, hm, hQ⟩
  have hMC : mulCutMaxCount = 268435456 := rfl
  dsimp only [Func.wp, mulCutLinkBvpGateMatchFn]; t_wp_unfold
  have hma0 : (UInt32.ofNat ma.toNat == 0) = (ma == 0) :=
    link_u32_beq_eq_bv64_beq (b := 0) hma32 (by decide)
  have hmb0 : (UInt32.ofNat mb.toNat == 0) = (mb == 0) :=
    link_u32_beq_eq_bv64_beq (b := 0) hmb32 (by decide)
  have hmbF32 : (mb ^^^ 1).toNat < 2 ^ 32 := by
    rw [BitVec.toNat_xor, show (1 : BitVec 64).toNat = 1 from rfl]
    exact Nat.xor_lt_two_pow hmb32 (by decide)
  have hmbFU : UInt32.ofNat (mb ^^^ 1).toNat = UInt32.ofNat mb.toNat ^^^ 1 := by
    apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
    rw [UInt32.toNat_toBitVec, link_u32_ofNat_toNat_lt hmbF32, BitVec.toNat_xor,
        UInt32.toNat_toBitVec, UInt32.toNat_xor, link_u32_ofNat_toNat_lt hmb32]; rfl
  have hcomp : (UInt32.ofNat ma.toNat == (UInt32.ofNat mb.toNat ^^^ 1)) = (ma == (mb ^^^ 1)) := by
    rw [← hmbFU]; exact link_u32_beq_eq_bv64_beq hma32 hmbF32
  have hma1 : (UInt32.ofNat ma.toNat == 1) = (ma == 1) :=
    link_u32_beq_eq_bv64_beq (b := 1) hma32 (by decide)
  have hmb1 : (UInt32.ofNat mb.toNat == 1) = (mb == 1) :=
    link_u32_beq_eq_bv64_beq (b := 1) hmb32 (by decide)
  have hmab : (UInt32.ofNat ma.toNat == UInt32.ofNat mb.toNat) = (ma == mb) :=
    link_u32_beq_eq_bv64_beq hma32 hmb32
  have htl0 : (UInt32.ofNat tl.toNat == 0) = (tl == 0) :=
    link_u32_beq_eq_bv64_beq (b := 0) htl32 (by decide)
  have htlMb : (UInt32.ofNat tl.toNat == UInt32.ofNat mb.toNat) = (tl == mb) :=
    link_u32_beq_eq_bv64_beq htl32 hmb32
  have htlMa : (UInt32.ofNat tl.toNat == UInt32.ofNat ma.toNat) = (tl == ma) :=
    link_u32_beq_eq_bv64_beq htl32 hma32
  refine ⟨fun hc0 => ?_, fun hc0' => ?_⟩
  · have hG : bvpGateMatch bs nodesOff.toNat nCore.toNat (UInt32.ofNat ma.toNat)
        (UInt32.ofNat mb.toNat) (UInt32.ofNat tl.toNat) = (tl == 0) := by
      unfold bvpGateMatch; rw [hma0, hmb0, hcomp, hc0, htl0]; rfl
    rw [hG] at hQ; by_cases h : tl = 0#64 <;> (simp [h] at hQ ⊢; exact hQ)
  · refine ⟨fun hc1 => ?_, fun hc1' => ?_⟩
    · have hc1b : (ma == 1) = true := beq_iff_eq.mpr hc1
      have hG : bvpGateMatch bs nodesOff.toNat nCore.toNat (UInt32.ofNat ma.toNat)
          (UInt32.ofNat mb.toNat) (UInt32.ofNat tl.toNat) = (tl == mb) := by
        unfold bvpGateMatch; rw [hma0, hmb0, hcomp, hc0', hma1, hc1b, htlMb]; rfl
      rw [hG] at hQ; by_cases h : tl = mb <;> (simp [h] at hQ ⊢; exact hQ)
    · have hc1b : (ma == 1) = false := beq_eq_false_iff_ne.mpr hc1'
      refine ⟨fun hc2 => ?_, fun hc2' => ?_⟩
      · have hc2b : (mb == 1) = true := beq_iff_eq.mpr hc2
        have hG : bvpGateMatch bs nodesOff.toNat nCore.toNat (UInt32.ofNat ma.toNat)
            (UInt32.ofNat mb.toNat) (UInt32.ofNat tl.toNat) = (tl == ma) := by
          unfold bvpGateMatch; rw [hma0, hmb0, hcomp, hc0', hma1, hc1b, hmb1, hc2b, htlMa]; rfl
        rw [hG] at hQ; by_cases h : tl = ma <;> (simp [h] at hQ ⊢; exact hQ)
      · have hc2b : (mb == 1) = false := beq_eq_false_iff_ne.mpr hc2'
        refine ⟨fun hc3 => ?_, fun hc3' => ?_⟩
        · have hc3b : (ma == mb) = true := beq_iff_eq.mpr hc3
          have hG : bvpGateMatch bs nodesOff.toNat nCore.toNat (UInt32.ofNat ma.toNat)
              (UInt32.ofNat mb.toNat) (UInt32.ofNat tl.toNat) = (tl == ma) := by
            unfold bvpGateMatch
            rw [hma0, hmb0, hcomp, hc0', hma1, hc1b, hmb1, hc2b, hmab, hc3b, htlMa]; rfl
          rw [hG] at hQ; by_cases h : tl = ma <;> (simp [h] at hQ ⊢; exact hQ)
        · have hc3b : (ma == mb) = false := beq_eq_false_iff_ne.mpr hc3'
          have hTlN : (UInt32.ofNat tl.toNat).toNat = tl.toNat := link_u32_ofNat_toNat_lt htl32
          refine ⟨fun hBOk => ?_, fun hBNo => ?_⟩
          · simp only [Bool.and_eq_true, beq_iff_eq, BitVec.ule, BitVec.ult,
              decide_eq_true_eq] at hBOk
            rcases hBOk with ⟨⟨hEv, hGe2⟩, hLtC⟩
            have hEvNat : tl.toNat % 2 = 0 := by
              have ht := congrArg BitVec.toNat hEv; rw [link_bv64_and1_toNat] at ht; exact ht
            have hGe2Nat : 2 ≤ tl.toNat := hGe2
            have hLtCNat : tl.toNat < nCore.toNat := hLtC
            have hP : (nodesOff + ((tl <<< 2) + tl)).toNat =
                nodesOff.toNat + 5 * tl.toNat := by
              have h5 := link_bv64_mul5_toNat (x := tl) (by omega)
              rw [link_bv64_add_toNat (by bv64_nat; rw [h5]; omega), h5]
            have hPa : (nodesOff + ((tl <<< 2) + tl) + 2).toNat =
                nodesOff.toNat + 5 * tl.toNat + 2 := by
              rw [link_bv64_add_toNat (by bv64_nat; rw [hP]; omega), hP]; rfl
            have hPb : (nodesOff + ((tl <<< 2) + tl) + 3).toNat =
                nodesOff.toNat + 5 * tl.toNat + 3 := by
              rw [link_bv64_add_toNat (by bv64_nat; rw [hP]; omega), hP]; rfl
            refine linkStepRead hRead hm hL64 hP (by omega) ?_; t_wp_unfold
            refine linkStepRead hRead hm hL64 hPa (by omega) ?_; t_wp_unfold
            refine linkStepRead hRead hm hL64 hPb (by omega) ?_; t_wp_unfold
            let opW := word32At bs (nodesOff.toNat + 5 * tl.toNat)
            let aW := word32At bs (nodesOff.toNat + 5 * tl.toNat + 2)
            let bW := word32At bs (nodesOff.toNat + 5 * tl.toNat + 3)
            have hOpEq : (opW == UInt32.ofNat BVProgInit.opAnd) =
                (BitVec.ofNat 64 opW.toNat == 3) := by
              have h := link_u32_beq_eq_bv64_beq (a := BitVec.ofNat 64 opW.toNat) (b := 3)
                (by rw [link_bv64_eq_ofNat_u32]; exact opW.toNat_lt) (by decide)
              rwa [link_bv64_eq_ofNat_u32, link_u32_ofNat_eq_self] at h
            have heq1 : (aW == UInt32.ofNat ma.toNat) = (BitVec.ofNat 64 aW.toNat == ma) := by
              have h := link_u32_beq_eq_bv64_beq (a := BitVec.ofNat 64 aW.toNat) (b := ma)
                (by rw [link_bv64_eq_ofNat_u32]; exact aW.toNat_lt) hma32
              rwa [link_bv64_eq_ofNat_u32, link_u32_ofNat_eq_self] at h
            have heq2 : (bW == UInt32.ofNat mb.toNat) = (BitVec.ofNat 64 bW.toNat == mb) := by
              have h := link_u32_beq_eq_bv64_beq (a := BitVec.ofNat 64 bW.toNat) (b := mb)
                (by rw [link_bv64_eq_ofNat_u32]; exact bW.toNat_lt) hmb32
              rwa [link_bv64_eq_ofNat_u32, link_u32_ofNat_eq_self] at h
            have heq3 : (aW == UInt32.ofNat mb.toNat) = (BitVec.ofNat 64 aW.toNat == mb) := by
              have h := link_u32_beq_eq_bv64_beq (a := BitVec.ofNat 64 aW.toNat) (b := mb)
                (by rw [link_bv64_eq_ofNat_u32]; exact aW.toNat_lt) hmb32
              rwa [link_bv64_eq_ofNat_u32, link_u32_ofNat_eq_self] at h
            have heq4 : (bW == UInt32.ofNat ma.toNat) = (BitVec.ofNat 64 bW.toNat == ma) := by
              have h := link_u32_beq_eq_bv64_beq (a := BitVec.ofNat 64 bW.toNat) (b := ma)
                (by rw [link_bv64_eq_ofNat_u32]; exact bW.toNat_lt) hma32
              rwa [link_bv64_eq_ofNat_u32, link_u32_ofNat_eq_self] at h
            have hG : bvpGateMatch bs nodesOff.toNat nCore.toNat (UInt32.ofNat ma.toNat)
                (UInt32.ofNat mb.toNat) (UInt32.ofNat tl.toNat) =
                ((BitVec.ofNat 64 opW.toNat == 3) &&
                  (((BitVec.ofNat 64 aW.toNat == ma) && (BitVec.ofNat 64 bW.toNat == mb)) ||
                   ((BitVec.ofNat 64 aW.toNat == mb) && (BitVec.ofNat 64 bW.toNat == ma)))) := by
              unfold bvpGateMatch
              rw [hma0, hmb0, hcomp, hc0', hma1, hc1b, hmb1, hc2b, hmab, hc3b]
              dsimp only [↓reduceIte]
              rw [hTlN]
              have hCnd : (tl.toNat % 2 == 0 && decide (2 ≤ tl.toNat) &&
                  decide (tl.toNat < nCore.toNat)) = true := by
                simp [hEvNat, hGe2Nat, hLtCNat]
              simp only [Bool.false_eq_true, ↓reduceIte, hCnd]
              dsimp only [opW, aW, bW] at hOpEq heq1 heq2 heq3 heq4
              rw [hOpEq, heq1, heq2, heq3, heq4]
            rw [hG] at hQ
            by_cases h : (BitVec.ofNat 64 opW.toNat = 3#64 ∧
              ((BitVec.ofNat 64 aW.toNat = ma ∧ BitVec.ofNat 64 bW.toNat = mb) ∨
               (BitVec.ofNat 64 aW.toNat = mb ∧ BitVec.ofNat 64 bW.toNat = ma)))
            · have h' := h; dsimp only [opW, aW, bW] at h'
              simp [h, h'] at hQ ⊢; exact hQ
            · have h' := h; dsimp only [opW, aW, bW] at h'
              simp [h, h'] at hQ ⊢; exact hQ
          · have hCndF : (tl.toNat % 2 == 0 && decide (2 ≤ tl.toNat) &&
                decide (tl.toNat < nCore.toNat)) = false := by
              cases hc : (tl.toNat % 2 == 0 && decide (2 ≤ tl.toNat) &&
                  decide (tl.toNat < nCore.toNat))
              · rfl
              · simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
                have hEvBv : tl &&& 1 = 0 := BitVec.eq_of_toNat_eq (by
                  rw [link_bv64_and1_toNat]; exact hc.1.1)
                have hGe2Bv : (2#64).ule tl = true := by
                  rw [BitVec.ule]; exact decide_eq_true hc.1.2
                have hLtCBv : tl.ult nCore = true := by
                  rw [BitVec.ult]; exact decide_eq_true hc.2
                simp [hLtCBv] at hBNo
                exact absurd (hBNo hEvBv) (by rw [hGe2Bv]; decide)
            have hG : bvpGateMatch bs nodesOff.toNat nCore.toNat (UInt32.ofNat ma.toNat)
                (UInt32.ofNat mb.toNat) (UInt32.ofNat tl.toNat) = false := by
              unfold bvpGateMatch
              rw [hma0, hmb0, hcomp, hc0', hma1, hc1b, hmb1, hc2b, hmab, hc3b]
              dsimp only [↓reduceIte]
              rw [hTlN, hCndF]; rfl
            rw [hG] at hQ; exact hQ

theorem mulCutLinkCheckBvpVarBounds_wp (Γ : Env)
    (hRead : ∀ xs m Q X, readU32Spec xs m Q X → Γ "mul_cut_read_u32" [i64, i64] [i64] xs m Q X) :
    ∀ xs m Q X, checkBvpVarBoundsSpec xs m Q X →
      Func.wp Γ mulCutLinkCheckBvpVarBoundsFn.body xs m Q X := by
  rintro ⟨witBuf, offV, nVars, nPi, ⟨⟩⟩ m Q X ⟨witBs, R, hNV, hNP, hLen, hL64, hm, hQ⟩
  have hMC : mulCutMaxCount = 268435456 := rfl
  dsimp only [Func.wp, mulCutLinkCheckBvpVarBoundsFn]
  refine wp_loop_group
    (fun rem (kV, ()) mL => m = mL ∧ ∃ k : Nat, k ≤ nVars.toNat ∧ rem = nVars.toNat - k ∧
      kV = BitVec.ofNat 64 k ∧
      ∀ j < k, 1 ≤ (word32At witBs (offV.toNat + j)).toNat ∧
        (word32At witBs (offV.toNat + j)).toNat ≤ nPi.toNat)
    ?_ (fun J hJ => by
      t_wp_unfold
      exact hJ nVars.toNat (0#64, ()) m ⟨rfl, 0, Nat.zero_le _, by omega, rfl, fun _ h => by omega⟩)
  rintro J rem ⟨kV, ⟨⟩⟩ mL hlt ⟨rfl, k, hkLe, hrem, rfl, hPrev⟩
  dsimp only [Blocks.get_here]; t_wp_unfold
  have hkN : (BitVec.ofNat 64 k).toNat = k := link_bv64_ofNat_toNat_lt (by omega)
  refine ⟨fun hDone => ?_, fun hCont => ?_⟩
  · have hGe : nVars.toNat ≤ k := by simp [BitVec.ule, hkN] at hDone; exact hDone
    exact hQ 1#64 fun _ j hj => hPrev j (by omega)
  · have hkLt : k < nVars.toNat := by simp [BitVec.ule, hkN] at hCont; exact hCont
    have hIdx : (offV + BitVec.ofNat 64 k).toNat = offV.toNat + k := by
      rw [link_bv64_add_toNat (by bv64_nat; rw [hkN]; omega), hkN]
    refine linkStepRead hRead hm hL64 hIdx (by omega) ?_; t_wp_unfold
    refine ⟨fun hOk => ?_, fun _ => hQ 0#64 (fun h => by cases h)⟩
    simp only [Bool.and_eq_true, BitVec.ule, decide_eq_true_eq, link_bv64_eq_ofNat_u32] at hOk
    have hNext : BitVec.ofNat 64 k + 1 = BitVec.ofNat 64 (k + 1) := by
      apply BitVec.eq_of_toNat_eq
      rw [link_bv64_add_toNat (by bv64_nat; rw [hkN]; omega), hkN,
          link_bv64_ofNat_toNat_lt (by omega)]; rfl
    refine hlt (nVars.toNat - (k + 1)) _ m (by omega)
      ⟨rfl, k + 1, by omega, rfl, hNext, fun j hj => ?_⟩
    by_cases hjk : j < k
    · exact hPrev j hjk
    · have : j = k := by omega
      subst this; exact hOk

theorem mulCutLinkCheckBvpPiMap_wp (Γ : Env)
    (hRead : ∀ xs m Q X, readU32Spec xs m Q X → Γ "mul_cut_read_u32" [i64, i64] [i64] xs m Q X)
    (hVb : ∀ xs m Q X, checkBvpVarBoundsSpec xs m Q X →
      Γ "mul_cut_link_check_bvp_var_bounds" [i64, i64, i64, i64] [i64] xs m Q X) :
    ∀ xs m Q X, checkBvpPiMapSpec xs m Q X →
      Func.wp Γ mulCutLinkCheckBvpPiMapFn.body xs m Q X := by
  rintro ⟨bvpBuf, witBuf, offV, offP, nPi, nCore, ⟨⟩⟩ m Q X
    ⟨bvpBs, witBs, Rb, Rw, h32, hNV, hNP, hNC, hBL, hB64, hWV, hWP, hW64, hmB, hmW, hQ⟩
  have hMC : mulCutMaxCount = 268435456 := rfl
  let nVars := (word32At bvpBs 2).toNat
  let nodesOff := 10 + 2 * nVars
  dsimp only [Func.wp, mulCutLinkCheckBvpPiMapFn]
  refine linkStepRead hRead hmB hB64 (n := 2) rfl (by omega) ?_; t_wp_unfold
  refine linkStepCall (fun (r0, ()) m1 => m = m1 ∧
      (r0 = 1#64 → ∀ k < nVars,
        1 ≤ (word32At witBs (offV.toNat + k)).toNat ∧
        (word32At witBs (offV.toNat + k)).toNat ≤ nPi.toNat))
    (hVb _ m _ X ?_) ?_
  · dsimp only [vals, Arg.val, checkBvpVarBoundsSpec]
    exact ⟨witBs, Rw, by rw [link_bv64_eq_ofNat_u32]; exact hNV, hNP,
      by rw [link_bv64_eq_ofNat_u32]; exact hWV, hW64, hmW, fun rc hrc => ⟨rfl, by
        rw [link_bv64_eq_ofNat_u32] at hrc; exact hrc⟩⟩
  · rintro ⟨r0, ⟨⟩⟩ m1 ⟨rfl, hR0⟩; t_wp_unfold
    refine ⟨fun hR01 => ?_, fun _ => hQ 0#64 (fun h => by cases h)⟩
    have hVarsBnd := hR0 hR01
    have hNoBv : ((10 : BitVec 64) +
        ((BitVec.ofNat 64 nVars) <<< 1)).toNat = nodesOff := by
      have h2 : (((BitVec.ofNat 64 nVars) <<< 1)).toNat = 2 * nVars := by
        rw [link_bv64_shl1_toNat (by rw [link_bv64_eq_ofNat_u32]; omega), link_bv64_eq_ofNat_u32]
      rw [link_bv64_add_toNat (by bv64_nat; rw [h2]; simp; omega), h2]; rfl
    refine wp_loop_group
      (fun rem (vV, ()) mL => m = mL ∧ ∃ v : Nat, v ≤ nPi.toNat ∧ rem = nPi.toNat - v ∧
        vV = BitVec.ofNat 64 v ∧
        ∀ u < v,
          let nd := word32At witBs (offP.toNat + u)
          nd ≠ mulCutLinkUnmapped →
            nd.toNat % 2 = 0 ∧ 2 ≤ nd.toNat ∧ nd.toNat < nCore.toNat ∧
            (word32At bvpBs (nodesOff + 5 * nd.toNat)).toNat = BVProgInit.opVar ∧
            let k := (word32At bvpBs (nodesOff + 5 * nd.toNat + 2)).toNat
            k < nVars ∧ (word32At witBs (offV.toNat + k)).toNat = u + 1)
      ?_ (fun J hJ => by
        t_wp_unfold
        exact hJ nPi.toNat (0#64, ()) m ⟨rfl, 0, Nat.zero_le _, by omega, rfl, fun _ h => by omega⟩)
    rintro J rem ⟨vV, ⟨⟩⟩ mL hlt ⟨rfl, v, hvLe, hrem, rfl, hPrev⟩
    dsimp only [Blocks.get_here]; t_wp_unfold
    have hvN : (BitVec.ofNat 64 v).toNat = v := link_bv64_ofNat_toNat_lt (by omega)
    refine ⟨fun hDone => ?_, fun hCont => ?_⟩
    · have hGe : nPi.toNat ≤ v := by simp [BitVec.ule, hvN] at hDone; exact hDone
      refine hQ 1#64 fun _ => ⟨by simp [readWords], by simp [readWords], ?_, ?_⟩
      · intro k hk; rw [link_readWords_getD hk]; exact hVarsBnd k hk
      · intro u hu; dsimp only; rw [link_readWords_getD hu]; intro hNe
        have hP := hPrev u (by omega) hNe
        refine ⟨hP.1, hP.2.1, hP.2.2.1, hP.2.2.2.1, hP.2.2.2.2.1, ?_⟩
        rw [link_readWords_getD hP.2.2.2.2.1]; exact hP.2.2.2.2.2
    · have hvLt : v < nPi.toNat := by simp [BitVec.ule, hvN] at hCont; exact hCont
      have hPidx : (offP + BitVec.ofNat 64 v).toNat = offP.toNat + v := by
        rw [link_bv64_add_toNat (by bv64_nat; rw [hvN]; omega), hvN]
      refine linkStepRead hRead hmW hW64 hPidx (by omega) ?_; t_wp_unfold
      let nd := word32At witBs (offP.toNat + v)
      have hNext : BitVec.ofNat 64 v + 1 = BitVec.ofNat 64 (v + 1) := by
        apply BitVec.eq_of_toNat_eq
        rw [link_bv64_add_toNat (by bv64_nat; rw [hvN]; omega), hvN,
            link_bv64_ofNat_toNat_lt (by omega)]; rfl
      refine ⟨fun hUn => ?_, fun hNotUn => ?_⟩
      · have hEqUn := link_bv64_eq_unmapped hUn
        refine hlt (nPi.toNat - (v + 1)) _ m (by omega)
          ⟨rfl, v + 1, by omega, rfl, hNext, fun u hu => ?_⟩
        by_cases huv : u < v
        · exact hPrev u huv
        · have : u = v := by omega
          subst this; dsimp only; intro hNe; exact absurd hEqUn hNe
      · refine ⟨fun hBOk => ?_, fun _ => hQ 0#64 (fun h => by cases h)⟩
        simp only [Bool.and_eq_true, beq_iff_eq, BitVec.ule, BitVec.ult, decide_eq_true_eq,
          link_bv64_eq_ofNat_u32] at hBOk
        rcases hBOk with ⟨⟨hEv, hGe2⟩, hLtC⟩
        have hEvNat : nd.toNat % 2 = 0 := by
          have ht := congrArg BitVec.toNat hEv
          rw [link_bv64_and1_toNat, link_bv64_eq_ofNat_u32] at ht; exact ht
        have hGe2Nat : 2 ≤ nd.toNat := hGe2
        have hLtCNat : nd.toNat < nCore.toNat := hLtC
        have hNp : ((10 : BitVec 64) + ((BitVec.ofNat 64 nVars) <<< 1) +
            (((BitVec.ofNat 64 nd.toNat) <<< 2) +
              BitVec.ofNat 64 nd.toNat)).toNat = nodesOff + 5 * nd.toNat := by
          have h5 := link_bv64_mul5_toNat (x := BitVec.ofNat 64 nd.toNat)
            (by rw [link_bv64_eq_ofNat_u32]; omega)
          rw [link_bv64_eq_ofNat_u32] at h5
          rw [link_bv64_add_toNat (by bv64_nat; rw [hNoBv, h5]; omega), hNoBv, h5]
        have hNpa : ((10 : BitVec 64) + ((BitVec.ofNat 64 nVars) <<< 1) +
            (((BitVec.ofNat 64 nd.toNat) <<< 2) +
              BitVec.ofNat 64 nd.toNat) + 2).toNat = nodesOff + 5 * nd.toNat + 2 := by
          rw [link_bv64_add_toNat (by bv64_nat; rw [hNp]; omega), hNp]; rfl
        refine linkStepRead hRead hmB hB64 hNp (by omega) ?_; t_wp_unfold
        refine linkStepRead hRead hmB hB64 hNpa (by omega) ?_; t_wp_unfold
        refine ⟨fun hOkK => ?_, fun _ => hQ 0#64 (fun h => by cases h)⟩
        simp only [Bool.and_eq_true, beq_iff_eq, BitVec.ult, decide_eq_true_eq,
          link_bv64_eq_ofNat_u32] at hOkK
        rcases hOkK with ⟨hOpEq, hKLt⟩
        have hOpVar : (word32At bvpBs (nodesOff + 5 * nd.toNat)).toNat = BVProgInit.opVar := by
          have ht := congrArg BitVec.toNat hOpEq; rw [link_bv64_eq_ofNat_u32] at ht; exact ht
        let k := (word32At bvpBs (nodesOff + 5 * nd.toNat + 2)).toNat
        have hVidx : (offV + BitVec.ofNat 64 k).toNat = offV.toNat + k := by
          rw [link_bv64_add_toNat (by bv64_nat; rw [link_bv64_eq_ofNat_u32]; omega),
        link_bv64_eq_ofNat_u32]
        refine linkStepRead hRead hmW hW64 hVidx (by omega) ?_; t_wp_unfold
        refine ⟨fun hPOk => ?_, fun _ => hQ 0#64 (fun h => by cases h)⟩
        have hPvEq : (word32At witBs (offV.toNat + k)).toNat = v + 1 := by
          have ht := congrArg BitVec.toNat hPOk
          rw [link_bv64_eq_ofNat_u32, link_bv64_add_toNat (by bv64_nat; rw [hvN]; omega), hvN] at ht
          exact ht
        refine hlt (nPi.toNat - (v + 1)) _ m (by omega)
          ⟨rfl, v + 1, by omega, rfl, hNext, fun u hu => ?_⟩
        by_cases huv : u < v
        · exact hPrev u huv
        · have : u = v := by omega
          subst this; dsimp only; intro _; exact ⟨hEvNat, hGe2Nat, hLtCNat, hOpVar, hKLt, hPvEq⟩

theorem mulCutLinkMapBvpLit_wp (Γ : Env)
    (hRead : ∀ xs m Q X, readU32Spec xs m Q X → Γ "mul_cut_read_u32" [i64, i64] [i64] xs m Q X) :
    ∀ xs m Q X, mapBvpLitSpec xs m Q X →
      Func.wp Γ mulCutLinkMapBvpLitFn.body xs m Q X := by
  rintro ⟨witBuf, offP, offL, nPi, lit, ⟨⟩⟩ m Q X
    ⟨witBs, R, nLane, hLit32, hNP, hNL, hBnd, hLP, hLL, hL64, hm, hQ⟩
  dsimp only [Func.wp, mulCutLinkMapBvpLitFn]; t_wp_unfold
  have hv : (lit >>> 1).toNat = lit.toNat / 2 := link_bv64_lshr_toNat lit 1
  have huV : (UInt32.ofNat lit.toNat >>> 1).toNat = lit.toNat / 2 := by
    rw [link_u32_lsr1_toNat, link_u32_ofNat_toNat_lt hLit32]
  refine ⟨fun hIs0 => ?_, fun hNe0 => ?_⟩
  · have hv0 : lit.toNat / 2 = 0 := by
      have ht := congrArg BitVec.toNat hIs0; rw [hv] at ht; exact ht
    have hM : mapLaneToBvpLit nPi.toNat (readWords witBs offP.toNat nPi.toNat)
        (readWords witBs offL.toNat nLane) (UInt32.ofNat lit.toNat) =
        UInt32.ofNat lit.toNat &&& 1 := by
      unfold mapLaneToBvpLit; rw [huV]; simp [hv0]
    rw [hM] at hQ
    have hInvEq : lit &&& 1 = BitVec.ofNat 64 (UInt32.ofNat lit.toNat &&& 1).toNat := by
      apply BitVec.eq_of_toNat_eq
      rw [link_bv64_and1_toNat, link_u32_and1_toNat, link_u32_ofNat_toNat_lt hLit32,
          link_bv64_ofNat_toNat_lt (by omega)]
    rw [hInvEq]; exact hQ
  · have hvPos : lit.toNat / 2 ≠ 0 := fun h0 =>
      hNe0 (BitVec.eq_of_toNat_eq (by rw [hv]; exact h0))
    refine ⟨fun hIsPi => ?_, fun hGtPi => ?_⟩
    · have hvLe : lit.toNat / 2 ≤ nPi.toNat := by
        rw [BitVec.ule, hv] at hIsPi; exact of_decide_eq_true hIsPi
      have hIdx : (offP + ((lit >>> 1) - 1)).toNat = offP.toNat + (lit.toNat / 2 - 1) := by
        have h1 : ((lit >>> 1) - 1).toNat = lit.toNat / 2 - 1 := by
          rw [link_bv64_sub_toNat (by bv64_nat; rw [hv]; omega), hv]; rfl
        rw [link_bv64_add_toNat (by bv64_nat; rw [h1]; omega), h1]
      refine linkStepRead hRead hm hL64 hIdx (by omega) ?_; t_wp_unfold
      let nd := word32At witBs (offP.toNat + (lit.toNat / 2 - 1))
      refine ⟨fun hUn => ?_, fun hNotUn => ?_⟩
      · have hEqUn := link_bv64_eq_unmapped hUn
        have hM : mapLaneToBvpLit nPi.toNat (readWords witBs offP.toNat nPi.toNat)
            (readWords witBs offL.toNat nLane) (UInt32.ofNat lit.toNat) = mulCutLinkUnmapped := by
          unfold mapLaneToBvpLit; rw [huV]
          simp [hvPos, hvLe, link_readWords_getD (by omega : lit.toNat / 2 - 1 < nPi.toNat), hEqUn]
        rw [hM] at hQ; exact hQ
      · have hNeUn := link_bv64_ne_unmapped hNotUn
        have hM : mapLaneToBvpLit nPi.toNat (readWords witBs offP.toNat nPi.toNat)
            (readWords witBs offL.toNat nLane) (UInt32.ofNat lit.toNat) =
            nd ^^^ (UInt32.ofNat lit.toNat &&& 1) := by
          unfold mapLaneToBvpLit; rw [huV]
          simp [hvPos, hvLe, link_readWords_getD (by omega : lit.toNat / 2 - 1 < nPi.toNat),
            hNeUn, nd]
        rw [hM] at hQ
        have hXor := link_u32_ofNat_xor_and1_bv64 nd.toNat_lt hLit32
        rw [link_u32_ofNat_eq_self, BitVec.ofNat_toNat, BitVec.setWidth_eq] at hXor
        rw [hXor]; exact hQ
    · have hvGt : nPi.toNat < lit.toNat / 2 := by
        rw [BitVec.ule, hv] at hGtPi; exact Nat.lt_of_not_ge (of_decide_eq_false hGtPi)
      have hIdx : (offL + ((lit >>> 1) - nPi - 1)).toNat =
          offL.toNat + (lit.toNat / 2 - nPi.toNat - 1) := by
        have h1 : ((lit >>> 1) - nPi).toNat = lit.toNat / 2 - nPi.toNat := by
          rw [link_bv64_sub_toNat (by bv64_nat; rw [hv]; omega), hv]
        have h2 : ((lit >>> 1) - nPi - 1).toNat = lit.toNat / 2 - nPi.toNat - 1 := by
          rw [link_bv64_sub_toNat (by bv64_nat; rw [h1]; omega), h1]; rfl
        rw [link_bv64_add_toNat (by bv64_nat; rw [h2]; omega), h2]
      refine linkStepRead hRead hm hL64 hIdx (by omega) ?_; t_wp_unfold
      let nd := word32At witBs (offL.toNat + (lit.toNat / 2 - nPi.toNat - 1))
      refine ⟨fun hUn => ?_, fun hNotUn => ?_⟩
      · have hEqUn := link_bv64_eq_unmapped hUn
        have hM : mapLaneToBvpLit nPi.toNat (readWords witBs offP.toNat nPi.toNat)
            (readWords witBs offL.toNat nLane) (UInt32.ofNat lit.toNat) = mulCutLinkUnmapped := by
          unfold mapLaneToBvpLit; rw [huV]
          simp [hvPos, show ¬ (lit.toNat / 2 ≤ nPi.toNat) by omega,
            link_readWords_getD (by omega : lit.toNat / 2 - nPi.toNat - 1 < nLane), hEqUn]
        rw [hM] at hQ; exact hQ
      · have hNeUn := link_bv64_ne_unmapped hNotUn
        have hM : mapLaneToBvpLit nPi.toNat (readWords witBs offP.toNat nPi.toNat)
            (readWords witBs offL.toNat nLane) (UInt32.ofNat lit.toNat) =
            nd ^^^ (UInt32.ofNat lit.toNat &&& 1) := by
          unfold mapLaneToBvpLit; rw [huV]
          simp [hvPos, show ¬ (lit.toNat / 2 ≤ nPi.toNat) by omega,
            link_readWords_getD (by omega : lit.toNat / 2 - nPi.toNat - 1 < nLane), hNeUn, nd]
        rw [hM] at hQ
        have hXor := link_u32_ofNat_xor_and1_bv64 nd.toNat_lt hLit32
        rw [link_u32_ofNat_eq_self, BitVec.ofNat_toNat, BitVec.setWidth_eq] at hXor
        rw [hXor]; exact hQ

theorem mulCutLinkCheckLaneGates_wp (Γ : Env)
    (hRead : ∀ xs m Q X, readU32Spec xs m Q X → Γ "mul_cut_read_u32" [i64, i64] [i64] xs m Q X)
    (hMap : ∀ xs m Q X, mapBvpLitSpec xs m Q X →
      Γ "mul_cut_link_map_bvp_lit" [i64, i64, i64, i64, i64] [i64] xs m Q X)
    (hGm : ∀ xs m Q X, bvpGateMatchSpec xs m Q X →
      Γ "mul_cut_link_bvp_gate_match" [i64, i64, i64, i64, i64, i64] [i64] xs m Q X) :
    ∀ xs m Q X, checkLaneGatesSpec xs m Q X →
      Func.wp Γ mulCutLinkCheckLaneGatesFn.body xs m Q X := by
  rintro ⟨bvpBuf, cutBuf, witBuf, offP, offL, nCore, ⟨⟩⟩ m Q X
    ⟨bvpBs, cutBs, witBs, Rb, Rc, Rw, h32, h24,
     hPiM, hOutM, hTgtM, hLaneM, hNV, hNC,
     hBL, hB64, hCL, hC64, hWP, hWL, hW64, hmB, hmC, hmW, hQ⟩
  have hMC : mulCutMaxCount = 268435456 := rfl
  let nPi := (word32At cutBs 0).toNat
  let nOut := (word32At cutBs 2).toNat
  let nTgt := (word32At cutBs 3).toNat
  let nLane := (word32At cutBs 4).toNat
  let offLane := 6 + 2 * nTgt + nOut
  let nVars := (word32At bvpBs 2).toNat
  let nodesOff := 10 + 2 * nVars
  dsimp only [Func.wp, mulCutLinkCheckLaneGatesFn]
  refine linkStepRead hRead hmC hC64 (n := 0) rfl (by omega) ?_; t_wp_unfold
  refine linkStepRead hRead hmC hC64 (n := 2) rfl (by omega) ?_; t_wp_unfold
  refine linkStepRead hRead hmC hC64 (n := 3) rfl (by omega) ?_; t_wp_unfold
  refine linkStepRead hRead hmC hC64 (n := 4) rfl (by omega) ?_; t_wp_unfold
  refine linkStepRead hRead hmB hB64 (n := 2) rfl (by omega) ?_; t_wp_unfold
  have hOffLBv : ((6 : BitVec 64) + ((BitVec.ofNat 64 nTgt) <<< 1) +
      BitVec.ofNat 64 nOut).toNat = offLane := by
    have ht2 : (((BitVec.ofNat 64 nTgt) <<< 1)).toNat = 2 * nTgt := by
      rw [link_bv64_shl1_toNat (by rw [link_bv64_eq_ofNat_u32]; omega), link_bv64_eq_ofNat_u32]
    have h0 : ((6 : BitVec 64) +
        ((BitVec.ofNat 64 nTgt) <<< 1)).toNat = 6 + 2 * nTgt := by
      rw [link_bv64_add_toNat (by bv64_nat; rw [ht2]; simp; omega), ht2]; rfl
    rw [link_bv64_add_toNat (by bv64_nat; rw [h0, link_bv64_eq_ofNat_u32]; omega), h0,
        link_bv64_eq_ofNat_u32]
  have hNoBv : ((10 : BitVec 64) +
      ((BitVec.ofNat 64 nVars) <<< 1)).toNat = nodesOff := by
    have h2 : (((BitVec.ofNat 64 nVars) <<< 1)).toNat = 2 * nVars := by
      rw [link_bv64_shl1_toNat (by rw [link_bv64_eq_ofNat_u32]; omega), link_bv64_eq_ofNat_u32]
    rw [link_bv64_add_toNat (by bv64_nat; rw [h2]; simp; omega), h2]; rfl
  have hLim0 : (BitVec.ofNat 64 nPi + 1).toNat = nPi + 1 := by
    rw [link_bv64_add_toNat (by bv64_nat; rw [link_bv64_eq_ofNat_u32]; omega),
        link_bv64_eq_ofNat_u32]; rfl
  let piToBvp := readWords witBs offP.toNat nPi
  let laneMap := readWords witBs offL.toNat nLane
  refine wp_loop_group
    (fun rem (iV, ()) mL => m = mL ∧ ∃ i : Nat, i ≤ nLane ∧ rem = nLane - i ∧
      iV = BitVec.ofNat 64 i ∧
      ∀ k < i,
        let tl := laneMap.getD k mulCutLinkUnmapped
        tl ≠ mulCutLinkUnmapped →
          let (la, lb) := (readAndPairs cutBs offLane nLane).getD k (0, 0)
          let ma := mapLaneToBvpLit nPi piToBvp laneMap la
          let mb := mapLaneToBvpLit nPi piToBvp laneMap lb
          tl.toNat < nCore.toNat ∧
          (la >>> 1).toNat < nPi + 1 + k ∧ (lb >>> 1).toNat < nPi + 1 + k ∧
          ma ≠ mulCutLinkUnmapped ∧ mb ≠ mulCutLinkUnmapped ∧
          bvpGateMatch bvpBs nodesOff nCore.toNat ma mb tl = true)
    ?_ (fun J hJ => by
      t_wp_unfold
      exact hJ nLane (0#64, ()) m ⟨rfl, 0, Nat.zero_le _, by omega, rfl, fun _ h => by omega⟩)
  rintro J rem ⟨iV, ⟨⟩⟩ mL hlt ⟨rfl, i, hiLe, hrem, rfl, hPrev⟩
  dsimp only [Blocks.get_here]; t_wp_unfold
  have hiN : (BitVec.ofNat 64 i).toNat = i := link_bv64_ofNat_toNat_lt (by omega)
  refine ⟨fun hDone => ?_, fun hCont => ?_⟩
  · have hGe : nLane ≤ i := by simp [BitVec.ule, hiN] at hDone; exact hDone
    exact hQ 1#64 fun _ k hk => hPrev k (by omega)
  · have hiLt : i < nLane := by simp [BitVec.ule, hiN] at hCont; exact hCont
    have hMidx : (offL + BitVec.ofNat 64 i).toNat = offL.toNat + i := by
      rw [link_bv64_add_toNat (by bv64_nat; rw [hiN]; omega), hiN]
    refine linkStepRead hRead hmW hW64 hMidx (by omega) ?_; t_wp_unfold
    let tl := word32At witBs (offL.toNat + i)
    have hNext : BitVec.ofNat 64 i + 1 = BitVec.ofNat 64 (i + 1) := by
      apply BitVec.eq_of_toNat_eq
      rw [link_bv64_add_toNat (by bv64_nat; rw [hiN]; omega), hiN,
          link_bv64_ofNat_toNat_lt (by omega)]; rfl
    refine ⟨fun hUn => ?_, fun hNotUn => ?_⟩
    · have hEqUn := link_bv64_eq_unmapped hUn
      refine hlt (nLane - (i + 1)) _ m (by omega)
        ⟨rfl, i + 1, by omega, rfl, hNext, fun k hk => ?_⟩
      by_cases hki : k < i
      · exact hPrev k hki
      · have : k = i := by omega
        subst this
        dsimp only [laneMap]
        rw [link_readWords_getD hiLt]
        intro hNe; exact absurd hEqUn hNe
    · refine ⟨fun hTlLt => ?_, fun _ => hQ 0#64 (fun h => by cases h)⟩
      have hTlCore : tl.toNat < nCore.toNat := by
        rw [BitVec.ult, link_bv64_eq_ofNat_u32] at hTlLt; exact of_decide_eq_true hTlLt
      have hIa : ((6 : BitVec 64) + ((BitVec.ofNat 64 nTgt) <<< 1) +
          BitVec.ofNat 64 nOut + ((BitVec.ofNat 64 i) <<< 1)).toNat =
          offLane + 2 * i := by
        have hi2 : (((BitVec.ofNat 64 i) <<< 1)).toNat = 2 * i := by
          rw [link_bv64_shl1_toNat (by rw [hiN]; omega), hiN]
        rw [link_bv64_add_toNat (by bv64_nat; rw [hOffLBv, hi2]; omega), hOffLBv, hi2]
      have hIb : ((6 : BitVec 64) + ((BitVec.ofNat 64 nTgt) <<< 1) +
          BitVec.ofNat 64 nOut + ((BitVec.ofNat 64 i) <<< 1) + 1).toNat =
          offLane + 2 * i + 1 := by
        rw [link_bv64_add_toNat (by bv64_nat; rw [hIa]; omega), hIa]; rfl
      refine linkStepRead hRead hmC hC64 hIa (by omega) ?_; t_wp_unfold
      refine linkStepRead hRead hmC hC64 hIb (by omega) ?_; t_wp_unfold
      let la := word32At cutBs (offLane + 2 * i)
      let lb := word32At cutBs (offLane + 2 * i + 1)
      refine ⟨fun hOkAB => ?_, fun _ => hQ 0#64 (fun h => by cases h)⟩
      have hLim : (BitVec.ofNat 64 nPi + 1 + BitVec.ofNat 64 i).toNat = nPi + 1 + i := by
        rw [link_bv64_add_toNat (by bv64_nat; rw [hLim0, hiN]; omega), hLim0, hiN]
      have hVa : (BitVec.ofNat 64 la.toNat >>> 1).toNat = (la >>> 1).toNat := by
        rw [link_bv64_lshr_toNat, link_bv64_eq_ofNat_u32, link_u32_lsr1_toNat]
      have hVb : (BitVec.ofNat 64 lb.toNat >>> 1).toNat = (lb >>> 1).toNat := by
        rw [link_bv64_lshr_toNat, link_bv64_eq_ofNat_u32, link_u32_lsr1_toNat]
      dsimp only [la, lb, nPi] at hVa hVb hLim
      simp only [Bool.and_eq_true, BitVec.ult, decide_eq_true_eq, hLim, hVa, hVb] at hOkAB
      rcases hOkAB with ⟨hLaBnd, hLbBnd⟩
      let ma := mapLaneToBvpLit nPi piToBvp laneMap la
      let mb := mapLaneToBvpLit nPi piToBvp laneMap lb
      refine linkStepCall (fun (r, ()) m1 => m = m1 ∧ r = BitVec.ofNat 64 ma.toNat)
        (hMap _ m _ X ?_) ?_
      · dsimp only [vals, Arg.val, mapBvpLitSpec]
        refine ⟨witBs, Rw, nLane, by rw [link_bv64_eq_ofNat_u32]; exact la.toNat_lt,
          by rw [link_bv64_eq_ofNat_u32]; exact hPiM, hLaneM,
          by rw [link_bv64_eq_ofNat_u32, link_bv64_eq_ofNat_u32]
             have h1 : (la >>> 1).toNat < nPi + 1 + i := hLaBnd
             rw [link_u32_lsr1_toNat] at h1; dsimp only [la] at h1; omega,
          by rw [link_bv64_eq_ofNat_u32]; exact hWP, hWL, hW64, hmW, ⟨rfl, ?_⟩⟩
        rw [link_bv64_eq_ofNat_u32, link_bv64_eq_ofNat_u32, link_u32_ofNat_eq_self]
      · rintro ⟨rA, ⟨⟩⟩ m1 ⟨rfl, rfl⟩; t_wp_unfold
        refine linkStepCall (fun (r, ()) m2 => m = m2 ∧ r = BitVec.ofNat 64 mb.toNat)
          (hMap _ m _ X ?_) ?_
        · dsimp only [vals, Arg.val, mapBvpLitSpec]
          refine ⟨witBs, Rw, nLane, by rw [link_bv64_eq_ofNat_u32]; exact lb.toNat_lt,
            by rw [link_bv64_eq_ofNat_u32]; exact hPiM, hLaneM,
            by rw [link_bv64_eq_ofNat_u32, link_bv64_eq_ofNat_u32]
               have h1 : (lb >>> 1).toNat < nPi + 1 + i := hLbBnd
               rw [link_u32_lsr1_toNat] at h1; dsimp only [lb] at h1; omega,
            by rw [link_bv64_eq_ofNat_u32]; exact hWP, hWL, hW64, hmW, ⟨rfl, ?_⟩⟩
          rw [link_bv64_eq_ofNat_u32, link_bv64_eq_ofNat_u32, link_u32_ofNat_eq_self]
        · rintro ⟨rB, ⟨⟩⟩ m2 ⟨rfl, rfl⟩; t_wp_unfold
          refine ⟨fun hMOk => ?_, fun _ => hQ 0#64 (fun h => by cases h)⟩
          simp only [Bool.and_eq_true, bne_iff_ne] at hMOk
          have hMaNe : ma ≠ mulCutLinkUnmapped := link_bv64_ne_unmapped hMOk.1
          have hMbNe : mb ≠ mulCutLinkUnmapped := link_bv64_ne_unmapped hMOk.2
          refine linkStepCall (fun (rgm, ()) m3 => m = m3 ∧
              rgm = BitVec.ofNat 64
                (if bvpGateMatch bvpBs nodesOff nCore.toNat ma mb tl then 1 else 0))
            (hGm _ m _ X ?_) ?_
          · dsimp only [vals, Arg.val, bvpGateMatchSpec]
            refine ⟨bvpBs, Rb,
              by rw [link_bv64_eq_ofNat_u32]; exact ma.toNat_lt,
              by rw [link_bv64_eq_ofNat_u32]; exact mb.toNat_lt,
              by rw [link_bv64_eq_ofNat_u32]; exact tl.toNat_lt,
              hNC, by rw [hNoBv]; exact hBL, hB64, hmB, ⟨rfl, ?_⟩⟩
            dsimp only [nVars] at hNoBv
            simp only [hNoBv, link_bv64_eq_ofNat_u32, link_u32_ofNat_eq_self]
            rfl
          · rintro ⟨rgm, ⟨⟩⟩ m3 ⟨rfl, rfl⟩; t_wp_unfold
            refine ⟨fun hGmOk => ?_, fun _ => hQ 0#64 (fun h => by cases h)⟩
            have hGmTrue : bvpGateMatch bvpBs nodesOff nCore.toNat ma mb tl = true := by
              cases hg : bvpGateMatch bvpBs nodesOff nCore.toNat ma mb tl
              · simp [hg] at hGmOk
              · rfl
            refine hlt (nLane - (i + 1)) _ m (by omega)
              ⟨rfl, i + 1, by omega, rfl, hNext, fun k hk => ?_⟩
            by_cases hki : k < i
            · exact hPrev k hki
            · have : k = i := by omega
              subst this
              dsimp only
              rw [show laneMap.getD k mulCutLinkUnmapped = word32At witBs (offL.toNat + k) from
                link_readWords_getD hiLt]
              intro _
              have hG : (readAndPairs cutBs offLane nLane).getD k (0, 0) = (la, lb) :=
                link_readAndPairs_getD hiLt
              simp only [Array.getD] at hG
              rw [hG]
              exact ⟨hTlCore, hLaBnd, hLbBnd, hMaNe, hMbNe, hGmTrue⟩

theorem mulCutLinkCheckLaneOuts_wp (Γ : Env)
    (hRead : ∀ xs m Q X, readU32Spec xs m Q X → Γ "mul_cut_read_u32" [i64, i64] [i64] xs m Q X)
    (hMap : ∀ xs m Q X, mapBvpLitSpec xs m Q X →
      Γ "mul_cut_link_map_bvp_lit" [i64, i64, i64, i64, i64] [i64] xs m Q X) :
    ∀ xs m Q X, checkLaneOutsSpec xs m Q X →
      Func.wp Γ mulCutLinkCheckLaneOutsFn.body xs m Q X := by
  rintro ⟨bvpBuf, cutBuf, witBuf, offP, offL, packed, ⟨⟩⟩ m Q X
    ⟨bvpBs, cutBs, witBs, Rb, Rc, Rw, lo, sliceLen, side,
     hSL1, hSLM, hSide, hLoHi, hPack, h32, h24,
     hPiM, hCutM, hOutM, hTgtM, hLaneM, hNV, hNN, hNMin,
     hBL, hB64, hCL, hC64, hWP, hWL, hW64, hmB, hmC, hmW, hQ⟩
  have hMC : mulCutMaxCount = 268435456 := rfl
  have hSM : mulCutLinkMaxSliceLen = 128 := rfl
  let nPi := (word32At cutBs 0).toNat
  let nCut := (word32At cutBs 1).toNat
  let nOut := (word32At cutBs 2).toNat
  let nTgt := (word32At cutBs 3).toNat
  let nLane := (word32At cutBs 4).toNat
  let offLaneOuts := 6 + 2 * nTgt + nOut + 2 * nLane
  let nVars := (word32At bvpBs 2).toNat
  let nNodes := (word32At bvpBs 3).toNat
  let nodesOff := 10 + 2 * nVars
  let nCore := nNodes - (2 * (sliceLen - 1) + 2)
  subst hPack
  dsimp only [Func.wp, mulCutLinkCheckLaneOutsFn]; t_wp_unfold
  have hPkN : (BitVec.ofNat 64 (lo * 65536 + sliceLen * 2 + side)).toNat =
      lo * 65536 + sliceLen * 2 + side := link_bv64_ofNat_toNat_lt (by omega)
  have hSideBv : (BitVec.ofNat 64 (lo * 65536 + sliceLen * 2 + side) &&& 1).toNat = side := by
    rw [link_bv64_and1_toNat, hPkN]; omega
  have hSLBv : ((BitVec.ofNat 64 (lo * 65536 + sliceLen * 2 + side) >>> 1) &&& 32767).toNat =
      sliceLen := by
    rw [link_bv64_and32767_toNat, link_bv64_lshr_toNat, hPkN]; omega
  have hLoBv : (BitVec.ofNat 64 (lo * 65536 + sliceLen * 2 + side) >>> 16).toNat = lo := by
    rw [link_bv64_lshr_toNat, hPkN]; omega
  refine linkStepRead hRead hmC hC64 (n := 0) rfl (by omega) ?_; t_wp_unfold
  refine linkStepRead hRead hmC hC64 (n := 2) rfl (by omega) ?_; t_wp_unfold
  refine linkStepRead hRead hmC hC64 (n := 3) rfl (by omega) ?_; t_wp_unfold
  refine linkStepRead hRead hmC hC64 (n := 4) rfl (by omega) ?_; t_wp_unfold
  refine linkStepRead hRead hmB hB64 (n := 2) rfl (by omega) ?_; t_wp_unfold
  refine linkStepRead hRead hmB hB64 (n := 3) rfl (by omega) ?_; t_wp_unfold
  have hOffLoBv : ((6 : BitVec 64) + ((BitVec.ofNat 64 nTgt) <<< 1) +
      BitVec.ofNat 64 nOut + ((BitVec.ofNat 64 nLane) <<< 1)).toNat =
      offLaneOuts := by
    have ht2 : (((BitVec.ofNat 64 nTgt) <<< 1)).toNat = 2 * nTgt := by
      rw [link_bv64_shl1_toNat (by rw [link_bv64_eq_ofNat_u32]; omega), link_bv64_eq_ofNat_u32]
    have hl2 : (((BitVec.ofNat 64 nLane) <<< 1)).toNat = 2 * nLane := by
      rw [link_bv64_shl1_toNat (by rw [link_bv64_eq_ofNat_u32]; omega), link_bv64_eq_ofNat_u32]
    have h0 : ((6 : BitVec 64) +
        ((BitVec.ofNat 64 nTgt) <<< 1)).toNat = 6 + 2 * nTgt := by
      rw [link_bv64_add_toNat (by bv64_nat; rw [ht2]; simp; omega), ht2]; rfl
    have h1 : ((6 : BitVec 64) + ((BitVec.ofNat 64 nTgt) <<< 1) +
        BitVec.ofNat 64 nOut).toNat = 6 + 2 * nTgt + nOut := by
      rw [link_bv64_add_toNat (by bv64_nat; rw [h0, link_bv64_eq_ofNat_u32]; omega), h0,
          link_bv64_eq_ofNat_u32]
    rw [link_bv64_add_toNat (by bv64_nat; rw [h1, hl2]; omega), h1, hl2]
  have hNoBv : ((10 : BitVec 64) +
      ((BitVec.ofNat 64 nVars) <<< 1)).toNat = nodesOff := by
    have h2 : (((BitVec.ofNat 64 nVars) <<< 1)).toNat = 2 * nVars := by
      rw [link_bv64_shl1_toNat (by rw [link_bv64_eq_ofNat_u32]; omega), link_bv64_eq_ofNat_u32]
    rw [link_bv64_add_toNat (by bv64_nat; rw [h2]; simp; omega), h2]; rfl
  let slBv := (BitVec.ofNat 64 (lo * 65536 + sliceLen * 2 + side) >>> 1) &&& 32767
  have hSm1 : (slBv - 1).toNat = sliceLen - 1 := by
    rw [link_bv64_sub_toNat (by bv64_nat; rw [hSLBv]; omega), hSLBv]; rfl
  have hTailBv : (((slBv - 1) <<< 1) + 2).toNat =
      2 * (sliceLen - 1) + 2 := by
    have h2 : (((slBv - 1) <<< 1)).toNat = 2 * (sliceLen - 1) := by
      rw [link_bv64_shl1_toNat (by rw [hSm1]; omega), hSm1]
    rw [link_bv64_add_toNat (by bv64_nat; rw [h2]; omega), h2]; rfl
  have hNCBv : (BitVec.ofNat 64 nNodes -
      (((slBv - 1) <<< 1) + 2)).toNat = nCore := by
    rw [link_bv64_sub_toNat (by bv64_nat; rw [link_bv64_eq_ofNat_u32, hTailBv]; omega),
        link_bv64_eq_ofNat_u32, hTailBv]
  have hLimBv : (BitVec.ofNat 64 nPi + 1 + BitVec.ofNat 64 nLane).toNat = nPi + 1 + nLane := by
    have h0 : (BitVec.ofNat 64 nPi + 1).toNat = nPi + 1 := by
      rw [link_bv64_add_toNat (by bv64_nat; rw [link_bv64_eq_ofNat_u32]; omega),
        link_bv64_eq_ofNat_u32]; rfl
    rw [link_bv64_add_toNat (by bv64_nat; rw [h0, link_bv64_eq_ofNat_u32]; omega), h0,
        link_bv64_eq_ofNat_u32]
  let ncBv := BitVec.ofNat 64 nNodes - (((slBv - 1) <<< 1) + 2)
  let baseOutBv :=
    if (BitVec.ofNat 64 (lo * 65536 + sliceLen * 2 + side) &&& 1) = 0 then ncBv
    else ncBv + (slBv - 1)
  have hBaseOut : baseOutBv.toNat =
      (if side == 0 then nCore else nCore + (sliceLen - 1)) := by
    dsimp only [baseOutBv]
    by_cases hs0 : side = 0
    · subst hs0
      have hBv0 : (BitVec.ofNat 64 (lo * 65536 + sliceLen * 2 + 0) &&& 1) = 0 :=
        BitVec.eq_of_toNat_eq (by rw [hSideBv]; rfl)
      simp only [hBv0, ↓reduceIte, beq_self_eq_true]
      exact hNCBv
    · have hBvNe : (BitVec.ofNat 64 (lo * 65536 + sliceLen * 2 + side) &&& 1) ≠ 0 := fun h =>
        hs0 (by have := congrArg BitVec.toNat h; rw [hSideBv] at this; exact this)
      simp only [hBvNe, beq_eq_false_iff_ne.mpr hs0, Bool.false_eq_true, ↓reduceIte]
      rw [link_bv64_add_toNat (by bv64_nat; rw [hNCBv, hSm1]; omega), hNCBv, hSm1]
  let piToBvp := readWords witBs offP.toNat nPi
  let laneMap := readWords witBs offL.toNat nLane
  refine wp_loop_group
    (fun rem (jV, ()) mL => m = mL ∧ ∃ j : Nat, j ≤ sliceLen ∧ rem = sliceLen - j ∧
      jV = BitVec.ofNat 64 j ∧
      ∀ k < j,
        let ol := (readWords cutBs offLaneOuts nCut).getD (lo + k) 0
        let mo := mapLaneToBvpLit nPi piToBvp laneMap ol
        (ol >>> 1).toNat < nPi + 1 + nLane ∧ mo ≠ mulCutLinkUnmapped ∧
        mo.toNat = bvpOutNode bvpBs nodesOff nCore sliceLen side k)
    ?_ (fun J hJ => by
      t_wp_unfold
      exact hJ sliceLen (0#64, ()) m ⟨rfl, 0, Nat.zero_le _, by omega, rfl, fun _ h => by omega⟩)
  rintro J rem ⟨jV, ⟨⟩⟩ mL hlt ⟨rfl, j, hjLe, hrem, rfl, hPrev⟩
  dsimp only [Blocks.get_here]; t_wp_unfold
  have hjN : (BitVec.ofNat 64 j).toNat = j := link_bv64_ofNat_toNat_lt (by omega)
  refine ⟨fun hDone => ?_, fun hCont => ?_⟩
  · have hGe : sliceLen ≤ j := by
      rw [BitVec.ule, hjN, hSLBv] at hDone; exact of_decide_eq_true hDone
    exact hQ 1#64 fun _ k hk => hPrev k (by omega)
  · have hjLt : j < sliceLen := by
      rw [BitVec.ule, hjN, hSLBv] at hCont; exact Nat.lt_of_not_ge (of_decide_eq_false hCont)
    have hCi : ((6 : BitVec 64) + ((BitVec.ofNat 64 nTgt) <<< 1) +
        BitVec.ofNat 64 nOut + ((BitVec.ofNat 64 nLane) <<< 1) +
        ((BitVec.ofNat 64 (lo * 65536 + sliceLen * 2 + side) >>> 16) +
          BitVec.ofNat 64 j)).toNat = offLaneOuts + (lo + j) := by
      have hC : ((BitVec.ofNat 64 (lo * 65536 + sliceLen * 2 + side) >>> 16) +
          BitVec.ofNat 64 j).toNat = lo + j := by
        rw [link_bv64_add_toNat (by bv64_nat; rw [hLoBv, hjN]; omega), hLoBv, hjN]
      rw [link_bv64_add_toNat (by bv64_nat; rw [hOffLoBv, hC]; omega), hOffLoBv, hC]
    refine linkStepRead hRead hmC hC64 hCi (by omega) ?_; t_wp_unfold
    let ol := word32At cutBs (offLaneOuts + (lo + j))
    refine ⟨fun hInB => ?_, fun _ => hQ 0#64 (fun h => by cases h)⟩
    have hOlBnd : (ol >>> 1).toNat < nPi + 1 + nLane := by
      rw [BitVec.ult, link_bv64_lshr_toNat, link_bv64_eq_ofNat_u32, hLimBv] at hInB
      rw [link_u32_lsr1_toNat]; exact of_decide_eq_true hInB
    let mo := mapLaneToBvpLit nPi piToBvp laneMap ol
    refine linkStepCall (fun (r, ()) m1 => m = m1 ∧ r = BitVec.ofNat 64 mo.toNat)
      (hMap _ m _ X ?_) ?_
    · dsimp only [vals, Arg.val, mapBvpLitSpec]
      refine ⟨witBs, Rw, nLane, by rw [link_bv64_eq_ofNat_u32]; exact ol.toNat_lt,
        by rw [link_bv64_eq_ofNat_u32]; exact hPiM, hLaneM,
        by rw [link_bv64_eq_ofNat_u32, link_bv64_eq_ofNat_u32]
           rw [link_u32_lsr1_toNat] at hOlBnd; exact hOlBnd,
        by rw [link_bv64_eq_ofNat_u32]; exact hWP, hWL, hW64, hmW, ⟨rfl, ?_⟩⟩
      rw [link_bv64_eq_ofNat_u32, link_bv64_eq_ofNat_u32, link_u32_ofNat_eq_self]
    · rintro ⟨rM, ⟨⟩⟩ m1 ⟨rfl, rfl⟩; t_wp_unfold
      refine ⟨fun hMOk => ?_, fun _ => hQ 0#64 (fun h => by cases h)⟩
      have hMoNe : mo ≠ mulCutLinkUnmapped := link_bv64_ne_unmapped hMOk
      have hNext : BitVec.ofNat 64 j + 1 = BitVec.ofNat 64 (j + 1) := by
        apply BitVec.eq_of_toNat_eq
        rw [link_bv64_add_toNat (by bv64_nat; rw [hjN]; omega), hjN,
            link_bv64_ofNat_toNat_lt (by omega)]; rfl
      refine ⟨fun hLen1 => ?_, fun hLenNe1 => ?_⟩
      · have hSL1Eq : sliceLen = 1 := by
          have ht := congrArg BitVec.toNat hLen1; rw [hSLBv] at ht; exact ht
        have hPw : ((10 : BitVec 64) + ((BitVec.ofNat 64 nVars) <<< 1) +
            ((ncBv <<< 2) + ncBv) + 2 +
            (BitVec.ofNat 64 (lo * 65536 + sliceLen * 2 + side) &&& 1)).toNat =
            nodesOff + 5 * nCore + 2 + side := by
          have h5 := link_bv64_mul5_toNat (x := ncBv) (by rw [hNCBv]; omega)
          rw [hNCBv] at h5
          have h0 : ((10 : BitVec 64) + ((BitVec.ofNat 64 nVars) <<< 1) +
              ((ncBv <<< 2) + ncBv)).toNat = nodesOff + 5 * nCore := by
            rw [link_bv64_add_toNat (by bv64_nat; rw [hNoBv, h5]; omega), hNoBv, h5]
          have h1 : ((10 : BitVec 64) + ((BitVec.ofNat 64 nVars) <<< 1) +
              ((ncBv <<< 2) + ncBv) + 2).toNat = nodesOff + 5 * nCore + 2 := by
            rw [link_bv64_add_toNat (by bv64_nat; rw [h0]; omega), h0]; rfl
          rw [link_bv64_add_toNat (by bv64_nat; rw [h1, hSideBv]; omega), h1, hSideBv]
        refine linkStepRead hRead hmB hB64 hPw (by omega) ?_; t_wp_unfold
        refine ⟨fun hEq1 => ?_, fun _ => hQ 0#64 (fun h => by cases h)⟩
        have hMoEq : mo.toNat = bvpOutNode bvpBs nodesOff nCore sliceLen side j := by
          have ht := congrArg BitVec.toNat hEq1
          rw [link_bv64_eq_ofNat_u32, link_bv64_eq_ofNat_u32] at ht
          unfold bvpOutNode; simp only [hSL1Eq, beq_self_eq_true, ↓reduceIte]; exact ht
        refine hlt (sliceLen - (j + 1)) _ m (by omega)
          ⟨rfl, j + 1, by omega, rfl, hNext, fun k hk => ?_⟩
        by_cases hkj : k < j
        · exact hPrev k hkj
        · have : k = j := by omega
          subst this; rw [link_readWords_getD (by omega)]; exact ⟨hOlBnd, hMoNe, hMoEq⟩
      · have hSLNe1 : sliceLen ≠ 1 := fun h =>
          hLenNe1 (BitVec.eq_of_toNat_eq (by rw [hSLBv, h]; rfl))
        refine ⟨fun hJ0 => ?_, fun hJNe0 => ?_⟩
        · have hj0 : j = 0 := by have ht := congrArg BitVec.toNat hJ0; rw [hjN] at ht; exact ht
          have hPb3 : ((10 : BitVec 64) + ((BitVec.ofNat 64 nVars) <<< 1) +
              ((baseOutBv <<< 2) + baseOutBv) + 3).toNat =
              nodesOff + 5 * (if side == 0 then nCore else nCore + (sliceLen - 1)) + 3 := by
            have h5 := link_bv64_mul5_toNat (x := baseOutBv)
              (by rw [hBaseOut]; split <;> omega)
            rw [hBaseOut] at h5
            have h0 : ((10 : BitVec 64) + ((BitVec.ofNat 64 nVars) <<< 1) +
                ((baseOutBv <<< 2) + baseOutBv)).toNat =
                nodesOff + 5 * (if side == 0 then nCore else nCore + (sliceLen - 1)) := by
              rw [link_bv64_add_toNat (by bv64_nat; rw [hNoBv, h5]; split <;> omega), hNoBv, h5]
            rw [link_bv64_add_toNat (by bv64_nat; rw [h0]; split <;> omega), h0]; rfl
          refine linkStepRead hRead hmB hB64 hPb3 (by split <;> omega) ?_; t_wp_unfold
          refine ⟨fun hEq0 => ?_, fun _ => hQ 0#64 (fun h => by cases h)⟩
          have hMoEq : mo.toNat = bvpOutNode bvpBs nodesOff nCore sliceLen side j := by
            have ht := congrArg BitVec.toNat hEq0
            rw [link_bv64_eq_ofNat_u32, link_bv64_eq_ofNat_u32] at ht
            unfold bvpOutNode
            simp only [beq_eq_false_iff_ne.mpr hSLNe1, Bool.false_eq_true, ↓reduceIte, hj0,
              beq_self_eq_true, beq_iff_eq]; exact ht
          refine hlt (sliceLen - (j + 1)) _ m (by omega)
            ⟨rfl, j + 1, by omega, rfl, hNext, fun k hk => ?_⟩
          by_cases hkj : k < j
          · exact hPrev k hkj
          · have : k = j := by omega
            subst this; rw [link_readWords_getD (by omega)]; exact ⟨hOlBnd, hMoNe, hMoEq⟩
        · have hjPos : j ≠ 0 := fun h => hJNe0 (BitVec.eq_of_toNat_eq (by rw [hjN, h]; rfl))
          let nidBv := baseOutBv + (BitVec.ofNat 64 j - 1)
          have hNid : nidBv.toNat =
              (if side == 0 then nCore else nCore + (sliceLen - 1)) + j - 1 := by
            have hJm1 : (BitVec.ofNat 64 j - 1).toNat = j - 1 := by
              rw [link_bv64_sub_toNat (by bv64_nat; rw [hjN]; omega), hjN]; rfl
            rw [link_bv64_add_toNat (by bv64_nat; rw [hBaseOut, hJm1]; split <;> omega),
                hBaseOut, hJm1]
            omega
          have hPn2 : ((10 : BitVec 64) + ((BitVec.ofNat 64 nVars) <<< 1) +
              ((nidBv <<< 2) + nidBv) + 2).toNat =
              nodesOff +
                5 * ((if side == 0 then nCore else nCore + (sliceLen - 1)) + j - 1) + 2 := by
            have h5 := link_bv64_mul5_toNat (x := nidBv) (by rw [hNid]; split <;> omega)
            rw [hNid] at h5
            have h0 : ((10 : BitVec 64) + ((BitVec.ofNat 64 nVars) <<< 1) +
                ((nidBv <<< 2) + nidBv)).toNat =
                nodesOff + 5 * ((if side == 0 then nCore else nCore + (sliceLen - 1)) + j - 1) := by
              rw [link_bv64_add_toNat (by bv64_nat; rw [hNoBv, h5]; split <;> omega), hNoBv, h5]
            rw [link_bv64_add_toNat (by bv64_nat; rw [h0]; split <;> omega), h0]; rfl
          refine linkStepRead hRead hmB hB64 hPn2 (by split <;> omega) ?_; t_wp_unfold
          refine ⟨fun hEqN => ?_, fun _ => hQ 0#64 (fun h => by cases h)⟩
          have hMoEq : mo.toNat = bvpOutNode bvpBs nodesOff nCore sliceLen side j := by
            have ht := congrArg BitVec.toNat hEqN
            rw [link_bv64_eq_ofNat_u32, link_bv64_eq_ofNat_u32] at ht
            unfold bvpOutNode
            simp only [beq_eq_false_iff_ne.mpr hSLNe1, beq_eq_false_iff_ne.mpr hjPos,
              Bool.false_eq_true, ↓reduceIte, beq_iff_eq]; exact ht
          refine hlt (sliceLen - (j + 1)) _ m (by omega)
            ⟨rfl, j + 1, by omega, rfl, hNext, fun k hk => ?_⟩
          by_cases hkj : k < j
          · exact hPrev k hkj
          · have : k = j := by omega
            subst this; rw [link_readWords_getD (by omega)]; exact ⟨hOlBnd, hMoNe, hMoEq⟩

theorem mulCutLinkCheckOneLane_wp (Γ : Env)
    (hRead : ∀ xs m Q X, readU32Spec xs m Q X → Γ "mul_cut_read_u32" [i64, i64] [i64] xs m Q X)
    (hPi : ∀ xs m Q X, checkBvpPiMapSpec xs m Q X →
      Γ "mul_cut_link_check_bvp_pimap" [i64, i64, i64, i64, i64, i64] [i64] xs m Q X)
    (hLg : ∀ xs m Q X, checkLaneGatesSpec xs m Q X →
      Γ "mul_cut_link_check_lane_gates" [i64, i64, i64, i64, i64, i64] [i64] xs m Q X)
    (hLo : ∀ xs m Q X, checkLaneOutsSpec xs m Q X →
      Γ "mul_cut_link_check_lane_outs" [i64, i64, i64, i64, i64, i64] [i64] xs m Q X) :
    ∀ xs m Q X, checkOneLaneSpec xs m Q X →
      Func.wp Γ mulCutLinkCheckOneLaneFn.body xs m Q X := by
  rintro ⟨bvpPtr, goldBuf, implBuf, witBuf, witCur, slicePacked, ⟨⟩⟩ m Q X
    ⟨bvpBs, goldBs, implBs, witBs, Rb, Rg, Ri, Rw, lo, sliceLen,
     hIPi, hICut, hSL1, hSLM, hLoHi, hPack, hBvpVal, h24G, h24I,
     hPiM, hCutM, hOutG, hTgtG, hLaneG, hOutI, hTgtI, hLaneI,
     hB64, hGL, hG64, hIL, hI64, hWL, hW64, hmB, hmG, hmI, hmW, hQ⟩
  have hMC : mulCutMaxCount = 268435456 := rfl
  have hSM : mulCutLinkMaxSliceLen = 128 := rfl
  rcases hBvpVal with ⟨_, _, h32, _, _, _, hNV, hNN, _, _, _, _, hNMin, _, hBLen, _⟩
  let nPi := (word32At goldBs 0).toNat
  let nCut := (word32At goldBs 1).toNat
  let nOutG := (word32At goldBs 2).toNat
  let nTgtG := (word32At goldBs 3).toNat
  let nLaneG := (word32At goldBs 4).toNat
  let nOutI := (word32At implBs 2).toNat
  let nTgtI := (word32At implBs 3).toNat
  let nLaneI := (word32At implBs 4).toNat
  let nVars := (word32At bvpBs 2).toNat
  let nNodes := (word32At bvpBs 3).toNat
  let nCore := nNodes - (2 * (sliceLen - 1) + 2)
  let offLaneG := 6 + 2 * nTgtG + nOutG
  let offLaneOutsG := offLaneG + 2 * nLaneG
  let offLaneI := 6 + 2 * nTgtI + nOutI
  let offLaneOutsI := offLaneI + 2 * nLaneI
  subst hPack
  dsimp only [Func.wp, mulCutLinkCheckOneLaneFn]; t_wp_unfold
  have hPkN : (BitVec.ofNat 64 (lo * 65536 + sliceLen)).toNat = lo * 65536 + sliceLen :=
    link_bv64_ofNat_toNat_lt (by omega)
  have hLoBv : (BitVec.ofNat 64 (lo * 65536 + sliceLen) >>> 16).toNat = lo := by
    rw [link_bv64_lshr_toNat, hPkN]; omega
  have hSLBv : (BitVec.ofNat 64 (lo * 65536 + sliceLen) &&& 65535).toNat = sliceLen := by
    rw [link_bv64_and65535_toNat, hPkN]; omega
  refine linkStepRead hRead hmB hB64 (n := 2) rfl (by omega) ?_; t_wp_unfold
  refine linkStepRead hRead hmB hB64 (n := 3) rfl (by omega) ?_; t_wp_unfold
  refine linkStepRead hRead hmG hG64 (n := 0) rfl (by omega) ?_; t_wp_unfold
  refine linkStepRead hRead hmG hG64 (n := 4) rfl (by omega) ?_; t_wp_unfold
  let slBv := BitVec.ofNat 64 (lo * 65536 + sliceLen) &&& 65535
  have hSm1 : (slBv - 1).toNat = sliceLen - 1 := by
    rw [link_bv64_sub_toNat (by bv64_nat; rw [hSLBv]; omega), hSLBv]; rfl
  have hTailBv : (((slBv - 1) <<< 1) + 2).toNat =
      2 * (sliceLen - 1) + 2 := by
    have h2 : (((slBv - 1) <<< 1)).toNat = 2 * (sliceLen - 1) := by
      rw [link_bv64_shl1_toNat (by rw [hSm1]; omega), hSm1]
    rw [link_bv64_add_toNat (by bv64_nat; rw [h2]; omega), h2]; rfl
  have hNCBv : (BitVec.ofNat 64 nNodes -
      (((slBv - 1) <<< 1) + 2)).toNat = nCore := by
    rw [link_bv64_sub_toNat (by bv64_nat; rw [link_bv64_eq_ofNat_u32, hTailBv]; omega),
        link_bv64_eq_ofNat_u32, hTailBv]
  have hOffP : (witCur + BitVec.ofNat 64 nVars).toNat = witCur.toNat + nVars := by
    rw [link_bv64_add_toNat (by bv64_nat; rw [link_bv64_eq_ofNat_u32]; omega),
        link_bv64_eq_ofNat_u32]
  have hOffMG : (witCur + BitVec.ofNat 64 nVars + BitVec.ofNat 64 nPi).toNat =
      witCur.toNat + nVars + nPi := by
    rw [link_bv64_add_toNat (by bv64_nat; rw [hOffP, link_bv64_eq_ofNat_u32]; omega), hOffP,
        link_bv64_eq_ofNat_u32]
  have hOffMI : (witCur + BitVec.ofNat 64 nVars + BitVec.ofNat 64 nPi +
      BitVec.ofNat 64 nLaneG).toNat = witCur.toNat + nVars + nPi + nLaneG := by
    rw [link_bv64_add_toNat (by bv64_nat; rw [hOffMG, link_bv64_eq_ofNat_u32]; omega), hOffMG,
        link_bv64_eq_ofNat_u32]
  let varToPi := readWords witBs witCur.toNat nVars
  let piToBvp := readWords witBs (witCur.toNat + nVars) nPi
  let laneGToBvp := readWords witBs (witCur.toNat + nVars + nPi) nLaneG
  let laneIToBvp := readWords witBs (witCur.toNat + nVars + nPi + nLaneG) nLaneI
  -- 1. PI-map check
  refine linkStepCall (fun (rp, ()) m1 => m = m1 ∧
      (rp = 1#64 → BvpPiMapOk bvpBs nPi nVars nCore varToPi piToBvp))
    (hPi _ m _ X ?_) ?_
  · dsimp only [vals, Arg.val, checkBvpPiMapSpec]
    exact ⟨bvpBs, witBs, Rb, Rw, h32, hNV, by rw [link_bv64_eq_ofNat_u32]; exact hPiM,
      by rw [hNCBv]; omega, by rw [hNCBv]; omega, hB64, by omega,
      by rw [hOffP, link_bv64_eq_ofNat_u32]; omega, hW64, hmB, hmW,
      fun rc hrc => ⟨rfl, by rw [hOffP, link_bv64_eq_ofNat_u32, hNCBv] at hrc; exact hrc⟩⟩
  · rintro ⟨rp, ⟨⟩⟩ m1 ⟨rfl, hRp⟩; t_wp_unfold
    refine ⟨fun hRp1 => ?_, fun _ => hQ 0#64 (fun h => by cases h)⟩
    have hPiOk := hRp hRp1
    -- 2. Gold lane gates
    refine linkStepCall (fun (rgg, ()) m2 => m = m2 ∧
        (rgg = 1#64 → ∀ i < nLaneG,
          let tl := laneGToBvp.getD i mulCutLinkUnmapped
          tl ≠ mulCutLinkUnmapped →
            let (la, lb) := (readAndPairs goldBs offLaneG nLaneG).getD i (0, 0)
            let ma := mapLaneToBvpLit nPi piToBvp laneGToBvp la
            let mb := mapLaneToBvpLit nPi piToBvp laneGToBvp lb
            tl.toNat < nCore ∧ (la >>> 1).toNat < nPi + 1 + i ∧ (lb >>> 1).toNat < nPi + 1 + i ∧
            ma ≠ mulCutLinkUnmapped ∧ mb ≠ mulCutLinkUnmapped ∧
            bvpGateMatch bvpBs (10 + 2 * nVars) nCore ma mb tl = true))
      (hLg _ m _ X ?_) ?_
    · dsimp only [vals, Arg.val, checkLaneGatesSpec]
      exact ⟨bvpBs, goldBs, witBs, Rb, Rg, Rw, h32, h24G, hPiM, hOutG, hTgtG, hLaneG, hNV,
        by rw [hNCBv]; omega, by rw [hNCBv]; omega, hB64, by omega, hG64,
        by rw [hOffP]; omega, by rw [hOffMG]; omega, hW64, hmB, hmG, hmW,
        fun rc hrc => ⟨rfl, by rw [hOffP, hOffMG, hNCBv] at hrc; exact hrc⟩⟩
    · rintro ⟨rgg, ⟨⟩⟩ m2 ⟨rfl, hRgg⟩; t_wp_unfold
      refine ⟨fun hRgg1 => ?_, fun _ => hQ 0#64 (fun h => by cases h)⟩
      have hGGates := hRgg hRgg1
      -- Helper: packed `(lo <<< 16) ||| (sliceLen <<< 1)` = `lo * 65536 + sliceLen * 2`
      have hPkG : (((BitVec.ofNat 64 (lo * 65536 + sliceLen) >>> 16) <<< 16) |||
          (slBv <<< 1)) = BitVec.ofNat 64 (lo * 65536 + sliceLen * 2 + 0) := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_or, link_bv64_shl_toNat (by rw [hLoBv]; omega), hLoBv,
            link_bv64_shl1_toNat (by rw [hSLBv]; omega), hSLBv,
            link_bv64_ofNat_toNat_lt (by omega)]
        have h1 := nat_add_mul_two_pow_eq_or 16 (2 * sliceLen) lo (by omega)
        rw [Nat.shiftLeft_eq] at h1
        rw [Nat.or_comm, ← h1]; omega
      -- 3. Gold lane outs
      refine linkStepCall (fun (rgo, ()) m3 => m = m3 ∧
          (rgo = 1#64 → ∀ j < sliceLen,
            let ol := (readWords goldBs offLaneOutsG nCut).getD (lo + j) 0
            let mo := mapLaneToBvpLit nPi piToBvp laneGToBvp ol
            (ol >>> 1).toNat < nPi + 1 + nLaneG ∧ mo ≠ mulCutLinkUnmapped ∧
            mo.toNat = bvpOutNode bvpBs (10 + 2 * nVars) nCore sliceLen 0 j))
        (hLo _ m _ X ?_) ?_
      · dsimp only [vals, Arg.val, checkLaneOutsSpec]
        exact ⟨bvpBs, goldBs, witBs, Rb, Rg, Rw, lo, sliceLen, 0,
          hSL1, hSLM, Nat.zero_le 1, hLoHi, hPkG, h32, h24G,
          hPiM, hCutM, hOutG, hTgtG, hLaneG, hNV, hNN, hNMin,
          by omega, hB64, hGL, hG64, by rw [hOffP]; omega, by rw [hOffMG]; omega, hW64,
          hmB, hmG, hmW, fun rc hrc => ⟨rfl, by rw [hOffP, hOffMG] at hrc; exact hrc⟩⟩
      · rintro ⟨rgo, ⟨⟩⟩ m3 ⟨rfl, hRgo⟩; t_wp_unfold
        refine ⟨fun hRgo1 => ?_, fun _ => hQ 0#64 (fun h => by cases h)⟩
        have hGOuts := hRgo hRgo1
        -- 4. Impl lane gates
        refine linkStepCall (fun (rig, ()) m4 => m = m4 ∧
            (rig = 1#64 → ∀ i < nLaneI,
              let tl := laneIToBvp.getD i mulCutLinkUnmapped
              tl ≠ mulCutLinkUnmapped →
                let (la, lb) := (readAndPairs implBs offLaneI nLaneI).getD i (0, 0)
                let ma := mapLaneToBvpLit nPi piToBvp laneIToBvp la
                let mb := mapLaneToBvpLit nPi piToBvp laneIToBvp lb
                tl.toNat < nCore ∧ (la >>> 1).toNat < nPi + 1 + i ∧ (lb >>> 1).toNat < nPi + 1 + i ∧
                ma ≠ mulCutLinkUnmapped ∧ mb ≠ mulCutLinkUnmapped ∧
                bvpGateMatch bvpBs (10 + 2 * nVars) nCore ma mb tl = true))
          (hLg _ m _ X ?_) ?_
        · dsimp only [vals, Arg.val, checkLaneGatesSpec]
          exact ⟨bvpBs, implBs, witBs, Rb, Ri, Rw, h32, h24I,
            by rw [hIPi]; exact hPiM, hOutI, hTgtI, hLaneI, hNV, by rw [hNCBv]; omega,
            by rw [hNCBv]; omega, hB64, by omega, hI64,
            by rw [hOffP, hIPi]; omega, by rw [hOffMI]; omega, hW64, hmB, hmI, hmW,
            fun rc hrc => ⟨rfl, by rw [hOffP, hOffMI, hNCBv, hIPi] at hrc; exact hrc⟩⟩
        · rintro ⟨rig, ⟨⟩⟩ m4 ⟨rfl, hRig⟩; t_wp_unfold
          refine ⟨fun hRig1 => ?_, fun _ => hQ 0#64 (fun h => by cases h)⟩
          have hIGates := hRig hRig1
          have hPkI : ((((BitVec.ofNat 64 (lo * 65536 + sliceLen) >>> 16) <<< 16) |||
              (slBv <<< 1)) ||| 1) =
              BitVec.ofNat 64 (lo * 65536 + sliceLen * 2 + 1) := by
            rw [hPkG]
            apply BitVec.eq_of_toNat_eq
            rw [BitVec.toNat_or, link_bv64_ofNat_toNat_lt (by omega),
                link_bv64_ofNat_toNat_lt (by omega), bv64_toNat_1]
            exact nat_pk_even_or_one lo sliceLen
          -- 5. Impl lane outs
          refine linkStepCall (fun (rio, ()) m5 => m = m5 ∧
              (rio = 1#64 → ∀ j < sliceLen,
                let ol := (readWords implBs offLaneOutsI nCut).getD (lo + j) 0
                let mo := mapLaneToBvpLit nPi piToBvp laneIToBvp ol
                (ol >>> 1).toNat < nPi + 1 + nLaneI ∧ mo ≠ mulCutLinkUnmapped ∧
                mo.toNat = bvpOutNode bvpBs (10 + 2 * nVars) nCore sliceLen 1 j))
            (hLo _ m _ X ?_) ?_
          · dsimp only [vals, Arg.val, checkLaneOutsSpec]
            exact ⟨bvpBs, implBs, witBs, Rb, Ri, Rw, lo, sliceLen, 1,
              hSL1, hSLM, Nat.le_refl 1, by rw [hICut]; exact hLoHi, hPkI, h32, h24I,
              by rw [hIPi]; exact hPiM, by rw [hICut]; exact hCutM, hOutI, hTgtI, hLaneI,
              hNV, hNN, hNMin, by omega, hB64, by rw [hICut]; exact hIL, hI64,
              by rw [hOffP, hIPi]; omega, by rw [hOffMI]; omega, hW64, hmB, hmI, hmW,
              fun rc hrc => ⟨rfl, by rw [hOffP, hOffMI, hIPi, hICut] at hrc; exact hrc⟩⟩
          · rintro ⟨rio, ⟨⟩⟩ m5 ⟨rfl, hRio⟩; t_wp_unfold
            refine hQ rio fun h1 => ?_
            have hIOuts := hRio h1
            refine ⟨hPiOk, ?_, ?_⟩
            · exact ⟨rfl, by simp [readWords, readAndPairs],
                by simp [readWords]; exact hLoHi,
                by intro i hi; exact hGGates i (by simpa [readAndPairs] using hi),
                by intro j hj; simpa [readAndPairs] using hGOuts j hj⟩
            · exact ⟨rfl, by simp [readWords, readAndPairs],
                by simp [readWords]; exact hLoHi,
                by intro i hi; exact hIGates i (by simpa [readAndPairs] using hi),
                by intro j hj; simpa [readAndPairs] using hIOuts j hj⟩

end LeanQbe.T.Examples.Cec.MulCutNative

end
