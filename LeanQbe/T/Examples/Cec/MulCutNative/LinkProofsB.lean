/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cec.MulCutNative.LinkProofsA
meta import LeanQbe.T.Examples.Cec.NativeWpProofKit
import LeanQbe.T.Logic.Rules

/-!
# Read-Only WP Proofs for `MulCutNative` v2 — Part B (`BVP1` & Lane Embedding)
  (`LeanQbe.T.Examples.Cec.MulCutNative.LinkProofsB`)

Strictly `<= std3` (`0` `sorry`, `0` warnings) WP specifications and proofs for the `12` `BVP1`
well-formedness and lane-embedding functions of `mulCutLinkFns`, backed by `Cec.NativeWpProofKit`
(`Rd32Bound`, `qbe_dsimp`, `qbe_bool_hyp`, `bv64_pack_or_shl`, `bv64_even_or_one`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cec.MulCutNative

open Std.ExtHashMap
open LeanQbe.T LeanQbe.T.ProofUtil
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Cec.Ref
open LeanQbe.T.Examples.Cec.NativeWpProofKit

public section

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

/-! ## 2. WP Proofs for Part B (`BVP1` Well-Formedness: 5 Functions) -/

private theorem q_sel_bool {Q : Post [i64]} {m : Mem 64} {b1 b2 : Bool} (heq : b1 = b2)
    (hQ : Q (BitVec.ofNat 64 (if b1 then 1 else 0), ()) m) :
    Q (if b2 then 1#64 else 0#64, ()) m := by
  subst heq; cases b1 <;> exact hQ

theorem mulCutLinkCheckBvpVars_wp (Γ : Env)
    (hRead : ∀ xs m Q X, readU32Spec xs m Q X → Γ "mul_cut_read_u32" [i64, i64] [i64] xs m Q X) :
    ∀ xs m Q X, checkBvpVarsSpec xs m Q X →
      Func.wp Γ mulCutLinkCheckBvpVarsFn.body xs m Q X := by
  rintro ⟨bvpBuf, nVars, ⟨⟩⟩ m Q X ⟨bs, R, hNV, hLen, hL64, hm, hQ⟩
  have hMC : mulCutMaxCount = 268435456 := rfl
  have hRd := rd32Bound_mulCut hRead hm hL64
  dsimp only [Func.wp, mulCutLinkCheckBvpVarsFn]
  refine wp_loop_group
    (fun rem (kV, ()) mL => m = mL ∧ ∃ k : Nat, k ≤ nVars.toNat ∧ rem = nVars.toNat - k ∧
      kV = BitVec.ofNat 64 k ∧
      ∀ j < k, (word32At bs (8 + 2 * j)).toNat = j ∧ (word32At bs (8 + 2 * j + 1)).toNat = 1)
    ?_ (fun J hJ => by
      qbe_dsimp; exact hJ nVars.toNat (0#64, ()) m
        ⟨rfl, 0, Nat.zero_le _, Nat.sub_zero _, rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩)
  rintro J rem ⟨kV, ⟨⟩⟩ mL hlt ⟨rfl, k, hkLe, hrem, rfl, hPrev⟩
  subst hrem; qbe_dsimp
  have hB : k < 2 ^ 64 ∧ k + 1 < 2 ^ 64 := by clear hPrev hlt hQ; omega
  have hkN := bv64_ofNat_toNat_lt hB.1
  refine ⟨fun hDone => ?_, fun hCont => ?_⟩
  · have hGe := bv64_ule_true_iff.mp hDone; rw [hkN] at hGe
    exact hQ 1#64 fun _ j hj => hPrev j (Nat.lt_of_lt_of_le hj hGe)
  · have hkLt := bv64_ule_false_iff.mp hCont; rw [hkN] at hkLt
    have hi0 : ((8 : BitVec 64) + (BitVec.ofNat 64 k <<< (1 : Nat))).toNat = 8 + 2 * k := by
      have h2 : (BitVec.ofNat 64 k <<< (1 : Nat)).toNat = 2 * k := by
        rw [bv64_shl1 _ (by rw [hkN]; clear hPrev hlt hQ; omega), hkN]
      rw [bv64_add_toNat _ _ (by rw [h2]; change 8 + _ < _; clear hPrev hlt hQ; omega), h2]; rfl
    refine hRd.pair hL64 hi0 (by clear hPrev hlt hQ; omega) ?_; qbe_dsimp
    refine ⟨fun hOk => ?_, fun _ => hQ 0#64 (fun h => by cases h)⟩
    qbe_bool_hyp hOk
    have hv0 := u32_toNat_eq_of_bv64_eq hB.1 hOk.1
    have hv1 := u32_toNat_eq_of_bv64_eq (by decide) hOk.2
    exact hlt (nVars.toNat - (k + 1)) _ m (by clear hPrev hlt hQ; omega)
      ⟨rfl, k + 1, hkLt, rfl, bv64_ofNat_add_lit k 1 hB.2, extend_lt_succ hPrev ⟨hv0, hv1⟩⟩

theorem mulCutLinkCheckBvpCore_wp (Γ : Env)
    (hRead : ∀ xs m Q X, readU32Spec xs m Q X → Γ "mul_cut_read_u32" [i64, i64] [i64] xs m Q X) :
    ∀ xs m Q X, checkBvpCoreSpec xs m Q X →
      Func.wp Γ mulCutLinkCheckBvpCoreFn.body xs m Q X := by
  rintro ⟨bvpBuf, nodesOff, nVars, nCore, ⟨⟩⟩ m Q X
    ⟨bs, R, hNV, hNC, hNC2, hNCEv, hLen, hL64, hm, hQ⟩
  have hMC : mulCutMaxCount = 268435456 := rfl
  have hRd := rd32Bound_mulCut hRead hm hL64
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
      qbe_dsimp; exact hJ (nCore.toNat - 2) (2#64, ()) m
        ⟨rfl, 1, Nat.le_refl 1, hNC2, rfl, rfl, fun _ h1 h2 => by omega⟩)
  rintro J rem ⟨idV, ⟨⟩⟩ mL hlt ⟨rfl, p, hp1, hpLe, hrem, rfl, hPrev⟩
  subst hrem; qbe_dsimp
  have hB : 2 * p < 2 ^ 64 ∧ 2 * p + 2 < 2 ^ 64 := by clear hPrev hlt hQ; omega
  have hidN := bv64_ofNat_toNat_lt hB.1
  refine ⟨fun hDone => ?_, fun hCont => ?_⟩
  · have hGe := bv64_ule_true_iff.mp hDone; rw [hidN] at hGe
    exact hQ 1#64 fun _ q hq1 hqLt => hPrev q hq1 (by clear hPrev hlt hQ; omega)
  · have hpLt := bv64_ule_false_iff.mp hCont; rw [hidN] at hpLt
    have hpLt2 : 2 * p + 1 < nCore.toNat := by clear hPrev hlt hQ; omega
    have hP0 : (nodesOff + ((BitVec.ofNat 64 (2 * p) <<< (2 : Nat)) +
        BitVec.ofNat 64 (2 * p))).toNat = nodesOff.toNat + 5 * (2 * p) := by
      have h5 := bv64_mul5_toNat (x := BitVec.ofNat 64 (2 * p))
        (by rw [hidN]; clear hPrev hlt hQ; omega)
      rw [hidN] at h5
      rw [bv64_add_toNat _ _ (by rw [h5]; clear hPrev hlt hQ; omega), h5]
    refine hRd.quint hL64 hP0 (by clear hPrev hlt hQ; omega) ?_; qbe_dsimp
    refine ⟨fun hEvOk => ?_, fun _ => hQ 0#64 (fun h => by cases h)⟩
    qbe_bool_hyp hEvOk; rw [hidN] at hEvOk
    rcases hEvOk with ⟨⟨hBw, hC⟩, hOpC⟩
    have hBw1 := u32_toNat_eq_of_bv64_eq (by decide) hBw
    have hC0 := u32_toNat_eq_of_bv64_eq (by decide) hC
    have hOpCase :
        ((word32At bs (nodesOff.toNat + 5 * (2 * p))).toNat = BVProgInit.opVar ∧
          (word32At bs (nodesOff.toNat + 5 * (2 * p) + 2)).toNat < nVars.toNat ∧
          (word32At bs (nodesOff.toNat + 5 * (2 * p) + 3)).toNat = 0) ∨
        ((word32At bs (nodesOff.toNat + 5 * (2 * p))).toNat = BVProgInit.opAnd ∧
          (word32At bs (nodesOff.toNat + 5 * (2 * p) + 2)).toNat < 2 * p ∧
          (word32At bs (nodesOff.toNat + 5 * (2 * p) + 3)).toNat < 2 * p) := by
      rcases hOpC with ⟨⟨hO, hA⟩, hB0⟩ | ⟨⟨hO, hA⟩, hB0⟩
      · exact Or.inl ⟨u32_toNat_eq_of_bv64_eq (by decide) hO, hA,
          u32_toNat_eq_of_bv64_eq (by decide) hB0⟩
      · exact Or.inr ⟨u32_toNat_eq_of_bv64_eq (by decide) hO, hA, hB0⟩
    have hQ0 : (nodesOff + ((BitVec.ofNat 64 (2 * p) <<< (2 : Nat)) +
        BitVec.ofNat 64 (2 * p)) + 5).toNat = nodesOff.toNat + 5 * (2 * p + 1) := by
      rw [bv64_add5 _ (by rw [hP0]; clear hPrev hlt hQ hOpCase; omega), hP0]; omega
    refine hRd.quint hL64 hQ0 (by clear hPrev hlt hQ hOpCase; omega) ?_; qbe_dsimp
    refine ⟨fun hOdOk => ?_, fun _ => hQ 0#64 (fun h => by cases h)⟩
    qbe_bool_hyp hOdOk
    rcases hOdOk with ⟨⟨⟨hN0, hN1⟩, ⟨hN2, hN3⟩⟩, hN4⟩
    have hNOp : (word32At bs (nodesOff.toNat + 5 * (2 * p + 1))).toNat = BVProgInit.opNot :=
      u32_toNat_eq_of_bv64_eq (by decide) hN0
    have hNBw := u32_toNat_eq_of_bv64_eq (by decide) hN1
    have hNA := u32_toNat_eq_of_bv64_eq hB.1 hN2
    have hNB := u32_toNat_eq_of_bv64_eq (by decide) hN3
    have hNC' := u32_toNat_eq_of_bv64_eq (by decide) hN4
    have hNext : BitVec.ofNat 64 (2 * p) + 2 = BitVec.ofNat 64 (2 * (p + 1)) :=
      (bv64_ofNat_add_lit (2 * p) 2 hB.2).trans (congrArg (BitVec.ofNat 64) (by omega))
    exact hlt (nCore.toNat - 2 * (p + 1)) _ m (by clear hPrev hlt hQ hOpCase; omega)
      ⟨rfl, p + 1, by omega, by clear hPrev hlt hQ hOpCase; omega, rfl, hNext,
        extend_range_from1 hPrev ⟨hBw1, hC0, hOpCase, hNOp, hNBw, hNA, hNB, hNC'⟩⟩

theorem mulCutLinkCheckBvpChains_wp (Γ : Env)
    (hRead : ∀ xs m Q X, readU32Spec xs m Q X → Γ "mul_cut_read_u32" [i64, i64] [i64] xs m Q X) :
    ∀ xs m Q X, checkBvpChainsSpec xs m Q X →
      Func.wp Γ mulCutLinkCheckBvpChainsFn.body xs m Q X := by
  rintro ⟨bvpBuf, nodesOff, nCore, sliceLen, ⟨⟩⟩ m Q X
    ⟨bs, R, hSL2, hSLM, hNC, hLen, hL64, hm, hQ⟩
  have hMC : mulCutMaxCount = 268435456 := rfl
  have hSM : mulCutLinkMaxSliceLen = 128 := rfl
  have hRd := rd32Bound_mulCut hRead hm hL64
  dsimp only [Func.wp, mulCutLinkCheckBvpChainsFn]; qbe_dsimp
  have hSm1 : (sliceLen - 1).toNat = sliceLen.toNat - 1 := bv64_sub_c1 _ (by omega)
  have hBaseB : (nCore + (sliceLen - 1)).toNat = nCore.toNat + (sliceLen.toNat - 1) := by
    rw [bv64_add_toNat _ _ (by rw [hSm1]; omega), hSm1]
  have hA0b3 : (nodesOff + ((nCore <<< (2 : Nat)) + nCore) + 3).toNat =
      nodesOff.toNat + 5 * nCore.toNat + 3 := by
    have h5 := bv64_mul5_toNat (x := nCore) (by omega)
    have h0 : (nodesOff + ((nCore <<< (2 : Nat)) + nCore)).toNat =
        nodesOff.toNat + 5 * nCore.toNat := by
      rw [bv64_add_toNat _ _ (by rw [h5]; omega), h5]
    rw [bv64_add3 _ (by rw [h0]; omega), h0]
  have hB0b3 : (nodesOff + (((nCore + (sliceLen - 1)) <<< (2 : Nat)) +
      (nCore + (sliceLen - 1))) + 3).toNat =
      nodesOff.toNat + 5 * (nCore.toNat + (sliceLen.toNat - 1)) + 3 := by
    have h5 := bv64_mul5_toNat (x := nCore + (sliceLen - 1)) (by rw [hBaseB]; omega)
    rw [hBaseB] at h5
    have h0 : (nodesOff + (((nCore + (sliceLen - 1)) <<< (2 : Nat)) +
        (nCore + (sliceLen - 1)))).toNat =
        nodesOff.toNat + 5 * (nCore.toNat + (sliceLen.toNat - 1)) := by
      rw [bv64_add_toNat _ _ (by rw [h5]; omega), h5]
    rw [bv64_add3 _ (by rw [h0]; omega), h0]
  refine hRd.step (idx := .var _) hA0b3 (by omega) <|
    hRd.step (idx := .var _) hB0b3 (by omega) ?_
  qbe_dsimp
  let lhs0 := (word32At bs (nodesOff.toNat + 5 * nCore.toNat + 3)).toNat
  let rhs0 := (word32At bs (nodesOff.toNat + 5 * (nCore.toNat + (sliceLen.toNat - 1)) + 3)).toNat
  refine ⟨fun hLROk => ?_, fun _ => hQ 0#64 (fun h => by cases h)⟩
  qbe_bool_hyp hLROk; rcases hLROk with ⟨hLhs0, hRhs0⟩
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
      qbe_dsimp; exact hJ (sliceLen.toNat - 1) (1#64, ()) m
        ⟨rfl, 1, Nat.le_refl 1, by omega, rfl, rfl, fun _ h1 h2 => by omega⟩)
  rintro J rem ⟨jV, ⟨⟩⟩ mL hlt ⟨rfl, j, hj1, hjLe, hrem, rfl, hPrev⟩
  subst hrem; qbe_dsimp
  have hB : j < 2 ^ 64 ∧ j + 1 < 2 ^ 64 := by clear hPrev hlt hQ; omega
  have hjN := bv64_ofNat_toNat_lt hB.1
  refine ⟨fun hDone => ?_, fun hCont => ?_⟩
  · have hGe := bv64_ule_true_iff.mp hDone; rw [hjN] at hGe
    exact hQ 1#64 fun _ =>
      ⟨hLhs0, hRhs0, fun k hk1 hkLt => hPrev k hk1 (Nat.lt_of_lt_of_le hkLt hGe)⟩
  · have hjLt := bv64_ule_false_iff.mp hCont; rw [hjN] at hjLt
    have hJm1 : (BitVec.ofNat 64 j - 1).toNat = j - 1 := by
      rw [bv64_sub_c1 _ (by rw [hjN]; exact hj1), hjN]
    let nidA := nCore.toNat + (j - 1)
    let nidB := nCore.toNat + (sliceLen.toNat - 1) + (j - 1)
    have hNidA : (nCore + (BitVec.ofNat 64 j - 1)).toNat = nidA := by
      rw [bv64_add_toNat _ _ (by rw [hJm1]; clear hPrev hlt hQ; omega), hJm1]
    have hNidB : (nCore + (sliceLen - 1) + (BitVec.ofNat 64 j - 1)).toNat = nidB := by
      rw [bv64_add_toNat _ _ (by rw [hBaseB, hJm1]; clear hPrev hlt hQ; omega), hBaseB, hJm1]
    have hPa : (nodesOff + (((nCore + (BitVec.ofNat 64 j - 1)) <<< (2 : Nat)) +
        (nCore + (BitVec.ofNat 64 j - 1)))).toNat = nodesOff.toNat + 5 * nidA := by
      have h5 := bv64_mul5_toNat (x := nCore + (BitVec.ofNat 64 j - 1))
        (by rw [hNidA]; clear hPrev hlt hQ; omega)
      rw [hNidA] at h5
      rw [bv64_add_toNat _ _ (by rw [h5]; clear hPrev hlt hQ; omega), h5]
    refine hRd.quint hL64 hPa (by clear hPrev hlt hQ; omega) ?_; qbe_dsimp
    refine ⟨fun hOkA => ?_, fun _ => hQ 0#64 (fun h => by cases h)⟩
    qbe_bool_hyp hOkA
    rcases hOkA with ⟨⟨⟨hOpA, hWA⟩, ⟨hAA, hBA⟩⟩, hCA⟩
    have hJp1 : (BitVec.ofNat 64 j + 1).toNat = j + 1 := by
      rw [bv64_add1 _ (by rw [hjN]; exact hB.2), hjN]
    have hOpA' : (word32At bs (nodesOff.toNat + 5 * nidA)).toNat = BVProgInit.opAppend :=
      u32_toNat_eq_of_bv64_eq (by decide) hOpA
    have hWA' : (word32At bs (nodesOff.toNat + 5 * nidA + 1)).toNat = j + 1 := by
      have ht := congrArg BitVec.toNat (of_decide_eq_true hWA)
      rwa [bv64_u32_toNat, hJp1] at ht
    have hBA' : (word32At bs (nodesOff.toNat + 5 * nidA + 3)).toNat =
        (if j = 1 then lhs0 else nidA - 1) := by
      have ht := congrArg BitVec.toNat hBA
      rw [bv64_u32_toNat] at ht
      by_cases hjEq : j = 1
      · subst hjEq
        have hEq1 : (BitVec.ofNat 64 1 = (1 : BitVec 64)) := rfl
        simpa only [hEq1, ↓reduceIte, bv64_u32_toNat] using ht
      · have hNe1 : BitVec.ofNat 64 j ≠ 1 := fun h =>
          hjEq (by simpa [hjN] using congrArg BitVec.toNat h)
        simp only [hNe1, hjEq, ↓reduceIte] at ht ⊢
        rw [bv64_sub_c1 _ (by rw [hNidA]; clear hPrev hlt hQ; omega), hNidA] at ht
        exact ht
    have hCA' := u32_toNat_eq_of_bv64_eq (by decide) hCA
    let nidBBv := nCore + (sliceLen - 1) + (BitVec.ofNat 64 j - 1)
    have hPb : (nodesOff + ((nidBBv <<< (2 : Nat)) + nidBBv)).toNat =
        nodesOff.toNat + 5 * nidB := by
      have h5 := bv64_mul5_toNat (x := nidBBv)
        (by rw [hNidB]; clear hPrev hlt hQ hOpA' hWA' hAA hBA' hCA'; omega)
      rw [hNidB] at h5
      rw [bv64_add_toNat _ _
        (by rw [h5]; clear hPrev hlt hQ hOpA' hWA' hAA hBA' hCA'; omega), h5]
    refine hRd.quint hL64 hPb
      (by clear hPrev hlt hQ hOpA' hWA' hAA hBA' hCA'; omega) ?_; qbe_dsimp
    refine ⟨fun hOkB => ?_, fun _ => hQ 0#64 (fun h => by cases h)⟩
    qbe_bool_hyp hOkB
    rcases hOkB with ⟨⟨⟨hOpB, hWB⟩, ⟨hAB, hBB⟩⟩, hCB⟩
    have hOpB' : (word32At bs (nodesOff.toNat + 5 * nidB)).toNat = BVProgInit.opAppend :=
      u32_toNat_eq_of_bv64_eq (by decide) hOpB
    have hWB' : (word32At bs (nodesOff.toNat + 5 * nidB + 1)).toNat = j + 1 := by
      have ht := congrArg BitVec.toNat hWB
      rwa [bv64_u32_toNat, hJp1] at ht
    have hBB' : (word32At bs (nodesOff.toNat + 5 * nidB + 3)).toNat =
        (if j = 1 then rhs0 else nidB - 1) := by
      have ht := congrArg BitVec.toNat hBB
      rw [bv64_u32_toNat] at ht
      by_cases hjEq : j = 1
      · subst hjEq
        have hEq1 : (BitVec.ofNat 64 1 = (1 : BitVec 64)) := rfl
        simpa only [hEq1, ↓reduceIte, bv64_u32_toNat] using ht
      · have hNe1 : BitVec.ofNat 64 j ≠ 1 := fun h =>
          hjEq (by simpa [hjN] using congrArg BitVec.toNat h)
        simp only [hNe1, hjEq, ↓reduceIte] at ht ⊢
        rw [bv64_sub_c1 _
          (by rw [hNidB]; clear hPrev hlt hQ hOpA' hWA' hAA hBA' hCA'; omega), hNidB] at ht
        exact ht
    have hCB' := u32_toNat_eq_of_bv64_eq (by decide) hCB
    exact hlt (sliceLen.toNat - (j + 1)) _ m
      (by clear hPrev hlt hQ hOpA' hWA' hAA hBA' hCA' hOpB' hWB' hAB hBB' hCB'; omega)
      ⟨rfl, j + 1, by omega, hjLt, rfl, bv64_ofNat_add_lit j 1 hB.2,
        extend_range_from1 hPrev ⟨hOpA', hWA', hAA, hBA', hCA', hOpB', hWB', hAB, hBB', hCB'⟩⟩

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
  have hRd := rd32Bound_mulCut hRead hm hL64
  dsimp only [Func.wp, mulCutLinkCheckBvpTailFn]; qbe_dsimp
  have hEqIdx : (nNodes - 2).toNat = nNodes.toNat - 2 :=
    bv64_sub_toNat (show (2 : BitVec 64).toNat ≤ nNodes.toNat by change 2 ≤ _; omega)
  have hPe : (nodesOff + (((nNodes - 2) <<< (2 : Nat)) + (nNodes - 2))).toNat =
      nodesOff.toNat + 5 * (nNodes.toNat - 2) := by
    have h5 := bv64_mul5_toNat (x := nNodes - 2) (by rw [hEqIdx]; omega)
    rw [hEqIdx] at h5
    rw [bv64_add_toNat _ _ (by rw [h5]; omega), h5]
  have hPr : (nodesOff + (((nNodes - 2) <<< (2 : Nat)) + (nNodes - 2)) + 5).toNat =
      nodesOff.toNat + 5 * (nNodes.toNat - 1) := by
    rw [bv64_add5 _ (by rw [hPe]; omega), hPe]; omega
  refine hRd.quint hL64 hPe (by omega) ?_; qbe_dsimp
  refine hRd.quint hL64 hPr (by omega) ?_; qbe_dsimp
  refine ⟨fun hRtOk => ?_, fun _ => hQ 0#64 (fun h => by cases h)⟩
  qbe_bool_hyp hRtOk
  rcases hRtOk with ⟨⟨⟨hE0, hE1⟩, ⟨hE2, hR0⟩⟩, ⟨⟨hR1, hR2⟩, ⟨hR3, hR4⟩⟩⟩
  have hEop : (word32At bs (nodesOff.toNat + 5 * (nNodes.toNat - 2))).toNat = BVProgInit.opEq :=
    u32_toNat_eq_of_bv64_eq (by decide) hE0
  have hEbw := u32_toNat_eq_of_bv64_eq (by decide) hE1
  have hEc := u32_toNat_eq_of_bv64_eq (by decide) hE2
  have hRop : (word32At bs (nodesOff.toNat + 5 * (nNodes.toNat - 1))).toNat = BVProgInit.opBNot :=
    u32_toNat_eq_of_bv64_eq (by decide) hR0
  have hRbw := u32_toNat_eq_of_bv64_eq (by decide) hR1
  have hRa : (word32At bs (nodesOff.toNat + 5 * (nNodes.toNat - 1) + 2)).toNat =
      nNodes.toNat - 2 := by
    have ht := congrArg BitVec.toNat hR2
    rwa [bv64_u32_toNat, hEqIdx] at ht
  have hRb := u32_toNat_eq_of_bv64_eq (by decide) hR3
  have hRc := u32_toNat_eq_of_bv64_eq (by decide) hR4
  refine ⟨fun hIs1 => ?_, fun hNe1 => ?_⟩
  · have hSL1Eq : sliceLen.toNat = 1 := congrArg BitVec.toNat (of_decide_eq_true hIs1)
    refine hQ _ fun hSel => ?_
    have hAB := sel_eq1 hSel; qbe_bool_hyp hAB
    refine ⟨?_, hRop, hRbw, hRa, hRb, hRc⟩
    simp only [hSL1Eq, ↓reduceIte]
    exact ⟨hEop, hEbw, hAB.1, hAB.2, hEc⟩
  · have hSLNe1 : sliceLen.toNat ≠ 1 := fun h =>
      of_decide_eq_false hNe1 (BitVec.eq_of_toNat_eq h)
    have hSL2 : 2 ≤ sliceLen.toNat := by omega
    refine ⟨fun hAB => ?_, fun _ => hQ 0#64 (fun h => by cases h)⟩
    qbe_bool_hyp hAB
    have hSm1 : (sliceLen - 1).toNat = sliceLen.toNat - 1 := bv64_sub_c1 _ (by omega)
    have hSm2 : (sliceLen - 2).toNat = sliceLen.toNat - 2 :=
      bv64_sub_toNat (show (2 : BitVec 64).toNat ≤ sliceLen.toNat by change 2 ≤ _; omega)
    have hWantA : (nCore + (sliceLen - 2)).toNat = nCore.toNat + sliceLen.toNat - 2 := by
      rw [bv64_add_toNat _ _ (by rw [hSm2]; omega), hSm2]; omega
    have hWantB : (nCore + (sliceLen - 1) + (sliceLen - 2)).toNat =
        nCore.toNat + (sliceLen.toNat - 1) + sliceLen.toNat - 2 := by
      have h1 : (nCore + (sliceLen - 1)).toNat = nCore.toNat + (sliceLen.toNat - 1) := by
        rw [bv64_add_toNat _ _ (by rw [hSm1]; omega), hSm1]
      rw [bv64_add_toNat _ _ (by rw [h1, hSm2]; omega), h1, hSm2]; omega
    have hEaEq : (word32At bs (nodesOff.toNat + 5 * (nNodes.toNat - 2) + 2)).toNat =
        nCore.toNat + sliceLen.toNat - 2 := by
      have ht := congrArg BitVec.toNat (of_decide_eq_true hAB.1)
      rwa [bv64_u32_toNat, hWantA] at ht
    have hEbEq : (word32At bs (nodesOff.toNat + 5 * (nNodes.toNat - 2) + 3)).toNat =
        nCore.toNat + (sliceLen.toNat - 1) + sliceLen.toNat - 2 := by
      have ht := congrArg BitVec.toNat (of_decide_eq_true hAB.2)
      rwa [bv64_u32_toNat, hWantB] at ht
    refine stepCall (fun (rch, ()) m1 => m = m1 ∧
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
    · rintro ⟨rch, ⟨⟩⟩ m1 ⟨rfl, hRch⟩; qbe_dsimp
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
  have hRd := rd32Bound_mulCut hRead hm hL64
  dsimp only [Func.wp, mulCutLinkCheckBvpWfFn]; qbe_dsimp
  refine ⟨fun hInit => ?_, fun _ => hQ 0#64 (fun h => by cases h)⟩
  qbe_bool_hyp hInit
  rcases hInit with ⟨⟨hSL1, hSLM⟩, ⟨hL32, hAl⟩⟩
  change 1 ≤ sliceLen.toNat at hSL1
  change sliceLen.toNat ≤ mulCutLinkMaxSliceLen at hSLM
  change 32 ≤ bvpLen.toNat at hL32
  have hGe32 : 32 ≤ bs.length := hLenEq ▸ hL32
  have hAl4 : bs.length % 4 = 0 := by
    have ht := congrArg BitVec.toNat (of_decide_eq_true hAl)
    rwa [bv64_and3_toNat, hLenEq] at ht
  refine hRd.hdr8 hGe32 ?_; qbe_dsimp
  refine ⟨fun hHdr => ?_, fun _ => hQ 0#64 (fun h => by cases h)⟩
  let nVars := (word32At bs 2).toNat
  let nNodes := (word32At bs 3).toNat
  let tailNodes := 2 * (sliceLen.toNat - 1) + 2
  have hSm1 : (sliceLen - 1).toNat = sliceLen.toNat - 1 := bv64_sub_c1 _ hSL1
  have hTailBv : (((sliceLen - 1) <<< (1 : Nat)) + 2).toNat = tailNodes := by
    have h2 : ((sliceLen - 1) <<< (1 : Nat)).toNat = 2 * (sliceLen.toNat - 1) := by
      rw [bv64_shl1 _ (by rw [hSm1]; omega), hSm1]
    rw [bv64_add2 _ (by rw [h2]; omega), h2]
  have hMinBv : ((2 : BitVec 64) + (((sliceLen - 1) <<< (1 : Nat)) + 2)).toNat =
      2 + tailNodes := by
    rw [bv64_add_toNat _ _ (by rw [hTailBv]; change 2 + _ < _; omega), hTailBv]; rfl
  qbe_bool_hyp hHdr; rw [hMinBv] at hHdr
  rcases hHdr with ⟨⟨⟨⟨hMag, hVer⟩, ⟨hNV', hNN'⟩⟩, ⟨⟨hCw, hRt⟩, ⟨hR0, hR1⟩⟩⟩, hNMin⟩
  change nVars < mulCutMaxCount at hNV'
  change nNodes < mulCutMaxCount at hNN'
  have hMagEq : (word32At bs 0).toNat = BVProgInit.bvpMagic :=
    u32_toNat_eq_of_bv64_eq (by decide) hMag
  have hVerEq : (word32At bs 1).toNat = BVProgInit.bvpVersion :=
    u32_toNat_eq_of_bv64_eq (by decide) hVer
  have hCwEq := u32_toNat_eq_of_bv64_eq (by decide) hCw
  have hRtEq : (word32At bs 5).toNat + 1 = nNodes := by
    have ht := congrArg BitVec.toNat (of_decide_eq_true hRt)
    have h5lt := (word32At bs 5).toNat_lt
    rwa [bv64_add1 _ (by rw [bv64_u32_toNat]; omega), bv64_u32_toNat, bv64_u32_toNat] at ht
  have hR0Eq := u32_toNat_eq_of_bv64_eq (by decide) hR0
  have hR1Eq := u32_toNat_eq_of_bv64_eq (by decide) hR1
  refine ⟨fun hOk2 => ?_, fun _ => hQ 0#64 (fun h => by cases h)⟩
  qbe_bool_hyp hOk2
  let nCore := nNodes - tailNodes
  let nodesOff := 10 + 2 * nVars
  have hNCBv : (BitVec.ofNat 64 nNodes - (((sliceLen - 1) <<< (1 : Nat)) + 2)).toNat = nCore := by
    rw [bv64_sub_toNat (by rw [bv64_u32_toNat, hTailBv]; omega), bv64_u32_toNat, hTailBv]
  have hNCEv : nCore % 2 = 0 := by
    have ht := congrArg BitVec.toNat (of_decide_eq_true hOk2.1)
    rwa [bv64_and1_toNat, hNCBv] at ht
  have hNv2 : (BitVec.ofNat 64 nVars <<< (1 : Nat)).toNat = 2 * nVars := by
    rw [bv64_shl1 _ (by rw [bv64_u32_toNat]; omega), bv64_u32_toNat]
  have hNoBv : ((10 : BitVec 64) + (BitVec.ofNat 64 nVars <<< (1 : Nat))).toNat = nodesOff := by
    rw [bv64_add_toNat _ _ (by rw [hNv2]; change 10 + _ < _; omega), hNv2]; rfl
  have hTotBv : ((10 : BitVec 64) + (BitVec.ofNat 64 nVars <<< (1 : Nat)) +
      ((BitVec.ofNat 64 nNodes <<< (2 : Nat)) + BitVec.ofNat 64 nNodes)).toNat =
      10 + 2 * nVars + 5 * nNodes := by
    have h5 := bv64_mul5_toNat (x := BitVec.ofNat 64 nNodes) (by rw [bv64_u32_toNat]; omega)
    rw [bv64_u32_toNat] at h5
    rw [bv64_add_toNat _ _ (by rw [hNoBv, h5]; omega), hNoBv, h5]
  have hLenExact : bs.length = 4 * (10 + 2 * nVars + 5 * nNodes) := by
    have ht := congrArg BitVec.toNat (of_decide_eq_true hOk2.2)
    rwa [hLenEq, bv64_shl2 _ (by rw [hTotBv]; omega), hTotBv] at ht
  have hCw0 : ((8 : BitVec 64) + (BitVec.ofNat 64 nVars <<< (1 : Nat))).toNat = 8 + 2 * nVars := by
    rw [bv64_add_toNat _ _ (by rw [hNv2]; change 8 + _ < _; omega), hNv2]; rfl
  have hOffK (c : Nat) (hc : c ≤ 9) :
      ((10 : BitVec 64) + (BitVec.ofNat 64 nVars <<< (1 : Nat)) +
        BitVec.ofNat 64 c).toNat = nodesOff + c := by
    rw [bv64_add_c _ c (by rw [hNoBv]; omega), hNoBv]
  refine hRd.pair hL64 hCw0 (by omega) <|
    hRd.step (idx := .var _) hNoBv (by omega) ?_
  qbe_dsimp
  refine hRd.step (idx := .var _) (hOffK 1 (by decide)) (by omega) <|
    hRd.step (idx := .var _) (hOffK 2 (by decide)) (by omega) <|
    hRd.step (idx := .var _) (hOffK 3 (by decide)) (by omega) <|
    hRd.step (idx := .var _) (hOffK 4 (by decide)) (by omega) <|
    hRd.step (idx := .var _) (hOffK 5 (by decide)) (by omega) <|
    hRd.step (idx := .var _) (hOffK 6 (by decide)) (by omega) <|
    hRd.step (idx := .var _) (hOffK 7 (by decide)) (by omega) <|
    hRd.step (idx := .var _) (hOffK 8 (by decide)) (by omega) <|
    hRd.step (idx := .var _) (hOffK 9 (by decide)) (by omega) ?_
  qbe_dsimp
  refine ⟨fun hCOk => ?_, fun _ => hQ 0#64 (fun h => by cases h)⟩
  qbe_bool_hyp hCOk
  rcases hCOk with ⟨⟨⟨⟨hK0, hK1⟩, ⟨hK2, hK3⟩⟩, ⟨⟨hK4, hK5⟩, ⟨hK6, hK7⟩⟩⟩,
    ⟨⟨hK8, hK9⟩, ⟨hKa, hKb⟩⟩⟩
  have hCw0E := u32_toNat_eq_of_bv64_eq (by decide) hK0
  have hCw1E := u32_toNat_eq_of_bv64_eq (by decide) hK1
  have hN00 := u32_toNat_eq_of_bv64_eq (by decide) hK2
  have hN01 := u32_toNat_eq_of_bv64_eq (by decide) hK3
  have hN02 := u32_toNat_eq_of_bv64_eq (by decide) hK4
  have hN03 := u32_toNat_eq_of_bv64_eq (by decide) hK5
  have hN04 := u32_toNat_eq_of_bv64_eq (by decide) hK6
  have hN10 := u32_toNat_eq_of_bv64_eq (by decide) hK7
  have hN11 := u32_toNat_eq_of_bv64_eq (by decide) hK8
  have hN12 := u32_toNat_eq_of_bv64_eq (by decide) hK9
  have hN13 := u32_toNat_eq_of_bv64_eq (by decide) hKa
  have hN14 := u32_toNat_eq_of_bv64_eq (by decide) hKb
  refine stepCall (fun (rv, ()) m1 => m = m1 ∧
      (rv = 1#64 → ∀ k < nVars,
        (word32At bs (8 + 2 * k)).toNat = k ∧ (word32At bs (8 + 2 * k + 1)).toNat = 1))
    (hVars _ m _ X ?_) ?_
  · dsimp only [vals, Arg.val, checkBvpVarsSpec]
    exact ⟨bs, R, by rw [bv64_u32_toNat]; exact hNV',
      by rw [bv64_u32_toNat]; omega, hL64, hm, fun rc hrc => ⟨rfl, by
        rw [bv64_u32_toNat] at hrc; exact hrc⟩⟩
  · rintro ⟨rv, ⟨⟩⟩ m1 ⟨rfl, hRv⟩; qbe_dsimp
    refine ⟨fun hRv1 => ?_, fun _ => hQ 0#64 (fun h => by cases h)⟩
    have hVarsOk := hRv (of_decide_eq_true hRv1)
    refine stepCall (fun (rc0, ()) m2 => m = m2 ∧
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
      exact ⟨bs, R, by rw [bv64_u32_toNat]; exact hNV',
        by rw [hNCBv]; omega, by rw [hNCBv]; omega, by rw [hNCBv]; exact hNCEv,
        by rw [hNoBv, hNCBv]; omega, hL64, hm, fun rc hrc => ⟨rfl, by
          rw [hNoBv, bv64_u32_toNat, hNCBv] at hrc; exact hrc⟩⟩
    · rintro ⟨rc0, ⟨⟩⟩ m2 ⟨rfl, hRc0⟩; qbe_dsimp
      refine ⟨fun hRc1 => ?_, fun _ => hQ 0#64 (fun h => by cases h)⟩
      have hCoreOk := hRc0 (of_decide_eq_true hRc1)
      refine stepCall (fun (rt, ()) m3 => m = m3 ∧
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
        exact ⟨bs, R, hSL1, hSLM, by rw [bv64_u32_toNat]; exact hNN',
          by rw [bv64_u32_toNat]; exact hNMin,
          by rw [hNCBv, bv64_u32_toNat],
          by rw [hNoBv, bv64_u32_toNat]; omega, hL64, hm, fun rc hrc => ⟨rfl, by
            rw [hNoBv, bv64_u32_toNat, hNCBv] at hrc; exact hrc⟩⟩
      · rintro ⟨rt, ⟨⟩⟩ m3 ⟨rfl, hRt'⟩; qbe_dsimp
        refine hQ rt fun h1 => ?_
        obtain ⟨hTailOk, hRop, hRbw, hRa, hRb, hRc⟩ := hRt' h1
        exact ⟨hSL1, hSLM, hGe32, hAl4, hMagEq, hVerEq, hNV', hNN', hCwEq, hRtEq, hR0Eq, hR1Eq,
          hNMin, hNCEv, hLenExact, hVarsOk, hCw0E, hCw1E,
          hN00, hN01, hN02, hN03, hN04, hN10, hN11, hN12, hN13, hN14,
          hCoreOk, hTailOk, hRop, hRbw, hRa, hRb, hRc⟩

/-! ## 3. WP Proofs for Part B (`BVP1` Gate Match, PI-Map & Lane Embedding: 7 Functions) -/

theorem mulCutLinkBvpGateMatch_wp (Γ : Env)
    (hRead : ∀ xs m Q X, readU32Spec xs m Q X → Γ "mul_cut_read_u32" [i64, i64] [i64] xs m Q X) :
    ∀ xs m Q X, bvpGateMatchSpec xs m Q X →
      Func.wp Γ mulCutLinkBvpGateMatchFn.body xs m Q X := by
  rintro ⟨bvpBuf, nodesOff, nCore, ma, mb, tl, ⟨⟩⟩ m Q X
    ⟨bs, R, hma32, hmb32, htl32, hNC, hLen, hL64, hm, hQ⟩
  have hMC : mulCutMaxCount = 268435456 := rfl
  have hRd := rd32Bound_mulCut hRead hm hL64
  dsimp only [Func.wp, mulCutLinkBvpGateMatchFn]; qbe_dsimp
  have hma0 := u32_beq_zero_eq_bv64_decide hma32
  have hmb0 := u32_beq_zero_eq_bv64_decide hmb32
  have hmbF32 : (mb ^^^ 1).toNat < 2 ^ 32 := by
    rw [BitVec.toNat_xor, show (1 : BitVec 64).toNat = 1 from rfl]
    exact Nat.xor_lt_two_pow hmb32 (by decide)
  have hmbFU : UInt32.ofNat (mb ^^^ 1).toNat = UInt32.ofNat mb.toNat ^^^ 1 := by
    apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
    rw [UInt32.toNat_toBitVec, u32_ofNat_toNat_lt hmbF32, BitVec.toNat_xor,
        UInt32.toNat_toBitVec, UInt32.toNat_xor, u32_ofNat_toNat_lt hmb32]; rfl
  have hcomp : (UInt32.ofNat ma.toNat == (UInt32.ofNat mb.toNat ^^^ 1)) =
      decide (ma = (mb ^^^ 1)) := by
    rw [← hmbFU]; exact u32_beq_eq_bv64_decide hma32 hmbF32
  have hma1 := u32_beq_one_eq_bv64_decide hma32
  have hmb1 := u32_beq_one_eq_bv64_decide hmb32
  have hmab := u32_beq_eq_bv64_decide hma32 hmb32
  have htl0 := u32_beq_zero_eq_bv64_decide htl32
  have htlMb := u32_beq_eq_bv64_decide htl32 hmb32
  have htlMa := u32_beq_eq_bv64_decide htl32 hma32
  refine ⟨fun hc0 => ?_, fun hc0' => ?_⟩
  · have hc0s : (decide (ma = 0) || decide (mb = 0) || decide (ma = (mb ^^^ 1))) = true := hc0
    have hG : bvpGateMatch bs nodesOff.toNat nCore.toNat (UInt32.ofNat ma.toNat)
        (UInt32.ofNat mb.toNat) (UInt32.ofNat tl.toNat) = decide (tl = 0) := by
      unfold bvpGateMatch; rw [hma0, hmb0, hcomp, hc0s, htl0]; rfl
    exact q_sel_bool hG hQ
  · have hc0s : (decide (ma = 0) || decide (mb = 0) || decide (ma = (mb ^^^ 1))) = false := hc0'
    refine ⟨fun hc1 => ?_, fun hc1' => ?_⟩
    · have hG : bvpGateMatch bs nodesOff.toNat nCore.toNat (UInt32.ofNat ma.toNat)
          (UInt32.ofNat mb.toNat) (UInt32.ofNat tl.toNat) = decide (tl = mb) := by
        unfold bvpGateMatch; rw [hma0, hmb0, hcomp, hc0s, hma1, hc1, htlMb]; rfl
      exact q_sel_bool hG hQ
    · refine ⟨fun hc2 => ?_, fun hc2' => ?_⟩
      · have hG : bvpGateMatch bs nodesOff.toNat nCore.toNat (UInt32.ofNat ma.toNat)
            (UInt32.ofNat mb.toNat) (UInt32.ofNat tl.toNat) = decide (tl = ma) := by
          unfold bvpGateMatch
          rw [hma0, hmb0, hcomp, hc0s, hma1, hc1', hmb1, hc2, htlMa]; rfl
        exact q_sel_bool hG hQ
      · refine ⟨fun hc3 => ?_, fun hc3' => ?_⟩
        · have hG : bvpGateMatch bs nodesOff.toNat nCore.toNat (UInt32.ofNat ma.toNat)
              (UInt32.ofNat mb.toNat) (UInt32.ofNat tl.toNat) = decide (tl = ma) := by
            unfold bvpGateMatch
            rw [hma0, hmb0, hcomp, hc0s, hma1, hc1', hmb1, hc2', hmab, hc3, htlMa]; rfl
          exact q_sel_bool hG hQ
        · have hTlN := u32_ofNat_toNat_lt htl32
          refine ⟨fun hBOk => ?_, fun hBNo => ?_⟩
          · qbe_bool_hyp hBOk
            rcases hBOk with ⟨⟨hEv, hGe2Nat⟩, hLtCNat⟩
            have hEvNat : tl.toNat % 2 = 0 := by
              have ht := congrArg BitVec.toNat (of_decide_eq_true hEv)
              rwa [bv64_and1_toNat] at ht
            have hP : (nodesOff + ((tl <<< (2 : Nat)) + tl)).toNat =
                nodesOff.toNat + 5 * tl.toNat := by
              have h5 := bv64_mul5_toNat (x := tl) (by omega)
              rw [bv64_add_toNat _ _ (by rw [h5]; omega), h5]
            have hPa : (nodesOff + ((tl <<< (2 : Nat)) + tl) + 2).toNat =
                nodesOff.toNat + 5 * tl.toNat + 2 := by
              rw [bv64_add2 _ (by rw [hP]; omega), hP]
            have hPb : (nodesOff + ((tl <<< (2 : Nat)) + tl) + 3).toNat =
                nodesOff.toNat + 5 * tl.toNat + 3 := by
              rw [bv64_add3 _ (by rw [hP]; omega), hP]
            refine hRd.step (idx := .var _) hP (by omega) <|
              hRd.step (idx := .var _) hPa (by omega) <|
              hRd.step (idx := .var _) hPb (by omega) ?_
            qbe_dsimp
            let opW := word32At bs (nodesOff.toNat + 5 * tl.toNat)
            let aW := word32At bs (nodesOff.toNat + 5 * tl.toNat + 2)
            let bW := word32At bs (nodesOff.toNat + 5 * tl.toNat + 3)
            have hOpEq : (opW == UInt32.ofNat BVProgInit.opAnd) =
                decide (BitVec.ofNat 64 opW.toNat = 3) := by
              have h := u32_beq_eq_bv64_decide (a := BitVec.ofNat 64 opW.toNat) (b := 3)
                (by rw [bv64_u32_toNat]; exact opW.toNat_lt) (by decide)
              rwa [bv64_u32_toNat, u32_ofNat_eq_self] at h
            have heq1 : (aW == UInt32.ofNat ma.toNat) =
                decide (BitVec.ofNat 64 aW.toNat = ma) := by
              have h := u32_beq_eq_bv64_decide (a := BitVec.ofNat 64 aW.toNat) (b := ma)
                (by rw [bv64_u32_toNat]; exact aW.toNat_lt) hma32
              rwa [bv64_u32_toNat, u32_ofNat_eq_self] at h
            have heq2 : (bW == UInt32.ofNat mb.toNat) =
                decide (BitVec.ofNat 64 bW.toNat = mb) := by
              have h := u32_beq_eq_bv64_decide (a := BitVec.ofNat 64 bW.toNat) (b := mb)
                (by rw [bv64_u32_toNat]; exact bW.toNat_lt) hmb32
              rwa [bv64_u32_toNat, u32_ofNat_eq_self] at h
            have heq3 : (aW == UInt32.ofNat mb.toNat) =
                decide (BitVec.ofNat 64 aW.toNat = mb) := by
              have h := u32_beq_eq_bv64_decide (a := BitVec.ofNat 64 aW.toNat) (b := mb)
                (by rw [bv64_u32_toNat]; exact aW.toNat_lt) hmb32
              rwa [bv64_u32_toNat, u32_ofNat_eq_self] at h
            have heq4 : (bW == UInt32.ofNat ma.toNat) =
                decide (BitVec.ofNat 64 bW.toNat = ma) := by
              have h := u32_beq_eq_bv64_decide (a := BitVec.ofNat 64 bW.toNat) (b := ma)
                (by rw [bv64_u32_toNat]; exact bW.toNat_lt) hma32
              rwa [bv64_u32_toNat, u32_ofNat_eq_self] at h
            have hG : bvpGateMatch bs nodesOff.toNat nCore.toNat (UInt32.ofNat ma.toNat)
                (UInt32.ofNat mb.toNat) (UInt32.ofNat tl.toNat) =
                (decide (BitVec.ofNat 64 opW.toNat = 3) &&
                  ((decide (BitVec.ofNat 64 aW.toNat = ma) &&
                    decide (BitVec.ofNat 64 bW.toNat = mb)) ||
                   (decide (BitVec.ofNat 64 aW.toNat = mb) &&
                    decide (BitVec.ofNat 64 bW.toNat = ma)))) := by
              unfold bvpGateMatch
              rw [hma0, hmb0, hcomp, hc0s, hma1, hc1', hmb1, hc2', hmab, hc3']
              dsimp only [↓reduceIte]; rw [hTlN]
              have hCnd : (tl.toNat % 2 == 0 && decide (2 ≤ tl.toNat) &&
                  decide (tl.toNat < nCore.toNat)) = true := by
                change 2 ≤ tl.toNat at hGe2Nat
                simp [hEvNat, hGe2Nat, hLtCNat]
              simp only [Bool.false_eq_true, ↓reduceIte, hCnd]
              dsimp only [opW, aW, bW] at hOpEq heq1 heq2 heq3 heq4
              rw [hOpEq, heq1, heq2, heq3, heq4]
            exact q_sel_bool hG hQ
          · qbe_bool_hyp hBNo
            have hCndF : (tl.toNat % 2 == 0 && decide (2 ≤ tl.toNat) &&
                decide (tl.toNat < nCore.toNat)) = false := by
              cases hc : (tl.toNat % 2 == 0 && decide (2 ≤ tl.toNat) &&
                  decide (tl.toNat < nCore.toNat))
              · rfl
              · simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
                rcases hBNo with (h1 | h2) | h3
                · exact absurd (BitVec.eq_of_toNat_eq (by rw [bv64_and1_toNat]; exact hc.1.1))
                    (of_decide_eq_false h1)
                · exact absurd hc.1.2 h2
                · exact absurd hc.2 h3
            have hG : bvpGateMatch bs nodesOff.toNat nCore.toNat (UInt32.ofNat ma.toNat)
                (UInt32.ofNat mb.toNat) (UInt32.ofNat tl.toNat) = false := by
              unfold bvpGateMatch
              rw [hma0, hmb0, hcomp, hc0s, hma1, hc1', hmb1, hc2', hmab, hc3']
              dsimp only [↓reduceIte]; rw [hTlN, hCndF]; rfl
            rwa [hG] at hQ

theorem mulCutLinkCheckBvpVarBounds_wp (Γ : Env)
    (hRead : ∀ xs m Q X, readU32Spec xs m Q X → Γ "mul_cut_read_u32" [i64, i64] [i64] xs m Q X) :
    ∀ xs m Q X, checkBvpVarBoundsSpec xs m Q X →
      Func.wp Γ mulCutLinkCheckBvpVarBoundsFn.body xs m Q X := by
  rintro ⟨witBuf, offV, nVars, nPi, ⟨⟩⟩ m Q X ⟨witBs, R, hNV, hNP, hLen, hL64, hm, hQ⟩
  have hMC : mulCutMaxCount = 268435456 := rfl
  have hRd := rd32Bound_mulCut hRead hm hL64
  dsimp only [Func.wp, mulCutLinkCheckBvpVarBoundsFn]
  refine wp_loop_group
    (fun rem (kV, ()) mL => m = mL ∧ ∃ k : Nat, k ≤ nVars.toNat ∧ rem = nVars.toNat - k ∧
      kV = BitVec.ofNat 64 k ∧
      ∀ j < k, 1 ≤ (word32At witBs (offV.toNat + j)).toNat ∧
        (word32At witBs (offV.toNat + j)).toNat ≤ nPi.toNat)
    ?_ (fun J hJ => by
      qbe_dsimp; exact hJ nVars.toNat (0#64, ()) m
        ⟨rfl, 0, Nat.zero_le _, Nat.sub_zero _, rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩)
  rintro J rem ⟨kV, ⟨⟩⟩ mL hlt ⟨rfl, k, hkLe, hrem, rfl, hPrev⟩
  subst hrem; qbe_dsimp
  have hB : k < 2 ^ 64 ∧ k + 1 < 2 ^ 64 := by clear hPrev hlt hQ; omega
  have hkN := bv64_ofNat_toNat_lt hB.1
  refine ⟨fun hDone => ?_, fun hCont => ?_⟩
  · have hGe := bv64_ule_true_iff.mp hDone; rw [hkN] at hGe
    exact hQ 1#64 fun _ j hj => hPrev j (Nat.lt_of_lt_of_le hj hGe)
  · have hkLt := bv64_ule_false_iff.mp hCont; rw [hkN] at hkLt
    have hIdx : (offV + BitVec.ofNat 64 k).toNat = offV.toNat + k := by
      rw [bv64_add_toNat _ _ (by rw [hkN]; clear hPrev hlt hQ; omega), hkN]
    refine hRd.step (idx := .var _) hIdx (by clear hPrev hlt hQ; omega) ?_; qbe_dsimp
    refine ⟨fun hOk => ?_, fun _ => hQ 0#64 (fun h => by cases h)⟩
    qbe_bool_hyp hOk
    exact hlt (nVars.toNat - (k + 1)) _ m (by clear hPrev hlt hQ; omega)
      ⟨rfl, k + 1, hkLt, rfl, bv64_ofNat_add_lit k 1 hB.2, extend_lt_succ hPrev hOk⟩

theorem mulCutLinkCheckBvpPiMap_wp (Γ : Env)
    (hRead : ∀ xs m Q X, readU32Spec xs m Q X → Γ "mul_cut_read_u32" [i64, i64] [i64] xs m Q X)
    (hVb : ∀ xs m Q X, checkBvpVarBoundsSpec xs m Q X →
      Γ "mul_cut_link_check_bvp_var_bounds" [i64, i64, i64, i64] [i64] xs m Q X) :
    ∀ xs m Q X, checkBvpPiMapSpec xs m Q X →
      Func.wp Γ mulCutLinkCheckBvpPiMapFn.body xs m Q X := by
  rintro ⟨bvpBuf, witBuf, offV, offP, nPi, nCore, ⟨⟩⟩ m Q X
    ⟨bvpBs, witBs, Rb, Rw, h32, hNV, hNP, hNC, hBL, hB64, hWV, hWP, hW64, hmB, hmW, hQ⟩
  have hMC : mulCutMaxCount = 268435456 := rfl
  have hRdB := rd32Bound_mulCut hRead hmB hB64
  have hRdW := rd32Bound_mulCut hRead hmW hW64
  let nVars := (word32At bvpBs 2).toNat
  let nodesOff := 10 + 2 * nVars
  dsimp only [Func.wp, mulCutLinkCheckBvpPiMapFn]
  refine hRdB.imm 2 (by decide) (by omega) ?_
  refine stepCall (fun (r0, ()) m1 => m = m1 ∧
      (r0 = 1#64 → ∀ k < nVars,
        1 ≤ (word32At witBs (offV.toNat + k)).toNat ∧
        (word32At witBs (offV.toNat + k)).toNat ≤ nPi.toNat))
    (hVb _ m _ X ?_) ?_
  · dsimp only [vals, Arg.val, checkBvpVarBoundsSpec]
    exact ⟨witBs, Rw, by rw [bv64_u32_toNat]; exact hNV, hNP,
      by rw [bv64_u32_toNat]; exact hWV, hW64, hmW, fun rc hrc => ⟨rfl, by
        rw [bv64_u32_toNat] at hrc; exact hrc⟩⟩
  · rintro ⟨r0, ⟨⟩⟩ m1 ⟨rfl, hR0⟩; qbe_dsimp
    refine ⟨fun hR01 => ?_, fun _ => hQ 0#64 (fun h => by cases h)⟩
    have hVarsBnd := hR0 (of_decide_eq_true hR01)
    have hNoBv : ((10 : BitVec 64) + (BitVec.ofNat 64 nVars <<< (1 : Nat))).toNat = nodesOff := by
      have h2 : (BitVec.ofNat 64 nVars <<< (1 : Nat)).toNat = 2 * nVars := by
        rw [bv64_shl1 _ (by rw [bv64_u32_toNat]; omega), bv64_u32_toNat]
      rw [bv64_add_toNat _ _ (by rw [h2]; change 10 + _ < _; omega), h2]; rfl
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
        qbe_dsimp; exact hJ nPi.toNat (0#64, ()) m
          ⟨rfl, 0, Nat.zero_le _, Nat.sub_zero _, rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩)
    rintro J rem ⟨vV, ⟨⟩⟩ mL hlt ⟨rfl, v, hvLe, hrem, rfl, hPrev⟩
    subst hrem; qbe_dsimp
    have hB : v < 2 ^ 64 ∧ v + 1 < 2 ^ 64 := by clear hPrev hlt hQ; omega
    have hvN := bv64_ofNat_toNat_lt hB.1
    refine ⟨fun hDone => ?_, fun hCont => ?_⟩
    · have hGe := bv64_ule_true_iff.mp hDone; rw [hvN] at hGe
      refine hQ 1#64 fun _ => ⟨by simp [readWords], by simp [readWords], ?_, ?_⟩
      · intro k hk; rw [link_readWords_getD hk]; exact hVarsBnd k hk
      · intro u hu; dsimp only; rw [link_readWords_getD hu]; intro hNe
        have hP := hPrev u (Nat.lt_of_lt_of_le hu hGe) hNe
        refine ⟨hP.1, hP.2.1, hP.2.2.1, hP.2.2.2.1, hP.2.2.2.2.1, ?_⟩
        rw [link_readWords_getD hP.2.2.2.2.1]; exact hP.2.2.2.2.2
    · have hvLt := bv64_ule_false_iff.mp hCont; rw [hvN] at hvLt
      have hNext := bv64_ofNat_add_lit v 1 hB.2
      have hPidx : (offP + BitVec.ofNat 64 v).toNat = offP.toNat + v := by
        rw [bv64_add_toNat _ _ (by rw [hvN]; clear hPrev hlt hQ; omega), hvN]
      refine hRdW.step (idx := .var _) hPidx (by clear hPrev hlt hQ; omega) ?_; qbe_dsimp
      let nd := word32At witBs (offP.toNat + v)
      refine ⟨fun hUn => ?_, fun _ => ?_⟩
      · have hEqUn := link_bv64_eq_unmapped (of_decide_eq_true hUn)
        exact hlt (nPi.toNat - (v + 1)) _ m (by clear hPrev hlt hQ; omega)
          ⟨rfl, v + 1, hvLt, rfl, hNext,
            extend_lt_succ hPrev (fun hNe => absurd hEqUn hNe)⟩
      · refine ⟨fun hBOk => ?_, fun _ => hQ 0#64 (fun h => by cases h)⟩
        qbe_bool_hyp hBOk
        rcases hBOk with ⟨⟨hEv, hGe2Nat⟩, hLtCNat⟩
        change 2 ≤ nd.toNat at hGe2Nat
        change nd.toNat < nCore.toNat at hLtCNat
        have hEvNat : nd.toNat % 2 = 0 := by
          have ht := congrArg BitVec.toNat (of_decide_eq_true hEv)
          rwa [bv64_and1_toNat, bv64_u32_toNat] at ht
        have hNp : ((10 : BitVec 64) + (BitVec.ofNat 64 nVars <<< (1 : Nat)) +
            ((BitVec.ofNat 64 nd.toNat <<< (2 : Nat)) +
              BitVec.ofNat 64 nd.toNat)).toNat = nodesOff + 5 * nd.toNat := by
          have h5 := bv64_mul5_toNat (x := BitVec.ofNat 64 nd.toNat)
            (by rw [bv64_u32_toNat]; clear hPrev hlt hQ; omega)
          rw [bv64_u32_toNat] at h5
          rw [bv64_add_toNat _ _
            (by rw [hNoBv, h5]; clear hPrev hlt hQ; omega), hNoBv, h5]
        have hNpa : ((10 : BitVec 64) + (BitVec.ofNat 64 nVars <<< (1 : Nat)) +
            ((BitVec.ofNat 64 nd.toNat <<< (2 : Nat)) +
              BitVec.ofNat 64 nd.toNat) + 2).toNat = nodesOff + 5 * nd.toNat + 2 := by
          rw [bv64_add2 _ (by rw [hNp]; clear hPrev hlt hQ; omega), hNp]
        refine hRdB.step (idx := .var _) hNp (by clear hPrev hlt hQ; omega) <|
          hRdB.step (idx := .var _) hNpa (by clear hPrev hlt hQ; omega) ?_
        qbe_dsimp
        refine ⟨fun hOkK => ?_, fun _ => hQ 0#64 (fun h => by cases h)⟩
        qbe_bool_hyp hOkK
        rcases hOkK with ⟨hOpEq, hKLt⟩
        have hOpVar : (word32At bvpBs (nodesOff + 5 * nd.toNat)).toNat = BVProgInit.opVar :=
          u32_toNat_eq_of_bv64_eq (by decide) hOpEq
        let k := (word32At bvpBs (nodesOff + 5 * nd.toNat + 2)).toNat
        change k < nVars at hKLt
        have hVidx : (offV + BitVec.ofNat 64 k).toNat = offV.toNat + k := by
          rw [bv64_add_toNat _ _ (by rw [bv64_u32_toNat]; clear hPrev hlt hQ; omega),
              bv64_u32_toNat]
        refine hRdW.step (idx := .var _) hVidx
          (by clear hPrev hlt hQ; omega) ?_; qbe_dsimp
        refine ⟨fun hPOk => ?_, fun _ => hQ 0#64 (fun h => by cases h)⟩
        have hPvEq : (word32At witBs (offV.toNat + k)).toNat = v + 1 := by
          have ht := congrArg BitVec.toNat (of_decide_eq_true hPOk)
          rwa [bv64_u32_toNat, bv64_add1 _ (by rw [hvN]; exact hB.2), hvN] at ht
        exact hlt (nPi.toNat - (v + 1)) _ m (by clear hPrev hlt hQ; omega)
          ⟨rfl, v + 1, hvLt, rfl, hNext,
            extend_lt_succ hPrev (fun _ => ⟨hEvNat, hGe2Nat, hLtCNat, hOpVar, hKLt, hPvEq⟩)⟩

theorem mulCutLinkMapBvpLit_wp (Γ : Env)
    (hRead : ∀ xs m Q X, readU32Spec xs m Q X → Γ "mul_cut_read_u32" [i64, i64] [i64] xs m Q X) :
    ∀ xs m Q X, mapBvpLitSpec xs m Q X →
      Func.wp Γ mulCutLinkMapBvpLitFn.body xs m Q X := by
  rintro ⟨witBuf, offP, offL, nPi, lit, ⟨⟩⟩ m Q X
    ⟨witBs, R, nLane, hLit32, hNP, hNL, hBnd, hLP, hLL, hL64, hm, hQ⟩
  have hRd := rd32Bound_mulCut hRead hm hL64
  dsimp only [Func.wp, mulCutLinkMapBvpLitFn]; qbe_dsimp
  have hv : (lit >>> (1 : Nat)).toNat = lit.toNat / 2 := bv64_lshr_toNat lit 1
  have huV : (UInt32.ofNat lit.toNat >>> 1).toNat = lit.toNat / 2 := by
    rw [u32_lsr1_toNat, u32_ofNat_toNat_lt hLit32]
  refine ⟨fun hIs0 => ?_, fun hNe0 => ?_⟩
  · have hv0 : lit.toNat / 2 = 0 := by
      have ht := congrArg BitVec.toNat (of_decide_eq_true hIs0); rwa [hv] at ht
    have hM : mapLaneToBvpLit nPi.toNat (readWords witBs offP.toNat nPi.toNat)
        (readWords witBs offL.toNat nLane) (UInt32.ofNat lit.toNat) =
        UInt32.ofNat lit.toNat &&& 1 := by
      unfold mapLaneToBvpLit; rw [huV]; simp [hv0]
    rw [hM] at hQ
    have hInvEq : lit &&& 1 = BitVec.ofNat 64 (UInt32.ofNat lit.toNat &&& 1).toNat := by
      apply BitVec.eq_of_toNat_eq
      rw [bv64_and1_toNat, u32_and1_toNat, u32_ofNat_toNat_lt hLit32,
          bv64_ofNat_toNat_lt (by omega)]
    rwa [← hInvEq] at hQ
  · have hvPos : lit.toNat / 2 ≠ 0 := fun h0 =>
      of_decide_eq_false hNe0 (BitVec.eq_of_toNat_eq (by rw [hv]; exact h0))
    refine ⟨fun hIsPi => ?_, fun hGtPi => ?_⟩
    · have hvLe : lit.toNat / 2 ≤ nPi.toNat := by
        have := bv64_ule_true_iff.mp hIsPi; rwa [hv] at this
      have hIdx : (offP + ((lit >>> (1 : Nat)) - 1)).toNat =
          offP.toNat + (lit.toNat / 2 - 1) := by
        have h1 : ((lit >>> (1 : Nat)) - 1).toNat = lit.toNat / 2 - 1 := by
          rw [bv64_sub_c1 _ (by rw [hv]; omega), hv]
        rw [bv64_add_toNat _ _ (by rw [h1]; omega), h1]
      refine hRd.step (idx := .var _) hIdx (by omega) ?_; qbe_dsimp
      let nd := word32At witBs (offP.toNat + (lit.toNat / 2 - 1))
      refine ⟨fun hUn => ?_, fun hNotUn => ?_⟩
      · have hEqUn := link_bv64_eq_unmapped (of_decide_eq_true hUn)
        have hM : mapLaneToBvpLit nPi.toNat (readWords witBs offP.toNat nPi.toNat)
            (readWords witBs offL.toNat nLane) (UInt32.ofNat lit.toNat) = mulCutLinkUnmapped := by
          unfold mapLaneToBvpLit; rw [huV]
          simp [hvPos, hvLe, link_readWords_getD (by omega : lit.toNat / 2 - 1 < nPi.toNat), hEqUn]
        rwa [hM] at hQ
      · have hNeUn := link_bv64_ne_unmapped (of_decide_eq_false hNotUn)
        have hM : mapLaneToBvpLit nPi.toNat (readWords witBs offP.toNat nPi.toNat)
            (readWords witBs offL.toNat nLane) (UInt32.ofNat lit.toNat) =
            nd ^^^ (UInt32.ofNat lit.toNat &&& 1) := by
          unfold mapLaneToBvpLit; rw [huV]
          simp [hvPos, hvLe, link_readWords_getD (by omega : lit.toNat / 2 - 1 < nPi.toNat),
            hNeUn, nd]
        rw [hM] at hQ
        have hXor := u32_ofNat_xor_and1_bv64 nd.toNat_lt hLit32
        rw [u32_ofNat_eq_self, BitVec.ofNat_toNat, BitVec.setWidth_eq] at hXor
        rwa [← hXor] at hQ
    · have hvGt : nPi.toNat < lit.toNat / 2 := by
        have := bv64_ule_false_iff.mp hGtPi; rwa [hv] at this
      have hIdx : (offL + ((lit >>> (1 : Nat)) - nPi - 1)).toNat =
          offL.toNat + (lit.toNat / 2 - nPi.toNat - 1) := by
        have h1 : ((lit >>> (1 : Nat)) - nPi).toNat = lit.toNat / 2 - nPi.toNat := by
          rw [bv64_sub_toNat (by rw [hv]; omega), hv]
        have h2 : ((lit >>> (1 : Nat)) - nPi - 1).toNat = lit.toNat / 2 - nPi.toNat - 1 := by
          rw [bv64_sub_c1 _ (by rw [h1]; omega), h1]
        rw [bv64_add_toNat _ _ (by rw [h2]; omega), h2]
      refine hRd.step (idx := .var _) hIdx (by omega) ?_; qbe_dsimp
      let nd := word32At witBs (offL.toNat + (lit.toNat / 2 - nPi.toNat - 1))
      refine ⟨fun hUn => ?_, fun hNotUn => ?_⟩
      · have hEqUn := link_bv64_eq_unmapped (of_decide_eq_true hUn)
        have hM : mapLaneToBvpLit nPi.toNat (readWords witBs offP.toNat nPi.toNat)
            (readWords witBs offL.toNat nLane) (UInt32.ofNat lit.toNat) = mulCutLinkUnmapped := by
          unfold mapLaneToBvpLit; rw [huV]
          simp [hvPos, show ¬ (lit.toNat / 2 ≤ nPi.toNat) by omega,
            link_readWords_getD (by omega : lit.toNat / 2 - nPi.toNat - 1 < nLane), hEqUn]
        rwa [hM] at hQ
      · have hNeUn := link_bv64_ne_unmapped (of_decide_eq_false hNotUn)
        have hM : mapLaneToBvpLit nPi.toNat (readWords witBs offP.toNat nPi.toNat)
            (readWords witBs offL.toNat nLane) (UInt32.ofNat lit.toNat) =
            nd ^^^ (UInt32.ofNat lit.toNat &&& 1) := by
          unfold mapLaneToBvpLit; rw [huV]
          simp [hvPos, show ¬ (lit.toNat / 2 ≤ nPi.toNat) by omega,
            link_readWords_getD (by omega : lit.toNat / 2 - nPi.toNat - 1 < nLane), hNeUn, nd]
        rw [hM] at hQ
        have hXor := u32_ofNat_xor_and1_bv64 nd.toNat_lt hLit32
        rw [u32_ofNat_eq_self, BitVec.ofNat_toNat, BitVec.setWidth_eq] at hXor
        rwa [← hXor] at hQ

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
  have hRdB := rd32Bound_mulCut hRead hmB hB64
  have hRdC := rd32Bound_mulCut hRead hmC hC64
  have hRdW := rd32Bound_mulCut hRead hmW hW64
  let nPi := (word32At cutBs 0).toNat
  let nOut := (word32At cutBs 2).toNat
  let nTgt := (word32At cutBs 3).toNat
  let nLane := (word32At cutBs 4).toNat
  let offLane := 6 + 2 * nTgt + nOut
  let nVars := (word32At bvpBs 2).toNat
  let nodesOff := 10 + 2 * nVars
  dsimp only [Func.wp, mulCutLinkCheckLaneGatesFn]
  refine hRdC.imm 0 (by decide) (by omega) <|
    hRdC.imm 2 (by decide) (by omega) <|
    hRdC.imm 3 (by decide) (by omega) <|
    hRdC.imm 4 (by decide) (by omega) ?_
  qbe_dsimp
  refine hRdB.imm 2 (by decide) (by omega) ?_; qbe_dsimp
  have hOffLBv : ((6 : BitVec 64) + (BitVec.ofNat 64 nTgt <<< (1 : Nat)) +
      BitVec.ofNat 64 nOut).toNat = offLane := by
    have ht2 : (BitVec.ofNat 64 nTgt <<< (1 : Nat)).toNat = 2 * nTgt := by
      rw [bv64_shl1 _ (by rw [bv64_u32_toNat]; omega), bv64_u32_toNat]
    have h0 : ((6 : BitVec 64) + (BitVec.ofNat 64 nTgt <<< (1 : Nat))).toNat = 6 + 2 * nTgt := by
      rw [bv64_add_toNat _ _ (by rw [ht2]; change 6 + _ < _; omega), ht2]; rfl
    rw [bv64_add_toNat _ _ (by rw [h0, bv64_u32_toNat]; omega), h0, bv64_u32_toNat]
  have hNoBv : ((10 : BitVec 64) + (BitVec.ofNat 64 nVars <<< (1 : Nat))).toNat = nodesOff := by
    have h2 : (BitVec.ofNat 64 nVars <<< (1 : Nat)).toNat = 2 * nVars := by
      rw [bv64_shl1 _ (by rw [bv64_u32_toNat]; omega), bv64_u32_toNat]
    rw [bv64_add_toNat _ _ (by rw [h2]; change 10 + _ < _; omega), h2]; rfl
  have hLim0 : (BitVec.ofNat 64 nPi + 1).toNat = nPi + 1 := by
    rw [bv64_add1 _ (by rw [bv64_u32_toNat]; omega), bv64_u32_toNat]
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
      qbe_dsimp; exact hJ nLane (0#64, ()) m
        ⟨rfl, 0, Nat.zero_le _, Nat.sub_zero _, rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩)
  rintro J rem ⟨iV, ⟨⟩⟩ mL hlt ⟨rfl, i, hiLe, hrem, rfl, hPrev⟩
  subst hrem; qbe_dsimp
  have hB : i < 2 ^ 64 ∧ i + 1 < 2 ^ 64 := by clear hPrev hlt hQ; omega
  have hiN := bv64_ofNat_toNat_lt hB.1
  refine ⟨fun hDone => ?_, fun hCont => ?_⟩
  · have hGe := bv64_ule_true_iff.mp hDone; rw [hiN, bv64_u32_toNat] at hGe
    exact hQ 1#64 fun _ k hk => hPrev k (Nat.lt_of_lt_of_le hk hGe)
  · have hiLt := bv64_ule_false_iff.mp hCont; rw [hiN, bv64_u32_toNat] at hiLt
    have hNext := bv64_ofNat_add_lit i 1 hB.2
    have hMidx : (offL + BitVec.ofNat 64 i).toNat = offL.toNat + i := by
      rw [bv64_add_toNat _ _ (by rw [hiN]; clear hPrev hlt hQ; omega), hiN]
    refine hRdW.step (idx := .var _) hMidx (by clear hPrev hlt hQ; omega) ?_; qbe_dsimp
    let tl := word32At witBs (offL.toNat + i)
    refine ⟨fun hUn => ?_, fun _ => ?_⟩
    · have hEqUn := link_bv64_eq_unmapped (of_decide_eq_true hUn)
      refine hlt (nLane - (i + 1)) _ m (by clear hPrev hlt hQ; omega)
        ⟨rfl, i + 1, hiLt, rfl, hNext, extend_lt_succ hPrev ?_⟩
      dsimp only [laneMap]; rw [link_readWords_getD hiLt]
      intro hNe; exact absurd hEqUn hNe
    · refine ⟨fun hTlLt => ?_, fun _ => hQ 0#64 (fun h => by cases h)⟩
      have hTlCore : tl.toNat < nCore.toNat := by
        have := bv64_ult_true_iff.mp hTlLt; rwa [bv64_u32_toNat] at this
      have hIa : ((6 : BitVec 64) + (BitVec.ofNat 64 nTgt <<< (1 : Nat)) +
          BitVec.ofNat 64 nOut + (BitVec.ofNat 64 i <<< (1 : Nat))).toNat =
          offLane + 2 * i := by
        have hi2 : (BitVec.ofNat 64 i <<< (1 : Nat)).toNat = 2 * i := by
          rw [bv64_shl1 _ (by rw [hiN]; clear hPrev hlt hQ; omega), hiN]
        rw [bv64_add_toNat _ _ (by rw [hOffLBv, hi2]; clear hPrev hlt hQ; omega), hOffLBv, hi2]
      refine hRdC.pair hC64 hIa (by clear hPrev hlt hQ; omega) ?_; qbe_dsimp
      let la := word32At cutBs (offLane + 2 * i)
      let lb := word32At cutBs (offLane + 2 * i + 1)
      refine ⟨fun hOkAB => ?_, fun _ => hQ 0#64 (fun h => by cases h)⟩
      have hLim : (BitVec.ofNat 64 nPi + 1 + BitVec.ofNat 64 i).toNat = nPi + 1 + i := by
        rw [bv64_add_toNat _ _ (by rw [hLim0, hiN]; clear hPrev hlt hQ; omega), hLim0, hiN]
      qbe_bool_hyp hOkAB; dsimp only [nPi] at hLim; rw [hLim] at hOkAB
      rcases hOkAB with ⟨hLaBnd, hLbBnd⟩
      let ma := mapLaneToBvpLit nPi piToBvp laneMap la
      let mb := mapLaneToBvpLit nPi piToBvp laneMap lb
      refine stepCall (fun (r, ()) m1 => m = m1 ∧ r = BitVec.ofNat 64 ma.toNat)
        (hMap _ m _ X ?_) ?_
      · dsimp only [vals, Arg.val, mapBvpLitSpec]
        refine ⟨witBs, Rw, nLane, by rw [bv64_u32_toNat]; exact la.toNat_lt,
          by rw [bv64_u32_toNat]; exact hPiM, hLaneM,
          by rw [bv64_u32_toNat, bv64_u32_toNat]
             have h1 : (la >>> 1).toNat < nPi + 1 + i := hLaBnd
             rw [u32_lsr1_toNat] at h1; dsimp only [la] at h1; clear hPrev hlt hQ; omega,
          by rw [bv64_u32_toNat]; exact hWP, hWL, hW64, hmW, ⟨rfl, ?_⟩⟩
        rw [bv64_u32_toNat, bv64_u32_toNat, u32_ofNat_eq_self]
      · rintro ⟨rA, ⟨⟩⟩ m1 ⟨rfl, rfl⟩
        refine stepCall (fun (r, ()) m2 => m = m2 ∧ r = BitVec.ofNat 64 mb.toNat)
          (hMap _ m _ X ?_) ?_
        · dsimp only [vals, Arg.val, mapBvpLitSpec]
          refine ⟨witBs, Rw, nLane, by rw [bv64_u32_toNat]; exact lb.toNat_lt,
            by rw [bv64_u32_toNat]; exact hPiM, hLaneM,
            by rw [bv64_u32_toNat, bv64_u32_toNat]
               have h1 : (lb >>> 1).toNat < nPi + 1 + i := hLbBnd
               rw [u32_lsr1_toNat] at h1; dsimp only [lb] at h1; clear hPrev hlt hQ; omega,
            by rw [bv64_u32_toNat]; exact hWP, hWL, hW64, hmW, ⟨rfl, ?_⟩⟩
          rw [bv64_u32_toNat, bv64_u32_toNat, u32_ofNat_eq_self]
        · rintro ⟨rB, ⟨⟩⟩ m2 ⟨rfl, rfl⟩; qbe_dsimp
          refine ⟨fun hMOk => ?_, fun _ => hQ 0#64 (fun h => by cases h)⟩
          qbe_bool_hyp hMOk
          have hMaNe := link_bv64_ne_unmapped hMOk.1
          have hMbNe := link_bv64_ne_unmapped hMOk.2
          refine stepCall (fun (rgm, ()) m3 => m = m3 ∧
              rgm = BitVec.ofNat 64
                (if bvpGateMatch bvpBs nodesOff nCore.toNat ma mb tl then 1 else 0))
            (hGm _ m _ X ?_) ?_
          · dsimp only [vals, Arg.val, bvpGateMatchSpec]
            refine ⟨bvpBs, Rb,
              by rw [bv64_u32_toNat]; exact ma.toNat_lt,
              by rw [bv64_u32_toNat]; exact mb.toNat_lt,
              by rw [bv64_u32_toNat]; exact tl.toNat_lt,
              hNC, by rw [hNoBv]; exact hBL, hB64, hmB, ⟨rfl, ?_⟩⟩
            dsimp only [nVars] at hNoBv
            simp only [hNoBv, bv64_u32_toNat, u32_ofNat_eq_self]; rfl
          · rintro ⟨rgm, ⟨⟩⟩ m3 ⟨rfl, rfl⟩; qbe_dsimp
            refine ⟨fun hGmOk => ?_, fun _ => hQ 0#64 (fun h => by cases h)⟩
            have hGmTrue : bvpGateMatch bvpBs nodesOff nCore.toNat ma mb tl = true := by
              have h1 := of_decide_eq_true hGmOk
              cases hg : bvpGateMatch bvpBs nodesOff nCore.toNat ma mb tl
              · simp [hg] at h1
              · rfl
            refine hlt (nLane - (i + 1)) _ m (by clear hPrev hlt hQ; omega)
              ⟨rfl, i + 1, hiLt, rfl, hNext, extend_lt_succ hPrev ?_⟩
            dsimp only
            have hTl : laneMap.getD i mulCutLinkUnmapped = tl := link_readWords_getD hiLt
            have hG : (readAndPairs cutBs offLane nLane).getD i (0, 0) = (la, lb) :=
              link_readAndPairs_getD hiLt
            simp only [Array.getD] at hG
            rw [hTl]; intro _; rw [hG]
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
  have hRdB := rd32Bound_mulCut hRead hmB hB64
  have hRdC := rd32Bound_mulCut hRead hmC hC64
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
  dsimp only [Func.wp, mulCutLinkCheckLaneOutsFn]; qbe_dsimp
  have hPkN := bv64_ofNat_toNat_lt (by omega : lo * 65536 + sliceLen * 2 + side < 2 ^ 64)
  have hSideBv : (BitVec.ofNat 64 (lo * 65536 + sliceLen * 2 + side) &&& 1).toNat = side := by
    rw [bv64_and1_toNat, hPkN]; omega
  have hSLBv :
      ((BitVec.ofNat 64 (lo * 65536 + sliceLen * 2 + side) >>> (1 : Nat)) &&& 32767).toNat =
      sliceLen := by
    rw [bv64_and32767_toNat, bv64_lshr_toNat, hPkN]; omega
  have hLoBv : (BitVec.ofNat 64 (lo * 65536 + sliceLen * 2 + side) >>> (16 : Nat)).toNat = lo := by
    rw [bv64_lshr_toNat, hPkN]; omega
  refine hRdC.imm 0 (by decide) (by omega) <|
    hRdC.imm 2 (by decide) (by omega) <|
    hRdC.imm 3 (by decide) (by omega) <|
    hRdC.imm 4 (by decide) (by omega) ?_
  qbe_dsimp
  refine hRdB.imm 2 (by decide) (by omega) <|
    hRdB.imm 3 (by decide) (by omega) ?_
  qbe_dsimp
  have hOffLoBv : ((6 : BitVec 64) + (BitVec.ofNat 64 nTgt <<< (1 : Nat)) +
      BitVec.ofNat 64 nOut + (BitVec.ofNat 64 nLane <<< (1 : Nat))).toNat = offLaneOuts := by
    have ht2 : (BitVec.ofNat 64 nTgt <<< (1 : Nat)).toNat = 2 * nTgt := by
      rw [bv64_shl1 _ (by rw [bv64_u32_toNat]; omega), bv64_u32_toNat]
    have hl2 : (BitVec.ofNat 64 nLane <<< (1 : Nat)).toNat = 2 * nLane := by
      rw [bv64_shl1 _ (by rw [bv64_u32_toNat]; omega), bv64_u32_toNat]
    have h0 : ((6 : BitVec 64) + (BitVec.ofNat 64 nTgt <<< (1 : Nat))).toNat = 6 + 2 * nTgt := by
      rw [bv64_add_toNat _ _ (by rw [ht2]; change 6 + _ < _; omega), ht2]; rfl
    have h1 : ((6 : BitVec 64) + (BitVec.ofNat 64 nTgt <<< (1 : Nat)) +
        BitVec.ofNat 64 nOut).toNat = 6 + 2 * nTgt + nOut := by
      rw [bv64_add_toNat _ _ (by rw [h0, bv64_u32_toNat]; omega), h0, bv64_u32_toNat]
    rw [bv64_add_toNat _ _ (by rw [h1, hl2]; omega), h1, hl2]
  have hNoBv : ((10 : BitVec 64) + (BitVec.ofNat 64 nVars <<< (1 : Nat))).toNat = nodesOff := by
    have h2 : (BitVec.ofNat 64 nVars <<< (1 : Nat)).toNat = 2 * nVars := by
      rw [bv64_shl1 _ (by rw [bv64_u32_toNat]; omega), bv64_u32_toNat]
    rw [bv64_add_toNat _ _ (by rw [h2]; change 10 + _ < _; omega), h2]; rfl
  let slBv := (BitVec.ofNat 64 (lo * 65536 + sliceLen * 2 + side) >>> (1 : Nat)) &&& 32767
  have hSm1 : (slBv - 1).toNat = sliceLen - 1 := by
    rw [bv64_sub_c1 _ (by rw [hSLBv]; exact hSL1), hSLBv]
  have hTailBv : (((slBv - 1) <<< (1 : Nat)) + 2).toNat = 2 * (sliceLen - 1) + 2 := by
    have h2 : ((slBv - 1) <<< (1 : Nat)).toNat = 2 * (sliceLen - 1) := by
      rw [bv64_shl1 _ (by rw [hSm1]; omega), hSm1]
    rw [bv64_add2 _ (by rw [h2]; omega), h2]
  have hNCBv : (BitVec.ofNat 64 nNodes - (((slBv - 1) <<< (1 : Nat)) + 2)).toNat = nCore := by
    rw [bv64_sub_toNat (by rw [bv64_u32_toNat, hTailBv]; omega), bv64_u32_toNat, hTailBv]
  have hLimBv : (BitVec.ofNat 64 nPi + 1 + BitVec.ofNat 64 nLane).toNat = nPi + 1 + nLane := by
    have h0 : (BitVec.ofNat 64 nPi + 1).toNat = nPi + 1 := by
      rw [bv64_add1 _ (by rw [bv64_u32_toNat]; omega), bv64_u32_toNat]
    rw [bv64_add_toNat _ _ (by rw [h0, bv64_u32_toNat]; omega), h0, bv64_u32_toNat]
  let ncBv := BitVec.ofNat 64 nNodes - (((slBv - 1) <<< (1 : Nat)) + 2)
  have hBaseOut {c : Bool}
      (hc : c = decide ((BitVec.ofNat 64 (lo * 65536 + sliceLen * 2 + side) &&& 1) = 0)) :
      (if c then ncBv else ncBv + (slBv - 1)).toNat =
        (if side == 0 then nCore else nCore + (sliceLen - 1)) := by
    subst hc
    by_cases hs0 : side = 0
    · subst hs0
      have hBv0 : (BitVec.ofNat 64 (lo * 65536 + sliceLen * 2 + 0) &&& 1) = 0 :=
        BitVec.eq_of_toNat_eq (by rw [hSideBv]; rfl)
      simp only [decide_eq_true hBv0, ↓reduceIte, beq_self_eq_true]
      exact hNCBv
    · have hBvNe : (BitVec.ofNat 64 (lo * 65536 + sliceLen * 2 + side) &&& 1) ≠ 0 := fun h =>
        hs0 (by have := congrArg BitVec.toNat h; rwa [hSideBv] at this)
      simp only [decide_eq_false hBvNe, beq_eq_false_iff_ne.mpr hs0, Bool.false_eq_true, ↓reduceIte]
      rw [bv64_add_toNat _ _ (by rw [hNCBv, hSm1]; omega), hNCBv, hSm1]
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
      qbe_dsimp; exact hJ sliceLen (0#64, ()) m
        ⟨rfl, 0, Nat.zero_le _, Nat.sub_zero _, rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩)
  rintro J rem ⟨jV, ⟨⟩⟩ mL hlt ⟨rfl, j, hjLe, hrem, rfl, hPrev⟩
  subst hrem; qbe_dsimp
  have hB : j < 2 ^ 64 ∧ j + 1 < 2 ^ 64 := by clear hPrev hlt hQ; omega
  have hjN := bv64_ofNat_toNat_lt hB.1
  refine ⟨fun hDone => ?_, fun hCont => ?_⟩
  · have hGe := bv64_ule_true_iff.mp hDone; rw [hjN, hSLBv] at hGe
    exact hQ 1#64 fun _ k hk => hPrev k (Nat.lt_of_lt_of_le hk hGe)
  · have hjLt := bv64_ule_false_iff.mp hCont; rw [hjN, hSLBv] at hjLt
    have hNext := bv64_ofNat_add_lit j 1 hB.2
    have hCi : ((6 : BitVec 64) + (BitVec.ofNat 64 nTgt <<< (1 : Nat)) +
        BitVec.ofNat 64 nOut + (BitVec.ofNat 64 nLane <<< (1 : Nat)) +
        ((BitVec.ofNat 64 (lo * 65536 + sliceLen * 2 + side) >>> (16 : Nat)) +
          BitVec.ofNat 64 j)).toNat = offLaneOuts + (lo + j) := by
      have hC : ((BitVec.ofNat 64 (lo * 65536 + sliceLen * 2 + side) >>> (16 : Nat)) +
          BitVec.ofNat 64 j).toNat = lo + j := by
        rw [bv64_add_toNat _ _ (by rw [hLoBv, hjN]; clear hPrev hlt hQ; omega), hLoBv, hjN]
      dsimp only [nTgt, nOut, nLane]
      rw [bv64_add_toNat _ _ (by rw [hOffLoBv, hC]; clear hPrev hlt hQ; omega), hOffLoBv, hC]
    refine hRdC.step (idx := .var _) hCi (by clear hPrev hlt hQ; omega) ?_; qbe_dsimp
    let ol := word32At cutBs (offLaneOuts + (lo + j))
    refine ⟨fun hInB => ?_, fun _ => hQ 0#64 (fun h => by cases h)⟩
    have hOlBnd : (ol >>> 1).toNat < nPi + 1 + nLane := by
      have := bv64_ult_true_iff.mp hInB
      rwa [bv64_lshr1_u32_toNat, hLimBv] at this
    let mo := mapLaneToBvpLit nPi piToBvp laneMap ol
    refine stepCall (fun (r, ()) m1 => m = m1 ∧ r = BitVec.ofNat 64 mo.toNat)
      (hMap _ m _ X ?_) ?_
    · dsimp only [vals, Arg.val, mapBvpLitSpec]
      refine ⟨witBs, Rw, nLane, by rw [bv64_u32_toNat]; exact ol.toNat_lt,
        by rw [bv64_u32_toNat]; exact hPiM, hLaneM,
        by rw [bv64_u32_toNat, bv64_u32_toNat]
           rw [u32_lsr1_toNat] at hOlBnd; exact hOlBnd,
        by rw [bv64_u32_toNat]; exact hWP, hWL, hW64, hmW, ⟨rfl, ?_⟩⟩
      rw [bv64_u32_toNat, bv64_u32_toNat, u32_ofNat_eq_self]
    · rintro ⟨rM, ⟨⟩⟩ m1 ⟨rfl, rfl⟩; qbe_dsimp
      refine ⟨fun hMOk => ?_, fun _ => hQ 0#64 (fun h => by cases h)⟩
      have hMoNe := link_bv64_ne_unmapped (of_decide_eq_true hMOk)
      refine ⟨fun hLen1 => ?_, fun hLenNe1 => ?_⟩
      · have hSL1Eq : sliceLen = 1 := by
          have ht := congrArg BitVec.toNat (of_decide_eq_true hLen1); rwa [hSLBv] at ht
        have hPw : ((10 : BitVec 64) + (BitVec.ofNat 64 nVars <<< (1 : Nat)) +
            ((ncBv <<< (2 : Nat)) + ncBv) + 2 +
            (BitVec.ofNat 64 (lo * 65536 + sliceLen * 2 + side) &&& 1)).toNat =
            nodesOff + 5 * nCore + 2 + side := by
          have h5 := bv64_mul5_toNat (x := ncBv) (by rw [hNCBv]; clear hPrev hlt hQ; omega)
          rw [hNCBv] at h5
          have h0 : ((10 : BitVec 64) + (BitVec.ofNat 64 nVars <<< (1 : Nat)) +
              ((ncBv <<< (2 : Nat)) + ncBv)).toNat = nodesOff + 5 * nCore := by
            rw [bv64_add_toNat _ _ (by rw [hNoBv, h5]; clear hPrev hlt hQ; omega), hNoBv, h5]
          have h1 : ((10 : BitVec 64) + (BitVec.ofNat 64 nVars <<< (1 : Nat)) +
              ((ncBv <<< (2 : Nat)) + ncBv) + 2).toNat = nodesOff + 5 * nCore + 2 := by
            rw [bv64_add2 _ (by rw [h0]; clear hPrev hlt hQ; omega), h0]
          rw [bv64_add_toNat _ _ (by rw [h1, hSideBv]; clear hPrev hlt hQ; omega), h1, hSideBv]
        refine hRdB.step (idx := .var _) hPw (by clear hPrev hlt hQ; omega) ?_; qbe_dsimp
        refine ⟨fun hEq1 => ?_, fun _ => hQ 0#64 (fun h => by cases h)⟩
        have hMoEq : mo.toNat = bvpOutNode bvpBs nodesOff nCore sliceLen side j := by
          have ht := congrArg BitVec.toNat (of_decide_eq_true hEq1)
          rw [bv64_u32_toNat, bv64_u32_toNat] at ht
          unfold bvpOutNode; simp only [hSL1Eq, beq_self_eq_true, ↓reduceIte]; exact ht
        refine hlt (sliceLen - (j + 1)) _ m (by clear hPrev hlt hQ; omega)
          ⟨rfl, j + 1, hjLt, rfl, hNext, extend_lt_succ hPrev ?_⟩
        rw [link_readWords_getD (by clear hPrev hlt hQ; omega)]; exact ⟨hOlBnd, hMoNe, hMoEq⟩
      · have hSLNe1 : sliceLen ≠ 1 := fun h =>
          of_decide_eq_false hLenNe1 (BitVec.eq_of_toNat_eq (by rw [hSLBv, h]; rfl))
        refine ⟨fun hJ0 => ?_, fun hJNe0 => ?_⟩
        · have hj0 : j = 0 := by
            have ht := congrArg BitVec.toNat (of_decide_eq_true hJ0); rwa [hjN] at ht
          have hBo := hBaseOut rfl
          let boBv :=
            if decide ((BitVec.ofNat 64 (lo * 65536 + sliceLen * 2 + side) &&& 1) = 0)
            then ncBv else ncBv + (slBv - 1)
          have hPb3 : ((10 : BitVec 64) + (BitVec.ofNat 64 nVars <<< (1 : Nat)) +
              ((boBv <<< (2 : Nat)) + boBv) + 3).toNat =
              nodesOff + 5 * (if side == 0 then nCore else nCore + (sliceLen - 1)) + 3 := by
            have h5 := bv64_mul5_toNat (x := boBv)
              (by rw [hBo]; clear hPrev hlt hQ; split <;> omega)
            rw [hBo] at h5
            have h0 : ((10 : BitVec 64) + (BitVec.ofNat 64 nVars <<< (1 : Nat)) +
                ((boBv <<< (2 : Nat)) + boBv)).toNat =
                nodesOff + 5 * (if side == 0 then nCore else nCore + (sliceLen - 1)) := by
              rw [bv64_add_toNat _ _
                (by rw [hNoBv, h5]; clear hPrev hlt hQ; split <;> omega), hNoBv, h5]
            rw [bv64_add3 _ (by rw [h0]; clear hPrev hlt hQ; split <;> omega), h0]
          refine hRdB.step (idx := .var _) hPb3
            (by clear hPrev hlt hQ; split <;> omega) ?_; qbe_dsimp
          refine ⟨fun hEq0 => ?_, fun _ => hQ 0#64 (fun h => by cases h)⟩
          have hMoEq : mo.toNat = bvpOutNode bvpBs nodesOff nCore sliceLen side j := by
            have ht := congrArg BitVec.toNat (of_decide_eq_true hEq0)
            rw [bv64_u32_toNat, bv64_u32_toNat] at ht
            unfold bvpOutNode
            simp only [beq_eq_false_iff_ne.mpr hSLNe1, Bool.false_eq_true, ↓reduceIte, hj0,
              beq_self_eq_true]; exact ht
          refine hlt (sliceLen - (j + 1)) _ m (by clear hPrev hlt hQ; omega)
            ⟨rfl, j + 1, hjLt, rfl, hNext, extend_lt_succ hPrev ?_⟩
          rw [link_readWords_getD (by clear hPrev hlt hQ; omega)]; exact ⟨hOlBnd, hMoNe, hMoEq⟩
        · have hjPos : j ≠ 0 := fun h =>
            of_decide_eq_false hJNe0 (BitVec.eq_of_toNat_eq (by rw [hjN, h]; rfl))
          have hBo := hBaseOut rfl
          let nidBv :=
            (if decide ((BitVec.ofNat 64 (lo * 65536 + sliceLen * 2 + side) &&& 1) = 0)
             then ncBv else ncBv + (slBv - 1)) + (BitVec.ofNat 64 j - 1)
          have hNid : nidBv.toNat =
              (if side == 0 then nCore else nCore + (sliceLen - 1)) + j - 1 := by
            have hJm1 : (BitVec.ofNat 64 j - 1).toNat = j - 1 := by
              rw [bv64_sub_c1 _ (by rw [hjN]; clear hPrev hlt hQ; omega), hjN]
            rw [bv64_add_toNat _ _
              (by rw [hBo, hJm1]; clear hPrev hlt hQ; split <;> omega), hBo, hJm1]
            clear hPrev hlt hQ; omega
          have hPn2 : ((10 : BitVec 64) + (BitVec.ofNat 64 nVars <<< (1 : Nat)) +
              ((nidBv <<< (2 : Nat)) + nidBv) + 2).toNat =
              nodesOff +
                5 * ((if side == 0 then nCore else nCore + (sliceLen - 1)) + j - 1) + 2 := by
            have h5 := bv64_mul5_toNat (x := nidBv)
              (by rw [hNid]; clear hPrev hlt hQ; split <;> omega)
            rw [hNid] at h5
            have h0 : ((10 : BitVec 64) + (BitVec.ofNat 64 nVars <<< (1 : Nat)) +
                ((nidBv <<< (2 : Nat)) + nidBv)).toNat =
                nodesOff +
                  5 * ((if side == 0 then nCore else nCore + (sliceLen - 1)) + j - 1) := by
              rw [bv64_add_toNat _ _
                (by rw [hNoBv, h5]; clear hPrev hlt hQ; split <;> omega), hNoBv, h5]
            rw [bv64_add2 _ (by rw [h0]; clear hPrev hlt hQ; split <;> omega), h0]
          refine hRdB.step (idx := .var _) hPn2
            (by clear hPrev hlt hQ; split <;> omega) ?_; qbe_dsimp
          refine ⟨fun hEqN => ?_, fun _ => hQ 0#64 (fun h => by cases h)⟩
          have hMoEq : mo.toNat = bvpOutNode bvpBs nodesOff nCore sliceLen side j := by
            have ht := congrArg BitVec.toNat (of_decide_eq_true hEqN)
            rw [bv64_u32_toNat, bv64_u32_toNat] at ht
            unfold bvpOutNode
            simp only [beq_eq_false_iff_ne.mpr hSLNe1, beq_eq_false_iff_ne.mpr hjPos,
              Bool.false_eq_true, ↓reduceIte]; exact ht
          refine hlt (sliceLen - (j + 1)) _ m (by clear hPrev hlt hQ; omega)
            ⟨rfl, j + 1, hjLt, rfl, hNext, extend_lt_succ hPrev ?_⟩
          rw [link_readWords_getD (by clear hPrev hlt hQ; omega)]; exact ⟨hOlBnd, hMoNe, hMoEq⟩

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
  have hRdB := rd32Bound_mulCut hRead hmB hB64
  have hRdG := rd32Bound_mulCut hRead hmG hG64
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
  dsimp only [Func.wp, mulCutLinkCheckOneLaneFn]; qbe_dsimp
  have hPkN := bv64_ofNat_toNat_lt (by omega : lo * 65536 + sliceLen < 2 ^ 64)
  have hLoBv : (BitVec.ofNat 64 (lo * 65536 + sliceLen) >>> (16 : Nat)).toNat = lo := by
    rw [bv64_lshr_toNat, hPkN]; omega
  have hSLBv : (BitVec.ofNat 64 (lo * 65536 + sliceLen) &&& 65535).toNat = sliceLen := by
    rw [bv64_and65535_toNat, hPkN]; omega
  refine hRdB.imm 2 (by decide) (by omega) <|
    hRdB.imm 3 (by decide) (by omega) ?_
  qbe_dsimp
  refine hRdG.imm 0 (by decide) (by omega) <|
    hRdG.imm 4 (by decide) (by omega) ?_
  qbe_dsimp
  let slBv := BitVec.ofNat 64 (lo * 65536 + sliceLen) &&& 65535
  have hSm1 : (slBv - 1).toNat = sliceLen - 1 := by
    rw [bv64_sub_c1 _ (by rw [hSLBv]; exact hSL1), hSLBv]
  have hTailBv : (((slBv - 1) <<< (1 : Nat)) + 2).toNat = 2 * (sliceLen - 1) + 2 := by
    have h2 : ((slBv - 1) <<< (1 : Nat)).toNat = 2 * (sliceLen - 1) := by
      rw [bv64_shl1 _ (by rw [hSm1]; omega), hSm1]
    rw [bv64_add2 _ (by rw [h2]; omega), h2]
  have hNCBv : (BitVec.ofNat 64 nNodes - (((slBv - 1) <<< (1 : Nat)) + 2)).toNat = nCore := by
    rw [bv64_sub_toNat (by rw [bv64_u32_toNat, hTailBv]; omega), bv64_u32_toNat, hTailBv]
  have hOffP : (witCur + BitVec.ofNat 64 nVars).toNat = witCur.toNat + nVars := by
    rw [bv64_add_toNat _ _ (by rw [bv64_u32_toNat]; omega), bv64_u32_toNat]
  have hOffMG : (witCur + BitVec.ofNat 64 nVars + BitVec.ofNat 64 nPi).toNat =
      witCur.toNat + nVars + nPi := by
    rw [bv64_add_toNat _ _ (by rw [hOffP, bv64_u32_toNat]; omega), hOffP, bv64_u32_toNat]
  have hOffMI : (witCur + BitVec.ofNat 64 nVars + BitVec.ofNat 64 nPi +
      BitVec.ofNat 64 nLaneG).toNat = witCur.toNat + nVars + nPi + nLaneG := by
    rw [bv64_add_toNat _ _ (by rw [hOffMG, bv64_u32_toNat]; omega), hOffMG, bv64_u32_toNat]
  let varToPi := readWords witBs witCur.toNat nVars
  let piToBvp := readWords witBs (witCur.toNat + nVars) nPi
  let laneGToBvp := readWords witBs (witCur.toNat + nVars + nPi) nLaneG
  let laneIToBvp := readWords witBs (witCur.toNat + nVars + nPi + nLaneG) nLaneI
  refine stepCall (fun (rp, ()) m1 => m = m1 ∧
      (rp = 1#64 → BvpPiMapOk bvpBs nPi nVars nCore varToPi piToBvp))
    (hPi _ m _ X ?_) ?_
  · dsimp only [vals, Arg.val]
    exact ⟨bvpBs, witBs, Rb, Rw, h32, hNV, by rw [bv64_u32_toNat]; exact hPiM,
      by rw [hNCBv]; omega, by rw [hNCBv]; omega, hB64, by omega,
      by rw [hOffP, bv64_u32_toNat]; omega, hW64, hmB, hmW,
      fun rc hrc => ⟨rfl, by rw [hOffP, bv64_u32_toNat, hNCBv] at hrc; exact hrc⟩⟩
  · rintro ⟨rp, ⟨⟩⟩ m1 ⟨rfl, hRp⟩; qbe_dsimp
    refine ⟨fun hRp1 => ?_, fun _ => hQ 0#64 (fun h => by cases h)⟩
    have hPiOk := hRp (of_decide_eq_true hRp1)
    refine stepCall (fun (rgg, ()) m2 => m = m2 ∧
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
    · dsimp only [vals, Arg.val]
      exact ⟨bvpBs, goldBs, witBs, Rb, Rg, Rw, h32, h24G, hPiM, hOutG, hTgtG, hLaneG, hNV,
        by rw [hNCBv]; omega, by rw [hNCBv]; omega, hB64, by omega, hG64,
        by rw [hOffP]; omega, by rw [hOffMG]; omega, hW64, hmB, hmG, hmW,
        fun rc hrc => ⟨rfl, by rw [hOffP, hOffMG, hNCBv] at hrc; exact hrc⟩⟩
    · rintro ⟨rgg, ⟨⟩⟩ m2 ⟨rfl, hRgg⟩; qbe_dsimp
      refine ⟨fun hRgg1 => ?_, fun _ => hQ 0#64 (fun h => by cases h)⟩
      have hGGates := hRgg (of_decide_eq_true hRgg1)
      have hPkG : (((BitVec.ofNat 64 (lo * 65536 + sliceLen) >>> (16 : Nat)) <<< (16 : Nat)) |||
          (slBv <<< (1 : Nat))) = BitVec.ofNat 64 (lo * 65536 + sliceLen * 2 + 0) := by
        have hL : (BitVec.ofNat 64 (lo * 65536 + sliceLen) >>> (16 : Nat)) =
            BitVec.ofNat 64 lo :=
          BitVec.eq_of_toNat_eq (by rw [hLoBv, bv64_ofNat_toNat_lt (by omega)])
        have hS : (slBv <<< (1 : Nat)) = BitVec.ofNat 64 (sliceLen * 2) :=
          BitVec.eq_of_toNat_eq (by
            rw [bv64_shl1 _ (by rw [hSLBv]; omega), hSLBv, bv64_ofNat_toNat_lt (by omega)]; omega)
        rw [hL, hS, bv64_pack_or_shl (hi := lo) (lo := sliceLen * 2) (k := 16)
          (by omega) (by omega)]
        exact congrArg (BitVec.ofNat 64) (by omega)
      refine stepCall (fun (rgo, ()) m3 => m = m3 ∧
          (rgo = 1#64 → ∀ j < sliceLen,
            let ol := (readWords goldBs offLaneOutsG nCut).getD (lo + j) 0
            let mo := mapLaneToBvpLit nPi piToBvp laneGToBvp ol
            (ol >>> 1).toNat < nPi + 1 + nLaneG ∧ mo ≠ mulCutLinkUnmapped ∧
            mo.toNat = bvpOutNode bvpBs (10 + 2 * nVars) nCore sliceLen 0 j))
        (hLo _ m _ X ?_) ?_
      · dsimp only [vals, Arg.val]
        exact ⟨bvpBs, goldBs, witBs, Rb, Rg, Rw, lo, sliceLen, 0,
          hSL1, hSLM, Nat.zero_le 1, hLoHi, hPkG, h32, h24G,
          hPiM, hCutM, hOutG, hTgtG, hLaneG, hNV, hNN, hNMin,
          by omega, hB64, hGL, hG64, by rw [hOffP]; omega, by rw [hOffMG]; omega, hW64,
          hmB, hmG, hmW, fun rc hrc => ⟨rfl, by rw [hOffP, hOffMG] at hrc; exact hrc⟩⟩
      · rintro ⟨rgo, ⟨⟩⟩ m3 ⟨rfl, hRgo⟩; qbe_dsimp
        refine ⟨fun hRgo1 => ?_, fun _ => hQ 0#64 (fun h => by cases h)⟩
        have hGOuts := hRgo (of_decide_eq_true hRgo1)
        refine stepCall (fun (rig, ()) m4 => m = m4 ∧
            (rig = 1#64 → ∀ i < nLaneI,
              let tl := laneIToBvp.getD i mulCutLinkUnmapped
              tl ≠ mulCutLinkUnmapped →
                let (la, lb) := (readAndPairs implBs offLaneI nLaneI).getD i (0, 0)
                let ma := mapLaneToBvpLit nPi piToBvp laneIToBvp la
                let mb := mapLaneToBvpLit nPi piToBvp laneIToBvp lb
                tl.toNat < nCore ∧ (la >>> 1).toNat < nPi + 1 + i ∧
                (lb >>> 1).toNat < nPi + 1 + i ∧
                ma ≠ mulCutLinkUnmapped ∧ mb ≠ mulCutLinkUnmapped ∧
                bvpGateMatch bvpBs (10 + 2 * nVars) nCore ma mb tl = true))
          (hLg _ m _ X ?_) ?_
        · dsimp only [vals, Arg.val]
          exact ⟨bvpBs, implBs, witBs, Rb, Ri, Rw, h32, h24I,
            by rw [hIPi]; exact hPiM, hOutI, hTgtI, hLaneI, hNV, by rw [hNCBv]; omega,
            by rw [hNCBv]; omega, hB64, by omega, hI64,
            by rw [hOffP, hIPi]; omega, by rw [hOffMI]; omega, hW64, hmB, hmI, hmW,
            fun rc hrc => ⟨rfl, by rw [hOffP, hOffMI, hNCBv, hIPi] at hrc; exact hrc⟩⟩
        · rintro ⟨rig, ⟨⟩⟩ m4 ⟨rfl, hRig⟩; qbe_dsimp
          refine ⟨fun hRig1 => ?_, fun _ => hQ 0#64 (fun h => by cases h)⟩
          have hIGates := hRig (of_decide_eq_true hRig1)
          have hPkI : ((((BitVec.ofNat 64 (lo * 65536 + sliceLen) >>> (16 : Nat)) <<<
              (16 : Nat)) ||| (slBv <<< (1 : Nat))) ||| 1) =
              BitVec.ofNat 64 (lo * 65536 + sliceLen * 2 + 1) := by
            have hEv : lo * 65536 + sliceLen * 2 + 0 = 2 * (lo * 32768 + sliceLen) := by omega
            rw [hPkG, hEv]
            exact (bv64_even_or_one (n := lo * 32768 + sliceLen) (by omega)).trans
              (congrArg (BitVec.ofNat 64) (by omega))
          refine stepCall (fun (rio, ()) m5 => m = m5 ∧
              (rio = 1#64 → ∀ j < sliceLen,
                let ol := (readWords implBs offLaneOutsI nCut).getD (lo + j) 0
                let mo := mapLaneToBvpLit nPi piToBvp laneIToBvp ol
                (ol >>> 1).toNat < nPi + 1 + nLaneI ∧ mo ≠ mulCutLinkUnmapped ∧
                mo.toNat = bvpOutNode bvpBs (10 + 2 * nVars) nCore sliceLen 1 j))
            (hLo _ m _ X ?_) ?_
          · dsimp only [vals, Arg.val]
            exact ⟨bvpBs, implBs, witBs, Rb, Ri, Rw, lo, sliceLen, 1,
              hSL1, hSLM, Nat.le_refl 1, by rw [hICut]; exact hLoHi, hPkI, h32, h24I,
              by rw [hIPi]; exact hPiM, by rw [hICut]; exact hCutM, hOutI, hTgtI, hLaneI,
              hNV, hNN, hNMin, by omega, hB64, by rw [hICut]; exact hIL, hI64,
              by rw [hOffP, hIPi]; omega, by rw [hOffMI]; omega, hW64, hmB, hmI, hmW,
              fun rc hrc => ⟨rfl, by rw [hOffP, hOffMI, hIPi, hICut] at hrc; exact hrc⟩⟩
          · rintro ⟨rio, ⟨⟩⟩ m5 ⟨rfl, hRio⟩; qbe_dsimp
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

end

end LeanQbe.T.Examples.Cec.MulCutNative
