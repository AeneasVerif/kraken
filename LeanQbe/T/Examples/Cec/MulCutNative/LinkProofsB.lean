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

/-! ## 2. Compact Arithmetic, Stride-5 & Postcondition Helpers (Private) -/

private theorem q_sel_bool {Q : Post [i64]} {m : Mem 64} {b1 b2 : Bool} (heq : b1 = b2)
    (hQ : Q (BitVec.ofNat 64 (if b1 then 1 else 0), ()) m) :
    Q (if b2 then 1#64 else 0#64, ()) m := by subst heq; cases b1 <;> exact hQ
private theorem lt_u64_of_mul4 {n len : Nat} (h1 : 4 * n ≤ len) (h2 : len ≤ 2 ^ 64) :
    n < 2 ^ 64 := by omega
private theorem mc_lt_u64 {a : Nat} (h : a < mulCutMaxCount) : a < 2 ^ 64 := by
  have : mulCutMaxCount = 268435456 := rfl; omega
private theorem mc_succ_lt_u64 {a : Nat} (h : a < mulCutMaxCount) : a + 1 < 2 ^ 64 := by
  have : mulCutMaxCount = 268435456 := rfl; omega
private theorem mc_le_lt_u64 {a b : Nat} (hab : a ≤ b) (hb : b < mulCutMaxCount) :
    a < 2 ^ 64 ∧ a + 1 < 2 ^ 64 := by
  have : mulCutMaxCount = 268435456 := rfl; omega
private theorem mc_mul2_lt_u64 {a : Nat} (h : a < mulCutMaxCount) : 2 * a < 2 ^ 64 := by
  have : mulCutMaxCount = 268435456 := rfl; omega
private theorem rd_step_of_mul4 {k m len : Nat} (hkm : k < m) (hm : 4 * m ≤ len) :
    4 * k + 4 ≤ len := by omega
private theorem rd_pair_of_mul4 {off k lim len : Nat} (hk : k < lim)
    (h : 4 * (off + 2 * lim) ≤ len) : 4 * (off + 2 * k) + 8 ≤ len := by omega
private theorem rd_quint_of_mul4 {off x lim len : Nat} (hx : x < lim)
    (h : 4 * (off + 5 * lim) ≤ len) : 4 * (off + 5 * x) + 20 ≤ len := by omega
private theorem rd_node_off_of_mul4 {off x c lim len : Nat} (hx : x < lim) (hc : c < 5)
    (h : 4 * (off + 5 * lim) ≤ len) : 4 * (off + 5 * x + c) + 4 ≤ len := by omega
private theorem rem_dec {n k : Nat} (hk : k < n) : n - (k + 1) < n - k :=
  Nat.sub_lt_sub_left hk (Nat.lt_succ_self k)
private theorem bv64_add_eq {a b : BitVec 64} {na nb : Nat} (ha : a.toNat = na)
    (hb : b.toNat = nb) (hlt : na + nb < 2 ^ 64) : (a + b).toNat = na + nb := by
  rw [bv64_add_toNat _ _ (by rw [ha, hb]; exact hlt), ha, hb]
private theorem bv64_shl1_eq {a : BitVec 64} {na : Nat} (ha : a.toNat = na)
    (hlt : 2 * na < 2 ^ 64) : (a <<< (1 : Nat)).toNat = 2 * na := by
  rw [bv64_shl1 _ (by rw [ha]; exact hlt), ha]
private theorem bv64_sub_eq {a b : BitVec 64} {na nb : Nat} (ha : a.toNat = na)
    (hb : b.toNat = nb) (hle : nb ≤ na) : (a - b).toNat = na - nb := by
  rw [bv64_sub_toNat (by rw [ha, hb]; exact hle), ha, hb]
private theorem bv64_sub_lit1 {a : BitVec 64} {na : Nat} (ha : a.toNat = na) (h1 : 1 ≤ na) :
    (a - 1).toNat = na - 1 := by rw [bv64_sub_c1 _ (ha ▸ h1), ha]
private theorem bv64_add_lit1 {a : BitVec 64} {na : Nat} (ha : a.toNat = na) (h : na + 1 < 2 ^ 64) :
    (a + 1).toNat = na + 1 := by rw [bv64_add1 _ (ha ▸ h), ha]
private theorem bv64_node5 {off x : BitVec 64} {no nx : Nat} (ho : off.toNat = no)
    (hx : x.toNat = nx) (h5 : no + 5 * nx < 2 ^ 64) :
    (off + ((x <<< (2 : Nat)) + x)).toNat = no + 5 * nx := by
  have hm := bv64_mul5_toNat (x := x)
    (by rw [hx]; exact Nat.lt_of_le_of_lt (Nat.le_add_left _ _) h5)
  rw [hx] at hm; exact bv64_add_eq ho hm h5
private theorem bv64_node5_c {off x : BitVec 64} {no nx c : Nat} (ho : off.toNat = no)
    (hx : x.toNat = nx) (hc : no + 5 * nx + c < 2 ^ 64) :
    (off + ((x <<< (2 : Nat)) + x) + BitVec.ofNat 64 c).toNat = no + 5 * nx + c := by
  have h0 := bv64_node5 ho hx (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hc)
  rw [bv64_add_c _ c (h0 ▸ hc), h0]
private theorem bv64_node5_add5 {off x : BitVec 64} {no nx : Nat} (ho : off.toNat = no)
    (hx : x.toNat = nx) (h : no + 5 * (nx + 1) < 2 ^ 64) :
    (off + ((x <<< (2 : Nat)) + x) + 5).toNat = no + 5 * (nx + 1) := by
  have heq : no + 5 * nx + 5 = no + 5 * (nx + 1) := by omega
  have h0 := bv64_node5 ho hx (Nat.lt_of_le_of_lt (by omega) h)
  rw [bv64_add5 _ (by rw [h0, heq]; exact h), h0, heq]
private theorem bv64_nodesOff_eq (w : UInt32) (hw : w.toNat < mulCutMaxCount) :
    ((10 : BitVec 64) + (BitVec.ofNat 64 w.toNat <<< (1 : Nat))).toNat = 10 + 2 * w.toNat := by
  have hMC : mulCutMaxCount = 268435456 := rfl
  have h2 := bv64_shl1_eq (bv64_u32_toNat w) (by omega)
  exact bv64_add_eq (by decide) h2 (by omega)
private theorem bv64_offLane_eq (wTgt wOut : UInt32) (hT : wTgt.toNat < mulCutMaxCount)
    (hO : wOut.toNat < mulCutMaxCount) :
    ((6 : BitVec 64) + (BitVec.ofNat 64 wTgt.toNat <<< (1 : Nat)) +
      BitVec.ofNat 64 wOut.toNat).toNat = 6 + 2 * wTgt.toNat + wOut.toNat := by
  have hMC : mulCutMaxCount = 268435456 := rfl
  have ht2 := bv64_shl1_eq (bv64_u32_toNat wTgt) (by omega)
  have h0 := bv64_add_eq (a := (6 : BitVec 64)) (na := 6) rfl ht2 (by omega)
  exact bv64_add_eq h0 (bv64_u32_toNat wOut) (by omega)
private theorem bv64_offLaneOuts_eq (wTgt wOut wLane : UInt32) (hT : wTgt.toNat < mulCutMaxCount)
    (hO : wOut.toNat < mulCutMaxCount) (hL : wLane.toNat < mulCutMaxCount) :
    ((6 : BitVec 64) + (BitVec.ofNat 64 wTgt.toNat <<< (1 : Nat)) +
      BitVec.ofNat 64 wOut.toNat + (BitVec.ofNat 64 wLane.toNat <<< (1 : Nat))).toNat =
      6 + 2 * wTgt.toNat + wOut.toNat + 2 * wLane.toNat := by
  have hMC : mulCutMaxCount = 268435456 := rfl
  have h1 := bv64_offLane_eq wTgt wOut hT hO
  have hl2 := bv64_shl1_eq (bv64_u32_toNat wLane) (by omega)
  exact bv64_add_eq h1 hl2 (by omega)
private theorem bv64_tail_core_eq {slBv : BitVec 64} {sl : Nat} (wN : UInt32)
    (hSl : slBv.toNat = sl) (hSl1 : 1 ≤ sl) (hSlM : sl ≤ mulCutLinkMaxSliceLen)
    (hMin : 2 + (2 * (sl - 1) + 2) ≤ wN.toNat) :
    (slBv - 1).toNat = sl - 1 ∧
    (((slBv - 1) <<< (1 : Nat)) + 2).toNat = 2 * (sl - 1) + 2 ∧
    (BitVec.ofNat 64 wN.toNat - (((slBv - 1) <<< (1 : Nat)) + 2)).toNat =
      wN.toNat - (2 * (sl - 1) + 2) := by
  have hSM : mulCutLinkMaxSliceLen = 128 := rfl
  have hSm1 := bv64_sub_lit1 hSl hSl1
  have h2 := bv64_shl1_eq hSm1 (by omega)
  have hT : (((slBv - 1) <<< (1 : Nat)) + 2).toNat = 2 * (sl - 1) + 2 := by
    rw [bv64_add2 _ (by rw [h2]; omega), h2]
  exact ⟨hSm1, hT, bv64_sub_eq (bv64_u32_toNat wN) hT (by omega)⟩
private theorem u32_word_beq_bv64 (w : UInt32) {b : BitVec 64} (hb : b.toNat < 2 ^ 32) :
    (w == UInt32.ofNat b.toNat) = decide (BitVec.ofNat 64 w.toNat = b) := by
  have h := u32_beq_eq_bv64_decide (a := BitVec.ofNat 64 w.toNat) (b := b)
    (by rw [bv64_u32_toNat]; exact w.toNat_lt) hb
  rwa [bv64_u32_toNat, u32_ofNat_eq_self] at h
private theorem pack3_arith {lo sl side : Nat} (hlo : lo < mulCutMaxCount)
    (hsl : sl ≤ mulCutLinkMaxSliceLen) (hs : side ≤ 1) :
    lo * 65536 + sl * 2 + side < 2 ^ 64 ∧ (lo * 65536 + sl * 2 + side) % 2 = side ∧
    ((lo * 65536 + sl * 2 + side) / 2) % 32768 = sl ∧
    (lo * 65536 + sl * 2 + side) / 65536 = lo := by
  have : mulCutMaxCount = 268435456 := rfl; have : mulCutLinkMaxSliceLen = 128 := rfl
  exact ⟨by omega, by omega, by omega, by omega⟩
private theorem pack2_arith {lo sl : Nat} (hlo : lo < mulCutMaxCount)
    (hsl : sl ≤ mulCutLinkMaxSliceLen) :
    lo * 65536 + sl < 2 ^ 64 ∧ (lo * 65536 + sl) / 65536 = lo ∧ (lo * 65536 + sl) % 65536 = sl ∧
    sl * 2 < 2 ^ 16 ∧ lo * 65536 + sl * 2 < 2 ^ 64 ∧ 2 * (lo * 32768 + sl) + 1 < 2 ^ 64 := by
  have : mulCutMaxCount = 268435456 := rfl; have : mulCutLinkMaxSliceLen = 128 := rfl
  exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
private theorem bvp_chain_b_eq {w : UInt32} {nidBv : BitVec 64} {j nid base0 : Nat}
    (hj : j < 2 ^ 64) (hNid : nidBv.toNat = nid) (hNid1 : 1 ≤ nid)
    (hEq : BitVec.ofNat 64 w.toNat = if BitVec.ofNat 64 j = 1 then BitVec.ofNat 64 base0
      else nidBv - 1) (hb0 : base0 < 2 ^ 64) :
    w.toNat = if j = 1 then base0 else nid - 1 := by
  have hjN := bv64_ofNat_toNat_lt hj
  have ht := congrArg BitVec.toNat hEq; rw [bv64_u32_toNat] at ht
  by_cases hjEq : j = 1
  · subst hjEq; have hEq1 : (BitVec.ofNat 64 1 = (1 : BitVec 64)) := rfl
    rw [ite_eq_left hEq1, bv64_ofNat_toNat_lt hb0] at ht; rw [ite_eq_left rfl]; exact ht
  · have hNe1 : BitVec.ofNat 64 j ≠ 1 := fun h =>
      hjEq (by have := congrArg BitVec.toNat h; rwa [hjN] at this)
    rw [ite_eq_right hNe1, bv64_sub_lit1 hNid hNid1] at ht; rw [ite_eq_right hjEq]; exact ht

private def BvpCoreBody (bs : List UInt8) (nodesOff nVars nCore : Nat) : Prop :=
  ∀ p, 1 ≤ p → 2 * p + 1 < nCore →
    let o := nodesOff + 5 * (2 * p); let o1 := nodesOff + 5 * (2 * p + 1)
    let op := (word32At bs o).toNat; let a := (word32At bs (o + 2)).toNat
    let b := (word32At bs (o + 3)).toNat
    (word32At bs (o + 1)).toNat = 1 ∧ (word32At bs (o + 4)).toNat = 0 ∧
    ((op = BVProgInit.opVar ∧ a < nVars ∧ b = 0) ∨
     (op = BVProgInit.opAnd ∧ a < 2 * p ∧ b < 2 * p)) ∧
    (word32At bs o1).toNat = BVProgInit.opNot ∧ (word32At bs (o1 + 1)).toNat = 1 ∧
    (word32At bs (o1 + 2)).toNat = 2 * p ∧ (word32At bs (o1 + 3)).toNat = 0 ∧
    (word32At bs (o1 + 4)).toNat = 0
private def BvpChainsBody (bs : List UInt8) (nodesOff nCore sliceLen : Nat) : Prop :=
  let baseB := nCore + (sliceLen - 1)
  let lhs0 := (word32At bs (nodesOff + 5 * nCore + 3)).toNat
  let rhs0 := (word32At bs (nodesOff + 5 * baseB + 3)).toNat
  lhs0 < nCore ∧ rhs0 < nCore ∧
  ∀ j, 1 ≤ j → j < sliceLen →
    let nidA := nCore + (j - 1); let nidB := baseB + (j - 1)
    (word32At bs (nodesOff + 5 * nidA)).toNat = BVProgInit.opAppend ∧
    (word32At bs (nodesOff + 5 * nidA + 1)).toNat = j + 1 ∧
    (word32At bs (nodesOff + 5 * nidA + 2)).toNat < nCore ∧
    (word32At bs (nodesOff + 5 * nidA + 3)).toNat = (if j = 1 then lhs0 else nidA - 1) ∧
    (word32At bs (nodesOff + 5 * nidA + 4)).toNat = 0 ∧
    (word32At bs (nodesOff + 5 * nidB)).toNat = BVProgInit.opAppend ∧
    (word32At bs (nodesOff + 5 * nidB + 1)).toNat = j + 1 ∧
    (word32At bs (nodesOff + 5 * nidB + 2)).toNat < nCore ∧
    (word32At bs (nodesOff + 5 * nidB + 3)).toNat = (if j = 1 then rhs0 else nidB - 1) ∧
    (word32At bs (nodesOff + 5 * nidB + 4)).toNat = 0
private def BvpTailBody (bs : List UInt8) (nodesOff nNodes nCore sliceLen : Nat) : Prop :=
  let e := nodesOff + 5 * (nNodes - 2); let r := nodesOff + 5 * (nNodes - 1)
  (if sliceLen = 1 then
    (word32At bs e).toNat = BVProgInit.opEq ∧ (word32At bs (e + 1)).toNat = 1 ∧
    (word32At bs (e + 2)).toNat < nCore ∧ (word32At bs (e + 3)).toNat < nCore ∧
    (word32At bs (e + 4)).toNat = 0
  else
    let baseB := nCore + (sliceLen - 1)
    let lhs0 := (word32At bs (nodesOff + 5 * nCore + 3)).toNat
    let rhs0 := (word32At bs (nodesOff + 5 * baseB + 3)).toNat
    lhs0 < nCore ∧ rhs0 < nCore ∧
    (∀ j, 1 ≤ j → j < sliceLen →
      let nidA := nCore + (j - 1); let nidB := baseB + (j - 1)
      (word32At bs (nodesOff + 5 * nidA)).toNat = BVProgInit.opAppend ∧
      (word32At bs (nodesOff + 5 * nidA + 1)).toNat = j + 1 ∧
      (word32At bs (nodesOff + 5 * nidA + 2)).toNat < nCore ∧
      (word32At bs (nodesOff + 5 * nidA + 3)).toNat = (if j = 1 then lhs0 else nidA - 1) ∧
      (word32At bs (nodesOff + 5 * nidA + 4)).toNat = 0 ∧
      (word32At bs (nodesOff + 5 * nidB)).toNat = BVProgInit.opAppend ∧
      (word32At bs (nodesOff + 5 * nidB + 1)).toNat = j + 1 ∧
      (word32At bs (nodesOff + 5 * nidB + 2)).toNat < nCore ∧
      (word32At bs (nodesOff + 5 * nidB + 3)).toNat = (if j = 1 then rhs0 else nidB - 1) ∧
      (word32At bs (nodesOff + 5 * nidB + 4)).toNat = 0) ∧
    (word32At bs e).toNat = BVProgInit.opEq ∧ (word32At bs (e + 1)).toNat = 1 ∧
    (word32At bs (e + 2)).toNat = nCore + sliceLen - 2 ∧
    (word32At bs (e + 3)).toNat = baseB + sliceLen - 2 ∧ (word32At bs (e + 4)).toNat = 0) ∧
  (word32At bs r).toNat = BVProgInit.opBNot ∧ (word32At bs (r + 1)).toNat = 1 ∧
  (word32At bs (r + 2)).toNat = nNodes - 2 ∧ (word32At bs (r + 3)).toNat = 0 ∧
  (word32At bs (r + 4)).toNat = 0
private def LaneGatesBody (bvpBs cutBs witBs : List UInt8) (offP offL nCore : Nat) : Prop :=
  let nPi := (word32At cutBs 0).toNat; let nLane := (word32At cutBs 4).toNat
  let offLane := 6 + 2 * (word32At cutBs 3).toNat + (word32At cutBs 2).toNat
  let nodesOff := 10 + 2 * (word32At bvpBs 2).toNat
  let piToBvp := readWords witBs offP nPi; let laneMap := readWords witBs offL nLane
  ∀ i < nLane,
    let tl := laneMap.getD i mulCutLinkUnmapped
    tl ≠ mulCutLinkUnmapped →
      let (la, lb) := (readAndPairs cutBs offLane nLane).getD i (0, 0)
      let ma := mapLaneToBvpLit nPi piToBvp laneMap la
      let mb := mapLaneToBvpLit nPi piToBvp laneMap lb
      tl.toNat < nCore ∧ (la >>> 1).toNat < nPi + 1 + i ∧ (lb >>> 1).toNat < nPi + 1 + i ∧
      ma ≠ mulCutLinkUnmapped ∧ mb ≠ mulCutLinkUnmapped ∧
      bvpGateMatch bvpBs nodesOff nCore ma mb tl = true
private def LaneOutsBody (bvpBs cutBs witBs : List UInt8)
    (offP offL lo sliceLen side : Nat) : Prop :=
  let nPi := (word32At cutBs 0).toNat; let nCut := (word32At cutBs 1).toNat
  let nLane := (word32At cutBs 4).toNat
  let offLaneOuts := 6 + 2 * (word32At cutBs 3).toNat + (word32At cutBs 2).toNat + 2 * nLane
  let nodesOff := 10 + 2 * (word32At bvpBs 2).toNat
  let nCore := (word32At bvpBs 3).toNat - (2 * (sliceLen - 1) + 2)
  let piToBvp := readWords witBs offP nPi; let laneMap := readWords witBs offL nLane
  ∀ j < sliceLen,
    let ol := (readWords cutBs offLaneOuts nCut).getD (lo + j) 0
    let mo := mapLaneToBvpLit nPi piToBvp laneMap ol
    (ol >>> 1).toNat < nPi + 1 + nLane ∧ mo ≠ mulCutLinkUnmapped ∧
    mo.toNat = bvpOutNode bvpBs nodesOff nCore sliceLen side j

/-! ## 3. WP Proofs for Part B (`BVP1` Well-Formedness: 5 Functions) -/

theorem mulCutLinkCheckBvpVars_wp (Γ : Env)
    (hRead : ∀ xs m Q X, readU32Spec xs m Q X → Γ "mul_cut_read_u32" [i64, i64] [i64] xs m Q X) :
    ∀ xs m Q X, checkBvpVarsSpec xs m Q X →
      Func.wp Γ mulCutLinkCheckBvpVarsFn.body xs m Q X := by
  rintro ⟨bvpBuf, nVars, ⟨⟩⟩ m Q X ⟨bs, R, hNV, hLen, hL64, hm, hQ⟩
  have hRd := rd32Bound_mulCut hRead hm hL64
  have hLim64 := lt_u64_of_mul4 hLen hL64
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
  have hB := mc_le_lt_u64 hkLe hNV; have hkN := bv64_ofNat_toNat_lt hB.1
  refine ⟨fun hDone => ?_, fun hCont => ?_⟩
  · have hGe := bv64_ule_true_iff.mp hDone; rw [hkN] at hGe
    exact hQ 1#64 fun _ j hj => hPrev j (Nat.lt_of_lt_of_le hj hGe)
  · have hkLt := bv64_ule_false_iff.mp hCont; rw [hkN] at hkLt
    have h2k : 8 + 2 * k < 2 ^ 64 := Nat.lt_of_le_of_lt
      (Nat.add_le_add_left (Nat.mul_le_mul_left 2 (Nat.le_of_lt hkLt)) 8) hLim64
    have hi0 : ((8 : BitVec 64) + (BitVec.ofNat 64 k <<< (1 : Nat))).toNat = 8 + 2 * k :=
      bv64_add_eq (a := (8 : BitVec 64)) (by decide)
        (bv64_shl1_eq hkN (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) h2k)) h2k
    refine hRd.pair hL64 hi0 (rd_pair_of_mul4 hkLt hLen) ?_; qbe_dsimp
    refine ⟨fun hOk => ?_, fun _ => hQ 0#64 (fun h => by cases h)⟩
    qbe_bool_hyp hOk
    exact hlt (nVars.toNat - (k + 1)) _ m (rem_dec hkLt)
      ⟨rfl, k + 1, hkLt, rfl, bv64_ofNat_add_lit k 1 hB.2,
        extend_lt_succ hPrev ⟨u32_toNat_eq_of_bv64_eq hB.1 hOk.1,
          u32_toNat_eq_of_bv64_eq (by decide) hOk.2⟩⟩

private theorem core_step_arith {p nCore : Nat} (hp1 : 1 ≤ p) (hEv : nCore % 2 = 0)
    (hLt : 2 * p < nCore) (hNC : nCore < mulCutMaxCount) :
    2 * p + 1 < nCore ∧ 2 * (p + 1) ≤ nCore ∧ nCore - 2 * (p + 1) < nCore - 2 * p ∧
    2 * p + 2 = 2 * (p + 1) ∧ 1 ≤ p + 1 ∧ 2 * p < 2 ^ 64 ∧ 2 * p + 2 < 2 ^ 64 := by
  have : mulCutMaxCount = 268435456 := rfl
  have h2 : 2 * (p + 1) ≤ nCore := by omega
  exact ⟨by omega, h2, Nat.sub_lt_sub_left (by omega) (by omega), by omega, Nat.le_succ_of_le hp1,
    by omega, by omega⟩

theorem mulCutLinkCheckBvpCore_wp (Γ : Env)
    (hRead : ∀ xs m Q X, readU32Spec xs m Q X → Γ "mul_cut_read_u32" [i64, i64] [i64] xs m Q X) :
    ∀ xs m Q X, checkBvpCoreSpec xs m Q X →
      Func.wp Γ mulCutLinkCheckBvpCoreFn.body xs m Q X := by
  rintro ⟨bvpBuf, nodesOff, nVars, nCore, ⟨⟩⟩ m Q X
    ⟨bs, R, hNV, hNC, hNC2, hNCEv, hLen, hL64, hm, hQ⟩
  have hRd := rd32Bound_mulCut hRead hm hL64
  have hLim64 := lt_u64_of_mul4 hLen hL64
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
        ⟨rfl, 1, Nat.le_refl 1, hNC2, rfl, rfl, fun _ h1 h2 => absurd h2 (Nat.not_lt_of_ge h1)⟩)
  rintro J rem ⟨idV, ⟨⟩⟩ mL hlt ⟨rfl, p, hp1, hpLe, hrem, rfl, hPrev⟩
  subst hrem; qbe_dsimp
  have h2p64 : 2 * p < 2 ^ 64 := (mc_le_lt_u64 hpLe hNC).1
  have hidN := bv64_ofNat_toNat_lt h2p64
  refine ⟨fun hDone => ?_, fun hCont => ?_⟩
  · have hGe := bv64_ule_true_iff.mp hDone; rw [hidN] at hGe
    exact hQ 1#64 fun _ q hq1 hqLt =>
      hPrev q hq1 (Nat.lt_of_mul_lt_mul_left (a := 2)
        (Nat.lt_of_lt_of_le (Nat.lt_of_succ_lt hqLt) hGe))
  · have hpLt := bv64_ule_false_iff.mp hCont; rw [hidN] at hpLt
    have ⟨hpLt2, hp1Le, hDec, h2eq, hp1Ge, _, h2p264⟩ := core_step_arith hp1 hNCEv hpLt hNC
    have hLim1 : nodesOff.toNat + 5 * (2 * p + 1) < 2 ^ 64 := Nat.lt_of_le_of_lt
      (Nat.add_le_add_left (Nat.mul_le_mul_left 5 (Nat.le_of_lt hpLt2)) _) hLim64
    have hP0 := bv64_node5 (off := nodesOff) rfl hidN
      (Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_left 5 (Nat.le_succ _)) _) hLim1)
    refine hRd.quint hL64 hP0 (rd_quint_of_mul4 hpLt hLen) ?_; qbe_dsimp
    refine ⟨fun hEvOk => ?_, fun _ => hQ 0#64 (fun h => by cases h)⟩
    qbe_bool_hyp hEvOk; rw [hidN] at hEvOk
    rcases hEvOk with ⟨⟨hBw, hC⟩, hOpC⟩
    have hOpCase :
        ((word32At bs (nodesOff.toNat + 5 * (2 * p))).toNat = BVProgInit.opVar ∧
          (word32At bs (nodesOff.toNat + 5 * (2 * p) + 2)).toNat < nVars.toNat ∧
          (word32At bs (nodesOff.toNat + 5 * (2 * p) + 3)).toNat = 0) ∨
        ((word32At bs (nodesOff.toNat + 5 * (2 * p))).toNat = BVProgInit.opAnd ∧
          (word32At bs (nodesOff.toNat + 5 * (2 * p) + 2)).toNat < 2 * p ∧
          (word32At bs (nodesOff.toNat + 5 * (2 * p) + 3)).toNat < 2 * p) :=
      hOpC.elim
        (fun ⟨⟨hO, hA⟩, hB0⟩ => Or.inl ⟨u32_toNat_eq_of_bv64_eq (by decide) hO, hA,
          u32_toNat_eq_of_bv64_eq (by decide) hB0⟩)
        (fun ⟨⟨hO, hA⟩, hB0⟩ => Or.inr ⟨u32_toNat_eq_of_bv64_eq (by decide) hO, hA, hB0⟩)
    have hQ0 := bv64_node5_add5 (off := nodesOff) rfl hidN hLim1
    refine hRd.quint hL64 hQ0 (rd_quint_of_mul4 hpLt2 hLen) ?_; qbe_dsimp
    refine ⟨fun hOdOk => ?_, fun _ => hQ 0#64 (fun h => by cases h)⟩
    qbe_bool_hyp hOdOk; rcases hOdOk with ⟨⟨⟨hN0, hN1⟩, ⟨hN2, hN3⟩⟩, hN4⟩
    have hNext : BitVec.ofNat 64 (2 * p) + 2 = BitVec.ofNat 64 (2 * (p + 1)) :=
      (bv64_ofNat_add_lit (2 * p) 2 h2p264).trans (congrArg (BitVec.ofNat 64) h2eq)
    exact hlt (nCore.toNat - 2 * (p + 1)) _ m hDec
      ⟨rfl, p + 1, hp1Ge, hp1Le, rfl, hNext, extend_range_from1 hPrev
        ⟨u32_toNat_eq_of_bv64_eq (by decide) hBw, u32_toNat_eq_of_bv64_eq (by decide) hC, hOpCase,
         u32_toNat_eq_of_bv64_eq (by decide) hN0, u32_toNat_eq_of_bv64_eq (by decide) hN1,
         u32_toNat_eq_of_bv64_eq h2p64 hN2, u32_toNat_eq_of_bv64_eq (by decide) hN3,
         u32_toNat_eq_of_bv64_eq (by decide) hN4⟩⟩

private theorem chains_init_arith {no nc sl len : Nat} (hSL2 : 2 ≤ sl)
    (_hSLM : sl ≤ mulCutLinkMaxSliceLen) (_hNC : nc < mulCutMaxCount)
    (hLen : 4 * (no + 5 * (nc + 2 * (sl - 1))) ≤ len) (hL64 : len ≤ 2 ^ 64) :
    1 ≤ sl ∧ nc + (sl - 1) < 2 ^ 64 ∧ nc < nc + 2 * (sl - 1) ∧
    nc + (sl - 1) < nc + 2 * (sl - 1) ∧ no + 5 * nc + 3 < 2 ^ 64 ∧
    no + 5 * (nc + (sl - 1)) + 3 < 2 ^ 64 := by
  have hPos : 0 < sl - 1 := Nat.sub_pos_of_lt hSL2
  have hLim : no + 5 * (nc + 2 * (sl - 1)) < 2 ^ 64 := lt_u64_of_mul4 hLen hL64
  have hALt : nc < nc + 2 * (sl - 1) := Nat.lt_add_of_pos_right (Nat.mul_pos (by decide) hPos)
  have hBLt : nc + (sl - 1) < nc + 2 * (sl - 1) := by
    rw [Nat.two_mul, ← Nat.add_assoc]; exact Nat.lt_add_of_pos_right hPos
  exact ⟨Nat.le_of_succ_le hSL2, by omega, hALt, hBLt, by omega, by omega⟩

theorem mulCutLinkCheckBvpChains_wp (Γ : Env)
    (hRead : ∀ xs m Q X, readU32Spec xs m Q X → Γ "mul_cut_read_u32" [i64, i64] [i64] xs m Q X) :
    ∀ xs m Q X, checkBvpChainsSpec xs m Q X →
      Func.wp Γ mulCutLinkCheckBvpChainsFn.body xs m Q X := by
  rintro ⟨bvpBuf, nodesOff, nCore, sliceLen, ⟨⟩⟩ m Q X
    ⟨bs, R, hSL2, hSLM, hNC, hLen, hL64, hm, hQ⟩
  have hRd := rd32Bound_mulCut hRead hm hL64
  have ⟨hSL1, hBaseB64, hALt, hBLt, hA364, hB364⟩ := chains_init_arith hSL2 hSLM hNC hLen hL64
  dsimp only [Func.wp, mulCutLinkCheckBvpChainsFn]; qbe_dsimp
  have hSm1 := bv64_sub_lit1 (a := sliceLen) rfl hSL1
  have hBaseB := bv64_add_eq (a := nCore) rfl hSm1 hBaseB64
  have hA0b3 := bv64_node5_c (off := nodesOff) (x := nCore) (c := 3) rfl rfl hA364
  have hB0b3 := bv64_node5_c (off := nodesOff) (x := nCore + (sliceLen - 1)) (c := 3)
    rfl hBaseB hB364
  refine hRd.step (idx := .var _) hA0b3 (rd_node_off_of_mul4 hALt (by decide) hLen) <|
    hRd.step (idx := .var _) hB0b3 (rd_node_off_of_mul4 hBLt (by decide) hLen) ?_
  qbe_dsimp
  let lhs0 := (word32At bs (nodesOff.toNat + 5 * nCore.toNat + 3)).toNat
  let rhs0 := (word32At bs (nodesOff.toNat + 5 * (nCore.toNat + (sliceLen.toNat - 1)) + 3)).toNat
  refine ⟨fun hLROk => ?_, fun _ => hQ 0#64 (fun h => by cases h)⟩
  qbe_bool_hyp hLROk; rcases hLROk with ⟨hLhs0, hRhs0⟩
  have hNid1Ge : 1 ≤ nCore.toNat := Nat.pos_of_ne_zero (fun h0 => by rw [h0] at hLhs0; cases hLhs0)
  have hSLMC : sliceLen.toNat < mulCutMaxCount :=
    Nat.lt_of_le_of_lt hSLM (by decide : mulCutLinkMaxSliceLen < mulCutMaxCount)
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
        ⟨rfl, 1, Nat.le_refl 1, hSL1, rfl, rfl, fun _ h1 h2 => absurd h2 (Nat.not_lt_of_ge h1)⟩)
  rintro J rem ⟨jV, ⟨⟩⟩ mL hlt ⟨rfl, j, hj1, hjLe, hrem, rfl, hPrev⟩
  subst hrem; qbe_dsimp
  have hB := mc_le_lt_u64 hjLe hSLMC; have hjN := bv64_ofNat_toNat_lt hB.1
  refine ⟨fun hDone => ?_, fun hCont => ?_⟩
  · have hGe := bv64_ule_true_iff.mp hDone; rw [hjN] at hGe
    exact hQ 1#64 fun _ =>
      ⟨hLhs0, hRhs0, fun k hk1 hkLt => hPrev k hk1 (Nat.lt_of_lt_of_le hkLt hGe)⟩
  · have hjLt := bv64_ule_false_iff.mp hCont; rw [hjN] at hjLt
    have hJm1 := bv64_sub_lit1 hjN hj1
    let nidA := nCore.toNat + (j - 1)
    let nidB := nCore.toNat + (sliceLen.toNat - 1) + (j - 1)
    have hLim64 := lt_u64_of_mul4 hLen hL64
    have hNidALt : nidA < nCore.toNat + 2 * (sliceLen.toNat - 1) := by
      have : j - 1 < sliceLen.toNat - 1 := Nat.sub_lt_sub_right hj1 hjLt
      exact Nat.add_lt_add_left (Nat.lt_of_lt_of_le this (Nat.le_mul_of_pos_left _ (by decide))) _
    have hNidBLt : nidB < nCore.toNat + 2 * (sliceLen.toNat - 1) := by
      have : j - 1 < sliceLen.toNat - 1 := Nat.sub_lt_sub_right hj1 hjLt
      rw [Nat.two_mul, ← Nat.add_assoc]; exact Nat.add_lt_add_left this _
    have hPa64 : nodesOff.toNat + 5 * nidA < 2 ^ 64 := Nat.lt_of_le_of_lt
      (Nat.add_le_add_left (Nat.mul_le_mul_left 5 (Nat.le_of_lt hNidALt)) _) hLim64
    have hPb64 : nodesOff.toNat + 5 * nidB < 2 ^ 64 := Nat.lt_of_le_of_lt
      (Nat.add_le_add_left (Nat.mul_le_mul_left 5 (Nat.le_of_lt hNidBLt)) _) hLim64
    have hNidA := bv64_add_eq (a := nCore) rfl hJm1
      (Nat.lt_of_le_of_lt
        (Nat.le_trans (Nat.le_mul_of_pos_left _ (by decide)) (Nat.le_add_left _ _)) hPa64)
    have hNidB := bv64_add_eq hBaseB hJm1
      (Nat.lt_of_le_of_lt
        (Nat.le_trans (Nat.le_mul_of_pos_left _ (by decide)) (Nat.le_add_left _ _)) hPb64)
    have hPa := bv64_node5 (off := nodesOff) rfl hNidA hPa64
    refine hRd.quint hL64 hPa (rd_quint_of_mul4 hNidALt hLen) ?_; qbe_dsimp
    refine ⟨fun hOkA => ?_, fun _ => hQ 0#64 (fun h => by cases h)⟩
    qbe_bool_hyp hOkA; rcases hOkA with ⟨⟨⟨hOpA, hWA⟩, ⟨hAA, hBA⟩⟩, hCA⟩
    have hJp1 := bv64_add_lit1 hjN hB.2
    have hWA' : (word32At bs (nodesOff.toNat + 5 * nidA + 1)).toNat = j + 1 := by
      have ht := congrArg BitVec.toNat (of_decide_eq_true hWA); rwa [bv64_u32_toNat, hJp1] at ht
    have hBA' := bvp_chain_b_eq hB.1 hNidA (Nat.le_trans hNid1Ge (Nat.le_add_right _ _)) hBA
      (Nat.lt_trans (word32At bs _).toNat_lt (by decide))
    let nidBBv := nCore + (sliceLen - 1) + (BitVec.ofNat 64 j - 1)
    have hPb := bv64_node5 (off := nodesOff) (x := nidBBv) rfl hNidB hPb64
    refine hRd.quint hL64 hPb (rd_quint_of_mul4 hNidBLt hLen) ?_; qbe_dsimp
    refine ⟨fun hOkB => ?_, fun _ => hQ 0#64 (fun h => by cases h)⟩
    qbe_bool_hyp hOkB; rcases hOkB with ⟨⟨⟨hOpB, hWB⟩, ⟨hAB, hBB⟩⟩, hCB⟩
    have hWB' : (word32At bs (nodesOff.toNat + 5 * nidB + 1)).toNat = j + 1 := by
      have ht := congrArg BitVec.toNat hWB; rwa [bv64_u32_toNat, hJp1] at ht
    have hBB' := bvp_chain_b_eq hB.1 hNidB
      (Nat.le_trans hNid1Ge (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))) hBB
      (Nat.lt_trans (word32At bs _).toNat_lt (by decide))
    exact hlt (sliceLen.toNat - (j + 1)) _ m (rem_dec hjLt)
      ⟨rfl, j + 1, Nat.le_succ_of_le hj1, hjLt, rfl, bv64_ofNat_add_lit j 1 hB.2,
        extend_range_from1 hPrev
          ⟨u32_toNat_eq_of_bv64_eq (by decide) hOpA, hWA', hAA, hBA',
           u32_toNat_eq_of_bv64_eq (by decide) hCA, u32_toNat_eq_of_bv64_eq (by decide) hOpB,
           hWB', hAB, hBB', u32_toNat_eq_of_bv64_eq (by decide) hCB⟩⟩

private theorem tail_arith {no nn nc sl len : Nat} (hSL1 : 1 ≤ sl)
    (hSLM : sl ≤ mulCutLinkMaxSliceLen)
    (hNN : nn < mulCutMaxCount) (hNMin : 2 + (2 * (sl - 1) + 2) ≤ nn)
    (hNC : nc = nn - (2 * (sl - 1) + 2)) (hLen : 4 * (no + 5 * nn) ≤ len) (hL64 : len ≤ 2 ^ 64) :
    2 ≤ nn ∧ nn - 2 < nn ∧ nn - 1 < nn ∧ no + 5 * (nn - 2) < 2 ^ 64 ∧
    no + 5 * (nn - 1) < 2 ^ 64 ∧ no + 5 * (nn - 2) + 5 = no + 5 * (nn - 1) ∧
    nc < mulCutMaxCount ∧ 4 * (no + 5 * (nc + 2 * (sl - 1))) ≤ len ∧
    (sl ≠ 1 → 2 ≤ sl ∧ nc + (sl - 2) < 2 ^ 64 ∧ nc + (sl - 2) = nc + sl - 2 ∧
      nc + (sl - 1) < 2 ^ 64 ∧ nc + (sl - 1) + (sl - 2) < 2 ^ 64 ∧
      nc + (sl - 1) + (sl - 2) = nc + (sl - 1) + sl - 2) := by
  have : mulCutMaxCount = 268435456 := rfl; have : mulCutLinkMaxSliceLen = 128 := rfl
  have hLim : no + 5 * nn < 2 ^ 64 := lt_u64_of_mul4 hLen hL64
  have hNN2 : 2 ≤ nn := Nat.le_trans (Nat.le_add_right 2 _) hNMin
  have hNcLe : nc + 2 * (sl - 1) ≤ nn := by omega
  refine ⟨hNN2, by omega, by omega, by omega, by omega, by omega, by omega,
    Nat.le_trans
      (Nat.mul_le_mul_left 4 (Nat.add_le_add_left (Nat.mul_le_mul_left 5 hNcLe) no)) hLen,
    fun hne => ?_⟩
  have hSL2 : 2 ≤ sl := by omega
  exact ⟨hSL2, by omega, by omega, by omega, by omega, by omega⟩

theorem mulCutLinkCheckBvpTail_wp (Γ : Env)
    (hRead : ∀ xs m Q X, readU32Spec xs m Q X → Γ "mul_cut_read_u32" [i64, i64] [i64] xs m Q X)
    (hCh : ∀ xs m Q X, checkBvpChainsSpec xs m Q X →
      Γ "mul_cut_link_check_bvp_chains" [i64, i64, i64, i64] [i64] xs m Q X) :
    ∀ xs m Q X, checkBvpTailSpec xs m Q X →
      Func.wp Γ mulCutLinkCheckBvpTailFn.body xs m Q X := by
  rintro ⟨bvpBuf, nodesOff, nNodes, nCore, sliceLen, ⟨⟩⟩ m Q X
    ⟨bs, R, hSL1, hSLM, hNN, hNMin, hNCEq, hLen, hL64, hm, hQ⟩
  have hRd := rd32Bound_mulCut hRead hm hL64
  have ⟨hNN2, hM2Lt, hM1Lt, hPe64, hPr64, hP5eq, hNCM, hChLen, hNe1A⟩ :=
    tail_arith hSL1 hSLM hNN hNMin hNCEq hLen hL64
  dsimp only [Func.wp, mulCutLinkCheckBvpTailFn]; qbe_dsimp
  have hEqIdx : (nNodes - 2).toNat = nNodes.toNat - 2 := bv64_sub_toNat hNN2
  have hPe := bv64_node5 (off := nodesOff) rfl hEqIdx hPe64
  have hPr : (nodesOff + (((nNodes - 2) <<< (2 : Nat)) + (nNodes - 2)) + 5).toNat =
      nodesOff.toNat + 5 * (nNodes.toNat - 1) := by
    rw [bv64_add5 _ (by rw [hPe, hP5eq]; exact hPr64), hPe, hP5eq]
  refine hRd.quint hL64 hPe (rd_quint_of_mul4 hM2Lt hLen) ?_; qbe_dsimp
  refine hRd.quint hL64 hPr (rd_quint_of_mul4 hM1Lt hLen) ?_; qbe_dsimp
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
    have ht := congrArg BitVec.toNat hR2; rwa [bv64_u32_toNat, hEqIdx] at ht
  have hRb := u32_toNat_eq_of_bv64_eq (by decide) hR3
  have hRc := u32_toNat_eq_of_bv64_eq (by decide) hR4
  refine ⟨fun hIs1 => ?_, fun hNe1 => ?_⟩
  · have hSL1Eq : sliceLen.toNat = 1 := congrArg BitVec.toNat (of_decide_eq_true hIs1)
    refine hQ _ fun hSel => ?_
    have hAB := sel_eq1 hSel; qbe_bool_hyp hAB
    refine ⟨?_, hRop, hRbw, hRa, hRb, hRc⟩
    simp only [hSL1Eq, ↓reduceIte]; exact ⟨hEop, hEbw, hAB.1, hAB.2, hEc⟩
  · have hSLNe1 : sliceLen.toNat ≠ 1 := fun h =>
      of_decide_eq_false hNe1 (BitVec.eq_of_toNat_eq h)
    have ⟨hSL2, hWA64, hWAeq, hB164, hWB64, hWBeq⟩ := hNe1A hSLNe1
    refine ⟨fun hAB => ?_, fun _ => hQ 0#64 (fun h => by cases h)⟩
    qbe_bool_hyp hAB
    have hSm1 := bv64_sub_lit1 (a := sliceLen) rfl hSL1
    have hSm2 : (sliceLen - 2).toNat = sliceLen.toNat - 2 := bv64_sub_toNat hSL2
    have hWantA : (nCore + (sliceLen - 2)).toNat = nCore.toNat + sliceLen.toNat - 2 :=
      (bv64_add_eq (a := nCore) rfl hSm2 hWA64).trans hWAeq
    have hWantB : (nCore + (sliceLen - 1) + (sliceLen - 2)).toNat =
        nCore.toNat + (sliceLen.toNat - 1) + sliceLen.toNat - 2 :=
      (bv64_add_eq (bv64_add_eq (a := nCore) rfl hSm1 hB164) hSm2 hWB64).trans hWBeq
    have hEaEq : (word32At bs (nodesOff.toNat + 5 * (nNodes.toNat - 2) + 2)).toNat =
        nCore.toNat + sliceLen.toNat - 2 := by
      have ht := congrArg BitVec.toNat (of_decide_eq_true hAB.1); rwa [bv64_u32_toNat, hWantA] at ht
    have hEbEq : (word32At bs (nodesOff.toNat + 5 * (nNodes.toNat - 2) + 3)).toNat =
        nCore.toNat + (sliceLen.toNat - 1) + sliceLen.toNat - 2 := by
      have ht := congrArg BitVec.toNat (of_decide_eq_true hAB.2); rwa [bv64_u32_toNat, hWantB] at ht
    refine stepCall (fun (rch, ()) m1 => m = m1 ∧
        (rch = 1#64 → BvpChainsBody bs nodesOff.toNat nCore.toNat sliceLen.toNat))
      (hCh _ m _ X ?_) ?_
    · dsimp only [vals, Arg.val, checkBvpChainsSpec]
      exact ⟨bs, R, hSL2, hSLM, hNCM, hChLen, hL64, hm, fun rc hrc => ⟨rfl, hrc⟩⟩
    · rintro ⟨rch, ⟨⟩⟩ m1 ⟨rfl, hRch⟩; qbe_dsimp
      refine hQ rch fun h1 => ?_
      obtain ⟨hL0, hR0', hAllJ⟩ := hRch h1
      refine ⟨?_, hRop, hRbw, hRa, hRb, hRc⟩
      simp only [hSLNe1, ↓reduceIte]; exact ⟨hL0, hR0', hAllJ, hEop, hEbw, hEaEq, hEbEq, hEc⟩

private theorem wf_hdr_arith {sl nV nN len : Nat} (_hSL1 : 1 ≤ sl)
    (_hSLM : sl ≤ mulCutLinkMaxSliceLen) (hNV : nV < mulCutMaxCount) (hNN : nN < mulCutMaxCount)
    (hNMin : 2 + (2 * (sl - 1) + 2) ≤ nN) (hLen : len = 4 * (10 + 2 * nV + 5 * nN)) :
    let t := 2 * (sl - 1) + 2
    let nc := nN - t
    let no := 10 + 2 * nV
    2 + t < 2 ^ 64 ∧ 8 + 2 * nV < 2 ^ 64 ∧ no + 5 * nN < 2 ^ 64 ∧ 4 * (no + 5 * nN) < 2 ^ 64 ∧
    4 * (8 + 2 * nV) + 8 ≤ len ∧ no + 9 < 2 ^ 64 ∧ 4 * (no + 9) + 4 ≤ len ∧
    4 * (8 + 2 * nV) ≤ len ∧ nc < mulCutMaxCount ∧ 2 ≤ nc ∧ 4 * (no + 5 * nc) ≤ len := by
  have : mulCutMaxCount = 268435456 := rfl; have : mulCutLinkMaxSliceLen = 128 := rfl
  have hNN2 : 2 ≤ nN := Nat.le_trans (Nat.le_add_right 2 _) hNMin
  have hNcLe : nN - (2 * (sl - 1) + 2) ≤ nN := Nat.sub_le _ _
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
    Nat.lt_of_le_of_lt hNcLe hNN, by omega, ?_⟩
  rw [hLen]; exact Nat.mul_le_mul_left 4 (Nat.add_le_add_left (Nat.mul_le_mul_left 5 hNcLe) _)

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
  have hRd := rd32Bound_mulCut hRead hm hL64
  dsimp only [Func.wp, mulCutLinkCheckBvpWfFn]; qbe_dsimp
  refine ⟨fun hInit => ?_, fun _ => hQ 0#64 (fun h => by cases h)⟩
  qbe_bool_hyp hInit
  rcases hInit with ⟨⟨hSL1, hSLM⟩, ⟨hL32, hAl⟩⟩
  change 1 ≤ sliceLen.toNat at hSL1; change sliceLen.toNat ≤ mulCutLinkMaxSliceLen at hSLM
  change 32 ≤ bvpLen.toNat at hL32
  have hGe32 : 32 ≤ bs.length := hLenEq ▸ hL32
  have hAl4 : bs.length % 4 = 0 := by
    have ht := congrArg BitVec.toNat (of_decide_eq_true hAl); rwa [bv64_and3_toNat, hLenEq] at ht
  refine hRd.hdr8 hGe32 ?_; qbe_dsimp
  refine ⟨fun hHdr => ?_, fun _ => hQ 0#64 (fun h => by cases h)⟩
  let nVars := (word32At bs 2).toNat; let nNodes := (word32At bs 3).toNat
  let tailNodes := 2 * (sliceLen.toNat - 1) + 2
  have hSm1 := bv64_sub_lit1 (a := sliceLen) rfl hSL1
  have hTailBv : (((sliceLen - 1) <<< (1 : Nat)) + 2).toNat = tailNodes := by
    have h2 := bv64_shl1_eq hSm1 (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 2
      (Nat.le_trans (Nat.sub_le _ _) hSLM)) (by decide))
    rw [bv64_add2 _ (by rw [h2]; exact Nat.lt_of_le_of_lt (Nat.add_le_add_right
      (Nat.mul_le_mul_left 2 (Nat.le_trans (Nat.sub_le _ _) hSLM)) 2) (by decide)), h2]
  have hMinBv : ((2 : BitVec 64) + (((sliceLen - 1) <<< (1 : Nat)) + 2)).toNat = 2 + tailNodes :=
    bv64_add_eq (a := (2 : BitVec 64)) (by decide) hTailBv
      (Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.add_le_add_right
        (Nat.mul_le_mul_left 2 (Nat.le_trans (Nat.sub_le _ _) hSLM)) 2) 2) (by decide))
  qbe_bool_hyp hHdr; rw [hMinBv] at hHdr
  rcases hHdr with ⟨⟨⟨⟨hMag, hVer⟩, ⟨hNV', hNN'⟩⟩, ⟨⟨hCw, hRt⟩, ⟨hR0, hR1⟩⟩⟩, hNMin⟩
  change nVars < mulCutMaxCount at hNV'; change nNodes < mulCutMaxCount at hNN'
  have hRtEq : (word32At bs 5).toNat + 1 = nNodes := by
    have ht := congrArg BitVec.toNat (of_decide_eq_true hRt)
    have h5lt := Nat.lt_trans (word32At bs 5).toNat_lt (by decide : 2 ^ 32 < 2 ^ 64 - 1)
    rwa [bv64_add1 _ (by rw [bv64_u32_toNat]; exact Nat.add_lt_of_lt_sub h5lt),
      bv64_u32_toNat, bv64_u32_toNat] at ht
  refine ⟨fun hOk2 => ?_, fun _ => hQ 0#64 (fun h => by cases h)⟩
  qbe_bool_hyp hOk2
  let nCore := nNodes - tailNodes; let nodesOff := 10 + 2 * nVars
  have ⟨_, _, hNCBv⟩ := bv64_tail_core_eq (word32At bs 3) rfl hSL1 hSLM hNMin
  have hNCEv : nCore % 2 = 0 := by
    have ht := congrArg BitVec.toNat (of_decide_eq_true hOk2.1); rwa [bv64_and1_toNat, hNCBv] at ht
  have hNoBv := bv64_nodesOff_eq (word32At bs 2) hNV'
  have hNo5_64 : nodesOff + 5 * nNodes < 2 ^ 64 ∧ 4 * (nodesOff + 5 * nNodes) < 2 ^ 64 := by
    have h1 := wf_hdr_arith hSL1 hSLM hNV' hNN' hNMin (len := 4 * (10 + 2 * nVars + 5 * nNodes)) rfl
    exact ⟨h1.2.2.1, h1.2.2.2.1⟩
  have hTotBv := bv64_node5 hNoBv (bv64_u32_toNat (word32At bs 3)) hNo5_64.1
  have hLenExact : bs.length = 4 * (10 + 2 * nVars + 5 * nNodes) := by
    have ht := congrArg BitVec.toNat (of_decide_eq_true hOk2.2)
    rwa [hLenEq, bv64_shl2 _ (by rw [hTotBv]; exact hNo5_64.2), hTotBv] at ht
  have ⟨_, hCw64, _, _, hPairB, hNo964, hNo9B, hVarB, hNCM, hNC2, hCoreB⟩ :=
    wf_hdr_arith hSL1 hSLM hNV' hNN' hNMin hLenExact
  have hCw0 : ((8 : BitVec 64) + (BitVec.ofNat 64 nVars <<< (1 : Nat))).toNat = 8 + 2 * nVars :=
    bv64_add_eq (a := (8 : BitVec 64)) (by decide)
      (bv64_shl1_eq (bv64_u32_toNat (word32At bs 2)) (mc_mul2_lt_u64 hNV')) hCw64
  have hOffK (c : Nat) (hc : c ≤ 9) :
      ((10 : BitVec 64) + (BitVec.ofNat 64 nVars <<< (1 : Nat)) + BitVec.ofNat 64 c).toNat =
        nodesOff + c := by
    rw [bv64_add_c _ c (by rw [hNoBv]; exact Nat.lt_of_le_of_lt (Nat.add_le_add_left hc _) hNo964),
      hNoBv]
  have hKB (c : Nat) (hc : c ≤ 9) : 4 * (nodesOff + c) + 4 ≤ bs.length :=
    Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left 4 (Nat.add_le_add_left hc _)) 4) hNo9B
  refine hRd.pair hL64 hCw0 hPairB <| hRd.step (idx := .var _) hNoBv (hKB 0 (by decide)) ?_
  qbe_dsimp
  refine hRd.step (idx := .var _) (hOffK 1 (by decide)) (hKB 1 (by decide)) <|
    hRd.step (idx := .var _) (hOffK 2 (by decide)) (hKB 2 (by decide)) <|
    hRd.step (idx := .var _) (hOffK 3 (by decide)) (hKB 3 (by decide)) <|
    hRd.step (idx := .var _) (hOffK 4 (by decide)) (hKB 4 (by decide)) <|
    hRd.step (idx := .var _) (hOffK 5 (by decide)) (hKB 5 (by decide)) <|
    hRd.step (idx := .var _) (hOffK 6 (by decide)) (hKB 6 (by decide)) <|
    hRd.step (idx := .var _) (hOffK 7 (by decide)) (hKB 7 (by decide)) <|
    hRd.step (idx := .var _) (hOffK 8 (by decide)) (hKB 8 (by decide)) <|
    hRd.step (idx := .var _) (hOffK 9 (by decide)) (hKB 9 (by decide)) ?_
  qbe_dsimp
  refine ⟨fun hCOk => ?_, fun _ => hQ 0#64 (fun h => by cases h)⟩
  qbe_bool_hyp hCOk
  rcases hCOk with ⟨⟨⟨⟨hK0, hK1⟩, ⟨hK2, hK3⟩⟩, ⟨⟨hK4, hK5⟩, ⟨hK6, hK7⟩⟩⟩, ⟨⟨hK8, hK9⟩, ⟨hKa, hKb⟩⟩⟩
  refine stepCall (fun (rv, ()) m1 => m = m1 ∧
      (rv = 1#64 → ∀ k < nVars,
        (word32At bs (8 + 2 * k)).toNat = k ∧ (word32At bs (8 + 2 * k + 1)).toNat = 1))
    (hVars _ m _ X ?_) ?_
  · dsimp only [vals, Arg.val, checkBvpVarsSpec]
    exact ⟨bs, R, by rw [bv64_u32_toNat]; exact hNV', by rw [bv64_u32_toNat]; exact hVarB,
      hL64, hm, fun rc hrc => ⟨rfl, by rw [bv64_u32_toNat] at hrc; exact hrc⟩⟩
  · rintro ⟨rv, ⟨⟩⟩ m1 ⟨rfl, hRv⟩; qbe_dsimp
    refine ⟨fun hRv1 => ?_, fun _ => hQ 0#64 (fun h => by cases h)⟩
    have hVarsOk := hRv (of_decide_eq_true hRv1)
    refine stepCall (fun (rc0, ()) m2 =>
        m = m2 ∧ (rc0 = 1#64 → BvpCoreBody bs nodesOff nVars nCore))
      (hCore _ m _ X ?_) ?_
    · dsimp only [vals, Arg.val, checkBvpCoreSpec]
      exact ⟨bs, R, by rw [bv64_u32_toNat]; exact hNV', by rw [hNCBv]; exact hNCM,
        by rw [hNCBv]; exact hNC2, by rw [hNCBv]; exact hNCEv, by rw [hNoBv, hNCBv]; exact hCoreB,
        hL64, hm, fun rc hrc => ⟨rfl, by rw [hNoBv, bv64_u32_toNat, hNCBv] at hrc; exact hrc⟩⟩
    · rintro ⟨rc0, ⟨⟩⟩ m2 ⟨rfl, hRc0⟩; qbe_dsimp
      refine ⟨fun hRc1 => ?_, fun _ => hQ 0#64 (fun h => by cases h)⟩
      have hCoreOk := hRc0 (of_decide_eq_true hRc1)
      refine stepCall (fun (rt, ()) m3 => m = m3 ∧
          (rt = 1#64 → BvpTailBody bs nodesOff nNodes nCore sliceLen.toNat))
        (hTail _ m _ X ?_) ?_
      · dsimp only [vals, Arg.val, checkBvpTailSpec]
        exact ⟨bs, R, hSL1, hSLM, by rw [bv64_u32_toNat]; exact hNN',
          by rw [bv64_u32_toNat]; exact hNMin, by rw [hNCBv, bv64_u32_toNat],
          by rw [hNoBv, bv64_u32_toNat]; exact Nat.le_of_eq hLenExact.symm, hL64, hm,
          fun rc hrc => ⟨rfl, by rw [hNoBv, bv64_u32_toNat, hNCBv] at hrc; exact hrc⟩⟩
      · rintro ⟨rt, ⟨⟩⟩ m3 ⟨rfl, hRt'⟩; qbe_dsimp
        refine hQ rt fun h1 => ?_
        obtain ⟨hTailOk, hRop, hRbw, hRa, hRb, hRc⟩ := hRt' h1
        exact ⟨hSL1, hSLM, hGe32, hAl4,
          u32_toNat_eq_of_bv64_eq (by decide) hMag, u32_toNat_eq_of_bv64_eq (by decide) hVer,
          hNV', hNN', u32_toNat_eq_of_bv64_eq (by decide) hCw, hRtEq,
          u32_toNat_eq_of_bv64_eq (by decide) hR0, u32_toNat_eq_of_bv64_eq (by decide) hR1,
          hNMin, hNCEv, hLenExact, hVarsOk,
          u32_toNat_eq_of_bv64_eq (by decide) hK0, u32_toNat_eq_of_bv64_eq (by decide) hK1,
          u32_toNat_eq_of_bv64_eq (by decide) hK2, u32_toNat_eq_of_bv64_eq (by decide) hK3,
          u32_toNat_eq_of_bv64_eq (by decide) hK4, u32_toNat_eq_of_bv64_eq (by decide) hK5,
          u32_toNat_eq_of_bv64_eq (by decide) hK6, u32_toNat_eq_of_bv64_eq (by decide) hK7,
          u32_toNat_eq_of_bv64_eq (by decide) hK8, u32_toNat_eq_of_bv64_eq (by decide) hK9,
          u32_toNat_eq_of_bv64_eq (by decide) hKa, u32_toNat_eq_of_bv64_eq (by decide) hKb,
          hCoreOk, hTailOk, hRop, hRbw, hRa, hRb, hRc⟩

/-! ## 4. WP Proofs for Part B (`BVP1` Gate Match, PI-Map & Lane Embedding: 7 Functions) -/

theorem mulCutLinkBvpGateMatch_wp (Γ : Env)
    (hRead : ∀ xs m Q X, readU32Spec xs m Q X → Γ "mul_cut_read_u32" [i64, i64] [i64] xs m Q X) :
    ∀ xs m Q X, bvpGateMatchSpec xs m Q X →
      Func.wp Γ mulCutLinkBvpGateMatchFn.body xs m Q X := by
  rintro ⟨bvpBuf, nodesOff, nCore, ma, mb, tl, ⟨⟩⟩ m Q X
    ⟨bs, R, hma32, hmb32, htl32, hNC, hLen, hL64, hm, hQ⟩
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
          unfold bvpGateMatch; rw [hma0, hmb0, hcomp, hc0s, hma1, hc1', hmb1, hc2, htlMa]; rfl
        exact q_sel_bool hG hQ
      · refine ⟨fun hc3 => ?_, fun hc3' => ?_⟩
        · have hG : bvpGateMatch bs nodesOff.toNat nCore.toNat (UInt32.ofNat ma.toNat)
              (UInt32.ofNat mb.toNat) (UInt32.ofNat tl.toNat) = decide (tl = ma) := by
            unfold bvpGateMatch
            rw [hma0, hmb0, hcomp, hc0s, hma1, hc1', hmb1, hc2', hmab, hc3, htlMa]; rfl
          exact q_sel_bool hG hQ
        · have hTlN := u32_ofNat_toNat_lt htl32
          refine ⟨fun hBOk => ?_, fun hBNo => ?_⟩
          · qbe_bool_hyp hBOk; rcases hBOk with ⟨⟨hEv, hGe2Nat⟩, hLtCNat⟩
            have hEvNat : tl.toNat % 2 = 0 := by
              have ht := congrArg BitVec.toNat (of_decide_eq_true hEv); rwa [bv64_and1_toNat] at ht
            have hTl5_3 : nodesOff.toNat + 5 * tl.toNat + 3 < 2 ^ 64 :=
              lt_u64_of_mul4 (Nat.le_trans (Nat.le_add_right _ 4)
                (rd_node_off_of_mul4 (c := 3) hLtCNat (by decide) hLen)) hL64
            have hP := bv64_node5 (off := nodesOff) (x := tl) rfl rfl
              (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hTl5_3)
            have hPa := bv64_node5_c (off := nodesOff) (x := tl) (c := 2) rfl rfl
              (Nat.lt_of_le_of_lt (Nat.add_le_add_left (by decide : 2 ≤ 3) _) hTl5_3)
            have hPb := bv64_node5_c (off := nodesOff) (x := tl) (c := 3) rfl rfl hTl5_3
            refine hRd.step (idx := .var _) hP
                (rd_node_off_of_mul4 (c := 0) hLtCNat (by decide) hLen) <|
              hRd.step (idx := .var _) hPa
                (rd_node_off_of_mul4 (c := 2) hLtCNat (by decide) hLen) <|
              hRd.step (idx := .var _) hPb
                (rd_node_off_of_mul4 (c := 3) hLtCNat (by decide) hLen) ?_
            qbe_dsimp
            let opW := word32At bs (nodesOff.toNat + 5 * tl.toNat)
            let aW := word32At bs (nodesOff.toNat + 5 * tl.toNat + 2)
            let bW := word32At bs (nodesOff.toNat + 5 * tl.toNat + 3)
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
                rw [beq_iff_eq.mpr hEvNat, decide_eq_true hGe2Nat, decide_eq_true hLtCNat]; rfl
              simp only [Bool.false_eq_true, ↓reduceIte, hCnd]
              rw [show UInt32.ofNat BVProgInit.opAnd = UInt32.ofNat (3 : BitVec 64).toNat from rfl,
                u32_word_beq_bv64 (word32At bs (nodesOff.toNat + 5 * tl.toNat))
                  (b := 3) (by decide),
                u32_word_beq_bv64 (word32At bs (nodesOff.toNat + 5 * tl.toNat + 2)) hma32,
                u32_word_beq_bv64 (word32At bs (nodesOff.toNat + 5 * tl.toNat + 3)) hmb32,
                u32_word_beq_bv64 (word32At bs (nodesOff.toNat + 5 * tl.toNat + 2)) hmb32,
                u32_word_beq_bv64 (word32At bs (nodesOff.toNat + 5 * tl.toNat + 3)) hma32]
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
  have hRd := rd32Bound_mulCut hRead hm hL64
  have hLim64 := lt_u64_of_mul4 hLen hL64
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
  have hB := mc_le_lt_u64 hkLe hNV; have hkN := bv64_ofNat_toNat_lt hB.1
  refine ⟨fun hDone => ?_, fun hCont => ?_⟩
  · have hGe := bv64_ule_true_iff.mp hDone; rw [hkN] at hGe
    exact hQ 1#64 fun _ j hj => hPrev j (Nat.lt_of_lt_of_le hj hGe)
  · have hkLt := bv64_ule_false_iff.mp hCont; rw [hkN] at hkLt
    have hKAdd := Nat.add_lt_add_left hkLt offV.toNat
    have hIdx := bv64_add_eq (a := offV) rfl hkN (Nat.lt_trans hKAdd hLim64)
    refine hRd.step (idx := .var _) hIdx (rd_step_of_mul4 hKAdd hLen) ?_; qbe_dsimp
    refine ⟨fun hOk => ?_, fun _ => hQ 0#64 (fun h => by cases h)⟩
    qbe_bool_hyp hOk
    exact hlt (nVars.toNat - (k + 1)) _ m (rem_dec hkLt)
      ⟨rfl, k + 1, hkLt, rfl, bv64_ofNat_add_lit k 1 hB.2, extend_lt_succ hPrev hOk⟩

theorem mulCutLinkCheckBvpPiMap_wp (Γ : Env)
    (hRead : ∀ xs m Q X, readU32Spec xs m Q X → Γ "mul_cut_read_u32" [i64, i64] [i64] xs m Q X)
    (hVb : ∀ xs m Q X, checkBvpVarBoundsSpec xs m Q X →
      Γ "mul_cut_link_check_bvp_var_bounds" [i64, i64, i64, i64] [i64] xs m Q X) :
    ∀ xs m Q X, checkBvpPiMapSpec xs m Q X →
      Func.wp Γ mulCutLinkCheckBvpPiMapFn.body xs m Q X := by
  rintro ⟨bvpBuf, witBuf, offV, offP, nPi, nCore, ⟨⟩⟩ m Q X
    ⟨bvpBs, witBs, Rb, Rw, h32, hNV, hNP, hNC, hBL, hB64, hWV, hWP, hW64, hmB, hmW, hQ⟩
  have hRdB := rd32Bound_mulCut hRead hmB hB64
  have hRdW := rd32Bound_mulCut hRead hmW hW64
  have hWVL64 := lt_u64_of_mul4 hWV hW64
  have hWPL64 := lt_u64_of_mul4 hWP hW64
  let nVars := (word32At bvpBs 2).toNat
  let nodesOff := 10 + 2 * nVars
  dsimp only [Func.wp, mulCutLinkCheckBvpPiMapFn]
  refine hRdB.imm 2 (by decide) (Nat.le_trans (by decide : 4 * 2 + 4 ≤ 32) h32) ?_
  refine stepCall (fun (r0, ()) m1 => m = m1 ∧
      (r0 = 1#64 → ∀ k < nVars,
        1 ≤ (word32At witBs (offV.toNat + k)).toNat ∧
        (word32At witBs (offV.toNat + k)).toNat ≤ nPi.toNat))
    (hVb _ m _ X ?_) ?_
  · dsimp only [vals, Arg.val, checkBvpVarBoundsSpec]
    exact ⟨witBs, Rw, by rw [bv64_u32_toNat]; exact hNV, hNP,
      by rw [bv64_u32_toNat]; exact hWV, hW64, hmW,
      fun rc hrc => ⟨rfl, by rw [bv64_u32_toNat] at hrc; exact hrc⟩⟩
  · rintro ⟨r0, ⟨⟩⟩ m1 ⟨rfl, hR0⟩; qbe_dsimp
    refine ⟨fun hR01 => ?_, fun _ => hQ 0#64 (fun h => by cases h)⟩
    have hVarsBnd := hR0 (of_decide_eq_true hR01)
    have hNoBv := bv64_nodesOff_eq (word32At bvpBs 2) hNV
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
    have hB := mc_le_lt_u64 hvLe hNP; have hvN := bv64_ofNat_toNat_lt hB.1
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
      have hVAdd := Nat.add_lt_add_left hvLt offP.toNat
      have hPidx := bv64_add_eq (a := offP) rfl hvN (Nat.lt_trans hVAdd hWPL64)
      refine hRdW.step (idx := .var _) hPidx (rd_step_of_mul4 hVAdd hWP) ?_; qbe_dsimp
      let nd := word32At witBs (offP.toNat + v)
      refine ⟨fun hUn => ?_, fun _ => ?_⟩
      · have hEqUn := link_bv64_eq_unmapped (of_decide_eq_true hUn)
        exact hlt (nPi.toNat - (v + 1)) _ m (rem_dec hvLt)
          ⟨rfl, v + 1, hvLt, rfl, hNext, extend_lt_succ hPrev (fun hNe => absurd hEqUn hNe)⟩
      · refine ⟨fun hBOk => ?_, fun _ => hQ 0#64 (fun h => by cases h)⟩
        qbe_bool_hyp hBOk; rcases hBOk with ⟨⟨hEv, hGe2Nat⟩, hLtCNat⟩
        change 2 ≤ nd.toNat at hGe2Nat; change nd.toNat < nCore.toNat at hLtCNat
        have hEvNat : nd.toNat % 2 = 0 := by
          have ht := congrArg BitVec.toNat (of_decide_eq_true hEv)
          rwa [bv64_and1_toNat, bv64_u32_toNat] at ht
        have hNd5_2 : nodesOff + 5 * nd.toNat + 2 < 2 ^ 64 :=
          lt_u64_of_mul4 (Nat.le_trans (Nat.le_add_right _ 4)
            (rd_node_off_of_mul4 (c := 2) hLtCNat (by decide) hBL)) hB64
        have hNp := bv64_node5 hNoBv (bv64_u32_toNat nd)
          (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hNd5_2)
        have hNpa := bv64_node5_c hNoBv (bv64_u32_toNat nd) (c := 2) hNd5_2
        refine hRdB.step (idx := .var _) hNp
            (rd_node_off_of_mul4 (c := 0) hLtCNat (by decide) hBL) <|
          hRdB.step (idx := .var _) hNpa
            (rd_node_off_of_mul4 (c := 2) hLtCNat (by decide) hBL) ?_
        qbe_dsimp
        refine ⟨fun hOkK => ?_, fun _ => hQ 0#64 (fun h => by cases h)⟩
        qbe_bool_hyp hOkK; rcases hOkK with ⟨hOpEq, hKLt⟩
        have hOpVar : (word32At bvpBs (nodesOff + 5 * nd.toNat)).toNat = BVProgInit.opVar :=
          u32_toNat_eq_of_bv64_eq (by decide) hOpEq
        let k := (word32At bvpBs (nodesOff + 5 * nd.toNat + 2)).toNat
        change k < nVars at hKLt
        have hKAdd := Nat.add_lt_add_left hKLt offV.toNat
        have hVidx := bv64_add_eq (a := offV) rfl (bv64_u32_toNat _) (Nat.lt_trans hKAdd hWVL64)
        refine hRdW.step (idx := .var _) hVidx (rd_step_of_mul4 hKAdd hWV) ?_; qbe_dsimp
        refine ⟨fun hPOk => ?_, fun _ => hQ 0#64 (fun h => by cases h)⟩
        have hPvEq : (word32At witBs (offV.toNat + k)).toNat = v + 1 := by
          have ht := congrArg BitVec.toNat (of_decide_eq_true hPOk)
          rwa [bv64_u32_toNat, bv64_add_lit1 hvN hB.2] at ht
        exact hlt (nPi.toNat - (v + 1)) _ m (rem_dec hvLt)
          ⟨rfl, v + 1, hvLt, rfl, hNext,
            extend_lt_succ hPrev (fun _ => ⟨hEvNat, hGe2Nat, hLtCNat, hOpVar, hKLt, hPvEq⟩)⟩

private theorem map_lit_pi_arith {v nPi offP len : Nat} (hv : v ≠ 0) (hle : v ≤ nPi)
    (hLP : 4 * (offP + nPi) ≤ len) (hL64 : len ≤ 2 ^ 64) :
    1 ≤ v ∧ v - 1 < nPi ∧ offP + (v - 1) < 2 ^ 64 ∧ 4 * (offP + (v - 1)) + 4 ≤ len := by omega

private theorem map_lit_lane_arith {v nPi nLane offL len : Nat} (hgt : nPi < v)
    (hBnd : v < nPi + 1 + nLane) (hLL : 4 * (offL + nLane) ≤ len) (hL64 : len ≤ 2 ^ 64) :
    nPi ≤ v ∧ 1 ≤ v - nPi ∧ v - nPi - 1 < nLane ∧ offL + (v - nPi - 1) < 2 ^ 64 ∧
    4 * (offL + (v - nPi - 1)) + 4 ≤ len ∧ ¬v ≤ nPi := by omega

private theorem map_lit_finish {Q : Post [i64]} {m : Mem 64} {nd : UInt32} {lit : BitVec 64}
    {res : UInt32} (hLit32 : lit.toNat < 2 ^ 32)
    (hEq : res = if (nd == mulCutLinkUnmapped) = true then mulCutLinkUnmapped
      else nd ^^^ (UInt32.ofNat lit.toNat &&& 1))
    (hQ : Q (BitVec.ofNat 64 res.toNat, ()) m) :
    (decide (BitVec.ofNat 64 nd.toNat = 4294967295) = true → Q (4294967295#64, ()) m) ∧
    (decide (BitVec.ofNat 64 nd.toNat = 4294967295) = false →
      Q (BitVec.ofNat 64 nd.toNat ^^^ (lit &&& 1), ()) m) := by
  refine ⟨fun hUn => ?_, fun hNotUn => ?_⟩
  · have hEqUn := link_bv64_eq_unmapped (of_decide_eq_true hUn)
    rw [hEqUn, beq_self_eq_true, ite_eq_left rfl] at hEq; rwa [hEq] at hQ
  · have hNeUn := link_bv64_ne_unmapped (of_decide_eq_false hNotUn)
    rw [beq_eq_false_iff_ne.mpr hNeUn, ite_eq_right Bool.false_ne_true] at hEq; rw [hEq] at hQ
    have hXor := u32_ofNat_xor_and1_bv64 nd.toNat_lt hLit32
    rw [u32_ofNat_eq_self, BitVec.ofNat_toNat, BitVec.setWidth_eq] at hXor; rwa [← hXor] at hQ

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
        UInt32.ofNat lit.toNat &&& 1 := by unfold mapLaneToBvpLit; rw [huV, hv0]; rfl
    rw [hM] at hQ
    have hInvEq : lit &&& 1 = BitVec.ofNat 64 (UInt32.ofNat lit.toNat &&& 1).toNat := by
      apply BitVec.eq_of_toNat_eq
      rw [bv64_and1_toNat, u32_and1_toNat, u32_ofNat_toNat_lt hLit32,
          bv64_ofNat_toNat_lt (Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide))]
    rwa [← hInvEq] at hQ
  · have hvPos : lit.toNat / 2 ≠ 0 := fun h0 =>
      of_decide_eq_false hNe0 (BitVec.eq_of_toNat_eq (by rw [hv]; exact h0))
    refine ⟨fun hIsPi => ?_, fun hGtPi => ?_⟩
    · have hvLe : lit.toNat / 2 ≤ nPi.toNat := by
        have := bv64_ule_true_iff.mp hIsPi; rwa [hv] at this
      have ⟨hv1, hIdxLt, hIdx64, hIdxB⟩ := map_lit_pi_arith hvPos hvLe hLP hL64
      have hIdx := bv64_add_eq (a := offP) rfl (bv64_sub_lit1 hv hv1) hIdx64
      refine hRd.step (idx := .var _) hIdx hIdxB ?_; qbe_dsimp
      exact map_lit_finish hLit32 (by
        unfold mapLaneToBvpLit; rw [huV]; dsimp only
        rw [beq_eq_false_iff_ne.mpr hvPos, ite_eq_right Bool.false_ne_true, ite_eq_left hvLe,
          link_readWords_getD hIdxLt]) hQ
    · have hvGt : nPi.toNat < lit.toNat / 2 := by
        have := bv64_ule_false_iff.mp hGtPi; rwa [hv] at this
      have ⟨hLeN, hSub1, hIdxLt, hIdx64, hIdxB, hNotLe⟩ :=
        map_lit_lane_arith hvGt hBnd hLL hL64
      have hIdx := bv64_add_eq (a := offL) rfl
        (bv64_sub_lit1 (bv64_sub_eq hv (b := nPi) rfl hLeN) hSub1) hIdx64
      refine hRd.step (idx := .var _) hIdx hIdxB ?_; qbe_dsimp
      exact map_lit_finish hLit32 (by
        unfold mapLaneToBvpLit; rw [huV]; dsimp only
        rw [beq_eq_false_iff_ne.mpr hvPos, ite_eq_right Bool.false_ne_true, ite_eq_right hNotLe,
          link_readWords_getD hIdxLt]) hQ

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
  have hRdB := rd32Bound_mulCut hRead hmB hB64
  have hRdC := rd32Bound_mulCut hRead hmC hC64
  have hRdW := rd32Bound_mulCut hRead hmW hW64
  have hC64L := lt_u64_of_mul4 hCL hC64
  have hW64L := lt_u64_of_mul4 hWL hW64
  let nPi := (word32At cutBs 0).toNat; let nOut := (word32At cutBs 2).toNat
  let nTgt := (word32At cutBs 3).toNat; let nLane := (word32At cutBs 4).toNat
  let offLane := 6 + 2 * nTgt + nOut; let nVars := (word32At bvpBs 2).toNat
  let nodesOff := 10 + 2 * nVars
  dsimp only [Func.wp, mulCutLinkCheckLaneGatesFn]
  refine hRdC.imm 0 (by decide) (Nat.le_trans (by decide : 4 ≤ 24) h24) <|
    hRdC.imm 2 (by decide) (Nat.le_trans (by decide : 12 ≤ 24) h24) <|
    hRdC.imm 3 (by decide) (Nat.le_trans (by decide : 16 ≤ 24) h24) <|
    hRdC.imm 4 (by decide) (Nat.le_trans (by decide : 20 ≤ 24) h24) ?_
  qbe_dsimp
  refine hRdB.imm 2 (by decide) (Nat.le_trans (by decide : 12 ≤ 32) h32) ?_; qbe_dsimp
  have hOffLBv := bv64_offLane_eq (word32At cutBs 3) (word32At cutBs 2) hTgtM hOutM
  have hNoBv := bv64_nodesOff_eq (word32At bvpBs 2) hNV
  have hLim0 := bv64_add_lit1 (bv64_u32_toNat (word32At cutBs 0)) (mc_succ_lt_u64 hPiM)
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
  have hB := mc_le_lt_u64 hiLe hLaneM; have hiN := bv64_ofNat_toNat_lt hB.1
  refine ⟨fun hDone => ?_, fun hCont => ?_⟩
  · have hGe := bv64_ule_true_iff.mp hDone; rw [hiN, bv64_u32_toNat] at hGe
    exact hQ 1#64 fun _ k hk => hPrev k (Nat.lt_of_lt_of_le hk hGe)
  · have hiLt := bv64_ule_false_iff.mp hCont; rw [hiN, bv64_u32_toNat] at hiLt
    have hNext := bv64_ofNat_add_lit i 1 hB.2
    have hMAdd := Nat.add_lt_add_left hiLt offL.toNat
    have hMidx := bv64_add_eq (a := offL) rfl hiN (Nat.lt_trans hMAdd hW64L)
    refine hRdW.step (idx := .var _) hMidx (rd_step_of_mul4 hMAdd hWL) ?_; qbe_dsimp
    let tl := word32At witBs (offL.toNat + i)
    refine ⟨fun hUn => ?_, fun _ => ?_⟩
    · have hEqUn := link_bv64_eq_unmapped (of_decide_eq_true hUn)
      refine hlt (nLane - (i + 1)) _ m (rem_dec hiLt)
        ⟨rfl, i + 1, hiLt, rfl, hNext, extend_lt_succ hPrev ?_⟩
      dsimp only [laneMap]; rw [link_readWords_getD hiLt]; intro hNe; exact absurd hEqUn hNe
    · refine ⟨fun hTlLt => ?_, fun _ => hQ 0#64 (fun h => by cases h)⟩
      have hTlCore : tl.toNat < nCore.toNat := by
        have := bv64_ult_true_iff.mp hTlLt; rwa [bv64_u32_toNat] at this
      have h2iLt : offLane + 2 * i < 2 ^ 64 := Nat.lt_of_le_of_lt
        (Nat.add_le_add_left (Nat.mul_le_mul_left 2 (Nat.le_of_lt hiLt)) _) hC64L
      have hIa : ((6 : BitVec 64) + (BitVec.ofNat 64 nTgt <<< (1 : Nat)) +
          BitVec.ofNat 64 nOut + (BitVec.ofNat 64 i <<< (1 : Nat))).toNat = offLane + 2 * i :=
        bv64_add_eq hOffLBv (bv64_shl1_eq hiN (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) h2iLt))
          h2iLt
      refine hRdC.pair hC64 hIa (rd_pair_of_mul4 hiLt hCL) ?_; qbe_dsimp
      let la := word32At cutBs (offLane + 2 * i)
      let lb := word32At cutBs (offLane + 2 * i + 1)
      refine ⟨fun hOkAB => ?_, fun _ => hQ 0#64 (fun h => by cases h)⟩
      have hLim : (BitVec.ofNat 64 nPi + 1 + BitVec.ofNat 64 i).toNat = nPi + 1 + i :=
        bv64_add_eq hLim0 hiN (by
          have hMC : mulCutMaxCount = 268435456 := rfl
          exact Nat.lt_trans (Nat.add_lt_add (Nat.add_lt_add_right hPiM 1)
            (Nat.lt_trans hiLt hLaneM)) (by rw [hMC]; decide))
      qbe_bool_hyp hOkAB; dsimp only [nPi] at hLim; rw [hLim] at hOkAB
      rcases hOkAB with ⟨hLaBnd, hLbBnd⟩
      let ma := mapLaneToBvpLit nPi piToBvp laneMap la
      let mb := mapLaneToBvpLit nPi piToBvp laneMap lb
      refine stepCall (fun (r, ()) m1 => m = m1 ∧ r = BitVec.ofNat 64 ma.toNat)
        (hMap _ m _ X ?_) ?_
      · dsimp only [vals, Arg.val, mapBvpLitSpec]
        refine ⟨witBs, Rw, nLane, by rw [bv64_u32_toNat]; exact la.toNat_lt,
          by rw [bv64_u32_toNat]; exact hPiM, hLaneM,
          by rw [bv64_u32_toNat, bv64_u32_toNat, ← u32_lsr1_toNat]
             exact Nat.lt_trans hLaBnd (Nat.add_lt_add_left hiLt _),
          by rw [bv64_u32_toNat]; exact hWP, hWL, hW64, hmW,
          ⟨rfl, by rw [bv64_u32_toNat, bv64_u32_toNat, u32_ofNat_eq_self]⟩⟩
      · rintro ⟨rA, ⟨⟩⟩ m1 ⟨rfl, rfl⟩
        refine stepCall (fun (r, ()) m2 => m = m2 ∧ r = BitVec.ofNat 64 mb.toNat)
          (hMap _ m _ X ?_) ?_
        · dsimp only [vals, Arg.val, mapBvpLitSpec]
          refine ⟨witBs, Rw, nLane, by rw [bv64_u32_toNat]; exact lb.toNat_lt,
            by rw [bv64_u32_toNat]; exact hPiM, hLaneM,
            by rw [bv64_u32_toNat, bv64_u32_toNat, ← u32_lsr1_toNat]
               exact Nat.lt_trans hLbBnd (Nat.add_lt_add_left hiLt _),
            by rw [bv64_u32_toNat]; exact hWP, hWL, hW64, hmW,
            ⟨rfl, by rw [bv64_u32_toNat, bv64_u32_toNat, u32_ofNat_eq_self]⟩⟩
        · rintro ⟨rB, ⟨⟩⟩ m2 ⟨rfl, rfl⟩; qbe_dsimp
          refine ⟨fun hMOk => ?_, fun _ => hQ 0#64 (fun h => by cases h)⟩
          qbe_bool_hyp hMOk
          have hMaNe := link_bv64_ne_unmapped hMOk.1; have hMbNe := link_bv64_ne_unmapped hMOk.2
          refine stepCall (fun (rgm, ()) m3 => m = m3 ∧
              rgm = BitVec.ofNat 64
                (if bvpGateMatch bvpBs nodesOff nCore.toNat ma mb tl then 1 else 0))
            (hGm _ m _ X ?_) ?_
          · dsimp only [vals, Arg.val, bvpGateMatchSpec]
            refine ⟨bvpBs, Rb, by rw [bv64_u32_toNat]; exact ma.toNat_lt,
              by rw [bv64_u32_toNat]; exact mb.toNat_lt, by rw [bv64_u32_toNat]; exact tl.toNat_lt,
              hNC, by rw [hNoBv]; exact hBL, hB64, hmB, ⟨rfl, ?_⟩⟩
            simp only [hNoBv, bv64_u32_toNat, u32_ofNat_eq_self]; rfl
          · rintro ⟨rgm, ⟨⟩⟩ m3 ⟨rfl, rfl⟩; qbe_dsimp
            refine ⟨fun hGmOk => ?_, fun _ => hQ 0#64 (fun h => by cases h)⟩
            have hGmTrue : bvpGateMatch bvpBs nodesOff nCore.toNat ma mb tl = true := by
              have h1 := of_decide_eq_true hGmOk
              cases hg : bvpGateMatch bvpBs nodesOff nCore.toNat ma mb tl
              · simp [hg] at h1
              · rfl
            refine hlt (nLane - (i + 1)) _ m (rem_dec hiLt)
              ⟨rfl, i + 1, hiLt, rfl, hNext, extend_lt_succ hPrev ?_⟩
            have hG : (readAndPairs cutBs offLane nLane).getD i (0, 0) = (la, lb) :=
              link_readAndPairs_getD hiLt
            simp only [Array.getD] at hG; dsimp only [laneMap]
            rw [link_readWords_getD hiLt]; intro _; rw [hG]
            exact ⟨hTlCore, hLaBnd, hLbBnd, hMaNe, hMbNe, hGmTrue⟩

private theorem lane_outs_bo_arith {sl side nN no j len : Nat} (_hSL1 : 1 ≤ sl)
    (_hSLM : sl ≤ mulCutLinkMaxSliceLen) (hSide : side ≤ 1) (hNMin : 2 + (2 * (sl - 1) + 2) ≤ nN)
    (hNN : nN < mulCutMaxCount) (hj : j < sl) (hBL : 4 * (no + 5 * nN) ≤ len)
    (hB64 : len ≤ 2 ^ 64) :
    let nc := nN - (2 * (sl - 1) + 2)
    let bo := if side == 0 then nc else nc + (sl - 1)
    nc < nN ∧ nc + (sl - 1) < 2 ^ 64 ∧ bo < nN ∧
    no + 5 * nc + 2 + side < 2 ^ 64 ∧ 4 * (no + 5 * nc + 2 + side) + 4 ≤ len ∧
    no + 5 * bo + 3 < 2 ^ 64 ∧
    (j ≠ 0 → 1 ≤ j ∧ bo + (j - 1) < 2 ^ 64 ∧ bo + (j - 1) = bo + j - 1 ∧ bo + j - 1 < nN ∧
      no + 5 * (bo + j - 1) + 2 < 2 ^ 64) := by
  have : mulCutMaxCount = 268435456 := rfl; have : mulCutLinkMaxSliceLen = 128 := rfl
  have hLim : no + 5 * nN < 2 ^ 64 := lt_u64_of_mul4 hBL hB64
  have hNcLt : nN - (2 * (sl - 1) + 2) < nN := by omega
  have hBoLe : (if side == 0 then nN - (2 * (sl - 1) + 2)
      else nN - (2 * (sl - 1) + 2) + (sl - 1)) + (sl - 1) < nN := by
    cases (side == 0)
    · rw [ite_eq_right Bool.false_ne_true]; omega
    · rw [ite_eq_left rfl]; omega
  have hBoLt : (if side == 0 then nN - (2 * (sl - 1) + 2)
      else nN - (2 * (sl - 1) + 2) + (sl - 1)) < nN :=
    Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hBoLe
  refine ⟨hNcLt, by omega, hBoLt, by omega, by omega, by omega, fun hj0 => ?_⟩
  have hj1 : 1 ≤ j := Nat.pos_of_ne_zero hj0
  have hNidLt : (if side == 0 then nN - (2 * (sl - 1) + 2)
      else nN - (2 * (sl - 1) + 2) + (sl - 1)) + (j - 1) < nN :=
    Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.sub_le_sub_right (Nat.le_of_lt hj) 1) _) hBoLe
  have hEq : (if side == 0 then nN - (2 * (sl - 1) + 2)
      else nN - (2 * (sl - 1) + 2) + (sl - 1)) + (j - 1) =
      (if side == 0 then nN - (2 * (sl - 1) + 2)
      else nN - (2 * (sl - 1) + 2) + (sl - 1)) + j - 1 := (Nat.add_sub_assoc hj1 _).symm
  exact ⟨hj1, Nat.lt_trans hNidLt (mc_lt_u64 hNN), hEq, hEq ▸ hNidLt, by omega⟩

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
  have hRdB := rd32Bound_mulCut hRead hmB hB64
  have hRdC := rd32Bound_mulCut hRead hmC hC64
  have hC64L := lt_u64_of_mul4 hCL hC64
  let nPi := (word32At cutBs 0).toNat; let nCut := (word32At cutBs 1).toNat
  let nOut := (word32At cutBs 2).toNat; let nTgt := (word32At cutBs 3).toNat
  let nLane := (word32At cutBs 4).toNat; let offLaneOuts := 6 + 2 * nTgt + nOut + 2 * nLane
  let nVars := (word32At bvpBs 2).toNat; let nNodes := (word32At bvpBs 3).toNat
  let nodesOff := 10 + 2 * nVars; let nCore := nNodes - (2 * (sliceLen - 1) + 2)
  subst hPack
  dsimp only [Func.wp, mulCutLinkCheckLaneOutsFn]; qbe_dsimp
  have hLoM : lo < mulCutMaxCount :=
    Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right _ _) hLoHi) hCutM
  have ⟨hPk64, hPkS, hPkSL, hPkLo⟩ := pack3_arith hLoM hSLM hSide
  have hPkN := bv64_ofNat_toNat_lt hPk64
  have hSideBv : (BitVec.ofNat 64 (lo * 65536 + sliceLen * 2 + side) &&& 1).toNat = side := by
    rw [bv64_and1_toNat, hPkN, hPkS]
  have hSLBv :
      ((BitVec.ofNat 64 (lo * 65536 + sliceLen * 2 + side) >>> (1 : Nat)) &&& 32767).toNat =
      sliceLen := by rw [bv64_and32767_toNat, bv64_lshr_toNat, hPkN, hPkSL]
  have hLoBv : (BitVec.ofNat 64 (lo * 65536 + sliceLen * 2 + side) >>> (16 : Nat)).toNat = lo := by
    rw [bv64_lshr_toNat, hPkN, hPkLo]
  refine hRdC.imm 0 (by decide) (Nat.le_trans (by decide : 4 ≤ 24) h24) <|
    hRdC.imm 2 (by decide) (Nat.le_trans (by decide : 12 ≤ 24) h24) <|
    hRdC.imm 3 (by decide) (Nat.le_trans (by decide : 16 ≤ 24) h24) <|
    hRdC.imm 4 (by decide) (Nat.le_trans (by decide : 20 ≤ 24) h24) ?_
  qbe_dsimp
  refine hRdB.imm 2 (by decide) (Nat.le_trans (by decide : 12 ≤ 32) h32) <|
    hRdB.imm 3 (by decide) (Nat.le_trans (by decide : 16 ≤ 32) h32) ?_
  qbe_dsimp
  have hOffLoBv := bv64_offLaneOuts_eq (word32At cutBs 3) (word32At cutBs 2) (word32At cutBs 4)
    hTgtM hOutM hLaneM
  have hNoBv := bv64_nodesOff_eq (word32At bvpBs 2) hNV
  let slBv := (BitVec.ofNat 64 (lo * 65536 + sliceLen * 2 + side) >>> (1 : Nat)) &&& 32767
  have ⟨hSm1, _, hNCBv⟩ := bv64_tail_core_eq (word32At bvpBs 3) hSLBv hSL1 hSLM hNMin
  have hLimBv : (BitVec.ofNat 64 nPi + 1 + BitVec.ofNat 64 nLane).toNat = nPi + 1 + nLane :=
    bv64_add_eq (bv64_add_lit1 (bv64_u32_toNat (word32At cutBs 0)) (mc_succ_lt_u64 hPiM))
      (bv64_u32_toNat (word32At cutBs 4))
      (by have hMC : mulCutMaxCount = 268435456 := rfl
          exact Nat.lt_trans (Nat.add_lt_add (Nat.add_lt_add_right hPiM 1) hLaneM)
            (by rw [hMC]; decide))
  let ncBv := BitVec.ofNat 64 nNodes - (((slBv - 1) <<< (1 : Nat)) + 2)
  have hSLMC : sliceLen < mulCutMaxCount :=
    Nat.lt_of_le_of_lt hSLM (by decide : mulCutLinkMaxSliceLen < mulCutMaxCount)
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
  have hB := mc_le_lt_u64 hjLe hSLMC; have hjN := bv64_ofNat_toNat_lt hB.1
  refine ⟨fun hDone => ?_, fun hCont => ?_⟩
  · have hGe := bv64_ule_true_iff.mp hDone; rw [hjN, hSLBv] at hGe
    exact hQ 1#64 fun _ k hk => hPrev k (Nat.lt_of_lt_of_le hk hGe)
  · have hjLt := bv64_ule_false_iff.mp hCont; rw [hjN, hSLBv] at hjLt
    have hNext := bv64_ofNat_add_lit j 1 hB.2
    have hLoJLt : lo + j < nCut := Nat.lt_of_lt_of_le (Nat.add_lt_add_left hjLt lo) hLoHi
    have hCAdd := Nat.add_lt_add_left hLoJLt offLaneOuts
    have hCi : ((6 : BitVec 64) + (BitVec.ofNat 64 nTgt <<< (1 : Nat)) +
        BitVec.ofNat 64 nOut + (BitVec.ofNat 64 nLane <<< (1 : Nat)) +
        ((BitVec.ofNat 64 (lo * 65536 + sliceLen * 2 + side) >>> (16 : Nat)) +
          BitVec.ofNat 64 j)).toNat = offLaneOuts + (lo + j) :=
      bv64_add_eq hOffLoBv (bv64_add_eq hLoBv hjN (Nat.lt_trans hLoJLt (mc_lt_u64 hCutM)))
        (Nat.lt_trans hCAdd hC64L)
    refine hRdC.step (idx := .var _) hCi (rd_step_of_mul4 hCAdd hCL) ?_; qbe_dsimp
    let ol := word32At cutBs (offLaneOuts + (lo + j))
    refine ⟨fun hInB => ?_, fun _ => hQ 0#64 (fun h => by cases h)⟩
    have hOlBnd : (ol >>> 1).toNat < nPi + 1 + nLane := by
      have := bv64_ult_true_iff.mp hInB; rwa [bv64_lshr1_u32_toNat, hLimBv] at this
    let mo := mapLaneToBvpLit nPi piToBvp laneMap ol
    refine stepCall (fun (r, ()) m1 => m = m1 ∧ r = BitVec.ofNat 64 mo.toNat)
      (hMap _ m _ X ?_) ?_
    · dsimp only [vals, Arg.val, mapBvpLitSpec]
      refine ⟨witBs, Rw, nLane, by rw [bv64_u32_toNat]; exact ol.toNat_lt,
        by rw [bv64_u32_toNat]; exact hPiM, hLaneM,
        by rw [bv64_u32_toNat, bv64_u32_toNat, ← u32_lsr1_toNat]; exact hOlBnd,
        by rw [bv64_u32_toNat]; exact hWP, hWL, hW64, hmW,
        ⟨rfl, by rw [bv64_u32_toNat, bv64_u32_toNat, u32_ofNat_eq_self]⟩⟩
    · rintro ⟨rM, ⟨⟩⟩ m1 ⟨rfl, rfl⟩; qbe_dsimp
      refine ⟨fun hMOk => ?_, fun _ => hQ 0#64 (fun h => by cases h)⟩
      have hMoNe := link_bv64_ne_unmapped (of_decide_eq_true hMOk)
      have ⟨_, hNcSl64, hBoLt, hPw64, hPwB, hPb364, hJNeA⟩ :=
        lane_outs_bo_arith hSL1 hSLM hSide hNMin hNN hjLt hBL hB64
      have hBaseOut :
          (if decide ((BitVec.ofNat 64 (lo * 65536 + sliceLen * 2 + side) &&& 1) = 0)
           then ncBv else ncBv + (slBv - 1)).toNat =
          (if side == 0 then nCore else nCore + (sliceLen - 1)) := by
        by_cases hs0 : side = 0
        · subst hs0
          have hBv0 : (BitVec.ofNat 64 (lo * 65536 + sliceLen * 2 + 0) &&& 1) = 0 :=
            BitVec.eq_of_toNat_eq (by rw [hSideBv]; rfl)
          rw [ite_eq_left (decide_eq_true hBv0), ite_eq_left (beq_self_eq_true 0)]; exact hNCBv
        · have hBvNe : (BitVec.ofNat 64 (lo * 65536 + sliceLen * 2 + side) &&& 1) ≠ 0 := fun h =>
            hs0 (by have := congrArg BitVec.toNat h; rwa [hSideBv] at this)
          rw [ite_eq_right (by rw [decide_eq_false hBvNe]; decide),
            ite_eq_right (by rw [beq_eq_false_iff_ne.mpr hs0]; decide)]
          exact bv64_add_eq hNCBv hSm1 hNcSl64
      refine ⟨fun hLen1 => ?_, fun hLenNe1 => ?_⟩
      · have hSL1Eq : sliceLen = 1 := by
          have ht := congrArg BitVec.toNat (of_decide_eq_true hLen1); rwa [hSLBv] at ht
        have hPw : ((10 : BitVec 64) + (BitVec.ofNat 64 nVars <<< (1 : Nat)) +
            ((ncBv <<< (2 : Nat)) + ncBv) + 2 +
            (BitVec.ofNat 64 (lo * 65536 + sliceLen * 2 + side) &&& 1)).toNat =
            nodesOff + 5 * nCore + 2 + side :=
          bv64_add_eq (bv64_node5_c hNoBv hNCBv (c := 2)
            (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hPw64)) hSideBv hPw64
        refine hRdB.step (idx := .var _) hPw hPwB ?_; qbe_dsimp
        refine ⟨fun hEq1 => ?_, fun _ => hQ 0#64 (fun h => by cases h)⟩
        have hMoEq : mo.toNat = bvpOutNode bvpBs nodesOff nCore sliceLen side j := by
          have ht := congrArg BitVec.toNat (of_decide_eq_true hEq1)
          rw [bv64_u32_toNat, bv64_u32_toNat] at ht
          unfold bvpOutNode; simp only [hSL1Eq, beq_self_eq_true, ↓reduceIte]; exact ht
        exact hlt (sliceLen - (j + 1)) _ m (rem_dec hjLt) ⟨rfl, j + 1, hjLt, rfl, hNext,
          extend_lt_succ hPrev (by rw [link_readWords_getD hLoJLt]; exact ⟨hOlBnd, hMoNe, hMoEq⟩)⟩
      · have hSLNe1 : sliceLen ≠ 1 := fun h =>
          of_decide_eq_false hLenNe1 (BitVec.eq_of_toNat_eq (by rw [hSLBv, h]; rfl))
        refine ⟨fun hJ0 => ?_, fun hJNe0 => ?_⟩
        · have hj0 : j = 0 := by
            have ht := congrArg BitVec.toNat (of_decide_eq_true hJ0); rwa [hjN] at ht
          let boBv :=
            if decide ((BitVec.ofNat 64 (lo * 65536 + sliceLen * 2 + side) &&& 1) = 0)
            then ncBv else ncBv + (slBv - 1)
          have hPb3 := bv64_node5_c hNoBv (x := boBv) (c := 3) hBaseOut hPb364
          refine hRdB.step (idx := .var _) hPb3
            (rd_node_off_of_mul4 hBoLt (by decide) hBL) ?_; qbe_dsimp
          refine ⟨fun hEq0 => ?_, fun _ => hQ 0#64 (fun h => by cases h)⟩
          have hMoEq : mo.toNat = bvpOutNode bvpBs nodesOff nCore sliceLen side j := by
            have ht := congrArg BitVec.toNat (of_decide_eq_true hEq0)
            rw [bv64_u32_toNat, bv64_u32_toNat] at ht; unfold bvpOutNode
            simp only [beq_eq_false_iff_ne.mpr hSLNe1, Bool.false_eq_true, ↓reduceIte, hj0,
              beq_self_eq_true]; exact ht
          exact hlt (sliceLen - (j + 1)) _ m (rem_dec hjLt) ⟨rfl, j + 1, hjLt, rfl, hNext,
            extend_lt_succ hPrev (by rw [link_readWords_getD hLoJLt]; exact ⟨hOlBnd, hMoNe, hMoEq⟩)⟩
        · have hjPos : j ≠ 0 := fun h =>
            of_decide_eq_false hJNe0 (BitVec.eq_of_toNat_eq (by rw [hjN, h]; rfl))
          have ⟨hj1, hNid64, hNidEq, hNidLt, hPn264⟩ := hJNeA hjPos
          let nidBv :=
            (if decide ((BitVec.ofNat 64 (lo * 65536 + sliceLen * 2 + side) &&& 1) = 0)
             then ncBv else ncBv + (slBv - 1)) + (BitVec.ofNat 64 j - 1)
          have hNid : nidBv.toNat =
              (if side == 0 then nCore else nCore + (sliceLen - 1)) + j - 1 :=
            (bv64_add_eq hBaseOut (bv64_sub_lit1 hjN hj1) hNid64).trans hNidEq
          have hPn2 := bv64_node5_c hNoBv (x := nidBv) (c := 2) hNid hPn264
          refine hRdB.step (idx := .var _) hPn2
            (rd_node_off_of_mul4 hNidLt (by decide) hBL) ?_; qbe_dsimp
          refine ⟨fun hEqN => ?_, fun _ => hQ 0#64 (fun h => by cases h)⟩
          have hMoEq : mo.toNat = bvpOutNode bvpBs nodesOff nCore sliceLen side j := by
            have ht := congrArg BitVec.toNat (of_decide_eq_true hEqN)
            rw [bv64_u32_toNat, bv64_u32_toNat] at ht; unfold bvpOutNode
            simp only [beq_eq_false_iff_ne.mpr hSLNe1, beq_eq_false_iff_ne.mpr hjPos,
              Bool.false_eq_true, ↓reduceIte]; exact ht
          exact hlt (sliceLen - (j + 1)) _ m (rem_dec hjLt) ⟨rfl, j + 1, hjLt, rfl, hNext,
            extend_lt_succ hPrev (by rw [link_readWords_getD hLoJLt]; exact ⟨hOlBnd, hMoNe, hMoEq⟩)⟩

private theorem one_lane_bounds {wc nV nP nLG nLI nN sl bl gl il wl : Nat}
    (hNN : nN < mulCutMaxCount) (_hNMin : 2 + (2 * (sl - 1) + 2) ≤ nN)
    (hBL : bl = 4 * (10 + 2 * nV + 5 * nN))
    (hWL : 4 * (wc + nV + nP + nLG + nLI) ≤ wl) (hW64 : wl ≤ 2 ^ 64)
    {offLG offLI nCut : Nat} (hGL : 4 * (offLG + 2 * nLG + nCut) ≤ gl)
    (hIL : 4 * (offLI + 2 * nLI + nCut) ≤ il) :
    let nc := nN - (2 * (sl - 1) + 2)
    wc + nV < 2 ^ 64 ∧ wc + nV + nP < 2 ^ 64 ∧ wc + nV + nP + nLG < 2 ^ 64 ∧
    nc < mulCutMaxCount ∧ 4 * (10 + 2 * nV + 5 * nc) ≤ bl ∧ 4 * (10 + 2 * nV + 5 * nN) ≤ bl ∧
    4 * (wc + nV) ≤ wl ∧ 4 * (wc + nV + nP) ≤ wl ∧ 4 * (wc + nV + nP + nLG) ≤ wl ∧
    4 * (wc + nV + nP + nLG + nLI) ≤ wl ∧ 4 * (offLG + 2 * nLG) ≤ gl ∧
    4 * (offLI + 2 * nLI) ≤ il := by
  have hWLim : wc + nV + nP + nLG + nLI < 2 ^ 64 := lt_u64_of_mul4 hWL hW64
  have hNcLe : nN - (2 * (sl - 1) + 2) ≤ nN := Nat.sub_le _ _
  have h1 : wc + nV + nP + nLG < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hWLim
  have h2 : wc + nV + nP < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) h1
  exact ⟨Nat.lt_of_le_of_lt (Nat.le_add_right _ _) h2, h2, h1, Nat.lt_of_le_of_lt hNcLe hNN,
    by rw [hBL]; exact Nat.mul_le_mul_left 4 (Nat.add_le_add_left (Nat.mul_le_mul_left 5 hNcLe) _),
    Nat.le_of_eq hBL.symm,
    Nat.le_trans (Nat.mul_le_mul_left 4 (Nat.le_trans (Nat.le_add_right _ _)
      (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))) hWL,
    Nat.le_trans (Nat.mul_le_mul_left 4 (Nat.le_trans (Nat.le_add_right _ _)
      (Nat.le_add_right _ _))) hWL,
    Nat.le_trans (Nat.mul_le_mul_left 4 (Nat.le_add_right _ _)) hWL, hWL,
    Nat.le_trans (Nat.mul_le_mul_left 4 (Nat.le_add_right _ _)) hGL,
    Nat.le_trans (Nat.mul_le_mul_left 4 (Nat.le_add_right _ _)) hIL⟩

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
  have hRdB := rd32Bound_mulCut hRead hmB hB64
  have hRdG := rd32Bound_mulCut hRead hmG hG64
  rcases hBvpVal with ⟨_, _, h32, _, _, _, hNV, hNN, _, _, _, _, hNMin, _, hBLen, _⟩
  let nPi := (word32At goldBs 0).toNat; let nCut := (word32At goldBs 1).toNat
  let nOutG := (word32At goldBs 2).toNat; let nTgtG := (word32At goldBs 3).toNat
  let nLaneG := (word32At goldBs 4).toNat; let nOutI := (word32At implBs 2).toNat
  let nTgtI := (word32At implBs 3).toNat; let nLaneI := (word32At implBs 4).toNat
  let nVars := (word32At bvpBs 2).toNat; let nNodes := (word32At bvpBs 3).toNat
  let nCore := nNodes - (2 * (sliceLen - 1) + 2)
  let offLaneG := 6 + 2 * nTgtG + nOutG; let offLaneOutsG := offLaneG + 2 * nLaneG
  let offLaneI := 6 + 2 * nTgtI + nOutI; let offLaneOutsI := offLaneI + 2 * nLaneI
  subst hPack
  dsimp only [Func.wp, mulCutLinkCheckOneLaneFn]; qbe_dsimp
  have hLoM : lo < mulCutMaxCount :=
    Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right _ _) hLoHi) hCutM
  have ⟨hPk64, hPkLo, hPkSL, hSl2_16, hPkG64, hPkI64⟩ := pack2_arith hLoM hSLM
  have hPkN := bv64_ofNat_toNat_lt hPk64
  have hLoBv : (BitVec.ofNat 64 (lo * 65536 + sliceLen) >>> (16 : Nat)).toNat = lo := by
    rw [bv64_lshr_toNat, hPkN, hPkLo]
  have hSLBv : (BitVec.ofNat 64 (lo * 65536 + sliceLen) &&& 65535).toNat = sliceLen := by
    rw [bv64_and65535_toNat, hPkN, hPkSL]
  refine hRdB.imm 2 (by decide) (Nat.le_trans (by decide : 12 ≤ 32) h32) <|
    hRdB.imm 3 (by decide) (Nat.le_trans (by decide : 16 ≤ 32) h32) ?_
  qbe_dsimp
  refine hRdG.imm 0 (by decide) (Nat.le_trans (by decide : 4 ≤ 24) h24G) <|
    hRdG.imm 4 (by decide) (Nat.le_trans (by decide : 20 ≤ 24) h24G) ?_
  qbe_dsimp
  let slBv := BitVec.ofNat 64 (lo * 65536 + sliceLen) &&& 65535
  have ⟨_, _, hNCBv⟩ := bv64_tail_core_eq (word32At bvpBs 3) hSLBv hSL1 hSLM hNMin
  have ⟨hWC1, hWC2, hWC3, hNCM, hBLc, hBLn, hWV, hWP, hWLG, hWLI, hGLg, hILg⟩ :=
    one_lane_bounds hNN hNMin hBLen hWL hW64 hGL hIL
  have hOffP := bv64_add_eq (a := witCur) rfl (bv64_u32_toNat (word32At bvpBs 2)) hWC1
  have hOffMG := bv64_add_eq hOffP (bv64_u32_toNat (word32At goldBs 0)) hWC2
  have hOffMI := bv64_add_eq hOffMG (bv64_u32_toNat (word32At goldBs 4)) hWC3
  let varToPi := readWords witBs witCur.toNat nVars
  let piToBvp := readWords witBs (witCur.toNat + nVars) nPi
  let laneGToBvp := readWords witBs (witCur.toNat + nVars + nPi) nLaneG
  let laneIToBvp := readWords witBs (witCur.toNat + nVars + nPi + nLaneG) nLaneI
  refine stepCall (fun (rp, ()) m1 => m = m1 ∧
      (rp = 1#64 → BvpPiMapOk bvpBs nPi nVars nCore varToPi piToBvp))
    (hPi _ m _ X ?_) ?_
  · dsimp only [vals, Arg.val]
    exact ⟨bvpBs, witBs, Rb, Rw, h32, hNV, by rw [bv64_u32_toNat]; exact hPiM,
      by rw [hNCBv]; exact hNCM, by rw [hNCBv]; exact hBLc, hB64, hWV,
      by rw [hOffP, bv64_u32_toNat]; exact hWP, hW64, hmB, hmW,
      fun rc hrc => ⟨rfl, by rw [hOffP, bv64_u32_toNat, hNCBv] at hrc; exact hrc⟩⟩
  · rintro ⟨rp, ⟨⟩⟩ m1 ⟨rfl, hRp⟩; qbe_dsimp
    refine ⟨fun hRp1 => ?_, fun _ => hQ 0#64 (fun h => by cases h)⟩
    have hPiOk := hRp (of_decide_eq_true hRp1)
    refine stepCall (fun (rgg, ()) m2 => m = m2 ∧
        (rgg = 1#64 → LaneGatesBody bvpBs goldBs witBs (witCur.toNat + nVars)
          (witCur.toNat + nVars + nPi) nCore))
      (hLg _ m _ X ?_) ?_
    · dsimp only [vals, Arg.val]
      exact ⟨bvpBs, goldBs, witBs, Rb, Rg, Rw, h32, h24G, hPiM, hOutG, hTgtG, hLaneG, hNV,
        by rw [hNCBv]; exact hNCM, by rw [hNCBv]; exact hBLc, hB64, hGLg, hG64,
        by rw [hOffP]; exact hWP, by rw [hOffMG]; exact hWLG, hW64, hmB, hmG, hmW,
        fun rc hrc => ⟨rfl, by rw [hOffP, hOffMG, hNCBv] at hrc; exact hrc⟩⟩
    · rintro ⟨rgg, ⟨⟩⟩ m2 ⟨rfl, hRgg⟩; qbe_dsimp
      refine ⟨fun hRgg1 => ?_, fun _ => hQ 0#64 (fun h => by cases h)⟩
      have hGGates := hRgg (of_decide_eq_true hRgg1)
      have hPkG : (((BitVec.ofNat 64 (lo * 65536 + sliceLen) >>> (16 : Nat)) <<< (16 : Nat)) |||
          (slBv <<< (1 : Nat))) = BitVec.ofNat 64 (lo * 65536 + sliceLen * 2 + 0) := by
        have hL : (BitVec.ofNat 64 (lo * 65536 + sliceLen) >>> (16 : Nat)) = BitVec.ofNat 64 lo :=
          BitVec.eq_of_toNat_eq (by rw [hLoBv, bv64_ofNat_toNat_lt (mc_lt_u64 hLoM)])
        have hS : (slBv <<< (1 : Nat)) = BitVec.ofNat 64 (sliceLen * 2) :=
          BitVec.eq_of_toNat_eq (by
            rw [bv64_shl1_eq hSLBv (Nat.lt_trans (Nat.mul_comm 2 sliceLen ▸ hSl2_16) (by decide)),
              Nat.mul_comm, bv64_ofNat_toNat_lt (Nat.lt_trans hSl2_16 (by decide))])
        rw [hL, hS, bv64_pack_or_shl (hi := lo) (lo := sliceLen * 2) (k := 16) hSl2_16 hPkG64,
          Nat.add_zero]
      refine stepCall (fun (rgo, ()) m3 => m = m3 ∧
          (rgo = 1#64 → LaneOutsBody bvpBs goldBs witBs (witCur.toNat + nVars)
            (witCur.toNat + nVars + nPi) lo sliceLen 0))
        (hLo _ m _ X ?_) ?_
      · dsimp only [vals, Arg.val]
        exact ⟨bvpBs, goldBs, witBs, Rb, Rg, Rw, lo, sliceLen, 0,
          hSL1, hSLM, Nat.zero_le 1, hLoHi, hPkG, h32, h24G,
          hPiM, hCutM, hOutG, hTgtG, hLaneG, hNV, hNN, hNMin,
          hBLn, hB64, hGL, hG64, by rw [hOffP]; exact hWP, by rw [hOffMG]; exact hWLG, hW64,
          hmB, hmG, hmW, fun rc hrc => ⟨rfl, by rw [hOffP, hOffMG] at hrc; exact hrc⟩⟩
      · rintro ⟨rgo, ⟨⟩⟩ m3 ⟨rfl, hRgo⟩; qbe_dsimp
        refine ⟨fun hRgo1 => ?_, fun _ => hQ 0#64 (fun h => by cases h)⟩
        have hGOuts := hRgo (of_decide_eq_true hRgo1)
        refine stepCall (fun (rig, ()) m4 => m = m4 ∧
            (rig = 1#64 → LaneGatesBody bvpBs implBs witBs (witCur.toNat + nVars)
              (witCur.toNat + nVars + nPi + nLaneG) nCore))
          (hLg _ m _ X ?_) ?_
        · dsimp only [vals, Arg.val]
          exact ⟨bvpBs, implBs, witBs, Rb, Ri, Rw, h32, h24I,
            by rw [hIPi]; exact hPiM, hOutI, hTgtI, hLaneI, hNV, by rw [hNCBv]; exact hNCM,
            by rw [hNCBv]; exact hBLc, hB64, hILg, hI64,
            by rw [hOffP, hIPi]; exact hWP, by rw [hOffMI]; exact hWLI, hW64, hmB, hmI, hmW,
            fun rc hrc => ⟨rfl, by rw [hOffP, hOffMI, hNCBv] at hrc; exact hrc⟩⟩
        · rintro ⟨rig, ⟨⟩⟩ m4 ⟨rfl, hRig⟩; qbe_dsimp
          refine ⟨fun hRig1 => ?_, fun _ => hQ 0#64 (fun h => by cases h)⟩
          have hIGates := hRig (of_decide_eq_true hRig1)
          have hPkI : ((((BitVec.ofNat 64 (lo * 65536 + sliceLen) >>> (16 : Nat)) <<<
              (16 : Nat)) ||| (slBv <<< (1 : Nat))) ||| 1) =
              BitVec.ofNat 64 (lo * 65536 + sliceLen * 2 + 1) := by
            have hEv : lo * 65536 + sliceLen * 2 + 0 = 2 * (lo * 32768 + sliceLen) := by
              rw [Nat.add_zero, Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm 2 lo, Nat.mul_assoc,
                Nat.mul_comm 2 sliceLen]
            rw [hPkG, hEv]
            exact (bv64_even_or_one (n := lo * 32768 + sliceLen) hPkI64).trans
              (congrArg (BitVec.ofNat 64) (by rw [← hEv, Nat.add_zero]))
          refine stepCall (fun (rio, ()) m5 => m = m5 ∧
              (rio = 1#64 → LaneOutsBody bvpBs implBs witBs (witCur.toNat + nVars)
                (witCur.toNat + nVars + nPi + nLaneG) lo sliceLen 1))
            (hLo _ m _ X ?_) ?_
          · dsimp only [vals, Arg.val]
            exact ⟨bvpBs, implBs, witBs, Rb, Ri, Rw, lo, sliceLen, 1,
              hSL1, hSLM, Nat.le_refl 1, by rw [hICut]; exact hLoHi, hPkI, h32, h24I,
              by rw [hIPi]; exact hPiM, by rw [hICut]; exact hCutM, hOutI, hTgtI, hLaneI,
              hNV, hNN, hNMin, hBLn, hB64, by rw [hICut]; exact hIL, hI64,
              by rw [hOffP, hIPi]; exact hWP, by rw [hOffMI]; exact hWLI, hW64, hmB, hmI, hmW,
              fun rc hrc => ⟨rfl, by rw [hOffP, hOffMI] at hrc; exact hrc⟩⟩
          · rintro ⟨rio, ⟨⟩⟩ m5 ⟨rfl, hRio⟩; qbe_dsimp
            refine hQ rio fun h1 => ?_
            have hIOuts := hRio h1
            dsimp only [LaneGatesBody, LaneOutsBody] at hGGates hGOuts hIGates hIOuts
            rw [hIPi] at hIGates hIOuts; rw [hICut] at hIOuts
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
