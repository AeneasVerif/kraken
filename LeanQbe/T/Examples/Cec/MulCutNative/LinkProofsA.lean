/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cec.MulCutNative.LinkProgram
public import LeanQbe.T.Logic.Bytes
public import LeanQbe.T.Examples.Cec.NativeWpProofKit
meta import LeanQbe.T.Examples.Cec.NativeWpProofKit
import LeanQbe.T.Logic.BytesUnaligned
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Rules

/-!
# Read-Only WP Proofs for `MulCutNative` v2 — Part A (`CEC2`, `CutHdr`, `TgtEq`, `Shell`)
  (`LeanQbe.T.Examples.Cec.MulCutNative.LinkProofsA`)

Strictly `<= std3` (`0` `sorry`, `0` warnings) WP specifications and proofs for the first `11`
helper functions of `mulCutLinkFns`, backed by `Cec.NativeWpProofKit` (`Rd32Bound`, `qbe_dsimp`,
`qbe_bool_hyp`, `bytes_slice_at`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cec.MulCutNative

open Std.ExtHashMap
open LeanQbe.T LeanQbe.T.ProofUtil
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Cec.Ref
open LeanQbe.T.Examples.Cec.NativeWpProofKit

public section

/-! ## 1. Shared `readU32Spec`, `rd32Bound_mulCut`, & Word-Array Indexing Helpers -/

/-- Spec for `mul_cut_read_u32(%buf, %idx) -> l`. -/
@[expose] def readU32Spec : Spec [i64, i64] [i64] := fun (buf, idx, ()) m Q _ =>
  ∃ (bs : List UInt8) (R : Mem 64 → Prop),
    4 * idx.toNat + 4 ≤ bs.length ∧ bs.length ≤ 2 ^ 64 ∧
    (bytes buf bs ⋆ R) m ∧
    Q (BitVec.ofNat 64 (word32At bs idx.toNat).toNat, ()) m

/-- Build an `Rd32Bound` cursor for `mul_cut_read_u32` over `(bytes buf bs ⋆ R) m`. -/
theorem rd32Bound_mulCut {Γ : Env} {buf : BitVec 64} {bs : List UInt8}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hRead : ∀ xs m Q X, readU32Spec xs m Q X → Γ "mul_cut_read_u32" [i64, i64] [i64] xs m Q X)
    (hm : (bytes buf bs ⋆ R) m) (hLen64 : bs.length ≤ 2 ^ 64) :
    Rd32Bound Γ "mul_cut_read_u32" (fun bs n => (word32At bs n).toNat) buf bs m :=
  ⟨fun {idx n} hIdx hBnd {_ Q X k} hk =>
    stepCall (fun (v, ()) m1 => m = m1 ∧ v = BitVec.ofNat 64 (word32At bs n).toNat)
      (hRead _ m _ X ⟨bs, R, hIdx ▸ hBnd, hLen64, hm, ⟨rfl, by rw [hIdx]⟩⟩)
      (by rintro ⟨v, ⟨⟩⟩ m1 ⟨rfl, rfl⟩; exact hk)⟩

theorem link_readWords_getD {bs : List UInt8} {off count k : Nat} {d : UInt32}
    (hk : k < count) :
    (readWords bs off count).getD k d = word32At bs (off + k) := by
  unfold readWords; simp [Array.getD, hk]

theorem link_readAndPairs_getD {bs : List UInt8} {off count k : Nat} (hk : k < count) :
    (readAndPairs bs off count).getD k (0, 0) =
      (word32At bs (off + 2 * k), word32At bs (off + 2 * k + 1)) := by
  unfold readAndPairs; simp [Array.getD, hk]

theorem link_bv64_ne_unmapped {w : UInt32} (h : BitVec.ofNat 64 w.toNat ≠ 4294967295) :
    w ≠ mulCutLinkUnmapped := fun heq => by subst heq; exact h rfl

theorem link_bv64_eq_unmapped {w : UInt32} (h : BitVec.ofNat 64 w.toNat = 4294967295) :
    w = mulCutLinkUnmapped :=
  UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq (u32_toNat_eq_of_bv64_eq (by decide) h))

/-- Shared `MulCutProblem` header offset evaluation (`mulCutTotalWords` + `offShell` +
`offShellOuts`). -/
theorem mulCutHeaderOffsets_eq (bs : List UInt8)
    (hCut : (word32At bs 1).toNat < mulCutMaxCount)
    (hOut : (word32At bs 2).toNat < mulCutMaxCount)
    (hTgt : (word32At bs 3).toNat < mulCutMaxCount)
    (hLane : (word32At bs 4).toNat < mulCutMaxCount)
    (hShell : (word32At bs 5).toNat < mulCutMaxCount) :
    let bCut   := BitVec.ofNat 64 (word32At bs 1).toNat
    let bOut   := BitVec.ofNat 64 (word32At bs 2).toNat
    let bTgt   := BitVec.ofNat 64 (word32At bs 3).toNat
    let bLane  := BitVec.ofNat 64 (word32At bs 4).toNat
    let bShell := BitVec.ofNat 64 (word32At bs 5).toNat
    let oLO    := (6 : BitVec 64) + (bTgt <<< (1 : Nat)) + bOut + (bLane <<< (1 : Nat))
    let oSh    := oLO + bCut + bLane
    let oSO    := oSh + (bShell <<< (1 : Nat))
    let tot    := oSO + bOut + bShell
    ((6 : BitVec 64) + (bTgt <<< (1 : Nat)) + bOut).toNat =
      6 + 2 * (word32At bs 3).toNat + (word32At bs 2).toNat ∧
    oLO.toNat = 6 + 2 * (word32At bs 3).toNat + (word32At bs 2).toNat +
      2 * (word32At bs 4).toNat ∧
    oSh.toNat = 6 + 2 * (word32At bs 3).toNat + (word32At bs 2).toNat +
      2 * (word32At bs 4).toNat + (word32At bs 1).toNat + (word32At bs 4).toNat ∧
    oSO.toNat = 6 + 2 * (word32At bs 3).toNat + (word32At bs 2).toNat +
      2 * (word32At bs 4).toNat + (word32At bs 1).toNat + (word32At bs 4).toNat +
      2 * (word32At bs 5).toNat ∧
    (tot <<< (2 : Nat)).toNat = 4 * mulCutTotalWords (word32At bs 1).toNat
      (word32At bs 2).toNat (word32At bs 3).toNat (word32At bs 4).toNat
      (word32At bs 5).toNat := by
  have hMC : mulCutMaxCount = 268435456 := rfl
  have t1 := bv64_u32_toNat (word32At bs 1); have t2 := bv64_u32_toNat (word32At bs 2)
  have t3 := bv64_u32_toNat (word32At bs 3); have t4 := bv64_u32_toNat (word32At bs 4)
  have t5 := bv64_u32_toNat (word32At bs 5)
  dsimp only
  have ht2 : (BitVec.ofNat 64 (word32At bs 3).toNat <<< (1 : Nat)).toNat =
      2 * (word32At bs 3).toNat := by rw [bv64_shl1 _ (by rw [t3]; omega), t3]
  have hl2 : (BitVec.ofNat 64 (word32At bs 4).toNat <<< (1 : Nat)).toNat =
      2 * (word32At bs 4).toNat := by rw [bv64_shl1 _ (by rw [t4]; omega), t4]
  have hs2 : (BitVec.ofNat 64 (word32At bs 5).toNat <<< (1 : Nat)).toNat =
      2 * (word32At bs 5).toNat := by rw [bv64_shl1 _ (by rw [t5]; omega), t5]
  have hw0 : ((6 : BitVec 64) + (BitVec.ofNat 64 (word32At bs 3).toNat <<< (1 : Nat))).toNat =
      6 + 2 * (word32At bs 3).toNat := by
    rw [bv64_add_toNat _ _ (by rw [ht2]; change 6 + _ < _; omega), ht2]; rfl
  have hw1 : ((6 : BitVec 64) + (BitVec.ofNat 64 (word32At bs 3).toNat <<< (1 : Nat)) +
      BitVec.ofNat 64 (word32At bs 2).toNat).toNat =
      6 + 2 * (word32At bs 3).toNat + (word32At bs 2).toNat := by
    rw [bv64_add_toNat _ _ (by rw [hw0, t2]; omega), hw0, t2]
  have hw2 : ((6 : BitVec 64) + (BitVec.ofNat 64 (word32At bs 3).toNat <<< (1 : Nat)) +
      BitVec.ofNat 64 (word32At bs 2).toNat +
      (BitVec.ofNat 64 (word32At bs 4).toNat <<< (1 : Nat))).toNat =
      6 + 2 * (word32At bs 3).toNat + (word32At bs 2).toNat + 2 * (word32At bs 4).toNat := by
    rw [bv64_add_toNat _ _ (by rw [hw1, hl2]; omega), hw1, hl2]
  have hw3 : (((6 : BitVec 64) + (BitVec.ofNat 64 (word32At bs 3).toNat <<< (1 : Nat)) +
      BitVec.ofNat 64 (word32At bs 2).toNat +
      (BitVec.ofNat 64 (word32At bs 4).toNat <<< (1 : Nat))) +
      BitVec.ofNat 64 (word32At bs 1).toNat).toNat =
      6 + 2 * (word32At bs 3).toNat + (word32At bs 2).toNat + 2 * (word32At bs 4).toNat +
        (word32At bs 1).toNat := by
    rw [bv64_add_toNat _ _ (by rw [hw2, t1]; omega), hw2, t1]
  have hw4 : ((((6 : BitVec 64) + (BitVec.ofNat 64 (word32At bs 3).toNat <<< (1 : Nat)) +
      BitVec.ofNat 64 (word32At bs 2).toNat +
      (BitVec.ofNat 64 (word32At bs 4).toNat <<< (1 : Nat))) +
      BitVec.ofNat 64 (word32At bs 1).toNat) +
      BitVec.ofNat 64 (word32At bs 4).toNat).toNat =
      6 + 2 * (word32At bs 3).toNat + (word32At bs 2).toNat + 2 * (word32At bs 4).toNat +
        (word32At bs 1).toNat + (word32At bs 4).toNat := by
    rw [bv64_add_toNat _ _ (by rw [hw3, t4]; omega), hw3, t4]
  have hw5 : (((((6 : BitVec 64) + (BitVec.ofNat 64 (word32At bs 3).toNat <<< (1 : Nat)) +
      BitVec.ofNat 64 (word32At bs 2).toNat +
      (BitVec.ofNat 64 (word32At bs 4).toNat <<< (1 : Nat))) +
      BitVec.ofNat 64 (word32At bs 1).toNat) +
      BitVec.ofNat 64 (word32At bs 4).toNat) +
      (BitVec.ofNat 64 (word32At bs 5).toNat <<< (1 : Nat))).toNat =
      6 + 2 * (word32At bs 3).toNat + (word32At bs 2).toNat + 2 * (word32At bs 4).toNat +
        (word32At bs 1).toNat + (word32At bs 4).toNat + 2 * (word32At bs 5).toNat := by
    rw [bv64_add_toNat _ _ (by rw [hw4, hs2]; omega), hw4, hs2]
  have hw6 : ((((((6 : BitVec 64) + (BitVec.ofNat 64 (word32At bs 3).toNat <<< (1 : Nat)) +
      BitVec.ofNat 64 (word32At bs 2).toNat +
      (BitVec.ofNat 64 (word32At bs 4).toNat <<< (1 : Nat))) +
      BitVec.ofNat 64 (word32At bs 1).toNat) +
      BitVec.ofNat 64 (word32At bs 4).toNat) +
      (BitVec.ofNat 64 (word32At bs 5).toNat <<< (1 : Nat))) +
      BitVec.ofNat 64 (word32At bs 2).toNat).toNat =
      6 + 2 * (word32At bs 3).toNat + (word32At bs 2).toNat + 2 * (word32At bs 4).toNat +
        (word32At bs 1).toNat + (word32At bs 4).toNat + 2 * (word32At bs 5).toNat +
        (word32At bs 2).toNat := by
    rw [bv64_add_toNat _ _ (by rw [hw5, t2]; omega), hw5, t2]
  have hw7 : (((((((6 : BitVec 64) + (BitVec.ofNat 64 (word32At bs 3).toNat <<< (1 : Nat)) +
      BitVec.ofNat 64 (word32At bs 2).toNat +
      (BitVec.ofNat 64 (word32At bs 4).toNat <<< (1 : Nat))) +
      BitVec.ofNat 64 (word32At bs 1).toNat) +
      BitVec.ofNat 64 (word32At bs 4).toNat) +
      (BitVec.ofNat 64 (word32At bs 5).toNat <<< (1 : Nat))) +
      BitVec.ofNat 64 (word32At bs 2).toNat) +
      BitVec.ofNat 64 (word32At bs 5).toNat).toNat =
      mulCutTotalWords (word32At bs 1).toNat (word32At bs 2).toNat (word32At bs 3).toNat
        (word32At bs 4).toNat (word32At bs 5).toNat := by
    rw [bv64_add_toNat _ _ (by rw [hw6, t5]; omega), hw6, t5]; rfl
  have hw8 : ((((((((6 : BitVec 64) + (BitVec.ofNat 64 (word32At bs 3).toNat <<< (1 : Nat)) +
      BitVec.ofNat 64 (word32At bs 2).toNat +
      (BitVec.ofNat 64 (word32At bs 4).toNat <<< (1 : Nat))) +
      BitVec.ofNat 64 (word32At bs 1).toNat) +
      BitVec.ofNat 64 (word32At bs 4).toNat) +
      (BitVec.ofNat 64 (word32At bs 5).toNat <<< (1 : Nat))) +
      BitVec.ofNat 64 (word32At bs 2).toNat) +
      BitVec.ofNat 64 (word32At bs 5).toNat) <<< (2 : Nat)).toNat =
      4 * mulCutTotalWords (word32At bs 1).toNat (word32At bs 2).toNat (word32At bs 3).toNat
        (word32At bs 4).toNat (word32At bs 5).toNat := by
    rw [bv64_shl2 _ (by rw [hw7]; unfold mulCutTotalWords; omega), hw7]
  exact ⟨hw1, hw2, hw4, hw5, hw8⟩

/-! ## 2. Function Specifications (Part A: 11 Functions) -/

def checkCec2GatesSpec : Spec [i64, i64, i64] [i64] := fun (buf, nPi, nGates, ()) m Q _ =>
  ∃ (bs : List UInt8) (R : Mem 64 → Prop),
    nPi.toNat < cecMaxNodes ∧ nGates.toNat < cecMaxNodes ∧
    4 * (5 + 2 * nGates.toNat) ≤ bs.length ∧ bs.length ≤ 2 ^ 64 ∧
    (bytes buf bs ⋆ R) m ∧
    ∀ rc : BitVec 64,
      (rc = 1#64 → ∀ g < nGates.toNat,
        ((word32At bs (5 + 2 * g)) >>> 1).toNat < nPi.toNat + 1 + g ∧
        ((word32At bs (5 + 2 * g + 1)) >>> 1).toNat < nPi.toNat + 1 + g) →
      Q (rc, ()) m

def checkCec2OutsSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (buf, offOuts, nOut, origLen, ()) m Q _ =>
    ∃ (bs : List UInt8) (R : Mem 64 → Prop),
      nOut.toNat ≤ cecMaxOut ∧
      4 * (offOuts.toNat + 2 * nOut.toNat) ≤ bs.length ∧ bs.length ≤ 2 ^ 64 ∧
      (bytes buf bs ⋆ R) m ∧
      ∀ rc : BitVec 64,
        (rc = 1#64 → ∀ o < nOut.toNat,
          ((word32At bs (offOuts.toNat + 2 * o)) >>> 1).toNat < origLen.toNat ∧
          ((word32At bs (offOuts.toNat + 2 * o + 1)) >>> 1).toNat < origLen.toNat) →
        Q (rc, ()) m

@[expose] def checkCec2Spec : Spec [i64, i64] [i64] := fun (buf, len, ()) m Q _ =>
  ∃ (bs : List UInt8) (R : Mem 64 → Prop),
    len.toNat = bs.length ∧ bs.length ≤ 2 ^ 64 ∧
    (bytes buf bs ⋆ R) m ∧
    ∀ rc : BitVec 64, (rc = 1#64 → cec2ValidBs bs) → Q (rc, ()) m

@[expose] def checkCutHdrSpec : Spec [i64, i64] [i64] := fun (buf, len, ()) m Q _ =>
  ∃ (bs : List UInt8) (R : Mem 64 → Prop),
    len.toNat = bs.length ∧ bs.length ≤ 2 ^ 64 ∧
    (bytes buf bs ⋆ R) m ∧
    ∀ rc : BitVec 64,
      (rc = 1#64 → ∃ p : MulCutProblem,
        parseMulCutProblem bs = some p ∧
        p.nPi = (word32At bs 0).toNat ∧ p.nCut = (word32At bs 1).toNat ∧
        p.nOut = (word32At bs 2).toNat ∧ p.tgt.nodes.size = (word32At bs 3).toNat ∧
        p.lanes.nodes.size = (word32At bs 4).toNat ∧ p.shell.nodes.size = (word32At bs 5).toNat ∧
        p.nPi < mulCutMaxCount ∧ p.nCut < mulCutMaxCount ∧ p.nOut < mulCutMaxCount ∧
        p.tgt.nodes.size < mulCutMaxCount ∧ p.lanes.nodes.size < mulCutMaxCount ∧
        p.shell.nodes.size < mulCutMaxCount ∧
        bs.length = 4 * mulCutTotalWords p.nCut p.nOut p.tgt.nodes.size
          p.lanes.nodes.size p.shell.nodes.size ∧
        p.tgt = Aig.mk p.nPi (readAndPairs bs 6 p.tgt.nodes.size) ∧
        p.tgtOuts = readWords bs (6 + 2 * p.tgt.nodes.size) p.nOut ∧
        p.lanes = Aig.mk p.nPi
          (readAndPairs bs (6 + 2 * p.tgt.nodes.size + p.nOut) p.lanes.nodes.size) ∧
        p.laneOuts = readWords bs (6 + 2 * p.tgt.nodes.size + p.nOut + 2 * p.lanes.nodes.size)
          p.nCut ∧
        p.shell = Aig.mk (p.nPi + p.nCut)
          (readAndPairs bs
            (6 + 2 * p.tgt.nodes.size + p.nOut + 2 * p.lanes.nodes.size + p.nCut +
              p.lanes.nodes.size) p.shell.nodes.size) ∧
        p.shellOuts = readWords bs
          (6 + 2 * p.tgt.nodes.size + p.nOut + 2 * p.lanes.nodes.size + p.nCut +
            p.lanes.nodes.size + 2 * p.shell.nodes.size) p.nOut) →
      Q (rc, ()) m

@[expose] def checkTgtGatesSpec : Spec [i64, i64, i64] [i64] :=
  fun (subBuf, cutBuf, nGates, ()) m Q _ =>
  ∃ (subBs cutBs : List UInt8) (Rs Rc : Mem 64 → Prop),
    nGates.toNat < mulCutMaxCount ∧
    4 * (5 + 2 * nGates.toNat) ≤ subBs.length ∧ subBs.length ≤ 2 ^ 64 ∧
    4 * (6 + 2 * nGates.toNat) ≤ cutBs.length ∧ cutBs.length ≤ 2 ^ 64 ∧
    (bytes subBuf subBs ⋆ Rs) m ∧ (bytes cutBuf cutBs ⋆ Rc) m ∧
    ∀ rc : BitVec 64,
      (rc = 1#64 → readAndPairs cutBs 6 nGates.toNat = readAndPairs subBs 5 nGates.toNat) →
      Q (rc, ()) m

@[expose] def checkTgtOutsSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (subBuf, cutBuf, nGates, nOut, side, ()) m Q _ =>
    ∃ (subBs cutBs : List UInt8) (Rs Rc : Mem 64 → Prop),
      nGates.toNat < mulCutMaxCount ∧ nOut.toNat < mulCutMaxCount ∧ side.toNat ≤ 1 ∧
      4 * (5 + 2 * nGates.toNat + 2 * nOut.toNat) ≤ subBs.length ∧ subBs.length ≤ 2 ^ 64 ∧
      4 * (6 + 2 * nGates.toNat + nOut.toNat) ≤ cutBs.length ∧ cutBs.length ≤ 2 ^ 64 ∧
      (bytes subBuf subBs ⋆ Rs) m ∧ (bytes cutBuf cutBs ⋆ Rc) m ∧
      ∀ rc : BitVec 64,
        (rc = 1#64 → ∀ o < nOut.toNat,
          word32At subBs (5 + 2 * nGates.toNat + 2 * o + side.toNat) =
            word32At cutBs (6 + 2 * nGates.toNat + o)) →
        Q (rc, ()) m

@[expose] def checkShellPiMapSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (witBuf, offPiToCec, offCecToPi, nShellPi, cecNPi, ()) m Q _ =>
    ∃ (witBs : List UInt8) (R : Mem 64 → Prop),
      nShellPi.toNat < mulCutMaxCount ∧ cecNPi.toNat < mulCutMaxCount ∧
      4 * (offPiToCec.toNat + nShellPi.toNat) ≤ witBs.length ∧
      4 * (offCecToPi.toNat + cecNPi.toNat) ≤ witBs.length ∧ witBs.length ≤ 2 ^ 64 ∧
      (bytes witBuf witBs ⋆ R) m ∧
      ∀ rc : BitVec 64,
        (rc = 1#64 → ShellPiMapOk nShellPi.toNat cecNPi.toNat
          (readWords witBs offPiToCec.toNat nShellPi.toNat)
          (readWords witBs offCecToPi.toNat cecNPi.toNat)) →
        Q (rc, ()) m

def cecGateMatchSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (cecBuf, nPi, nGates, ma, mb, tl, ()) m Q _ =>
    ∃ (bs : List UInt8) (R : Mem 64 → Prop),
      ma.toNat < 2 ^ 32 ∧ mb.toNat < 2 ^ 32 ∧ tl.toNat < 2 ^ 32 ∧
      nPi.toNat < mulCutMaxCount ∧ nGates.toNat < mulCutMaxCount ∧
      4 * (5 + 2 * nGates.toNat) ≤ bs.length ∧ bs.length ≤ 2 ^ 64 ∧
      (bytes cecBuf bs ⋆ R) m ∧
      Q (BitVec.ofNat 64
          (if gateMatch { A := nPi.toNat, nodes := readAndPairs bs 5 nGates.toNat }
            nPi.toNat (UInt32.ofNat ma.toNat) (UInt32.ofNat mb.toNat)
            (UInt32.ofNat tl.toNat) then 1 else 0), ()) m

def mapShellLitLinkSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (witBuf, offPiToCec, offGateMap, nShellPi, lit, ()) m Q _ =>
    ∃ (witBs : List UInt8) (R : Mem 64 → Prop) (nShell : Nat),
      lit.toNat < 2 ^ 32 ∧
      nShellPi.toNat < mulCutMaxCount ∧ nShell < mulCutMaxCount ∧
      lit.toNat / 2 < nShellPi.toNat + 1 + nShell ∧
      4 * (offPiToCec.toNat + nShellPi.toNat) ≤ witBs.length ∧
      4 * (offGateMap.toNat + nShell) ≤ witBs.length ∧ witBs.length ≤ 2 ^ 64 ∧
      (bytes witBuf witBs ⋆ R) m ∧
      Q (BitVec.ofNat 64
          (mapShellToCecLit nShellPi.toNat
            (readWords witBs offPiToCec.toNat nShellPi.toNat)
            (readWords witBs offGateMap.toNat nShell)
            (UInt32.ofNat lit.toNat)).toNat, ()) m

@[expose] def checkShellGatesSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (shellCecBuf, cutBuf, witBuf, offPiToCec, offGateMap, ()) m Q _ =>
    ∃ (cecBs cutBs witBs : List UInt8) (Rcec Rcut Rwit : Mem 64 → Prop),
      let nPi := (word32At cutBs 0).toNat
      let nCut := (word32At cutBs 1).toNat
      let nOut := (word32At cutBs 2).toNat
      let nTgt := (word32At cutBs 3).toNat
      let nLane := (word32At cutBs 4).toNat
      let nShell := (word32At cutBs 5).toNat
      let nShellPi := nPi + nCut
      let offShell := 6 + 2 * nTgt + nOut + 2 * nLane + nCut + nLane
      let cecNPi := (word32At cecBs 2).toNat
      let cecNG := (word32At cecBs 3).toNat
      20 ≤ cecBs.length ∧ 24 ≤ cutBs.length ∧
      nPi < mulCutMaxCount ∧ nCut < mulCutMaxCount ∧ nOut < mulCutMaxCount ∧
      nTgt < mulCutMaxCount ∧ nLane < mulCutMaxCount ∧ nShell < mulCutMaxCount ∧
      nShellPi < mulCutMaxCount ∧ cecNPi < mulCutMaxCount ∧ cecNG < mulCutMaxCount ∧
      4 * (5 + 2 * cecNG) ≤ cecBs.length ∧ cecBs.length ≤ 2 ^ 64 ∧
      4 * (offShell + 2 * nShell) ≤ cutBs.length ∧ cutBs.length ≤ 2 ^ 64 ∧
      4 * (offPiToCec.toNat + nShellPi) ≤ witBs.length ∧
      4 * (offGateMap.toNat + nShell) ≤ witBs.length ∧ witBs.length ≤ 2 ^ 64 ∧
      (bytes shellCecBuf cecBs ⋆ Rcec) m ∧ (bytes cutBuf cutBs ⋆ Rcut) m ∧
      (bytes witBuf witBs ⋆ Rwit) m ∧
      ∀ rc : BitVec 64,
        (rc = 1#64 → ∀ j < nShell,
          let (la, lb) := (readAndPairs cutBs offShell nShell).getD j (0, 0)
          let piToCec := readWords witBs offPiToCec.toNat nShellPi
          let gateMap := readWords witBs offGateMap.toNat nShell
          let ma := mapShellToCecLit nShellPi piToCec gateMap la
          let mb := mapShellToCecLit nShellPi piToCec gateMap lb
          (la >>> 1).toNat < nShellPi + 1 + j ∧ (lb >>> 1).toNat < nShellPi + 1 + j ∧
          ma ≠ mulCutLinkUnmapped ∧ mb ≠ mulCutLinkUnmapped ∧
          gateMatch { A := cecNPi, nodes := readAndPairs cecBs 5 cecNG } cecNPi ma mb
            (gateMap.getD j 0) = true) →
        Q (rc, ()) m

@[expose] def checkShellOutsSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (shellCecBuf, cutBuf, witBuf, offPiToCec, offGateMap, side, ()) m Q _ =>
    ∃ (cecBs cutBs witBs : List UInt8) (Rcec Rcut Rwit : Mem 64 → Prop),
      let nPi := (word32At cutBs 0).toNat
      let nCut := (word32At cutBs 1).toNat
      let nOut := (word32At cutBs 2).toNat
      let nTgt := (word32At cutBs 3).toNat
      let nLane := (word32At cutBs 4).toNat
      let nShell := (word32At cutBs 5).toNat
      let nShellPi := nPi + nCut
      let offShellOuts := 6 + 2 * nTgt + nOut + 2 * nLane + nCut + nLane + 2 * nShell
      let cecNG := (word32At cecBs 3).toNat
      20 ≤ cecBs.length ∧ 24 ≤ cutBs.length ∧ side.toNat ≤ 1 ∧
      nPi < mulCutMaxCount ∧ nCut < mulCutMaxCount ∧ nOut < mulCutMaxCount ∧
      nTgt < mulCutMaxCount ∧ nLane < mulCutMaxCount ∧ nShell < mulCutMaxCount ∧
      nShellPi < mulCutMaxCount ∧ cecNG < mulCutMaxCount ∧
      4 * (5 + 2 * cecNG + 2 * nOut) ≤ cecBs.length ∧ cecBs.length ≤ 2 ^ 64 ∧
      4 * (offShellOuts + nOut) ≤ cutBs.length ∧ cutBs.length ≤ 2 ^ 64 ∧
      4 * (offPiToCec.toNat + nShellPi) ≤ witBs.length ∧
      4 * (offGateMap.toNat + nShell) ≤ witBs.length ∧ witBs.length ≤ 2 ^ 64 ∧
      (bytes shellCecBuf cecBs ⋆ Rcec) m ∧ (bytes cutBuf cutBs ⋆ Rcut) m ∧
      (bytes witBuf witBs ⋆ Rwit) m ∧
      ∀ rc : BitVec 64,
        (rc = 1#64 → ∀ o < nOut,
          let sl := (readWords cutBs offShellOuts nOut).getD o 0
          let piToCec := readWords witBs offPiToCec.toNat nShellPi
          let gateMap := readWords witBs offGateMap.toNat nShell
          let ms := mapShellToCecLit nShellPi piToCec gateMap sl
          (sl >>> 1).toNat < nShellPi + 1 + nShell ∧
          ms ≠ mulCutLinkUnmapped ∧
          ms = word32At cecBs (5 + 2 * cecNG + 2 * o + side.toNat)) →
        Q (rc, ()) m

/-! ## 3. WP Proofs for Part A (11 Functions) -/

theorem mulCutLinkCheckCec2Gates_wp (Γ : Env)
    (hRead : ∀ xs m Q X, readU32Spec xs m Q X → Γ "mul_cut_read_u32" [i64, i64] [i64] xs m Q X) :
    ∀ xs m Q X, checkCec2GatesSpec xs m Q X →
      Func.wp Γ mulCutLinkCheckCec2GatesFn.body xs m Q X := by
  rintro ⟨buf, nPi, nGates, ⟨⟩⟩ m Q X ⟨bs, R, hPiM, hGM, hLen, hLen64, hm, hQ⟩
  have hCM : cecMaxNodes = 67108864 := rfl
  have hRd := rd32Bound_mulCut hRead hm hLen64
  dsimp only [Func.wp, mulCutLinkCheckCec2GatesFn]; qbe_dsimp
  have hLim0 : (nPi + 1).toNat = nPi.toNat + 1 := bv64_add1 _ (by omega)
  refine wp_loop_group
    (fun rem (gV, ()) mL => m = mL ∧ ∃ g : Nat, g ≤ nGates.toNat ∧ rem = nGates.toNat - g ∧
      gV = BitVec.ofNat 64 g ∧
      ∀ k < g,
        ((word32At bs (5 + 2 * k)) >>> 1).toNat < nPi.toNat + 1 + k ∧
        ((word32At bs (5 + 2 * k + 1)) >>> 1).toNat < nPi.toNat + 1 + k)
    ?_ (fun J hJ => by
      qbe_dsimp; exact hJ nGates.toNat (0#64, ()) m
        ⟨rfl, 0, Nat.zero_le _, Nat.sub_zero _, rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩)
  rintro J rem ⟨gV, ⟨⟩⟩ mL hlt ⟨rfl, g, hgLe, hrem, rfl, hPrev⟩
  subst hrem; qbe_dsimp
  have hB : g < 2 ^ 64 ∧ g + 1 < 2 ^ 64 ∧ nPi.toNat + 1 + g < 2 ^ 64 := by
    clear hPrev hlt hQ; omega
  have hgN := bv64_ofNat_toNat_lt hB.1
  refine ⟨fun hDone => ?_, fun hCont => ?_⟩
  · have hGe := bv64_ule_true_iff.mp hDone; rw [hgN] at hGe
    exact hQ 1#64 fun _ k hk => hPrev k (Nat.lt_of_lt_of_le hk hGe)
  · have hgLt := bv64_ule_false_iff.mp hCont; rw [hgN] at hgLt
    have hia : ((5 : BitVec 64) + (BitVec.ofNat 64 g <<< (1 : Nat))).toNat = 5 + 2 * g := by
      have h2 : (BitVec.ofNat 64 g <<< (1 : Nat)).toNat = 2 * g := by
        rw [bv64_shl1 _ (by rw [hgN]; clear hPrev hlt hQ; omega), hgN]
      rw [bv64_add_toNat _ _ (by rw [h2]; change 5 + _ < _; clear hPrev hlt hQ; omega), h2]; rfl
    refine hRd.pair hLen64 hia (by clear hPrev hlt hQ; omega) ?_; qbe_dsimp
    refine ⟨fun hOk => ?_, fun _ => hQ 0#64 (fun h => by cases h)⟩
    have hLim : (nPi + 1 + BitVec.ofNat 64 g).toNat = nPi.toNat + 1 + g := by
      rw [bv64_add_toNat _ _ (by rw [hLim0, hgN]; exact hB.2.2), hLim0, hgN]
    qbe_bool_hyp hOk; rw [hLim] at hOk
    exact hlt (nGates.toNat - (g + 1)) _ m (by clear hPrev hlt hQ; omega)
      ⟨rfl, g + 1, hgLt, rfl, bv64_ofNat_add_lit g 1 hB.2.1, extend_lt_succ hPrev hOk⟩

theorem mulCutLinkCheckCec2Outs_wp (Γ : Env)
    (hRead : ∀ xs m Q X, readU32Spec xs m Q X → Γ "mul_cut_read_u32" [i64, i64] [i64] xs m Q X) :
    ∀ xs m Q X, checkCec2OutsSpec xs m Q X →
      Func.wp Γ mulCutLinkCheckCec2OutsFn.body xs m Q X := by
  rintro ⟨buf, offOuts, nOut, origLen, ⟨⟩⟩ m Q X ⟨bs, R, hOM, hLen, hLen64, hm, hQ⟩
  have hCM : cecMaxOut = 1048576 := rfl
  have hRd := rd32Bound_mulCut hRead hm hLen64
  dsimp only [Func.wp, mulCutLinkCheckCec2OutsFn]
  refine wp_loop_group
    (fun rem (oV, ()) mL => m = mL ∧ ∃ o : Nat, o ≤ nOut.toNat ∧ rem = nOut.toNat - o ∧
      oV = BitVec.ofNat 64 o ∧
      ∀ k < o,
        ((word32At bs (offOuts.toNat + 2 * k)) >>> 1).toNat < origLen.toNat ∧
        ((word32At bs (offOuts.toNat + 2 * k + 1)) >>> 1).toNat < origLen.toNat)
    ?_ (fun J hJ => by
      qbe_dsimp; exact hJ nOut.toNat (0#64, ()) m
        ⟨rfl, 0, Nat.zero_le _, Nat.sub_zero _, rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩)
  rintro J rem ⟨oV, ⟨⟩⟩ mL hlt ⟨rfl, o, hoLe, hrem, rfl, hPrev⟩
  subst hrem; qbe_dsimp
  have hB : o < 2 ^ 64 ∧ o + 1 < 2 ^ 64 := by clear hPrev hlt hQ; omega
  have hoN := bv64_ofNat_toNat_lt hB.1
  refine ⟨fun hDone => ?_, fun hCont => ?_⟩
  · have hGe := bv64_ule_true_iff.mp hDone; rw [hoN] at hGe
    exact hQ 1#64 fun _ k hk => hPrev k (Nat.lt_of_lt_of_le hk hGe)
  · have hoLt := bv64_ule_false_iff.mp hCont; rw [hoN] at hoLt
    have hi1 : (offOuts + (BitVec.ofNat 64 o <<< (1 : Nat))).toNat = offOuts.toNat + 2 * o := by
      have h2 : (BitVec.ofNat 64 o <<< (1 : Nat)).toNat = 2 * o := by
        rw [bv64_shl1 _ (by rw [hoN]; clear hPrev hlt hQ; omega), hoN]
      rw [bv64_add_toNat _ _ (by rw [h2]; clear hPrev hlt hQ; omega), h2]
    refine hRd.pair hLen64 hi1 (by clear hPrev hlt hQ; omega) ?_; qbe_dsimp
    refine ⟨fun hOk => ?_, fun _ => hQ 0#64 (fun h => by cases h)⟩
    qbe_bool_hyp hOk
    exact hlt (nOut.toNat - (o + 1)) _ m (by clear hPrev hlt hQ; omega)
      ⟨rfl, o + 1, hoLt, rfl, bv64_ofNat_add_lit o 1 hB.2, extend_lt_succ hPrev hOk⟩

theorem mulCutLinkCheckCec2_wp (Γ : Env)
    (hRead : ∀ xs m Q X, readU32Spec xs m Q X → Γ "mul_cut_read_u32" [i64, i64] [i64] xs m Q X)
    (hGates : ∀ xs m Q X, checkCec2GatesSpec xs m Q X →
      Γ "mul_cut_link_check_cec2_gates" [i64, i64, i64] [i64] xs m Q X)
    (hOuts : ∀ xs m Q X, checkCec2OutsSpec xs m Q X →
      Γ "mul_cut_link_check_cec2_outs" [i64, i64, i64, i64] [i64] xs m Q X) :
    ∀ xs m Q X, checkCec2Spec xs m Q X → Func.wp Γ mulCutLinkCheckCec2Fn.body xs m Q X := by
  rintro ⟨buf, len, ⟨⟩⟩ m Q X ⟨bs, R, hLenEq, hLen64, hm, hQ⟩
  have hRd := rd32Bound_mulCut hRead hm hLen64
  dsimp only [Func.wp, mulCutLinkCheckCec2Fn]; qbe_dsimp
  refine ⟨fun h0 => ?_, fun _ => hQ 0#64 (fun h => by cases h)⟩
  qbe_bool_hyp h0
  have hGe20 : 20 ≤ bs.length := hLenEq ▸ h0.1
  have hAl4 : bs.length % 4 = 0 := by
    have := congrArg BitVec.toNat (of_decide_eq_true h0.2)
    rwa [bv64_and3_toNat, hLenEq] at this
  refine hRd.imm 0 (by decide) (by omega) <|
    hRd.imm 1 (by decide) (by omega) <|
      hRd.imm 2 (by decide) (by omega) <|
        hRd.imm 3 (by decide) (by omega) <|
          hRd.imm 4 (by decide) (by omega) ?_
  qbe_dsimp
  refine ⟨fun hAll => ?_, fun _ => hQ 0#64 (fun h => by cases h)⟩
  qbe_bool_hyp hAll
  rcases hAll with ⟨⟨⟨hMag, hVer⟩, ⟨hOrigLt, hO1⟩⟩, ⟨hOLe, hLenW⟩⟩
  have hMagEq : word32At bs 0 = cec2Magic :=
    UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq (u32_toNat_eq_of_bv64_eq (by decide) hMag))
  have hVerEq : word32At bs 1 = cec2Version :=
    UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq (u32_toNat_eq_of_bv64_eq (by decide) hVer))
  let nPi := (word32At bs 2).toNat
  let nG := (word32At bs 3).toNat
  let nO := (word32At bs 4).toNat
  have h32 : nPi < 2 ^ 32 ∧ nG < 2 ^ 32 ∧ nO < 2 ^ 32 :=
    ⟨(word32At bs 2).toNat_lt, (word32At bs 3).toNat_lt, (word32At bs 4).toNat_lt⟩
  have hOrigToNat : (BitVec.ofNat 64 nPi + 1 + BitVec.ofNat 64 nG).toNat = nPi + 1 + nG := by
    have h1 : (BitVec.ofNat 64 nPi + 1).toNat = nPi + 1 := by
      rw [bv64_add1 _ (by rw [bv64_u32_toNat]; omega), bv64_u32_toNat]
    rw [bv64_add_toNat _ _ (by rw [h1, bv64_u32_toNat]; omega), h1, bv64_u32_toNat]
  have hOrigBd : nPi + 1 + nG < cecMaxNodes := hOrigToNat ▸ hOrigLt
  have hLenExact : bs.length = 20 + 8 * nG + 8 * nO := by
    have ht := congrArg BitVec.toNat (of_decide_eq_true hLenW)
    have hg8 : (BitVec.ofNat 64 nG <<< (3 : Nat)).toNat = 8 * nG := by
      rw [bv64_shl_nat_toNat (by rw [bv64_u32_toNat]; omega), bv64_u32_toNat]; omega
    have ho8 : (BitVec.ofNat 64 nO <<< (3 : Nat)).toNat = 8 * nO := by
      rw [bv64_shl_nat_toNat (by rw [bv64_u32_toNat]; omega), bv64_u32_toNat]; omega
    have h1 : ((20 : BitVec 64) + (BitVec.ofNat 64 nG <<< (3 : Nat))).toNat = 20 + 8 * nG := by
      rw [bv64_add_toNat _ _ (by rw [hg8]; change 20 + _ < _; omega), hg8]; rfl
    have h2 : ((20 : BitVec 64) + (BitVec.ofNat 64 nG <<< (3 : Nat)) +
        (BitVec.ofNat 64 nO <<< (3 : Nat))).toNat = 20 + 8 * nG + 8 * nO := by
      rw [bv64_add_toNat _ _ (by rw [h1, ho8]; omega), h1, ho8]
    rw [hLenEq] at ht; exact ht.trans h2
  refine stepCall (fun (rg, ()) m1 => m = m1 ∧
      (rg = 1#64 → ∀ g < nG,
        ((word32At bs (5 + 2 * g)) >>> 1).toNat < nPi + 1 + g ∧
        ((word32At bs (5 + 2 * g + 1)) >>> 1).toNat < nPi + 1 + g))
    (by dsimp only [vals, Arg.val]; exact hGates _ m _ X ⟨bs, R,
      by rw [bv64_u32_toNat]; unfold cecMaxNodes at *; omega,
      by rw [bv64_u32_toNat]; unfold cecMaxNodes at *; omega,
      by rw [bv64_u32_toNat]; omega, hLen64, hm, fun rc hrc => ⟨rfl, by
        rw [bv64_u32_toNat, bv64_u32_toNat] at hrc; exact hrc⟩⟩)
    fun ⟨rg, ⟨⟩⟩ m1 ⟨rfl, hRg⟩ => ?_
  qbe_dsimp; refine ⟨fun hg1 => ?_, fun _ => hQ 0#64 (fun h => by cases h)⟩
  have hGatesOk := hRg (of_decide_eq_true hg1)
  have hOffOuts : ((5 : BitVec 64) + (BitVec.ofNat 64 nG <<< (1 : Nat))).toNat = 5 + 2 * nG := by
    have hg2 : (BitVec.ofNat 64 nG <<< (1 : Nat)).toNat = 2 * nG := by
      rw [bv64_shl1 _ (by rw [bv64_u32_toNat]; omega), bv64_u32_toNat]
    rw [bv64_add_toNat _ _ (by rw [hg2]; change 5 + _ < _; omega), hg2]; rfl
  refine stepCall (fun (ro, ()) m2 => m = m2 ∧
      (ro = 1#64 → ∀ o < nO,
        ((word32At bs (5 + 2 * nG + 2 * o)) >>> 1).toNat < nPi + 1 + nG ∧
        ((word32At bs (5 + 2 * nG + 2 * o + 1)) >>> 1).toNat < nPi + 1 + nG))
    (by dsimp only [vals, Arg.val]; exact hOuts _ m _ X ⟨bs, R, by rw [bv64_u32_toNat]; exact hOLe,
      by rw [hOffOuts, bv64_u32_toNat]; omega, hLen64, hm, fun rc hrc => ⟨rfl, by
        rw [hOffOuts, bv64_u32_toNat, hOrigToNat] at hrc; exact hrc⟩⟩)
    fun ⟨ro, ⟨⟩⟩ m2 ⟨rfl, hRo⟩ => ?_
  qbe_dsimp
  exact hQ ro fun h1 =>
    ⟨hGe20, hAl4, hMagEq, hVerEq, hOrigBd, hO1, hOLe, hLenExact, hGatesOk, hRo h1⟩

theorem mulCutLinkCheckCutHdr_wp (Γ : Env)
    (hRead : ∀ xs m Q X, readU32Spec xs m Q X → Γ "mul_cut_read_u32" [i64, i64] [i64] xs m Q X) :
    ∀ xs m Q X, checkCutHdrSpec xs m Q X → Func.wp Γ mulCutLinkCheckCutHdrFn.body xs m Q X := by
  rintro ⟨buf, len, ⟨⟩⟩ m Q X ⟨bs, R, hLenEq, hLen64, hm, hQ⟩
  have hRd := rd32Bound_mulCut hRead hm hLen64
  dsimp only [Func.wp, mulCutLinkCheckCutHdrFn]; qbe_dsimp
  refine ⟨fun h0 => ?_, fun _ => hQ 0#64 (fun h => by cases h)⟩
  qbe_bool_hyp h0
  have hGe24 : 24 ≤ bs.length := hLenEq ▸ h0.1
  refine hRd.hdr6 hGe24 ?_; qbe_dsimp
  refine ⟨fun hBnd => ?_, fun _ => hQ 0#64 (fun h => by cases h)⟩
  qbe_bool_hyp hBnd
  rcases hBnd with ⟨⟨⟨hPiM, hCutM⟩, ⟨hOutM, hTgtM⟩⟩, ⟨hLaneM, hShellM⟩⟩
  have ⟨_, _, _, _, hWant⟩ := mulCutHeaderOffsets_eq bs hCutM hOutM hTgtM hLaneM hShellM
  refine hQ _ fun hSel => ?_
  have hlOk := of_decide_eq_true (sel_eq1 hSel)
  have hLenMatch : bs.length = 4 * mulCutTotalWords (word32At bs 1).toNat (word32At bs 2).toNat
      (word32At bs 3).toNat (word32At bs 4).toNat (word32At bs 5).toNat := by
    have ht := congrArg BitVec.toNat hlOk; rw [hLenEq] at ht; exact ht.trans hWant
  let nPi := (word32At bs 0).toNat
  let nCut := (word32At bs 1).toNat
  let nOut := (word32At bs 2).toNat
  let nTgt := (word32At bs 3).toNat
  let nLane := (word32At bs 4).toNat
  let nShell := (word32At bs 5).toNat
  let offTgtOuts := 6 + 2 * nTgt
  let offLane := offTgtOuts + nOut
  let offLaneOuts := offLane + 2 * nLane
  let offLaneMap := offLaneOuts + nCut
  let offShell := offLaneMap + nLane
  let offShellOuts := offShell + 2 * nShell
  let offShellMap := offShellOuts + nOut
  let p : MulCutProblem :=
    { nPi := nPi, nCut := nCut, nOut := nOut
    , tgt := { A := nPi, nodes := readAndPairs bs 6 nTgt }
    , tgtOuts := readWords bs offTgtOuts nOut
    , lanes := { A := nPi, nodes := readAndPairs bs offLane nLane }
    , laneOuts := readWords bs offLaneOuts nCut
    , laneToTgt := readWords bs offLaneMap nLane
    , shell := { A := nPi + nCut, nodes := readAndPairs bs offShell nShell }
    , shellOuts := readWords bs offShellOuts nOut
    , shellToTgt := readWords bs offShellMap nShell }
  have hParse : parseMulCutProblem bs = some p := by
    unfold parseMulCutProblem
    rw [ite_eq_right (by simp [Nat.not_lt.mpr hGe24])]
    have hPiM' : nPi < mulCutMaxCount := hPiM
    have hCutM' : nCut < mulCutMaxCount := hCutM
    have hOutM' : nOut < mulCutMaxCount := hOutM
    have hTgtM' : nTgt < mulCutMaxCount := hTgtM
    have hLaneM' : nLane < mulCutMaxCount := hLaneM
    have hShellM' : nShell < mulCutMaxCount := hShellM
    simp [hPiM', hCutM', hOutM', hTgtM', hLaneM', hShellM', hLenMatch,
      nPi, nCut, nOut, nTgt, nLane, nShell, p,
      offTgtAnds, MulCutNative.offTgtOuts, MulCutNative.offLaneAnds,
      MulCutNative.offLaneOuts, MulCutNative.offLaneMap, MulCutNative.offShellAnds,
      MulCutNative.offShellOuts, MulCutNative.offShellMap,
      offTgtOuts, offLane, offLaneOuts, offLaneMap, offShell, offShellOuts, offShellMap]
  have hSzT : p.tgt.nodes.size = nTgt := by simp [p, readAndPairs]
  have hSzL : p.lanes.nodes.size = nLane := by simp [p, readAndPairs]
  have hSzS : p.shell.nodes.size = nShell := by simp [p, readAndPairs]
  refine ⟨p, hParse, rfl, rfl, rfl, hSzT, hSzL, hSzS, hPiM, hCutM, hOutM,
    hSzT ▸ hTgtM, hSzL ▸ hLaneM, hSzS ▸ hShellM, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hSzT, hSzL, hSzS]; exact hLenMatch
  · rw [hSzT]
  · rw [hSzT]
  · rw [hSzT, hSzL]
  · rw [hSzT, hSzL]
  · rw [hSzT, hSzL, hSzS]
  · rw [hSzT, hSzL, hSzS]

theorem mulCutLinkCheckTgtGates_wp (Γ : Env)
    (hRead : ∀ xs m Q X, readU32Spec xs m Q X → Γ "mul_cut_read_u32" [i64, i64] [i64] xs m Q X) :
    ∀ xs m Q X, checkTgtGatesSpec xs m Q X →
      Func.wp Γ mulCutLinkCheckTgtGatesFn.body xs m Q X := by
  rintro ⟨subBuf, cutBuf, nGates, ⟨⟩⟩ m Q X ⟨subBs, cutBs, Rs, Rc, hGM, hSL, hS64, hCL, hC64,
    hmS, hmC, hQ⟩
  have hMC : mulCutMaxCount = 268435456 := rfl
  have hRdS := rd32Bound_mulCut hRead hmS hS64
  have hRdC := rd32Bound_mulCut hRead hmC hC64
  dsimp only [Func.wp, mulCutLinkCheckTgtGatesFn]; qbe_dsimp
  have hNW : (nGates <<< (1 : Nat)).toNat = 2 * nGates.toNat := bv64_shl1 _ (by omega)
  refine wp_loop_group
    (fun rem (kV, ()) mL => m = mL ∧ ∃ k : Nat, k ≤ 2 * nGates.toNat ∧
      rem = 2 * nGates.toNat - k ∧ kV = BitVec.ofNat 64 k ∧
      ∀ j < k, word32At subBs (5 + j) = word32At cutBs (6 + j))
    ?_ (fun J hJ => by
      qbe_dsimp; exact hJ (2 * nGates.toNat) (0#64, ()) m
        ⟨rfl, 0, Nat.zero_le _, Nat.sub_zero _, rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩)
  rintro J rem ⟨kV, ⟨⟩⟩ mL hlt ⟨rfl, k, hkLe, hrem, rfl, hPrev⟩
  subst hrem; qbe_dsimp
  have hB : k < 2 ^ 64 ∧ k + 1 < 2 ^ 64 := by clear hPrev hlt hQ; omega
  have hkN := bv64_ofNat_toNat_lt hB.1
  refine ⟨fun hDone => ?_, fun hCont => ?_⟩
  · have hGe := bv64_ule_true_iff.mp hDone; rw [hkN, hNW] at hGe
    refine hQ 1#64 fun _ => ?_
    apply Array.ext
    · simp [readAndPairs]
    · intro i hi1 _
      have hi : i < nGates.toNat := by simpa [readAndPairs] using hi1
      simp only [readAndPairs, Array.getElem_ofFn, Prod.mk.injEq]
      exact ⟨(hPrev (2 * i) (by omega)).symm,
        by simpa [Nat.add_assoc] using (hPrev (2 * i + 1) (by omega)).symm⟩
  · have hkLt := bv64_ule_false_iff.mp hCont; rw [hkN, hNW] at hkLt
    have hIs : ((5 : BitVec 64) + BitVec.ofNat 64 k).toNat = 5 + k := by
      rw [bv64_add_toNat _ _ (by rw [hkN]; change 5 + _ < _; clear hPrev hlt hQ; omega), hkN]; rfl
    have hIc : ((6 : BitVec 64) + BitVec.ofNat 64 k).toNat = 6 + k := by
      rw [bv64_add_toNat _ _ (by rw [hkN]; change 6 + _ < _; clear hPrev hlt hQ; omega), hkN]; rfl
    refine hRdS.step (idx := .var _) hIs (by clear hPrev hlt hQ; omega) <|
      hRdC.step (idx := .var _) hIc (by clear hPrev hlt hQ; omega) ?_
    qbe_dsimp
    refine ⟨fun hEq => ?_, fun _ => hQ 0#64 (fun h => by cases h)⟩
    have hWeq := u32_eq_of_bv64_eq (of_decide_eq_true hEq)
    exact hlt (2 * nGates.toNat - (k + 1)) _ m (by clear hPrev hlt hQ; omega)
      ⟨rfl, k + 1, hkLt, rfl, bv64_ofNat_add_lit k 1 hB.2, extend_lt_succ hPrev hWeq⟩

theorem mulCutLinkCheckTgtOuts_wp (Γ : Env)
    (hRead : ∀ xs m Q X, readU32Spec xs m Q X → Γ "mul_cut_read_u32" [i64, i64] [i64] xs m Q X) :
    ∀ xs m Q X, checkTgtOutsSpec xs m Q X →
      Func.wp Γ mulCutLinkCheckTgtOutsFn.body xs m Q X := by
  rintro ⟨subBuf, cutBuf, nGates, nOut, side, ⟨⟩⟩ m Q X
    ⟨subBs, cutBs, Rs, Rc, hGM, hOM, hSide, hSL, hS64, hCL, hC64, hmS, hmC, hQ⟩
  have hMC : mulCutMaxCount = 268435456 := rfl
  have hRdS := rd32Bound_mulCut hRead hmS hS64
  have hRdC := rd32Bound_mulCut hRead hmC hC64
  dsimp only [Func.wp, mulCutLinkCheckTgtOutsFn]; qbe_dsimp
  have hNG2 : (nGates <<< (1 : Nat)).toNat = 2 * nGates.toNat := bv64_shl1 _ (by omega)
  have hSubOff : ((5 : BitVec 64) + (nGates <<< (1 : Nat))).toNat = 5 + 2 * nGates.toNat := by
    rw [bv64_add_toNat _ _ (by rw [hNG2]; change 5 + _ < _; omega), hNG2]; rfl
  have hCutOff : ((6 : BitVec 64) + (nGates <<< (1 : Nat))).toNat = 6 + 2 * nGates.toNat := by
    rw [bv64_add_toNat _ _ (by rw [hNG2]; change 6 + _ < _; omega), hNG2]; rfl
  refine wp_loop_group
    (fun rem (oV, ()) mL => m = mL ∧ ∃ o : Nat, o ≤ nOut.toNat ∧ rem = nOut.toNat - o ∧
      oV = BitVec.ofNat 64 o ∧
      ∀ k < o, word32At subBs (5 + 2 * nGates.toNat + 2 * k + side.toNat) =
        word32At cutBs (6 + 2 * nGates.toNat + k))
    ?_ (fun J hJ => by
      qbe_dsimp; exact hJ nOut.toNat (0#64, ()) m
        ⟨rfl, 0, Nat.zero_le _, Nat.sub_zero _, rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩)
  rintro J rem ⟨oV, ⟨⟩⟩ mL hlt ⟨rfl, o, hoLe, hrem, rfl, hPrev⟩
  subst hrem; qbe_dsimp
  have hB : o < 2 ^ 64 ∧ o + 1 < 2 ^ 64 := by clear hPrev hlt hQ; omega
  have hoN := bv64_ofNat_toNat_lt hB.1
  refine ⟨fun hDone => ?_, fun hCont => ?_⟩
  · have hGe := bv64_ule_true_iff.mp hDone; rw [hoN] at hGe
    exact hQ 1#64 fun _ k hk => hPrev k (Nat.lt_of_lt_of_le hk hGe)
  · have hoLt := bv64_ule_false_iff.mp hCont; rw [hoN] at hoLt
    have hIs0 : ((5 : BitVec 64) + (nGates <<< (1 : Nat)) +
        (BitVec.ofNat 64 o <<< (1 : Nat))).toNat = 5 + 2 * nGates.toNat + 2 * o := by
      have ho2 : (BitVec.ofNat 64 o <<< (1 : Nat)).toNat = 2 * o := by
        rw [bv64_shl1 _ (by rw [hoN]; clear hPrev hlt hQ; omega), hoN]
      rw [bv64_add_toNat _ _ (by rw [hSubOff, ho2]; clear hPrev hlt hQ; omega), hSubOff, ho2]
    have hIs : ((5 : BitVec 64) + (nGates <<< (1 : Nat)) +
        (BitVec.ofNat 64 o <<< (1 : Nat)) + side).toNat =
        5 + 2 * nGates.toNat + 2 * o + side.toNat := by
      rw [bv64_add_toNat _ _ (by rw [hIs0]; clear hPrev hlt hQ; omega), hIs0]
    have hIc : ((6 : BitVec 64) + (nGates <<< (1 : Nat)) + BitVec.ofNat 64 o).toNat =
        6 + 2 * nGates.toNat + o := by
      rw [bv64_add_toNat _ _ (by rw [hCutOff, hoN]; clear hPrev hlt hQ; omega), hCutOff, hoN]
    refine hRdS.step (idx := .var _) hIs (by clear hPrev hlt hQ; omega) <|
      hRdC.step (idx := .var _) hIc (by clear hPrev hlt hQ; omega) ?_
    qbe_dsimp
    refine ⟨fun hEq => ?_, fun _ => hQ 0#64 (fun h => by cases h)⟩
    have hWeq := u32_eq_of_bv64_eq (of_decide_eq_true hEq)
    exact hlt (nOut.toNat - (o + 1)) _ m (by clear hPrev hlt hQ; omega)
      ⟨rfl, o + 1, hoLt, rfl, bv64_ofNat_add_lit o 1 hB.2, extend_lt_succ hPrev hWeq⟩

theorem mulCutLinkCheckShellPiMap_wp (Γ : Env)
    (hRead : ∀ xs m Q X, readU32Spec xs m Q X → Γ "mul_cut_read_u32" [i64, i64] [i64] xs m Q X) :
    ∀ xs m Q X, checkShellPiMapSpec xs m Q X →
      Func.wp Γ mulCutLinkCheckShellPiMapFn.body xs m Q X := by
  rintro ⟨witBuf, offP, offC, nShellPi, cecNPi, ⟨⟩⟩ m Q X
    ⟨witBs, R, hSP, hCP, hLP, hLC, hL64, hm, hQ⟩
  have hMC : mulCutMaxCount = 268435456 := rfl
  have hRd := rd32Bound_mulCut hRead hm hL64
  dsimp only [Func.wp, mulCutLinkCheckShellPiMapFn]
  refine wp_loop_group
    (fun rem (iV, ()) mL => m = mL ∧ ∃ i : Nat, i ≤ nShellPi.toNat ∧ rem = nShellPi.toNat - i ∧
      iV = BitVec.ofNat 64 i ∧
      ∀ k < i,
        let cl := word32At witBs (offP.toNat + k)
        cl ≠ mulCutLinkUnmapped →
          (cl &&& 1) = 0 ∧ 1 ≤ (cl >>> 1).toNat ∧ (cl >>> 1).toNat ≤ cecNPi.toNat ∧
          (word32At witBs (offC.toNat + ((cl >>> 1).toNat - 1))).toNat = k + 1)
    ?_ (fun J hJ => by
      qbe_dsimp; exact hJ nShellPi.toNat (0#64, ()) m
        ⟨rfl, 0, Nat.zero_le _, Nat.sub_zero _, rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩)
  rintro J rem ⟨iV, ⟨⟩⟩ mL hlt ⟨rfl, i, hiLe, hrem, rfl, hPrev⟩
  subst hrem; qbe_dsimp
  have hB : i < 2 ^ 64 ∧ i + 1 < 2 ^ 64 ∧ nShellPi.toNat - (i + 1) < nShellPi.toNat - i ∨
      nShellPi.toNat ≤ i := by clear hPrev hlt hQ; omega
  have hiN := bv64_ofNat_toNat_lt (by clear hPrev hlt hQ; omega : i < 2 ^ 64)
  refine ⟨fun hDone => ?_, fun hCont => ?_⟩
  · have hGe := bv64_ule_true_iff.mp hDone; rw [hiN] at hGe
    refine hQ 1#64 fun _ => ⟨by simp [readWords], by simp [readWords], fun k hk => ?_⟩
    dsimp only; rw [link_readWords_getD hk]
    intro hNe
    have hP := hPrev k (Nat.lt_of_lt_of_le hk hGe) hNe
    refine ⟨hP.1, hP.2.1, hP.2.2.1, ?_⟩
    rw [link_readWords_getD (by omega)]; exact hP.2.2.2
  · have hiLt := bv64_ule_false_iff.mp hCont; rw [hiN] at hiLt
    have hBi : i + 1 < 2 ^ 64 ∧ nShellPi.toNat - (i + 1) < nShellPi.toNat - i := by
      clear hPrev hlt hQ; omega
    have hNext := bv64_ofNat_add_lit i 1 hBi.1
    have hIdx : (offP + BitVec.ofNat 64 i).toNat = offP.toNat + i := by
      rw [bv64_add_toNat _ _ (by rw [hiN]; clear hPrev hlt hQ; omega), hiN]
    refine hRd.step (idx := .var _) hIdx (by clear hPrev hlt hQ; omega) ?_; qbe_dsimp
    let cl := word32At witBs (offP.toNat + i)
    refine ⟨fun hUn => ?_, fun _ => ?_⟩
    · have hEqUn := link_bv64_eq_unmapped (of_decide_eq_true hUn)
      exact hlt (nShellPi.toNat - (i + 1)) _ m hBi.2
        ⟨rfl, i + 1, hiLt, rfl, hNext,
          extend_lt_succ hPrev (fun hNe => absurd hEqUn hNe)⟩
    · refine ⟨fun hC1 => ?_, fun _ => hQ 0#64 (fun h => by cases h)⟩
      qbe_bool_hyp hC1
      rcases hC1 with ⟨⟨hEv, hK1⟩, hK2⟩
      change 1 ≤ (cl >>> 1).toNat at hK1
      change (cl >>> 1).toNat ≤ cecNPi.toNat at hK2
      have hClEv : (cl &&& 1) = 0 := by
        have ht := congrArg BitVec.toNat (of_decide_eq_true hEv)
        rw [bv64_and1_toNat, bv64_u32_toNat] at ht
        apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
        rw [UInt32.toNat_toBitVec, u32_and1_toNat]; exact ht
      have hCidx : (offC + ((BitVec.ofNat 64 cl.toNat >>> (1 : Nat)) - 1)).toNat =
          offC.toNat + ((cl >>> 1).toNat - 1) := by
        have hSub : ((BitVec.ofNat 64 cl.toNat >>> (1 : Nat)) - 1).toNat =
            (cl >>> 1).toNat - 1 := by
          rw [bv64_sub_c1 _ (by rw [bv64_lshr1_u32_toNat]; exact hK1), bv64_lshr1_u32_toNat]
        rw [bv64_add_toNat _ _ (by rw [hSub]; clear hPrev hlt hQ; omega), hSub]
      refine hRd.step (idx := .var _) hCidx
        (by clear hPrev hlt hQ; omega) ?_; qbe_dsimp
      refine ⟨fun hBack => ?_, fun _ => hQ 0#64 (fun h => by cases h)⟩
      have hBackEq : (word32At witBs (offC.toNat + ((cl >>> 1).toNat - 1))).toNat = i + 1 := by
        have ht := congrArg BitVec.toNat (of_decide_eq_true hBack)
        rwa [bv64_u32_toNat, bv64_add1 _ (by rw [hiN]; exact hBi.1), hiN] at ht
      exact hlt (nShellPi.toNat - (i + 1)) _ m hBi.2
        ⟨rfl, i + 1, hiLt, rfl, hNext,
          extend_lt_succ hPrev (fun _ => ⟨hClEv, hK1, hK2, hBackEq⟩)⟩

theorem mulCutLinkCecGateMatch_wp (Γ : Env)
    (hRead : ∀ xs m Q X, readU32Spec xs m Q X → Γ "mul_cut_read_u32" [i64, i64] [i64] xs m Q X) :
    ∀ xs m Q X, cecGateMatchSpec xs m Q X →
      Func.wp Γ mulCutLinkCecGateMatchFn.body xs m Q X := by
  rintro ⟨cecBuf, nPi, nGates, ma, mb, tl, ⟨⟩⟩ m Q X
    ⟨bs, R, hma32, hmb32, htl32, hPiM, hGM, hLen, hL64, hm, hQ⟩
  have hMC : mulCutMaxCount = 268435456 := rfl
  have hRd := rd32Bound_mulCut hRead hm hL64
  dsimp only [Func.wp, mulCutLinkCecGateMatchFn]; qbe_dsimp
  have hma0 := u32_beq_zero_eq_bv64_decide hma32
  have hmb0 := u32_beq_zero_eq_bv64_decide hmb32
  have hma1 := u32_beq_one_eq_bv64_decide hma32
  have hmb1 := u32_beq_one_eq_bv64_decide hmb32
  have hmab := u32_beq_eq_bv64_decide hma32 hmb32
  have htl0 := u32_beq_zero_eq_bv64_decide htl32
  have htlMb := u32_beq_eq_bv64_decide htl32 hmb32
  have htlMa := u32_beq_eq_bv64_decide htl32 hma32
  refine ⟨fun hShT => ?_, fun hShF => ?_⟩
  · have hG : gateMatch { A := nPi.toNat, nodes := readAndPairs bs 5 nGates.toNat } nPi.toNat
        (UInt32.ofNat ma.toNat) (UInt32.ofNat mb.toNat) (UInt32.ofNat tl.toNat) = true := by
      unfold gateMatch; rw [hma0, hmb0, htl0, hma1, htlMb, hmb1, htlMa, hmab, hShT]; rfl
    rwa [hG] at hQ
  · have hOddEq : (UInt32.ofNat tl.toNat &&& 1 == 0) = decide ((tl &&& 1) = 0) := by
      have h1 : (UInt32.ofNat tl.toNat &&& 1).toNat = (tl &&& 1).toNat := by
        rw [u32_and1_toNat, u32_ofNat_toNat_lt htl32, bv64_and1_toNat]
      have h2 := u32_beq_zero_eq_bv64_decide (a := tl &&& 1) (by rw [bv64_and1_toNat]; omega)
      have h3 : UInt32.ofNat (tl &&& 1).toNat = UInt32.ofNat tl.toNat &&& 1 := by
        rw [← h1]; exact u32_ofNat_eq_self _
      rwa [h3] at h2
    refine ⟨fun hNeg => ?_, fun hEven => ?_⟩
    · have hEvF : decide ((tl &&& 1) = 0) = false :=
        decide_eq_false (of_decide_eq_true hNeg)
      have hG : gateMatch { A := nPi.toNat, nodes := readAndPairs bs 5 nGates.toNat }
          nPi.toNat (UInt32.ofNat ma.toNat) (UInt32.ofNat mb.toNat)
          (UInt32.ofNat tl.toNat) = false := by
        unfold gateMatch
        rw [hma0, hmb0, htl0, hma1, htlMb, hmb1, htlMa, hmab, hShF, hOddEq, hEvF]; rfl
      rwa [hG] at hQ
    · have hEvenT : decide ((tl &&& 1) = 0) = true :=
        decide_eq_true (eq_of_ne_false hEven)
      have htv : (tl >>> (1 : Nat)).toNat = tl.toNat / 2 := bv64_lshr_toNat tl 1
      have htlLsr : (UInt32.ofNat tl.toNat >>> 1).toNat = tl.toNat / 2 := by
        rw [u32_lsr1_toNat, u32_ofNat_toNat_lt htl32]
      refine ⟨fun hGtB => ?_, fun hLeB => ?_⟩
      · have hGt : nPi.toNat < tl.toNat / 2 := by
          have := bv64_ult_true_iff.mp hGtB; rwa [htv] at this
        have hti : ((tl >>> (1 : Nat)) - nPi - 1).toNat = tl.toNat / 2 - nPi.toNat - 1 := by
          have h1 : ((tl >>> (1 : Nat)) - nPi).toNat = tl.toNat / 2 - nPi.toNat := by
            rw [bv64_sub_toNat (by rw [htv]; omega), htv]
          rw [bv64_sub_c1 _ (by rw [h1]; omega), h1]
        refine ⟨fun hInB => ?_, fun hOutB => ?_⟩
        · have hIn : tl.toNat / 2 - nPi.toNat - 1 < nGates.toNat := by
            have := bv64_ult_true_iff.mp hInB; rwa [hti] at this
          let ti := tl.toNat / 2 - nPi.toNat - 1
          have hIdxA : ((5 : BitVec 64) + (((tl >>> (1 : Nat)) - nPi - 1) <<< (1 : Nat))).toNat =
              5 + 2 * ti := by
            have h2 : (((tl >>> (1 : Nat)) - nPi - 1) <<< (1 : Nat)).toNat = 2 * ti := by
              rw [bv64_shl1 _ (by rw [hti]; omega), hti]
            rw [bv64_add_toNat _ _ (by rw [h2]; change 5 + _ < _; omega), h2]; rfl
          refine hRd.pair hL64 hIdxA (by omega) ?_; qbe_dsimp
          let taW := word32At bs (5 + 2 * ti)
          let tbW := word32At bs (5 + 2 * ti + 1)
          have heq1 : (UInt32.ofNat ma.toNat == taW) = decide (ma = BitVec.ofNat 64 taW.toNat) := by
            have h := u32_beq_eq_bv64_decide hma32 (by rw [bv64_u32_toNat]; exact taW.toNat_lt)
            rwa [bv64_u32_toNat, u32_ofNat_eq_self] at h
          have heq2 : (UInt32.ofNat mb.toNat == tbW) = decide (mb = BitVec.ofNat 64 tbW.toNat) := by
            have h := u32_beq_eq_bv64_decide hmb32 (by rw [bv64_u32_toNat]; exact tbW.toNat_lt)
            rwa [bv64_u32_toNat, u32_ofNat_eq_self] at h
          have heq3 : (UInt32.ofNat ma.toNat == tbW) = decide (ma = BitVec.ofNat 64 tbW.toNat) := by
            have h := u32_beq_eq_bv64_decide hma32 (by rw [bv64_u32_toNat]; exact tbW.toNat_lt)
            rwa [bv64_u32_toNat, u32_ofNat_eq_self] at h
          have heq4 : (UInt32.ofNat mb.toNat == taW) = decide (mb = BitVec.ofNat 64 taW.toNat) := by
            have h := u32_beq_eq_bv64_decide hmb32 (by rw [bv64_u32_toNat]; exact taW.toNat_lt)
            rwa [bv64_u32_toNat, u32_ofNat_eq_self] at h
          have hG : gateMatch { A := nPi.toNat, nodes := readAndPairs bs 5 nGates.toNat }
              nPi.toNat (UInt32.ofNat ma.toNat) (UInt32.ofNat mb.toNat)
              (UInt32.ofNat tl.toNat) =
              ((decide (ma = BitVec.ofNat 64 taW.toNat) &&
                decide (mb = BitVec.ofNat 64 tbW.toNat)) ||
               (decide (ma = BitVec.ofNat 64 tbW.toNat) &&
                decide (mb = BitVec.ofNat 64 taW.toNat))) := by
            unfold gateMatch
            rw [hma0, hmb0, htl0, hma1, htlMb, hmb1, htlMa, hmab, hShF, hOddEq, hEvenT]
            dsimp only [↓reduceIte]; rw [htlLsr]
            have hB : (decide (nPi.toNat < tl.toNat / 2) &&
                decide (tl.toNat / 2 - nPi.toNat - 1 <
                  (readAndPairs bs 5 nGates.toNat).size)) = true := by
              simp [readAndPairs, hGt, hIn]
            simp only [Bool.false_eq_true, ↓reduceIte, hB, link_readAndPairs_getD hIn]
            dsimp only [taW, tbW, ti] at heq1 heq2 heq3 heq4
            rw [heq1, heq2, heq3, heq4]
          dsimp only [taW, tbW] at hG
          rw [hG] at hQ
          by_cases h : ((decide (ma = BitVec.ofNat 64 (word32At bs (5 + 2 * ti)).toNat) &&
              decide (mb = BitVec.ofNat 64 (word32At bs (5 + 2 * ti + 1)).toNat)) ||
            (decide (ma = BitVec.ofNat 64 (word32At bs (5 + 2 * ti + 1)).toNat) &&
              decide (mb = BitVec.ofNat 64 (word32At bs (5 + 2 * ti)).toNat))) = true
          · simpa [h] using hQ
          · simp only [Bool.not_eq_true] at h; simpa [h] using hQ
        · have hOut : ¬ (tl.toNat / 2 - nPi.toNat - 1 < nGates.toNat) := by
            rw [BitVec.ult, hti] at hOutB; exact of_decide_eq_false hOutB
          have hG : gateMatch { A := nPi.toNat, nodes := readAndPairs bs 5 nGates.toNat }
              nPi.toNat (UInt32.ofNat ma.toNat) (UInt32.ofNat mb.toNat)
              (UInt32.ofNat tl.toNat) = false := by
            unfold gateMatch
            rw [hma0, hmb0, htl0, hma1, htlMb, hmb1, htlMa, hmab, hShF, hOddEq, hEvenT]
            dsimp only [↓reduceIte]; rw [htlLsr]; simp [readAndPairs, hGt, hOut]
          rwa [hG] at hQ
      · have hNotGt : ¬ (nPi.toNat < tl.toNat / 2) := by
          rw [BitVec.ult, htv] at hLeB; exact of_decide_eq_false hLeB
        have hG : gateMatch { A := nPi.toNat, nodes := readAndPairs bs 5 nGates.toNat }
            nPi.toNat (UInt32.ofNat ma.toNat) (UInt32.ofNat mb.toNat)
            (UInt32.ofNat tl.toNat) = false := by
          unfold gateMatch
          rw [hma0, hmb0, htl0, hma1, htlMb, hmb1, htlMa, hmab, hShF, hOddEq, hEvenT]
          dsimp only [↓reduceIte]; rw [htlLsr]; simp [hNotGt]
        rwa [hG] at hQ

theorem mulCutLinkMapShellLit_wp (Γ : Env)
    (hRead : ∀ xs m Q X, readU32Spec xs m Q X → Γ "mul_cut_read_u32" [i64, i64] [i64] xs m Q X) :
    ∀ xs m Q X, mapShellLitLinkSpec xs m Q X →
      Func.wp Γ mulCutLinkMapShellLitFn.body xs m Q X := by
  rintro ⟨witBuf, offP, offG, nShellPi, lit, ⟨⟩⟩ m Q X
    ⟨witBs, R, nShell, hLit32, hSP, hSh, hBnd, hLP, hLG, hL64, hm, hQ⟩
  have hRd := rd32Bound_mulCut hRead hm hL64
  dsimp only [Func.wp, mulCutLinkMapShellLitFn]; qbe_dsimp
  have hv : (lit >>> (1 : Nat)).toNat = lit.toNat / 2 := bv64_lshr_toNat lit 1
  have huV : (UInt32.ofNat lit.toNat >>> 1).toNat = lit.toNat / 2 := by
    rw [u32_lsr1_toNat, u32_ofNat_toNat_lt hLit32]
  refine ⟨fun hIs0 => ?_, fun hNe0 => ?_⟩
  · have hv0 : lit.toNat / 2 = 0 := by
      have ht := congrArg BitVec.toNat (of_decide_eq_true hIs0); rwa [hv] at ht
    have hM : mapShellToCecLit nShellPi.toNat (readWords witBs offP.toNat nShellPi.toNat)
        (readWords witBs offG.toNat nShell) (UInt32.ofNat lit.toNat) = UInt32.ofNat lit.toNat := by
      unfold mapShellToCecLit; rw [huV]; simp [hv0]
    rw [hM, u32_ofNat_toNat_lt hLit32, BitVec.ofNat_toNat] at hQ; exact hQ
  · have hvPos : lit.toNat / 2 ≠ 0 := fun h0 =>
      of_decide_eq_false hNe0 (BitVec.eq_of_toNat_eq (by rw [hv]; exact h0))
    refine ⟨fun hIsPi => ?_, fun hGtPi => ?_⟩
    · have hvLe : lit.toNat / 2 ≤ nShellPi.toNat := by
        have := bv64_ule_true_iff.mp hIsPi; rwa [hv] at this
      have hIdx : (offP + ((lit >>> (1 : Nat)) - 1)).toNat =
          offP.toNat + (lit.toNat / 2 - 1) := by
        have h1 : ((lit >>> (1 : Nat)) - 1).toNat = lit.toNat / 2 - 1 := by
          rw [bv64_sub_c1 _ (by rw [hv]; omega), hv]
        rw [bv64_add_toNat _ _ (by rw [h1]; omega), h1]
      refine hRd.step (idx := .var _) hIdx (by omega) ?_; qbe_dsimp
      let cl := word32At witBs (offP.toNat + (lit.toNat / 2 - 1))
      refine ⟨fun hUn => ?_, fun hNotUn => ?_⟩
      · have hEqUn := link_bv64_eq_unmapped (of_decide_eq_true hUn)
        have hM : mapShellToCecLit nShellPi.toNat (readWords witBs offP.toNat nShellPi.toNat)
            (readWords witBs offG.toNat nShell) (UInt32.ofNat lit.toNat) = mulCutLinkUnmapped := by
          unfold mapShellToCecLit; rw [huV]
          simp [hvPos, hvLe, link_readWords_getD (by omega : lit.toNat / 2 - 1 < nShellPi.toNat),
            hEqUn]
        rwa [hM] at hQ
      · have hNeUn := link_bv64_ne_unmapped (of_decide_eq_false hNotUn)
        have hM : mapShellToCecLit nShellPi.toNat (readWords witBs offP.toNat nShellPi.toNat)
            (readWords witBs offG.toNat nShell) (UInt32.ofNat lit.toNat) =
            cl ^^^ (UInt32.ofNat lit.toNat &&& 1) := by
          unfold mapShellToCecLit; rw [huV]
          simp [hvPos, hvLe, link_readWords_getD (by omega : lit.toNat / 2 - 1 < nShellPi.toNat),
            hNeUn, cl]
        rw [hM] at hQ
        have hXor := u32_ofNat_xor_and1_bv64 cl.toNat_lt hLit32
        rw [u32_ofNat_eq_self, BitVec.ofNat_toNat, BitVec.setWidth_eq] at hXor
        rwa [hXor]
    · have hvGt : nShellPi.toNat < lit.toNat / 2 := by
        have := bv64_ule_false_iff.mp hGtPi; rwa [hv] at this
      have hIdx : (offG + ((lit >>> (1 : Nat)) - nShellPi - 1)).toNat =
          offG.toNat + (lit.toNat / 2 - nShellPi.toNat - 1) := by
        have h1 : ((lit >>> (1 : Nat)) - nShellPi).toNat = lit.toNat / 2 - nShellPi.toNat := by
          rw [bv64_sub_toNat (by rw [hv]; omega), hv]
        have h2 : ((lit >>> (1 : Nat)) - nShellPi - 1).toNat =
            lit.toNat / 2 - nShellPi.toNat - 1 := by
          rw [bv64_sub_c1 _ (by rw [h1]; omega), h1]
        rw [bv64_add_toNat _ _ (by rw [h2]; omega), h2]
      refine hRd.step (idx := .var _) hIdx (by omega) ?_; qbe_dsimp
      let gl := word32At witBs (offG.toNat + (lit.toNat / 2 - nShellPi.toNat - 1))
      have hM : mapShellToCecLit nShellPi.toNat (readWords witBs offP.toNat nShellPi.toNat)
          (readWords witBs offG.toNat nShell) (UInt32.ofNat lit.toNat) =
          gl ^^^ (UInt32.ofNat lit.toNat &&& 1) := by
        unfold mapShellToCecLit; rw [huV]
        simp [hvPos, Nat.not_le.mpr hvGt,
          link_readWords_getD (by omega : lit.toNat / 2 - nShellPi.toNat - 1 < nShell), gl]
      rw [hM] at hQ
      have hXor := u32_ofNat_xor_and1_bv64 gl.toNat_lt hLit32
      rw [u32_ofNat_eq_self, BitVec.ofNat_toNat, BitVec.setWidth_eq] at hXor
      rwa [hXor]

theorem mulCutLinkCheckShellGates_wp (Γ : Env)
    (hRead : ∀ xs m Q X, readU32Spec xs m Q X → Γ "mul_cut_read_u32" [i64, i64] [i64] xs m Q X)
    (hMap : ∀ xs m Q X, mapShellLitLinkSpec xs m Q X →
      Γ "mul_cut_link_map_shell_lit" [i64, i64, i64, i64, i64] [i64] xs m Q X)
    (hGm : ∀ xs m Q X, cecGateMatchSpec xs m Q X →
      Γ "mul_cut_link_cec_gate_match" [i64, i64, i64, i64, i64, i64] [i64] xs m Q X) :
    ∀ xs m Q X, checkShellGatesSpec xs m Q X →
      Func.wp Γ mulCutLinkCheckShellGatesFn.body xs m Q X := by
  rintro ⟨shellCecBuf, cutBuf, witBuf, offP, offG, ⟨⟩⟩ m Q X
    ⟨cecBs, cutBs, witBs, Rcec, Rcut, Rwit, h20, h24,
     hPiM, hCutM, hOutM, hTgtM, hLaneM, hShM, hSP, hCP, hCG,
     hCecL, hCec64, hCutL, hCut64, hWP, hWG, hW64, hmCec, hmCut, hmWit, hQ⟩
  have hMC : mulCutMaxCount = 268435456 := rfl
  have hRdCut := rd32Bound_mulCut hRead hmCut hCut64
  have hRdCec := rd32Bound_mulCut hRead hmCec hCec64
  have hRdWit := rd32Bound_mulCut hRead hmWit hW64
  let nPi := (word32At cutBs 0).toNat
  let nCut := (word32At cutBs 1).toNat
  let nOut := (word32At cutBs 2).toNat
  let nTgt := (word32At cutBs 3).toNat
  let nLane := (word32At cutBs 4).toNat
  let nShell := (word32At cutBs 5).toNat
  let nShellPi := nPi + nCut
  let offShell := 6 + 2 * nTgt + nOut + 2 * nLane + nCut + nLane
  let cecNPi := (word32At cecBs 2).toNat
  let cecNG := (word32At cecBs 3).toNat
  dsimp only [Func.wp, mulCutLinkCheckShellGatesFn]
  refine hRdCut.hdr6 h24 ?_; qbe_dsimp
  refine hRdCec.imm 2 (by decide) (by omega) <|
    hRdCec.imm 3 (by decide) (by omega) ?_
  qbe_dsimp
  have ⟨_, _, hOffShBv, _, _⟩ := mulCutHeaderOffsets_eq cutBs hCutM hOutM hTgtM hLaneM hShM
  have hSPbv : (BitVec.ofNat 64 nPi + BitVec.ofNat 64 nCut).toNat = nShellPi := by
    rw [bv64_add_toNat _ _ (by rw [bv64_u32_toNat, bv64_u32_toNat]; omega),
        bv64_u32_toNat, bv64_u32_toNat]
  have hLim0 : (BitVec.ofNat 64 nPi + BitVec.ofNat 64 nCut + 1).toNat = nShellPi + 1 := by
    rw [bv64_add1 _ (by rw [hSPbv]; omega), hSPbv]
  let piToCec := readWords witBs offP.toNat nShellPi
  let gateMap := readWords witBs offG.toNat nShell
  refine wp_loop_group
    (fun rem (jV, ()) mL => m = mL ∧ ∃ j : Nat, j ≤ nShell ∧ rem = nShell - j ∧
      jV = BitVec.ofNat 64 j ∧
      ∀ k < j,
        let (la, lb) := (readAndPairs cutBs offShell nShell).getD k (0, 0)
        let ma := mapShellToCecLit nShellPi piToCec gateMap la
        let mb := mapShellToCecLit nShellPi piToCec gateMap lb
        (la >>> 1).toNat < nShellPi + 1 + k ∧ (lb >>> 1).toNat < nShellPi + 1 + k ∧
        ma ≠ mulCutLinkUnmapped ∧ mb ≠ mulCutLinkUnmapped ∧
        gateMatch { A := cecNPi, nodes := readAndPairs cecBs 5 cecNG } cecNPi ma mb
          (gateMap.getD k 0) = true)
    ?_ (fun J hJ => by
      qbe_dsimp; exact hJ nShell (0#64, ()) m
        ⟨rfl, 0, Nat.zero_le _, Nat.sub_zero _, rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩)
  rintro J rem ⟨jV, ⟨⟩⟩ mL hlt ⟨rfl, j, hjLe, hrem, rfl, hPrev⟩
  subst hrem; qbe_dsimp
  have hB : j < 2 ^ 64 ∧ j + 1 < 2 ^ 64 := by clear hPrev hlt hQ; omega
  have hjN := bv64_ofNat_toNat_lt hB.1
  have hShN := bv64_u32_toNat (word32At cutBs 5)
  refine ⟨fun hDone => ?_, fun hCont => ?_⟩
  · have hGe := bv64_ule_true_iff.mp hDone; rw [hjN, hShN] at hGe
    exact hQ 1#64 fun _ k hk => hPrev k (Nat.lt_of_lt_of_le hk hGe)
  · have hjLt := bv64_ule_false_iff.mp hCont; rw [hjN, hShN] at hjLt
    have hIa : ((6 : BitVec 64) + (BitVec.ofNat 64 nTgt <<< (1 : Nat)) + BitVec.ofNat 64 nOut +
        (BitVec.ofNat 64 nLane <<< (1 : Nat)) + BitVec.ofNat 64 nCut + BitVec.ofNat 64 nLane +
        (BitVec.ofNat 64 j <<< (1 : Nat))).toNat = offShell + 2 * j := by
      have hj2 : (BitVec.ofNat 64 j <<< (1 : Nat)).toNat = 2 * j := by
        rw [bv64_shl1 _ (by rw [hjN]; clear hPrev hlt hQ; omega), hjN]
      rw [bv64_add_toNat _ _ (by rw [hOffShBv, hj2]; clear hPrev hlt hQ; omega), hOffShBv, hj2]
    refine hRdCut.pair hCut64 hIa (by clear hPrev hlt hQ; omega) ?_; qbe_dsimp
    let la := word32At cutBs (offShell + 2 * j)
    let lb := word32At cutBs (offShell + 2 * j + 1)
    refine ⟨fun hOkAB => ?_, fun _ => hQ 0#64 (fun h => by cases h)⟩
    have hLim : (BitVec.ofNat 64 nPi + BitVec.ofNat 64 nCut + 1 + BitVec.ofNat 64 j).toNat =
        nShellPi + 1 + j := by
      rw [bv64_add_toNat _ _ (by rw [hLim0, hjN]; clear hPrev hlt hQ; omega), hLim0, hjN]
    qbe_bool_hyp hOkAB; rw [hLim] at hOkAB
    rcases hOkAB with ⟨hLaBnd, hLbBnd⟩
    let ma := mapShellToCecLit nShellPi piToCec gateMap la
    let mb := mapShellToCecLit nShellPi piToCec gateMap lb
    refine stepCall (fun (r, ()) m1 => m = m1 ∧ r = BitVec.ofNat 64 ma.toNat)
      (by dsimp only [vals, Arg.val]; exact hMap _ m _ X ⟨witBs, Rwit, nShell,
        by rw [bv64_u32_toNat]; exact la.toNat_lt,
        by rw [hSPbv]; exact hSP, hShM,
        by rw [bv64_u32_toNat, hSPbv]; rw [u32_lsr1_toNat] at hLaBnd
           exact Nat.lt_trans hLaBnd (by clear hPrev hlt hQ; omega),
        by rw [hSPbv]; exact hWP, hWG, hW64, hmWit,
        ⟨rfl, by rw [hSPbv, bv64_u32_toNat, u32_ofNat_eq_self]⟩⟩)
      fun ⟨rA, ⟨⟩⟩ m1 ⟨hm1, hrA⟩ => ?_
    subst hm1 hrA
    refine stepCall (fun (r, ()) m2 => m = m2 ∧ r = BitVec.ofNat 64 mb.toNat)
      (by dsimp only [vals, Arg.val]; exact hMap _ m _ X ⟨witBs, Rwit, nShell,
        by rw [bv64_u32_toNat]; exact lb.toNat_lt,
        by rw [hSPbv]; exact hSP, hShM,
        by rw [bv64_u32_toNat, hSPbv]; rw [u32_lsr1_toNat] at hLbBnd
           exact Nat.lt_trans hLbBnd (by clear hPrev hlt hQ; omega),
        by rw [hSPbv]; exact hWP, hWG, hW64, hmWit,
        ⟨rfl, by rw [hSPbv, bv64_u32_toNat, u32_ofNat_eq_self]⟩⟩)
      fun ⟨rB, ⟨⟩⟩ m2 ⟨hm2, hrB⟩ => ?_
    subst hm2 hrB; qbe_dsimp
    refine ⟨fun hMOk => ?_, fun _ => hQ 0#64 (fun h => by cases h)⟩
    qbe_bool_hyp hMOk
    have hMaNe := link_bv64_ne_unmapped hMOk.1
    have hMbNe := link_bv64_ne_unmapped hMOk.2
    have hGIdx : (offG + BitVec.ofNat 64 j).toNat = offG.toNat + j := by
      rw [bv64_add_toNat _ _ (by rw [hjN]; clear hPrev hlt hQ; omega), hjN]
    refine hRdWit.step (idx := .var _) hGIdx (by clear hPrev hlt hQ; omega) ?_
    let tl := word32At witBs (offG.toNat + j)
    refine stepCall (fun (rgm, ()) m3 => m = m3 ∧
        rgm = BitVec.ofNat 64 (if gateMatch { A := cecNPi, nodes := readAndPairs cecBs 5 cecNG }
          cecNPi ma mb tl then 1 else 0))
      (by dsimp only [vals, Arg.val]; exact hGm _ m _ X ⟨cecBs, Rcec,
        by rw [bv64_u32_toNat]; exact ma.toNat_lt,
        by rw [bv64_u32_toNat]; exact mb.toNat_lt,
        by rw [bv64_u32_toNat]; exact tl.toNat_lt,
        by rw [bv64_u32_toNat]; exact hCP,
        by rw [bv64_u32_toNat]; exact hCG,
        by rw [bv64_u32_toNat]; exact hCecL,
        hCec64, hmCec, ⟨rfl, by simp only [bv64_u32_toNat, u32_ofNat_eq_self]; rfl⟩⟩)
      fun ⟨rgm, ⟨⟩⟩ m3 ⟨hm3, hrgm⟩ => ?_
    subst hm3 hrgm; qbe_dsimp
    refine ⟨fun hGmOk => ?_, fun _ => hQ 0#64 (fun h => by cases h)⟩
    have hGmTrue : gateMatch { A := cecNPi, nodes := readAndPairs cecBs 5 cecNG }
        cecNPi ma mb tl = true := by
      have h1 := of_decide_eq_true hGmOk
      cases hg : gateMatch { A := cecNPi, nodes := readAndPairs cecBs 5 cecNG } cecNPi ma mb tl
      · simp [hg] at h1
      · rfl
    refine hlt (nShell - (j + 1)) _ m (by clear hPrev hlt hQ; omega)
      ⟨rfl, j + 1, hjLt, rfl, bv64_ofNat_add_lit j 1 hB.2, extend_lt_succ hPrev ?_⟩
    rw [link_readAndPairs_getD hjLt]
    dsimp only [gateMap]; rw [link_readWords_getD hjLt]
    exact ⟨hLaBnd, hLbBnd, hMaNe, hMbNe, hGmTrue⟩

theorem mulCutLinkCheckShellOuts_wp (Γ : Env)
    (hRead : ∀ xs m Q X, readU32Spec xs m Q X → Γ "mul_cut_read_u32" [i64, i64] [i64] xs m Q X)
    (hMap : ∀ xs m Q X, mapShellLitLinkSpec xs m Q X →
      Γ "mul_cut_link_map_shell_lit" [i64, i64, i64, i64, i64] [i64] xs m Q X) :
    ∀ xs m Q X, checkShellOutsSpec xs m Q X →
      Func.wp Γ mulCutLinkCheckShellOutsFn.body xs m Q X := by
  rintro ⟨shellCecBuf, cutBuf, witBuf, offP, offG, side, ⟨⟩⟩ m Q X
    ⟨cecBs, cutBs, witBs, Rcec, Rcut, Rwit, h20, h24, hSide,
     hPiM, hCutM, hOutM, hTgtM, hLaneM, hShM, hSP, hCG,
     hCecL, hCec64, hCutL, hCut64, hWP, hWG, hW64, hmCec, hmCut, hmWit, hQ⟩
  have hMC : mulCutMaxCount = 268435456 := rfl
  have hRdCut := rd32Bound_mulCut hRead hmCut hCut64
  have hRdCec := rd32Bound_mulCut hRead hmCec hCec64
  let nPi := (word32At cutBs 0).toNat
  let nCut := (word32At cutBs 1).toNat
  let nOut := (word32At cutBs 2).toNat
  let nTgt := (word32At cutBs 3).toNat
  let nLane := (word32At cutBs 4).toNat
  let nShell := (word32At cutBs 5).toNat
  let nShellPi := nPi + nCut
  let offShellOuts := 6 + 2 * nTgt + nOut + 2 * nLane + nCut + nLane + 2 * nShell
  let cecNG := (word32At cecBs 3).toNat
  dsimp only [Func.wp, mulCutLinkCheckShellOutsFn]
  refine hRdCut.hdr6 h24 <|
    hRdCec.imm 3 (by decide) (by omega) ?_
  qbe_dsimp
  have ⟨_, _, _, hOffSoBv, _⟩ := mulCutHeaderOffsets_eq cutBs hCutM hOutM hTgtM hLaneM hShM
  have hSPbv : (BitVec.ofNat 64 nPi + BitVec.ofNat 64 nCut).toNat = nShellPi := by
    rw [bv64_add_toNat _ _ (by rw [bv64_u32_toNat, bv64_u32_toNat]; omega),
        bv64_u32_toNat, bv64_u32_toNat]
  have hCecOff : ((5 : BitVec 64) + (BitVec.ofNat 64 cecNG <<< (1 : Nat))).toNat =
      5 + 2 * cecNG := by
    have hcg2 : (BitVec.ofNat 64 cecNG <<< (1 : Nat)).toNat = 2 * cecNG := by
      rw [bv64_shl1 _ (by rw [bv64_u32_toNat]; omega), bv64_u32_toNat]
    rw [bv64_add_toNat _ _ (by rw [hcg2]; change 5 + _ < _; omega), hcg2]; rfl
  have hLim : (BitVec.ofNat 64 nPi + BitVec.ofNat 64 nCut + 1 + BitVec.ofNat 64 nShell).toNat =
      nShellPi + 1 + nShell := by
    have h1 : (BitVec.ofNat 64 nPi + BitVec.ofNat 64 nCut + 1).toNat = nShellPi + 1 := by
      rw [bv64_add1 _ (by rw [hSPbv]; omega), hSPbv]
    rw [bv64_add_toNat _ _ (by rw [h1, bv64_u32_toNat]; omega), h1, bv64_u32_toNat]
  let piToCec := readWords witBs offP.toNat nShellPi
  let gateMap := readWords witBs offG.toNat nShell
  refine wp_loop_group
    (fun rem (oV, ()) mL => m = mL ∧ ∃ o : Nat, o ≤ nOut ∧ rem = nOut - o ∧
      oV = BitVec.ofNat 64 o ∧
      ∀ k < o,
        let sl := (readWords cutBs offShellOuts nOut).getD k 0
        let ms := mapShellToCecLit nShellPi piToCec gateMap sl
        (sl >>> 1).toNat < nShellPi + 1 + nShell ∧ ms ≠ mulCutLinkUnmapped ∧
        ms = word32At cecBs (5 + 2 * cecNG + 2 * k + side.toNat))
    ?_ (fun J hJ => by
      qbe_dsimp; exact hJ nOut (0#64, ()) m
        ⟨rfl, 0, Nat.zero_le _, Nat.sub_zero _, rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩)
  rintro J rem ⟨oV, ⟨⟩⟩ mL hlt ⟨rfl, o, hoLe, hrem, rfl, hPrev⟩
  subst hrem; qbe_dsimp
  have hB : o < 2 ^ 64 ∧ o + 1 < 2 ^ 64 := by clear hPrev hlt hQ; omega
  have hoN := bv64_ofNat_toNat_lt hB.1
  have hOutN := bv64_u32_toNat (word32At cutBs 2)
  refine ⟨fun hDone => ?_, fun hCont => ?_⟩
  · have hGe := bv64_ule_true_iff.mp hDone; rw [hoN, hOutN] at hGe
    exact hQ 1#64 fun _ k hk => hPrev k (Nat.lt_of_lt_of_le hk hGe)
  · have hoLt := bv64_ule_false_iff.mp hCont; rw [hoN, hOutN] at hoLt
    have hOi : ((6 : BitVec 64) + (BitVec.ofNat 64 nTgt <<< (1 : Nat)) + BitVec.ofNat 64 nOut +
        (BitVec.ofNat 64 nLane <<< (1 : Nat)) + BitVec.ofNat 64 nCut + BitVec.ofNat 64 nLane +
        (BitVec.ofNat 64 nShell <<< (1 : Nat)) + BitVec.ofNat 64 o).toNat = offShellOuts + o := by
      rw [bv64_add_toNat _ _ (by rw [hOffSoBv, hoN]; clear hPrev hlt hQ; omega), hOffSoBv, hoN]
    refine hRdCut.step (idx := .var _) hOi (by clear hPrev hlt hQ; omega) ?_; qbe_dsimp
    let sl := word32At cutBs (offShellOuts + o)
    refine ⟨fun hInB => ?_, fun _ => hQ 0#64 (fun h => by cases h)⟩
    have hSlBnd : (sl >>> 1).toNat < nShellPi + 1 + nShell := by
      have := bv64_ult_true_iff.mp hInB
      rwa [bv64_lshr1_u32_toNat, hLim] at this
    let ms := mapShellToCecLit nShellPi piToCec gateMap sl
    refine stepCall (fun (r, ()) m1 => m = m1 ∧ r = BitVec.ofNat 64 ms.toNat)
      (by dsimp only [vals, Arg.val]; exact hMap _ m _ X ⟨witBs, Rwit, nShell,
        by rw [bv64_u32_toNat]; exact sl.toNat_lt,
        by rw [hSPbv]; exact hSP, hShM,
        by rw [bv64_u32_toNat, hSPbv]; rw [u32_lsr1_toNat] at hSlBnd; exact hSlBnd,
        by rw [hSPbv]; exact hWP, hWG, hW64, hmWit,
        ⟨rfl, by rw [hSPbv, bv64_u32_toNat, u32_ofNat_eq_self]⟩⟩)
      fun ⟨rM, ⟨⟩⟩ m1 ⟨hm1, hrM⟩ => ?_
    subst hm1 hrM; qbe_dsimp
    refine ⟨fun hMOk => ?_, fun _ => hQ 0#64 (fun h => by cases h)⟩
    have hMsNe := link_bv64_ne_unmapped (of_decide_eq_true hMOk)
    have hCo : ((5 : BitVec 64) + (BitVec.ofNat 64 cecNG <<< (1 : Nat)) +
        (BitVec.ofNat 64 o <<< (1 : Nat)) + side).toNat = 5 + 2 * cecNG + 2 * o + side.toNat := by
      have ho2 : (BitVec.ofNat 64 o <<< (1 : Nat)).toNat = 2 * o := by
        rw [bv64_shl1 _ (by rw [hoN]; clear hPrev hlt hQ; omega), hoN]
      have h1 : ((5 : BitVec 64) + (BitVec.ofNat 64 cecNG <<< (1 : Nat)) +
          (BitVec.ofNat 64 o <<< (1 : Nat))).toNat = 5 + 2 * cecNG + 2 * o := by
        rw [bv64_add_toNat _ _ (by rw [hCecOff, ho2]; clear hPrev hlt hQ; omega), hCecOff, ho2]
      rw [bv64_add_toNat _ _ (by rw [h1]; clear hPrev hlt hQ; omega), h1]
    refine hRdCec.step (idx := .var _) hCo (by clear hPrev hlt hQ; omega) ?_; qbe_dsimp
    refine ⟨fun hEq => ?_, fun _ => hQ 0#64 (fun h => by cases h)⟩
    have hMsEq := u32_eq_of_bv64_eq (of_decide_eq_true hEq)
    refine hlt (nOut - (o + 1)) _ m (by clear hPrev hlt hQ; omega)
      ⟨rfl, o + 1, hoLt, rfl, bv64_ofNat_add_lit o 1 hB.2, extend_lt_succ hPrev ?_⟩
    rw [link_readWords_getD hoLt]
    exact ⟨hSlBnd, hMsNe, hMsEq⟩

end

end LeanQbe.T.Examples.Cec.MulCutNative
