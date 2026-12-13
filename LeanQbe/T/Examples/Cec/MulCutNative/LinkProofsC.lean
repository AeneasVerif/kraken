/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cec.MulCutNative.LinkProofsB
meta import LeanQbe.T.Examples.Cec.NativeWpProofKit
import LeanQbe.T.Logic.Rules

/-!
# Read-Only WP Proofs for `MulCutNative` v2 — Part C (Top-Level Linkage & Cut Coverage)
  (`LeanQbe.T.Examples.Cec.MulCutNative.LinkProofsC`)

Strictly `<= std3` (`0` `sorry`, `0` warnings) WP specifications and proofs for the final `7`
functions of `mulCutLinkFns` (`check_slices`, `check_cut_cover`, `check_all_lanes`, `check_dims`,
`check_tgt_part`, `check_shell_part`, and `mul_cut_link_check`), backed by `Cec.NativeWpProofKit`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cec.MulCutNative

open Std.ExtHashMap
open LeanQbe.T LeanQbe.T.ProofUtil
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Cec.Ref
open LeanQbe.T.Examples.Cec.NativeWpProofKit

public section

/-! ## 1. Function Specifications (Part C: 7 Functions) -/

def checkSlicesSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (witBuf, offSlices, nCut, nLanes, ()) m Q _ =>
    ∃ (witBs : List UInt8) (R : Mem 64 → Prop),
      nCut.toNat < mulCutMaxCount ∧ nLanes.toNat ≤ mulCutLinkMaxLanes ∧
      4 * (offSlices.toNat + 2 * nLanes.toNat) ≤ witBs.length ∧ witBs.length ≤ 2 ^ 64 ∧
      (bytes witBuf witBs ⋆ R) m ∧
      ∀ rc : BitVec 64,
        (rc = 1#64 → ∀ k < nLanes.toNat,
          let lo := (word32At witBs (offSlices.toNat + 2 * k)).toNat
          let sl := (word32At witBs (offSlices.toNat + 2 * k + 1)).toNat
          1 ≤ sl ∧ sl ≤ mulCutLinkMaxSliceLen ∧ lo + sl ≤ nCut.toNat) →
        Q (rc, ()) m

def checkCutCoverSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (witBuf, offCutToLane, offSlices, nCut, nLanes, ()) m Q _ =>
    ∃ (witBs : List UInt8) (R : Mem 64 → Prop),
      nCut.toNat < mulCutMaxCount ∧ 1 ≤ nLanes.toNat ∧ nLanes.toNat ≤ mulCutLinkMaxLanes ∧
      4 * (offCutToLane.toNat + nCut.toNat) ≤ witBs.length ∧
      4 * (offSlices.toNat + 2 * nLanes.toNat) ≤ witBs.length ∧ witBs.length ≤ 2 ^ 64 ∧
      (bytes witBuf witBs ⋆ R) m ∧
      ∀ rc : BitVec 64,
        (rc = 1#64 →
          let slices := (List.range nLanes.toNat).map fun k =>
            ((word32At witBs (offSlices.toNat + 2 * k)).toNat,
             (word32At witBs (offSlices.toNat + 2 * k + 1)).toNat)
          let cutToLane := readWords witBs offCutToLane.toNat nCut.toNat
          (∀ k < nLanes.toNat,
            let lo := (word32At witBs (offSlices.toNat + 2 * k)).toNat
            let sl := (word32At witBs (offSlices.toNat + 2 * k + 1)).toNat
            1 ≤ sl ∧ sl ≤ mulCutLinkMaxSliceLen ∧ lo + sl ≤ nCut.toNat) ∧
          (∀ c < nCut.toNat,
            let l := (cutToLane.getD c 0).toNat
            ∃ sl, slices[l]? = some sl ∧ sl.1 ≤ c ∧ c < sl.1 + sl.2)) →
        Q (rc, ()) m

def checkAllLanesSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (bvpBuf, bvpLen, witBuf, witWords, goldBuf, implBuf, ()) m Q _ =>
    ∃ (bvpBs witBs goldBs implBs : List UInt8) (Rb Rw Rg Ri : Mem 64 → Prop),
      let nPi := (word32At goldBs 0).toNat
      let nCut := (word32At goldBs 1).toNat
      let nOutG := (word32At goldBs 2).toNat
      let nTgtG := (word32At goldBs 3).toNat
      let nLaneG := (word32At goldBs 4).toNat
      let nShellG := (word32At goldBs 5).toNat
      let nOutI := (word32At implBs 2).toNat
      let nTgtI := (word32At implBs 3).toNat
      let nLaneI := (word32At implBs 4).toNat
      let nShellI := (word32At implBs 5).toNat
      let nLanes := (word32At witBs 2).toNat
      let cecNPi := (word32At witBs 3).toNat
      let offCutToLane := 4 + (nPi + nCut) + cecNPi + nShellG + nShellI
      let offSlices := offCutToLane + nCut
      let offRecs := offSlices + 2 * nLanes
      let offLaneG := 6 + 2 * nTgtG + nOutG
      let offLaneOutsG := offLaneG + 2 * nLaneG
      let offLaneI := 6 + 2 * nTgtI + nOutI
      let offLaneOutsI := offLaneI + 2 * nLaneI
      bvpLen.toNat = bvpBs.length ∧ bvpBs.length < 2 ^ 48 ∧ bvpBs.length % 4 = 0 ∧
      16 ≤ witBs.length ∧ witBs.length = 4 * witWords.toNat ∧ witBs.length ≤ 2 ^ 64 ∧
      24 ≤ goldBs.length ∧ 24 ≤ implBs.length ∧
      (word32At implBs 0).toNat = nPi ∧ (word32At implBs 1).toNat = nCut ∧
      nPi < mulCutMaxCount ∧ nCut < mulCutMaxCount ∧ nPi + nCut < mulCutMaxCount ∧
      nOutG < mulCutMaxCount ∧ nTgtG < mulCutMaxCount ∧
      nLaneG < mulCutMaxCount ∧ nShellG < mulCutMaxCount ∧
      nOutI < mulCutMaxCount ∧ nTgtI < mulCutMaxCount ∧
      nLaneI < mulCutMaxCount ∧ nShellI < mulCutMaxCount ∧
      cecNPi < mulCutMaxCount ∧
      1 ≤ nLanes ∧ nLanes ≤ mulCutLinkMaxLanes ∧ offRecs ≤ witWords.toNat ∧
      4 * (offLaneOutsG + nCut) ≤ goldBs.length ∧ goldBs.length ≤ 2 ^ 64 ∧
      4 * (offLaneOutsI + nCut) ≤ implBs.length ∧ implBs.length ≤ 2 ^ 64 ∧
      (∀ k < nLanes,
        let lo := (word32At witBs (offSlices + 2 * k)).toNat
        let sl := (word32At witBs (offSlices + 2 * k + 1)).toNat
        1 ≤ sl ∧ sl ≤ mulCutLinkMaxSliceLen ∧ lo + sl ≤ nCut) ∧
      (bytes bvpBuf bvpBs ⋆ Rb) m ∧ (bytes witBuf witBs ⋆ Rw) m ∧
      (bytes goldBuf goldBs ⋆ Rg) m ∧ (bytes implBuf implBs ⋆ Ri) m ∧
      ∀ rc : BitVec 64,
        (rc = 1#64 →
          let slices := (List.range nLanes).map fun k =>
            ((word32At witBs (offSlices + 2 * k)).toNat,
             (word32At witBs (offSlices + 2 * k + 1)).toNat)
          ∃ bvpList : List (List UInt8),
            bvpList.length = nLanes ∧
            unpackFramedBytesAux nLanes bvpBs 0 = some (bvpList, bvpBs.length) ∧
            ∀ idx < nLanes,
              ∃ (curBvp : List UInt8) (lo sliceLen : Nat)
                (varToPi piToBvp laneGToBvp laneIToBvp : Array UInt32),
                bvpList[idx]? = some curBvp ∧ slices[idx]? = some (lo, sliceLen) ∧
                bvpLaneValidBs curBvp sliceLen ∧
                let nVars := (word32At curBvp 2).toNat
                let nCore := (word32At curBvp 3).toNat - (2 * (sliceLen - 1) + 2)
                BvpPiMapOk curBvp nPi nVars nCore varToPi piToBvp ∧
                LaneSideOk curBvp (Aig.mk nPi (readAndPairs goldBs offLaneG nLaneG))
                  (readWords goldBs offLaneOutsG nCut) nPi nVars nCore lo sliceLen 0
                  piToBvp laneGToBvp ∧
                LaneSideOk curBvp (Aig.mk nPi (readAndPairs implBs offLaneI nLaneI))
                  (readWords implBs offLaneOutsI nCut) nPi nVars nCore lo sliceLen 1
                  piToBvp laneIToBvp) →
        Q (rc, ()) m

def checkDimsSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (pSub, pShell, pGold, pImpl, buf2, witWords, ()) m Q _ =>
    ∃ (subBs shellBs goldBs implBs bs2 : List UInt8) (Rsub Rsh Rg Ri R2 : Mem 64 → Prop),
      let subNPi := (word32At subBs 2).toNat
      let subNG := (word32At subBs 3).toNat
      let subNO := (word32At subBs 4).toNat
      let shNPi := (word32At shellBs 2).toNat
      let shNO := (word32At shellBs 4).toNat
      let gNPi := (word32At goldBs 0).toNat
      let gNCut := (word32At goldBs 1).toNat
      let gNOut := (word32At goldBs 2).toNat
      let gNTgt := (word32At goldBs 3).toNat
      let gNSh := (word32At goldBs 5).toNat
      let iNPi := (word32At implBs 0).toNat
      let iNCut := (word32At implBs 1).toNat
      let iNOut := (word32At implBs 2).toNat
      let iNTgt := (word32At implBs 3).toNat
      let iNSh := (word32At implBs 5).toNat
      let nLanes := (word32At bs2 2).toNat
      20 ≤ subBs.length ∧ subBs.length ≤ 2 ^ 64 ∧
      20 ≤ shellBs.length ∧ shellBs.length ≤ 2 ^ 64 ∧
      24 ≤ goldBs.length ∧ goldBs.length ≤ 2 ^ 64 ∧
      24 ≤ implBs.length ∧ implBs.length ≤ 2 ^ 64 ∧
      16 ≤ bs2.length ∧ bs2.length ≤ 2 ^ 64 ∧
      shNPi < mulCutMaxCount ∧ gNPi < mulCutMaxCount ∧ gNCut < mulCutMaxCount ∧
      gNSh < mulCutMaxCount ∧ iNSh < mulCutMaxCount ∧
      (bytes pSub subBs ⋆ Rsub) m ∧ (bytes pShell shellBs ⋆ Rsh) m ∧
      (bytes pGold goldBs ⋆ Rg) m ∧ (bytes pImpl implBs ⋆ Ri) m ∧
      (bytes buf2 bs2 ⋆ R2) m ∧
      ∀ rc : BitVec 64,
        (rc = 1#64 →
          subNPi = gNPi ∧ gNPi = iNPi ∧ 1 ≤ gNCut ∧ gNCut = iNCut ∧
          subNO = gNOut ∧ gNOut = iNOut ∧ subNG = gNTgt ∧ gNTgt = iNTgt ∧
          shNO = gNOut ∧ 1 ≤ nLanes ∧ nLanes ≤ mulCutLinkMaxLanes ∧
          (word32At bs2 3).toNat = shNPi ∧ gNPi + gNCut < mulCutMaxCount ∧
          4 + (gNPi + gNCut) + shNPi + gNSh + iNSh + gNCut + 2 * nLanes ≤ witWords.toNat) →
        Q (rc, ()) m

def checkTgtPartSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (pSub, pGold, pImpl, subNG, subNO, ()) m Q _ =>
    ∃ (subBs goldBs implBs : List UInt8) (Rsub Rg Ri : Mem 64 → Prop),
      subNG.toNat < mulCutMaxCount ∧ subNO.toNat < mulCutMaxCount ∧
      4 * (5 + 2 * subNG.toNat + 2 * subNO.toNat) ≤ subBs.length ∧ subBs.length ≤ 2 ^ 64 ∧
      4 * (6 + 2 * subNG.toNat + subNO.toNat) ≤ goldBs.length ∧ goldBs.length ≤ 2 ^ 64 ∧
      4 * (6 + 2 * subNG.toNat + subNO.toNat) ≤ implBs.length ∧ implBs.length ≤ 2 ^ 64 ∧
      (bytes pSub subBs ⋆ Rsub) m ∧ (bytes pGold goldBs ⋆ Rg) m ∧ (bytes pImpl implBs ⋆ Ri) m ∧
      ∀ rc : BitVec 64,
        (rc = 1#64 →
          readAndPairs goldBs 6 subNG.toNat = readAndPairs subBs 5 subNG.toNat ∧
          readAndPairs implBs 6 subNG.toNat = readAndPairs subBs 5 subNG.toNat ∧
          (∀ o < subNO.toNat,
            word32At subBs (5 + 2 * subNG.toNat + 2 * o + 0) =
              word32At goldBs (6 + 2 * subNG.toNat + o)) ∧
          (∀ o < subNO.toNat,
            word32At subBs (5 + 2 * subNG.toNat + 2 * o + 1) =
              word32At implBs (6 + 2 * subNG.toNat + o))) →
        Q (rc, ()) m

def checkShellPartSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (pShell, pGold, pImpl, buf2, nShellPi, shNPi, ()) m Q _ =>
    ∃ (shellBs goldBs implBs bs2 : List UInt8) (Rsh Rg Ri R2 : Mem 64 → Prop),
      let shNG := (word32At shellBs 3).toNat
      let gNPi := (word32At goldBs 0).toNat
      let gNCut := (word32At goldBs 1).toNat
      let gNOut := (word32At goldBs 2).toNat
      let gNTgt := (word32At goldBs 3).toNat
      let gNLane := (word32At goldBs 4).toNat
      let gNSh := (word32At goldBs 5).toNat
      let iNPi := (word32At implBs 0).toNat
      let iNCut := (word32At implBs 1).toNat
      let iNOut := (word32At implBs 2).toNat
      let iNTgt := (word32At implBs 3).toNat
      let iNLane := (word32At implBs 4).toNat
      let iNSh := (word32At implBs 5).toNat
      let offShG := 6 + 2 * gNTgt + gNOut + 2 * gNLane + gNCut + gNLane
      let offShI := 6 + 2 * iNTgt + iNOut + 2 * iNLane + iNCut + iNLane
      20 ≤ shellBs.length ∧ shellBs.length ≤ 2 ^ 64 ∧
      24 ≤ goldBs.length ∧ goldBs.length ≤ 2 ^ 64 ∧
      24 ≤ implBs.length ∧ implBs.length ≤ 2 ^ 64 ∧
      bs2.length ≤ 2 ^ 64 ∧
      nShellPi.toNat = gNPi + gNCut ∧ nShellPi.toNat = iNPi + iNCut ∧
      shNPi.toNat = (word32At shellBs 2).toNat ∧ gNOut = iNOut ∧
      nShellPi.toNat < mulCutMaxCount ∧ shNPi.toNat < mulCutMaxCount ∧ shNG < mulCutMaxCount ∧
      gNPi < mulCutMaxCount ∧ gNCut < mulCutMaxCount ∧ gNOut < mulCutMaxCount ∧
      gNTgt < mulCutMaxCount ∧ gNLane < mulCutMaxCount ∧ gNSh < mulCutMaxCount ∧
      iNPi < mulCutMaxCount ∧ iNCut < mulCutMaxCount ∧ iNOut < mulCutMaxCount ∧
      iNTgt < mulCutMaxCount ∧ iNLane < mulCutMaxCount ∧ iNSh < mulCutMaxCount ∧
      4 * (5 + 2 * shNG + 2 * gNOut) ≤ shellBs.length ∧
      4 * (offShG + 2 * gNSh + gNOut) ≤ goldBs.length ∧
      4 * (offShI + 2 * iNSh + iNOut) ≤ implBs.length ∧
      4 * (4 + nShellPi.toNat + shNPi.toNat + gNSh + iNSh) ≤ bs2.length ∧
      (bytes pShell shellBs ⋆ Rsh) m ∧ (bytes pGold goldBs ⋆ Rg) m ∧
      (bytes pImpl implBs ⋆ Ri) m ∧ (bytes buf2 bs2 ⋆ R2) m ∧
      ∀ rc : BitVec 64,
        (rc = 1#64 →
          let shPiToCec := readWords bs2 4 nShellPi.toNat
          let cecPiToSh := readWords bs2 (4 + nShellPi.toNat) shNPi.toNat
          let shGToCec := readWords bs2 (4 + nShellPi.toNat + shNPi.toNat) gNSh
          let shIToCec := readWords bs2 (4 + nShellPi.toNat + shNPi.toNat + gNSh) iNSh
          ShellPiMapOk nShellPi.toNat shNPi.toNat shPiToCec cecPiToSh ∧
          (∀ j < gNSh,
            let (la, lb) := (readAndPairs goldBs offShG gNSh).getD j (0, 0)
            let ma := mapShellToCecLit nShellPi.toNat shPiToCec shGToCec la
            let mb := mapShellToCecLit nShellPi.toNat shPiToCec shGToCec lb
            (la >>> 1).toNat < nShellPi.toNat + 1 + j ∧
            (lb >>> 1).toNat < nShellPi.toNat + 1 + j ∧
            ma ≠ mulCutLinkUnmapped ∧ mb ≠ mulCutLinkUnmapped ∧
            gateMatch (cecProbOfValidBs shellBs).orig shNPi.toNat ma mb
              (shGToCec.getD j 0) = true) ∧
          (∀ o < gNOut,
            let sl := (readWords goldBs (offShG + 2 * gNSh) gNOut).getD o 0
            let ms := mapShellToCecLit nShellPi.toNat shPiToCec shGToCec sl
            (sl >>> 1).toNat < nShellPi.toNat + 1 + gNSh ∧
            ms ≠ mulCutLinkUnmapped ∧
            ms = word32At shellBs (5 + 2 * shNG + 2 * o + 0)) ∧
          (∀ j < iNSh,
            let (la, lb) := (readAndPairs implBs offShI iNSh).getD j (0, 0)
            let ma := mapShellToCecLit nShellPi.toNat shPiToCec shIToCec la
            let mb := mapShellToCecLit nShellPi.toNat shPiToCec shIToCec lb
            (la >>> 1).toNat < nShellPi.toNat + 1 + j ∧
            (lb >>> 1).toNat < nShellPi.toNat + 1 + j ∧
            ma ≠ mulCutLinkUnmapped ∧ mb ≠ mulCutLinkUnmapped ∧
            gateMatch (cecProbOfValidBs shellBs).orig shNPi.toNat ma mb
              (shIToCec.getD j 0) = true) ∧
          (∀ o < gNOut,
            let sl := (readWords implBs (offShI + 2 * iNSh) iNOut).getD o 0
            let ms := mapShellToCecLit nShellPi.toNat shPiToCec shIToCec sl
            (sl >>> 1).toNat < nShellPi.toNat + 1 + iNSh ∧
            ms ≠ mulCutLinkUnmapped ∧
            ms = word32At shellBs (5 + 2 * shNG + 2 * o + 1))) →
        Q (rc, ()) m

/-- Top-level spec for `mul_cut_link_check(%buf0, %len0, %buf1, %len1, %buf2, %len2) -> l`. -/
@[expose] def mulCutLinkCheckSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (buf0, len0, buf1, len1, buf2, len2, ()) m Q _ =>
    ∃ (bs0 bs1 bs2 : List UInt8) (R0 R1 R2 : Mem 64 → Prop),
      len0.toNat = bs0.length ∧ bs0.length < 2 ^ 48 ∧
      len1.toNat = bs1.length ∧ bs1.length < 2 ^ 48 ∧
      len2.toNat = bs2.length ∧ bs2.length < 2 ^ 48 ∧
      (bytes buf0 bs0 ⋆ R0) m ∧ (bytes buf1 bs1 ⋆ R1) m ∧ (bytes buf2 bs2 ⋆ R2) m ∧
      ∀ rc : BitVec 64, (rc = 1#64 → MulCutLinkOk bs0 bs1 bs2) → Q (rc, ()) m

/-! ## 2. Framed-Unpack Concatenation Helpers -/

private theorem unpackFramedBytesAux_snoc {k : Nat} {bs : List UInt8} {pos mid fin : Nat}
    {acc : List (List UInt8)} {item : List UInt8}
    (h1 : unpackFramedBytesAux k bs pos = some (acc, mid))
    (hPos4 : mid + 4 ≤ bs.length) (hMid4 : mid % 4 = 0)
    (hLen4 : (word32At bs (mid / 4)).toNat % 4 = 0)
    (hEnd : mid + 4 + (word32At bs (mid / 4)).toNat ≤ bs.length)
    (hItem : item = (bs.drop (mid + 4)).take (word32At bs (mid / 4)).toNat)
    (hFin : fin = mid + 4 + (word32At bs (mid / 4)).toNat) :
    unpackFramedBytesAux (k + 1) bs pos = some (acc ++ [item], fin) := by
  induction k generalizing pos acc with
  | zero =>
    simp only [unpackFramedBytesAux, Option.some.injEq, Prod.mk.injEq] at h1
    rcases h1 with ⟨rfl, rfl⟩
    simp [unpackFramedBytesAux, hPos4, hMid4, hLen4, hEnd, hItem, hFin]
  | succ k ih =>
    unfold unpackFramedBytesAux at h1 ⊢
    split at h1
    · rename_i hc1
      simp only [hc1, and_self, ↓reduceIte] at h1 ⊢
      split at h1
      · rename_i hc2
        simp only [hc2, and_self, ↓reduceIte] at h1 ⊢
        cases hRec : unpackFramedBytesAux k bs (pos + 4 + (word32At bs (pos / 4)).toNat) with
        | none => rw [hRec] at h1; cases h1
        | some p =>
          rw [hRec] at h1
          simp only [Option.some.injEq, Prod.mk.injEq] at h1
          rcases h1 with ⟨rfl, rfl⟩
          rw [ih hRec]; simp
      · cases h1
    · cases h1

private theorem unframe4_lengths {bs0 : List UInt8} {a b c d : Nat}
    (hEnd : 4 + a + 4 + b + 4 + c + 4 + d = bs0.length) :
    ((bs0.drop 4).take a).length = a ∧
    ((bs0.drop (4 + a + 4)).take b).length = b ∧
    ((bs0.drop (4 + a + 4 + b + 4)).take c).length = c ∧
    ((bs0.drop (4 + a + 4 + b + 4 + c + 4)).take d).length = d := by
  simp only [List.length_take, List.length_drop]; omega

private theorem unframe4_unpack {bs0 : List UInt8} {a b c d : Nat}
    (ha : a = (word32At bs0 0).toNat) (ha4 : a % 4 = 0)
    (hb : b = (word32At bs0 ((4 + a) / 4)).toNat) (hb4 : b % 4 = 0)
    (hc : c = (word32At bs0 ((4 + a + 4 + b) / 4)).toNat) (hc4 : c % 4 = 0)
    (hd : d = (word32At bs0 ((4 + a + 4 + b + 4 + c) / 4)).toNat) (hd4 : d % 4 = 0)
    (hEnd : 4 + a + 4 + b + 4 + c + 4 + d = bs0.length) :
    unpackFramedBytesAux 4 bs0 0 =
      some ([(bs0.drop 4).take a, (bs0.drop (4 + a + 4)).take b,
             (bs0.drop (4 + a + 4 + b + 4)).take c,
             (bs0.drop (4 + a + 4 + b + 4 + c + 4)).take d], bs0.length) := by
  have h0 : unpackFramedBytesAux 0 bs0 0 = some ([], 0) := rfl
  have h1 := unpackFramedBytesAux_snoc h0 (by omega) rfl (by rw [← ha]; exact ha4)
    (by rw [← ha]; omega) (item := (bs0.drop 4).take a) (fin := 4 + a)
    (by rw [← ha]) (by rw [← ha])
  have h2 := unpackFramedBytesAux_snoc h1 (by omega) (by omega) (by rw [← hb]; exact hb4)
    (by rw [← hb]; omega) (item := (bs0.drop (4 + a + 4)).take b) (fin := 4 + a + 4 + b)
    (by rw [← hb]) (by rw [← hb])
  have h3 := unpackFramedBytesAux_snoc h2 (by omega) (by omega) (by rw [← hc]; exact hc4)
    (by rw [← hc]; omega) (item := (bs0.drop (4 + a + 4 + b + 4)).take c)
    (fin := 4 + a + 4 + b + 4 + c) (by rw [← hc]) (by rw [← hc])
  have h4 := unpackFramedBytesAux_snoc h3 (by omega) (by omega) (by rw [← hd]; exact hd4)
    (by rw [← hd]; omega) (item := (bs0.drop (4 + a + 4 + b + 4 + c + 4)).take d)
    (fin := bs0.length) (by rw [← hd]) (by rw [← hd]; exact hEnd.symm)
  simpa using h4

/-! ## 3. WP Proofs for Part C (7 Functions) -/

theorem mulCutLinkCheckSlices_wp (Γ : Env)
    (hRead : ∀ xs m Q X, readU32Spec xs m Q X → Γ "mul_cut_read_u32" [i64, i64] [i64] xs m Q X) :
    ∀ xs m Q X, checkSlicesSpec xs m Q X →
      Func.wp Γ mulCutLinkCheckSlicesFn.body xs m Q X := by
  rintro ⟨witBuf, offSlices, nCut, nLanes, ⟨⟩⟩ m Q X ⟨witBs, R, hNC, hNL, hLen, hL64, hm, hQ⟩
  have hMC : mulCutMaxCount = 268435456 := rfl
  have hML : mulCutLinkMaxLanes = 1024 := rfl
  have hSM : mulCutLinkMaxSliceLen = 128 := rfl
  have hRd := rd32Bound_mulCut hRead hm hL64
  dsimp only [Func.wp, mulCutLinkCheckSlicesFn]
  refine wp_loop_group
    (fun rem (mV, ()) mL => m = mL ∧ ∃ idx : Nat, idx ≤ nLanes.toNat ∧ rem = nLanes.toNat - idx ∧
      mV = BitVec.ofNat 64 idx ∧
      ∀ k < idx,
        let lo := (word32At witBs (offSlices.toNat + 2 * k)).toNat
        let sl := (word32At witBs (offSlices.toNat + 2 * k + 1)).toNat
        1 ≤ sl ∧ sl ≤ mulCutLinkMaxSliceLen ∧ lo + sl ≤ nCut.toNat)
    ?_ (fun J hJ => by
      qbe_dsimp; exact hJ nLanes.toNat (0#64, ()) m
        ⟨rfl, 0, Nat.zero_le _, Nat.sub_zero _, rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩)
  rintro J rem ⟨mV, ⟨⟩⟩ mL hlt ⟨rfl, idx, hLe, hrem, rfl, hPrev⟩
  subst hrem; qbe_dsimp
  have hB : idx < 2 ^ 64 ∧ idx + 1 < 2 ^ 64 := by clear hPrev hlt hQ; omega
  have hiN := bv64_ofNat_toNat_lt hB.1
  refine ⟨fun hDone => ?_, fun hCont => ?_⟩
  · have hGe := bv64_ule_true_iff.mp hDone; rw [hiN] at hGe
    exact hQ 1#64 fun _ k hk => hPrev k (Nat.lt_of_lt_of_le hk hGe)
  · have hiLt := bv64_ule_false_iff.mp hCont; rw [hiN] at hiLt
    have hi0 : (offSlices + (BitVec.ofNat 64 idx <<< (1 : Nat))).toNat =
        offSlices.toNat + 2 * idx := by
      have h2 : (BitVec.ofNat 64 idx <<< (1 : Nat)).toNat = 2 * idx := by
        rw [bv64_shl1 _ (by rw [hiN]; clear hPrev hlt hQ; omega), hiN]
      rw [bv64_add_toNat _ _ (by rw [h2]; clear hPrev hlt hQ; omega), h2]
    refine hRd.pair hL64 hi0 (by clear hPrev hlt hQ; omega) ?_; qbe_dsimp
    let lo := (word32At witBs (offSlices.toNat + 2 * idx)).toNat
    let sl := (word32At witBs (offSlices.toNat + 2 * idx + 1)).toNat
    have hLo32 : lo < 2 ^ 32 := (word32At witBs _).toNat_lt
    have hSl32 : sl < 2 ^ 32 := (word32At witBs _).toNat_lt
    have hHiBv : (BitVec.ofNat 64 lo + BitVec.ofNat 64 sl).toNat = lo + sl := by
      rw [bv64_add_toNat _ _ (by rw [bv64_u32_toNat, bv64_u32_toNat]; clear hPrev hlt hQ; omega),
          bv64_u32_toNat, bv64_u32_toNat]
    refine ⟨fun hOk => ?_, fun _ => hQ 0#64 (fun h => by cases h)⟩
    dsimp only [lo, sl] at hHiBv
    qbe_bool_hyp hOk; rw [hHiBv] at hOk
    exact hlt (nLanes.toNat - (idx + 1)) _ m (by clear hPrev hlt hQ; omega)
      ⟨rfl, idx + 1, hiLt, rfl, bv64_ofNat_add_lit idx 1 hB.2,
        extend_lt_succ hPrev ⟨hOk.1.1, hOk.1.2, hOk.2⟩⟩

theorem mulCutLinkCheckCutCover_wp (Γ : Env)
    (hRead : ∀ xs m Q X, readU32Spec xs m Q X → Γ "mul_cut_read_u32" [i64, i64] [i64] xs m Q X)
    (hSl : ∀ xs m Q X, checkSlicesSpec xs m Q X →
      Γ "mul_cut_link_check_slices" [i64, i64, i64, i64] [i64] xs m Q X) :
    ∀ xs m Q X, checkCutCoverSpec xs m Q X →
      Func.wp Γ mulCutLinkCheckCutCoverFn.body xs m Q X := by
  rintro ⟨witBuf, offCut, offSl, nCut, nLanes, ⟨⟩⟩ m Q X
    ⟨witBs, R, hNC, hNL1, hNLM, hLCut, hLSl, hL64, hm, hQ⟩
  have hMC : mulCutMaxCount = 268435456 := rfl
  have hML : mulCutLinkMaxLanes = 1024 := rfl
  have hRd := rd32Bound_mulCut hRead hm hL64
  dsimp only [Func.wp, mulCutLinkCheckCutCoverFn]
  refine stepCall (fun (rs, ()) m1 => m = m1 ∧
      (rs = 1#64 → ∀ k < nLanes.toNat,
        let lo := (word32At witBs (offSl.toNat + 2 * k)).toNat
        let sl := (word32At witBs (offSl.toNat + 2 * k + 1)).toNat
        1 ≤ sl ∧ sl ≤ mulCutLinkMaxSliceLen ∧ lo + sl ≤ nCut.toNat))
    (hSl _ m _ X ?_) ?_
  · dsimp only [vals, Arg.val]
    exact ⟨witBs, R, hNC, hNLM, hLSl, hL64, hm, fun rc hrc => ⟨rfl, hrc⟩⟩
  · rintro ⟨rs, ⟨⟩⟩ m1 ⟨rfl, hRs⟩; qbe_dsimp
    refine ⟨fun hRs1 => ?_, fun _ => hQ 0#64 (fun h => by cases h)⟩
    have hSlOk := hRs (of_decide_eq_true hRs1)
    let slices := (List.range nLanes.toNat).map fun k =>
      ((word32At witBs (offSl.toNat + 2 * k)).toNat,
       (word32At witBs (offSl.toNat + 2 * k + 1)).toNat)
    refine wp_loop_group
      (fun rem (cV, ()) mL => m = mL ∧ ∃ c : Nat, c ≤ nCut.toNat ∧ rem = nCut.toNat - c ∧
        cV = BitVec.ofNat 64 c ∧
        ∀ k < c,
          let l := (word32At witBs (offCut.toNat + k)).toNat
          ∃ sl, slices[l]? = some sl ∧ sl.1 ≤ k ∧ k < sl.1 + sl.2)
      ?_ (fun J hJ => by
        qbe_dsimp; exact hJ nCut.toNat (0#64, ()) m
          ⟨rfl, 0, Nat.zero_le _, Nat.sub_zero _, rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩)
    rintro J rem ⟨cV, ⟨⟩⟩ mL hlt ⟨rfl, c, hcLe, hrem, rfl, hPrev⟩
    subst hrem; qbe_dsimp
    have hB : c < 2 ^ 64 ∧ c + 1 < 2 ^ 64 := by clear hPrev hlt hQ; omega
    have hcN := bv64_ofNat_toNat_lt hB.1
    refine ⟨fun hDone => ?_, fun hCont => ?_⟩
    · have hGe := bv64_ule_true_iff.mp hDone; rw [hcN] at hGe
      refine hQ 1#64 fun _ => ⟨hSlOk, fun k hk => ?_⟩
      rw [link_readWords_getD hk]; exact hPrev k (Nat.lt_of_lt_of_le hk hGe)
    · have hcLt := bv64_ule_false_iff.mp hCont; rw [hcN] at hcLt
      have hCi : (offCut + BitVec.ofNat 64 c).toNat = offCut.toNat + c := by
        rw [bv64_add_toNat _ _ (by rw [hcN]; clear hPrev hlt hQ; omega), hcN]
      refine hRd.step (idx := .var _) hCi (by clear hPrev hlt hQ; omega) ?_; qbe_dsimp
      let l := (word32At witBs (offCut.toNat + c)).toNat
      refine ⟨fun hMLt => ?_, fun _ => hQ 0#64 (fun h => by cases h)⟩
      have hlLt : l < nLanes.toNat := by
        have := bv64_ult_true_iff.mp hMLt; rwa [bv64_u32_toNat] at this
      have hi0 : (offSl + (BitVec.ofNat 64 l <<< (1 : Nat))).toNat = offSl.toNat + 2 * l := by
        have h2 : (BitVec.ofNat 64 l <<< (1 : Nat)).toNat = 2 * l := by
          rw [bv64_shl1 _ (by rw [bv64_u32_toNat]; clear hPrev hlt hQ; omega), bv64_u32_toNat]
        rw [bv64_add_toNat _ _ (by rw [h2]; clear hPrev hlt hQ; omega), h2]
      refine hRd.pair hL64 hi0 (by clear hPrev hlt hQ; omega) ?_; qbe_dsimp
      let lo := (word32At witBs (offSl.toNat + 2 * l)).toNat
      let sl := (word32At witBs (offSl.toNat + 2 * l + 1)).toNat
      have hLo32 : lo < 2 ^ 32 := (word32At witBs _).toNat_lt
      have hSl32 : sl < 2 ^ 32 := (word32At witBs _).toNat_lt
      have hHiBv : (BitVec.ofNat 64 lo + BitVec.ofNat 64 sl).toNat = lo + sl := by
        rw [bv64_add_toNat _ _
          (by rw [bv64_u32_toNat, bv64_u32_toNat]; clear hPrev hlt hQ; omega),
            bv64_u32_toNat, bv64_u32_toNat]
      refine ⟨fun hOk => ?_, fun _ => hQ 0#64 (fun h => by cases h)⟩
      dsimp only [lo, sl] at hHiBv
      qbe_bool_hyp hOk; rw [hcN, hHiBv] at hOk
      refine hlt (nCut.toNat - (c + 1)) _ m (by clear hPrev hlt hQ; omega)
        ⟨rfl, c + 1, hcLt, rfl, bv64_ofNat_add_lit c 1 hB.2, extend_lt_succ hPrev ?_⟩
      refine ⟨(lo, sl), ?_, hOk.1, hOk.2⟩
      have hLenSl : slices.length = nLanes.toNat := by simp [slices]
      rw [List.getElem?_eq_getElem (by rw [hLenSl]; exact hlLt)]
      simp [slices, lo, sl, l]

theorem mulCutLinkCheckAllLanes_wp (Γ : Env)
    (hRead : ∀ xs m Q X, readU32Spec xs m Q X → Γ "mul_cut_read_u32" [i64, i64] [i64] xs m Q X)
    (hBwf : ∀ xs m Q X, checkBvpWfSpec xs m Q X →
      Γ "mul_cut_link_check_bvp_wf" [i64, i64, i64] [i64] xs m Q X)
    (hOne : ∀ xs m Q X, checkOneLaneSpec xs m Q X →
      Γ "mul_cut_link_check_one_lane" [i64, i64, i64, i64, i64, i64] [i64] xs m Q X) :
    ∀ xs m Q X, checkAllLanesSpec xs m Q X →
      Func.wp Γ mulCutLinkCheckAllLanesFn.body xs m Q X := by
  rintro ⟨bvpBuf, bvpLen, witBuf, witWords, goldBuf, implBuf, ⟨⟩⟩ m Q X
    ⟨bvpBs, witBs, goldBs, implBs, Rb, Rw, Rg, Ri,
     hBLenEq, hB64, hBAl4, hW16, hWLenEq, hW64, hG24, hI24, hIPi, hICut,
     hPiM, hCutM, hSPM, hOutG, hTgtG, hLaneG, hShG, hOutI, hTgtI, hLaneI, hShI, hCP,
     hNL1, hNLM, hOffRecsLe, hGL, hG64, hIL, hI64, hSlOk, hmB, hmW, hmG, hmI, hQ⟩
  have hMC : mulCutMaxCount = 268435456 := rfl
  have hML : mulCutLinkMaxLanes = 1024 := rfl
  have hSM : mulCutLinkMaxSliceLen = 128 := rfl
  have hRdB := rd32Bound_mulCut hRead hmB (by omega)
  have hRdW := rd32Bound_mulCut hRead hmW hW64
  have hRdG := rd32Bound_mulCut hRead hmG hG64
  have hRdI := rd32Bound_mulCut hRead hmI hI64
  let nPi := (word32At goldBs 0).toNat
  let nCut := (word32At goldBs 1).toNat
  let nOutG := (word32At goldBs 2).toNat
  let nTgtG := (word32At goldBs 3).toNat
  let nLaneG := (word32At goldBs 4).toNat
  let nShellG := (word32At goldBs 5).toNat
  let nOutI := (word32At implBs 2).toNat
  let nTgtI := (word32At implBs 3).toNat
  let nLaneI := (word32At implBs 4).toNat
  let nShellI := (word32At implBs 5).toNat
  let nLanes := (word32At witBs 2).toNat
  let cecNPi := (word32At witBs 3).toNat
  let offCutToLane := 4 + (nPi + nCut) + cecNPi + nShellG + nShellI
  let offSlices := offCutToLane + nCut
  let offRecs := offSlices + 2 * nLanes
  let offLaneG := 6 + 2 * nTgtG + nOutG
  let offLaneOutsG := offLaneG + 2 * nLaneG
  let offLaneI := 6 + 2 * nTgtI + nOutI
  let offLaneOutsI := offLaneI + 2 * nLaneI
  let baseRec := nPi + nLaneG + nLaneI
  dsimp only [Func.wp, mulCutLinkCheckAllLanesFn]
  refine hRdG.imm 0 (by decide) (by omega) <|
    hRdG.imm 1 (by decide) (by omega) <|
    hRdG.imm 4 (by decide) (by omega) <|
    hRdG.imm 5 (by decide) (by omega) <|
    hRdI.imm 4 (by decide) (by omega) <|
    hRdI.imm 5 (by decide) (by omega) <|
    hRdW.imm 2 (by decide) (by omega) <|
    hRdW.imm 3 (by decide) (by omega) ?_
  qbe_dsimp
  have hSPbv : (BitVec.ofNat 64 nPi + BitVec.ofNat 64 nCut).toNat = nPi + nCut := by
    rw [bv64_add_toNat _ _ (by rw [bv64_u32_toNat, bv64_u32_toNat]; omega),
        bv64_u32_toNat, bv64_u32_toNat]
  have hOffC2Bv : ((4 : BitVec 64) + (BitVec.ofNat 64 nPi + BitVec.ofNat 64 nCut) +
      BitVec.ofNat 64 cecNPi + BitVec.ofNat 64 nShellG + BitVec.ofNat 64 nShellI).toNat =
      offCutToLane := by
    have h0 : ((4 : BitVec 64) + (BitVec.ofNat 64 nPi + BitVec.ofNat 64 nCut)).toNat =
        4 + (nPi + nCut) := by
      rw [bv64_add_toNat _ _ (by rw [hSPbv]; change 4 + _ < _; omega), hSPbv]; rfl
    have h1 : ((4 : BitVec 64) + (BitVec.ofNat 64 nPi + BitVec.ofNat 64 nCut) +
        BitVec.ofNat 64 cecNPi).toNat = 4 + (nPi + nCut) + cecNPi := by
      rw [bv64_add_toNat _ _ (by rw [h0, bv64_u32_toNat]; omega), h0, bv64_u32_toNat]
    have h2 : ((4 : BitVec 64) + (BitVec.ofNat 64 nPi + BitVec.ofNat 64 nCut) +
        BitVec.ofNat 64 cecNPi + BitVec.ofNat 64 nShellG).toNat =
        4 + (nPi + nCut) + cecNPi + nShellG := by
      rw [bv64_add_toNat _ _ (by rw [h1, bv64_u32_toNat]; omega), h1, bv64_u32_toNat]
    rw [bv64_add_toNat _ _ (by rw [h2, bv64_u32_toNat]; omega), h2, bv64_u32_toNat]
  have hOffSlBv : ((4 : BitVec 64) + (BitVec.ofNat 64 nPi + BitVec.ofNat 64 nCut) +
      BitVec.ofNat 64 cecNPi + BitVec.ofNat 64 nShellG + BitVec.ofNat 64 nShellI +
      BitVec.ofNat 64 nCut).toNat = offSlices := by
    rw [bv64_add_toNat _ _ (by rw [hOffC2Bv, bv64_u32_toNat]; omega), hOffC2Bv, bv64_u32_toNat]
  have hOffRecsBv : ((4 : BitVec 64) + (BitVec.ofNat 64 nPi + BitVec.ofNat 64 nCut) +
      BitVec.ofNat 64 cecNPi + BitVec.ofNat 64 nShellG + BitVec.ofNat 64 nShellI +
      BitVec.ofNat 64 nCut + (BitVec.ofNat 64 nLanes <<< (1 : Nat))).toNat = offRecs := by
    have h2 : (BitVec.ofNat 64 nLanes <<< (1 : Nat)).toNat = 2 * nLanes := by
      rw [bv64_shl1 _ (by rw [bv64_u32_toNat]; omega), bv64_u32_toNat]
    rw [bv64_add_toNat _ _ (by rw [hOffSlBv, h2]; omega), hOffSlBv, h2]
  have hBaseRecBv : (BitVec.ofNat 64 nPi + BitVec.ofNat 64 nLaneG + BitVec.ofNat 64 nLaneI).toNat =
      baseRec := by
    have h0 : (BitVec.ofNat 64 nPi + BitVec.ofNat 64 nLaneG).toNat = nPi + nLaneG := by
      rw [bv64_add_toNat _ _ (by rw [bv64_u32_toNat, bv64_u32_toNat]; omega),
          bv64_u32_toNat, bv64_u32_toNat]
    rw [bv64_add_toNat _ _ (by rw [h0, bv64_u32_toNat]; omega), h0, bv64_u32_toNat]
  let slices := (List.range nLanes).map fun k =>
    ((word32At witBs (offSlices + 2 * k)).toNat, (word32At witBs (offSlices + 2 * k + 1)).toNat)
  refine wp_loop_group
    (fun rem (mV, bvpPosV, witCurV, ()) mL => m = mL ∧
      ∃ (idx bvpPos witCur : Nat) (acc : List (List UInt8)),
        idx ≤ nLanes ∧ rem = nLanes - idx ∧
        mV = BitVec.ofNat 64 idx ∧ bvpPosV = BitVec.ofNat 64 bvpPos ∧
        witCurV = BitVec.ofNat 64 witCur ∧
        bvpPos ≤ bvpBs.length ∧ bvpPos % 4 = 0 ∧ witCur ≤ witWords.toNat ∧
        acc.length = idx ∧ unpackFramedBytesAux idx bvpBs 0 = some (acc, bvpPos) ∧
        ∀ k < idx,
          ∃ (curBvp : List UInt8) (lo sliceLen : Nat)
            (varToPi piToBvp laneGToBvp laneIToBvp : Array UInt32),
            acc[k]? = some curBvp ∧ slices[k]? = some (lo, sliceLen) ∧
            bvpLaneValidBs curBvp sliceLen ∧
            let nVars := (word32At curBvp 2).toNat
            let nCore := (word32At curBvp 3).toNat - (2 * (sliceLen - 1) + 2)
            BvpPiMapOk curBvp nPi nVars nCore varToPi piToBvp ∧
            LaneSideOk curBvp (Aig.mk nPi (readAndPairs goldBs offLaneG nLaneG))
              (readWords goldBs offLaneOutsG nCut) nPi nVars nCore lo sliceLen 0
              piToBvp laneGToBvp ∧
            LaneSideOk curBvp (Aig.mk nPi (readAndPairs implBs offLaneI nLaneI))
              (readWords implBs offLaneOutsI nCut) nPi nVars nCore lo sliceLen 1
              piToBvp laneIToBvp)
    ?_ (fun J hJ => by
      qbe_dsimp
      have hInitWit : ((4 : BitVec 64) + (BitVec.ofNat 64 nPi + BitVec.ofNat 64 nCut) +
          BitVec.ofNat 64 cecNPi + BitVec.ofNat 64 nShellG + BitVec.ofNat 64 nShellI +
          BitVec.ofNat 64 nCut + (BitVec.ofNat 64 nLanes <<< (1 : Nat))) =
          BitVec.ofNat 64 offRecs :=
        BitVec.eq_of_toNat_eq (by rw [hOffRecsBv, bv64_ofNat_toNat_lt (by omega)])
      exact hJ nLanes (0#64, 0#64, _, ()) m
        ⟨rfl, 0, 0, offRecs, [], Nat.zero_le _, Nat.sub_zero _, rfl, rfl, hInitWit,
         Nat.zero_le _, rfl, hOffRecsLe, rfl, rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩)
  rintro J rem ⟨mV, bvpPosV, witCurV, ⟨⟩⟩ mL hlt
    ⟨rfl, idx, bvpPos, witCur, acc, hIdxLe, hrem, rfl, rfl, rfl,
     hBpLe, hBp4, hWcLe, hAccLen, hUnpAcc, hPrev⟩
  subst hrem; qbe_dsimp
  have hB : idx < 2 ^ 64 ∧ idx + 1 < 2 ^ 64 ∧ bvpPos < 2 ^ 64 ∧ witCur < 2 ^ 64 := by
    clear hPrev hlt hQ hSlOk; omega
  have hiN := bv64_ofNat_toNat_lt hB.1
  have hBpN := bv64_ofNat_toNat_lt hB.2.2.1
  have hWcN := bv64_ofNat_toNat_lt hB.2.2.2
  refine ⟨fun hDone => ?_, fun hCont => ?_⟩
  · have hGe := bv64_ule_true_iff.mp hDone; rw [hiN, bv64_u32_toNat] at hGe
    have hIdxEq : idx = nLanes := Nat.le_antisymm hIdxLe hGe
    subst hIdxEq
    refine hQ _ fun hSel => ?_
    have hEqEnd := sel_eq1 hSel; qbe_bool_hyp hEqEnd
    have hBpEnd : bvpPos = bvpBs.length := by
      have ht := congrArg BitVec.toNat hEqEnd.1; rwa [hBpN, hBLenEq] at ht
    rw [hBpEnd] at hUnpAcc
    exact ⟨acc, hAccLen, hUnpAcc, hPrev⟩
  · have hiLt := bv64_ule_false_iff.mp hCont; rw [hiN, bv64_u32_toNat] at hiLt
    have hBp4Bv : (BitVec.ofNat 64 bvpPos + 4).toNat = bvpPos + 4 := by
      rw [bv64_add4 _ (by rw [hBpN]; clear hPrev hlt hQ hSlOk; omega), hBpN]
    refine ⟨fun hHasHdr => ?_, fun _ => hQ 0#64 (fun h => by cases h)⟩
    have hBp4Le : bvpPos + 4 ≤ bvpBs.length := by
      have := bv64_ule_true_iff.mp hHasHdr; rwa [hBp4Bv, hBLenEq] at this
    have hBwIdx : (BitVec.ofNat 64 bvpPos >>> (2 : Nat)).toNat = bvpPos / 4 := by
      rw [bv64_lshr_toNat, hBpN]
    refine hRdB.step (idx := .var _) hBwIdx (by clear hPrev hlt hQ hSlOk; omega) ?_; qbe_dsimp
    let bvpSLen := (word32At bvpBs (bvpPos / 4)).toNat
    have hSLen32 : bvpSLen < 2 ^ 32 := (word32At bvpBs (bvpPos / 4)).toNat_lt
    have hBpNext : (BitVec.ofNat 64 bvpPos + 4 + BitVec.ofNat 64 bvpSLen).toNat =
        bvpPos + 4 + bvpSLen := by
      rw [bv64_add_toNat _ _ (by rw [hBp4Bv, bv64_u32_toNat]; clear hPrev hlt hQ hSlOk; omega),
          hBp4Bv, bv64_u32_toNat]
    refine ⟨fun hFOk => ?_, fun _ => hQ 0#64 (fun h => by cases h)⟩
    dsimp only [bvpSLen] at hBpNext
    qbe_bool_hyp hFOk; rw [hBpNext, hBLenEq] at hFOk
    have hSLenAl4 : bvpSLen % 4 = 0 := by
      have ht := congrArg BitVec.toNat (of_decide_eq_true hFOk.1)
      rwa [bv64_and3_toNat, bv64_u32_toNat] at ht
    have hBpNextLe : bvpPos + 4 + bvpSLen ≤ bvpBs.length := hFOk.2
    let curBvp := (bvpBs.drop (bvpPos + 4)).take bvpSLen
    have hCurLen : curBvp.length = bvpSLen := by
      simp only [curBvp, List.length_take, List.length_drop]; clear hPrev hlt hQ hSlOk; omega
    obtain ⟨Rcur, hmCur⟩ := bytes_slice_at hmB (by clear hPrev hlt hQ hSlOk; omega)
      (off := bvpPos + 4) (len := bvpSLen) (by clear hPrev hlt hQ hSlOk; omega)
    have hBvpPtrEq : bvpBuf + (BitVec.ofNat 64 bvpPos + 4) =
        bvpBuf + BitVec.ofNat 64 (bvpPos + 4) := by
      congr 1; apply BitVec.eq_of_toNat_eq
      rw [hBp4Bv, bv64_ofNat_toNat_lt (by clear hPrev hlt hQ hSlOk; omega)]
    rw [← hBvpPtrEq] at hmCur
    change (bytes _ curBvp ⋆ Rcur) m at hmCur
    have hS0 : ((4 : BitVec 64) + (BitVec.ofNat 64 nPi + BitVec.ofNat 64 nCut) +
        BitVec.ofNat 64 cecNPi + BitVec.ofNat 64 nShellG + BitVec.ofNat 64 nShellI +
        BitVec.ofNat 64 nCut + (BitVec.ofNat 64 idx <<< (1 : Nat))).toNat =
        offSlices + 2 * idx := by
      have h2 : (BitVec.ofNat 64 idx <<< (1 : Nat)).toNat = 2 * idx := by
        rw [bv64_shl1 _ (by rw [hiN]; clear hPrev hlt hQ hSlOk; omega), hiN]
      rw [bv64_add_toNat _ _ (by rw [hOffSlBv, h2]; clear hPrev hlt hQ hSlOk; omega),
          hOffSlBv, h2]
    refine hRdW.pair hW64 hS0 (by clear hPrev hlt hQ hSlOk; omega) ?_; qbe_dsimp
    let lo := (word32At witBs (offSlices + 2 * idx)).toNat
    let sl := (word32At witBs (offSlices + 2 * idx + 1)).toNat
    have ⟨hSl1, hSlM, hLoHi⟩ := hSlOk idx hiLt
    change 1 ≤ sl at hSl1; change sl ≤ mulCutLinkMaxSliceLen at hSlM; change lo + sl ≤ nCut at hLoHi
    refine stepCall (fun (rwf, ()) m1 => m = m1 ∧ (rwf = 1#64 → bvpLaneValidBs curBvp sl))
      (hBwf _ m _ X ?_) ?_
    · dsimp only [vals, Arg.val]
      exact ⟨curBvp, Rcur, by rw [bv64_u32_toNat, hCurLen],
        by clear hPrev hlt hQ hSlOk; omega, hmCur,
        fun rc hrc => ⟨rfl, by rw [bv64_u32_toNat] at hrc; exact hrc⟩⟩
    · rintro ⟨rwf, ⟨⟩⟩ m1 ⟨rfl, hRwf⟩; qbe_dsimp
      refine ⟨fun hRwf1 => ?_, fun _ => hQ 0#64 (fun h => by cases h)⟩
      have hCurVal := hRwf (of_decide_eq_true hRwf1)
      have hCur32 : 32 ≤ curBvp.length := hCurVal.2.2.1
      have hNV : (word32At curBvp 2).toNat < mulCutMaxCount := hCurVal.2.2.2.2.2.2.1
      let nVars := (word32At curBvp 2).toNat
      refine (rd32Bound_mulCut hRead hmCur (by clear hPrev hlt hQ hSlOk; omega)).imm 2
        (by decide) (by clear hPrev hlt hQ hSlOk; omega) ?_; qbe_dsimp
      have hRecW : (BitVec.ofNat 64 nVars +
          (BitVec.ofNat 64 nPi + BitVec.ofNat 64 nLaneG + BitVec.ofNat 64 nLaneI)).toNat =
          nVars + baseRec := by
        rw [bv64_add_toNat _ _
          (by rw [bv64_u32_toNat, hBaseRecBv]; clear hPrev hlt hQ hSlOk; omega),
          bv64_u32_toNat, hBaseRecBv]
      have hWitNext : (BitVec.ofNat 64 witCur + (BitVec.ofNat 64 nVars +
          (BitVec.ofNat 64 nPi + BitVec.ofNat 64 nLaneG + BitVec.ofNat 64 nLaneI))).toNat =
          witCur + (nVars + baseRec) := by
        rw [bv64_add_toNat _ _ (by rw [hWcN, hRecW]; clear hPrev hlt hQ hSlOk; omega),
            hWcN, hRecW]
      refine ⟨fun hWInB => ?_, fun _ => hQ 0#64 (fun h => by cases h)⟩
      have hWitNextLe : witCur + (nVars + baseRec) ≤ witWords.toNat := by
        have := bv64_ule_true_iff.mp hWInB; rwa [hWitNext] at this
      have hSlPk : ((BitVec.ofNat 64 lo <<< (16 : Nat)) ||| BitVec.ofNat 64 sl) =
          BitVec.ofNat 64 (lo * 65536 + sl) :=
        (bv64_pack_or_shl (hi := lo) (lo := sl) (k := 16)
          (by clear hPrev hlt hQ hSlOk; omega) (by clear hPrev hlt hQ hSlOk; omega)).trans
          (congrArg (BitVec.ofNat 64) (by clear hPrev hlt hQ hSlOk; omega))
      let nCore := (word32At curBvp 3).toNat - (2 * (sl - 1) + 2)
      let varToPi := readWords witBs witCur nVars
      let piToBvp := readWords witBs (witCur + nVars) nPi
      let laneGToBvp := readWords witBs (witCur + nVars + nPi) nLaneG
      let laneIToBvp := readWords witBs (witCur + nVars + nPi + nLaneG) nLaneI
      refine stepCall (fun (rl, ()) m2 => m = m2 ∧
          (rl = 1#64 →
            BvpPiMapOk curBvp nPi nVars nCore varToPi piToBvp ∧
            LaneSideOk curBvp (Aig.mk nPi (readAndPairs goldBs offLaneG nLaneG))
              (readWords goldBs offLaneOutsG nCut) nPi nVars nCore lo sl 0
              piToBvp laneGToBvp ∧
            LaneSideOk curBvp (Aig.mk nPi (readAndPairs implBs offLaneI nLaneI))
              (readWords implBs offLaneOutsI nCut) nPi nVars nCore lo sl 1
              piToBvp laneIToBvp))
        (hOne _ m _ X ?_) ?_
      · dsimp only [vals, Arg.val]
        exact ⟨curBvp, goldBs, implBs, witBs, Rcur, Rg, Ri, Rw, lo, sl,
          hIPi, hICut, hSl1, hSlM, hLoHi, hSlPk, hCurVal, hG24, hI24,
          hPiM, hCutM, hOutG, hTgtG, hLaneG, hOutI, hTgtI, hLaneI,
          by clear hPrev hlt hQ hSlOk; omega, hGL, hG64, hIL, hI64,
          by rw [hWcN]; clear hPrev hlt hQ hSlOk; omega, hW64,
          hmCur, hmG, hmI, hmW, fun rc hrc => ⟨rfl, by rw [hWcN] at hrc; exact hrc⟩⟩
      · rintro ⟨rl, ⟨⟩⟩ m2 ⟨rfl, hRl⟩; qbe_dsimp
        refine ⟨fun hRl1 => ?_, fun _ => hQ 0#64 (fun h => by cases h)⟩
        obtain ⟨hPiOk, hLG, hLI⟩ := hRl (of_decide_eq_true hRl1)
        have hBpNextEq : BitVec.ofNat 64 bvpPos + 4 + BitVec.ofNat 64 bvpSLen =
            BitVec.ofNat 64 (bvpPos + 4 + bvpSLen) :=
          BitVec.eq_of_toNat_eq
            (by rw [hBpNext, bv64_ofNat_toNat_lt (by clear hPrev hlt hQ hSlOk; omega)])
        have hWcNextEq : BitVec.ofNat 64 witCur + (BitVec.ofNat 64 nVars +
            (BitVec.ofNat 64 nPi + BitVec.ofNat 64 nLaneG + BitVec.ofNat 64 nLaneI)) =
            BitVec.ofNat 64 (witCur + (nVars + baseRec)) :=
          BitVec.eq_of_toNat_eq
            (by rw [hWitNext, bv64_ofNat_toNat_lt (by clear hPrev hlt hQ hSlOk; omega)])
        have hUnpNext := unpackFramedBytesAux_snoc hUnpAcc hBp4Le hBp4 hSLenAl4 hBpNextLe rfl rfl
        refine hlt (nLanes - (idx + 1)) _ m (by clear hPrev hlt hQ hSlOk; omega)
          ⟨rfl, idx + 1, bvpPos + 4 + bvpSLen, witCur + (nVars + baseRec), acc ++ [curBvp],
           hiLt, rfl, bv64_ofNat_add_lit idx 1 hB.2.1, hBpNextEq, hWcNextEq, hBpNextLe,
           by clear hPrev hlt hQ hSlOk; omega, hWitNextLe,
           by simp [hAccLen], hUnpNext, fun k hk => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hki | rfl
        · obtain ⟨cb, lo', sl', v2p, p2b, lg, li, hGet, hRest⟩ := hPrev k hki
          refine ⟨cb, lo', sl', v2p, p2b, lg, li, ?_, hRest⟩
          rw [List.getElem?_append_left (by rw [hAccLen]; exact hki)]; exact hGet
        · refine ⟨curBvp, lo, sl, varToPi, piToBvp, laneGToBvp, laneIToBvp, ?_, ?_, hCurVal,
            hPiOk, hLG, hLI⟩
          · rw [List.getElem?_append_right (by rw [hAccLen]; exact Nat.le_refl _)]
            simp [hAccLen]
          · have hLenSl : slices.length = nLanes := by simp [slices]
            rw [List.getElem?_eq_getElem (by rw [hLenSl]; exact hiLt)]
            simp [slices, lo, sl]

theorem mulCutLinkCheckDims_wp (Γ : Env)
    (hRead : ∀ xs m Q X, readU32Spec xs m Q X → Γ "mul_cut_read_u32" [i64, i64] [i64] xs m Q X) :
    ∀ xs m Q X, checkDimsSpec xs m Q X →
      Func.wp Γ mulCutLinkCheckDimsFn.body xs m Q X := by
  rintro ⟨pSub, pShell, pGold, pImpl, buf2, witWords, ⟨⟩⟩ m Q X
    ⟨subBs, shellBs, goldBs, implBs, bs2, Rsub, Rsh, Rg, Ri, R2,
     hSub20, hSub64, hSh20, hSh64, hG24, hG64, hI24, hI64, h2_16, h2_64,
     hShNPiM, hGPiM, hGCutM, hGShM, hIShM, hmSub, hmSh, hmG, hmI, hm2, hQ⟩
  have hMC : mulCutMaxCount = 268435456 := rfl
  have hML : mulCutLinkMaxLanes = 1024 := rfl
  have hRdSub := rd32Bound_mulCut hRead hmSub hSub64
  have hRdSh := rd32Bound_mulCut hRead hmSh hSh64
  have hRdG := rd32Bound_mulCut hRead hmG hG64
  have hRdI := rd32Bound_mulCut hRead hmI hI64
  have hRd2 := rd32Bound_mulCut hRead hm2 h2_64
  dsimp only [Func.wp, mulCutLinkCheckDimsFn]
  refine hRdSub.imm 2 (by decide) (by omega) <|
    hRdSub.imm 3 (by decide) (by omega) <|
    hRdSub.imm 4 (by decide) (by omega) <|
    hRdSh.imm 2 (by decide) (by omega) <|
    hRdSh.imm 4 (by decide) (by omega) <|
    hRdG.imm 0 (by decide) (by omega) <|
    hRdG.imm 1 (by decide) (by omega) <|
    hRdG.imm 2 (by decide) (by omega) <|
    hRdG.imm 3 (by decide) (by omega) <|
    hRdG.imm 5 (by decide) (by omega) <|
    hRdI.imm 0 (by decide) (by omega) <|
    hRdI.imm 1 (by decide) (by omega) <|
    hRdI.imm 2 (by decide) (by omega) <|
    hRdI.imm 3 (by decide) (by omega) <|
    hRdI.imm 5 (by decide) (by omega) <|
    hRd2.imm 0 (by decide) (by omega) <|
    hRd2.imm 1 (by decide) (by omega) <|
    hRd2.imm 2 (by decide) (by omega) <|
    hRd2.imm 3 (by decide) (by omega) ?_
  qbe_dsimp
  refine hQ _ fun hSel => ?_
  have hDims := sel_eq1 hSel; qbe_bool_hyp hDims
  rcases hDims with ⟨⟨⟨⟨hD0, hD1⟩, ⟨hD2, hD3⟩⟩, ⟨⟨hD4, hD5⟩, ⟨hD6, hD7⟩⟩⟩,
    ⟨⟨⟨hD8, _⟩, ⟨_, hDb⟩⟩, ⟨⟨hDc, hDd⟩, ⟨hDe, hDf⟩⟩⟩⟩
  have hEqN {w1 w2 : UInt32} (h : BitVec.ofNat 64 w1.toNat = BitVec.ofNat 64 w2.toNat) :
      w1.toNat = w2.toNat := by
    have ht := congrArg BitVec.toNat h
    rwa [bv64_u32_toNat, bv64_u32_toNat] at ht
  have hNShPi : (BitVec.ofNat 64 (word32At goldBs 0).toNat +
      BitVec.ofNat 64 (word32At goldBs 1).toNat).toNat =
      (word32At goldBs 0).toNat + (word32At goldBs 1).toNat := by
    rw [bv64_add_toNat _ _ (by rw [bv64_u32_toNat, bv64_u32_toNat]; omega),
        bv64_u32_toNat, bv64_u32_toNat]
  rw [hNShPi] at hDe
  change (word32At goldBs 0).toNat + (word32At goldBs 1).toNat < mulCutMaxCount at hDe
  change (word32At bs2 2).toNat ≤ mulCutLinkMaxLanes at hDc
  have hU0 : ((4 : BitVec 64) + (BitVec.ofNat 64 (word32At goldBs 0).toNat +
      BitVec.ofNat 64 (word32At goldBs 1).toNat)).toNat =
      4 + ((word32At goldBs 0).toNat + (word32At goldBs 1).toNat) := by
    rw [bv64_add_toNat _ _ (by rw [hNShPi]; change 4 + _ < _; omega), hNShPi]; rfl
  have hU1 : ((4 : BitVec 64) + (BitVec.ofNat 64 (word32At goldBs 0).toNat +
      BitVec.ofNat 64 (word32At goldBs 1).toNat) +
      BitVec.ofNat 64 (word32At shellBs 2).toNat).toNat =
      4 + ((word32At goldBs 0).toNat + (word32At goldBs 1).toNat) +
        (word32At shellBs 2).toNat := by
    rw [bv64_add_toNat _ _ (by rw [hU0, bv64_u32_toNat]; omega), hU0, bv64_u32_toNat]
  have hU2 : ((4 : BitVec 64) + (BitVec.ofNat 64 (word32At goldBs 0).toNat +
      BitVec.ofNat 64 (word32At goldBs 1).toNat) +
      BitVec.ofNat 64 (word32At shellBs 2).toNat +
      BitVec.ofNat 64 (word32At goldBs 5).toNat).toNat =
      4 + ((word32At goldBs 0).toNat + (word32At goldBs 1).toNat) +
        (word32At shellBs 2).toNat + (word32At goldBs 5).toNat := by
    rw [bv64_add_toNat _ _ (by rw [hU1, bv64_u32_toNat]; omega), hU1, bv64_u32_toNat]
  have hOC : ((4 : BitVec 64) + (BitVec.ofNat 64 (word32At goldBs 0).toNat +
      BitVec.ofNat 64 (word32At goldBs 1).toNat) +
      BitVec.ofNat 64 (word32At shellBs 2).toNat +
      BitVec.ofNat 64 (word32At goldBs 5).toNat +
      BitVec.ofNat 64 (word32At implBs 5).toNat).toNat =
      4 + ((word32At goldBs 0).toNat + (word32At goldBs 1).toNat) +
        (word32At shellBs 2).toNat + (word32At goldBs 5).toNat +
        (word32At implBs 5).toNat := by
    rw [bv64_add_toNat _ _ (by rw [hU2, bv64_u32_toNat]; omega), hU2, bv64_u32_toNat]
  have hOS : ((4 : BitVec 64) + (BitVec.ofNat 64 (word32At goldBs 0).toNat +
      BitVec.ofNat 64 (word32At goldBs 1).toNat) +
      BitVec.ofNat 64 (word32At shellBs 2).toNat +
      BitVec.ofNat 64 (word32At goldBs 5).toNat +
      BitVec.ofNat 64 (word32At implBs 5).toNat +
      BitVec.ofNat 64 (word32At goldBs 1).toNat).toNat =
      4 + ((word32At goldBs 0).toNat + (word32At goldBs 1).toNat) +
        (word32At shellBs 2).toNat + (word32At goldBs 5).toNat +
        (word32At implBs 5).toNat + (word32At goldBs 1).toNat := by
    rw [bv64_add_toNat _ _ (by rw [hOC, bv64_u32_toNat]; omega), hOC, bv64_u32_toNat]
  have hNL2 : (BitVec.ofNat 64 (word32At bs2 2).toNat <<< (1 : Nat)).toNat =
      2 * (word32At bs2 2).toNat := by
    rw [bv64_shl1 _ (by rw [bv64_u32_toNat]; omega), bv64_u32_toNat]
  have hOR : ((4 : BitVec 64) + (BitVec.ofNat 64 (word32At goldBs 0).toNat +
      BitVec.ofNat 64 (word32At goldBs 1).toNat) +
      BitVec.ofNat 64 (word32At shellBs 2).toNat +
      BitVec.ofNat 64 (word32At goldBs 5).toNat +
      BitVec.ofNat 64 (word32At implBs 5).toNat +
      BitVec.ofNat 64 (word32At goldBs 1).toNat +
      (BitVec.ofNat 64 (word32At bs2 2).toNat <<< (1 : Nat))).toNat =
      4 + ((word32At goldBs 0).toNat + (word32At goldBs 1).toNat) +
        (word32At shellBs 2).toNat + (word32At goldBs 5).toNat +
        (word32At implBs 5).toNat + (word32At goldBs 1).toNat +
        2 * (word32At bs2 2).toNat := by
    rw [bv64_add_toNat _ _ (by rw [hOS, hNL2]; omega), hOS, hNL2]
  exact ⟨hEqN hD0, hEqN hD1, hD2, hEqN hD3, hEqN hD4, hEqN hD5, hEqN hD6, hEqN hD7,
    hEqN hD8, hDb, hDc, hEqN hDd, hDe, hOR ▸ hDf⟩

theorem mulCutLinkCheckTgtPart_wp (Γ : Env)
    (hTg : ∀ xs m Q X, checkTgtGatesSpec xs m Q X →
      Γ "mul_cut_link_check_tgt_gates" [i64, i64, i64] [i64] xs m Q X)
    (hTo : ∀ xs m Q X, checkTgtOutsSpec xs m Q X →
      Γ "mul_cut_link_check_tgt_outs" [i64, i64, i64, i64, i64] [i64] xs m Q X) :
    ∀ xs m Q X, checkTgtPartSpec xs m Q X →
      Func.wp Γ mulCutLinkCheckTgtPartFn.body xs m Q X := by
  rintro ⟨pSub, pGold, pImpl, subNG, subNO, ⟨⟩⟩ m Q X
    ⟨subBs, goldBs, implBs, Rsub, Rg, Ri, hNG, hNO, hSubL, hSub64, hGL, hG64, hIL, hI64,
     hmSub, hmG, hmI, hQ⟩
  dsimp only [Func.wp, mulCutLinkCheckTgtPartFn]
  refine stepCall (fun (rt0, ()) m1 => m = m1 ∧
      (rt0 = 1#64 → readAndPairs goldBs 6 subNG.toNat = readAndPairs subBs 5 subNG.toNat))
    (hTg _ m _ X ?_) ?_
  · dsimp only [vals, Arg.val]
    exact ⟨subBs, goldBs, Rsub, Rg, hNG, by omega, hSub64, by omega, hG64, hmSub, hmG,
      fun rc hrc => ⟨rfl, hrc⟩⟩
  · rintro ⟨rt0, ⟨⟩⟩ m1 ⟨rfl, hRt0⟩
    refine stepCall (fun (rt1, ()) m2 => m = m2 ∧
        (rt1 = 1#64 → readAndPairs implBs 6 subNG.toNat = readAndPairs subBs 5 subNG.toNat))
      (hTg _ m _ X ?_) ?_
    · dsimp only [vals, Arg.val]
      exact ⟨subBs, implBs, Rsub, Ri, hNG, by omega, hSub64, by omega, hI64, hmSub, hmI,
        fun rc hrc => ⟨rfl, hrc⟩⟩
    · rintro ⟨rt1, ⟨⟩⟩ m2 ⟨rfl, hRt1⟩
      refine stepCall (fun (rt2, ()) m3 => m = m3 ∧
          (rt2 = 1#64 → ∀ o < subNO.toNat,
            word32At subBs (5 + 2 * subNG.toNat + 2 * o + 0) =
              word32At goldBs (6 + 2 * subNG.toNat + o)))
        (hTo _ m _ X ?_) ?_
      · dsimp only [vals, Arg.val]
        exact ⟨subBs, goldBs, Rsub, Rg, hNG, hNO, Nat.zero_le 1, hSubL, hSub64, hGL, hG64,
          hmSub, hmG, fun rc hrc => ⟨rfl, hrc⟩⟩
      · rintro ⟨rt2, ⟨⟩⟩ m3 ⟨rfl, hRt2⟩
        refine stepCall (fun (rt3, ()) m4 => m = m4 ∧
            (rt3 = 1#64 → ∀ o < subNO.toNat,
              word32At subBs (5 + 2 * subNG.toNat + 2 * o + 1) =
                word32At implBs (6 + 2 * subNG.toNat + o)))
          (hTo _ m _ X ?_) ?_
        · dsimp only [vals, Arg.val]
          exact ⟨subBs, implBs, Rsub, Ri, hNG, hNO, Nat.le_refl 1, hSubL, hSub64, hIL, hI64,
            hmSub, hmI, fun rc hrc => ⟨rfl, hrc⟩⟩
        · rintro ⟨rt3, ⟨⟩⟩ m4 ⟨rfl, hRt3⟩; qbe_dsimp
          refine hQ _ fun hSel => ?_
          have hOk := sel_eq1 hSel; qbe_bool_hyp hOk
          exact ⟨hRt0 hOk.1.1, hRt1 hOk.1.2, hRt2 hOk.2.1, hRt3 hOk.2.2⟩

theorem mulCutLinkCheckShellPart_wp (Γ : Env)
    (hRead : ∀ xs m Q X, readU32Spec xs m Q X → Γ "mul_cut_read_u32" [i64, i64] [i64] xs m Q X)
    (hShPi : ∀ xs m Q X, checkShellPiMapSpec xs m Q X →
      Γ "mul_cut_link_check_shell_pimap" [i64, i64, i64, i64, i64] [i64] xs m Q X)
    (hShG : ∀ xs m Q X, checkShellGatesSpec xs m Q X →
      Γ "mul_cut_link_check_shell_gates" [i64, i64, i64, i64, i64] [i64] xs m Q X)
    (hShO : ∀ xs m Q X, checkShellOutsSpec xs m Q X →
      Γ "mul_cut_link_check_shell_outs" [i64, i64, i64, i64, i64, i64] [i64] xs m Q X) :
    ∀ xs m Q X, checkShellPartSpec xs m Q X →
      Func.wp Γ mulCutLinkCheckShellPartFn.body xs m Q X := by
  rintro ⟨pShell, pGold, pImpl, buf2, nShellPi, shNPi, ⟨⟩⟩ m Q X
    ⟨shellBs, goldBs, implBs, bs2, Rsh, Rg, Ri, R2,
     hSh20, hSh64, hG24, hG64, hI24, hI64, h2_64, hNShG, hNShI, hShPiEq, hOutEq,
     hNShM, hShPiM, hShNGM, hGPiM, hGCutM, hGOutM, hGTgtM, hGLaneM, hGShM,
     hIPiM, hICutM, hIOutM, hITgtM, hILaneM, hIShM,
     hShL, hGL, hIL, h2L, hmSh, hmG, hmI, hm2, hQ⟩
  have hMC : mulCutMaxCount = 268435456 := rfl
  let shNG := (word32At shellBs 3).toNat
  let gNOut := (word32At goldBs 2).toNat
  let gNSh := (word32At goldBs 5).toNat
  let iNOut := (word32At implBs 2).toNat
  let iNSh := (word32At implBs 5).toNat
  let offShG := 6 + 2 * (word32At goldBs 3).toNat + gNOut + 2 * (word32At goldBs 4).toNat +
    (word32At goldBs 1).toNat + (word32At goldBs 4).toNat
  let offShI := 6 + 2 * (word32At implBs 3).toNat + iNOut + 2 * (word32At implBs 4).toNat +
    (word32At implBs 1).toNat + (word32At implBs 4).toNat
  let shPiToCec := readWords bs2 4 nShellPi.toNat
  let cecPiToSh := readWords bs2 (4 + nShellPi.toNat) shNPi.toNat
  let shGToCec := readWords bs2 (4 + nShellPi.toNat + shNPi.toNat) gNSh
  let shIToCec := readWords bs2 (4 + nShellPi.toNat + shNPi.toNat + gNSh) iNSh
  dsimp only [Func.wp, mulCutLinkCheckShellPartFn]
  refine (rd32Bound_mulCut hRead hmG hG64).imm 5 (by decide) (by omega) ?_; qbe_dsimp
  have hU0 : ((4 : BitVec 64) + nShellPi).toNat = 4 + nShellPi.toNat := by
    rw [bv64_add_toNat _ _ (by change 4 + _ < _; omega)]; rfl
  have hU1 : ((4 : BitVec 64) + nShellPi + shNPi).toNat = 4 + nShellPi.toNat + shNPi.toNat := by
    rw [bv64_add_toNat _ _ (by rw [hU0]; omega), hU0]
  have hU2 : ((4 : BitVec 64) + nShellPi + shNPi + BitVec.ofNat 64 gNSh).toNat =
      4 + nShellPi.toNat + shNPi.toNat + gNSh := by
    rw [bv64_add_toNat _ _ (by rw [hU1, bv64_u32_toNat]; omega), hU1, bv64_u32_toNat]
  have hT4 : (4 : BitVec 64).toNat = 4 := rfl
  have hT1 : (1 : BitVec 64).toNat = 1 := rfl
  refine stepCall (fun (rs0, ()) m1 => m = m1 ∧
      (rs0 = 1#64 → ShellPiMapOk nShellPi.toNat shNPi.toNat shPiToCec cecPiToSh))
    (hShPi _ m _ X ?_) ?_
  · dsimp only [vals, Arg.val]
    exact ⟨bs2, R2, hNShM, hShPiM, by rw [hT4]; omega, by rw [hU0]; omega, h2_64, hm2,
      fun rc hrc => ⟨rfl, by rw [hT4, hU0] at hrc; exact hrc⟩⟩
  · rintro ⟨rs0, ⟨⟩⟩ m1 ⟨rfl, hRs0⟩
    refine stepCall (fun (rs1, ()) m2 => m = m2 ∧
        (rs1 = 1#64 → ∀ j < gNSh,
          let (la, lb) := (readAndPairs goldBs offShG gNSh).getD j (0, 0)
          let ma := mapShellToCecLit nShellPi.toNat shPiToCec shGToCec la
          let mb := mapShellToCecLit nShellPi.toNat shPiToCec shGToCec lb
          (la >>> 1).toNat < nShellPi.toNat + 1 + j ∧
          (lb >>> 1).toNat < nShellPi.toNat + 1 + j ∧
          ma ≠ mulCutLinkUnmapped ∧ mb ≠ mulCutLinkUnmapped ∧
          gateMatch (cecProbOfValidBs shellBs).orig shNPi.toNat ma mb
            (shGToCec.getD j 0) = true))
      (hShG _ m _ X ?_) ?_
    · dsimp only [vals, Arg.val]
      exact ⟨shellBs, goldBs, bs2, Rsh, Rg, R2, hSh20, hG24, hGPiM, hGCutM, hGOutM, hGTgtM,
        hGLaneM, hGShM, by omega, by omega, hShNGM, by omega, hSh64, by omega, hG64,
        by rw [hT4]; omega, by rw [hU1]; omega, h2_64, hmSh, hmG, hm2,
        fun rc hrc => ⟨rfl, by rw [hT4, ← hNShG, ← hShPiEq, hU1] at hrc; exact hrc⟩⟩
    · rintro ⟨rs1, ⟨⟩⟩ m2 ⟨rfl, hRs1⟩
      refine stepCall (fun (rs2, ()) m3 => m = m3 ∧
          (rs2 = 1#64 → ∀ o < gNOut,
            let sl := (readWords goldBs (offShG + 2 * gNSh) gNOut).getD o 0
            let ms := mapShellToCecLit nShellPi.toNat shPiToCec shGToCec sl
            (sl >>> 1).toNat < nShellPi.toNat + 1 + gNSh ∧ ms ≠ mulCutLinkUnmapped ∧
            ms = word32At shellBs (5 + 2 * shNG + 2 * o + 0)))
        (hShO _ m _ X ?_) ?_
      · dsimp only [vals, Arg.val]
        exact ⟨shellBs, goldBs, bs2, Rsh, Rg, R2, hSh20, hG24, Nat.zero_le 1,
          hGPiM, hGCutM, hGOutM, hGTgtM, hGLaneM, hGShM, by omega, hShNGM, hShL, hSh64,
          hGL, hG64, by rw [hT4]; omega, by rw [hU1]; omega, h2_64, hmSh, hmG, hm2,
          fun rc hrc => ⟨rfl, by rw [hT4, ← hNShG, hU1] at hrc; exact hrc⟩⟩
      · rintro ⟨rs2, ⟨⟩⟩ m3 ⟨rfl, hRs2⟩
        refine stepCall (fun (rs3, ()) m4 => m = m4 ∧
            (rs3 = 1#64 → ∀ j < iNSh,
              let (la, lb) := (readAndPairs implBs offShI iNSh).getD j (0, 0)
              let ma := mapShellToCecLit nShellPi.toNat shPiToCec shIToCec la
              let mb := mapShellToCecLit nShellPi.toNat shPiToCec shIToCec lb
              (la >>> 1).toNat < nShellPi.toNat + 1 + j ∧
              (lb >>> 1).toNat < nShellPi.toNat + 1 + j ∧
              ma ≠ mulCutLinkUnmapped ∧ mb ≠ mulCutLinkUnmapped ∧
              gateMatch (cecProbOfValidBs shellBs).orig shNPi.toNat ma mb
                (shIToCec.getD j 0) = true))
          (hShG _ m _ X ?_) ?_
        · dsimp only [vals, Arg.val]
          exact ⟨shellBs, implBs, bs2, Rsh, Ri, R2, hSh20, hI24, hIPiM, hICutM, hIOutM, hITgtM,
            hILaneM, hIShM, by omega, by omega, hShNGM, by omega, hSh64, by omega, hI64,
            by rw [hT4]; omega, by rw [hU2]; omega, h2_64, hmSh, hmI, hm2,
            fun rc hrc => ⟨rfl, by rw [hT4, ← hNShI, ← hShPiEq, hU2] at hrc; exact hrc⟩⟩
        · rintro ⟨rs3, ⟨⟩⟩ m4 ⟨rfl, hRs3⟩
          refine stepCall (fun (rs4, ()) m5 => m = m5 ∧
              (rs4 = 1#64 → ∀ o < gNOut,
                let sl := (readWords implBs (offShI + 2 * iNSh) iNOut).getD o 0
                let ms := mapShellToCecLit nShellPi.toNat shPiToCec shIToCec sl
                (sl >>> 1).toNat < nShellPi.toNat + 1 + iNSh ∧ ms ≠ mulCutLinkUnmapped ∧
                ms = word32At shellBs (5 + 2 * shNG + 2 * o + 1)))
            (hShO _ m _ X ?_) ?_
          · dsimp only [vals, Arg.val]
            exact ⟨shellBs, implBs, bs2, Rsh, Ri, R2, hSh20, hI24, Nat.le_refl 1,
              hIPiM, hICutM, hIOutM, hITgtM, hILaneM, hIShM, by omega, hShNGM,
              by rw [← hOutEq]; exact hShL, hSh64, hIL, hI64, by rw [hT4]; omega,
              by rw [hU2]; omega, h2_64, hmSh, hmI, hm2,
              fun rc hrc => ⟨rfl, by
                rw [hT4, hT1, ← hNShI, hU2] at hrc
                intro h1 o ho; exact hrc h1 o (hOutEq ▸ ho)⟩⟩
          · rintro ⟨rs4, ⟨⟩⟩ m5 ⟨rfl, hRs4⟩; qbe_dsimp
            refine hQ _ fun hSel => ?_
            have hOk := sel_eq1 hSel; qbe_bool_hyp hOk
            rcases hOk with ⟨⟨⟨hS0, hS1⟩, ⟨hS2, hS3⟩⟩, hS4⟩
            exact ⟨hRs0 hS0, hRs1 hS1, hRs2 hS2, hRs3 hS3, hRs4 hS4⟩

private theorem mul4_cec2_len (a b : Nat) :
    4 * (5 + 2 * a + 2 * b) = 20 + 8 * a + 8 * b := by omega

private theorem div4_mul4_of_mod4 {n : Nat} (h : n % 4 = 0) :
    n = 4 * (n / 4) := by omega

private theorem bv64_frame_step {off len : BitVec 64} {offN : Nat}
    (hOff : off.toNat = offN) (hFit : offN + len.toNat + 4 < 2 ^ 64) :
    (off + len).toNat = offN + len.toNat ∧
    (off + len + 4).toNat = offN + len.toNat + 4 ∧
    ((off + len) >>> (2 : Nat)).toNat = (offN + len.toNat) / 4 ∧
    off + len + 4 = BitVec.ofNat 64 (offN + len.toNat + 4) := by
  have h1 : (off + len).toNat = offN + len.toNat := by
    rw [bv64_add_toNat _ _ (by omega), hOff]
  have h2 : (off + len + 4).toNat = offN + len.toNat + 4 := by
    rw [bv64_add4 _ (by omega), h1]
  exact ⟨h1, h2, by rw [bv64_lshr_toNat, h1],
    BitVec.eq_of_toNat_eq (by rw [h2, bv64_ofNat_toNat_lt hFit])⟩

private theorem bv64_frame_end {off len : BitVec 64} {offN : Nat}
    (hOff : off.toNat = offN) (hFit : offN + len.toNat < 2 ^ 64) :
    (off + len).toNat = offN + len.toNat := by
  rw [bv64_add_toNat _ _ (by omega), hOff]

private theorem link_wit_section_bnds {nShellPi shNPi gNSh iNSh nCut nLanes bs2Len : Nat}
    (h1 : nShellPi < mulCutMaxCount) (h2 : shNPi < mulCutMaxCount)
    (h3 : gNSh < mulCutMaxCount) (h4 : iNSh < mulCutMaxCount) (h5 : nCut < mulCutMaxCount)
    (hRecs : 4 + nShellPi + shNPi + gNSh + iNSh + nCut + 2 * nLanes ≤ bs2Len / 4) :
    4 + nShellPi < 2 ^ 64 ∧
    4 + nShellPi + shNPi < 2 ^ 64 ∧
    4 + nShellPi + shNPi + gNSh < 2 ^ 64 ∧
    4 + nShellPi + shNPi + gNSh + iNSh < 2 ^ 64 ∧
    4 + nShellPi + shNPi + gNSh + iNSh + nCut < 2 ^ 64 ∧
    4 * (4 + nShellPi + shNPi + gNSh + iNSh + nCut) ≤ bs2Len ∧
    4 * (4 + nShellPi + shNPi + gNSh + iNSh + nCut + 2 * nLanes) ≤ bs2Len := by
  have : mulCutMaxCount = 268435456 := rfl
  omega

private theorem mulCutTotalWords_bounds (nCut nOut nTgt nLane nShell : Nat) :
    4 * (6 + 2 * nTgt + nOut) ≤ 4 * mulCutTotalWords nCut nOut nTgt nLane nShell ∧
    4 * (6 + 2 * nTgt + nOut + 2 * nLane + nCut) ≤
      4 * mulCutTotalWords nCut nOut nTgt nLane nShell ∧
    4 * (6 + 2 * nTgt + nOut + 2 * nLane + nCut + nLane + 2 * nShell + nOut) ≤
      4 * mulCutTotalWords nCut nOut nTgt nLane nShell := by
  unfold mulCutTotalWords; omega

private abbrev CutHdrValid (bs : List UInt8) : Prop :=
  ∃ p : MulCutProblem,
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
    p.laneOuts = readWords bs
      (6 + 2 * p.tgt.nodes.size + p.nOut + 2 * p.lanes.nodes.size) p.nCut ∧
    p.shell = Aig.mk (p.nPi + p.nCut)
      (readAndPairs bs
        (6 + 2 * p.tgt.nodes.size + p.nOut + 2 * p.lanes.nodes.size + p.nCut +
          p.lanes.nodes.size) p.shell.nodes.size) ∧
    p.shellOuts = readWords bs
      (6 + 2 * p.tgt.nodes.size + p.nOut + 2 * p.lanes.nodes.size + p.nCut +
        p.lanes.nodes.size + 2 * p.shell.nodes.size) p.nOut

private abbrev ShellPartPost (shellBs goldBs implBs : List UInt8)
    (nShellPi shNPi shNG offShG offShI : Nat) (pG pI : MulCutProblem)
    (shPiToCec cecPiToSh shGToCec shIToCec : Array UInt32) : Prop :=
  ShellPiMapOk nShellPi shNPi shPiToCec cecPiToSh ∧
  (∀ j < pG.shell.nodes.size,
    let (la, lb) := (readAndPairs goldBs offShG pG.shell.nodes.size).getD j (0, 0)
    let ma := mapShellToCecLit nShellPi shPiToCec shGToCec la
    let mb := mapShellToCecLit nShellPi shPiToCec shGToCec lb
    (la >>> 1).toNat < nShellPi + 1 + j ∧ (lb >>> 1).toNat < nShellPi + 1 + j ∧
    ma ≠ mulCutLinkUnmapped ∧ mb ≠ mulCutLinkUnmapped ∧
    gateMatch (cecProbOfValidBs shellBs).orig shNPi ma mb (shGToCec.getD j 0) = true) ∧
  (∀ o < pG.nOut,
    let sl := (readWords goldBs (offShG + 2 * pG.shell.nodes.size) pG.nOut).getD o 0
    let ms := mapShellToCecLit nShellPi shPiToCec shGToCec sl
    (sl >>> 1).toNat < nShellPi + 1 + pG.shell.nodes.size ∧ ms ≠ mulCutLinkUnmapped ∧
    ms = word32At shellBs (5 + 2 * shNG + 2 * o + 0)) ∧
  (∀ j < pI.shell.nodes.size,
    let (la, lb) := (readAndPairs implBs offShI pI.shell.nodes.size).getD j (0, 0)
    let ma := mapShellToCecLit nShellPi shPiToCec shIToCec la
    let mb := mapShellToCecLit nShellPi shPiToCec shIToCec lb
    (la >>> 1).toNat < nShellPi + 1 + j ∧ (lb >>> 1).toNat < nShellPi + 1 + j ∧
    ma ≠ mulCutLinkUnmapped ∧ mb ≠ mulCutLinkUnmapped ∧
    gateMatch (cecProbOfValidBs shellBs).orig shNPi ma mb (shIToCec.getD j 0) = true) ∧
  (∀ o < pG.nOut,
    let sl := (readWords implBs (offShI + 2 * pI.shell.nodes.size) pI.nOut).getD o 0
    let ms := mapShellToCecLit nShellPi shPiToCec shIToCec sl
    (sl >>> 1).toNat < nShellPi + 1 + pI.shell.nodes.size ∧ ms ≠ mulCutLinkUnmapped ∧
    ms = word32At shellBs (5 + 2 * shNG + 2 * o + 1))

private abbrev AllLanesPost (bs1 : List UInt8) (nLanes : Nat) (slices : List (Nat × Nat))
    (pG pI : MulCutProblem) : Prop :=
  ∃ bvpList : List (List UInt8),
    bvpList.length = nLanes ∧
    unpackFramedBytesAux nLanes bs1 0 = some (bvpList, bs1.length) ∧
    ∀ idx < nLanes,
      ∃ (curBvp : List UInt8) (lo sliceLen : Nat)
        (varToPi piToBvp laneGToBvp laneIToBvp : Array UInt32),
        bvpList[idx]? = some curBvp ∧ slices[idx]? = some (lo, sliceLen) ∧
        bvpLaneValidBs curBvp sliceLen ∧
        let nVars := (word32At curBvp 2).toNat
        let nCore := (word32At curBvp 3).toNat - (2 * (sliceLen - 1) + 2)
        BvpPiMapOk curBvp pG.nPi nVars nCore varToPi piToBvp ∧
        LaneSideOk curBvp pG.lanes pG.laneOuts pG.nPi nVars nCore
          lo sliceLen 0 piToBvp laneGToBvp ∧
        LaneSideOk curBvp pI.lanes pI.laneOuts pG.nPi nVars nCore
          lo sliceLen 1 piToBvp laneIToBvp

private theorem mulCutLinkOk_assemble
    {bs0 bs1 bs2 subBs shellBs goldBs implBs : List UInt8}
    {pG pI : MulCutProblem}
    {shPiToCec cecPiToSh shGToCec shIToCec cutToLane : Array UInt32}
    {slices : List (Nat × Nat)} {nLanes : Nat}
    (hUnp0 : unpackFramedBytesAux 4 bs0 0 = some ([subBs, shellBs, goldBs, implBs], bs0.length))
    (hSubVal : cec2ValidBs subBs) (hShVal : cec2ValidBs shellBs)
    (hPG : parseMulCutProblem goldBs = some pG) (hPI : parseMulCutProblem implBs = some pI)
    (hPiEq : pG.nPi = pI.nPi) (hCutEq : pG.nCut = pI.nCut) (hOutEq : pG.nOut = pI.nOut)
    (hCutPos : 1 ≤ pG.nCut) (hSubO1 : 1 ≤ pG.nOut)
    (hSubPiEq : (word32At subBs 2).toNat = pG.nPi)
    (hSubOEq : (word32At subBs 4).toNat = pG.nOut)
    (hSubGEq : (word32At subBs 3).toNat = pG.tgt.nodes.size)
    (hTgtEq : pG.tgt.nodes.size = pI.tgt.nodes.size)
    (hShOEq : (word32At shellBs 4).toNat = pG.nOut)
    (hGTgtDef : pG.tgt = Aig.mk pG.nPi (readAndPairs goldBs 6 pG.tgt.nodes.size))
    (hITgtDef : pI.tgt = Aig.mk pI.nPi (readAndPairs implBs 6 pI.tgt.nodes.size))
    (hGTgtOutsDef : pG.tgtOuts = readWords goldBs (6 + 2 * pG.tgt.nodes.size) pG.nOut)
    (hITgtOutsDef : pI.tgtOuts = readWords implBs (6 + 2 * pI.tgt.nodes.size) pI.nOut)
    (hGShDef : pG.shell = Aig.mk (pG.nPi + pG.nCut) (readAndPairs goldBs
      (6 + 2 * pG.tgt.nodes.size + pG.nOut + 2 * pG.lanes.nodes.size + pG.nCut +
        pG.lanes.nodes.size) pG.shell.nodes.size))
    (hIShDef : pI.shell = Aig.mk (pI.nPi + pI.nCut) (readAndPairs implBs
      (6 + 2 * pI.tgt.nodes.size + pI.nOut + 2 * pI.lanes.nodes.size + pI.nCut +
        pI.lanes.nodes.size) pI.shell.nodes.size))
    (hGShOutsDef : pG.shellOuts = readWords goldBs
      (6 + 2 * pG.tgt.nodes.size + pG.nOut + 2 * pG.lanes.nodes.size + pG.nCut +
        pG.lanes.nodes.size + 2 * pG.shell.nodes.size) pG.nOut)
    (hIShOutsDef : pI.shellOuts = readWords implBs
      (6 + 2 * pI.tgt.nodes.size + pI.nOut + 2 * pI.lanes.nodes.size + pI.nCut +
        pI.lanes.nodes.size + 2 * pI.shell.nodes.size) pI.nOut)
    (hTgtGEq : readAndPairs goldBs 6 (word32At subBs 3).toNat =
      readAndPairs subBs 5 (word32At subBs 3).toNat)
    (hTgtIEq : readAndPairs implBs 6 (word32At subBs 3).toNat =
      readAndPairs subBs 5 (word32At subBs 3).toNat)
    (hOutGEq : ∀ o < (word32At subBs 4).toNat,
      word32At subBs (5 + 2 * (word32At subBs 3).toNat + 2 * o + 0) =
        word32At goldBs (6 + 2 * (word32At subBs 3).toNat + o))
    (hOutIEq : ∀ o < (word32At subBs 4).toNat,
      word32At subBs (5 + 2 * (word32At subBs 3).toNat + 2 * o + 1) =
        word32At implBs (6 + 2 * (word32At subBs 3).toNat + o))
    (hShGSize : shGToCec.size = pG.shell.nodes.size)
    (hShISize : shIToCec.size = pI.shell.nodes.size)
    (hShPart : ShellPartPost shellBs goldBs implBs (pG.nPi + pG.nCut)
      (word32At shellBs 2).toNat (word32At shellBs 3).toNat
      (6 + 2 * pG.tgt.nodes.size + pG.nOut + 2 * pG.lanes.nodes.size + pG.nCut +
        pG.lanes.nodes.size)
      (6 + 2 * pI.tgt.nodes.size + pI.nOut + 2 * pI.lanes.nodes.size + pI.nCut +
        pI.lanes.nodes.size)
      pG pI shPiToCec cecPiToSh shGToCec shIToCec)
    (hNL1 : 1 ≤ nLanes) (hNLM : nLanes ≤ mulCutLinkMaxLanes)
    (hSlLen : slices.length = nLanes) (hC2Len : cutToLane.size = pG.nCut)
    (hCutCov : ∀ c < pG.nCut, let l := (cutToLane.getD c 0).toNat
      ∃ sl, slices[l]? = some sl ∧ sl.1 ≤ c ∧ c < sl.1 + sl.2)
    (hAll : AllLanesPost bs1 nLanes slices pG pI) (hAl2 : bs2.length % 4 = 0) :
    MulCutLinkOk bs0 bs1 bs2 := by
  obtain ⟨hShPiOk, hShGGates, hShGOuts, hShIGates, hShIOuts⟩ := hShPart
  obtain ⟨bvpList, hBvpLen, hUnp1, hLaneRecs⟩ := hAll
  refine ⟨subBs, shellBs, goldBs, implBs, bvpList, pG, pI,
    shPiToCec, cecPiToSh, shGToCec, shIToCec, slices, cutToLane,
    hUnp0, by rw [hBvpLen]; exact hUnp1, hSubVal, hShVal, hPG, hPI,
    hPiEq, hCutEq, hOutEq, hCutPos, hSubO1, hSubPiEq,
    by simp [cecProbOfValidBs, hSubOEq], by simp [cecProbOfValidBs, hShOEq],
    ?_, ?_, by rw [hGTgtOutsDef]; simp [readWords], by rw [hITgtOutsDef]; simp [readWords],
    ?_, hShPiOk, ?_, ?_, by rw [hBvpLen]; exact hNL1, by rw [hBvpLen]; exact hNLM,
    by rw [hSlLen, hBvpLen], hC2Len, hCutCov, by rw [hBvpLen]; exact hLaneRecs, hAl2⟩
  · rw [hGTgtDef]; unfold cecProbOfValidBs; rw [← hSubPiEq, ← hSubGEq, hTgtGEq]
  · rw [hITgtDef]; unfold cecProbOfValidBs
    rw [← hPiEq, ← hSubPiEq, ← hTgtEq, ← hSubGEq, hTgtIEq]
  · intro o ho
    have hoSub : o < (word32At subBs 4).toNat := hSubOEq.symm ▸ ho
    have hLenO : (cecProbOfValidBs subBs).outs.length = (word32At subBs 4).toNat := by
      simp only [cecProbOfValidBs, List.length_map, List.length_range]
    rw [List.getElem?_eq_getElem (by rw [hLenO]; exact hoSub)]
    simp only [cecProbOfValidBs, List.getElem_map, List.getElem_range]
    rw [hGTgtOutsDef, hITgtOutsDef, link_readWords_getD ho, link_readWords_getD (hOutEq ▸ ho),
        ← hSubGEq, ← hTgtEq, ← hSubGEq]
    have hG := hOutGEq o hoSub; have hI := hOutIEq o hoSub
    simp only [Nat.add_zero] at hG; rw [hG, hI]
  · refine ⟨by rw [hGShDef], by rw [hGShOutsDef]; simp only [readWords, Array.size_ofFn],
      hShGSize, fun j hj => by
        rw [hGShDef]; exact hShGGates j (by rw [hGShDef] at hj; simpa [readAndPairs] using hj), ?_⟩
    intro o ho; obtain ⟨hSB, hSN, hSEq⟩ := hShGOuts o ho; rw [hGShOutsDef]
    refine ⟨hSB, hSN, (word32At shellBs (5 + 2 * (word32At shellBs 3).toNat + 2 * o),
      word32At shellBs (5 + 2 * (word32At shellBs 3).toNat + 2 * o + 1)), ?_, ?_⟩
    · have hLenSh : (cecProbOfValidBs shellBs).outs.length = (word32At shellBs 4).toNat := by
        simp only [cecProbOfValidBs, List.length_map, List.length_range]
      rw [List.getElem?_eq_getElem (by rw [hLenSh]; exact hShOEq.symm ▸ ho)]
      simp only [cecProbOfValidBs, List.getElem_map, List.getElem_range]
    · rwa [Nat.add_zero] at hSEq
  · refine ⟨by rw [hIShDef, ← hPiEq, ← hCutEq],
      by rw [hIShOutsDef, ← hOutEq]; simp only [readWords, Array.size_ofFn], hShISize,
      fun j hj => by
        rw [hIShDef]; exact hShIGates j (by rw [hIShDef] at hj; simpa [readAndPairs] using hj), ?_⟩
    intro o ho; obtain ⟨hSB, hSN, hSEq⟩ := hShIOuts o ho; rw [hIShOutsDef]
    refine ⟨hSB, hSN, (word32At shellBs (5 + 2 * (word32At shellBs 3).toNat + 2 * o),
      word32At shellBs (5 + 2 * (word32At shellBs 3).toNat + 2 * o + 1)), ?_, ?_⟩
    · have hLenSh : (cecProbOfValidBs shellBs).outs.length = (word32At shellBs 4).toNat := by
        simp only [cecProbOfValidBs, List.length_map, List.length_range]
      rw [List.getElem?_eq_getElem (by rw [hLenSh]; exact hShOEq.symm ▸ ho)]
      simp only [cecProbOfValidBs, List.getElem_map, List.getElem_range]
    · exact hSEq

theorem mulCutLinkCheck_wp (Γ : Env)
    (hRead : ∀ xs m Q X, readU32Spec xs m Q X → Γ "mul_cut_read_u32" [i64, i64] [i64] xs m Q X)
    (hCec2 : ∀ xs m Q X, checkCec2Spec xs m Q X →
      Γ "mul_cut_link_check_cec2" [i64, i64] [i64] xs m Q X)
    (hCutHdr : ∀ xs m Q X, checkCutHdrSpec xs m Q X →
      Γ "mul_cut_link_check_cut_hdr" [i64, i64] [i64] xs m Q X)
    (hDims : ∀ xs m Q X, checkDimsSpec xs m Q X →
      Γ "mul_cut_link_check_dims" [i64, i64, i64, i64, i64, i64] [i64] xs m Q X)
    (hTgt : ∀ xs m Q X, checkTgtPartSpec xs m Q X →
      Γ "mul_cut_link_check_tgt_part" [i64, i64, i64, i64, i64] [i64] xs m Q X)
    (hSh : ∀ xs m Q X, checkShellPartSpec xs m Q X →
      Γ "mul_cut_link_check_shell_part" [i64, i64, i64, i64, i64, i64] [i64] xs m Q X)
    (hCov : ∀ xs m Q X, checkCutCoverSpec xs m Q X →
      Γ "mul_cut_link_check_cut_cover" [i64, i64, i64, i64, i64] [i64] xs m Q X)
    (hAll : ∀ xs m Q X, checkAllLanesSpec xs m Q X →
      Γ "mul_cut_link_check_all_lanes" [i64, i64, i64, i64, i64, i64] [i64] xs m Q X) :
    ∀ xs m Q X, mulCutLinkCheckSpec xs m Q X →
      Func.wp Γ mulCutLinkCheckFn.body xs m Q X := by
  rintro ⟨buf0, len0, buf1, len1, buf2, len2, ⟨⟩⟩ m Q X
    ⟨bs0, bs1, bs2, R0, R1, R2, hL0Eq, hL064, hL1Eq, hL164, hL2Eq, hL264, hm0, hm1, hm2, hQ⟩
  have hMC : mulCutMaxCount = 268435456 := rfl
  have hML : mulCutLinkMaxLanes = 1024 := rfl
  dsimp only [Func.wp, mulCutLinkCheckFn]; qbe_dsimp
  refine ⟨fun hInit => ?_, fun _ => hQ 0#64 (fun h => by cases h)⟩
  qbe_bool_hyp hInit
  rcases hInit with ⟨⟨⟨hA0, hA1⟩, ⟨hA2, hGe16_2⟩⟩, hGe16_0⟩
  change 16 ≤ len2.toNat at hGe16_2
  change 16 ≤ len0.toNat at hGe16_0
  have hAl0 : bs0.length % 4 = 0 := by
    have ht := congrArg BitVec.toNat (of_decide_eq_true hA0); rwa [bv64_and3_toNat, hL0Eq] at ht
  have hAl1 : bs1.length % 4 = 0 := by
    have ht := congrArg BitVec.toNat (of_decide_eq_true hA1); rwa [bv64_and3_toNat, hL1Eq] at ht
  have hAl2 : bs2.length % 4 = 0 := by
    have ht := congrArg BitVec.toNat (of_decide_eq_true hA2); rwa [bv64_and3_toNat, hL2Eq] at ht
  have h2Ge16 : 16 ≤ bs2.length := hL2Eq ▸ hGe16_2
  have h0Ge16 : 16 ≤ bs0.length := hL0Eq ▸ hGe16_0
  have hL064' : bs0.length ≤ 2 ^ 64 := by omega
  have hL264' : bs2.length ≤ 2 ^ 64 := by omega
  have hRd0 := rd32Bound_mulCut hRead hm0 hL064'
  clear hA0 hA1 hA2 hGe16_2 hGe16_0
  refine hRd0.varEq (idx := .imm 0) (n := 0) rfl (by omega) fun subLenV hSubV => ?_; qbe_dsimp
  have hSubL32 : subLenV.toNat < 2 ^ 32 := by
    rw [hSubV, bv64_u32_toNat]; exact (word32At bs0 0).toNat_lt
  have hSubNat : subLenV.toNat = (word32At bs0 0).toNat := by rw [hSubV, bv64_u32_toNat]
  clear hSubV
  have ⟨_, hOff1p4Bv, hW1, hOff1p4Eq⟩ :=
    bv64_frame_step (off := 4) (len := subLenV) (offN := 4) rfl (by clear hSubNat; omega)
  refine ⟨fun hF0 => ?_, fun _ => hQ 0#64 (fun h => by cases h)⟩
  qbe_bool_hyp hF0; rw [hL0Eq] at hF0
  have hSubAl4 : subLenV.toNat % 4 = 0 := by
    have ht := congrArg BitVec.toNat (of_decide_eq_true hF0.1); rwa [bv64_and3_toNat] at ht
  have hOff1p4Le : 4 + subLenV.toNat + 4 ≤ bs0.length := hOff1p4Bv ▸ hF0.2
  clear hF0
  refine hRd0.varEq (idx := .var _) hW1 (by clear hSubNat; omega) fun shellLenV hShV => ?_
  qbe_dsimp
  have hShL32 : shellLenV.toNat < 2 ^ 32 := by
    rw [hShV, bv64_u32_toNat]; exact (word32At bs0 _).toNat_lt
  have hShNat : shellLenV.toNat = (word32At bs0 ((4 + subLenV.toNat) / 4)).toNat := by
    rw [hShV, bv64_u32_toNat]
  clear hShV
  have ⟨_, hOff2p4Bv, hW2, hOff2p4Eq⟩ :=
    bv64_frame_step hOff1p4Bv (len := shellLenV) (by clear hSubNat hShNat; omega)
  refine ⟨fun hF1 => ?_, fun _ => hQ 0#64 (fun h => by cases h)⟩
  qbe_bool_hyp hF1; rw [hL0Eq] at hF1
  have hShAl4 : shellLenV.toNat % 4 = 0 := by
    have ht := congrArg BitVec.toNat (of_decide_eq_true hF1.1); rwa [bv64_and3_toNat] at ht
  have hOff2p4Le : 4 + subLenV.toNat + 4 + shellLenV.toNat + 4 ≤ bs0.length := hOff2p4Bv ▸ hF1.2
  clear hF1
  refine hRd0.varEq (idx := .var _) hW2 (by clear hSubNat hShNat; omega) fun goldLenV hGV => ?_
  qbe_dsimp
  have hGL32 : goldLenV.toNat < 2 ^ 32 := by
    rw [hGV, bv64_u32_toNat]; exact (word32At bs0 _).toNat_lt
  have hGNat : goldLenV.toNat =
      (word32At bs0 ((4 + subLenV.toNat + 4 + shellLenV.toNat) / 4)).toNat := by
    rw [hGV, bv64_u32_toNat]
  clear hGV
  have ⟨_, hOff3p4Bv, hW3, hOff3p4Eq⟩ :=
    bv64_frame_step hOff2p4Bv (len := goldLenV) (by clear hSubNat hShNat hGNat; omega)
  refine ⟨fun hF2 => ?_, fun _ => hQ 0#64 (fun h => by cases h)⟩
  qbe_bool_hyp hF2; rw [hL0Eq] at hF2
  have hGAl4 : goldLenV.toNat % 4 = 0 := by
    have ht := congrArg BitVec.toNat (of_decide_eq_true hF2.1); rwa [bv64_and3_toNat] at ht
  have hOff3p4Le :
      4 + subLenV.toNat + 4 + shellLenV.toNat + 4 + goldLenV.toNat + 4 ≤ bs0.length :=
    hOff3p4Bv ▸ hF2.2
  clear hF2
  refine hRd0.varEq (idx := .var _) hW3 (by clear hSubNat hShNat hGNat; omega)
    fun implLenV hIV => ?_
  qbe_dsimp
  have hIL32 : implLenV.toNat < 2 ^ 32 := by
    rw [hIV, bv64_u32_toNat]; exact (word32At bs0 _).toNat_lt
  have hINat : implLenV.toNat =
      (word32At bs0
        ((4 + subLenV.toNat + 4 + shellLenV.toNat + 4 + goldLenV.toNat) / 4)).toNat := by
    rw [hIV, bv64_u32_toNat]
  clear hIV
  have hEnd0Bv :=
    bv64_frame_end hOff3p4Bv (len := implLenV) (by clear hSubNat hShNat hGNat hINat; omega)
  refine ⟨fun hF3 => ?_, fun _ => hQ 0#64 (fun h => by cases h)⟩
  qbe_bool_hyp hF3
  have hIAl4 : implLenV.toNat % 4 = 0 := by
    have ht := congrArg BitVec.toNat (of_decide_eq_true hF3.1); rwa [bv64_and3_toNat] at ht
  have hEnd0Eq :
      4 + subLenV.toNat + 4 + shellLenV.toNat + 4 + goldLenV.toNat + 4 + implLenV.toNat =
      bs0.length := by
    have ht := congrArg BitVec.toNat (of_decide_eq_true hF3.2); rwa [hEnd0Bv, hL0Eq] at ht
  have hLens := unframe4_lengths hEnd0Eq
  have hUnp0' := unframe4_unpack hSubNat hSubAl4 hShNat hShAl4 hGNat hGAl4 hINat hIAl4 hEnd0Eq
  clear hF3 hW1 hW2 hW3 hEnd0Bv hRd0 hSubNat hShNat hGNat hINat
  obtain ⟨subBs, hSubBsDef⟩ : ∃ xs, xs = (bs0.drop 4).take subLenV.toNat := ⟨_, rfl⟩
  obtain ⟨shellBs, hShBsDef⟩ :
      ∃ xs, xs = (bs0.drop (4 + subLenV.toNat + 4)).take shellLenV.toNat := ⟨_, rfl⟩
  obtain ⟨goldBs, hGBsDef⟩ :
      ∃ xs, xs = (bs0.drop (4 + subLenV.toNat + 4 + shellLenV.toNat + 4)).take goldLenV.toNat :=
    ⟨_, rfl⟩
  obtain ⟨implBs, hIBsDef⟩ :
      ∃ xs,
        xs = (bs0.drop (4 + subLenV.toNat + 4 + shellLenV.toNat + 4 + goldLenV.toNat + 4)).take
          implLenV.toNat := ⟨_, rfl⟩
  have hSubLenEq : subBs.length = subLenV.toNat := hSubBsDef ▸ hLens.1
  have hShLenEq : shellBs.length = shellLenV.toNat := hShBsDef ▸ hLens.2.1
  have hGLenEq : goldBs.length = goldLenV.toNat := hGBsDef ▸ hLens.2.2.1
  have hILenEq : implBs.length = implLenV.toNat := hIBsDef ▸ hLens.2.2.2
  have hUnp0 :
      unpackFramedBytesAux 4 bs0 0 = some ([subBs, shellBs, goldBs, implBs], bs0.length) :=
    hSubBsDef ▸ hShBsDef ▸ hGBsDef ▸ hIBsDef ▸ hUnp0'
  obtain ⟨Rsub, hmSub⟩ := bytes_slice_at hm0 hL064' (off := 4) (len := subLenV.toNat) (by omega)
  obtain ⟨Rsh, hmSh⟩ := bytes_slice_at hm0 hL064'
    (off := 4 + subLenV.toNat + 4) (len := shellLenV.toNat) (by omega)
  obtain ⟨Rg, hmG⟩ := bytes_slice_at hm0 hL064'
    (off := 4 + subLenV.toNat + 4 + shellLenV.toNat + 4) (len := goldLenV.toNat) (by omega)
  obtain ⟨Ri, hmI⟩ := bytes_slice_at hm0 hL064'
    (off := 4 + subLenV.toNat + 4 + shellLenV.toNat + 4 + goldLenV.toNat + 4)
    (len := implLenV.toNat) (by omega)
  rw [← hSubBsDef] at hmSub; rw [← hShBsDef] at hmSh; rw [← hGBsDef] at hmG; rw [← hIBsDef] at hmI
  rw [← congrArg (buf0 + ·) hOff1p4Eq] at hmSh
  rw [← congrArg (buf0 + ·) hOff2p4Eq] at hmG
  rw [← congrArg (buf0 + ·) hOff3p4Eq] at hmI
  have hSub64 : subBs.length ≤ 2 ^ 64 := by omega
  have hSh64 : shellBs.length ≤ 2 ^ 64 := by omega
  have hG64 : goldBs.length ≤ 2 ^ 64 := by omega
  have hI64 : implBs.length ≤ 2 ^ 64 := by omega
  clear hSubBsDef hShBsDef hGBsDef hIBsDef hLens hUnp0'
    hOff1p4Bv hOff2p4Bv hOff3p4Bv hOff1p4Eq hOff2p4Eq hOff3p4Eq hSubAl4 hShAl4 hGAl4 hIAl4
    hOff1p4Le hOff2p4Le hOff3p4Le hEnd0Eq hL0Eq hL064 hL064' hAl0 h0Ge16
  refine stepCall (fun (rc0, ()) m1 => m = m1 ∧ (rc0 = 1#64 → cec2ValidBs subBs))
    (hCec2 _ m _ X ?_) ?_
  · dsimp only [vals, Arg.val]
    exact ⟨subBs, Rsub, hSubLenEq.symm, hSub64, hmSub, fun rc hrc => ⟨rfl, hrc⟩⟩
  · rintro ⟨rc0, ⟨⟩⟩ m1 ⟨rfl, hRc0⟩
    refine stepCall (fun (rc1, ()) m2 => m = m2 ∧ (rc1 = 1#64 → cec2ValidBs shellBs))
      (hCec2 _ m _ X ?_) ?_
    · dsimp only [vals, Arg.val]
      exact ⟨shellBs, Rsh, hShLenEq.symm, hSh64, hmSh, fun rc hrc => ⟨rfl, hrc⟩⟩
    · rintro ⟨rc1, ⟨⟩⟩ m2 ⟨rfl, hRc1⟩
      refine stepCall (fun (rc2, ()) m3 => m = m3 ∧ (rc2 = 1#64 → CutHdrValid goldBs))
        (hCutHdr _ m _ X ?_) ?_
      · dsimp only [vals, Arg.val]
        exact ⟨goldBs, Rg, hGLenEq.symm, hG64, hmG, fun rc hrc => ⟨rfl, hrc⟩⟩
      · rintro ⟨rc2, ⟨⟩⟩ m3 ⟨rfl, hRc2⟩
        refine stepCall (fun (rc3, ()) m4 => m = m4 ∧ (rc3 = 1#64 → CutHdrValid implBs))
          (hCutHdr _ m _ X ?_) ?_
        · dsimp only [vals, Arg.val]
          exact ⟨implBs, Ri, hILenEq.symm, hI64, hmI, fun rc hrc => ⟨rfl, hrc⟩⟩
        · rintro ⟨rc3, ⟨⟩⟩ m4 ⟨rfl, hRc3⟩; qbe_dsimp
          refine ⟨fun hHdrs => ?_, fun _ => hQ 0#64 (fun h => by cases h)⟩
          qbe_bool_hyp hHdrs
          rcases hHdrs with ⟨⟨hK0, hK1⟩, ⟨hK2, hK3⟩⟩
          have hSubVal := hRc0 hK0; have hShVal := hRc1 hK1
          obtain ⟨pG, hPG, hGPi, hGCut, hGOut, hGTgt, hGLane, hGSh,
            hGPiM, hGCutM, hGOutM, hGTgtM, hGLaneM, hGShM, hGLenTot,
            hGTgtDef, hGTgtOutsDef, hGLanesDef, hGLaneOutsDef, hGShDef, hGShOutsDef⟩ := hRc2 hK2
          obtain ⟨pI, hPI, hIPi, hICut, hIOut, hITgt, hILane, hISh,
            hIPiM, hICutM, hIOutM, hITgtM, hILaneM, hIShM, hILenTot,
            hITgtDef, hITgtOutsDef, hILanesDef, hILaneOutsDef, hIShDef, hIShOutsDef⟩ := hRc3 hK3
          have hSub20 : 20 ≤ subBs.length := hSubVal.1
          have hSh20 : 20 ≤ shellBs.length := hShVal.1
          have hG24 : 24 ≤ goldBs.length := by rw [hGLenTot]; unfold mulCutTotalWords; omega
          have hI24 : 24 ≤ implBs.length := by rw [hILenTot]; unfold mulCutTotalWords; omega
          have hSubOrigBd := hSubVal.2.2.2.2.1; have hSubO1 := hSubVal.2.2.2.2.2.1
          have hSubLenExact := hSubVal.2.2.2.2.2.2.2.1; have hShOrigBd := hShVal.2.2.2.2.1
          have hShLenExact := hShVal.2.2.2.2.2.2.2.1
          have hShNPiM : (word32At shellBs 2).toNat < mulCutMaxCount := by
            unfold cecMaxNodes at hShOrigBd; omega
          have hShNGM : (word32At shellBs 3).toNat < mulCutMaxCount := by
            unfold cecMaxNodes at hShOrigBd; omega
          have hSubNGM : (word32At subBs 3).toNat < mulCutMaxCount := by
            unfold cecMaxNodes at hSubOrigBd; omega
          have hWitWordsBv : (len2 >>> (2 : Nat)).toNat = bs2.length / 4 := by
            rw [bv64_lshr_toNat, hL2Eq]
          clear hSubLenEq hShLenEq hGLenEq hILenEq hSubL32 hShL32 hGL32 hIL32
            hK0 hK1 hK2 hK3 hRc0 hRc1 hRc2 hRc3
          refine stepCall (fun (rd, ()) m5 => m = m5 ∧ (rd = 1#64 →
              (word32At subBs 2).toNat = pG.nPi ∧ pG.nPi = pI.nPi ∧
              1 ≤ pG.nCut ∧ pG.nCut = pI.nCut ∧
              (word32At subBs 4).toNat = pG.nOut ∧ pG.nOut = pI.nOut ∧
              (word32At subBs 3).toNat = pG.tgt.nodes.size ∧
              pG.tgt.nodes.size = pI.tgt.nodes.size ∧
              (word32At shellBs 4).toNat = pG.nOut ∧
              1 ≤ (word32At bs2 2).toNat ∧ (word32At bs2 2).toNat ≤ mulCutLinkMaxLanes ∧
              (word32At bs2 3).toNat = (word32At shellBs 2).toNat ∧
              pG.nPi + pG.nCut < mulCutMaxCount ∧
              4 + (pG.nPi + pG.nCut) + (word32At shellBs 2).toNat + pG.shell.nodes.size +
                pI.shell.nodes.size + pG.nCut + 2 * (word32At bs2 2).toNat ≤ bs2.length / 4))
            (hDims _ m _ X ?_) ?_
          · dsimp only [vals, Arg.val]
            exact ⟨subBs, shellBs, goldBs, implBs, bs2, Rsub, Rsh, Rg, Ri, R2,
              hSub20, hSub64, hSh20, hSh64, hG24, hG64, hI24, hI64, h2Ge16, hL264',
              hShNPiM, hGPi ▸ hGPiM, hGCut ▸ hGCutM, hGSh ▸ hGShM, hISh ▸ hIShM,
              hmSub, hmSh, hmG, hmI, hm2, fun rc hrc => ⟨rfl, by
                rw [← hGPi, ← hGCut, ← hGOut, ← hGTgt, ← hGSh,
                    ← hIPi, ← hICut, ← hIOut, ← hITgt, ← hISh, hWitWordsBv] at hrc
                exact hrc⟩⟩
          · rintro ⟨rd, ⟨⟩⟩ m5 ⟨rfl, hRd⟩; qbe_dsimp
            refine ⟨fun hDOk => ?_, fun _ => hQ 0#64 (fun h => by cases h)⟩
            obtain ⟨hSubPiEq, hPiEq, hCutPos, hCutEq, hSubOEq, hOutEq, hSubGEq, hTgtEq,
              hShOEq, hNL1, hNLM, hWShPiEq, hNShPiM, hOffRecsLe⟩ :=
              hRd (of_decide_eq_true hDOk)
            clear hRd hDOk
            let subNG := (word32At subBs 3).toNat
            let subNO := (word32At subBs 4).toNat
            let shNPi := (word32At shellBs 2).toNat
            let shNG := (word32At shellBs 3).toNat
            let shNO := (word32At shellBs 4).toNat
            let nLanes := (word32At bs2 2).toNat
            let nShellPi := pG.nPi + pG.nCut
            have hSubNOM : subNO < mulCutMaxCount := by
              rw [show subNO = pG.nOut from hSubOEq]; exact hGOutM
            have hSubO1' : 1 ≤ pG.nOut := hSubOEq ▸ hSubO1
            have hSubOLe : 4 * (5 + 2 * subNG + 2 * subNO) ≤ subBs.length := by
              rw [hSubLenExact]; exact Nat.le_of_eq (mul4_cec2_len subNG subNO)
            have hGBnds := mulCutTotalWords_bounds pG.nCut pG.nOut pG.tgt.nodes.size
              pG.lanes.nodes.size pG.shell.nodes.size
            have hIBnds := mulCutTotalWords_bounds pI.nCut pI.nOut pI.tgt.nodes.size
              pI.lanes.nodes.size pI.shell.nodes.size
            have hGOutLe : 4 * (6 + 2 * subNG + subNO) ≤ goldBs.length := by
              rw [hGLenTot, show subNG = pG.tgt.nodes.size from hSubGEq,
                  show subNO = pG.nOut from hSubOEq]; exact hGBnds.1
            have hIOutLe : 4 * (6 + 2 * subNG + subNO) ≤ implBs.length := by
              rw [hILenTot, show subNG = pI.tgt.nodes.size from hSubGEq.trans hTgtEq,
                  show subNO = pI.nOut from hSubOEq.trans hOutEq]; exact hIBnds.1
            have hShOLe : 4 * (5 + 2 * shNG + 2 * pG.nOut) ≤ shellBs.length := by
              rw [hShLenExact, ← hShOEq]; exact Nat.le_of_eq (mul4_cec2_len shNG shNO)
            have hGShOLe : 4 * (6 + 2 * pG.tgt.nodes.size + pG.nOut + 2 * pG.lanes.nodes.size +
                pG.nCut + pG.lanes.nodes.size + 2 * pG.shell.nodes.size + pG.nOut) ≤
                goldBs.length := hGLenTot ▸ hGBnds.2.2
            have hIShOLe : 4 * (6 + 2 * pI.tgt.nodes.size + pI.nOut + 2 * pI.lanes.nodes.size +
                pI.nCut + pI.lanes.nodes.size + 2 * pI.shell.nodes.size + pI.nOut) ≤
                implBs.length := hILenTot ▸ hIBnds.2.2
            have hGLaneOLe : 4 * (6 + 2 * pG.tgt.nodes.size + pG.nOut + 2 * pG.lanes.nodes.size +
                pG.nCut) ≤ goldBs.length := hGLenTot ▸ hGBnds.2.1
            have hILaneOLe : 4 * (6 + 2 * pI.tgt.nodes.size + pI.nOut + 2 * pI.lanes.nodes.size +
                pI.nCut) ≤ implBs.length := hILenTot ▸ hIBnds.2.1
            have hWLen4 : bs2.length = 4 * (bs2.length / 4) := div4_mul4_of_mod4 hAl2
            have hRdSub := rd32Bound_mulCut hRead hmSub hSub64
            have hRdSh := rd32Bound_mulCut hRead hmSh hSh64
            have hRdG := rd32Bound_mulCut hRead hmG hG64
            have hRdI := rd32Bound_mulCut hRead hmI hI64
            have hRd2 := rd32Bound_mulCut hRead hm2 hL264'
            clear hGBnds hIBnds
            refine hRdSub.varEq (idx := .imm 3) (n := 3) rfl (by omega) fun subNGV hV1 =>
              hRdSub.varEq (idx := .imm 4) (n := 4) rfl (by omega) fun subNOV hV2 => ?_
            have hSubNGV : subNGV.toNat = subNG := by rw [hV1, bv64_u32_toNat]
            have hSubNOV : subNOV.toNat = subNO := by rw [hV2, bv64_u32_toNat]
            clear hV1 hV2 hRdSub
            refine stepCall (fun (rt, ()) m6 => m = m6 ∧ (rt = 1#64 →
                readAndPairs goldBs 6 subNG = readAndPairs subBs 5 subNG ∧
                readAndPairs implBs 6 subNG = readAndPairs subBs 5 subNG ∧
                (∀ o < subNO, word32At subBs (5 + 2 * subNG + 2 * o + 0) =
                  word32At goldBs (6 + 2 * subNG + o)) ∧
                (∀ o < subNO, word32At subBs (5 + 2 * subNG + 2 * o + 1) =
                  word32At implBs (6 + 2 * subNG + o))))
              (hTgt _ m _ X ?_) ?_
            · dsimp only [vals, Arg.val]
              exact ⟨subBs, goldBs, implBs, Rsub, Rg, Ri,
                hSubNGV ▸ hSubNGM, hSubNOV ▸ hSubNOM,
                by rw [hSubNGV, hSubNOV]; exact hSubOLe, hSub64,
                by rw [hSubNGV, hSubNOV]; exact hGOutLe, hG64,
                by rw [hSubNGV, hSubNOV]; exact hIOutLe, hI64,
                hmSub, hmG, hmI, fun rc hrc => ⟨rfl, by rw [hSubNGV, hSubNOV] at hrc; exact hrc⟩⟩
            · rintro ⟨rt, ⟨⟩⟩ m6 ⟨rfl, hRt⟩; qbe_dsimp
              refine ⟨fun hTOk => ?_, fun _ => hQ 0#64 (fun h => by cases h)⟩
              obtain ⟨hTgtGEq, hTgtIEq, hOutGEq, hOutIEq⟩ := hRt (of_decide_eq_true hTOk)
              clear hRt hTOk hSubNGV hSubNOV
              refine hRdG.varEq (idx := .imm 0) (n := 0) rfl (by omega) fun gNPiV hG0 =>
                hRdG.varEq (idx := .imm 1) (n := 1) rfl (by omega) fun gNCutV hG1 =>
                hRdG.varEq (idx := .imm 5) (n := 5) rfl (by omega) fun gNShV hG5 =>
                hRdI.varEq (idx := .imm 5) (n := 5) rfl (by omega) fun iNShV hI5 =>
                hRdSh.varEq (idx := .imm 2) (n := 2) rfl (by omega) fun shNPiV hS2 =>
                hRd2.varEq (idx := .imm 2) (n := 2) rfl (by omega) fun nLanesV hW2 => ?_
              qbe_dsimp
              have hGN0 : gNPiV.toNat = pG.nPi := by rw [hG0, bv64_u32_toNat, ← hGPi]
              have hGN1 : gNCutV.toNat = pG.nCut := by rw [hG1, bv64_u32_toNat, ← hGCut]
              have hGN5 : gNShV.toNat = pG.shell.nodes.size := by rw [hG5, bv64_u32_toNat, ← hGSh]
              have hIN5 : iNShV.toNat = pI.shell.nodes.size := by rw [hI5, bv64_u32_toNat, ← hISh]
              have hSN2 : shNPiV.toNat = shNPi := by rw [hS2, bv64_u32_toNat]
              have hWN2 : nLanesV.toNat = nLanes := by rw [hW2, bv64_u32_toNat]
              clear hG0 hG1 hG5 hI5 hS2 hW2 hRdSh hRdG hRdI hRd2
              have hNShPiBv : (gNPiV + gNCutV).toNat = nShellPi := by
                rw [bv64_add_toNat _ _ (by rw [hGN0, hGN1]; omega), hGN0, hGN1]
              let shPiToCec := readWords bs2 4 nShellPi
              let cecPiToSh := readWords bs2 (4 + nShellPi) shNPi
              let shGToCec := readWords bs2 (4 + nShellPi + shNPi) pG.shell.nodes.size
              let shIToCec := readWords bs2 (4 + nShellPi + shNPi + pG.shell.nodes.size)
                pI.shell.nodes.size
              let offShG := 6 + 2 * pG.tgt.nodes.size + pG.nOut + 2 * pG.lanes.nodes.size +
                pG.nCut + pG.lanes.nodes.size
              let offShI := 6 + 2 * pI.tgt.nodes.size + pI.nOut + 2 * pI.lanes.nodes.size +
                pI.nCut + pI.lanes.nodes.size
              refine stepCall (fun (rs, ()) m7 => m = m7 ∧ (rs = 1#64 →
                  ShellPartPost shellBs goldBs implBs nShellPi shNPi shNG offShG offShI
                    pG pI shPiToCec cecPiToSh shGToCec shIToCec))
                (hSh _ m _ X ?_) ?_
              · dsimp only [vals, Arg.val]
                exact ⟨shellBs, goldBs, implBs, bs2, Rsh, Rg, Ri, R2,
                  hSh20, hSh64, hG24, hG64, hI24, hI64, hL264',
                  by rw [hNShPiBv, ← hGPi, ← hGCut],
                  by rw [hNShPiBv, ← hIPi, ← hICut, ← hPiEq, ← hCutEq],
                  hSN2, by rw [← hGOut, ← hIOut, hOutEq],
                  hNShPiBv ▸ hNShPiM, hSN2 ▸ hShNPiM, hShNGM,
                  hGPi ▸ hGPiM, hGCut ▸ hGCutM, hGOut ▸ hGOutM, hGTgt ▸ hGTgtM,
                  hGLane ▸ hGLaneM, hGSh ▸ hGShM,
                  hIPi ▸ hIPiM, hICut ▸ hICutM, hIOut ▸ hIOutM, hITgt ▸ hITgtM,
                  hILane ▸ hILaneM, hISh ▸ hIShM,
                  by rw [← hGOut]; exact hShOLe,
                  by rw [← hGTgt, ← hGOut, ← hGLane, ← hGCut, ← hGSh]; exact hGShOLe,
                  by rw [← hITgt, ← hIOut, ← hILane, ← hICut, ← hISh]; exact hIShOLe,
                  by rw [hNShPiBv, hSN2, ← hGSh, ← hISh]; omega,
                  hmSh, hmG, hmI, hm2, fun rc hrc => ⟨rfl, by
                    rw [hNShPiBv, hSN2, ← hGTgt, ← hGOut, ← hGLane, ← hGCut,
                        ← hGSh, ← hITgt, ← hIOut, ← hILane, ← hICut, ← hISh] at hrc
                    exact hrc⟩⟩
              · rintro ⟨rs, ⟨⟩⟩ m7 ⟨rfl, hRs⟩; qbe_dsimp
                refine ⟨fun hSOk => ?_, fun _ => hQ 0#64 (fun h => by cases h)⟩
                have hShPart := hRs (of_decide_eq_true hSOk)
                clear hRs hSOk
                have hWB := link_wit_section_bnds hNShPiM hShNPiM hGShM hIShM hGCutM hOffRecsLe
                have hU0 : ((4 : BitVec 64) + (gNPiV + gNCutV)).toNat = 4 + nShellPi := by
                  rw [bv64_add_toNat _ _ (by rw [hNShPiBv]; exact hWB.1), hNShPiBv]; rfl
                have hU1 : ((4 : BitVec 64) + (gNPiV + gNCutV) + shNPiV).toNat =
                    4 + nShellPi + shNPi := by
                  rw [bv64_add_toNat _ _ (by rw [hU0, hSN2]; exact hWB.2.1), hU0, hSN2]
                have hU2 : ((4 : BitVec 64) + (gNPiV + gNCutV) + shNPiV + gNShV).toNat =
                    4 + nShellPi + shNPi + pG.shell.nodes.size := by
                  rw [bv64_add_toNat _ _ (by rw [hU1, hGN5]; exact hWB.2.2.1), hU1, hGN5]
                have hOffCut2 : ((4 : BitVec 64) + (gNPiV + gNCutV) + shNPiV + gNShV +
                    iNShV).toNat = 4 + nShellPi + shNPi + pG.shell.nodes.size +
                    pI.shell.nodes.size := by
                  rw [bv64_add_toNat _ _ (by rw [hU2, hIN5]; exact hWB.2.2.2.1), hU2, hIN5]
                have hOffSl : ((4 : BitVec 64) + (gNPiV + gNCutV) + shNPiV + gNShV + iNShV +
                    gNCutV).toNat = 4 + nShellPi + shNPi + pG.shell.nodes.size +
                    pI.shell.nodes.size + pG.nCut := by
                  rw [bv64_add_toNat _ _ (by rw [hOffCut2, hGN1]; exact hWB.2.2.2.2.1),
                      hOffCut2, hGN1]
                let offC2N := 4 + nShellPi + shNPi + pG.shell.nodes.size + pI.shell.nodes.size
                let offSlN := offC2N + pG.nCut
                let slices := (List.range nLanes).map fun k =>
                  ((word32At bs2 (offSlN + 2 * k)).toNat,
                   (word32At bs2 (offSlN + 2 * k + 1)).toNat)
                let cutToLane := readWords bs2 offC2N pG.nCut
                refine stepCall (fun (rcov, ()) m8 => m = m8 ∧
                    (rcov = 1#64 →
                      (∀ k < nLanes,
                        let lo := (word32At bs2 (offSlN + 2 * k)).toNat
                        let sl := (word32At bs2 (offSlN + 2 * k + 1)).toNat
                        1 ≤ sl ∧ sl ≤ mulCutLinkMaxSliceLen ∧ lo + sl ≤ pG.nCut) ∧
                      (∀ c < pG.nCut,
                        let l := (cutToLane.getD c 0).toNat
                        ∃ sl, slices[l]? = some sl ∧ sl.1 ≤ c ∧ c < sl.1 + sl.2)))
                  (hCov _ m _ X ?_) ?_
                · dsimp only [vals, Arg.val]
                  exact ⟨bs2, R2, hGN1 ▸ hGCutM, hWN2 ▸ hNL1, hWN2 ▸ hNLM,
                    by rw [hOffCut2, hGN1]; exact hWB.2.2.2.2.2.1,
                    by rw [hOffSl, hWN2]; exact hWB.2.2.2.2.2.2, hL264', hm2,
                    fun rc hrc => ⟨rfl, by rw [hOffCut2, hOffSl, hGN1, hWN2] at hrc; exact hrc⟩⟩
                · rintro ⟨rcov, ⟨⟩⟩ m8 ⟨rfl, hRcov⟩; qbe_dsimp
                  refine ⟨fun hCovOk => ?_, fun _ => hQ 0#64 (fun h => by cases h)⟩
                  obtain ⟨hSlBnd, hCutCov⟩ := hRcov (of_decide_eq_true hCovOk)
                  refine stepCall (fun (rall, ()) m9 => m = m9 ∧
                      (rall = 1#64 → AllLanesPost bs1 nLanes slices pG pI))
                    (hAll _ m _ X ?_) ?_
                  · dsimp only [vals, Arg.val]
                    exact ⟨bs1, bs2, goldBs, implBs, R1, R2, Rg, Ri,
                      hL1Eq, hL164, hAl1, h2Ge16, by rw [hWitWordsBv]; exact hWLen4,
                      hL264', hG24, hI24,
                      by rw [← hIPi, ← hGPi, hPiEq], by rw [← hICut, ← hGCut, hCutEq],
                      hGPi ▸ hGPiM, hGCut ▸ hGCutM, by rw [← hGPi, ← hGCut]; exact hNShPiM,
                      hGOut ▸ hGOutM, hGTgt ▸ hGTgtM, hGLane ▸ hGLaneM, hGSh ▸ hGShM,
                      hIOut ▸ hIOutM, hITgt ▸ hITgtM, hILane ▸ hILaneM, hISh ▸ hIShM,
                      by rw [hWShPiEq]; exact hShNPiM, hNL1, hNLM,
                      by rw [← hGPi, ← hGCut, ← hGSh, ← hISh, hWShPiEq, hWitWordsBv]
                         exact hOffRecsLe,
                      by rw [← hGTgt, ← hGOut, ← hGLane, ← hGCut]; exact hGLaneOLe, hG64,
                      by rw [← hITgt, ← hIOut, ← hILane, ← hGCut, hCutEq]; exact hILaneOLe, hI64,
                      by rw [← hGPi, ← hGCut, ← hGSh, ← hISh, hWShPiEq]; exact hSlBnd,
                      hm1, hm2, hmG, hmI, fun rc hrc => ⟨rfl, by
                        rw [← hGPi, ← hGCut, ← hGOut, ← hGTgt, ← hGLane, ← hGSh,
                            ← hIOut, ← hITgt, ← hILane, ← hISh, hWShPiEq] at hrc
                        intro h1
                        obtain ⟨bl, hblLen, hblUnp, hblRecs⟩ := hrc h1
                        refine ⟨bl, hblLen, hblUnp, fun idx hidx => ?_⟩
                        obtain ⟨cb, lo, sl, v2p, p2b, lg, li, h1', h2', h3', h4', h5', h6'⟩ :=
                          hblRecs idx hidx
                        refine ⟨cb, lo, sl, v2p, p2b, lg, li, h1', h2', h3', h4', ?_, ?_⟩
                        · rw [hGLanesDef, hGLaneOutsDef]; exact h5'
                        · rw [hILanesDef, hILaneOutsDef, ← hPiEq, ← hCutEq]; exact h6'⟩⟩
                  · rintro ⟨rall, ⟨⟩⟩ m9 ⟨rfl, hRall⟩; qbe_dsimp
                    exact hQ rall fun h1 =>
                      mulCutLinkOk_assemble hUnp0 hSubVal hShVal hPG hPI hPiEq hCutEq hOutEq
                        hCutPos hSubO1' hSubPiEq hSubOEq hSubGEq hTgtEq hShOEq
                        hGTgtDef hITgtDef hGTgtOutsDef hITgtOutsDef hGShDef hIShDef
                        hGShOutsDef hIShOutsDef hTgtGEq hTgtIEq hOutGEq hOutIEq
                        (by simp only [shGToCec, readWords, Array.size_ofFn])
                        (by simp only [shIToCec, readWords, Array.size_ofFn])
                        hShPart hNL1 hNLM
                        (by simp only [slices, List.length_map, List.length_range]; rfl)
                        (by simp only [cutToLane, readWords, Array.size_ofFn])
                        hCutCov (hRall h1) hAl2

end

end LeanQbe.T.Examples.Cec.MulCutNative
