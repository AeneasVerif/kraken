/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cec.MulCutNative.LinkProofsB
import LeanQbe.T.Logic.Rules
import LeanQbe.T.WPGenLemmas
import LeanQbe.T.OpsLemmas

@[expose] public section

/-!
# Read-Only WP Proofs for `MulCutNative` v2 — Part C (Top-Level Linkage & Cut Coverage)
  (`LeanQbe.T.Examples.Cec.MulCutNative.LinkProofsC`)

Strictly `<= std3` (`0` `sorry`, `0` warnings) WP specifications and proofs for the final `4`
functions of `mulCutLinkFns`:
`check_slices`, `check_cut_cover`, `check_all_lanes`, and the top-level exported
`mul_cut_link_check(%buf0, %len0, %buf1, %len1, %buf2, %len2) -> l`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cec.MulCutNative

open Std.ExtHashMap
open LeanQbe.T LeanQbe.T.ProofUtil
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Cec.Ref

/-! ## 1. Function Specifications (Part C: 4 Functions) -/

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

/-- Spec for `mul_cut_link_check_dims`. -/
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

/-- Spec for `mul_cut_link_check_tgt_part`. -/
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

/-- Spec for `mul_cut_link_check_shell_part`. -/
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
def mulCutLinkCheckSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (buf0, len0, buf1, len1, buf2, len2, ()) m Q _ =>
    ∃ (bs0 bs1 bs2 : List UInt8) (R0 R1 R2 : Mem 64 → Prop),
      len0.toNat = bs0.length ∧ bs0.length < 2 ^ 48 ∧
      len1.toNat = bs1.length ∧ bs1.length < 2 ^ 48 ∧
      len2.toNat = bs2.length ∧ bs2.length < 2 ^ 48 ∧
      (bytes buf0 bs0 ⋆ R0) m ∧ (bytes buf1 bs1 ⋆ R1) m ∧ (bytes buf2 bs2 ⋆ R2) m ∧
      ∀ rc : BitVec 64, (rc = 1#64 → MulCutLinkOk bs0 bs1 bs2) → Q (rc, ()) m

/-! ## 2. Framed-Unpack Concatenation Helper -/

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
          rw [ih hRec]
          simp
      · cases h1
    · cases h1

private theorem link_wp_let_step {Γ : Env} {rs bs : List Ty} {op : Op Val bs}
    {k : Tup Val bs → Expr Val Cont rs} {Q : Post rs} {X : XPost} {m : Mem 64}
    {r : Tup Val bs}
    (hop : ∀ P : Tup Val bs → Prop, P r →
      wp Γ (rs := []) (fun _ _ => True) (fun _ _ _ _ => True)
        (.let_ op (fun v => .jump (fun x _ => P x) (Tup.map (fun _ => Arg.var) v))) m)
    (hk : wp Γ Q X (k r) m) : wp Γ Q X (.let_ op k) m := by
  have h := hop (fun v => wp Γ Q X (k v) m) hk
  have hmap : ∀ (ts : List Ty) (v : Tup Val ts),
      vals (Tup.map (fun _ => Arg.var) v) = v := by
    intro ts; induction ts with
    | nil => intro v; cases v; rfl
    | cons _ _ ih => rintro ⟨a, vs⟩; exact congrArg (Prod.mk a) (ih vs)
  simpa only [wp, hmap] using h

private theorem link_wp_jnz_ret0 {Γ : Env} {b : Bool}
    {t : Expr Val Cont [i64]} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    (ht : b = true → wp Γ Q X t m)
    (hf : b = false → Q (0#64, ()) m) :
    wp Γ Q X (.jnz (.var b) t (.ret (.imm 0#64, ()))) m :=
  ⟨ht, hf⟩

private theorem link_select_1_0_eq_1 {b : Bool}
    (h : (if b = true then (1 : Val i64) else 0) = 1#64) : b = true := by
  cases b
  · cases h
  · rfl

private theorem linkStepReadVar {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {bufArg idxArg : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    {bs : List UInt8} {R : Mem 64 → Prop} {n : Nat}
    (hRead : ∀ xs m Q X, readU32Spec xs m Q X → Γ "mul_cut_read_u32" [i64, i64] [i64] xs m Q X)
    (hm : (bytes bufArg.val bs ⋆ R) m) (hLen64 : bs.length ≤ 2 ^ 64)
    (hIdx : idxArg.val.toNat = n) (hBnd : 4 * n + 4 ≤ bs.length)
    (hk : ∀ v : Val i64, v = BitVec.ofNat 64 (word32At bs n).toNat →
      wp Γ Q X (k (v, ())) m) :
    wp Γ Q X (.call "mul_cut_read_u32" (as := [i64, i64]) (bs := [i64]) (bufArg, idxArg, ()) k) m :=
  linkStepCall (fun (v, ()) m' => m = m' ∧ v = BitVec.ofNat 64 (word32At bs n).toNat)
    (hRead _ m _ X ⟨bs, R, by rw [hIdx]; exact hBnd, hLen64, hm, ⟨rfl, by rw [hIdx]⟩⟩)
    (fun ⟨v, ⟨⟩⟩ m' ⟨hm', hv⟩ => hm' ▸ hk v hv)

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

local macro "link_step_wp" : tactic =>
  `(tactic| (
    repeat (
      apply link_wp_let_step
      · intro P hP; dsimp only [LeanQbe.T.Tup.map]
        simp only [
          LeanQbe.T.wp_let_add_eq, LeanQbe.T.wp_let_and_eq,
          LeanQbe.T.wp_let_lshr_eq, LeanQbe.T.wp_let_shl_eq,
          LeanQbe.T.wp_let_cmp_eq, LeanQbe.T.wp_let_select_eq,
          LeanQbe.T.wp_jump, LeanQbe.T.vals_nil, LeanQbe.T.vals_cons,
          LeanQbe.T.Arg.val_var, LeanQbe.T.Arg.val_imm,
          LeanQbe.T.Ty.hasFloat, LeanQbe.T.Ty.isFloatTree,
          LeanQbe.T.evalBits_eq_beq, LeanQbe.T.evalBits_ult_eq,
          LeanQbe.T.evalBits_ule_eq, LeanQbe.T.evalBits_uge_eq,
          LeanQbe.T.lift2, LeanQbe.T.liftCmp, cast_eq,
          ite_true, ite_false, Bool.false_eq_true, Bool.true_eq_false,
          BitVec.reduceToNat, Nat.reduceMod]
        exact hP)))

/-! ## 3. WP Proofs for Part C (4 Functions) -/

theorem mulCutLinkCheckSlices_wp (Γ : Env)
    (hRead : ∀ xs m Q X, readU32Spec xs m Q X → Γ "mul_cut_read_u32" [i64, i64] [i64] xs m Q X) :
    ∀ xs m Q X, checkSlicesSpec xs m Q X →
      Func.wp Γ mulCutLinkCheckSlicesFn.body xs m Q X := by
  rintro ⟨witBuf, offSlices, nCut, nLanes, ⟨⟩⟩ m Q X ⟨witBs, R, hNC, hNL, hLen, hL64, hm, hQ⟩
  have hMC : mulCutMaxCount = 268435456 := rfl
  have hML : mulCutLinkMaxLanes = 1024 := rfl
  have hSM : mulCutLinkMaxSliceLen = 128 := rfl
  dsimp only [Func.wp, mulCutLinkCheckSlicesFn]
  refine wp_loop_group
    (fun rem (mV, ()) mL => m = mL ∧ ∃ idx : Nat, idx ≤ nLanes.toNat ∧ rem = nLanes.toNat - idx ∧
      mV = BitVec.ofNat 64 idx ∧
      ∀ k < idx,
        let lo := (word32At witBs (offSlices.toNat + 2 * k)).toNat
        let sl := (word32At witBs (offSlices.toNat + 2 * k + 1)).toNat
        1 ≤ sl ∧ sl ≤ mulCutLinkMaxSliceLen ∧ lo + sl ≤ nCut.toNat)
    ?_ (fun J hJ => by
      t_wp_unfold
      exact hJ nLanes.toNat (0#64, ()) m
        ⟨rfl, 0, Nat.zero_le _, by omega, rfl, fun _ h => by omega⟩)
  rintro J rem ⟨mV, ⟨⟩⟩ mL hlt ⟨rfl, idx, hLe, hrem, rfl, hPrev⟩
  dsimp only [Blocks.get_here]; t_wp_unfold
  have hiN : (BitVec.ofNat 64 idx).toNat = idx := link_bv64_ofNat_toNat_lt (by omega)
  refine ⟨fun hDone => ?_, fun hCont => ?_⟩
  · have hGe : nLanes.toNat ≤ idx := by simp [BitVec.ule, hiN] at hDone; exact hDone
    exact hQ 1#64 fun _ k hk => hPrev k (by omega)
  · have hiLt : idx < nLanes.toNat := by simp [BitVec.ule, hiN] at hCont; exact hCont
    have hi0 : (offSlices + ((BitVec.ofNat 64 idx) <<< 1)).toNat =
        offSlices.toNat + 2 * idx := by
      have h2 : (((BitVec.ofNat 64 idx) <<< 1)).toNat = 2 * idx := by
        rw [link_bv64_shl1_toNat (by rw [hiN]; omega), hiN]
      rw [link_bv64_add_toNat (by bv64_nat; rw [h2]; omega), h2]
    have hi1 : (offSlices + ((BitVec.ofNat 64 idx) <<< 1) + 1).toNat =
        offSlices.toNat + 2 * idx + 1 := by
      rw [link_bv64_add_toNat (by bv64_nat; rw [hi0]; omega), hi0]; rfl
    refine linkStepRead hRead hm hL64 hi0 (by omega) ?_; t_wp_unfold
    refine linkStepRead hRead hm hL64 hi1 (by omega) ?_; t_wp_unfold
    let lo := (word32At witBs (offSlices.toNat + 2 * idx)).toNat
    let sl := (word32At witBs (offSlices.toNat + 2 * idx + 1)).toNat
    have hLo32 : lo < 2 ^ 32 := (word32At witBs _).toNat_lt
    have hSl32 : sl < 2 ^ 32 := (word32At witBs _).toNat_lt
    have hHiBv : (BitVec.ofNat 64 lo + BitVec.ofNat 64 sl).toNat = lo + sl := by
      rw [link_bv64_add_toNat
          (by bv64_nat; rw [link_bv64_eq_ofNat_u32, link_bv64_eq_ofNat_u32]; omega),
          link_bv64_eq_ofNat_u32, link_bv64_eq_ofNat_u32]
    refine ⟨fun hOk => ?_, fun _ => hQ 0#64 (fun h => by cases h)⟩
    dsimp only [lo, sl] at hHiBv
    simp only [Bool.and_eq_true, BitVec.ule, decide_eq_true_eq, link_bv64_eq_ofNat_u32,
      hHiBv] at hOk
    have hNext : BitVec.ofNat 64 idx + 1 = BitVec.ofNat 64 (idx + 1) := by
      apply BitVec.eq_of_toNat_eq
      rw [link_bv64_add_toNat (by bv64_nat; rw [hiN]; omega), hiN,
          link_bv64_ofNat_toNat_lt (by omega)]; rfl
    refine hlt (nLanes.toNat - (idx + 1)) _ m (by omega)
      ⟨rfl, idx + 1, by omega, rfl, hNext, fun k hk => ?_⟩
    by_cases hki : k < idx
    · exact hPrev k hki
    · have : k = idx := by omega
      subst this; exact ⟨hOk.1.1, hOk.1.2, hOk.2⟩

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
  dsimp only [Func.wp, mulCutLinkCheckCutCoverFn]
  refine linkStepCall (fun (rs, ()) m1 => m = m1 ∧
      (rs = 1#64 → ∀ k < nLanes.toNat,
        let lo := (word32At witBs (offSl.toNat + 2 * k)).toNat
        let sl := (word32At witBs (offSl.toNat + 2 * k + 1)).toNat
        1 ≤ sl ∧ sl ≤ mulCutLinkMaxSliceLen ∧ lo + sl ≤ nCut.toNat))
    (hSl _ m _ X ?_) ?_
  · dsimp only [vals, Arg.val, checkSlicesSpec]
    exact ⟨witBs, R, hNC, hNLM, hLSl, hL64, hm, fun rc hrc => ⟨rfl, hrc⟩⟩
  · rintro ⟨rs, ⟨⟩⟩ m1 ⟨rfl, hRs⟩; t_wp_unfold
    refine ⟨fun hRs1 => ?_, fun _ => hQ 0#64 (fun h => by cases h)⟩
    have hSlOk := hRs hRs1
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
        t_wp_unfold
        exact hJ nCut.toNat (0#64, ()) m
          ⟨rfl, 0, Nat.zero_le _, by omega, rfl, fun _ h => by omega⟩)
    rintro J rem ⟨cV, ⟨⟩⟩ mL hlt ⟨rfl, c, hcLe, hrem, rfl, hPrev⟩
    dsimp only [Blocks.get_here]; t_wp_unfold
    have hcN : (BitVec.ofNat 64 c).toNat = c := link_bv64_ofNat_toNat_lt (by omega)
    refine ⟨fun hDone => ?_, fun hCont => ?_⟩
    · have hGe : nCut.toNat ≤ c := by simp [BitVec.ule, hcN] at hDone; exact hDone
      refine hQ 1#64 fun _ => ⟨hSlOk, fun k hk => ?_⟩
      rw [link_readWords_getD hk]
      exact hPrev k (by omega)
    · have hcLt : c < nCut.toNat := by simp [BitVec.ule, hcN] at hCont; exact hCont
      have hCi : (offCut + BitVec.ofNat 64 c).toNat = offCut.toNat + c := by
        rw [link_bv64_add_toNat (by bv64_nat; rw [hcN]; omega), hcN]
      refine linkStepRead hRead hm hL64 hCi (by omega) ?_; t_wp_unfold
      let l := (word32At witBs (offCut.toNat + c)).toNat
      refine ⟨fun hMLt => ?_, fun _ => hQ 0#64 (fun h => by cases h)⟩
      have hlLt : l < nLanes.toNat := by
        rw [BitVec.ult, link_bv64_eq_ofNat_u32] at hMLt; exact of_decide_eq_true hMLt
      have hi0 : (offSl + ((BitVec.ofNat 64 l) <<< 1)).toNat =
          offSl.toNat + 2 * l := by
        have h2 : (((BitVec.ofNat 64 l) <<< 1)).toNat = 2 * l := by
          rw [link_bv64_shl1_toNat (by rw [link_bv64_eq_ofNat_u32]; omega), link_bv64_eq_ofNat_u32]
        rw [link_bv64_add_toNat (by bv64_nat; rw [h2]; omega), h2]
      have hi1 : (offSl + ((BitVec.ofNat 64 l) <<< 1) + 1).toNat =
          offSl.toNat + 2 * l + 1 := by
        rw [link_bv64_add_toNat (by bv64_nat; rw [hi0]; omega), hi0]; rfl
      refine linkStepRead hRead hm hL64 hi0 (by omega) ?_; t_wp_unfold
      refine linkStepRead hRead hm hL64 hi1 (by omega) ?_; t_wp_unfold
      let lo := (word32At witBs (offSl.toNat + 2 * l)).toNat
      let sl := (word32At witBs (offSl.toNat + 2 * l + 1)).toNat
      have hLo32 : lo < 2 ^ 32 := (word32At witBs _).toNat_lt
      have hSl32 : sl < 2 ^ 32 := (word32At witBs _).toNat_lt
      have hHiBv : (BitVec.ofNat 64 lo + BitVec.ofNat 64 sl).toNat = lo + sl := by
        rw [link_bv64_add_toNat
          (by bv64_nat; rw [link_bv64_eq_ofNat_u32, link_bv64_eq_ofNat_u32]; omega),
            link_bv64_eq_ofNat_u32, link_bv64_eq_ofNat_u32]
      refine ⟨fun hOk => ?_, fun _ => hQ 0#64 (fun h => by cases h)⟩
      dsimp only [lo, sl] at hHiBv
      simp only [Bool.and_eq_true, BitVec.ule, BitVec.ult, decide_eq_true_eq,
        link_bv64_eq_ofNat_u32, hcN, hHiBv] at hOk
      have hNext : BitVec.ofNat 64 c + 1 = BitVec.ofNat 64 (c + 1) := by
        apply BitVec.eq_of_toNat_eq
        rw [link_bv64_add_toNat (by bv64_nat; rw [hcN]; omega), hcN,
            link_bv64_ofNat_toNat_lt (by omega)]; rfl
      refine hlt (nCut.toNat - (c + 1)) _ m (by omega)
        ⟨rfl, c + 1, by omega, rfl, hNext, fun k hk => ?_⟩
      by_cases hkc : k < c
      · exact hPrev k hkc
      · have : k = c := by omega
        subst this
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
  refine linkStepRead hRead hmG hG64 (n := 0) rfl (by omega) ?_
  refine linkStepRead hRead hmG hG64 (n := 1) rfl (by omega) ?_
  refine linkStepRead hRead hmG hG64 (n := 4) rfl (by omega) ?_
  refine linkStepRead hRead hmG hG64 (n := 5) rfl (by omega) ?_
  refine linkStepRead hRead hmI hI64 (n := 4) rfl (by omega) ?_
  refine linkStepRead hRead hmI hI64 (n := 5) rfl (by omega) ?_
  refine linkStepRead hRead hmW hW64 (n := 2) rfl (by omega) ?_
  refine linkStepRead hRead hmW hW64 (n := 3) rfl (by omega) ?_; t_wp_unfold
  have hSPbv : (BitVec.ofNat 64 nPi + BitVec.ofNat 64 nCut).toNat = nPi + nCut := by
    rw [link_bv64_add_toNat
          (by bv64_nat; rw [link_bv64_eq_ofNat_u32, link_bv64_eq_ofNat_u32]; omega),
        link_bv64_eq_ofNat_u32, link_bv64_eq_ofNat_u32]
  have hOffC2Bv : ((4 : BitVec 64) + (BitVec.ofNat 64 nPi + BitVec.ofNat 64 nCut) +
      BitVec.ofNat 64 cecNPi + BitVec.ofNat 64 nShellG + BitVec.ofNat 64 nShellI).toNat =
      offCutToLane := by
    have h0 : ((4 : BitVec 64) + (BitVec.ofNat 64 nPi + BitVec.ofNat 64 nCut)).toNat =
        4 + (nPi + nCut) := by
      rw [link_bv64_add_toNat (by bv64_nat; rw [hSPbv]; simp; omega), hSPbv]; rfl
    have h1 : ((4 : BitVec 64) + (BitVec.ofNat 64 nPi + BitVec.ofNat 64 nCut) +
        BitVec.ofNat 64 cecNPi).toNat = 4 + (nPi + nCut) + cecNPi := by
      rw [link_bv64_add_toNat (by bv64_nat; rw [h0, link_bv64_eq_ofNat_u32]; omega), h0,
          link_bv64_eq_ofNat_u32]
    have h2 : ((4 : BitVec 64) + (BitVec.ofNat 64 nPi + BitVec.ofNat 64 nCut) +
        BitVec.ofNat 64 cecNPi + BitVec.ofNat 64 nShellG).toNat =
        4 + (nPi + nCut) + cecNPi + nShellG := by
      rw [link_bv64_add_toNat (by bv64_nat; rw [h1, link_bv64_eq_ofNat_u32]; omega), h1,
          link_bv64_eq_ofNat_u32]
    rw [link_bv64_add_toNat (by bv64_nat; rw [h2, link_bv64_eq_ofNat_u32]; omega), h2,
        link_bv64_eq_ofNat_u32]
  have hOffSlBv : ((4 : BitVec 64) + (BitVec.ofNat 64 nPi + BitVec.ofNat 64 nCut) +
      BitVec.ofNat 64 cecNPi + BitVec.ofNat 64 nShellG + BitVec.ofNat 64 nShellI +
      BitVec.ofNat 64 nCut).toNat = offSlices := by
    rw [link_bv64_add_toNat (by bv64_nat; rw [hOffC2Bv, link_bv64_eq_ofNat_u32]; omega), hOffC2Bv,
        link_bv64_eq_ofNat_u32]
  have hOffRecsBv : ((4 : BitVec 64) + (BitVec.ofNat 64 nPi + BitVec.ofNat 64 nCut) +
      BitVec.ofNat 64 cecNPi + BitVec.ofNat 64 nShellG + BitVec.ofNat 64 nShellI +
      BitVec.ofNat 64 nCut + ((BitVec.ofNat 64 nLanes) <<< 1)).toNat =
      offRecs := by
    have h2 : (((BitVec.ofNat 64 nLanes) <<< 1)).toNat = 2 * nLanes := by
      rw [link_bv64_shl1_toNat (by rw [link_bv64_eq_ofNat_u32]; omega), link_bv64_eq_ofNat_u32]
    rw [link_bv64_add_toNat (by bv64_nat; rw [hOffSlBv, h2]; omega), hOffSlBv, h2]
  have hBaseRecBv : (BitVec.ofNat 64 nPi + BitVec.ofNat 64 nLaneG + BitVec.ofNat 64 nLaneI).toNat =
      baseRec := by
    have h0 : (BitVec.ofNat 64 nPi + BitVec.ofNat 64 nLaneG).toNat = nPi + nLaneG := by
      rw [link_bv64_add_toNat
          (by bv64_nat; rw [link_bv64_eq_ofNat_u32, link_bv64_eq_ofNat_u32]; omega),
          link_bv64_eq_ofNat_u32, link_bv64_eq_ofNat_u32]
    rw [link_bv64_add_toNat (by bv64_nat; rw [h0, link_bv64_eq_ofNat_u32]; omega), h0,
        link_bv64_eq_ofNat_u32]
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
      t_wp_unfold
      have hInitWit : ((4 : BitVec 64) + (BitVec.ofNat 64 nPi + BitVec.ofNat 64 nCut) +
          BitVec.ofNat 64 cecNPi + BitVec.ofNat 64 nShellG + BitVec.ofNat 64 nShellI +
          BitVec.ofNat 64 nCut + ((BitVec.ofNat 64 nLanes) <<< 1)) =
          BitVec.ofNat 64 offRecs := by
        apply BitVec.eq_of_toNat_eq
        rw [hOffRecsBv, link_bv64_ofNat_toNat_lt (by omega)]
      exact hJ nLanes (0#64, 0#64, _, ()) m
        ⟨rfl, 0, 0, offRecs, [], Nat.zero_le _, by omega, rfl, rfl, hInitWit,
         Nat.zero_le _, rfl, hOffRecsLe, rfl, rfl, fun _ h => by omega⟩)
  rintro J rem ⟨mV, bvpPosV, witCurV, ⟨⟩⟩ mL hlt
    ⟨rfl, idx, bvpPos, witCur, acc, hIdxLe, hrem, rfl, rfl, rfl,
     hBpLe, hBp4, hWcLe, hAccLen, hUnpAcc, hPrev⟩
  dsimp only [Blocks.get_here]; t_wp_unfold
  have hiN : (BitVec.ofNat 64 idx).toNat = idx := link_bv64_ofNat_toNat_lt (by omega)
  have hBpN : (BitVec.ofNat 64 bvpPos).toNat = bvpPos := link_bv64_ofNat_toNat_lt (by omega)
  have hWcN : (BitVec.ofNat 64 witCur).toNat = witCur := link_bv64_ofNat_toNat_lt (by omega)
  refine ⟨fun hDone => ?_, fun hCont => ?_⟩
  · have hGe : nLanes ≤ idx := by
      simp [BitVec.ule, hiN] at hDone; exact hDone
    have hIdxEq : idx = nLanes := by omega
    subst hIdxEq
    refine hQ _ fun hSel => ?_
    by_cases hEqEnd :
        (BitVec.ofNat 64 bvpPos == bvpLen && BitVec.ofNat 64 witCur == witWords) = true
    · simp only [Bool.and_eq_true, beq_iff_eq] at hEqEnd
      have hBpEnd : bvpPos = bvpBs.length := by
        have ht := congrArg BitVec.toNat hEqEnd.1; rw [hBpN, hBLenEq] at ht; exact ht
      rw [hBpEnd] at hUnpAcc
      exact ⟨acc, hAccLen, hUnpAcc, hPrev⟩
    · simp [hEqEnd] at hSel
  · have hiLt : idx < nLanes := by
      simp [BitVec.ule, hiN] at hCont; exact hCont
    have hBp4Bv : (BitVec.ofNat 64 bvpPos + 4).toNat = bvpPos + 4 := by
      rw [link_bv64_add_toNat (by bv64_nat; rw [hBpN]; omega), hBpN]; rfl
    refine ⟨fun hHasHdr => ?_, fun _ => hQ 0#64 (fun h => by cases h)⟩
    have hBp4Le : bvpPos + 4 ≤ bvpBs.length := by
      rw [BitVec.ule, hBp4Bv, hBLenEq] at hHasHdr; exact of_decide_eq_true hHasHdr
    have hBwIdx : (BitVec.ofNat 64 bvpPos >>> 2).toNat = bvpPos / 4 := by
      rw [link_bv64_lshr_toNat, hBpN]
    refine linkStepRead hRead hmB (by omega) hBwIdx (by omega) ?_; t_wp_unfold
    let bvpSLen := (word32At bvpBs (bvpPos / 4)).toNat
    have hSLen32 : bvpSLen < 2 ^ 32 := (word32At bvpBs (bvpPos / 4)).toNat_lt
    have hBpNext : (BitVec.ofNat 64 bvpPos + 4 + BitVec.ofNat 64 bvpSLen).toNat =
        bvpPos + 4 + bvpSLen := by
      rw [link_bv64_add_toNat (by bv64_nat; rw [hBp4Bv, link_bv64_eq_ofNat_u32]; omega),
          hBp4Bv, link_bv64_eq_ofNat_u32]
    refine ⟨fun hFOk => ?_, fun _ => hQ 0#64 (fun h => by cases h)⟩
    dsimp only [bvpSLen] at hBpNext
    simp only [Bool.and_eq_true, beq_iff_eq, BitVec.ule, decide_eq_true_eq, hBpNext,
      hBLenEq] at hFOk
    have hSLenAl4 : bvpSLen % 4 = 0 := by
      have ht := congrArg BitVec.toNat hFOk.1
      rw [link_bv64_and3_toNat, link_bv64_eq_ofNat_u32] at ht; exact ht
    have hBpNextLe : bvpPos + 4 + bvpSLen ≤ bvpBs.length := hFOk.2
    -- Slice `curBvp := (bvpBs.drop (bvpPos + 4)).take bvpSLen`
    let curBvp := (bvpBs.drop (bvpPos + 4)).take bvpSLen
    have hCurLen : curBvp.length = bvpSLen := by
      simp only [curBvp, List.length_take, List.length_drop]; omega
    obtain ⟨Rcur, hmCur⟩ := link_bytes_slice hmB (by omega) (off := bvpPos + 4) (len := bvpSLen)
      (by omega)
    have hBvpPtrEq : bvpBuf + (BitVec.ofNat 64 bvpPos + 4) =
        bvpBuf + BitVec.ofNat 64 (bvpPos + 4) := by
      congr 1; apply BitVec.eq_of_toNat_eq
      rw [hBp4Bv, link_bv64_ofNat_toNat_lt (by omega)]
    rw [← hBvpPtrEq] at hmCur
    change (bytes _ curBvp ⋆ Rcur) m at hmCur
    -- Read `(lo, sl)` from `offSlices + 2 * idx`
    have hS0 : ((4 : BitVec 64) + (BitVec.ofNat 64 nPi + BitVec.ofNat 64 nCut) +
        BitVec.ofNat 64 cecNPi + BitVec.ofNat 64 nShellG + BitVec.ofNat 64 nShellI +
        BitVec.ofNat 64 nCut + ((BitVec.ofNat 64 idx) <<< 1)).toNat =
        offSlices + 2 * idx := by
      have h2 : (((BitVec.ofNat 64 idx) <<< 1)).toNat = 2 * idx := by
        rw [link_bv64_shl1_toNat (by rw [hiN]; omega), hiN]
      rw [link_bv64_add_toNat (by bv64_nat; rw [hOffSlBv, h2]; omega), hOffSlBv, h2]
    have hS1 : ((4 : BitVec 64) + (BitVec.ofNat 64 nPi + BitVec.ofNat 64 nCut) +
        BitVec.ofNat 64 cecNPi + BitVec.ofNat 64 nShellG + BitVec.ofNat 64 nShellI +
        BitVec.ofNat 64 nCut + ((BitVec.ofNat 64 idx) <<< 1) + 1).toNat =
        offSlices + 2 * idx + 1 := by
      rw [link_bv64_add_toNat (by bv64_nat; rw [hS0]; omega), hS0]; rfl
    refine linkStepRead hRead hmW hW64 hS0 (by omega) ?_; t_wp_unfold
    refine linkStepRead hRead hmW hW64 hS1 (by omega) ?_; t_wp_unfold
    let lo := (word32At witBs (offSlices + 2 * idx)).toNat
    let sl := (word32At witBs (offSlices + 2 * idx + 1)).toNat
    have ⟨hSl1, hSlM, hLoHi⟩ := hSlOk idx hiLt
    -- Call `check_bvp_wf`
    refine linkStepCall (fun (rwf, ()) m1 => m = m1 ∧ (rwf = 1#64 → bvpLaneValidBs curBvp sl))
      (hBwf _ m _ X ?_) ?_
    · dsimp only [vals, Arg.val, checkBvpWfSpec]
      exact ⟨curBvp, Rcur, by rw [link_bv64_eq_ofNat_u32, hCurLen], by omega, hmCur,
        fun rc hrc => ⟨rfl, by rw [link_bv64_eq_ofNat_u32] at hrc; exact hrc⟩⟩
    · rintro ⟨rwf, ⟨⟩⟩ m1 ⟨rfl, hRwf⟩; t_wp_unfold
      refine ⟨fun hRwf1 => ?_, fun _ => hQ 0#64 (fun h => by cases h)⟩
      have hCurVal := hRwf hRwf1
      have hCur32 : 32 ≤ curBvp.length := hCurVal.2.2.1
      have hNV : (word32At curBvp 2).toNat < mulCutMaxCount := hCurVal.2.2.2.2.2.2.1
      let nVars := (word32At curBvp 2).toNat
      refine linkStepRead hRead hmCur (by omega) (n := 2) rfl (by omega) ?_; t_wp_unfold
      have hRecW : (BitVec.ofNat 64 nVars +
          (BitVec.ofNat 64 nPi + BitVec.ofNat 64 nLaneG + BitVec.ofNat 64 nLaneI)).toNat =
          nVars + baseRec := by
        rw [link_bv64_add_toNat (by bv64_nat; rw [link_bv64_eq_ofNat_u32, hBaseRecBv]; omega),
            link_bv64_eq_ofNat_u32, hBaseRecBv]
      have hWitNext : (BitVec.ofNat 64 witCur + (BitVec.ofNat 64 nVars +
          (BitVec.ofNat 64 nPi + BitVec.ofNat 64 nLaneG + BitVec.ofNat 64 nLaneI))).toNat =
          witCur + (nVars + baseRec) := by
        rw [link_bv64_add_toNat (by bv64_nat; rw [hWcN, hRecW]; omega), hWcN, hRecW]
      refine ⟨fun hWInB => ?_, fun _ => hQ 0#64 (fun h => by cases h)⟩
      have hWitNextLe : witCur + (nVars + baseRec) ≤ witWords.toNat := by
        rw [BitVec.ule, hWitNext] at hWInB; exact of_decide_eq_true hWInB
      have hLo32 : lo < 2 ^ 32 := (word32At witBs (offSlices + 2 * idx)).toNat_lt
      have hSl32 : sl < 2 ^ 32 := (word32At witBs (offSlices + 2 * idx + 1)).toNat_lt
      have hSlM' : sl ≤ mulCutLinkMaxSliceLen := hSlM
      have hSlPk : (((BitVec.ofNat 64 lo) <<< 16) ||| BitVec.ofNat 64 sl) =
          BitVec.ofNat 64 (lo * 65536 + sl) := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
            link_bv64_eq_ofNat_u32, link_bv64_eq_ofNat_u32,
            Nat.mod_eq_of_lt (by omega : lo * 2 ^ 16 < 2 ^ 64),
            link_bv64_ofNat_toNat_lt (by omega)]
        have hAddOr : ∀ (w a c : Nat), a < 2 ^ w → a + c * 2 ^ w = a ||| (c <<< w) := by
          intro w; induction w with
          | zero =>
            intro a c ha
            have : a = 0 := by omega
            subst this; simp [Nat.shiftLeft_zero]
          | succ w ih =>
            intro a c ha
            have hpow : 2 ^ (w + 1) = 2 * 2 ^ w := by rw [Nat.pow_succ]; omega
            have hmul : c * 2 ^ (w + 1) = 2 * (c * 2 ^ w) := by rw [hpow, Nat.mul_left_comm]
            apply Nat.eq_of_testBit_eq; intro j
            cases j with
            | zero =>
              rw [Nat.testBit_or, Nat.testBit_zero, Nat.testBit_zero, Nat.testBit_zero,
                  Nat.shiftLeft_eq]
              have h1 : (a + c * 2 ^ (w + 1)) % 2 = a % 2 := by rw [hmul]; omega
              have h2 : (c * 2 ^ (w + 1)) % 2 = 0 := by rw [hmul]; omega
              rw [h1, h2]; simp
            | succ j =>
              rw [Nat.testBit_or, Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ,
                  Nat.shiftLeft_eq]
              have h1 : (a + c * 2 ^ (w + 1)) / 2 = a / 2 + c * 2 ^ w := by rw [hmul]; omega
              have h2 : (c * 2 ^ (w + 1)) / 2 = c * 2 ^ w := by rw [hmul]; omega
              rw [h1, h2]
              have hih := ih (a / 2) c (by omega)
              rw [Nat.shiftLeft_eq] at hih; rw [hih, Nat.testBit_or]
        have := hAddOr 16 sl lo (by omega)
        rw [Nat.shiftLeft_eq] at this
        rw [Nat.or_comm, ← this]; omega
      -- Call `check_one_lane`
      let nCore := (word32At curBvp 3).toNat - (2 * (sl - 1) + 2)
      let varToPi := readWords witBs witCur nVars
      let piToBvp := readWords witBs (witCur + nVars) nPi
      let laneGToBvp := readWords witBs (witCur + nVars + nPi) nLaneG
      let laneIToBvp := readWords witBs (witCur + nVars + nPi + nLaneG) nLaneI
      refine linkStepCall (fun (rl, ()) m2 => m = m2 ∧
          (rl = 1#64 →
            BvpPiMapOk curBvp nPi nVars nCore varToPi piToBvp ∧
            LaneSideOk curBvp (Aig.mk nPi (readAndPairs goldBs offLaneG nLaneG))
              (readWords goldBs offLaneOutsG nCut) nPi nVars nCore lo sl 0
              piToBvp laneGToBvp ∧
            LaneSideOk curBvp (Aig.mk nPi (readAndPairs implBs offLaneI nLaneI))
              (readWords implBs offLaneOutsI nCut) nPi nVars nCore lo sl 1
              piToBvp laneIToBvp))
        (hOne _ m _ X ?_) ?_
      · dsimp only [vals, Arg.val, checkOneLaneSpec]
        exact ⟨curBvp, goldBs, implBs, witBs, Rcur, Rg, Ri, Rw, lo, sl,
          hIPi, hICut, hSl1, hSlM, hLoHi, hSlPk, hCurVal, hG24, hI24,
          hPiM, hCutM, hOutG, hTgtG, hLaneG, hOutI, hTgtI, hLaneI,
          by omega, hGL, hG64, hIL, hI64, by rw [hWcN]; omega, hW64,
          hmCur, hmG, hmI, hmW, fun rc hrc => ⟨rfl, by rw [hWcN] at hrc; exact hrc⟩⟩
      · rintro ⟨rl, ⟨⟩⟩ m2 ⟨rfl, hRl⟩; t_wp_unfold
        refine ⟨fun hRl1 => ?_, fun _ => hQ 0#64 (fun h => by cases h)⟩
        obtain ⟨hPiOk, hLG, hLI⟩ := hRl hRl1
        have hMNext : BitVec.ofNat 64 idx + 1 = BitVec.ofNat 64 (idx + 1) := by
          apply BitVec.eq_of_toNat_eq
          rw [link_bv64_add_toNat (by bv64_nat; rw [hiN]; omega), hiN,
              link_bv64_ofNat_toNat_lt (by omega)]; rfl
        have hBpNextEq : BitVec.ofNat 64 bvpPos + 4 + BitVec.ofNat 64 bvpSLen =
            BitVec.ofNat 64 (bvpPos + 4 + bvpSLen) := by
          apply BitVec.eq_of_toNat_eq
          rw [hBpNext, link_bv64_ofNat_toNat_lt (by omega)]
        have hWcNextEq : BitVec.ofNat 64 witCur + (BitVec.ofNat 64 nVars +
            (BitVec.ofNat 64 nPi + BitVec.ofNat 64 nLaneG + BitVec.ofNat 64 nLaneI)) =
            BitVec.ofNat 64 (witCur + (nVars + baseRec)) := by
          apply BitVec.eq_of_toNat_eq
          rw [hWitNext, link_bv64_ofNat_toNat_lt (by omega)]
        have hUnpNext := unpackFramedBytesAux_snoc hUnpAcc hBp4Le hBp4 hSLenAl4 hBpNextLe rfl rfl
        refine hlt (nLanes - (idx + 1)) _ m (by omega)
          ⟨rfl, idx + 1, bvpPos + 4 + bvpSLen, witCur + (nVars + baseRec), acc ++ [curBvp],
           by omega, rfl, hMNext, hBpNextEq, hWcNextEq, hBpNextLe, by omega, hWitNextLe,
           by simp [hAccLen], hUnpNext, fun k hk => ?_⟩
        by_cases hki : k < idx
        · obtain ⟨cb, lo', sl', v2p, p2b, lg, li, hGet, hRest⟩ := hPrev k hki
          refine ⟨cb, lo', sl', v2p, p2b, lg, li, ?_, hRest⟩
          rw [List.getElem?_append_left (by omega)]; exact hGet
        · have : k = idx := by omega
          subst this
          refine ⟨curBvp, lo, sl, varToPi, piToBvp, laneGToBvp, laneIToBvp, ?_, ?_, hCurVal,
            hPiOk, hLG, hLI⟩
          · rw [List.getElem?_append_right (by omega)]; simp [hAccLen]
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
  dsimp only [Func.wp, mulCutLinkCheckDimsFn]
  refine linkStepRead hRead hmSub hSub64 (n := 2) rfl (by omega) ?_
  refine linkStepRead hRead hmSub hSub64 (n := 3) rfl (by omega) ?_
  refine linkStepRead hRead hmSub hSub64 (n := 4) rfl (by omega) ?_
  refine linkStepRead hRead hmSh hSh64 (n := 2) rfl (by omega) ?_
  refine linkStepRead hRead hmSh hSh64 (n := 4) rfl (by omega) ?_
  refine linkStepRead hRead hmG hG64 (n := 0) rfl (by omega) ?_
  refine linkStepRead hRead hmG hG64 (n := 1) rfl (by omega) ?_
  refine linkStepRead hRead hmG hG64 (n := 2) rfl (by omega) ?_
  refine linkStepRead hRead hmG hG64 (n := 3) rfl (by omega) ?_
  refine linkStepRead hRead hmG hG64 (n := 5) rfl (by omega) ?_
  refine linkStepRead hRead hmI hI64 (n := 0) rfl (by omega) ?_
  refine linkStepRead hRead hmI hI64 (n := 1) rfl (by omega) ?_
  refine linkStepRead hRead hmI hI64 (n := 2) rfl (by omega) ?_
  refine linkStepRead hRead hmI hI64 (n := 3) rfl (by omega) ?_
  refine linkStepRead hRead hmI hI64 (n := 5) rfl (by omega) ?_
  refine linkStepRead hRead hm2 h2_64 (n := 0) rfl (by omega) ?_
  refine linkStepRead hRead hm2 h2_64 (n := 1) rfl (by omega) ?_
  refine linkStepRead hRead hm2 h2_64 (n := 2) rfl (by omega) ?_
  refine linkStepRead hRead hm2 h2_64 (n := 3) rfl (by omega) ?_; link_step_wp
  dsimp only [wp, vals, Arg.val]
  refine hQ _ fun hSel => ?_
  have hDims := link_select_1_0_eq_1 hSel
  simp only [Bool.and_eq_true, beq_iff_eq, BitVec.ule, BitVec.ult, decide_eq_true_eq,
    link_bv64_eq_ofNat_u32,
    show (268435456 : BitVec 64).toNat = 268435456 from rfl] at hDims
  rcases hDims with ⟨⟨⟨⟨hD0, hD1⟩, ⟨hD2, hD3⟩⟩, ⟨⟨hD4, hD5⟩, ⟨hD6, hD7⟩⟩⟩,
    ⟨⟨⟨hD8, _⟩, ⟨_, hDb⟩⟩, ⟨⟨hDc, hDd⟩, ⟨hDe, hDf⟩⟩⟩⟩
  have hEqN : ∀ {w1 w2 : UInt32}, BitVec.ofNat 64 w1.toNat = BitVec.ofNat 64 w2.toNat →
      w1.toNat = w2.toNat := fun h => by
    have ht := congrArg BitVec.toNat h
    rw [link_bv64_eq_ofNat_u32, link_bv64_eq_ofNat_u32] at ht; exact ht
  have hNShPi : (BitVec.ofNat 64 (word32At goldBs 0).toNat +
      BitVec.ofNat 64 (word32At goldBs 1).toNat).toNat =
      (word32At goldBs 0).toNat + (word32At goldBs 1).toNat := by
    rw [link_bv64_add_toNat
          (by bv64_nat; rw [link_bv64_eq_ofNat_u32, link_bv64_eq_ofNat_u32]; omega),
        link_bv64_eq_ofNat_u32, link_bv64_eq_ofNat_u32]
  have hU0 : ((4 : BitVec 64) + (BitVec.ofNat 64 (word32At goldBs 0).toNat +
      BitVec.ofNat 64 (word32At goldBs 1).toNat)).toNat =
      4 + ((word32At goldBs 0).toNat + (word32At goldBs 1).toNat) := by
    rw [link_bv64_add_toNat (by bv64_nat; rw [hNShPi]; omega), hNShPi]; rfl
  have hU1 : ((4 : BitVec 64) + (BitVec.ofNat 64 (word32At goldBs 0).toNat +
      BitVec.ofNat 64 (word32At goldBs 1).toNat) +
      BitVec.ofNat 64 (word32At shellBs 2).toNat).toNat =
      4 + ((word32At goldBs 0).toNat + (word32At goldBs 1).toNat) +
        (word32At shellBs 2).toNat := by
    rw [link_bv64_add_toNat (by bv64_nat; rw [hU0, link_bv64_eq_ofNat_u32]; omega), hU0,
        link_bv64_eq_ofNat_u32]
  have hU2 : ((4 : BitVec 64) + (BitVec.ofNat 64 (word32At goldBs 0).toNat +
      BitVec.ofNat 64 (word32At goldBs 1).toNat) +
      BitVec.ofNat 64 (word32At shellBs 2).toNat +
      BitVec.ofNat 64 (word32At goldBs 5).toNat).toNat =
      4 + ((word32At goldBs 0).toNat + (word32At goldBs 1).toNat) +
        (word32At shellBs 2).toNat + (word32At goldBs 5).toNat := by
    rw [link_bv64_add_toNat (by bv64_nat; rw [hU1, link_bv64_eq_ofNat_u32]; omega), hU1,
        link_bv64_eq_ofNat_u32]
  have hOC : ((4 : BitVec 64) + (BitVec.ofNat 64 (word32At goldBs 0).toNat +
      BitVec.ofNat 64 (word32At goldBs 1).toNat) +
      BitVec.ofNat 64 (word32At shellBs 2).toNat +
      BitVec.ofNat 64 (word32At goldBs 5).toNat +
      BitVec.ofNat 64 (word32At implBs 5).toNat).toNat =
      4 + ((word32At goldBs 0).toNat + (word32At goldBs 1).toNat) +
        (word32At shellBs 2).toNat + (word32At goldBs 5).toNat +
        (word32At implBs 5).toNat := by
    rw [link_bv64_add_toNat (by bv64_nat; rw [hU2, link_bv64_eq_ofNat_u32]; omega), hU2,
        link_bv64_eq_ofNat_u32]
  have hOS : ((4 : BitVec 64) + (BitVec.ofNat 64 (word32At goldBs 0).toNat +
      BitVec.ofNat 64 (word32At goldBs 1).toNat) +
      BitVec.ofNat 64 (word32At shellBs 2).toNat +
      BitVec.ofNat 64 (word32At goldBs 5).toNat +
      BitVec.ofNat 64 (word32At implBs 5).toNat +
      BitVec.ofNat 64 (word32At goldBs 1).toNat).toNat =
      4 + ((word32At goldBs 0).toNat + (word32At goldBs 1).toNat) +
        (word32At shellBs 2).toNat + (word32At goldBs 5).toNat +
        (word32At implBs 5).toNat + (word32At goldBs 1).toNat := by
    rw [link_bv64_add_toNat (by bv64_nat; rw [hOC, link_bv64_eq_ofNat_u32]; omega), hOC,
        link_bv64_eq_ofNat_u32]
  have hNL32 : (word32At bs2 2).toNat < 2 ^ 32 := (word32At bs2 2).toNat_lt
  have hNL2 : ((BitVec.ofNat 64 (word32At bs2 2).toNat) <<< 1).toNat =
      2 * (word32At bs2 2).toNat := by
    rw [link_bv64_shl1_toNat (by rw [link_bv64_eq_ofNat_u32]; omega), link_bv64_eq_ofNat_u32]
  have hOR : ((4 : BitVec 64) + (BitVec.ofNat 64 (word32At goldBs 0).toNat +
      BitVec.ofNat 64 (word32At goldBs 1).toNat) +
      BitVec.ofNat 64 (word32At shellBs 2).toNat +
      BitVec.ofNat 64 (word32At goldBs 5).toNat +
      BitVec.ofNat 64 (word32At implBs 5).toNat +
      BitVec.ofNat 64 (word32At goldBs 1).toNat +
      ((BitVec.ofNat 64 (word32At bs2 2).toNat) <<< 1)).toNat =
      4 + ((word32At goldBs 0).toNat + (word32At goldBs 1).toNat) +
        (word32At shellBs 2).toNat + (word32At goldBs 5).toNat +
        (word32At implBs 5).toNat + (word32At goldBs 1).toNat +
        2 * (word32At bs2 2).toNat := by
    rw [link_bv64_add_toNat (by bv64_nat; rw [hOS, hNL2]; omega), hOS, hNL2]
  have hDc' : (word32At bs2 2).toNat ≤ mulCutLinkMaxLanes := hDc
  exact ⟨hEqN hD0, hEqN hD1, hD2, hEqN hD3, hEqN hD4, hEqN hD5, hEqN hD6, hEqN hD7,
    hEqN hD8, hDb, hDc', hEqN hDd, by rw [← hNShPi]; exact hDe, by rw [← hOR]; exact hDf⟩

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
  refine linkStepCall (fun (rt0, ()) m1 => m = m1 ∧
      (rt0 = 1#64 → readAndPairs goldBs 6 subNG.toNat = readAndPairs subBs 5 subNG.toNat))
    (hTg _ m _ X ?_) ?_
  · dsimp only [vals, Arg.val, checkTgtGatesSpec]
    exact ⟨subBs, goldBs, Rsub, Rg, hNG, by omega, hSub64, by omega, hG64, hmSub, hmG,
      fun rc hrc => ⟨rfl, hrc⟩⟩
  · rintro ⟨rt0, ⟨⟩⟩ m1 ⟨rfl, hRt0⟩
    refine linkStepCall (fun (rt1, ()) m2 => m = m2 ∧
        (rt1 = 1#64 → readAndPairs implBs 6 subNG.toNat = readAndPairs subBs 5 subNG.toNat))
      (hTg _ m _ X ?_) ?_
    · dsimp only [vals, Arg.val, checkTgtGatesSpec]
      exact ⟨subBs, implBs, Rsub, Ri, hNG, by omega, hSub64, by omega, hI64, hmSub, hmI,
        fun rc hrc => ⟨rfl, hrc⟩⟩
    · rintro ⟨rt1, ⟨⟩⟩ m2 ⟨rfl, hRt1⟩
      refine linkStepCall (fun (rt2, ()) m3 => m = m3 ∧
          (rt2 = 1#64 → ∀ o < subNO.toNat,
            word32At subBs (5 + 2 * subNG.toNat + 2 * o + 0) =
              word32At goldBs (6 + 2 * subNG.toNat + o)))
        (hTo _ m _ X ?_) ?_
      · dsimp only [vals, Arg.val, checkTgtOutsSpec]
        exact ⟨subBs, goldBs, Rsub, Rg, hNG, hNO, Nat.zero_le 1, hSubL, hSub64, hGL, hG64,
          hmSub, hmG, fun rc hrc => ⟨rfl, hrc⟩⟩
      · rintro ⟨rt2, ⟨⟩⟩ m3 ⟨rfl, hRt2⟩
        refine linkStepCall (fun (rt3, ()) m4 => m = m4 ∧
            (rt3 = 1#64 → ∀ o < subNO.toNat,
              word32At subBs (5 + 2 * subNG.toNat + 2 * o + 1) =
                word32At implBs (6 + 2 * subNG.toNat + o)))
          (hTo _ m _ X ?_) ?_
        · dsimp only [vals, Arg.val, checkTgtOutsSpec]
          exact ⟨subBs, implBs, Rsub, Ri, hNG, hNO, Nat.le_refl 1, hSubL, hSub64, hIL, hI64,
            hmSub, hmI, fun rc hrc => ⟨rfl, hrc⟩⟩
        · rintro ⟨rt3, ⟨⟩⟩ m4 ⟨rfl, hRt3⟩; link_step_wp
          dsimp only [wp, vals, Arg.val]
          refine hQ _ fun hSel => ?_
          have hOk := link_select_1_0_eq_1 hSel
          simp only [Bool.and_eq_true, beq_iff_eq] at hOk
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
  refine linkStepRead hRead hmG hG64 (n := 5) rfl (by omega) ?_; link_step_wp
  have hU0 : ((4 : BitVec 64) + nShellPi).toNat = 4 + nShellPi.toNat := by
    rw [link_bv64_add_toNat (by bv64_nat; omega)]; rfl
  have hU1 : ((4 : BitVec 64) + nShellPi + shNPi).toNat = 4 + nShellPi.toNat + shNPi.toNat := by
    rw [link_bv64_add_toNat (by bv64_nat; rw [hU0]; omega), hU0]
  have hU2 : ((4 : BitVec 64) + nShellPi + shNPi + BitVec.ofNat 64 gNSh).toNat =
      4 + nShellPi.toNat + shNPi.toNat + gNSh := by
    rw [link_bv64_add_toNat (by bv64_nat; rw [hU1, link_bv64_eq_ofNat_u32]; omega), hU1,
        link_bv64_eq_ofNat_u32]
  refine linkStepCall (fun (rs0, ()) m1 => m = m1 ∧
      (rs0 = 1#64 → ShellPiMapOk nShellPi.toNat shNPi.toNat shPiToCec cecPiToSh))
    (hShPi _ m _ X ?_) ?_
  · dsimp only [vals, Arg.val, checkShellPiMapSpec]
    exact ⟨bs2, R2, hNShM, hShPiM, by bv64_nat; omega, by rw [hU0]; omega, h2_64, hm2,
      fun rc hrc => ⟨rfl, by rw [bv64_toNat_4, hU0] at hrc; exact hrc⟩⟩
  · rintro ⟨rs0, ⟨⟩⟩ m1 ⟨rfl, hRs0⟩
    refine linkStepCall (fun (rs1, ()) m2 => m = m2 ∧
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
    · dsimp only [vals, Arg.val, checkShellGatesSpec]
      exact ⟨shellBs, goldBs, bs2, Rsh, Rg, R2, hSh20, hG24, hGPiM, hGCutM, hGOutM, hGTgtM,
        hGLaneM, hGShM, by omega, by omega, hShNGM, by omega, hSh64, by omega, hG64,
        by bv64_nat; omega, by rw [hU1]; omega, h2_64, hmSh, hmG, hm2,
        fun rc hrc => ⟨rfl, by rw [bv64_toNat_4, ← hNShG, ← hShPiEq, hU1] at hrc; exact hrc⟩⟩
    · rintro ⟨rs1, ⟨⟩⟩ m2 ⟨rfl, hRs1⟩
      refine linkStepCall (fun (rs2, ()) m3 => m = m3 ∧
          (rs2 = 1#64 → ∀ o < gNOut,
            let sl := (readWords goldBs (offShG + 2 * gNSh) gNOut).getD o 0
            let ms := mapShellToCecLit nShellPi.toNat shPiToCec shGToCec sl
            (sl >>> 1).toNat < nShellPi.toNat + 1 + gNSh ∧ ms ≠ mulCutLinkUnmapped ∧
            ms = word32At shellBs (5 + 2 * shNG + 2 * o + 0)))
        (hShO _ m _ X ?_) ?_
      · dsimp only [vals, Arg.val, checkShellOutsSpec]
        exact ⟨shellBs, goldBs, bs2, Rsh, Rg, R2, hSh20, hG24, Nat.zero_le 1,
          hGPiM, hGCutM, hGOutM, hGTgtM, hGLaneM, hGShM, by omega, hShNGM, hShL, hSh64,
          hGL, hG64, by bv64_nat; omega, by rw [hU1]; omega, h2_64, hmSh, hmG, hm2,
          fun rc hrc => ⟨rfl, by rw [bv64_toNat_4, ← hNShG, hU1] at hrc; exact hrc⟩⟩
      · rintro ⟨rs2, ⟨⟩⟩ m3 ⟨rfl, hRs2⟩
        refine linkStepCall (fun (rs3, ()) m4 => m = m4 ∧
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
        · dsimp only [vals, Arg.val, checkShellGatesSpec]
          exact ⟨shellBs, implBs, bs2, Rsh, Ri, R2, hSh20, hI24, hIPiM, hICutM, hIOutM, hITgtM,
            hILaneM, hIShM, by omega, by omega, hShNGM, by omega, hSh64, by omega, hI64,
            by bv64_nat; omega, by rw [hU2]; omega, h2_64, hmSh, hmI, hm2,
            fun rc hrc => ⟨rfl, by rw [bv64_toNat_4, ← hNShI, ← hShPiEq, hU2] at hrc; exact hrc⟩⟩
        · rintro ⟨rs3, ⟨⟩⟩ m4 ⟨rfl, hRs3⟩
          refine linkStepCall (fun (rs4, ()) m5 => m = m5 ∧
              (rs4 = 1#64 → ∀ o < gNOut,
                let sl := (readWords implBs (offShI + 2 * iNSh) iNOut).getD o 0
                let ms := mapShellToCecLit nShellPi.toNat shPiToCec shIToCec sl
                (sl >>> 1).toNat < nShellPi.toNat + 1 + iNSh ∧ ms ≠ mulCutLinkUnmapped ∧
                ms = word32At shellBs (5 + 2 * shNG + 2 * o + 1)))
            (hShO _ m _ X ?_) ?_
          · dsimp only [vals, Arg.val, checkShellOutsSpec]
            exact ⟨shellBs, implBs, bs2, Rsh, Ri, R2, hSh20, hI24, Nat.le_refl 1,
              hIPiM, hICutM, hIOutM, hITgtM, hILaneM, hIShM, by omega, hShNGM,
              by rw [← hOutEq]; exact hShL, hSh64, hIL, hI64, by bv64_nat; omega,
              by rw [hU2]; omega, h2_64, hmSh, hmI, hm2,
              fun rc hrc => ⟨rfl, by
                rw [bv64_toNat_4, bv64_toNat_1, ← hNShI, hU2] at hrc
                intro h1 o ho; exact hrc h1 o (hOutEq ▸ ho)⟩⟩
          · rintro ⟨rs4, ⟨⟩⟩ m5 ⟨rfl, hRs4⟩; link_step_wp
            dsimp only [wp, vals, Arg.val]
            refine hQ _ fun hSel => ?_
            have hOk := link_select_1_0_eq_1 hSel
            simp only [Bool.and_eq_true, beq_iff_eq] at hOk
            rcases hOk with ⟨⟨⟨hS0, hS1⟩, ⟨hS2, hS3⟩⟩, hS4⟩
            exact ⟨hRs0 hS0, hRs1 hS1, hRs2 hS2, hRs3 hS3, hRs4 hS4⟩

private theorem mul4_cec2_len (a b : Nat) :
    4 * (5 + 2 * a + 2 * b) = 20 + 8 * a + 8 * b := by omega

private theorem div4_mul4_of_mod4 {n : Nat} (h : n % 4 = 0) :
    n = 4 * (n / 4) := by omega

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

set_option maxHeartbeats 800000 in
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
  dsimp only [Func.wp, mulCutLinkCheckFn]; link_step_wp
  refine link_wp_jnz_ret0 (fun hInit => ?_) (fun _ => hQ 0#64 (fun h => by cases h))
  simp only [Bool.and_eq_true, beq_iff_eq, BitVec.ule, decide_eq_true_eq] at hInit
  rcases hInit with ⟨⟨⟨hA0, hA1⟩, ⟨hA2, hGe16_2⟩⟩, hGe16_0⟩
  have hAl0 : bs0.length % 4 = 0 := by
    have ht := congrArg BitVec.toNat hA0; rw [link_bv64_and3_toNat, hL0Eq] at ht; exact ht
  have hAl1 : bs1.length % 4 = 0 := by
    have ht := congrArg BitVec.toNat hA1; rw [link_bv64_and3_toNat, hL1Eq] at ht; exact ht
  have hAl2 : bs2.length % 4 = 0 := by
    have ht := congrArg BitVec.toNat hA2; rw [link_bv64_and3_toNat, hL2Eq] at ht; exact ht
  have h2Ge16 : 16 ≤ bs2.length := by rw [← hL2Eq]; exact hGe16_2
  have h0Ge16 : 16 ≤ bs0.length := by rw [← hL0Eq]; exact hGe16_0
  have hL064' : bs0.length ≤ 2 ^ 64 := by omega
  have hL264' : bs2.length ≤ 2 ^ 64 := by omega
  clear hA0 hA1 hA2 hGe16_2 hGe16_0
  -- Unframe 4 sub-buffers in `bs0` using atomic length variables
  refine linkStepReadVar hRead hm0 hL064' (n := 0) rfl (by omega) fun subLenV hSubV => ?_
  link_step_wp
  have hSubL32 : subLenV.toNat < 2 ^ 32 := by
    rw [hSubV, link_bv64_eq_ofNat_u32]; exact (word32At bs0 0).toNat_lt
  have hSubNat : subLenV.toNat = (word32At bs0 0).toNat := by
    rw [hSubV, link_bv64_eq_ofNat_u32]
  have hOff1Bv : ((4 : BitVec 64) + subLenV).toNat = 4 + subLenV.toNat := by
    rw [link_bv64_add_toNat (by bv64_nat; omega)]; rfl
  have hOff1p4Bv : ((4 : BitVec 64) + subLenV + 4).toNat = 4 + subLenV.toNat + 4 := by
    rw [link_bv64_add_toNat (by bv64_nat; rw [hOff1Bv]; omega), hOff1Bv]; rfl
  refine link_wp_jnz_ret0 (fun hF0 => ?_) (fun _ => hQ 0#64 (fun h => by cases h))
  simp only [Bool.and_eq_true, beq_iff_eq, BitVec.ule, decide_eq_true_eq, hL0Eq] at hF0
  have hSubAl4 : subLenV.toNat % 4 = 0 := by
    have ht := congrArg BitVec.toNat hF0.1; rw [link_bv64_and3_toNat] at ht; exact ht
  have hOff1p4Le : 4 + subLenV.toNat + 4 ≤ bs0.length := by rw [← hOff1p4Bv]; exact hF0.2
  have hW1 : (((4 : BitVec 64) + subLenV) >>> 2).toNat = (4 + subLenV.toNat) / 4 := by
    rw [link_bv64_lshr_toNat, hOff1Bv]
  clear hF0 hSubV; link_step_wp
  refine linkStepReadVar hRead hm0 hL064' hW1 (by omega) fun shellLenV hShV => ?_
  link_step_wp
  have hShL32 : shellLenV.toNat < 2 ^ 32 := by
    rw [hShV, link_bv64_eq_ofNat_u32]; exact (word32At bs0 _).toNat_lt
  have hShNat : shellLenV.toNat = (word32At bs0 ((4 + subLenV.toNat) / 4)).toNat := by
    rw [hShV, link_bv64_eq_ofNat_u32]
  have hOff2Bv : ((4 : BitVec 64) + subLenV + 4 + shellLenV).toNat =
      4 + subLenV.toNat + 4 + shellLenV.toNat := by
    rw [link_bv64_add_toNat (by bv64_nat; rw [hOff1p4Bv]; omega), hOff1p4Bv]
  have hOff2p4Bv : ((4 : BitVec 64) + subLenV + 4 + shellLenV + 4).toNat =
      4 + subLenV.toNat + 4 + shellLenV.toNat + 4 := by
    rw [link_bv64_add_toNat (by bv64_nat; rw [hOff2Bv]; omega), hOff2Bv]; rfl
  refine link_wp_jnz_ret0 (fun hF1 => ?_) (fun _ => hQ 0#64 (fun h => by cases h))
  simp only [Bool.and_eq_true, beq_iff_eq, BitVec.ule, decide_eq_true_eq, hL0Eq] at hF1
  have hShAl4 : shellLenV.toNat % 4 = 0 := by
    have ht := congrArg BitVec.toNat hF1.1; rw [link_bv64_and3_toNat] at ht; exact ht
  have hOff2p4Le : 4 + subLenV.toNat + 4 + shellLenV.toNat + 4 ≤ bs0.length := by
    rw [← hOff2p4Bv]; exact hF1.2
  have hW2 : (((4 : BitVec 64) + subLenV + 4 + shellLenV) >>> 2).toNat =
      (4 + subLenV.toNat + 4 + shellLenV.toNat) / 4 := by
    rw [link_bv64_lshr_toNat, hOff2Bv]
  clear hF1 hShV; link_step_wp
  refine linkStepReadVar hRead hm0 hL064' hW2 (by omega) fun goldLenV hGV => ?_
  link_step_wp
  have hGL32 : goldLenV.toNat < 2 ^ 32 := by
    rw [hGV, link_bv64_eq_ofNat_u32]; exact (word32At bs0 _).toNat_lt
  have hGNat : goldLenV.toNat =
      (word32At bs0 ((4 + subLenV.toNat + 4 + shellLenV.toNat) / 4)).toNat := by
    rw [hGV, link_bv64_eq_ofNat_u32]
  have hOff3Bv : ((4 : BitVec 64) + subLenV + 4 + shellLenV + 4 + goldLenV).toNat =
      4 + subLenV.toNat + 4 + shellLenV.toNat + 4 + goldLenV.toNat := by
    rw [link_bv64_add_toNat (by bv64_nat; rw [hOff2p4Bv]; omega), hOff2p4Bv]
  have hOff3p4Bv : ((4 : BitVec 64) + subLenV + 4 + shellLenV + 4 + goldLenV + 4).toNat =
      4 + subLenV.toNat + 4 + shellLenV.toNat + 4 + goldLenV.toNat + 4 := by
    rw [link_bv64_add_toNat (by bv64_nat; rw [hOff3Bv]; omega), hOff3Bv]; rfl
  refine link_wp_jnz_ret0 (fun hF2 => ?_) (fun _ => hQ 0#64 (fun h => by cases h))
  simp only [Bool.and_eq_true, beq_iff_eq, BitVec.ule, decide_eq_true_eq, hL0Eq] at hF2
  have hGAl4 : goldLenV.toNat % 4 = 0 := by
    have ht := congrArg BitVec.toNat hF2.1; rw [link_bv64_and3_toNat] at ht; exact ht
  have hOff3p4Le :
      4 + subLenV.toNat + 4 + shellLenV.toNat + 4 + goldLenV.toNat + 4 ≤ bs0.length := by
    rw [← hOff3p4Bv]; exact hF2.2
  have hW3 : (((4 : BitVec 64) + subLenV + 4 + shellLenV + 4 + goldLenV) >>> 2).toNat =
      (4 + subLenV.toNat + 4 + shellLenV.toNat + 4 + goldLenV.toNat) / 4 := by
    rw [link_bv64_lshr_toNat, hOff3Bv]
  clear hF2 hGV; link_step_wp
  refine linkStepReadVar hRead hm0 hL064' hW3 (by omega) fun implLenV hIV => ?_
  link_step_wp
  have hIL32 : implLenV.toNat < 2 ^ 32 := by
    rw [hIV, link_bv64_eq_ofNat_u32]; exact (word32At bs0 _).toNat_lt
  have hINat : implLenV.toNat =
      (word32At bs0
        ((4 + subLenV.toNat + 4 + shellLenV.toNat + 4 + goldLenV.toNat) / 4)).toNat := by
    rw [hIV, link_bv64_eq_ofNat_u32]
  have hEnd0Bv : ((4 : BitVec 64) + subLenV + 4 + shellLenV + 4 + goldLenV + 4 + implLenV).toNat =
      4 + subLenV.toNat + 4 + shellLenV.toNat + 4 + goldLenV.toNat + 4 + implLenV.toNat := by
    rw [link_bv64_add_toNat (by bv64_nat; rw [hOff3p4Bv]; omega), hOff3p4Bv]
  refine link_wp_jnz_ret0 (fun hF3 => ?_) (fun _ => hQ 0#64 (fun h => by cases h))
  simp only [Bool.and_eq_true, beq_iff_eq] at hF3
  have hIAl4 : implLenV.toNat % 4 = 0 := by
    have ht := congrArg BitVec.toNat hF3.1; rw [link_bv64_and3_toNat] at ht; exact ht
  have hEnd0Eq :
      4 + subLenV.toNat + 4 + shellLenV.toNat + 4 + goldLenV.toNat + 4 + implLenV.toNat =
      bs0.length := by
    have ht := congrArg BitVec.toNat hF3.2; rw [hEnd0Bv, hL0Eq] at ht; exact ht
  clear hF3 hIV hW1 hW2 hW3 hOff1Bv hOff2Bv hOff3Bv hEnd0Bv
  have hLens := unframe4_lengths hEnd0Eq
  have hUnp0' := unframe4_unpack hSubNat hSubAl4 hShNat hShAl4 hGNat hGAl4 hINat hIAl4 hEnd0Eq
  obtain ⟨subBs, hSubBsDef⟩ : ∃ xs, xs = (bs0.drop 4).take subLenV.toNat := ⟨_, rfl⟩
  obtain ⟨shellBs, hShBsDef⟩ : ∃ xs, xs = (bs0.drop (4 + subLenV.toNat + 4)).take shellLenV.toNat :=
    ⟨_, rfl⟩
  obtain ⟨goldBs, hGBsDef⟩ :
      ∃ xs, xs = (bs0.drop (4 + subLenV.toNat + 4 + shellLenV.toNat + 4)).take goldLenV.toNat :=
    ⟨_, rfl⟩
  obtain ⟨implBs, hIBsDef⟩ :
      ∃ xs, xs = (bs0.drop (4 + subLenV.toNat + 4 + shellLenV.toNat + 4 + goldLenV.toNat + 4)).take
        implLenV.toNat := ⟨_, rfl⟩
  have hSubLenEq : subBs.length = subLenV.toNat := hSubBsDef ▸ hLens.1
  have hShLenEq : shellBs.length = shellLenV.toNat := hShBsDef ▸ hLens.2.1
  have hGLenEq : goldBs.length = goldLenV.toNat := hGBsDef ▸ hLens.2.2.1
  have hILenEq : implBs.length = implLenV.toNat := hIBsDef ▸ hLens.2.2.2
  have hUnp0 : unpackFramedBytesAux 4 bs0 0 = some ([subBs, shellBs, goldBs, implBs], bs0.length) :=
    hSubBsDef ▸ hShBsDef ▸ hGBsDef ▸ hIBsDef ▸ hUnp0'
  obtain ⟨Rsub, hmSub⟩ := link_bytes_slice hm0 hL064' (off := 4) (len := subLenV.toNat) (by omega)
  obtain ⟨Rsh, hmSh⟩ := link_bytes_slice hm0 hL064'
    (off := 4 + subLenV.toNat + 4) (len := shellLenV.toNat) (by omega)
  obtain ⟨Rg, hmG⟩ := link_bytes_slice hm0 hL064'
    (off := 4 + subLenV.toNat + 4 + shellLenV.toNat + 4) (len := goldLenV.toNat) (by omega)
  obtain ⟨Ri, hmI⟩ := link_bytes_slice hm0 hL064'
    (off := 4 + subLenV.toNat + 4 + shellLenV.toNat + 4 + goldLenV.toNat + 4)
    (len := implLenV.toNat) (by omega)
  rw [← hSubBsDef] at hmSub; rw [← hShBsDef] at hmSh; rw [← hGBsDef] at hmG; rw [← hIBsDef] at hmI
  have hPShEq : buf0 + ((4 : BitVec 64) + subLenV + 4) =
      buf0 + BitVec.ofNat 64 (4 + subLenV.toNat + 4) := by
    congr 1; apply BitVec.eq_of_toNat_eq; rw [hOff1p4Bv, link_bv64_ofNat_toNat_lt (by omega)]
  have hPGEq : buf0 + ((4 : BitVec 64) + subLenV + 4 + shellLenV + 4) =
      buf0 + BitVec.ofNat 64 (4 + subLenV.toNat + 4 + shellLenV.toNat + 4) := by
    congr 1; apply BitVec.eq_of_toNat_eq; rw [hOff2p4Bv, link_bv64_ofNat_toNat_lt (by omega)]
  have hPIEq : buf0 + ((4 : BitVec 64) + subLenV + 4 + shellLenV + 4 + goldLenV + 4) =
      buf0 + BitVec.ofNat 64
        (4 + subLenV.toNat + 4 + shellLenV.toNat + 4 + goldLenV.toNat + 4) := by
    congr 1; apply BitVec.eq_of_toNat_eq; rw [hOff3p4Bv, link_bv64_ofNat_toNat_lt (by omega)]
  rw [← hPShEq] at hmSh; rw [← hPGEq] at hmG; rw [← hPIEq] at hmI
  have hSub64 : subBs.length ≤ 2 ^ 64 := by omega
  have hSh64 : shellBs.length ≤ 2 ^ 64 := by omega
  have hG64 : goldBs.length ≤ 2 ^ 64 := by omega
  have hI64 : implBs.length ≤ 2 ^ 64 := by omega
  clear hSubBsDef hShBsDef hGBsDef hIBsDef hLens hUnp0' hSubNat hShNat hGNat hINat
    hOff1p4Bv hOff2p4Bv hOff3p4Bv hPShEq hPGEq hPIEq hSubAl4 hShAl4 hGAl4 hIAl4
    hOff1p4Le hOff2p4Le hOff3p4Le hEnd0Eq hL0Eq hL064 hL064' hAl0 h0Ge16
  -- 1. Validate the 4 sub-buffer headers
  refine linkStepCall (fun (rc0, ()) m1 => m = m1 ∧ (rc0 = 1#64 → cec2ValidBs subBs))
    (hCec2 _ m _ X ?_) ?_
  · dsimp only [vals, Arg.val, checkCec2Spec]
    exact ⟨subBs, Rsub, hSubLenEq.symm, hSub64, hmSub, fun rc hrc => ⟨rfl, hrc⟩⟩
  · rintro ⟨rc0, ⟨⟩⟩ m1 ⟨rfl, hRc0⟩
    refine linkStepCall (fun (rc1, ()) m2 => m = m2 ∧ (rc1 = 1#64 → cec2ValidBs shellBs))
      (hCec2 _ m _ X ?_) ?_
    · dsimp only [vals, Arg.val, checkCec2Spec]
      exact ⟨shellBs, Rsh, hShLenEq.symm, hSh64, hmSh, fun rc hrc => ⟨rfl, hrc⟩⟩
    · rintro ⟨rc1, ⟨⟩⟩ m2 ⟨rfl, hRc1⟩
      refine linkStepCall (fun (rc2, ()) m3 => m = m3 ∧ (rc2 = 1#64 → CutHdrValid goldBs))
        (hCutHdr _ m _ X ?_) ?_
      · dsimp only [vals, Arg.val, checkCutHdrSpec]
        exact ⟨goldBs, Rg, hGLenEq.symm, hG64, hmG, fun rc hrc => ⟨rfl, hrc⟩⟩
      · rintro ⟨rc2, ⟨⟩⟩ m3 ⟨rfl, hRc2⟩
        refine linkStepCall (fun (rc3, ()) m4 => m = m4 ∧ (rc3 = 1#64 → CutHdrValid implBs))
          (hCutHdr _ m _ X ?_) ?_
        · dsimp only [vals, Arg.val, checkCutHdrSpec]
          exact ⟨implBs, Ri, hILenEq.symm, hI64, hmI, fun rc hrc => ⟨rfl, hrc⟩⟩
        · rintro ⟨rc3, ⟨⟩⟩ m4 ⟨rfl, hRc3⟩; link_step_wp
          refine link_wp_jnz_ret0 (fun hHdrs => ?_) (fun _ => hQ 0#64 (fun h => by cases h))
          simp only [Bool.and_eq_true, beq_iff_eq] at hHdrs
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
          have hWitWordsBv : (len2 >>> 2).toNat = bs2.length / 4 := by
            rw [link_bv64_lshr_toNat, hL2Eq]
          clear hSubLenEq hShLenEq hGLenEq hILenEq hSubL32 hShL32 hGL32 hIL32
            hK0 hK1 hK2 hK3 hRc0 hRc1 hRc2 hRc3
          -- 2. Check cross-buffer dimensions
          link_step_wp
          refine linkStepCall (fun (rd, ()) m5 => m = m5 ∧ (rd = 1#64 →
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
          · dsimp only [vals, Arg.val, checkDimsSpec]
            exact ⟨subBs, shellBs, goldBs, implBs, bs2, Rsub, Rsh, Rg, Ri, R2,
              hSub20, hSub64, hSh20, hSh64, hG24, hG64, hI24, hI64, h2Ge16, hL264',
              hShNPiM, hGPi ▸ hGPiM, hGCut ▸ hGCutM, hGSh ▸ hGShM, hISh ▸ hIShM,
              hmSub, hmSh, hmG, hmI, hm2, fun rc hrc => ⟨rfl, by
                rw [← hGPi, ← hGCut, ← hGOut, ← hGTgt, ← hGSh,
                    ← hIPi, ← hICut, ← hIOut, ← hITgt, ← hISh, hWitWordsBv] at hrc
                exact hrc⟩⟩
          · rintro ⟨rd, ⟨⟩⟩ m5 ⟨rfl, hRd⟩; link_step_wp
            refine link_wp_jnz_ret0 (fun hDOk => ?_) (fun _ => hQ 0#64 (fun h => by cases h))
            simp only [beq_iff_eq] at hDOk
            obtain ⟨hSubPiEq, hPiEq, hCutPos, hCutEq, hSubOEq, hOutEq, hSubGEq, hTgtEq,
              hShOEq, hNL1, hNLM, hWShPiEq, hNShPiM, hOffRecsLe⟩ := hRd hDOk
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
            clear hGBnds hIBnds
            -- 3. Check target gates & outs (`hMul1Link`)
            refine linkStepReadVar hRead hmSub hSub64 (n := 3) rfl (by omega) fun subNGV hV1 => ?_
            refine linkStepReadVar hRead hmSub hSub64 (n := 4) rfl (by omega) fun subNOV hV2 => ?_
            have hSubNGV : subNGV.toNat = subNG := by rw [hV1, link_bv64_eq_ofNat_u32]
            have hSubNOV : subNOV.toNat = subNO := by rw [hV2, link_bv64_eq_ofNat_u32]
            clear hV1 hV2
            refine linkStepCall (fun (rt, ()) m6 => m = m6 ∧ (rt = 1#64 →
                readAndPairs goldBs 6 subNG = readAndPairs subBs 5 subNG ∧
                readAndPairs implBs 6 subNG = readAndPairs subBs 5 subNG ∧
                (∀ o < subNO, word32At subBs (5 + 2 * subNG + 2 * o + 0) =
                  word32At goldBs (6 + 2 * subNG + o)) ∧
                (∀ o < subNO, word32At subBs (5 + 2 * subNG + 2 * o + 1) =
                  word32At implBs (6 + 2 * subNG + o))))
              (hTgt _ m _ X ?_) ?_
            · dsimp only [vals, Arg.val, checkTgtPartSpec]
              exact ⟨subBs, goldBs, implBs, Rsub, Rg, Ri,
                hSubNGV ▸ hSubNGM, hSubNOV ▸ hSubNOM,
                by rw [hSubNGV, hSubNOV]; exact hSubOLe, hSub64,
                by rw [hSubNGV, hSubNOV]; exact hGOutLe, hG64,
                by rw [hSubNGV, hSubNOV]; exact hIOutLe, hI64,
                hmSub, hmG, hmI, fun rc hrc => ⟨rfl, by rw [hSubNGV, hSubNOV] at hrc; exact hrc⟩⟩
            · rintro ⟨rt, ⟨⟩⟩ m6 ⟨rfl, hRt⟩; link_step_wp
              refine link_wp_jnz_ret0 (fun hTOk => ?_) (fun _ => hQ 0#64 (fun h => by cases h))
              simp only [beq_iff_eq] at hTOk
              obtain ⟨hTgtGEq, hTgtIEq, hOutGEq, hOutIEq⟩ := hRt hTOk
              clear hRt hTOk hSubNGV hSubNOV
              -- 4. Check shell embedding (`hMul1Shell`)
              refine linkStepReadVar hRead hmG hG64 (n := 0) rfl (by omega) fun gNPiV hG0 => ?_
              refine linkStepReadVar hRead hmG hG64 (n := 1) rfl (by omega) fun gNCutV hG1 => ?_
              refine linkStepReadVar hRead hmG hG64 (n := 5) rfl (by omega) fun gNShV hG5 => ?_
              refine linkStepReadVar hRead hmI hI64 (n := 5) rfl (by omega) fun iNShV hI5 => ?_
              refine linkStepReadVar hRead hmSh hSh64 (n := 2) rfl (by omega) fun shNPiV hS2 => ?_
              refine linkStepReadVar hRead hm2 hL264' (n := 2) rfl (by omega) fun nLanesV hW2 => ?_
              link_step_wp
              have hGN0 : gNPiV.toNat = pG.nPi := by rw [hG0, link_bv64_eq_ofNat_u32, ← hGPi]
              have hGN1 : gNCutV.toNat = pG.nCut := by rw [hG1, link_bv64_eq_ofNat_u32, ← hGCut]
              have hGN5 : gNShV.toNat = pG.shell.nodes.size := by
                rw [hG5, link_bv64_eq_ofNat_u32, ← hGSh]
              have hIN5 : iNShV.toNat = pI.shell.nodes.size := by
                rw [hI5, link_bv64_eq_ofNat_u32, ← hISh]
              have hSN2 : shNPiV.toNat = shNPi := by rw [hS2, link_bv64_eq_ofNat_u32]
              have hWN2 : nLanesV.toNat = nLanes := by rw [hW2, link_bv64_eq_ofNat_u32]
              clear hG0 hG1 hG5 hI5 hS2 hW2
              have hNShPiBv : (gNPiV + gNCutV).toNat = nShellPi := by
                rw [link_bv64_add_toNat (by rw [hGN0, hGN1]; omega), hGN0, hGN1]
              let shPiToCec := readWords bs2 4 nShellPi
              let cecPiToSh := readWords bs2 (4 + nShellPi) shNPi
              let shGToCec := readWords bs2 (4 + nShellPi + shNPi) pG.shell.nodes.size
              let shIToCec := readWords bs2 (4 + nShellPi + shNPi + pG.shell.nodes.size)
                pI.shell.nodes.size
              let offShG := 6 + 2 * pG.tgt.nodes.size + pG.nOut + 2 * pG.lanes.nodes.size +
                pG.nCut + pG.lanes.nodes.size
              let offShI := 6 + 2 * pI.tgt.nodes.size + pI.nOut + 2 * pI.lanes.nodes.size +
                pI.nCut + pI.lanes.nodes.size
              refine linkStepCall (fun (rs, ()) m7 => m = m7 ∧ (rs = 1#64 →
                  ShellPartPost shellBs goldBs implBs nShellPi shNPi shNG offShG offShI
                    pG pI shPiToCec cecPiToSh shGToCec shIToCec))
                (hSh _ m _ X ?_) ?_
              · dsimp only [vals, Arg.val, checkShellPartSpec]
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
              · rintro ⟨rs, ⟨⟩⟩ m7 ⟨rfl, hRs⟩; link_step_wp
                refine link_wp_jnz_ret0 (fun hSOk => ?_) (fun _ => hQ 0#64 (fun h => by cases h))
                simp only [beq_iff_eq] at hSOk
                have hShPart := hRs hSOk
                clear hRs hSOk
                -- 5. Check cut coverage + all `BVP1` lanes (`hMul1Lanes`)
                link_step_wp
                have hWB := link_wit_section_bnds hNShPiM hShNPiM hGShM hIShM hGCutM hOffRecsLe
                have hU0 : ((4 : BitVec 64) + (gNPiV + gNCutV)).toNat = 4 + nShellPi := by
                  rw [link_bv64_add_toNat (by bv64_nat; rw [hNShPiBv]; exact hWB.1), hNShPiBv]; rfl
                have hU1 : ((4 : BitVec 64) + (gNPiV + gNCutV) + shNPiV).toNat =
                    4 + nShellPi + shNPi := by
                  rw [link_bv64_add_toNat (by rw [hU0, hSN2]; exact hWB.2.1), hU0, hSN2]
                have hU2 : ((4 : BitVec 64) + (gNPiV + gNCutV) + shNPiV + gNShV).toNat =
                    4 + nShellPi + shNPi + pG.shell.nodes.size := by
                  rw [link_bv64_add_toNat (by rw [hU1, hGN5]; exact hWB.2.2.1), hU1, hGN5]
                have hOffCut2 : ((4 : BitVec 64) + (gNPiV + gNCutV) + shNPiV + gNShV +
                    iNShV).toNat = 4 + nShellPi + shNPi + pG.shell.nodes.size +
                    pI.shell.nodes.size := by
                  rw [link_bv64_add_toNat (by rw [hU2, hIN5]; exact hWB.2.2.2.1), hU2, hIN5]
                have hOffSl : ((4 : BitVec 64) + (gNPiV + gNCutV) + shNPiV + gNShV + iNShV +
                    gNCutV).toNat = 4 + nShellPi + shNPi + pG.shell.nodes.size +
                    pI.shell.nodes.size + pG.nCut := by
                  rw [link_bv64_add_toNat (by rw [hOffCut2, hGN1]; exact hWB.2.2.2.2.1),
                      hOffCut2, hGN1]
                let offC2N := 4 + nShellPi + shNPi + pG.shell.nodes.size + pI.shell.nodes.size
                let offSlN := offC2N + pG.nCut
                let slices := (List.range nLanes).map fun k =>
                  ((word32At bs2 (offSlN + 2 * k)).toNat,
                   (word32At bs2 (offSlN + 2 * k + 1)).toNat)
                let cutToLane := readWords bs2 offC2N pG.nCut
                refine linkStepCall (fun (rcov, ()) m8 => m = m8 ∧
                    (rcov = 1#64 →
                      (∀ k < nLanes,
                        let lo := (word32At bs2 (offSlN + 2 * k)).toNat
                        let sl := (word32At bs2 (offSlN + 2 * k + 1)).toNat
                        1 ≤ sl ∧ sl ≤ mulCutLinkMaxSliceLen ∧ lo + sl ≤ pG.nCut) ∧
                      (∀ c < pG.nCut,
                        let l := (cutToLane.getD c 0).toNat
                        ∃ sl, slices[l]? = some sl ∧ sl.1 ≤ c ∧ c < sl.1 + sl.2)))
                  (hCov _ m _ X ?_) ?_
                · dsimp only [vals, Arg.val, checkCutCoverSpec]
                  exact ⟨bs2, R2, hGN1 ▸ hGCutM, hWN2 ▸ hNL1, hWN2 ▸ hNLM,
                    by rw [hOffCut2, hGN1]; exact hWB.2.2.2.2.2.1,
                    by rw [hOffSl, hWN2]; exact hWB.2.2.2.2.2.2, hL264', hm2,
                    fun rc hrc => ⟨rfl, by rw [hOffCut2, hOffSl, hGN1, hWN2] at hrc; exact hrc⟩⟩
                · rintro ⟨rcov, ⟨⟩⟩ m8 ⟨rfl, hRcov⟩; link_step_wp
                  refine link_wp_jnz_ret0 (fun hCovOk => ?_)
                    (fun _ => hQ 0#64 (fun h => by cases h))
                  simp only [beq_iff_eq] at hCovOk
                  obtain ⟨hSlBnd, hCutCov⟩ := hRcov hCovOk
                  refine linkStepCall (fun (rall, ()) m9 => m = m9 ∧
                      (rall = 1#64 → AllLanesPost bs1 nLanes slices pG pI))
                    (hAll _ m _ X ?_) ?_
                  · dsimp only [vals, Arg.val, checkAllLanesSpec]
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
                  · rintro ⟨rall, ⟨⟩⟩ m9 ⟨rfl, hRall⟩
                    dsimp only [wp, vals, Arg.val]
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

end LeanQbe.T.Examples.Cec.MulCutNative

end
