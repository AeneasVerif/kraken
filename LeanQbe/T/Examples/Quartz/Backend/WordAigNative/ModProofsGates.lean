/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Backend.WordAigNative.ModProofsOps
import LeanQbe.T.Logic.BytesUnaligned
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.HeadCore
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Rules
import LeanQbe.T.WPGenLemmas
import LeanQbe.T.FlatLemmas
import LeanQbe.T.OpsLemmas

/-!
# Modular Gate-Emitting Op WP Proofs (`Quartz.Backend.WordAigNative.ModProofsGates`)

Proves the separation-logic WP specifications for `mw_check_gate_lo` (`and`, `or`, `xor`, `add`,
`sub`, `mul`) and `mw_check_gate_hi` (`shl`, `lshr`, `ashr`, `eq`, `ult`, `slt`, `ite`), directly
reusing `WordAigNative.ProofsCore`'s already-proved `wa_check_*` specs on `CEC2` buffers!
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Backend.WordAigNative

open Std.ExtHashMap
open LeanQbe.T LeanQbe.T.ProofUtil LeanQbe.T.Native
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Cec.Ref
open LeanQbe.T.Examples.Cec.ShardCoverNative

public section

/-! ## 1. Shared Gate-Op Spec & Bridge Helpers (`addsub`, `mul`, `shift`, `eq`, `cmp`) -/

@[expose] def mwCheckGateSpec (tagLo tagHi : Nat) : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (pkg, cec, wit, opOffV, slotBaseV, sV, ()) m Q _ =>
    ∃ (pkgBs cecBs witBs : List UInt8) (fnIdx fr slotBase s opOff : Nat) (R : Mem 64 → Prop),
      CecBufWf cecBs ∧
      MwwBufWf pkgBs cecBs witBs ∧
      let nFns := (rdU32At witBs 4).toNat
      let nFrames := (rdU32At witBs 8).toNat
      let nSl := (rdU32At witBs 12).toNat
      let nSL := (rdU32At witBs 16).toNat
      slotBase + 1 + s < nSl ∧
      tagLo ≤ (rdU32At pkgBs opOff).toNat ∧ (rdU32At pkgBs opOff).toNat ≤ tagHi ∧
      opOff + w2agOpBytes (rdU32At pkgBs opOff).toNat (rdU32At pkgBs (opOff + 4)).toNat ≤
        pkgBs.length ∧
      mwwSlotLitOff witBs nFns nFrames (slotBase + 1 + s) +
        mwwSlotWidth witBs nFns nFrames (slotBase + 1 + s) ≤ nSL ∧
      mwwSlotWidth witBs nFns nFrames (slotBase + 1 + s) ≤ waMaxWidth ∧
      (∀ u < 1 + s,
        mwwSlotLitOff witBs nFns nFrames (slotBase + u) +
          mwwSlotWidth witBs nFns nFrames (slotBase + u) ≤ nSL) ∧
      opOffV = BitVec.ofNat 64 opOff ∧
      slotBaseV = BitVec.ofNat 64 slotBase ∧
      sV = BitVec.ofNat 64 s ∧
      (Eq (pkgBs.At pkg) ⋆ Eq (cecBs.At cec) ⋆ Eq (witBs.At wit) ⋆ R) m ∧
      (∀ rc : BitVec 64,
        (rc = 0#64 ∨ (rc = 1#64 ∧ ModOpPost pkgBs cecBs witBs fnIdx fr slotBase s opOff)) →
        Q (rc, ()) m)

/-- Lift raw `wa_check_mul` postcondition on `CEC2` into `ModOpPost` (`tag = 7`). -/
private theorem mwMul_to_modOpPost {pkgBs cecBs witBs : List UInt8}
    {fnIdx fr slotBase s opOff : Nat}
    (hMag : rdU32At cecBs 0 = cec2Magic)
    (ht7 : (rdU32At pkgBs opOff).toNat = 7)
    (hp0Pos : 0 < (rdU32At pkgBs (opOff + 4)).toNat) :
    let nFns := (rdU32At witBs 4).toNat
    let nFr := (rdU32At witBs 8).toNat
    let nSl := (rdU32At witBs 12).toNat
    let nSL := (rdU32At witBs 16).toNat
    let nAux := (rdU32At witBs 20).toNat
    let slBase := mwwSlotLitsOff nFns nFr nSl
    let auxBase := mwwAuxOff nFns nFr nSl nSL
    let p0 := (rdU32At pkgBs (opOff + 4)).toNat
    let p1 := (rdU32At pkgBs (opOff + 8)).toNat
    let p2 := (rdU32At pkgBs (opOff + 12)).toNat
    let gSlot := slotBase + 1 + s
    let outOff := mwwSlotLitOff witBs nFns nFr gSlot
    let outW := mwwSlotWidth witBs nFns nFr gSlot
    let ax0 := mwwSlotAux witBs nFns nFr gSlot
    let aOff := mwwSlotLitOff witBs nFns nFr (slotBase + p1)
    let bOff := mwwSlotLitOff witBs nFns nFr (slotBase + p2)
    outOff + outW ≤ nSL → outW ≤ waMaxWidth → outW = p0 →
    p1 < 1 + s → p2 < 1 + s →
    mwwSlotWidth witBs nFns nFr (slotBase + p1) = p0 →
    mwwSlotWidth witBs nFns nFr (slotBase + p2) = p0 →
    ax0 + 3 * p0 + 12 * p0 * (p0 - 1) ≤ nAux →
    (0 < p0 →
      let accAt (k j : Nat) :=
        if k = 0 then rdU32At witBs (auxBase + 4 * ax0 + 4 * j)
        else rdU32At witBs (auxBase + 4 * ax0 + 12 * p0 + 48 * p0 * (k - 1) + 12 * p0 + 4 * j)
      let termAt (k j : Nat) :=
        rdU32At witBs (auxBase + 4 * ax0 + 12 * p0 + 48 * p0 * (k - 1) + 4 * j)
      (∀ j < p0, CheckIteRaw cecBs (accAt 0 j) (rdU32At witBs (slBase + 4 * bOff))
        (rdU32At witBs (slBase + 4 * aOff + 4 * j)) 0
        (rdU32At witBs (auxBase + 4 * ax0 + 4 * p0 + 8 * j))
        (rdU32At witBs (auxBase + 4 * ax0 + 4 * p0 + 8 * j + 4))) ∧
      (∀ k, 1 ≤ k → k < p0 →
        let base := auxBase + 4 * ax0 + 12 * p0 + 48 * p0 * (k - 1)
        (∀ j < p0, CheckIteRaw cecBs (termAt k j) (rdU32At witBs (slBase + 4 * bOff + 4 * k))
          (if k ≤ j then rdU32At witBs (slBase + 4 * aOff + 4 * (j - k)) else 0) 0
          (rdU32At witBs (base + 4 * p0 + 8 * j))
          (rdU32At witBs (base + 4 * p0 + 8 * j + 4))) ∧
        (∀ j < p0,
          let faOff := base + 16 * p0 + 32 * j
          let cin := if j = 0 then 0 else rdU32At witBs (base + 16 * p0 + 32 * (j - 1) + 28)
          CheckFaRaw cecBs (accAt k j) (rdU32At witBs (faOff + 28))
            (accAt (k - 1) j) (termAt k j) cin
            (rdU32At witBs faOff) (rdU32At witBs (faOff + 4))
            (rdU32At witBs (faOff + 8)) (rdU32At witBs (faOff + 12))
            (rdU32At witBs (faOff + 16)) (rdU32At witBs (faOff + 20))
            (rdU32At witBs (faOff + 24)))) ∧
      (∀ j < p0, rdU32At witBs (slBase + 4 * outOff + 4 * j) = accAt (p0 - 1) j)) →
    ModOpPost pkgBs cecBs witBs fnIdx fr slotBase s opOff := by
  intro nFns nFr nSl nSL nAux slBase auxBase p0 p1 p2 gSlot outOff outW ax0 aOff bOff
    houtFit houtBd hwEq haLt hbLt haW hbW haxFit hmul g hA hSz hNd
  dsimp only [ModOpWitOk]; rw [ht7]
  refine ⟨houtFit, houtBd, hwEq, haLt, hbLt, haW, hbW, fun _ => ⟨haxFit, ?_⟩⟩
  obtain ⟨hst0, hstg, hcp⟩ := hmul hp0Pos
  have h48 (k : Nat) : 48 * p0 * k = 4 * (12 * p0 * k) := by
    rw [show 48 * p0 = 4 * (12 * p0) by omega, Nat.mul_assoc]
  have hAcc (k j : Nat) :
      (if k = 0 then rdU32At witBs (auxBase + 4 * ax0 + 4 * j)
       else rdU32At witBs (auxBase + 4 * ax0 + 12 * p0 +
         48 * p0 * (k - 1) + 12 * p0 + 4 * j)) =
      (if k = 0 then rdU32At witBs (auxBase + 4 * (ax0 + j))
       else rdU32At witBs (auxBase + 4 * (ax0 + (3 * p0 +
         12 * p0 * (k - 1) + 3 * p0 + j)))) := by
    cases k <;> simp [h48] <;> exact rdU32At_congr (by omega)
  have hTm (k j : Nat) :
      rdU32At witBs (auxBase + 4 * ax0 + 12 * p0 + 48 * p0 * (k - 1) + 4 * j) =
      rdU32At witBs (auxBase + 4 * (ax0 + (3 * p0 + 12 * p0 * (k - 1) + j))) :=
    rdU32At_congr (by rw [h48]; omega)
  refine ⟨fun j hj => ?_, fun k hk1 hk2 => ⟨fun j hj => ?_, fun j hj => ?_⟩, fun j hj => ?_⟩
  · have hi := checkIteRaw_to_cec_aig hMag hA hSz hNd (hst0 j hj)
    have hA0 : rdU32At witBs (auxBase + 4 * ax0 + 4 * j) =
        rdU32At witBs (auxBase + 4 * (ax0 + j)) := rdU32At_congr (by omega)
    have hB0 : rdU32At witBs (slBase + 4 * bOff) =
        rdU32At witBs (slBase + 4 * (bOff + 0)) := rdU32At_congr (by omega)
    have hAj : rdU32At witBs (slBase + 4 * aOff + 4 * j) =
        rdU32At witBs (slBase + 4 * (aOff + j)) := rdU32At_congr (by omega)
    have hX0 : rdU32At witBs (auxBase + 4 * ax0 + 4 * p0 + 8 * j) =
        rdU32At witBs (auxBase + 4 * (ax0 + (p0 + 2 * j))) := rdU32At_congr (by omega)
    have hX1 : rdU32At witBs (auxBase + 4 * ax0 + 4 * p0 + 8 * j + 4) =
        rdU32At witBs (auxBase + 4 * (ax0 + (p0 + 2 * j + 1))) := rdU32At_congr (by omega)
    simpa only [mwwAuxLit, mwwSlotLit, ↓reduceIte, hA0, hB0, hAj, hX0, hX1] using hi
  · have hi := checkIteRaw_to_cec_aig hMag hA hSz hNd ((hstg k hk1 hk2).1 j hj)
    have hBk : rdU32At witBs (slBase + 4 * bOff + 4 * k) =
        rdU32At witBs (slBase + 4 * (bOff + k)) := rdU32At_congr (by omega)
    have hCond :
        (if k ≤ j then rdU32At witBs (slBase + 4 * aOff + 4 * (j - k)) else 0) =
        (if k ≤ j then rdU32At witBs (slBase + 4 * (aOff + (j - k))) else 0) := by
      by_cases hkj : k ≤ j
      · simp only [hkj, ↓reduceIte]; exact rdU32At_congr (by omega)
      · simp only [hkj, ↓reduceIte]
    have hX0 :
        rdU32At witBs (auxBase + 4 * ax0 + 12 * p0 + 48 * p0 * (k - 1) + 4 * p0 + 8 * j) =
        rdU32At witBs (auxBase + 4 * (ax0 + (3 * p0 + 12 * p0 * (k - 1) + p0 + 2 * j))) :=
      rdU32At_congr (by rw [h48]; omega)
    have hX1 :
        rdU32At witBs (auxBase + 4 * ax0 + 12 * p0 + 48 * p0 * (k - 1) + 4 * p0 + 8 * j + 4) =
        rdU32At witBs (auxBase + 4 * (ax0 + (3 * p0 + 12 * p0 * (k - 1) + p0 + 2 * j + 1))) :=
      rdU32At_congr (by rw [h48]; omega)
    simpa only [mwwAuxLit, mwwSlotLit, hTm, hBk, hCond, hX0, hX1] using hi
  · have hf := checkFaRaw_to_cec_aig hMag hA hSz hNd ((hstg k hk1 hk2).2 j hj)
    have hPrevAcc : (if k - 1 = 0 then rdU32At witBs (auxBase + 4 * ax0 + 4 * j)
        else rdU32At witBs (auxBase + 4 * ax0 + 12 * p0 +
          48 * p0 * (k - 1 - 1) + 12 * p0 + 4 * j)) =
        (if k = 1 then rdU32At witBs (auxBase + 4 * (ax0 + j))
        else rdU32At witBs (auxBase + 4 * (ax0 + (3 * p0 +
          12 * p0 * (k - 2) + 3 * p0 + j)))) := by
      by_cases hk1' : k = 1
      · subst hk1'; simp only [Nat.sub_self, ↓reduceIte]; exact rdU32At_congr (by omega)
      · have hne : k - 1 ≠ 0 := by omega
        have hsub : k - 1 - 1 = k - 2 := by omega
        simp only [hk1', hne, hsub, ↓reduceIte]; exact rdU32At_congr (by rw [h48]; omega)
    have hCurAcc : (if k = 0 then rdU32At witBs (auxBase + 4 * ax0 + 4 * j)
        else rdU32At witBs (auxBase + 4 * ax0 + 12 * p0 +
          48 * p0 * (k - 1) + 12 * p0 + 4 * j)) =
        rdU32At witBs (auxBase + 4 * (ax0 + (3 * p0 + 12 * p0 * (k - 1) + 3 * p0 + j))) := by
      have hk0 : k ≠ 0 := by omega
      simp only [hk0, ↓reduceIte]; exact rdU32At_congr (by rw [h48]; omega)
    have hCin : (if j = 0 then (0 : UInt32)
        else rdU32At witBs (auxBase + 4 * ax0 + 12 * p0 +
          48 * p0 * (k - 1) + 16 * p0 + 32 * (j - 1) + 28)) =
      (if j = 0 then 0
        else rdU32At witBs (auxBase + 4 * (ax0 + (3 * p0 +
          12 * p0 * (k - 1) + 4 * p0 + 8 * (j - 1) + 7)))) := by
      cases j <;> simp [h48]; exact rdU32At_congr (by omega)
    have hF (d : Nat) :
        rdU32At witBs (auxBase + 4 * ax0 + 12 * p0 + 48 * p0 * (k - 1) +
          16 * p0 + 32 * j + 4 * d) =
        rdU32At witBs (auxBase + 4 * (ax0 + (3 * p0 + 12 * p0 * (k - 1) +
          4 * p0 + 8 * j + d))) := rdU32At_congr (by rw [h48]; omega)
    have h0 := by simpa only [Nat.mul_zero, Nat.add_zero] using hF 0
    simpa only [mwwAuxLit, hCurAcc, hPrevAcc, hTm, hCin, h0, hF 1, hF 2, hF 3, hF 4, hF 5,
      hF 6, hF 7] using hf
  · have hSlO : rdU32At witBs (slBase + 4 * outOff + 4 * j) =
        mwwSlotLit witBs nFns nFr nSl (slotBase + (1 + s)) j := by
      change rdU32At witBs (slBase + 4 * outOff + 4 * j) =
        rdU32At witBs (slBase + 4 * (mwwSlotLitOff witBs nFns nFr (slotBase + (1 + s)) + j))
      rw [show slotBase + (1 + s) = gSlot by omega]; exact rdU32At_congr (by omega)
    have hFinAcc : (if p0 - 1 = 0 then rdU32At witBs (auxBase + 4 * ax0 + 4 * j)
        else rdU32At witBs (auxBase + 4 * ax0 + 12 * p0 +
          48 * p0 * (p0 - 1 - 1) + 12 * p0 + 4 * j)) =
        if p0 = 1 then rdU32At witBs (auxBase + 4 * (ax0 + j))
        else rdU32At witBs (auxBase + 4 * (ax0 + (3 * p0 +
          12 * p0 * (p0 - 2) + 3 * p0 + j))) := by
      by_cases hw1 : p0 = 1
      · simp only [hw1, Nat.sub_self, ↓reduceIte]; exact rdU32At_congr (by omega)
      · have hne : p0 - 1 ≠ 0 := by omega
        have hsub : p0 - 1 - 1 = p0 - 2 := by omega
        simp only [hw1, hne, hsub, ↓reduceIte]; exact rdU32At_congr (by rw [h48]; omega)
    simpa only [mwwAuxLit, hSlO, hFinAcc] using hcp j hj

local fc_recipe! split_ret0 := "
  c0_hsplit_nobound
  rotate_left
  · c0_hfast_nogrp_nobound; exact hRet0"

/-- Lift raw `wa_check_addsub` postcondition on `CEC2` into `ModOpPost` (`tag ∈ {5, 6}`). -/
private theorem mwAddSub_to_modOpPost {pkgBs cecBs witBs : List UInt8}
    {fnIdx fr slotBase s opOff : Nat}
    (hMag : rdU32At cecBs 0 = cec2Magic)
    (h56 : (rdU32At pkgBs opOff).toNat = 5 ∨ (rdU32At pkgBs opOff).toNat = 6) :
    let nFns := (rdU32At witBs 4).toNat; let nFr := (rdU32At witBs 8).toNat
    let nSl := (rdU32At witBs 12).toNat; let nSL := (rdU32At witBs 16).toNat
    let nAux := (rdU32At witBs 20).toNat
    let slBase := mwwSlotLitsOff nFns nFr nSl; let auxBase := mwwAuxOff nFns nFr nSl nSL
    let p0 := (rdU32At pkgBs (opOff + 4)).toNat; let p1 := (rdU32At pkgBs (opOff + 8)).toNat
    let p2 := (rdU32At pkgBs (opOff + 12)).toNat; let gSlot := slotBase + 1 + s
    let outOff := mwwSlotLitOff witBs nFns nFr gSlot; let outW := mwwSlotWidth witBs nFns nFr gSlot
    let ax0 := mwwSlotAux witBs nFns nFr gSlot
    let aOff := mwwSlotLitOff witBs nFns nFr (slotBase + p1)
    let bOff := mwwSlotLitOff witBs nFns nFr (slotBase + p2)
    let isSub : Bool := (rdU32At pkgBs opOff).toNat == 6
    outOff + outW ≤ nSL → outW ≤ waMaxWidth → outW = p0 →
    p1 < 1 + s → p2 < 1 + s →
    mwwSlotWidth witBs nFns nFr (slotBase + p1) = p0 →
    mwwSlotWidth witBs nFns nFr (slotBase + p2) = p0 →
    ax0 + 8 * p0 ≤ nAux →
    (∀ j < p0,
      let cin := if j = 0 then (if isSub then 1 else 0)
                 else rdU32At witBs (auxBase + 4 * ax0 + 32 * (j - 1) + 28)
      let bLit := if isSub then rdU32At witBs (slBase + 4 * bOff + 4 * j) ^^^ 1
                  else rdU32At witBs (slBase + 4 * bOff + 4 * j)
      let faOff := auxBase + 4 * ax0 + 32 * j
      CheckFaRaw cecBs (rdU32At witBs (slBase + 4 * outOff + 4 * j)) (rdU32At witBs (faOff + 28))
        (rdU32At witBs (slBase + 4 * aOff + 4 * j)) bLit cin
        (rdU32At witBs faOff) (rdU32At witBs (faOff + 4))
        (rdU32At witBs (faOff + 8)) (rdU32At witBs (faOff + 12))
        (rdU32At witBs (faOff + 16)) (rdU32At witBs (faOff + 20))
        (rdU32At witBs (faOff + 24))) →
    ModOpPost pkgBs cecBs witBs fnIdx fr slotBase s opOff := by
  intro nFns nFr nSl nSL nAux slBase auxBase p0 p1 p2 gSlot outOff outW ax0 aOff bOff isSub
    houtFit houtBd hwEq haLt hbLt haW hbW haxFit hfa g hA hSz hNd
  have hGSlotEq : slotBase + (1 + s) = gSlot := by omega
  have hBody :
      outOff + outW ≤ nSL ∧ outW ≤ waMaxWidth ∧ outW = p0 ∧
      p1 < 1 + s ∧ p2 < 1 + s ∧ mwwSlotWidth witBs nFns nFr (slotBase + p1) = p0 ∧
      mwwSlotWidth witBs nFns nFr (slotBase + p2) = p0 ∧ ax0 + 8 * p0 ≤ nAux ∧
      ∀ j < p0,
        let cin := if j = 0 then (if isSub then 1 else 0)
          else mwwAuxLit witBs nFns nFr nSl nSL (ax0 + (8 * (j - 1) + 7))
        let bj :=
          if isSub then mwwSlotLit witBs nFns nFr nSl (slotBase + p2) j ^^^ 1
          else mwwSlotLit witBs nFns nFr nSl (slotBase + p2) j
        CheckFaLit g (mwwSlotLit witBs nFns nFr nSl (slotBase + (1 + s)) j)
          (mwwAuxLit witBs nFns nFr nSl nSL (ax0 + (8 * j + 7)))
          (mwwSlotLit witBs nFns nFr nSl (slotBase + p1) j) bj cin
          (mwwAuxLit witBs nFns nFr nSl nSL (ax0 + 8 * j))
          (mwwAuxLit witBs nFns nFr nSl nSL (ax0 + (8 * j + 1)))
          (mwwAuxLit witBs nFns nFr nSl nSL (ax0 + (8 * j + 2)))
          (mwwAuxLit witBs nFns nFr nSl nSL (ax0 + (8 * j + 3)))
          (mwwAuxLit witBs nFns nFr nSl nSL (ax0 + (8 * j + 4)))
          (mwwAuxLit witBs nFns nFr nSl nSL (ax0 + (8 * j + 5)))
          (mwwAuxLit witBs nFns nFr nSl nSL (ax0 + (8 * j + 6))) := by
    refine ⟨houtFit, houtBd, hwEq, haLt, hbLt, haW, hbW, haxFit, fun j hj => ?_⟩
    have hf := checkFaRaw_to_cec_aig hMag hA hSz hNd (hfa j hj)
    have hSlO : rdU32At witBs (slBase + 4 * outOff + 4 * j) =
        mwwSlotLit witBs nFns nFr nSl (slotBase + (1 + s)) j := by
      rw [hGSlotEq, mwwSlotLit_eq]
    have hSlA : rdU32At witBs (slBase + 4 * aOff + 4 * j) =
        mwwSlotLit witBs nFns nFr nSl (slotBase + p1) j := (mwwSlotLit_eq ..).symm
    have hSlB : rdU32At witBs (slBase + 4 * bOff + 4 * j) =
        mwwSlotLit witBs nFns nFr nSl (slotBase + p2) j := (mwwSlotLit_eq ..).symm
    have hCin : (if j = 0 then (if isSub then (1 : UInt32) else 0)
        else rdU32At witBs (auxBase + 4 * ax0 + 32 * (j - 1) + 28)) =
        (if j = 0 then (if isSub then 1 else 0)
        else mwwAuxLit witBs nFns nFr nSl nSL (ax0 + (8 * (j - 1) + 7))) := by
      cases j <;> simp [mwwAuxLit]; exact rdU32At_congr (by omega)
    have hF (d : Nat) : rdU32At witBs (auxBase + 4 * ax0 + 32 * j + 4 * d) =
        mwwAuxLit witBs nFns nFr nSl nSL (ax0 + (8 * j + d)) := rdU32At_congr (by omega)
    have h0 := by simpa only [Nat.mul_zero, Nat.add_zero] using hF 0
    simpa only [hSlO, hSlA, hSlB, hCin, h0, hF 1, hF 2, hF 3, hF 4, hF 5, hF 6, hF 7] using hf
  rcases h56 with h | h <;>
    (dsimp only [ModOpWitOk]; rw [h]; simp only [isSub, h] at hBody; exact hBody)

/-- Lift raw `wa_check_shift` postcondition on `CEC2` into `ModOpPost` (`tag ∈ {8, 9, 10}`). -/
private theorem mwShift_to_modOpPost {pkgBs cecBs witBs : List UInt8}
    {fnIdx fr slotBase s opOff : Nat}
    (hMag : rdU32At cecBs 0 = cec2Magic)
    (h8910 : (rdU32At pkgBs opOff).toNat = 8 ∨ (rdU32At pkgBs opOff).toNat = 9 ∨
      (rdU32At pkgBs opOff).toNat = 10) :
    let nFns := (rdU32At witBs 4).toNat; let nFr := (rdU32At witBs 8).toNat
    let nSl := (rdU32At witBs 12).toNat; let nSL := (rdU32At witBs 16).toNat
    let nAux := (rdU32At witBs 20).toNat
    let slBase := mwwSlotLitsOff nFns nFr nSl; let auxBase := mwwAuxOff nFns nFr nSl nSL
    let p0 := (rdU32At pkgBs (opOff + 4)).toNat; let p1 := (rdU32At pkgBs (opOff + 8)).toNat
    let p2 := (rdU32At pkgBs (opOff + 12)).toNat; let p3 := (rdU32At pkgBs (opOff + 16)).toNat
    let gSlot := slotBase + 1 + s; let outOff := mwwSlotLitOff witBs nFns nFr gSlot
    let outW := mwwSlotWidth witBs nFns nFr gSlot; let ax0 := mwwSlotAux witBs nFns nFr gSlot
    let aOff := mwwSlotLitOff witBs nFns nFr (slotBase + p2)
    let sOff := mwwSlotLitOff witBs nFns nFr (slotBase + p3)
    let kind := (rdU32At pkgBs opOff).toNat - 8
    outOff + outW ≤ nSL → outW ≤ waMaxWidth → outW = p0 →
    p0 < 2 ^ 24 → p1 < 2 ^ 24 → p2 < 1 + s → p3 < 1 + s →
    mwwSlotWidth witBs nFns nFr (slotBase + p2) = p0 →
    mwwSlotWidth witBs nFns nFr (slotBase + p3) = p1 →
    ax0 + 3 * p1 * p0 ≤ nAux →
    (let stageAt (p j : Nat) :=
      if p = 0 then rdU32At witBs (slBase + 4 * aOff + 4 * j)
      else rdU32At witBs (auxBase + 4 * ax0 + 12 * p0 * (p - 1) + 4 * j)
     (∀ p < p1, ∀ j < p0,
      let step := if p < 24 then 2 ^ p else p0
      let base := auxBase + 4 * ax0 + 12 * p0 * p
      CheckIteRaw cecBs (stageAt (p + 1) j) (rdU32At witBs (slBase + 4 * sOff + 4 * p))
        (shiftBitLit kind p0 step (stageAt p) j) (stageAt p j)
        (rdU32At witBs (base + 4 * p0 + 8 * j))
        (rdU32At witBs (base + 4 * p0 + 8 * j + 4))) ∧
     (∀ j < p0, rdU32At witBs (slBase + 4 * outOff + 4 * j) = stageAt p1 j)) →
    ModOpPost pkgBs cecBs witBs fnIdx fr slotBase s opOff := by
  intro nFns nFr nSl nSL nAux slBase auxBase p0 p1 p2 p3 gSlot outOff outW ax0 aOff sOff kind
    houtFit houtBd hwEq hp024 hp124 haLt hsLt haW hsW haxFit hsh g hA hSz hNd
  have hGSlotEq : slotBase + (1 + s) = gSlot := by omega
  have h12p (q : Nat) : 12 * p0 * q = 4 * (3 * p0 * q) := by
    rw [show 12 * p0 = 4 * (3 * p0) by omega, Nat.mul_assoc]
  have hBody :
      outOff + outW ≤ nSL ∧ outW ≤ waMaxWidth ∧ outW = p0 ∧
      p0 < 2 ^ 24 ∧ p1 < 2 ^ 24 ∧ p2 < 1 + s ∧ p3 < 1 + s ∧
      mwwSlotWidth witBs nFns nFr (slotBase + p2) = p0 ∧
      mwwSlotWidth witBs nFns nFr (slotBase + p3) = p1 ∧ ax0 + 3 * p1 * p0 ≤ nAux ∧
      (∀ p < p1, ∀ j < p0,
        let prevLit (idx : Nat) :=
          if p = 0 then mwwSlotLit witBs nFns nFr nSl (slotBase + p2) idx
          else mwwAuxLit witBs nFns nFr nSl nSL (ax0 + (3 * p0 * (p - 1) + idx))
        CheckIteLit g (mwwAuxLit witBs nFns nFr nSl nSL (ax0 + (3 * p0 * p + j)))
          (mwwSlotLit witBs nFns nFr nSl (slotBase + p3) p)
          (shiftBitLit kind p0 (if p < 24 then 2 ^ p else p0) prevLit j)
          (prevLit j)
          (mwwAuxLit witBs nFns nFr nSl nSL (ax0 + (3 * p0 * p + p0 + 2 * j)))
          (mwwAuxLit witBs nFns nFr nSl nSL (ax0 + (3 * p0 * p + p0 + 2 * j + 1)))) ∧
      (∀ j < p0, mwwSlotLit witBs nFns nFr nSl (slotBase + (1 + s)) j =
        if p1 = 0 then mwwSlotLit witBs nFns nFr nSl (slotBase + p2) j
        else mwwAuxLit witBs nFns nFr nSl nSL (ax0 + (3 * p0 * (p1 - 1) + j))) := by
    refine ⟨houtFit, houtBd, hwEq, hp024, hp124, haLt, hsLt, haW, hsW, haxFit,
      fun p hp j hj => ?_, fun j hj => ?_⟩
    · have hi := checkIteRaw_to_cec_aig hMag hA hSz hNd (hsh.1 p hp j hj)
      have hPrev : (fun idx =>
          if p = 0 then rdU32At witBs (slBase + 4 * aOff + 4 * idx)
          else rdU32At witBs (auxBase + 4 * ax0 + 12 * p0 * (p - 1) + 4 * idx)) =
        (fun idx =>
          if p = 0 then mwwSlotLit witBs nFns nFr nSl (slotBase + p2) idx
          else mwwAuxLit witBs nFns nFr nSl nSL (ax0 + (3 * p0 * (p - 1) + idx))) := by
        funext idx; cases p <;> simp [mwwSlotLit, mwwAuxLit, h12p] <;>
          exact rdU32At_congr (by omega)
      have hRes : (if p + 1 = 0 then rdU32At witBs (slBase + 4 * aOff + 4 * j)
          else rdU32At witBs (auxBase + 4 * ax0 + 12 * p0 * (p + 1 - 1) + 4 * j)) =
          mwwAuxLit witBs nFns nFr nSl nSL (ax0 + (3 * p0 * p + j)) := by
        simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
        exact rdU32At_congr (by rw [h12p]; omega)
      have hSp : rdU32At witBs (slBase + 4 * sOff + 4 * p) =
          mwwSlotLit witBs nFns nFr nSl (slotBase + p3) p := (mwwSlotLit_eq ..).symm
      have hX0 : rdU32At witBs (auxBase + 4 * ax0 + 12 * p0 * p + 4 * p0 + 8 * j) =
          mwwAuxLit witBs nFns nFr nSl nSL (ax0 + (3 * p0 * p + p0 + 2 * j)) :=
        rdU32At_congr (by rw [h12p]; omega)
      have hX1 : rdU32At witBs (auxBase + 4 * ax0 + 12 * p0 * p + 4 * p0 + 8 * j + 4) =
          mwwAuxLit witBs nFns nFr nSl nSL (ax0 + (3 * p0 * p + p0 + 2 * j + 1)) :=
        rdU32At_congr (by rw [h12p]; omega)
      simpa only [hPrev, congrFun hPrev j, hRes, hSp, hX0, hX1] using hi
    · have hSlO : rdU32At witBs (slBase + 4 * outOff + 4 * j) =
          mwwSlotLit witBs nFns nFr nSl (slotBase + (1 + s)) j := by
        rw [hGSlotEq, mwwSlotLit_eq]
      have hRhs : (if p1 = 0 then rdU32At witBs (slBase + 4 * aOff + 4 * j)
          else rdU32At witBs (auxBase + 4 * ax0 + 12 * p0 * (p1 - 1) + 4 * j)) =
          (if p1 = 0 then mwwSlotLit witBs nFns nFr nSl (slotBase + p2) j
          else mwwAuxLit witBs nFns nFr nSl nSL (ax0 + (3 * p0 * (p1 - 1) + j))) := by
        cases p1 with
        | zero => simp only [↓reduceIte, mwwSlotLit]; exact rdU32At_congr (by omega)
        | succ n =>
            simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, mwwAuxLit]
            exact rdU32At_congr (by rw [h12p]; omega)
      simpa only [hSlO, hRhs] using hsh.2 j hj
  rcases h8910 with h | h | h <;>
    (dsimp only [ModOpWitOk]; rw [h]; simp only [kind, h] at hBody; exact hBody)

/-- Lift raw `wa_check_eq` postcondition on `CEC2` into `ModOpPost` (`tag = 11`). -/
private theorem mwEq_to_modOpPost {pkgBs cecBs witBs : List UInt8}
    {fnIdx fr slotBase s opOff : Nat}
    (hMag : rdU32At cecBs 0 = cec2Magic) (hTag11 : (rdU32At pkgBs opOff).toNat = 11) :
    let nFns := (rdU32At witBs 4).toNat; let nFr := (rdU32At witBs 8).toNat
    let nSl := (rdU32At witBs 12).toNat; let nSL := (rdU32At witBs 16).toNat
    let nAux := (rdU32At witBs 20).toNat
    let slBase := mwwSlotLitsOff nFns nFr nSl; let auxBase := mwwAuxOff nFns nFr nSl nSL
    let p0 := (rdU32At pkgBs (opOff + 4)).toNat; let p1 := (rdU32At pkgBs (opOff + 8)).toNat
    let p2 := (rdU32At pkgBs (opOff + 12)).toNat; let gSlot := slotBase + 1 + s
    let outOff := mwwSlotLitOff witBs nFns nFr gSlot; let outW := mwwSlotWidth witBs nFns nFr gSlot
    let ax0 := mwwSlotAux witBs nFns nFr gSlot
    let aOff := mwwSlotLitOff witBs nFns nFr (slotBase + p1)
    let bOff := mwwSlotLitOff witBs nFns nFr (slotBase + p2)
    outOff + outW ≤ nSL → outW ≤ waMaxWidth → outW = 1 →
    p1 < 1 + s → p2 < 1 + s →
    mwwSlotWidth witBs nFns nFr (slotBase + p1) = p0 →
    mwwSlotWidth witBs nFns nFr (slotBase + p2) = p0 →
    ax0 + 4 * p0 ≤ nAux →
    (let accAt (k : Nat) :=
      if k = 0 then 1 else rdU32At witBs (auxBase + 4 * ax0 + 16 * (k - 1) + 12)
     (∀ j < p0,
      let base := auxBase + 4 * ax0 + 16 * j
      CheckXorRaw cecBs (rdU32At witBs (base + 8))
        (rdU32At witBs (slBase + 4 * aOff + 4 * j)) (rdU32At witBs (slBase + 4 * bOff + 4 * j))
        (rdU32At witBs base) (rdU32At witBs (base + 4)) ∧
      CheckAndRaw cecBs (accAt (j + 1)) (accAt j) (rdU32At witBs (base + 8) ^^^ 1)) ∧
     rdU32At witBs (slBase + 4 * outOff) = accAt p0) →
    ModOpPost pkgBs cecBs witBs fnIdx fr slotBase s opOff := by
  intro nFns nFr nSl nSL nAux slBase auxBase p0 p1 p2 gSlot outOff outW ax0 aOff bOff
    houtFit houtBd hwEq haLt hbLt haW hbW haxFit heq g hA hSz hNd
  have hGSlotEq : slotBase + (1 + s) = gSlot := by omega
  dsimp only [ModOpWitOk]; rw [hTag11]
  refine ⟨houtFit, houtBd, hwEq, haLt, hbLt, haW, hbW, haxFit, fun j hj => ?_, ?_⟩
  · obtain ⟨hx, ha⟩ := heq.1 j hj
    have hx' := checkXorRaw_to_cec_aig hMag hA hSz hNd hx
    have ha' := checkAndRaw_to_cec_aig hMag hA hSz hNd ha
    have hSlA : rdU32At witBs (slBase + 4 * aOff + 4 * j) =
        mwwSlotLit witBs nFns nFr nSl (slotBase + p1) j := (mwwSlotLit_eq ..).symm
    have hSlB : rdU32At witBs (slBase + 4 * bOff + 4 * j) =
        mwwSlotLit witBs nFns nFr nSl (slotBase + p2) j := (mwwSlotLit_eq ..).symm
    have hPrev : (if j = 0 then (1 : UInt32)
        else rdU32At witBs (auxBase + 4 * ax0 + 16 * (j - 1) + 12)) =
        (if j = 0 then 1
        else mwwAuxLit witBs nFns nFr nSl nSL (ax0 + (4 * (j - 1) + 3))) := by
      cases j <;> simp [mwwAuxLit]; exact rdU32At_congr (by omega)
    have hF (d : Nat) : rdU32At witBs (auxBase + 4 * ax0 + 16 * j + 4 * d) =
        mwwAuxLit witBs nFns nFr nSl nSL (ax0 + (4 * j + d)) := rdU32At_congr (by omega)
    have h0 := by simpa only [Nat.mul_zero, Nat.add_zero] using hF 0
    have hNext : (if j + 1 = 0 then (1 : UInt32)
        else rdU32At witBs (auxBase + 4 * ax0 + 16 * (j + 1 - 1) + 12)) =
        mwwAuxLit witBs nFns nFr nSl nSL (ax0 + (4 * j + 3)) := by
      simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, mwwAuxLit]
      exact rdU32At_congr (by omega)
    exact ⟨by simpa only [hSlA, hSlB, h0, hF 1, hF 2] using hx',
      by simpa only [hNext, hPrev, hF 2] using ha'⟩
  · have hSlO : rdU32At witBs (slBase + 4 * outOff) =
        mwwSlotLit witBs nFns nFr nSl (slotBase + (1 + s)) 0 := by
      rw [hGSlotEq, mwwSlotLit_eq]; exact rdU32At_congr (by omega)
    have hRhs : (if p0 = 0 then (1 : UInt32)
        else rdU32At witBs (auxBase + 4 * ax0 + 16 * (p0 - 1) + 12)) =
        (if p0 = 0 then 1
        else mwwAuxLit witBs nFns nFr nSl nSL (ax0 + (4 * (p0 - 1) + 3))) := by
      cases p0 <;> simp [mwwAuxLit]; exact rdU32At_congr (by omega)
    simpa only [hSlO, hRhs] using heq.2

/-- Lift raw `wa_check_cmp` postcondition on `CEC2` into `ModOpPost` (`tag ∈ {12, 13}`). -/
private theorem mwCmp_to_modOpPost {pkgBs cecBs witBs : List UInt8}
    {fnIdx fr slotBase s opOff : Nat}
    (hMag : rdU32At cecBs 0 = cec2Magic)
    (h1213 : (rdU32At pkgBs opOff).toNat = 12 ∨ (rdU32At pkgBs opOff).toNat = 13) :
    let nFns := (rdU32At witBs 4).toNat; let nFr := (rdU32At witBs 8).toNat
    let nSl := (rdU32At witBs 12).toNat; let nSL := (rdU32At witBs 16).toNat
    let nAux := (rdU32At witBs 20).toNat
    let slBase := mwwSlotLitsOff nFns nFr nSl; let auxBase := mwwAuxOff nFns nFr nSl nSL
    let p0 := (rdU32At pkgBs (opOff + 4)).toNat; let p1 := (rdU32At pkgBs (opOff + 8)).toNat
    let p2 := (rdU32At pkgBs (opOff + 12)).toNat; let gSlot := slotBase + 1 + s
    let outOff := mwwSlotLitOff witBs nFns nFr gSlot; let outW := mwwSlotWidth witBs nFns nFr gSlot
    let ax0 := mwwSlotAux witBs nFns nFr gSlot
    let aOff := mwwSlotLitOff witBs nFns nFr (slotBase + p1)
    let bOff := mwwSlotLitOff witBs nFns nFr (slotBase + p2)
    let isSlt : Bool := (rdU32At pkgBs opOff).toNat == 13
    outOff + outW ≤ nSL → outW ≤ waMaxWidth → outW = 1 →
    p1 < 1 + s → p2 < 1 + s →
    mwwSlotWidth witBs nFns nFr (slotBase + p1) = p0 →
    mwwSlotWidth witBs nFns nFr (slotBase + p2) = p0 →
    ax0 + 9 * p0 ≤ nAux →
    (if p0 = 0 then rdU32At witBs (slBase + 4 * outOff) = 0
     else
       let flip (j : Nat) (l : UInt32) := if isSlt && j == p0 - 1 then l ^^^ 1 else l
       let cinAt (k : Nat) :=
         if k = 0 then 1 else rdU32At witBs (auxBase + 4 * ax0 + 36 * (k - 1) + 32)
       (∀ j < p0,
         let base := auxBase + 4 * ax0 + 36 * j
         CheckFaRaw cecBs (rdU32At witBs (base + 28)) (rdU32At witBs (base + 32))
           (flip j (rdU32At witBs (slBase + 4 * aOff + 4 * j)))
           (flip j (rdU32At witBs (slBase + 4 * bOff + 4 * j)) ^^^ 1) (cinAt j)
           (rdU32At witBs base) (rdU32At witBs (base + 4))
           (rdU32At witBs (base + 8)) (rdU32At witBs (base + 12))
           (rdU32At witBs (base + 16)) (rdU32At witBs (base + 20))
           (rdU32At witBs (base + 24))) ∧
       rdU32At witBs (slBase + 4 * outOff) = cinAt p0 ^^^ 1) →
    ModOpPost pkgBs cecBs witBs fnIdx fr slotBase s opOff := by
  intro nFns nFr nSl nSL nAux slBase auxBase p0 p1 p2 gSlot outOff outW ax0 aOff bOff isSlt
    houtFit houtBd hwEq haLt hbLt haW hbW haxFit hcmp g hA hSz hNd
  have hGSlotEq : slotBase + (1 + s) = gSlot := by omega
  have hSlO : rdU32At witBs (slBase + 4 * outOff) =
      mwwSlotLit witBs nFns nFr nSl (slotBase + (1 + s)) 0 := by
    rw [hGSlotEq, mwwSlotLit_eq]; exact rdU32At_congr (by omega)
  have hBody :
      outOff + outW ≤ nSL ∧ outW ≤ waMaxWidth ∧ outW = 1 ∧
      p1 < 1 + s ∧ p2 < 1 + s ∧ mwwSlotWidth witBs nFns nFr (slotBase + p1) = p0 ∧
      mwwSlotWidth witBs nFns nFr (slotBase + p2) = p0 ∧ ax0 + 9 * p0 ≤ nAux ∧
      (∀ j < p0,
        let flip := isSlt && (j == p0 - 1)
        let al := if flip then mwwSlotLit witBs nFns nFr nSl (slotBase + p1) j ^^^ 1
          else mwwSlotLit witBs nFns nFr nSl (slotBase + p1) j
        let bl := (if flip then mwwSlotLit witBs nFns nFr nSl (slotBase + p2) j ^^^ 1
          else mwwSlotLit witBs nFns nFr nSl (slotBase + p2) j) ^^^ 1
        let cin := if j = 0 then 1
          else mwwAuxLit witBs nFns nFr nSl nSL (ax0 + (9 * (j - 1) + 8))
        CheckFaLit g (mwwAuxLit witBs nFns nFr nSl nSL (ax0 + (9 * j + 7)))
          (mwwAuxLit witBs nFns nFr nSl nSL (ax0 + (9 * j + 8))) al bl cin
          (mwwAuxLit witBs nFns nFr nSl nSL (ax0 + 9 * j))
          (mwwAuxLit witBs nFns nFr nSl nSL (ax0 + (9 * j + 1)))
          (mwwAuxLit witBs nFns nFr nSl nSL (ax0 + (9 * j + 2)))
          (mwwAuxLit witBs nFns nFr nSl nSL (ax0 + (9 * j + 3)))
          (mwwAuxLit witBs nFns nFr nSl nSL (ax0 + (9 * j + 4)))
          (mwwAuxLit witBs nFns nFr nSl nSL (ax0 + (9 * j + 5)))
          (mwwAuxLit witBs nFns nFr nSl nSL (ax0 + (9 * j + 6)))) ∧
      mwwSlotLit witBs nFns nFr nSl (slotBase + (1 + s)) 0 =
        (if p0 = 0 then 0
         else mwwAuxLit witBs nFns nFr nSl nSL (ax0 + (9 * (p0 - 1) + 8)) ^^^ 1) := by
    by_cases hp00 : p0 = 0
    · simp only [hp00, ↓reduceIte] at hcmp
      refine ⟨houtFit, houtBd, hwEq, haLt, hbLt, haW, hbW, haxFit, fun _ hj => by omega, ?_⟩
      simp only [hp00, ↓reduceIte]; rw [← hSlO]; exact hcmp
    · simp only [hp00, ↓reduceIte] at hcmp
      refine ⟨houtFit, houtBd, hwEq, haLt, hbLt, haW, hbW, haxFit, fun j hj => ?_, ?_⟩
      · have hf := checkFaRaw_to_cec_aig hMag hA hSz hNd (hcmp.1 j hj)
        have hSlA : rdU32At witBs (slBase + 4 * aOff + 4 * j) =
            mwwSlotLit witBs nFns nFr nSl (slotBase + p1) j := (mwwSlotLit_eq ..).symm
        have hSlB : rdU32At witBs (slBase + 4 * bOff + 4 * j) =
            mwwSlotLit witBs nFns nFr nSl (slotBase + p2) j := (mwwSlotLit_eq ..).symm
        have hCin : (if j = 0 then (1 : UInt32)
            else rdU32At witBs (auxBase + 4 * ax0 + 36 * (j - 1) + 32)) =
            (if j = 0 then 1
            else mwwAuxLit witBs nFns nFr nSl nSL (ax0 + (9 * (j - 1) + 8))) := by
          cases j <;> simp [mwwAuxLit]; exact rdU32At_congr (by omega)
        have hF (d : Nat) : rdU32At witBs (auxBase + 4 * ax0 + 36 * j + 4 * d) =
            mwwAuxLit witBs nFns nFr nSl nSL (ax0 + (9 * j + d)) := rdU32At_congr (by omega)
        have h0 := by simpa only [Nat.mul_zero, Nat.add_zero] using hF 0
        simpa only [hSlA, hSlB, hCin, h0, hF 1, hF 2, hF 3, hF 4, hF 5, hF 6, hF 7, hF 8] using hf
      · simp only [hp00, ↓reduceIte]
        have hRhs : rdU32At witBs (auxBase + 4 * ax0 + 36 * (p0 - 1) + 32) =
            mwwAuxLit witBs nFns nFr nSl nSL (ax0 + (9 * (p0 - 1) + 8)) := rdU32At_congr (by omega)
        simpa only [hp00, ↓reduceIte, hSlO, hRhs] using hcmp.2
  rcases h1213 with h | h <;>
    (dsimp only [ModOpWitOk]; rw [h]; simp only [isSlt, h] at hBody; exact hBody)

/-! ## 2. `mw_check_gate_lo` WP Proof (`and`, `or`, `xor`, `add`, `sub`, `mul`) -/

theorem mwCheckGateLo_wp (Γ : Env)
    (hAnd : ∀ xs m Q X, waCheckAndSpec xs m Q X →
      Γ "wa_check_and" [i64, i32, i32, i32] [i64] xs m Q X)
    (hXor : ∀ xs m Q X, waCheckXorSpec xs m Q X →
      Γ "wa_check_xor" [i64, i32, i32, i32, i32, i32] [i64] xs m Q X)
    (hAddSub : ∀ xs m Q X, waCheckAddSubSpec xs m Q X →
      Γ "wa_check_addsub" [i64, i64, i64, i64, i64, i64] [i64] xs m Q X)
    (hMul : ∀ xs m Q X, waCheckMulSpec xs m Q X →
      Γ "wa_check_mul" [i64, i64, i64, i64, i64, i64] [i64] xs m Q X) :
    ∀ xs m Q X, mwCheckGateSpec 2 7 xs m Q X → Func.wp Γ mwCheckGateLoBody xs m Q X := by
  rintro ⟨pkg, cec, wit, opOffV, slotBaseV, sV, ⟨⟩⟩ m Q X
    ⟨pkgBs, cecBs, witBs, fnIdx, fr, slotBase, s, opOff, R, hCecWf, hMww, hSlLt, hTagLo, hTagHi,
      hOpEnd, hOutFit, hOutBd, hPrior, hOpEq, hSbEq, hSEq, hm, hQ⟩
  subst hOpEq hSbEq hSEq
  have hmP : (Eq (pkgBs.At pkg) ⋆ (Eq (cecBs.At cec) ⋆ Eq (witBs.At wit) ⋆ R)) m := by fperm hm
  have hmC : (Eq (cecBs.At cec) ⋆ (Eq (pkgBs.At pkg) ⋆ Eq (witBs.At wit) ⋆ R)) m := by fperm hm
  have hmW : (Eq (witBs.At wit) ⋆ (Eq (pkgBs.At pkg) ⋆ Eq (cecBs.At cec) ⋆ R)) m := by fperm hm
  have hAGWf := hCecWf.toAigGatesWf
  have hCMag : rdU32At cecBs 0 = cec2Magic := hCecWf.2.2.1
  have hLay := mww_layout_bounds hMww
  rcases hMww with ⟨hP12, hP64, _, _, hW40, hW64, _, _, hFnsPos, hFnsBd, hFrPos, hFrBd,
    hSlBd, hSLBd, hAxBd, _, hWLen⟩
  let nFns := (rdU32At witBs 4).toNat; let nFr := (rdU32At witBs 8).toNat
  let nSl := (rdU32At witBs 12).toNat; let nSL := (rdU32At witBs 16).toNat
  let nAux := (rdU32At witBs 20).toNat
  let metaBase := mwwSlotMetaOff nFns nFr; let slBase := mwwSlotLitsOff nFns nFr nSl
  let auxBase := mwwAuxOff nFns nFr nSl nSL
  let gSlot := slotBase + 1 + s; let outOff := mwwSlotLitOff witBs nFns nFr gSlot
  let outW := mwwSlotWidth witBs nFns nFr gSlot; let ax0 := mwwSlotAux witBs nFns nFr gSlot
  have hRet0 : Q (0#64, ()) m := hQ 0#64 (Or.inl rfl)
  have hMetaBd : metaBase + 12 * nSl ≤ witBs.length := by
    dsimp only [metaBase]; rw [hLay.2.1]; omega
  have hSlBaseLt : slBase + 4 * nSL ≤ witBs.length := by
    dsimp only [slBase]; rw [hLay.2.2.1]; omega
  have hAuxBaseLt : auxBase + 4 * nAux ≤ witBs.length := by
    dsimp only [auxBase]; rw [hLay.2.2.2.1]; omega
  have hOutFit' : outOff + outW ≤ nSL := hOutFit
  have hGSlotEq : slotBase + (1 + s) = gSlot := by omega
  have hOp16 : opOff + 16 ≤ pkgBs.length := by
    have := w2agOpBytes_ge16 (tag := (rdU32At pkgBs opOff).toNat)
      (p0 := (rdU32At pkgBs (opOff + 4)).toNat) (by omega) (by omega); omega
  have hMetaPtr : wit + (40 : BitVec 64) +
      (((rdU32At witBs 4).toBitVec.setWidth 64 + (rdU32At witBs 8).toBitVec.setWidth 64) <<< 3) =
      wit + BitVec.ofNat 64 metaBase := mww_metaBase_ptr wit (by omega)
  have hSlPtr : wit + (40 : BitVec 64) +
      (((rdU32At witBs 4).toBitVec.setWidth 64 + (rdU32At witBs 8).toBitVec.setWidth 64) <<< 3) +
      (rdU32At witBs 12).toBitVec.setWidth 64 * (12 : BitVec 64) =
      wit + BitVec.ofNat 64 slBase := by
    rw [hMetaPtr, mww_slBase_ptr wit (by dsimp only [metaBase]; rw [hLay.2.1]; omega)]
    dsimp only [metaBase, slBase]; rw [hLay.2.1, hLay.2.2.1]
  have hAuxPtr0 : wit + (40 : BitVec 64) +
      (((rdU32At witBs 4).toBitVec.setWidth 64 + (rdU32At witBs 8).toBitVec.setWidth 64) <<< 3) +
      (rdU32At witBs 12).toBitVec.setWidth 64 * (12 : BitVec 64) +
      ((rdU32At witBs 16).toBitVec.setWidth 64 <<< 2) = wit + BitVec.ofNat 64 auxBase := by
    rw [hSlPtr, mww_u32_ptr wit (by dsimp only [slBase]; rw [hLay.2.2.1]; omega)]
    dsimp only [slBase, auxBase]; rw [hLay.2.2.1, hLay.2.2.2.1]
  have hGSlotPtr : wit + (40 : BitVec 64) +
      (((rdU32At witBs 4).toBitVec.setWidth 64 + (rdU32At witBs 8).toBitVec.setWidth 64) <<< 3) +
      (BitVec.ofNat 64 slotBase + ((1 : BitVec 64) + BitVec.ofNat 64 s)) * (12 : BitVec 64) =
      wit + BitVec.ofNat 64 (metaBase + 12 * gSlot) := by
    rw [hMetaPtr, bv64_lit_add_ofNat 1 s (by omega), bv64_ofNat_add (by omega), hGSlotEq,
      mww_slotMeta_ptr wit (by omega)]
  have hSlotMetaPtr : ∀ (u : UInt32), u.toNat < 1 + s →
      wit + (40 : BitVec 64) +
        (((rdU32At witBs 4).toBitVec.setWidth 64 + (rdU32At witBs 8).toBitVec.setWidth 64) <<< 3) +
        (BitVec.ofNat 64 slotBase + u.toBitVec.setWidth 64) * (12 : BitVec 64) =
        wit + BitVec.ofNat 64 (metaBase + 12 * (slotBase + u.toNat)) := fun u hu => by
    have := u.toNat_lt
    rw [hMetaPtr, extuw_toBitVec, bv64_ofNat_add (by omega), mww_slotMeta_ptr wit (by omega)]
  have hSlotLitPtr : ∀ (k : Nat), k < 1 + s →
      wit + (40 : BitVec 64) +
        (((rdU32At witBs 4).toBitVec.setWidth 64 + (rdU32At witBs 8).toBitVec.setWidth 64) <<< 3) +
        (rdU32At witBs 12).toBitVec.setWidth 64 * (12 : BitVec 64) +
        ((rdU32At witBs (metaBase + 12 * (slotBase + k))).toBitVec.setWidth 64 <<< 2) =
        wit + BitVec.ofNat 64 (slBase + 4 * mwwSlotLitOff witBs nFns nFr (slotBase + k)) :=
    fun k hk => by
      have hpk := hPrior k hk; dsimp only [mwwSlotLitOff] at hpk
      rw [hSlPtr, mww_u32_ptr wit (by
        dsimp only [slBase, metaBase, nFns, nFr]; rw [hLay.2.2.1]; omega)]
      rfl
  dsimp only [Func.wp, mwCheckGateLoBody]; c0_hfast_nogrp_nobound
  refine wp_load_u32_eq (off := 4) rfl (by omega) hW64 hmW ?_; c0_hfast_nogrp_nobound
  refine wp_load_u32_eq (off := 8) rfl (by omega) hW64 hmW ?_; c0_hfast_nogrp_nobound
  refine wp_load_u32_eq (off := 12) rfl (by omega) hW64 hmW ?_; c0_hfast_nogrp_nobound
  refine wp_load_u32_eq (off := 16) rfl (by omega) hW64 hmW ?_; c0_hfast_nogrp_nobound
  refine wp_load_u32_eq (off := 20) rfl (by omega) hW64 hmW ?_; c0_hfast_nogrp_nobound
  refine wp_load_u32_eq (by dsimp only; exact hGSlotPtr) (by omega) hW64 hmW ?_
  c0_hfast_nogrp_nobound
  refine wp_load_u32_eq (by dsimp only; rw [hGSlotPtr, bv64_add_lit wit _ 4 (by omega)])
    (by omega) hW64 hmW ?_; c0_hfast_nogrp_nobound
  refine wp_load_u32_eq (by dsimp only; rw [hGSlotPtr, bv64_add_lit wit _ 8 (by omega)])
    (by omega) hW64 hmW ?_; c0_hfast_nogrp_nobound
  refine wp_load_u32_eq rfl (by omega) hP64 hmP ?_; c0_hfast_nogrp_nobound
  refine wp_load_u32_eq (bv64_add_lit pkg opOff 4 (by omega)) (by omega) hP64 hmP ?_
  c0_hfast_nogrp_nobound
  refine wp_load_u32_eq (bv64_add_lit pkg opOff 8 (by omega)) (by omega) hP64 hmP ?_
  c0_hfast_nogrp_nobound
  refine wp_load_u32_eq (bv64_add_lit pkg opOff 12 (by omega)) (by omega) hP64 hmP ?_
  let p0 := (rdU32At pkgBs (opOff + 4)).toNat; let p1 := (rdU32At pkgBs (opOff + 8)).toNat
  let p2 := (rdU32At pkgBs (opOff + 12)).toNat
  have hp0Lt := (rdU32At pkgBs (opOff + 4)).toNat_lt
  have hOutPtr : wit + (40 : BitVec 64) +
      (((rdU32At witBs 4).toBitVec.setWidth 64 + (rdU32At witBs 8).toBitVec.setWidth 64) <<< 3) +
      (rdU32At witBs 12).toBitVec.setWidth 64 * (12 : BitVec 64) +
      ((rdU32At witBs (metaBase + 12 * gSlot)).toBitVec.setWidth 64 <<< 2) =
      wit + BitVec.ofNat 64 (slBase + 4 * outOff) := by
    rw [hSlPtr, mww_u32_ptr wit (by
      dsimp only [outOff, mwwSlotLitOff, nFns, nFr] at hOutFit'
      dsimp only [slBase, metaBase, nFns, nFr]; rw [hLay.2.2.1]; omega)]; rfl
  frecipe split_ret0; clear hc
  frecipe split_ret0; have hOutWEq : outW = p0 := u32_toNat_eq_of_setWidth64 hc; clear hc
  frecipe split_ret0; have haLt : p1 < 1 + s := u32_lt_1add_of_mod (by omega) hc; clear hc
  frecipe split_ret0; have hbLt : p2 < 1 + s := u32_lt_1add_of_mod (by omega) hc; clear hc
  c0_hfast_nogrp_nobound
  have hPam := hSlotMetaPtr (rdU32At pkgBs (opOff + 8)) haLt
  have hPbm := hSlotMetaPtr (rdU32At pkgBs (opOff + 12)) hbLt
  refine wp_load_u32_eq (by dsimp only; exact hPam) (by omega) hW64 hmW ?_; c0_hfast_nogrp_nobound
  refine wp_load_u32_eq (by dsimp only; rw [hPam, bv64_add_lit wit _ 4 (by omega)])
    (by omega) hW64 hmW ?_; c0_hfast_nogrp_nobound
  refine wp_load_u32_eq (by dsimp only; exact hPbm) (by omega) hW64 hmW ?_; c0_hfast_nogrp_nobound
  refine wp_load_u32_eq (by dsimp only; rw [hPbm, bv64_add_lit wit _ 4 (by omega)])
    (by omega) hW64 hmW ?_
  let aOff := mwwSlotLitOff witBs nFns nFr (slotBase + p1)
  let aW := mwwSlotWidth witBs nFns nFr (slotBase + p1)
  let bOff := mwwSlotLitOff witBs nFns nFr (slotBase + p2)
  let bW := mwwSlotWidth witBs nFns nFr (slotBase + p2)
  have haFit : aOff + aW ≤ nSL := hPrior p1 haLt
  have hbFit : bOff + bW ≤ nSL := hPrior p2 hbLt
  frecipe split_ret0; have haW : aW = p0 := u32_toNat_eq_of_setWidth64 hc; clear hc
  frecipe split_ret0; have hbW : bW = p0 := u32_toNat_eq_of_setWidth64 hc; clear hc
  have hAPtr := hSlotLitPtr p1 haLt; have hBPtr := hSlotLitPtr p2 hbLt
  have hAuxPtrOf : ∀ (_ : ax0 ≤ nAux), wit + (40 : BitVec 64) +
      (((rdU32At witBs 4).toBitVec.setWidth 64 + (rdU32At witBs 8).toBitVec.setWidth 64) <<< 3) +
      (rdU32At witBs 12).toBitVec.setWidth 64 * (12 : BitVec 64) +
      ((rdU32At witBs 16).toBitVec.setWidth 64 <<< 2) +
      ((rdU32At witBs (metaBase + 12 * gSlot + 8)).toBitVec.setWidth 64 <<< 2) =
      wit + BitVec.ofNat 64 (auxBase + 4 * ax0) := fun hax => by
    rw [hAuxPtr0, mww_u32_ptr wit (by
      dsimp only [ax0, mwwSlotAux, nFns, nFr] at hax
      dsimp only [auxBase, metaBase, nFns, nFr]; rw [hLay.2.2.2.1]; omega)]; rfl
  c0_hsplit_nobound
  · -- Case 2: and
    have hTag2 : (rdU32At pkgBs opOff).toNat = 2 := u32_toNat_eq_of_setWidth64_lit 2 (by decide) hc
    clear hc; c0_hsplit_nobound
    · have hp00 : p0 = 0 := u32_toNat_eq_of_setWidth64_lit 0 (by decide) hc
      c0_hfast_nogrp_nobound; refine hQ 1#64 (Or.inr ⟨rfl, fun g _ _ _ => ?_⟩)
      dsimp only [ModOpWitOk]; rw [hTag2]
      exact ⟨hOutFit, hOutBd, hOutWEq, haLt, hbLt, haW, hbW, fun _ hj => by omega⟩
    · have hp0Pos : 0 < p0 := u32_toNat_pos_of_setWidth64_ne0 hc; clear hc
      let inv2 (lim : Nat) : Prop := ∀ k < lim, CheckAndRaw cecBs
        (mwwSlotLit witBs nFns nFr nSl (slotBase + (1 + s)) k)
        (mwwSlotLit witBs nFns nFr nSl (slotBase + p1) k)
        (mwwSlotLit witBs nFns nFr nSl (slotBase + p2) k)
      refine wp_loop_break_group (fun () mEnd => m = mEnd ∧ inv2 p0)
        (fun rem (jv, ()) mL =>
          ∃ j : Nat, j < p0 ∧ rem = p0 - j ∧ jv = BitVec.ofNat 64 j ∧ m = mL ∧ inv2 j)
        (fun _ () mEnd ⟨hmEnd, hAll⟩ => by
          rcases hmEnd with rfl; refine hQ 1#64 (Or.inr ⟨rfl, fun g hA hSz hNd => ?_⟩)
          dsimp only [ModOpWitOk]; rw [hTag2]
          exact ⟨hOutFit, hOutBd, hOutWEq, haLt, hbLt, haW, hbW,
            fun k hk => checkAndRaw_to_cec_aig hCMag hA hSz hNd (hAll k hk)⟩)
        ?_ (fun _ L _ hL => hL p0 (0, ()) m ⟨0, hp0Pos, by omega, rfl, rfl, fun _ hk => nomatch hk⟩)
      rintro B L rem ⟨jv, ⟨⟩⟩ mL hB hL ⟨j, hjLt, hrem, rfl, rfl, hPrev⟩
      subst hrem; dsimp only [Blocks.get_here]; c0_hfast_nogrp_nobound
      refine wp_load_u32_eq (by dsimp only; rw [hAPtr, bv64_shl2 (by omega),
          bv64_add_ofNat wit (by omega)]) (by omega) hW64 hmW ?_; c0_hfast_nogrp_nobound
      refine wp_load_u32_eq (by dsimp only; rw [hBPtr, bv64_shl2 (by omega),
          bv64_add_ofNat wit (by omega)]) (by omega) hW64 hmW ?_; c0_hfast_nogrp_nobound
      refine wp_load_u32_eq (by dsimp only; rw [hOutPtr, bv64_shl2 (by omega),
          bv64_add_ofNat wit (by omega)]) (by omega) hW64 hmW ?_
      refine stepCall_nz hRet0 (by dsimp only [vals, Arg.val]; exact hAnd _ m _ X ⟨
        cecBs, _, hAGWf, hmC, fun rc h => ⟨rfl, h⟩⟩) fun hAndJ => ?_
      exact wp_loop_inc_bv (P := inv2) (extuw_toBitVec _) hjLt (by omega) hL hB
        (forall_lt_succ hPrev (by
          rw [hGSlotEq, mwwSlotLit_eq, mwwSlotLit_eq, mwwSlotLit_eq]; exact hAndJ))
  · have hNe2 : (rdU32At pkgBs opOff).toNat ≠ 2 := fun h => hc (by rw [extuw_toBitVec, h]; rfl)
    clear hc; c0_hsplit_nobound
    · -- Case 3: or
      have hTag3 : (rdU32At pkgBs opOff).toNat = 3 :=
        u32_toNat_eq_of_setWidth64_lit 3 (by decide) hc
      clear hc; c0_hsplit_nobound
      · have hp00 : p0 = 0 := u32_toNat_eq_of_setWidth64_lit 0 (by decide) hc
        c0_hfast_nogrp_nobound; refine hQ 1#64 (Or.inr ⟨rfl, fun g _ _ _ => ?_⟩)
        dsimp only [ModOpWitOk]; rw [hTag3]
        exact ⟨hOutFit, hOutBd, hOutWEq, haLt, hbLt, haW, hbW, fun _ hj => by omega⟩
      · have hp0Pos : 0 < p0 := u32_toNat_pos_of_setWidth64_ne0 hc; clear hc
        let inv3 (lim : Nat) : Prop := ∀ k < lim, CheckOrRaw cecBs
          (mwwSlotLit witBs nFns nFr nSl (slotBase + (1 + s)) k)
          (mwwSlotLit witBs nFns nFr nSl (slotBase + p1) k)
          (mwwSlotLit witBs nFns nFr nSl (slotBase + p2) k)
        refine wp_loop_break_group (fun () mEnd => m = mEnd ∧ inv3 p0)
          (fun rem (jv, ()) mL =>
            ∃ j : Nat, j < p0 ∧ rem = p0 - j ∧ jv = BitVec.ofNat 64 j ∧ m = mL ∧ inv3 j)
          (fun _ () mEnd ⟨hmEnd, hAll⟩ => by
            rcases hmEnd with rfl; refine hQ 1#64 (Or.inr ⟨rfl, fun g hA hSz hNd => ?_⟩)
            dsimp only [ModOpWitOk]; rw [hTag3]
            exact ⟨hOutFit, hOutBd, hOutWEq, haLt, hbLt, haW, hbW,
              fun k hk => checkOrRaw_to_cec_aig hCMag hA hSz hNd (hAll k hk)⟩)
          ?_ (fun _ L _ hL =>
            hL p0 (0, ()) m ⟨0, hp0Pos, by omega, rfl, rfl, fun _ hk => nomatch hk⟩)
        rintro B L rem ⟨jv, ⟨⟩⟩ mL hB hL ⟨j, hjLt, hrem, rfl, rfl, hPrev⟩
        subst hrem; dsimp only [Blocks.get_here]; c0_hfast_nogrp_nobound
        refine wp_load_u32_eq (by dsimp only; rw [hAPtr, bv64_shl2 (by omega),
            bv64_add_ofNat wit (by omega)]) (by omega) hW64 hmW ?_; c0_hfast_nogrp_nobound
        refine wp_load_u32_eq (by dsimp only; rw [hBPtr, bv64_shl2 (by omega),
            bv64_add_ofNat wit (by omega)]) (by omega) hW64 hmW ?_; c0_hfast_nogrp_nobound
        refine wp_load_u32_eq (by dsimp only; rw [hOutPtr, bv64_shl2 (by omega),
            bv64_add_ofNat wit (by omega)]) (by omega) hW64 hmW ?_; c0_hfast_nogrp_nobound
        refine stepCall_nz hRet0 (by dsimp only [vals, Arg.val]; exact hAnd _ m _ X ⟨
          cecBs, _, hAGWf, hmC, fun rc h => ⟨rfl, h⟩⟩) fun hOrJ => ?_
        exact wp_loop_inc_bv (P := inv3) (extuw_toBitVec _) hjLt (by omega) hL hB
          (forall_lt_succ hPrev (by
            unfold CheckOrRaw; rw [hGSlotEq, mwwSlotLit_eq, mwwSlotLit_eq, mwwSlotLit_eq]
            exact hOrJ))
    · have hNe3 : (rdU32At pkgBs opOff).toNat ≠ 3 := fun h => hc (by rw [extuw_toBitVec, h]; rfl)
      clear hc; c0_hsplit_nobound
      · -- Case 4: xor
        have hTag4 : (rdU32At pkgBs opOff).toNat = 4 :=
          u32_toNat_eq_of_setWidth64_lit 4 (by decide) hc
        clear hc; frecipe split_ret0
        have haxFit : ax0 + 2 * p0 ≤ nAux := by
          have haxLt := (rdU32At witBs (metaBase + 12 * gSlot + 8)).toNat_lt
          rw [extuw_toBitVec, bv64_shl1 (by omega), BitVec.toNat_ofNat, UInt32.toNat_toBitVec,
            UInt32.toNat_toBitVec, u32_toNat_mod64,
            Nat.mod_eq_of_lt (by omega : 2 * p0 < 2 ^ 64), Nat.mod_eq_of_lt (by omega)] at hc
          exact hc
        clear hc; c0_hsplit_nobound
        · have hp00 : p0 = 0 := u32_toNat_eq_of_setWidth64_lit 0 (by decide) hc
          c0_hfast_nogrp_nobound; refine hQ 1#64 (Or.inr ⟨rfl, fun g _ _ _ => ?_⟩)
          dsimp only [ModOpWitOk]; rw [hTag4]
          exact ⟨hOutFit, hOutBd, hOutWEq, haLt, hbLt, haW, hbW, haxFit, fun _ hj => by omega⟩
        · have hp0Pos : 0 < p0 := u32_toNat_pos_of_setWidth64_ne0 hc; clear hc
          have hAuxPtr := hAuxPtrOf (by omega)
          let inv4 (lim : Nat) : Prop := ∀ k < lim, CheckXorRaw cecBs
            (mwwSlotLit witBs nFns nFr nSl (slotBase + (1 + s)) k)
            (mwwSlotLit witBs nFns nFr nSl (slotBase + p1) k)
            (mwwSlotLit witBs nFns nFr nSl (slotBase + p2) k)
            (mwwAuxLit witBs nFns nFr nSl nSL (ax0 + 2 * k))
            (mwwAuxLit witBs nFns nFr nSl nSL (ax0 + (2 * k + 1)))
          refine wp_loop_break_group (fun () mEnd => m = mEnd ∧ inv4 p0)
            (fun rem (jv, ()) mL =>
              ∃ j : Nat, j < p0 ∧ rem = p0 - j ∧ jv = BitVec.ofNat 64 j ∧ m = mL ∧ inv4 j)
            (fun _ () mEnd ⟨hmEnd, hAll⟩ => by
              rcases hmEnd with rfl; refine hQ 1#64 (Or.inr ⟨rfl, fun g hA hSz hNd => ?_⟩)
              dsimp only [ModOpWitOk]; rw [hTag4]
              exact ⟨hOutFit, hOutBd, hOutWEq, haLt, hbLt, haW, hbW, haxFit,
                fun k hk => checkXorRaw_to_cec_aig hCMag hA hSz hNd (hAll k hk)⟩)
            ?_ (fun _ L _ hL => hL p0 (0, ()) m
              ⟨0, hp0Pos, by omega, rfl, rfl, fun _ hk => nomatch hk⟩)
          rintro B L rem ⟨jv, ⟨⟩⟩ mL hB hL ⟨j, hjLt, hrem, rfl, rfl, hPrev⟩
          subst hrem; dsimp only [Blocks.get_here]; c0_hfast_nogrp_nobound
          refine wp_load_u32_eq (by dsimp only; rw [hAPtr, bv64_shl2 (by omega),
              bv64_add_ofNat wit (by omega)]) (by omega) hW64 hmW ?_; c0_hfast_nogrp_nobound
          refine wp_load_u32_eq (by dsimp only; rw [hBPtr, bv64_shl2 (by omega),
              bv64_add_ofNat wit (by omega)]) (by omega) hW64 hmW ?_; c0_hfast_nogrp_nobound
          refine wp_load_u32_eq (by dsimp only; rw [hOutPtr, bv64_shl2 (by omega),
              bv64_add_ofNat wit (by omega)]) (by omega) hW64 hmW ?_; c0_hfast_nogrp_nobound
          have hPw1 : wit + (40 : BitVec 64) +
              (((rdU32At witBs 4).toBitVec.setWidth 64 +
                (rdU32At witBs 8).toBitVec.setWidth 64) <<< 3) +
              (rdU32At witBs 12).toBitVec.setWidth 64 * (12 : BitVec 64) +
              ((rdU32At witBs 16).toBitVec.setWidth 64 <<< 2) +
              ((rdU32At witBs (metaBase + 12 * gSlot + 8)).toBitVec.setWidth 64 <<< 2) +
              (BitVec.ofNat 64 j <<< 3) = wit + BitVec.ofNat 64 (auxBase + 4 * ax0 + 8 * j) := by
            rw [hAuxPtr, bv64_shl3 (by omega), bv64_add_ofNat wit (by omega)]
          refine wp_load_u32_eq (by dsimp only; exact hPw1) (by omega) hW64 hmW ?_
          c0_hfast_nogrp_nobound
          refine wp_load_u32_eq (by dsimp only; rw [hPw1, bv64_add_lit wit _ 4 (by omega)])
            (by omega) hW64 hmW ?_
          refine stepCall_nz hRet0 (by dsimp only [vals, Arg.val]; exact hXor _ m _ X ⟨
            cecBs, _, hAGWf, hmC, fun rc h => ⟨rfl, h⟩⟩) fun hXorJ => ?_
          exact wp_loop_inc_bv (P := inv4) (extuw_toBitVec _) hjLt (by omega) hL hB
            (forall_lt_succ hPrev (by
              rw [hGSlotEq, mwwSlotLit_eq, mwwSlotLit_eq, mwwSlotLit_eq, mwwAuxLit_eq, mwwAuxLit_eq]
              simpa only [show ∀ a, a + 4 * (2 * j) = a + 8 * j by intro a; omega,
                show ∀ a, a + 4 * (2 * j + 1) = a + 8 * j + 4 by intro a; omega] using hXorJ))
      · have hNe4 : (rdU32At pkgBs opOff).toNat ≠ 4 := fun h => hc (by rw [extuw_toBitVec, h]; rfl)
        clear hc; c0_hsplit_nobound
        · -- Cases 5 (add) & 6 (sub)
          have hLe6 : (rdU32At pkgBs opOff).toNat ≤ 6 := u32_le_lit_of_mod (by decide) hc
          have h56 : (rdU32At pkgBs opOff).toNat = 5 ∨ (rdU32At pkgBs opOff).toNat = 6 := by omega
          clear hc; frecipe split_ret0
          have haxFit : ax0 + 8 * p0 ≤ nAux := by
            have haxLt := (rdU32At witBs (metaBase + 12 * gSlot + 8)).toNat_lt
            rw [extuw_toBitVec, bv64_shl3 (by omega), BitVec.toNat_ofNat, UInt32.toNat_toBitVec,
              UInt32.toNat_toBitVec, u32_toNat_mod64,
              Nat.mod_eq_of_lt (by omega : 8 * p0 < 2 ^ 64), Nat.mod_eq_of_lt (by omega)] at hc
            exact hc
          clear hc; c0_hfast_nogrp_nobound
          let isSub : Bool := (rdU32At pkgBs opOff).toNat == 6
          have hSubBit : (rdU32At pkgBs opOff).toNat - 5 = if isSub then 1 else 0 := by
            rcases h56 with h | h <;> simp [isSub, h]
          exact stepCall_tail (P := ModOpPost pkgBs cecBs witBs fnIdx fr slotBase s opOff) (by
            dsimp only [vals, Arg.val]
            exact hAddSub _ m _ X ⟨cecBs, witBs, wit, slBase + 4 * aOff, slBase + 4 * bOff,
              slBase + 4 * outOff, auxBase + 4 * ax0, p0, isSub, _, _, hAGWf, hW64, hp0Lt,
              by omega, by omega, by omega, by omega, hAPtr, hBPtr, hOutPtr,
              hAuxPtrOf (by omega), by
                rw [extuw_toBitVec, extuw_toBitVec, bv64_shl1 (by omega),
                  bv64_sub_lit _ 5 (by omega) (by omega), bv64_or_2mul_bit (by omega) (by omega),
                  hSubBit],
              hmC, hmW, fun rc h => ⟨rfl, h.imp_right fun ⟨rfl, hfa⟩ =>
                ⟨rfl, mwAddSub_to_modOpPost hCMag h56 hOutFit hOutBd hOutWEq haLt hbLt haW hbW
                  haxFit hfa⟩⟩⟩) hQ
        · -- Case 7: mul
          clear hc; frecipe split_ret0
          have hTag7 : (rdU32At pkgBs opOff).toNat = 7 :=
            u32_toNat_eq_of_setWidth64_lit 7 (by decide) hc
          clear hc; c0_hsplit_nobound
          · have hp00 : p0 = 0 := u32_toNat_eq_of_setWidth64_lit 0 (by decide) hc
            c0_hfast_nogrp_nobound; refine hQ 1#64 (Or.inr ⟨rfl, fun g _ _ _ => ?_⟩)
            dsimp only [ModOpWitOk]; rw [hTag7]
            exact ⟨hOutFit, hOutBd, hOutWEq, haLt, hbLt, haW, hbW, fun hp => by omega⟩
          · have hp0Pos : 0 < p0 := u32_toNat_pos_of_setWidth64_ne0 hc; clear hc
            have hp0Bd : p0 ≤ 1048576 := by rw [← hOutWEq]; exact hOutBd
            have hMulLt50 : 12 * p0 * (p0 - 1) < 2 ^ 50 := by
              have h1 : 12 * p0 ≤ 12 * 1048576 := by omega
              have h2 : p0 - 1 ≤ 1048576 := by omega
              have := Nat.mul_le_mul h1 h2; omega
            frecipe split_ret0
            have haxFit : ax0 + 3 * p0 + 12 * p0 * (p0 - 1) ≤ nAux := by
              have haxLt := (rdU32At witBs (metaBase + 12 * gSlot + 8)).toNat_lt
              simp only [UInt32.toNat_toBitVec, u32_toNat_mod64] at hc
              rw [show (1 : BitVec 64).toNat = 1 from rfl, show (3 : BitVec 64).toNat = 3 from rfl,
                show (12 : BitVec 64).toNat = 12 from rfl,
                show (2 ^ 64 - 1 + p0) % 2 ^ 64 = p0 - 1 by omega,
                Nat.mod_eq_of_lt (by omega : p0 * 12 < 2 ^ 64),
                show p0 * 12 * (p0 - 1) = 12 * p0 * (p0 - 1) by rw [Nat.mul_comm p0 12],
                Nat.mod_eq_of_lt (by omega)] at hc
              dsimp only [ax0, mwwSlotAux, nAux, metaBase] at hc ⊢; omega
            have h48 : 48 * p0 * (p0 - 1) = 4 * (12 * p0 * (p0 - 1)) := by
              rw [show 48 * p0 = 4 * (12 * p0) by omega, Nat.mul_assoc]
            exact stepCall_tail (P := ModOpPost pkgBs cecBs witBs fnIdx fr slotBase s opOff) (by
              dsimp only [vals, Arg.val]
              exact hMul _ m _ X ⟨cecBs, witBs, wit, slBase + 4 * aOff, slBase + 4 * bOff,
                slBase + 4 * outOff, auxBase + 4 * ax0, p0, _, _, hAGWf, hW64, hp0Bd,
                by omega, by omega, by omega, fun _ => by rw [h48]; omega,
                hAPtr, hBPtr, hOutPtr, hAuxPtrOf (by omega), extuw_toBitVec _, hmC, hmW,
                fun rc h => ⟨rfl, h.imp_right fun ⟨rfl, hmul⟩ =>
                  ⟨rfl, mwMul_to_modOpPost hCMag hTag7 hp0Pos hOutFit hOutBd hOutWEq
                    haLt hbLt haW hbW haxFit hmul⟩⟩⟩) hQ

/-! ## 3. `mw_check_gate_hi` WP Proof (`shl`, `lshr`, `ashr`, `eq`, `ult`, `slt`, `ite`) -/

theorem mwCheckGateHi_wp (Γ : Env)
    (hIte : ∀ xs m Q X, waCheckIteSpec xs m Q X →
      Γ "wa_check_ite" [i64, i32, i32, i32, i32, i64] [i64] xs m Q X)
    (hCmp : ∀ xs m Q X, waCheckCmpSpec xs m Q X →
      Γ "wa_check_cmp" [i64, i64, i64, i64, i64, i64] [i64] xs m Q X)
    (hEq : ∀ xs m Q X, waCheckEqSpec xs m Q X →
      Γ "wa_check_eq" [i64, i64, i64, i64, i64, i64] [i64] xs m Q X)
    (hSh : ∀ xs m Q X, waCheckShiftSpec xs m Q X →
      Γ "wa_check_shift" [i64, i64, i64, i64, i64, i64] [i64] xs m Q X) :
    ∀ xs m Q X, mwCheckGateSpec 8 19 xs m Q X → Func.wp Γ mwCheckGateHiBody xs m Q X := by
  rintro ⟨pkg, cec, wit, opOffV, slotBaseV, sV, ⟨⟩⟩ m Q X
    ⟨pkgBs, cecBs, witBs, fnIdx, fr, slotBase, s, opOff, R, hCecWf, hMww, hSlLt, hTagLo, hTagHi,
      hOpEnd, hOutFit, hOutBd, hPrior, hOpEq, hSbEq, hSEq, hm, hQ⟩
  subst hOpEq hSbEq hSEq
  have hmP : (Eq (pkgBs.At pkg) ⋆ (Eq (cecBs.At cec) ⋆ Eq (witBs.At wit) ⋆ R)) m := by fperm hm
  have hmC : (Eq (cecBs.At cec) ⋆ (Eq (pkgBs.At pkg) ⋆ Eq (witBs.At wit) ⋆ R)) m := by fperm hm
  have hmW : (Eq (witBs.At wit) ⋆ (Eq (pkgBs.At pkg) ⋆ Eq (cecBs.At cec) ⋆ R)) m := by fperm hm
  have hAGWf := hCecWf.toAigGatesWf
  have hCMag : rdU32At cecBs 0 = cec2Magic := hCecWf.2.2.1
  have hLay := mww_layout_bounds hMww
  rcases hMww with ⟨hP12, hP64, _, _, hW40, hW64, _, _, hFnsPos, hFnsBd, hFrPos, hFrBd,
    hSlBd, hSLBd, hAxBd, _, hWLen⟩
  let nFns := (rdU32At witBs 4).toNat; let nFr := (rdU32At witBs 8).toNat
  let nSl := (rdU32At witBs 12).toNat; let nSL := (rdU32At witBs 16).toNat
  let nAux := (rdU32At witBs 20).toNat
  let metaBase := mwwSlotMetaOff nFns nFr; let slBase := mwwSlotLitsOff nFns nFr nSl
  let auxBase := mwwAuxOff nFns nFr nSl nSL
  let gSlot := slotBase + 1 + s; let outOff := mwwSlotLitOff witBs nFns nFr gSlot
  let outW := mwwSlotWidth witBs nFns nFr gSlot; let ax0 := mwwSlotAux witBs nFns nFr gSlot
  have hRet0 : Q (0#64, ()) m := hQ 0#64 (Or.inl rfl)
  have hMetaBd : metaBase + 12 * nSl ≤ witBs.length := by
    dsimp only [metaBase]; rw [hLay.2.1]; omega
  have hSlBaseLt : slBase + 4 * nSL ≤ witBs.length := by
    dsimp only [slBase]; rw [hLay.2.2.1]; omega
  have hAuxBaseLt : auxBase + 4 * nAux ≤ witBs.length := by
    dsimp only [auxBase]; rw [hLay.2.2.2.1]; omega
  have hOutFit' : outOff + outW ≤ nSL := hOutFit
  have hGSlotEq : slotBase + (1 + s) = gSlot := by omega
  have hOp16 : opOff + 16 ≤ pkgBs.length := by
    have := w2agOpBytes_ge16 (tag := (rdU32At pkgBs opOff).toNat)
      (p0 := (rdU32At pkgBs (opOff + 4)).toNat) (by omega) (by omega); omega
  have hMetaPtr : wit + (40 : BitVec 64) +
      (((rdU32At witBs 4).toBitVec.setWidth 64 + (rdU32At witBs 8).toBitVec.setWidth 64) <<< 3) =
      wit + BitVec.ofNat 64 metaBase := mww_metaBase_ptr wit (by omega)
  have hSlPtr : wit + (40 : BitVec 64) +
      (((rdU32At witBs 4).toBitVec.setWidth 64 + (rdU32At witBs 8).toBitVec.setWidth 64) <<< 3) +
      (rdU32At witBs 12).toBitVec.setWidth 64 * (12 : BitVec 64) =
      wit + BitVec.ofNat 64 slBase := by
    rw [hMetaPtr, mww_slBase_ptr wit (by dsimp only [metaBase]; rw [hLay.2.1]; omega)]
    dsimp only [metaBase, slBase]; rw [hLay.2.1, hLay.2.2.1]
  have hAuxPtr0 : wit + (40 : BitVec 64) +
      (((rdU32At witBs 4).toBitVec.setWidth 64 + (rdU32At witBs 8).toBitVec.setWidth 64) <<< 3) +
      (rdU32At witBs 12).toBitVec.setWidth 64 * (12 : BitVec 64) +
      ((rdU32At witBs 16).toBitVec.setWidth 64 <<< 2) = wit + BitVec.ofNat 64 auxBase := by
    rw [hSlPtr, mww_u32_ptr wit (by dsimp only [slBase]; rw [hLay.2.2.1]; omega)]
    dsimp only [slBase, auxBase]; rw [hLay.2.2.1, hLay.2.2.2.1]
  have hGSlotPtr : wit + (40 : BitVec 64) +
      (((rdU32At witBs 4).toBitVec.setWidth 64 + (rdU32At witBs 8).toBitVec.setWidth 64) <<< 3) +
      (BitVec.ofNat 64 slotBase + ((1 : BitVec 64) + BitVec.ofNat 64 s)) * (12 : BitVec 64) =
      wit + BitVec.ofNat 64 (metaBase + 12 * gSlot) := by
    rw [hMetaPtr, bv64_lit_add_ofNat 1 s (by omega), bv64_ofNat_add (by omega), hGSlotEq,
      mww_slotMeta_ptr wit (by omega)]
  have hSlotMetaPtr : ∀ (u : UInt32), u.toNat < 1 + s →
      wit + (40 : BitVec 64) +
        (((rdU32At witBs 4).toBitVec.setWidth 64 + (rdU32At witBs 8).toBitVec.setWidth 64) <<< 3) +
        (BitVec.ofNat 64 slotBase + u.toBitVec.setWidth 64) * (12 : BitVec 64) =
        wit + BitVec.ofNat 64 (metaBase + 12 * (slotBase + u.toNat)) := fun u hu => by
    have := u.toNat_lt
    rw [hMetaPtr, extuw_toBitVec, bv64_ofNat_add (by omega), mww_slotMeta_ptr wit (by omega)]
  have hSlotLitPtr : ∀ (k : Nat), k < 1 + s →
      wit + (40 : BitVec 64) +
        (((rdU32At witBs 4).toBitVec.setWidth 64 + (rdU32At witBs 8).toBitVec.setWidth 64) <<< 3) +
        (rdU32At witBs 12).toBitVec.setWidth 64 * (12 : BitVec 64) +
        ((rdU32At witBs (metaBase + 12 * (slotBase + k))).toBitVec.setWidth 64 <<< 2) =
        wit + BitVec.ofNat 64 (slBase + 4 * mwwSlotLitOff witBs nFns nFr (slotBase + k)) :=
    fun k hk => by
      have hpk := hPrior k hk; dsimp only [mwwSlotLitOff] at hpk
      rw [hSlPtr, mww_u32_ptr wit (by
        dsimp only [slBase, metaBase, nFns, nFr]; rw [hLay.2.2.1]; omega)]
      rfl
  dsimp only [Func.wp, mwCheckGateHiBody]; c0_hfast_nogrp_nobound
  refine wp_load_u32_eq (off := 4) rfl (by omega) hW64 hmW ?_; c0_hfast_nogrp_nobound
  refine wp_load_u32_eq (off := 8) rfl (by omega) hW64 hmW ?_; c0_hfast_nogrp_nobound
  refine wp_load_u32_eq (off := 12) rfl (by omega) hW64 hmW ?_; c0_hfast_nogrp_nobound
  refine wp_load_u32_eq (off := 16) rfl (by omega) hW64 hmW ?_; c0_hfast_nogrp_nobound
  refine wp_load_u32_eq (off := 20) rfl (by omega) hW64 hmW ?_; c0_hfast_nogrp_nobound
  refine wp_load_u32_eq (by dsimp only; exact hGSlotPtr) (by omega) hW64 hmW ?_
  c0_hfast_nogrp_nobound
  refine wp_load_u32_eq (by dsimp only; rw [hGSlotPtr, bv64_add_lit wit _ 4 (by omega)])
    (by omega) hW64 hmW ?_; c0_hfast_nogrp_nobound
  refine wp_load_u32_eq (by dsimp only; rw [hGSlotPtr, bv64_add_lit wit _ 8 (by omega)])
    (by omega) hW64 hmW ?_; c0_hfast_nogrp_nobound
  refine wp_load_u32_eq rfl (by omega) hP64 hmP ?_; c0_hfast_nogrp_nobound
  refine wp_load_u32_eq (bv64_add_lit pkg opOff 4 (by omega)) (by omega) hP64 hmP ?_
  c0_hfast_nogrp_nobound
  refine wp_load_u32_eq (bv64_add_lit pkg opOff 8 (by omega)) (by omega) hP64 hmP ?_
  c0_hfast_nogrp_nobound
  refine wp_load_u32_eq (bv64_add_lit pkg opOff 12 (by omega)) (by omega) hP64 hmP ?_
  let p0 := (rdU32At pkgBs (opOff + 4)).toNat; let p1 := (rdU32At pkgBs (opOff + 8)).toNat
  let p2 := (rdU32At pkgBs (opOff + 12)).toNat
  have hp0Lt := (rdU32At pkgBs (opOff + 4)).toNat_lt
  have hOutPtr : wit + (40 : BitVec 64) +
      (((rdU32At witBs 4).toBitVec.setWidth 64 + (rdU32At witBs 8).toBitVec.setWidth 64) <<< 3) +
      (rdU32At witBs 12).toBitVec.setWidth 64 * (12 : BitVec 64) +
      ((rdU32At witBs (metaBase + 12 * gSlot)).toBitVec.setWidth 64 <<< 2) =
      wit + BitVec.ofNat 64 (slBase + 4 * outOff) := by
    rw [hSlPtr, mww_u32_ptr wit (by
      dsimp only [outOff, mwwSlotLitOff, nFns, nFr] at hOutFit'
      dsimp only [slBase, metaBase, nFns, nFr]; rw [hLay.2.2.1]; omega)]; rfl
  have hAuxPtrOf : ∀ (_ : ax0 ≤ nAux), wit + (40 : BitVec 64) +
      (((rdU32At witBs 4).toBitVec.setWidth 64 + (rdU32At witBs 8).toBitVec.setWidth 64) <<< 3) +
      (rdU32At witBs 12).toBitVec.setWidth 64 * (12 : BitVec 64) +
      ((rdU32At witBs 16).toBitVec.setWidth 64 <<< 2) +
      ((rdU32At witBs (metaBase + 12 * gSlot + 8)).toBitVec.setWidth 64 <<< 2) =
      wit + BitVec.ofNat 64 (auxBase + 4 * ax0) := fun hax => by
    rw [hAuxPtr0, mww_u32_ptr wit (by
      dsimp only [ax0, mwwSlotAux, nFns, nFr] at hax
      dsimp only [auxBase, metaBase, nFns, nFr]; rw [hLay.2.2.2.1]; omega)]; rfl
  c0_hsplit_nobound
  · -- Case 19: ite(w=p0, c=p1, t=p2, f=p3)
    have hTag19 : (rdU32At pkgBs opOff).toNat = 19 :=
      u32_toNat_eq_of_setWidth64_lit 19 (by decide) hc
    have hOp20 : opOff + 20 ≤ pkgBs.length := by
      rw [hTag19, show w2agOpBytes 19 _ = 20 from rfl] at hOpEnd; omega
    clear hc; c0_hfast_nogrp_nobound
    refine wp_load_u32_eq (bv64_add_lit pkg opOff 16 (by omega)) (by omega) hP64 hmP ?_
    let p3 := (rdU32At pkgBs (opOff + 16)).toNat
    frecipe split_ret0; have hOutWEq : outW = p0 := u32_toNat_eq_of_setWidth64 hc; clear hc
    frecipe split_ret0; have hcLt : p1 < 1 + s := u32_lt_1add_of_mod (by omega) hc; clear hc
    frecipe split_ret0; have htLt : p2 < 1 + s := u32_lt_1add_of_mod (by omega) hc; clear hc
    frecipe split_ret0; have hfLt : p3 < 1 + s := u32_lt_1add_of_mod (by omega) hc; clear hc
    c0_hfast_nogrp_nobound
    have hPcm := hSlotMetaPtr (rdU32At pkgBs (opOff + 8)) hcLt
    have hPtm := hSlotMetaPtr (rdU32At pkgBs (opOff + 12)) htLt
    have hPfm := hSlotMetaPtr (rdU32At pkgBs (opOff + 16)) hfLt
    refine wp_load_u32_eq (by dsimp only; exact hPcm) (by omega) hW64 hmW ?_; c0_hfast_nogrp_nobound
    refine wp_load_u32_eq (by dsimp only; rw [hPcm, bv64_add_lit wit _ 4 (by omega)])
      (by omega) hW64 hmW ?_; c0_hfast_nogrp_nobound
    refine wp_load_u32_eq (by dsimp only; exact hPtm) (by omega) hW64 hmW ?_; c0_hfast_nogrp_nobound
    refine wp_load_u32_eq (by dsimp only; rw [hPtm, bv64_add_lit wit _ 4 (by omega)])
      (by omega) hW64 hmW ?_; c0_hfast_nogrp_nobound
    refine wp_load_u32_eq (by dsimp only; exact hPfm) (by omega) hW64 hmW ?_; c0_hfast_nogrp_nobound
    refine wp_load_u32_eq (by dsimp only; rw [hPfm, bv64_add_lit wit _ 4 (by omega)])
      (by omega) hW64 hmW ?_
    let cOff := mwwSlotLitOff witBs nFns nFr (slotBase + p1)
    let cW := mwwSlotWidth witBs nFns nFr (slotBase + p1)
    let tOff := mwwSlotLitOff witBs nFns nFr (slotBase + p2)
    let tW := mwwSlotWidth witBs nFns nFr (slotBase + p2)
    let fOff := mwwSlotLitOff witBs nFns nFr (slotBase + p3)
    let fW := mwwSlotWidth witBs nFns nFr (slotBase + p3)
    have hcFit : cOff + cW ≤ nSL := hPrior p1 hcLt
    have htFit : tOff + tW ≤ nSL := hPrior p2 htLt
    have hfFit : fOff + fW ≤ nSL := hPrior p3 hfLt
    frecipe split_ret0; have hcW : cW = 1 := u32_toNat_eq_of_setWidth64_lit 1 (by decide) hc
    clear hc; frecipe split_ret0; have htW : tW = p0 := u32_toNat_eq_of_setWidth64 hc; clear hc
    frecipe split_ret0; have hfW : fW = p0 := u32_toNat_eq_of_setWidth64 hc; clear hc
    frecipe split_ret0
    have haxFit : ax0 + 2 * p0 ≤ nAux := by
      have haxLt := (rdU32At witBs (metaBase + 12 * gSlot + 8)).toNat_lt
      rw [extuw_toBitVec, bv64_shl1 (by omega), BitVec.toNat_ofNat, UInt32.toNat_toBitVec,
        UInt32.toNat_toBitVec, u32_toNat_mod64, Nat.mod_eq_of_lt (by omega : 2 * p0 < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega)] at hc
      exact hc
    clear hc; c0_hsplit_nobound
    · have hp00 : p0 = 0 := u32_toNat_eq_of_setWidth64_lit 0 (by decide) hc
      c0_hfast_nogrp_nobound; refine hQ 1#64 (Or.inr ⟨rfl, fun g _ _ _ => ?_⟩)
      dsimp only [ModOpWitOk]; rw [hTag19]
      exact ⟨hOutFit, hOutBd, hOutWEq, hcLt, htLt, hfLt, hcW, htW, hfW, haxFit,
        fun _ hj => by omega⟩
    · have hp0Pos : 0 < p0 := u32_toNat_pos_of_setWidth64_ne0 hc; clear hc; c0_hfast_nogrp_nobound
      have hCPtr := hSlotLitPtr p1 hcLt; have hTPtr := hSlotLitPtr p2 htLt
      have hFPtr := hSlotLitPtr p3 hfLt; have hAuxPtr := hAuxPtrOf (by omega)
      refine wp_load_u32_eq (by dsimp only; exact hCPtr) (by omega) hW64 hmW ?_
      c0_hfast_nogrp_nobound
      let inv19 (lim : Nat) : Prop := ∀ k < lim, CheckIteRaw cecBs
        (mwwSlotLit witBs nFns nFr nSl (slotBase + (1 + s)) k)
        (mwwSlotLit witBs nFns nFr nSl (slotBase + p1) 0)
        (mwwSlotLit witBs nFns nFr nSl (slotBase + p2) k)
        (mwwSlotLit witBs nFns nFr nSl (slotBase + p3) k)
        (mwwAuxLit witBs nFns nFr nSl nSL (ax0 + 2 * k))
        (mwwAuxLit witBs nFns nFr nSl nSL (ax0 + (2 * k + 1)))
      refine wp_loop_break_group (fun () mEnd => m = mEnd ∧ inv19 p0)
        (fun rem (jv, ()) mL =>
          ∃ j : Nat, j < p0 ∧ rem = p0 - j ∧ jv = BitVec.ofNat 64 j ∧ m = mL ∧ inv19 j)
        (fun _ () mEnd ⟨hmEnd, hAll⟩ => by
          rcases hmEnd with rfl; refine hQ 1#64 (Or.inr ⟨rfl, fun g hA hSz hNd => ?_⟩)
          dsimp only [ModOpWitOk]; rw [hTag19]
          exact ⟨hOutFit, hOutBd, hOutWEq, hcLt, htLt, hfLt, hcW, htW, hfW, haxFit,
            fun k hk => checkIteRaw_to_cec_aig hCMag hA hSz hNd (hAll k hk)⟩)
        ?_ (fun _ L _ hL => hL p0 (0, ()) m ⟨0, hp0Pos, by omega, rfl, rfl, fun _ hk => nomatch hk⟩)
      rintro B L rem ⟨jv, ⟨⟩⟩ mL hB hL ⟨j, hjLt, hrem, rfl, rfl, hPrev⟩
      subst hrem; dsimp only [Blocks.get_here]; c0_hfast_nogrp_nobound
      refine wp_load_u32_eq (by dsimp only; rw [hTPtr, bv64_shl2 (by omega),
          bv64_add_ofNat wit (by omega)]) (by omega) hW64 hmW ?_; c0_hfast_nogrp_nobound
      refine wp_load_u32_eq (by dsimp only; rw [hFPtr, bv64_shl2 (by omega),
          bv64_add_ofNat wit (by omega)]) (by omega) hW64 hmW ?_; c0_hfast_nogrp_nobound
      refine wp_load_u32_eq (by dsimp only; rw [hOutPtr, bv64_shl2 (by omega),
          bv64_add_ofNat wit (by omega)]) (by omega) hW64 hmW ?_; c0_hfast_nogrp_nobound
      refine stepCall_nz hRet0 (by dsimp only [vals, Arg.val]; exact hIte _ m _ X ⟨
        cecBs, witBs, wit, auxBase + 4 * ax0 + 8 * j, _, _, hAGWf, hW64, by omega,
        by rw [hAuxPtr, bv64_shl3 (by omega), bv64_add_ofNat wit (by omega)], hmC, hmW,
        fun rc h => ⟨rfl, h⟩⟩) fun hIteJ => ?_
      exact wp_loop_inc_bv (P := inv19) (extuw_toBitVec _) hjLt (by omega) hL hB
        (forall_lt_succ hPrev (by
          rw [hGSlotEq, mwwSlotLit_eq, mwwSlotLit_eq, mwwSlotLit_eq, mwwSlotLit_eq,
            mwwAuxLit_eq, mwwAuxLit_eq]
          simpa only [Nat.mul_zero, Nat.add_zero,
            show ∀ a, a + 4 * (2 * j) = a + 8 * j by intro a; omega,
            show ∀ a, a + 4 * (2 * j + 1) = a + 8 * j + 4 by intro a; omega] using hIteJ))
  · clear hc; frecipe split_ret0
    have hge8N : 8 ≤ (rdU32At pkgBs opOff).toNat := by
      rw [UInt32.toNat_toBitVec, u32_toNat_mod64, show (8 : BitVec 64).toNat = 8 from rfl] at hc
      exact hc
    clear hc; c0_hsplit_nobound
    · -- Cases 8, 9, 10: shl/lshr/ashr(w=p0, nw=p1, a=p2, s=p3)
      have hle10N : (rdU32At pkgBs opOff).toNat ≤ 10 := u32_le_lit_of_mod (by decide) hc
      have h8910 : (rdU32At pkgBs opOff).toNat = 8 ∨ (rdU32At pkgBs opOff).toNat = 9 ∨
          (rdU32At pkgBs opOff).toNat = 10 := by omega
      have hOp20 : opOff + 20 ≤ pkgBs.length := by
        rcases h8910 with h | h | h <;> rw [h] at hOpEnd <;>
          (change opOff + 20 ≤ _ at hOpEnd; omega)
      clear hc; c0_hfast_nogrp_nobound
      refine wp_load_u32_eq (bv64_add_lit pkg opOff 16 (by omega)) (by omega) hP64 hmP ?_
      let p3 := (rdU32At pkgBs (opOff + 16)).toNat
      frecipe split_ret0; have hOutWEq : outW = p0 := u32_toNat_eq_of_setWidth64 hc; clear hc
      frecipe split_ret0
      have hp024 : p0 < 2 ^ 24 := by
        rw [UInt32.toNat_toBitVec, u32_toNat_mod64,
          show (0x1000000 : BitVec 64).toNat = 2 ^ 24 from rfl] at hc; exact hc
      clear hc; frecipe split_ret0
      have hp124 : p1 < 2 ^ 24 := by
        rw [UInt32.toNat_toBitVec, u32_toNat_mod64,
          show (0x1000000 : BitVec 64).toNat = 2 ^ 24 from rfl] at hc; exact hc
      clear hc; frecipe split_ret0; have haLt : p2 < 1 + s := u32_lt_1add_of_mod (by omega) hc
      clear hc; frecipe split_ret0; have hsLt : p3 < 1 + s := u32_lt_1add_of_mod (by omega) hc
      clear hc; c0_hfast_nogrp_nobound
      have hPam := hSlotMetaPtr (rdU32At pkgBs (opOff + 12)) haLt
      have hPsm := hSlotMetaPtr (rdU32At pkgBs (opOff + 16)) hsLt
      refine wp_load_u32_eq (by dsimp only; exact hPam) (by omega) hW64 hmW ?_
      c0_hfast_nogrp_nobound
      refine wp_load_u32_eq (by dsimp only; rw [hPam, bv64_add_lit wit _ 4 (by omega)])
        (by omega) hW64 hmW ?_; c0_hfast_nogrp_nobound
      refine wp_load_u32_eq (by dsimp only; exact hPsm) (by omega) hW64 hmW ?_
      c0_hfast_nogrp_nobound
      refine wp_load_u32_eq (by dsimp only; rw [hPsm, bv64_add_lit wit _ 4 (by omega)])
        (by omega) hW64 hmW ?_
      let aOff := mwwSlotLitOff witBs nFns nFr (slotBase + p2)
      let aW := mwwSlotWidth witBs nFns nFr (slotBase + p2)
      let sOff := mwwSlotLitOff witBs nFns nFr (slotBase + p3)
      let sW := mwwSlotWidth witBs nFns nFr (slotBase + p3)
      have haFit : aOff + aW ≤ nSL := hPrior p2 haLt
      have hsFit : sOff + sW ≤ nSL := hPrior p3 hsLt
      frecipe split_ret0; have haW : aW = p0 := u32_toNat_eq_of_setWidth64 hc; clear hc
      frecipe split_ret0; have hsW : sW = p1 := u32_toNat_eq_of_setWidth64 hc; clear hc
      have h3pLt52 : 3 * p0 * p1 < 2 ^ 52 := by
        have h1 : 3 * p0 < 3 * 2 ^ 24 := by omega
        have := Nat.mul_lt_mul_of_lt_of_lt h1 hp124; omega
      frecipe split_ret0
      have haxFit : ax0 + 3 * p1 * p0 ≤ nAux := by
        have haxLt := (rdU32At witBs (metaBase + 12 * gSlot + 8)).toNat_lt
        simp only [UInt32.toNat_toBitVec, u32_toNat_mod64] at hc
        rw [show (3 : BitVec 64).toNat = 3 from rfl, Nat.mod_eq_of_lt (by omega : p0 * 3 < 2 ^ 64),
          show p0 * 3 * p1 = 3 * p1 * p0 by
            rw [Nat.mul_comm p0 3, Nat.mul_assoc, Nat.mul_comm p0 p1, ← Nat.mul_assoc],
          Nat.mod_eq_of_lt (by rw [show 3 * p1 * p0 = 3 * p0 * p1 by
            rw [Nat.mul_assoc, Nat.mul_comm p1 p0, ← Nat.mul_assoc]]; omega)] at hc
        exact hc
      clear hc; c0_hfast_nogrp_nobound
      let kind := (rdU32At pkgBs opOff).toNat - 8
      have h12 : 12 * p0 * p1 = 4 * (3 * p1 * p0) := by
        rw [show 12 * p0 = 4 * (3 * p0) by omega, Nat.mul_assoc, Nat.mul_assoc,
          Nat.mul_comm p0 p1, ← Nat.mul_assoc]
        exact Nat.mul_assoc 4 3 (p1 * p0) |>.trans (by rw [Nat.mul_assoc])
      exact stepCall_tail (P := ModOpPost pkgBs cecBs witBs fnIdx fr slotBase s opOff) (by
        dsimp only [vals, Arg.val]
        exact hSh _ m _ X ⟨cecBs, witBs, wit, slBase + 4 * aOff, slBase + 4 * sOff,
          slBase + 4 * outOff, auxBase + 4 * ax0, p0, p1, kind, _, _, hAGWf, hW64, hp024, hp124,
          by omega, by omega, by omega, by omega, by rw [h12]; omega,
          hSlotLitPtr p2 haLt, hSlotLitPtr p3 hsLt, hOutPtr, hAuxPtrOf (by omega), by
            rw [extuw_toBitVec, extuw_toBitVec, extuw_toBitVec,
              bv64_sub_lit _ 8 (by omega) (by omega), bv64_shl_nat (n := p1) (s := 24) (by omega),
              bv64_shl_nat (n := kind) (s := 48) (by omega),
              bv64_pack_shift hp024 hp124 (by omega : kind < 3)],
          hmC, hmW, fun rc h => ⟨rfl, h.imp_right fun ⟨rfl, hsh⟩ =>
            ⟨rfl, mwShift_to_modOpPost hCMag h8910 hOutFit hOutBd hOutWEq hp024 hp124 haLt hsLt
              haW hsW haxFit hsh⟩⟩⟩) hQ
    · -- Cases 11 (eq), 12 (ult), 13 (slt)
      have hGt10N : 11 ≤ (rdU32At pkgBs opOff).toNat := by
        rw [UInt32.toNat_toBitVec, u32_toNat_mod64, show (10 : BitVec 64).toNat = 10 from rfl] at hc
        omega
      clear hc; frecipe split_ret0
      have hOutWEq : outW = 1 := u32_toNat_eq_of_setWidth64_lit 1 (by decide) hc
      clear hc; frecipe split_ret0; have haLt : p1 < 1 + s := u32_lt_1add_of_mod (by omega) hc
      clear hc; frecipe split_ret0; have hbLt : p2 < 1 + s := u32_lt_1add_of_mod (by omega) hc
      clear hc; c0_hfast_nogrp_nobound
      have hPam := hSlotMetaPtr (rdU32At pkgBs (opOff + 8)) haLt
      have hPbm := hSlotMetaPtr (rdU32At pkgBs (opOff + 12)) hbLt
      refine wp_load_u32_eq (by dsimp only; exact hPam) (by omega) hW64 hmW ?_
      c0_hfast_nogrp_nobound
      refine wp_load_u32_eq (by dsimp only; rw [hPam, bv64_add_lit wit _ 4 (by omega)])
        (by omega) hW64 hmW ?_; c0_hfast_nogrp_nobound
      refine wp_load_u32_eq (by dsimp only; exact hPbm) (by omega) hW64 hmW ?_
      c0_hfast_nogrp_nobound
      refine wp_load_u32_eq (by dsimp only; rw [hPbm, bv64_add_lit wit _ 4 (by omega)])
        (by omega) hW64 hmW ?_
      let aOff := mwwSlotLitOff witBs nFns nFr (slotBase + p1)
      let aW := mwwSlotWidth witBs nFns nFr (slotBase + p1)
      let bOff := mwwSlotLitOff witBs nFns nFr (slotBase + p2)
      let bW := mwwSlotWidth witBs nFns nFr (slotBase + p2)
      have haFit : aOff + aW ≤ nSL := hPrior p1 haLt
      have hbFit : bOff + bW ≤ nSL := hPrior p2 hbLt
      frecipe split_ret0; have haW : aW = p0 := u32_toNat_eq_of_setWidth64 hc; clear hc
      frecipe split_ret0; have hbW : bW = p0 := u32_toNat_eq_of_setWidth64 hc; clear hc
      c0_hsplit_nobound
      · -- Case 11: eq
        have hTag11 : (rdU32At pkgBs opOff).toNat = 11 :=
          u32_toNat_eq_of_setWidth64_lit 11 (by decide) hc
        clear hc; frecipe split_ret0
        have haxFit : ax0 + 4 * p0 ≤ nAux := by
          have haxLt := (rdU32At witBs (metaBase + 12 * gSlot + 8)).toNat_lt
          rw [extuw_toBitVec, bv64_shl2 (by omega), BitVec.toNat_ofNat, UInt32.toNat_toBitVec,
            UInt32.toNat_toBitVec, u32_toNat_mod64, Nat.mod_eq_of_lt (by omega : 4 * p0 < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega)] at hc
          exact hc
        exact stepCall_tail (P := ModOpPost pkgBs cecBs witBs fnIdx fr slotBase s opOff) (by
          dsimp only [vals, Arg.val]
          exact hEq _ m _ X ⟨cecBs, witBs, wit, slBase + 4 * aOff, slBase + 4 * bOff,
            slBase + 4 * outOff, auxBase + 4 * ax0, p0, _, _, hAGWf, hW64, hp0Lt,
            by omega, by omega, by omega, by omega, hSlotLitPtr p1 haLt, hSlotLitPtr p2 hbLt,
            hOutPtr, hAuxPtrOf (by omega), extuw_toBitVec _, hmC, hmW,
            fun rc h => ⟨rfl, h.imp_right fun ⟨rfl, heq⟩ =>
              ⟨rfl, mwEq_to_modOpPost hCMag hTag11 hOutFit hOutBd hOutWEq haLt hbLt haW hbW
                haxFit heq⟩⟩⟩) hQ
      · -- Cases 12 (ult) & 13 (slt)
        have hNe11 : (rdU32At pkgBs opOff).toNat ≠ 11 := fun h =>
          hc (by rw [extuw_toBitVec, h]; rfl)
        clear hc; frecipe split_ret0
        have hLe13 : (rdU32At pkgBs opOff).toNat ≤ 13 := u32_le_lit_of_mod (by decide) hc
        have h1213 : (rdU32At pkgBs opOff).toNat = 12 ∨ (rdU32At pkgBs opOff).toNat = 13 := by omega
        clear hc; frecipe split_ret0
        have haxFit : ax0 + 9 * p0 ≤ nAux := by
          have haxLt := (rdU32At witBs (metaBase + 12 * gSlot + 8)).toNat_lt
          simp only [UInt32.toNat_toBitVec, u32_toNat_mod64] at hc
          rw [show (9 : BitVec 64).toNat = 9 from rfl, Nat.mod_eq_of_lt (by omega)] at hc
          dsimp only [ax0, mwwSlotAux, nAux, metaBase] at hc ⊢; omega
        clear hc; c0_hfast_nogrp_nobound
        let isSlt : Bool := (rdU32At pkgBs opOff).toNat == 13
        have hSltBit : (rdU32At pkgBs opOff).toNat - 12 = if isSlt then 1 else 0 := by
          rcases h1213 with h | h <;> simp [isSlt, h]
        exact stepCall_tail (P := ModOpPost pkgBs cecBs witBs fnIdx fr slotBase s opOff) (by
          dsimp only [vals, Arg.val]
          exact hCmp _ m _ X ⟨cecBs, witBs, wit, slBase + 4 * aOff, slBase + 4 * bOff,
            slBase + 4 * outOff, auxBase + 4 * ax0, p0, isSlt, _, _, hAGWf, hW64, hp0Lt,
            by omega, by omega, by omega, by omega, hSlotLitPtr p1 haLt, hSlotLitPtr p2 hbLt,
            hOutPtr, hAuxPtrOf (by omega), by
              rw [extuw_toBitVec, extuw_toBitVec, bv64_shl1 (by omega),
                bv64_sub_lit _ 12 (by omega) (by omega), bv64_or_2mul_bit (by omega) (by omega),
                hSltBit],
            hmC, hmW, fun rc h => ⟨rfl, h.imp_right fun ⟨rfl, hcmp⟩ =>
              ⟨rfl, mwCmp_to_modOpPost hCMag h1213 hOutFit hOutBd hOutWEq haLt hbLt haW hbW
                haxFit hcmp⟩⟩⟩) hQ

end

end LeanQbe.T.Examples.Quartz.Backend.WordAigNative
