/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Backend.WordAigNative.ModProofsOps
import LeanQbe.T.Logic.BytesUnaligned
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

/-! ## 2. `mw_check_gate_lo` WP Proof (`and`, `or`, `xor`, `add`, `sub`, `mul`) -/

private theorem mwCheckGateLo_wp_2_4 (Γ : Env)
    (hAnd : ∀ xs m Q X, waCheckAndSpec xs m Q X →
      Γ "wa_check_and" [i64, i32, i32, i32] [i64] xs m Q X)
    (hXor : ∀ xs m Q X, waCheckXorSpec xs m Q X →
      Γ "wa_check_xor" [i64, i32, i32, i32, i32, i32] [i64] xs m Q X)
    (_hAddSub : ∀ xs m Q X, waCheckAddSubSpec xs m Q X →
      Γ "wa_check_addsub" [i64, i64, i64, i64, i64, i64] [i64] xs m Q X)
    (_hMul : ∀ xs m Q X, waCheckMulSpec xs m Q X →
      Γ "wa_check_mul" [i64, i64, i64, i64, i64, i64] [i64] xs m Q X) :
    ∀ xs m Q X, mwCheckGateSpec 2 4 xs m Q X → Func.wp Γ mwCheckGateLoBody xs m Q X := by
  rintro ⟨pkg, cec, wit, opOffV, slotBaseV, sV, ⟨⟩⟩ m Q X
    ⟨pkgBs, cecBs, witBs, fnIdx, fr, slotBase, s, opOff, R, hCecWf, hMww, hSlLt, hTagLo, hTagHi,
      hOpEnd, hOutFit, hOutBd, hPrior, hOpEq, hSbEq, hSEq, hm, hQ⟩
  subst hOpEq hSbEq hSEq
  have hmP : (Eq (pkgBs.At pkg) ⋆ (Eq (cecBs.At cec) ⋆ Eq (witBs.At wit) ⋆ R)) m := sep_ac hm
  have hmC : (Eq (cecBs.At cec) ⋆ (Eq (pkgBs.At pkg) ⋆ Eq (witBs.At wit) ⋆ R)) m := sep_ac hm
  have hmW : (Eq (witBs.At wit) ⋆ (Eq (pkgBs.At pkg) ⋆ Eq (cecBs.At cec) ⋆ R)) m := sep_ac hm
  have hAGWf := hCecWf.toAigGatesWf
  have hCMag : rdU32At cecBs 0 = cec2Magic := hCecWf.2.2.1
  have hLay := mww_layout_bounds hMww
  rcases hMww with ⟨hP12, hP64, _, _, hW40, hW64, _, _, hFnsPos, hFnsBd, hFrPos, hFrBd,
    hSlBd, hSLBd, hAxBd, _, hWLen⟩
  let nFns := (rdU32At witBs 4).toNat; let nFr := (rdU32At witBs 8).toNat
  let nSl := (rdU32At witBs 12).toNat; let nSL := (rdU32At witBs 16).toNat
  let nAux := (rdU32At witBs 20).toNat
  let metaBase := mwwSlotMetaOff nFns nFr
  let slBase := mwwSlotLitsOff nFns nFr nSl
  let auxBase := mwwAuxOff nFns nFr nSl nSL
  let gSlot := slotBase + 1 + s
  let outOff := mwwSlotLitOff witBs nFns nFr gSlot
  let outW := mwwSlotWidth witBs nFns nFr gSlot
  let ax0 := mwwSlotAux witBs nFns nFr gSlot
  have hRet0 : Q (0#64, ()) m := hQ 0#64 (Or.inl rfl)
  have hMetaEq : 40 + 8 * (nFns + nFr) = metaBase := hLay.2.1.symm
  have hSlEq : metaBase + 12 * nSl = slBase := by
    dsimp only [metaBase, slBase]; rw [hLay.2.1, hLay.2.2.1]
  have hAuxEq : slBase + 4 * nSL = auxBase := by
    dsimp only [slBase, auxBase]; rw [hLay.2.2.1, hLay.2.2.2.1]
  have hSlBaseLt : slBase + 4 * nSL ≤ witBs.length := by
    dsimp only [slBase]; rw [hLay.2.2.1]; omega
  have hAuxBaseLt : auxBase + 4 * nAux ≤ witBs.length := by
    dsimp only [auxBase]; rw [hLay.2.2.2.1]; omega
  have hOutFit' : outOff + outW ≤ nSL := hOutFit
  have hGSlotEq : slotBase + (1 + s) = gSlot := by omega
  have hOp16 : opOff + 16 ≤ pkgBs.length := by
    have : (rdU32At pkgBs opOff).toNat = 2 ∨ (rdU32At pkgBs opOff).toNat = 3 ∨
        (rdU32At pkgBs opOff).toNat = 4 ∨ (rdU32At pkgBs opOff).toNat = 5 ∨
        (rdU32At pkgBs opOff).toNat = 6 ∨ (rdU32At pkgBs opOff).toNat = 7 := by omega
    rcases this with h | h | h | h | h | h <;> rw [h] at hOpEnd <;>
      simp only [w2agOpBytes] at hOpEnd <;> omega
  have houtOffLt : outOff < 2 ^ 32 := (rdU32At witBs (metaBase + 12 * gSlot)).toNat_lt
  have houtWLt : outW < 2 ^ 32 := (rdU32At witBs (metaBase + 12 * gSlot + 4)).toNat_lt
  have hax0Lt : ax0 < 2 ^ 32 := (rdU32At witBs (metaBase + 12 * gSlot + 8)).toNat_lt
  dsimp only [Func.wp, mwCheckGateLoBody]; wa_step_straight
  refine ⟨_, loadVal_u32_At (off := 4) (by omega) hW64 hmW, ?_⟩
  refine ⟨_, loadVal_u32_At (off := 8) (by omega) hW64 hmW, ?_⟩
  refine ⟨_, loadVal_u32_At (off := 12) (by omega) hW64 hmW, ?_⟩
  refine ⟨_, loadVal_u32_At (off := 16) (by omega) hW64 hmW, ?_⟩
  refine ⟨_, loadVal_u32_At (off := 20) (by omega) hW64 hmW, ?_⟩
  simp only [extuw_toBitVec]
  rw [bv64_ofNat_add (by omega : nFns + nFr < 2 ^ 64),
    bv64_8mul_toNat (by omega : nFns + nFr < 2 ^ 64),
    bv64_lit_add wit 40 (8 * (nFns + nFr)) (by omega), hMetaEq,
    bv64_mul_lit nSl 12 (by omega) (by omega) (by decide), show nSl * 12 = 12 * nSl by omega,
    bv64_add_ofNat wit (by omega : metaBase + 12 * nSl < 2 ^ 64), hSlEq,
    show (BitVec.ofNat 64 nSL <<< 2) = BitVec.ofNat 64 (4 * nSL) by
      simpa [Nat.mul_comm] using bv64_shl_nat (n := nSL) (s := 2) (by omega),
    bv64_add_ofNat wit (by omega : slBase + 4 * nSL < 2 ^ 64), hAuxEq,
    bv64_lit_add_ofNat 1 s (by omega), bv64_ofNat_add (by omega : slotBase + (1 + s) < 2 ^ 64),
    hGSlotEq, bv64_mul_lit gSlot 12 (by omega) (by omega) (by decide),
    show gSlot * 12 = 12 * gSlot by omega,
    bv64_add_ofNat wit (by omega : metaBase + 12 * gSlot < 2 ^ 64)]
  refine ⟨_, loadVal_u32_At (off := metaBase + 12 * gSlot) (by omega) hW64 hmW, ?_⟩
  rw [bv64_add_lit wit (metaBase + 12 * gSlot) 4 (by omega)]
  refine ⟨_, loadVal_u32_At (off := metaBase + 12 * gSlot + 4) (by omega) hW64 hmW, ?_⟩
  rw [bv64_add_lit wit (metaBase + 12 * gSlot) 8 (by omega)]
  refine ⟨_, loadVal_u32_At (off := metaBase + 12 * gSlot + 8) (by omega) hW64 hmW, ?_⟩
  refine ⟨_, loadVal_u32_At (off := opOff) (by omega) hP64 hmP, ?_⟩
  rw [bv64_add_lit pkg opOff 4 (by omega)]
  refine ⟨_, loadVal_u32_At (off := opOff + 4) (by omega) hP64 hmP, ?_⟩
  rw [bv64_add_lit pkg opOff 8 (by omega)]
  refine ⟨_, loadVal_u32_At (off := opOff + 8) (by omega) hP64 hmP, ?_⟩
  rw [bv64_add_lit pkg opOff 12 (by omega)]
  refine ⟨_, loadVal_u32_At (off := opOff + 12) (by omega) hP64 hmP, ?_⟩
  simp only [extuw_toBitVec]
  let p0 := (rdU32At pkgBs (opOff + 4)).toNat
  let p1 := (rdU32At pkgBs (opOff + 8)).toNat
  let p2 := (rdU32At pkgBs (opOff + 12)).toNat
  have hp0Lt : p0 < 2 ^ 32 := (rdU32At pkgBs (opOff + 4)).toNat_lt
  have hp1Lt : p1 < 2 ^ 32 := (rdU32At pkgBs (opOff + 8)).toNat_lt
  have hp2Lt : p2 < 2 ^ 32 := (rdU32At pkgBs (opOff + 12)).toNat_lt
  have houtOffEq : (rdU32At witBs (metaBase + 12 * gSlot)).toNat = outOff := rfl
  have hax0Eq : (rdU32At witBs (metaBase + 12 * gSlot + 8)).toNat = ax0 := rfl
  rw [bv64_lit_ule (by decide) (by omega)]
  refine wp_jnz_split (fun _ => ?_) (fun _ => by t_wp_unfold; exact hRet0)
  wa_step_straight
  refine wp_jnz_eq_split (fun hWEq => ?_) (fun _ => by t_wp_unfold; exact hRet0)
  have hOutWEq : outW = p0 := (bv64_ofNat_eq_iff (by omega) (by omega)).mp hWEq
  wa_step_straight; rw [bv64_ult_ofNat (by omega) (by omega)]
  refine wp_jnz_split (fun hALt => ?_) (fun _ => by t_wp_unfold; exact hRet0)
  have haLt : p1 < 1 + s := of_decide_eq_true hALt
  wa_step_straight; rw [bv64_ult_ofNat (by omega) (by omega)]
  refine wp_jnz_split (fun hBLt => ?_) (fun _ => by t_wp_unfold; exact hRet0)
  have hbLt : p2 < 1 + s := of_decide_eq_true hBLt
  wa_step_straight
  rw [bv64_ofNat_add (by omega : slotBase + p1 < 2 ^ 64),
    bv64_mul_lit (slotBase + p1) 12 (by omega) (by omega) (by decide),
    show (slotBase + p1) * 12 = 12 * (slotBase + p1) by omega,
    bv64_add_ofNat wit (by omega : metaBase + 12 * (slotBase + p1) < 2 ^ 64)]
  refine ⟨_, loadVal_u32_At (off := metaBase + 12 * (slotBase + p1)) (by omega) hW64 hmW, ?_⟩
  rw [bv64_add_lit wit (metaBase + 12 * (slotBase + p1)) 4 (by omega)]
  refine ⟨_, loadVal_u32_At (off := metaBase + 12 * (slotBase + p1) + 4) (by omega) hW64 hmW, ?_⟩
  rw [bv64_ofNat_add (by omega : slotBase + p2 < 2 ^ 64),
    bv64_mul_lit (slotBase + p2) 12 (by omega) (by omega) (by decide),
    show (slotBase + p2) * 12 = 12 * (slotBase + p2) by omega,
    bv64_add_ofNat wit (by omega : metaBase + 12 * (slotBase + p2) < 2 ^ 64)]
  refine ⟨_, loadVal_u32_At (off := metaBase + 12 * (slotBase + p2)) (by omega) hW64 hmW, ?_⟩
  rw [bv64_add_lit wit (metaBase + 12 * (slotBase + p2)) 4 (by omega)]
  refine ⟨_, loadVal_u32_At (off := metaBase + 12 * (slotBase + p2) + 4) (by omega) hW64 hmW, ?_⟩
  simp only [extuw_toBitVec]
  let aOff := mwwSlotLitOff witBs nFns nFr (slotBase + p1)
  let aW := mwwSlotWidth witBs nFns nFr (slotBase + p1)
  let bOff := mwwSlotLitOff witBs nFns nFr (slotBase + p2)
  let bW := mwwSlotWidth witBs nFns nFr (slotBase + p2)
  have haFit : aOff + aW ≤ nSL := hPrior p1 haLt
  have hbFit : bOff + bW ≤ nSL := hPrior p2 hbLt
  have haWLt : aW < 2 ^ 32 := (rdU32At witBs (metaBase + 12 * (slotBase + p1) + 4)).toNat_lt
  have hbWLt : bW < 2 ^ 32 := (rdU32At witBs (metaBase + 12 * (slotBase + p2) + 4)).toNat_lt
  refine wp_jnz_eq_split (fun hAW => ?_) (fun _ => by t_wp_unfold; exact hRet0)
  have haW : aW = p0 := (bv64_ofNat_eq_iff (by omega) (by omega)).mp hAW
  wa_step_straight
  refine wp_jnz_eq_split (fun hBW => ?_) (fun _ => by t_wp_unfold; exact hRet0)
  have hbW : bW = p0 := (bv64_ofNat_eq_iff (by omega) (by omega)).mp hBW
  wa_step_straight
  have haOffEq : (rdU32At witBs (metaBase + 12 * (slotBase + p1))).toNat = aOff := rfl
  have hbOffEq : (rdU32At witBs (metaBase + 12 * (slotBase + p2))).toNat = bOff := rfl
  rw [houtOffEq, haOffEq, hbOffEq, hax0Eq,
    show (BitVec.ofNat 64 outOff <<< 2) = BitVec.ofNat 64 (4 * outOff) by
      simpa [Nat.mul_comm] using bv64_shl_nat (n := outOff) (s := 2) (by omega),
    bv64_add_ofNat wit (by omega : slBase + 4 * outOff < 2 ^ 64),
    show (BitVec.ofNat 64 aOff <<< 2) = BitVec.ofNat 64 (4 * aOff) by
      simpa [Nat.mul_comm] using bv64_shl_nat (n := aOff) (s := 2) (by omega),
    bv64_add_ofNat wit (by omega : slBase + 4 * aOff < 2 ^ 64),
    show (BitVec.ofNat 64 bOff <<< 2) = BitVec.ofNat 64 (4 * bOff) by
      simpa [Nat.mul_comm] using bv64_shl_nat (n := bOff) (s := 2) (by omega),
    bv64_add_ofNat wit (by omega : slBase + 4 * bOff < 2 ^ 64)]
  refine wp_jnz_eq_split (fun hT2 => ?_) (fun hNe2 => ?_)
  · -- Case 2: and
    have hTag2 : (rdU32At pkgBs opOff).toNat = 2 :=
      (bv64_ofNat_eq_iff (by omega) (by decide)).mp hT2
    wa_step_straight
    refine wp_jnz_eq_split (fun hW0 => ?_) (fun hWNe => ?_)
    · have hp00 : p0 = 0 := (bv64_ofNat_eq_iff (by omega) (by decide)).mp hW0
      t_wp_unfold; refine hQ 1#64 (Or.inr ⟨rfl, fun g _ _ _ => ?_⟩)
      dsimp only [ModOpWitOk]; rw [hTag2]
      exact ⟨hOutFit, hOutBd, hOutWEq, haLt, hbLt, haW, hbW, fun j hj => by omega⟩
    · have hp0Pos : 0 < p0 := by
        have : p0 ≠ 0 := fun h => hWNe (by dsimp only [p0] at h; rw [h]; rfl); omega
      refine wp_loop_break_group
        (fun () mEnd => m = mEnd ∧ ModOpPost pkgBs cecBs witBs fnIdx fr slotBase s opOff)
        (fun rem (jv, ()) mL =>
          ∃ j : Nat, j < p0 ∧ rem = p0 - j ∧ jv = BitVec.ofNat 64 j ∧ m = mL ∧
          ∀ k < j, CheckAndRaw cecBs
            (mwwSlotLit witBs nFns nFr nSl (slotBase + (1 + s)) k)
            (mwwSlotLit witBs nFns nFr nSl (slotBase + p1) k)
            (mwwSlotLit witBs nFns nFr nSl (slotBase + p2) k))
        (fun _ () mEnd ⟨hmEnd, hPost⟩ => by
          rcases hmEnd with rfl; dsimp only [Blocks.get_here]; t_wp_unfold
          exact hQ 1#64 (Or.inr ⟨rfl, hPost⟩))
        ?_
        (fun _ L _ hL => by
          t_wp_unfold;
            exact hL p0 (0, ()) m ⟨0, hp0Pos, by omega, rfl, rfl, fun _ hk => nomatch hk⟩)
      rintro B L rem ⟨jv, ⟨⟩⟩ mL hB hL ⟨j, hjLt, hrem, rfl, rfl, hPrev⟩
      dsimp only [Blocks.get_here]; wa_step_straight
      rw [show (BitVec.ofNat 64 j <<< 2) = BitVec.ofNat 64 (4 * j) by
          simpa [Nat.mul_comm] using bv64_shl_nat (n := j) (s := 2) (by omega),
        bv64_add_ofNat wit (by omega : slBase + 4 * aOff + 4 * j < 2 ^ 64)]
      refine ⟨_, loadVal_u32_At (off := slBase + 4 * aOff + 4 * j) (by omega) hW64 hmW, ?_⟩
      rw [bv64_add_ofNat wit (by omega : slBase + 4 * bOff + 4 * j < 2 ^ 64)]
      refine ⟨_, loadVal_u32_At (off := slBase + 4 * bOff + 4 * j) (by omega) hW64 hmW, ?_⟩
      rw [bv64_add_ofNat wit (by omega : slBase + 4 * outOff + 4 * j < 2 ^ 64)]
      refine ⟨_, loadVal_u32_At (off := slBase + 4 * outOff + 4 * j) (by omega) hW64 hmW, ?_⟩
      refine stepCall (fun (rc, ()) m1 => m = m1 ∧ (rc = 0#64 ∨ (rc = 1#64 ∧
          CheckAndRaw cecBs
            (mwwSlotLit witBs nFns nFr nSl (slotBase + (1 + s)) j)
            (mwwSlotLit witBs nFns nFr nSl (slotBase + p1) j)
            (mwwSlotLit witBs nFns nFr nSl (slotBase + p2) j))))
        (hAnd (cec, _, _, _, ()) m _ X ⟨cecBs, _, hAGWf, hmC, fun rc h => ⟨rfl, by
          rcases h with rfl | ⟨rfl, hc⟩
          · exact Or.inl rfl
          · right; refine ⟨rfl, ?_⟩
            change CheckAndRaw cecBs (rdU32At witBs (slBase + 4 * (mwwSlotLitOff witBs nFns nFr
              (slotBase + (1 + s)) + j)))
              (rdU32At witBs (slBase + 4 * (aOff + j))) (rdU32At witBs (slBase + 4 * (bOff + j)))
            rw [hGSlotEq, show slBase + 4 * (outOff + j) = slBase + 4 * outOff + 4 * j by omega,
              show slBase + 4 * (aOff + j) = slBase + 4 * aOff + 4 * j by omega,
              show slBase + 4 * (bOff + j) = slBase + 4 * bOff + 4 * j by omega]
            exact hc⟩⟩)
        fun ⟨rc1, ⟨⟩⟩ m1 ⟨hm1, hrc1⟩ => ?_
      rcases hm1 with rfl; wa_step_straight
      rcases hrc1 with rfl | ⟨rfl, hc⟩
      · refine wp_jnz_eq_split (fun _ => by t_wp_unfold; exact hRet0) (fun h => absurd rfl h)
      · refine wp_jnz_eq_split (fun h => absurd h (by decide)) (fun _ => ?_)
        wa_step_straight
        rw [bv64_ofNat_add_lit j 1 (by omega), bv64_ult_ofNat (by omega) (by omega)]
        refine wp_jnz_split (fun hMore => ?_) (fun hDone => ?_)
        · exact hL (p0 - (j + 1)) _ m (by omega)
            ⟨j + 1, of_decide_eq_true hMore, rfl, rfl, rfl, fun k hk => by
              by_cases hkj : k < j
              · exact hPrev k hkj
              · have hkj' : k = j := by omega
                subst hkj'; exact hc⟩
        · have hjEnd : j + 1 = p0 := by have := of_decide_eq_false hDone; omega
          refine hB () m ⟨rfl, fun g hA hSz hNd => ?_⟩
          dsimp only [ModOpWitOk]; rw [hTag2]
          exact ⟨hOutFit, hOutBd, hOutWEq, haLt, hbLt, haW, hbW, fun k hk =>
            checkAndRaw_to_cec_aig hCMag hA hSz hNd (by
              by_cases hkj : k < j
              · exact hPrev k hkj
              · have hkj' : k = j := by omega
                subst hkj'; exact hc)⟩
  · wa_step_straight
    refine wp_jnz_eq_split (fun hT3 => ?_) (fun hNe3 => ?_)
    · -- Case 3: or
      have hTag3 : (rdU32At pkgBs opOff).toNat = 3 :=
        (bv64_ofNat_eq_iff (by omega) (by decide)).mp hT3
      wa_step_straight
      refine wp_jnz_eq_split (fun hW0 => ?_) (fun hWNe => ?_)
      · have hp00 : p0 = 0 := (bv64_ofNat_eq_iff (by omega) (by decide)).mp hW0
        t_wp_unfold; refine hQ 1#64 (Or.inr ⟨rfl, fun g _ _ _ => ?_⟩)
        dsimp only [ModOpWitOk]; rw [hTag3]
        exact ⟨hOutFit, hOutBd, hOutWEq, haLt, hbLt, haW, hbW, fun j hj => by omega⟩
      · have hp0Pos : 0 < p0 := by
          have : p0 ≠ 0 := fun h => hWNe (by dsimp only [p0] at h; rw [h]; rfl); omega
        refine wp_loop_break_group
          (fun () mEnd => m = mEnd ∧ ModOpPost pkgBs cecBs witBs fnIdx fr slotBase s opOff)
          (fun rem (jv, ()) mL =>
            ∃ j : Nat, j < p0 ∧ rem = p0 - j ∧ jv = BitVec.ofNat 64 j ∧ m = mL ∧
            ∀ k < j, CheckOrRaw cecBs
              (mwwSlotLit witBs nFns nFr nSl (slotBase + (1 + s)) k)
              (mwwSlotLit witBs nFns nFr nSl (slotBase + p1) k)
              (mwwSlotLit witBs nFns nFr nSl (slotBase + p2) k))
          (fun _ () mEnd ⟨hmEnd, hPost⟩ => by
            rcases hmEnd with rfl; dsimp only [Blocks.get_here]; t_wp_unfold
            exact hQ 1#64 (Or.inr ⟨rfl, hPost⟩))
          ?_
          (fun _ L _ hL => by
            t_wp_unfold;
              exact hL p0 (0, ()) m ⟨0, hp0Pos, by omega, rfl, rfl, fun _ hk => nomatch hk⟩)
        rintro B L rem ⟨jv, ⟨⟩⟩ mL hB hL ⟨j, hjLt, hrem, rfl, rfl, hPrev⟩
        dsimp only [Blocks.get_here]; wa_step_straight
        rw [show (BitVec.ofNat 64 j <<< 2) = BitVec.ofNat 64 (4 * j) by
            simpa [Nat.mul_comm] using bv64_shl_nat (n := j) (s := 2) (by omega),
          bv64_add_ofNat wit (by omega : slBase + 4 * aOff + 4 * j < 2 ^ 64)]
        refine ⟨_, loadVal_u32_At (off := slBase + 4 * aOff + 4 * j) (by omega) hW64 hmW, ?_⟩
        rw [bv64_add_ofNat wit (by omega : slBase + 4 * bOff + 4 * j < 2 ^ 64)]
        refine ⟨_, loadVal_u32_At (off := slBase + 4 * bOff + 4 * j) (by omega) hW64 hmW, ?_⟩
        rw [bv64_add_ofNat wit (by omega : slBase + 4 * outOff + 4 * j < 2 ^ 64)]
        refine ⟨_, loadVal_u32_At (off := slBase + 4 * outOff + 4 * j) (by omega) hW64 hmW, ?_⟩
        refine stepCall (fun (rc, ()) m1 => m = m1 ∧ (rc = 0#64 ∨ (rc = 1#64 ∧
            CheckOrRaw cecBs
              (mwwSlotLit witBs nFns nFr nSl (slotBase + (1 + s)) j)
              (mwwSlotLit witBs nFns nFr nSl (slotBase + p1) j)
              (mwwSlotLit witBs nFns nFr nSl (slotBase + p2) j))))
          (hAnd (cec, _, _, _, ()) m _ X ⟨cecBs, _, hAGWf, hmC, fun rc h => ⟨rfl, by
            rcases h with rfl | ⟨rfl, hc⟩
            · exact Or.inl rfl
            · right; refine ⟨rfl, ?_⟩
              change CheckAndRaw cecBs
                (rdU32At witBs (slBase + 4 * (mwwSlotLitOff witBs nFns nFr (slotBase +
                  (1 + s)) + j)) ^^^ 1)
                (rdU32At witBs (slBase + 4 * (aOff + j)) ^^^ 1)
                (rdU32At witBs (slBase + 4 * (bOff + j)) ^^^ 1)
              rw [hGSlotEq, show slBase + 4 * (outOff + j) = slBase + 4 * outOff + 4 * j by omega,
                show slBase + 4 * (aOff + j) = slBase + 4 * aOff + 4 * j by omega,
                show slBase + 4 * (bOff + j) = slBase + 4 * bOff + 4 * j by omega]
              exact hc⟩⟩)
          fun ⟨rc1, ⟨⟩⟩ m1 ⟨hm1, hrc1⟩ => ?_
        rcases hm1 with rfl; wa_step_straight
        rcases hrc1 with rfl | ⟨rfl, hc⟩
        · refine wp_jnz_eq_split (fun _ => by t_wp_unfold; exact hRet0) (fun h => absurd rfl h)
        · refine wp_jnz_eq_split (fun h => absurd h (by decide)) (fun _ => ?_)
          wa_step_straight
          rw [bv64_ofNat_add_lit j 1 (by omega), bv64_ult_ofNat (by omega) (by omega)]
          refine wp_jnz_split (fun hMore => ?_) (fun hDone => ?_)
          · exact hL (p0 - (j + 1)) _ m (by omega)
              ⟨j + 1, of_decide_eq_true hMore, rfl, rfl, rfl, fun k hk => by
                by_cases hkj : k < j
                · exact hPrev k hkj
                · have hkj' : k = j := by omega
                  subst hkj'; exact hc⟩
          · have hjEnd : j + 1 = p0 := by have := of_decide_eq_false hDone; omega
            refine hB () m ⟨rfl, fun g hA hSz hNd => ?_⟩
            dsimp only [ModOpWitOk]; rw [hTag3]
            exact ⟨hOutFit, hOutBd, hOutWEq, haLt, hbLt, haW, hbW, fun k hk =>
              checkOrRaw_to_cec_aig hCMag hA hSz hNd (by
                by_cases hkj : k < j
                · exact hPrev k hkj
                · have hkj' : k = j := by omega
                  subst hkj'; exact hc)⟩
    · wa_step_straight
      refine wp_jnz_eq_split (fun hT4 => ?_) (fun hNe4 => ?_)
      · -- Case 4: xor
        have hTag4 : (rdU32At pkgBs opOff).toNat = 4 :=
          (bv64_ofNat_eq_iff (by omega) (by decide)).mp hT4
        wa_step_straight
        rw [show (BitVec.ofNat 64 p0 <<< 1) = BitVec.ofNat 64 (2 * p0) by
            simpa [Nat.mul_comm] using bv64_shl_nat (n := p0) (s := 1) (by omega),
          bv64_ofNat_add (by omega : ax0 + 2 * p0 < 2 ^ 64),
          bv64_ule_ofNat (by omega) (by omega)]
        refine wp_jnz_split (fun hAxOk => ?_) (fun _ => by t_wp_unfold; exact hRet0)
        have haxFit : ax0 + 2 * p0 ≤ nAux := of_decide_eq_true hAxOk
        wa_step_straight
        refine wp_jnz_eq_split (fun hW0 => ?_) (fun hWNe => ?_)
        · have hp00 : p0 = 0 := (bv64_ofNat_eq_iff (by omega) (by decide)).mp hW0
          t_wp_unfold; refine hQ 1#64 (Or.inr ⟨rfl, fun g _ _ _ => ?_⟩)
          dsimp only [ModOpWitOk]; rw [hTag4]
          exact ⟨hOutFit, hOutBd, hOutWEq, haLt, hbLt, haW, hbW, haxFit, fun j hj => by omega⟩
        · have hp0Pos : 0 < p0 := by
            have : p0 ≠ 0 := fun h => hWNe (by dsimp only [p0] at h; rw [h]; rfl); omega
          rw [show (BitVec.ofNat 64 ax0 <<< 2) = BitVec.ofNat 64 (4 * ax0) by
              simpa [Nat.mul_comm] using bv64_shl_nat (n := ax0) (s := 2) (by omega),
            bv64_add_ofNat wit (by omega : auxBase + 4 * ax0 < 2 ^ 64)]
          refine wp_loop_break_group
            (fun () mEnd => m = mEnd ∧ ModOpPost pkgBs cecBs witBs fnIdx fr slotBase s opOff)
            (fun rem (jv, ()) mL =>
              ∃ j : Nat, j < p0 ∧ rem = p0 - j ∧ jv = BitVec.ofNat 64 j ∧ m = mL ∧
              ∀ k < j, CheckXorRaw cecBs
                (mwwSlotLit witBs nFns nFr nSl (slotBase + (1 + s)) k)
                (mwwSlotLit witBs nFns nFr nSl (slotBase + p1) k)
                (mwwSlotLit witBs nFns nFr nSl (slotBase + p2) k)
                (mwwAuxLit witBs nFns nFr nSl nSL (ax0 + 2 * k))
                (mwwAuxLit witBs nFns nFr nSl nSL (ax0 + (2 * k + 1))))
            (fun _ () mEnd ⟨hmEnd, hPost⟩ => by
              rcases hmEnd with rfl; dsimp only [Blocks.get_here]; t_wp_unfold
              exact hQ 1#64 (Or.inr ⟨rfl, hPost⟩))
            ?_
            (fun _ L _ hL => by
              t_wp_unfold;
                exact hL p0 (0, ()) m ⟨0, hp0Pos, by omega, rfl, rfl, fun _ hk => nomatch hk⟩)
          rintro B L rem ⟨jv, ⟨⟩⟩ mL hB hL ⟨j, hjLt, hrem, rfl, rfl, hPrev⟩
          dsimp only [Blocks.get_here]; wa_step_straight
          rw [show (BitVec.ofNat 64 j <<< 2) = BitVec.ofNat 64 (4 * j) by
              simpa [Nat.mul_comm] using bv64_shl_nat (n := j) (s := 2) (by omega),
            bv64_add_ofNat wit (by omega : slBase + 4 * aOff + 4 * j < 2 ^ 64)]
          refine ⟨_, loadVal_u32_At (off := slBase + 4 * aOff + 4 * j) (by omega) hW64 hmW, ?_⟩
          rw [bv64_add_ofNat wit (by omega : slBase + 4 * bOff + 4 * j < 2 ^ 64)]
          refine ⟨_, loadVal_u32_At (off := slBase + 4 * bOff + 4 * j) (by omega) hW64 hmW, ?_⟩
          rw [bv64_add_ofNat wit (by omega : slBase + 4 * outOff + 4 * j < 2 ^ 64)]
          refine ⟨_, loadVal_u32_At (off := slBase + 4 * outOff + 4 * j) (by omega) hW64 hmW, ?_⟩
          rw [bv64_8mul_toNat (by omega : j < 2 ^ 64),
            bv64_add_ofNat wit (by omega : auxBase + 4 * ax0 + 8 * j < 2 ^ 64)]
          refine ⟨_, loadVal_u32_At (off := auxBase + 4 * ax0 + 8 * j) (by omega) hW64 hmW, ?_⟩
          rw [bv64_add_lit wit (auxBase + 4 * ax0 + 8 * j) 4 (by omega)]
          refine ⟨_, loadVal_u32_At (off := auxBase + 4 * ax0 + 8 * j + 4) (by omega) hW64 hmW, ?_⟩
          refine stepCall (fun (rc, ()) m1 => m = m1 ∧ (rc = 0#64 ∨ (rc = 1#64 ∧
              CheckXorRaw cecBs
                (mwwSlotLit witBs nFns nFr nSl (slotBase + (1 + s)) j)
                (mwwSlotLit witBs nFns nFr nSl (slotBase + p1) j)
                (mwwSlotLit witBs nFns nFr nSl (slotBase + p2) j)
                (mwwAuxLit witBs nFns nFr nSl nSL (ax0 + 2 * j))
                (mwwAuxLit witBs nFns nFr nSl nSL (ax0 + (2 * j + 1))))))
            (hXor (cec, _, _, _, _, _, ()) m _ X ⟨cecBs, _, hAGWf, hmC, fun rc h => ⟨rfl, by
              rcases h with rfl | ⟨rfl, hc⟩
              · exact Or.inl rfl
              · right; refine ⟨rfl, ?_⟩
                change CheckXorRaw cecBs
                  (rdU32At witBs (slBase + 4 * (mwwSlotLitOff witBs nFns nFr (slotBase +
                    (1 + s)) + j)))
                  (rdU32At witBs (slBase + 4 * (aOff + j)))
                  (rdU32At witBs (slBase + 4 * (bOff + j)))
                  (rdU32At witBs (auxBase + 4 * (ax0 + 2 * j)))
                  (rdU32At witBs (auxBase + 4 * (ax0 + (2 * j + 1))))
                rw [hGSlotEq, show slBase + 4 * (outOff + j) = slBase + 4 * outOff + 4 * j by omega,
                  show slBase + 4 * (aOff + j) = slBase + 4 * aOff + 4 * j by omega,
                  show slBase + 4 * (bOff + j) = slBase + 4 * bOff + 4 * j by omega,
                  show auxBase + 4 * (ax0 + 2 * j) = auxBase + 4 * ax0 + 8 * j by omega,
                  show auxBase + 4 * (ax0 + (2 * j + 1)) = auxBase + 4 * ax0 + 8 * j + 4 by omega]
                exact hc⟩⟩)
            fun ⟨rc1, ⟨⟩⟩ m1 ⟨hm1, hrc1⟩ => ?_
          rcases hm1 with rfl; wa_step_straight
          rcases hrc1 with rfl | ⟨rfl, hc⟩
          · refine wp_jnz_eq_split (fun _ => by t_wp_unfold; exact hRet0) (fun h => absurd rfl h)
          · refine wp_jnz_eq_split (fun h => absurd h (by decide)) (fun _ => ?_)
            wa_step_straight
            rw [bv64_ofNat_add_lit j 1 (by omega), bv64_ult_ofNat (by omega) (by omega)]
            refine wp_jnz_split (fun hMore => ?_) (fun hDone => ?_)
            · exact hL (p0 - (j + 1)) _ m (by omega)
                ⟨j + 1, of_decide_eq_true hMore, rfl, rfl, rfl, fun k hk => by
                  by_cases hkj : k < j
                  · exact hPrev k hkj
                  · have hkj' : k = j := by omega
                    subst hkj'; exact hc⟩
            · have hjEnd : j + 1 = p0 := by have := of_decide_eq_false hDone; omega
              refine hB () m ⟨rfl, fun g hA hSz hNd => ?_⟩
              dsimp only [ModOpWitOk]; rw [hTag4]
              exact ⟨hOutFit, hOutBd, hOutWEq, haLt, hbLt, haW, hbW, haxFit, fun k hk =>
                checkXorRaw_to_cec_aig hCMag hA hSz hNd (by
                  by_cases hkj : k < j
                  · exact hPrev k hkj
                  · have hkj' : k = j := by omega
                    subst hkj'; exact hc)⟩
      · exfalso
        have h2 : (rdU32At pkgBs opOff).toNat ≠ 2 := fun h => hNe2 (by rw [h]; rfl)
        have h3 : (rdU32At pkgBs opOff).toNat ≠ 3 := fun h => hNe3 (by rw [h]; rfl)
        have h4 : (rdU32At pkgBs opOff).toNat ≠ 4 := fun h => hNe4 (by rw [h]; rfl)
        omega

private theorem mwCheckGateLo_wp_5_7 (Γ : Env)
    (_hAnd : ∀ xs m Q X, waCheckAndSpec xs m Q X →
      Γ "wa_check_and" [i64, i32, i32, i32] [i64] xs m Q X)
    (_hXor : ∀ xs m Q X, waCheckXorSpec xs m Q X →
      Γ "wa_check_xor" [i64, i32, i32, i32, i32, i32] [i64] xs m Q X)
    (hAddSub : ∀ xs m Q X, waCheckAddSubSpec xs m Q X →
      Γ "wa_check_addsub" [i64, i64, i64, i64, i64, i64] [i64] xs m Q X)
    (hMul : ∀ xs m Q X, waCheckMulSpec xs m Q X →
      Γ "wa_check_mul" [i64, i64, i64, i64, i64, i64] [i64] xs m Q X) :
    ∀ xs m Q X, mwCheckGateSpec 5 7 xs m Q X → Func.wp Γ mwCheckGateLoBody xs m Q X := by
  rintro ⟨pkg, cec, wit, opOffV, slotBaseV, sV, ⟨⟩⟩ m Q X
    ⟨pkgBs, cecBs, witBs, fnIdx, fr, slotBase, s, opOff, R, hCecWf, hMww, hSlLt, hTagLo, hTagHi,
      hOpEnd, hOutFit, hOutBd, hPrior, hOpEq, hSbEq, hSEq, hm, hQ⟩
  subst hOpEq hSbEq hSEq
  have hmP : (Eq (pkgBs.At pkg) ⋆ (Eq (cecBs.At cec) ⋆ Eq (witBs.At wit) ⋆ R)) m := sep_ac hm
  have hmC : (Eq (cecBs.At cec) ⋆ (Eq (pkgBs.At pkg) ⋆ Eq (witBs.At wit) ⋆ R)) m := sep_ac hm
  have hmW : (Eq (witBs.At wit) ⋆ (Eq (pkgBs.At pkg) ⋆ Eq (cecBs.At cec) ⋆ R)) m := sep_ac hm
  have hAGWf := hCecWf.toAigGatesWf
  have hCMag : rdU32At cecBs 0 = cec2Magic := hCecWf.2.2.1
  have hLay := mww_layout_bounds hMww
  rcases hMww with ⟨hP12, hP64, _, _, hW40, hW64, _, _, hFnsPos, hFnsBd, hFrPos, hFrBd,
    hSlBd, hSLBd, hAxBd, _, hWLen⟩
  let nFns := (rdU32At witBs 4).toNat; let nFr := (rdU32At witBs 8).toNat
  let nSl := (rdU32At witBs 12).toNat; let nSL := (rdU32At witBs 16).toNat
  let nAux := (rdU32At witBs 20).toNat
  let metaBase := mwwSlotMetaOff nFns nFr
  let slBase := mwwSlotLitsOff nFns nFr nSl
  let auxBase := mwwAuxOff nFns nFr nSl nSL
  let gSlot := slotBase + 1 + s
  let outOff := mwwSlotLitOff witBs nFns nFr gSlot
  let outW := mwwSlotWidth witBs nFns nFr gSlot
  let ax0 := mwwSlotAux witBs nFns nFr gSlot
  have hRet0 : Q (0#64, ()) m := hQ 0#64 (Or.inl rfl)
  have hMetaEq : 40 + 8 * (nFns + nFr) = metaBase := hLay.2.1.symm
  have hSlEq : metaBase + 12 * nSl = slBase := by
    dsimp only [metaBase, slBase]; rw [hLay.2.1, hLay.2.2.1]
  have hAuxEq : slBase + 4 * nSL = auxBase := by
    dsimp only [slBase, auxBase]; rw [hLay.2.2.1, hLay.2.2.2.1]
  have hSlBaseLt : slBase + 4 * nSL ≤ witBs.length := by
    dsimp only [slBase]; rw [hLay.2.2.1]; omega
  have hAuxBaseLt : auxBase + 4 * nAux ≤ witBs.length := by
    dsimp only [auxBase]; rw [hLay.2.2.2.1]; omega
  have hOutFit' : outOff + outW ≤ nSL := hOutFit
  have hGSlotEq : slotBase + (1 + s) = gSlot := by omega
  have hOp16 : opOff + 16 ≤ pkgBs.length := by
    have : (rdU32At pkgBs opOff).toNat = 2 ∨ (rdU32At pkgBs opOff).toNat = 3 ∨
        (rdU32At pkgBs opOff).toNat = 4 ∨ (rdU32At pkgBs opOff).toNat = 5 ∨
        (rdU32At pkgBs opOff).toNat = 6 ∨ (rdU32At pkgBs opOff).toNat = 7 := by omega
    rcases this with h | h | h | h | h | h <;> rw [h] at hOpEnd <;>
      simp only [w2agOpBytes] at hOpEnd <;> omega
  have houtOffLt : outOff < 2 ^ 32 := (rdU32At witBs (metaBase + 12 * gSlot)).toNat_lt
  have houtWLt : outW < 2 ^ 32 := (rdU32At witBs (metaBase + 12 * gSlot + 4)).toNat_lt
  have hax0Lt : ax0 < 2 ^ 32 := (rdU32At witBs (metaBase + 12 * gSlot + 8)).toNat_lt
  dsimp only [Func.wp, mwCheckGateLoBody]; wa_step_straight
  refine ⟨_, loadVal_u32_At (off := 4) (by omega) hW64 hmW, ?_⟩
  refine ⟨_, loadVal_u32_At (off := 8) (by omega) hW64 hmW, ?_⟩
  refine ⟨_, loadVal_u32_At (off := 12) (by omega) hW64 hmW, ?_⟩
  refine ⟨_, loadVal_u32_At (off := 16) (by omega) hW64 hmW, ?_⟩
  refine ⟨_, loadVal_u32_At (off := 20) (by omega) hW64 hmW, ?_⟩
  simp only [extuw_toBitVec]
  rw [bv64_ofNat_add (by omega : nFns + nFr < 2 ^ 64),
    bv64_8mul_toNat (by omega : nFns + nFr < 2 ^ 64),
    bv64_lit_add wit 40 (8 * (nFns + nFr)) (by omega), hMetaEq,
    bv64_mul_lit nSl 12 (by omega) (by omega) (by decide), show nSl * 12 = 12 * nSl by omega,
    bv64_add_ofNat wit (by omega : metaBase + 12 * nSl < 2 ^ 64), hSlEq,
    show (BitVec.ofNat 64 nSL <<< 2) = BitVec.ofNat 64 (4 * nSL) by
      simpa [Nat.mul_comm] using bv64_shl_nat (n := nSL) (s := 2) (by omega),
    bv64_add_ofNat wit (by omega : slBase + 4 * nSL < 2 ^ 64), hAuxEq,
    bv64_lit_add_ofNat 1 s (by omega), bv64_ofNat_add (by omega : slotBase + (1 + s) < 2 ^ 64),
    hGSlotEq, bv64_mul_lit gSlot 12 (by omega) (by omega) (by decide),
    show gSlot * 12 = 12 * gSlot by omega,
    bv64_add_ofNat wit (by omega : metaBase + 12 * gSlot < 2 ^ 64)]
  refine ⟨_, loadVal_u32_At (off := metaBase + 12 * gSlot) (by omega) hW64 hmW, ?_⟩
  rw [bv64_add_lit wit (metaBase + 12 * gSlot) 4 (by omega)]
  refine ⟨_, loadVal_u32_At (off := metaBase + 12 * gSlot + 4) (by omega) hW64 hmW, ?_⟩
  rw [bv64_add_lit wit (metaBase + 12 * gSlot) 8 (by omega)]
  refine ⟨_, loadVal_u32_At (off := metaBase + 12 * gSlot + 8) (by omega) hW64 hmW, ?_⟩
  refine ⟨_, loadVal_u32_At (off := opOff) (by omega) hP64 hmP, ?_⟩
  rw [bv64_add_lit pkg opOff 4 (by omega)]
  refine ⟨_, loadVal_u32_At (off := opOff + 4) (by omega) hP64 hmP, ?_⟩
  rw [bv64_add_lit pkg opOff 8 (by omega)]
  refine ⟨_, loadVal_u32_At (off := opOff + 8) (by omega) hP64 hmP, ?_⟩
  rw [bv64_add_lit pkg opOff 12 (by omega)]
  refine ⟨_, loadVal_u32_At (off := opOff + 12) (by omega) hP64 hmP, ?_⟩
  simp only [extuw_toBitVec]
  let p0 := (rdU32At pkgBs (opOff + 4)).toNat
  let p1 := (rdU32At pkgBs (opOff + 8)).toNat
  let p2 := (rdU32At pkgBs (opOff + 12)).toNat
  have hp0Lt : p0 < 2 ^ 32 := (rdU32At pkgBs (opOff + 4)).toNat_lt
  have hp1Lt : p1 < 2 ^ 32 := (rdU32At pkgBs (opOff + 8)).toNat_lt
  have hp2Lt : p2 < 2 ^ 32 := (rdU32At pkgBs (opOff + 12)).toNat_lt
  have houtOffEq : (rdU32At witBs (metaBase + 12 * gSlot)).toNat = outOff := rfl
  have hax0Eq : (rdU32At witBs (metaBase + 12 * gSlot + 8)).toNat = ax0 := rfl
  rw [bv64_lit_ule (by decide) (by omega)]
  refine wp_jnz_split (fun _ => ?_) (fun _ => by t_wp_unfold; exact hRet0)
  wa_step_straight
  refine wp_jnz_eq_split (fun hWEq => ?_) (fun _ => by t_wp_unfold; exact hRet0)
  have hOutWEq : outW = p0 := (bv64_ofNat_eq_iff (by omega) (by omega)).mp hWEq
  wa_step_straight; rw [bv64_ult_ofNat (by omega) (by omega)]
  refine wp_jnz_split (fun hALt => ?_) (fun _ => by t_wp_unfold; exact hRet0)
  have haLt : p1 < 1 + s := of_decide_eq_true hALt
  wa_step_straight; rw [bv64_ult_ofNat (by omega) (by omega)]
  refine wp_jnz_split (fun hBLt => ?_) (fun _ => by t_wp_unfold; exact hRet0)
  have hbLt : p2 < 1 + s := of_decide_eq_true hBLt
  wa_step_straight
  rw [bv64_ofNat_add (by omega : slotBase + p1 < 2 ^ 64),
    bv64_mul_lit (slotBase + p1) 12 (by omega) (by omega) (by decide),
    show (slotBase + p1) * 12 = 12 * (slotBase + p1) by omega,
    bv64_add_ofNat wit (by omega : metaBase + 12 * (slotBase + p1) < 2 ^ 64)]
  refine ⟨_, loadVal_u32_At (off := metaBase + 12 * (slotBase + p1)) (by omega) hW64 hmW, ?_⟩
  rw [bv64_add_lit wit (metaBase + 12 * (slotBase + p1)) 4 (by omega)]
  refine ⟨_, loadVal_u32_At (off := metaBase + 12 * (slotBase + p1) + 4) (by omega) hW64 hmW, ?_⟩
  rw [bv64_ofNat_add (by omega : slotBase + p2 < 2 ^ 64),
    bv64_mul_lit (slotBase + p2) 12 (by omega) (by omega) (by decide),
    show (slotBase + p2) * 12 = 12 * (slotBase + p2) by omega,
    bv64_add_ofNat wit (by omega : metaBase + 12 * (slotBase + p2) < 2 ^ 64)]
  refine ⟨_, loadVal_u32_At (off := metaBase + 12 * (slotBase + p2)) (by omega) hW64 hmW, ?_⟩
  rw [bv64_add_lit wit (metaBase + 12 * (slotBase + p2)) 4 (by omega)]
  refine ⟨_, loadVal_u32_At (off := metaBase + 12 * (slotBase + p2) + 4) (by omega) hW64 hmW, ?_⟩
  simp only [extuw_toBitVec]
  let aOff := mwwSlotLitOff witBs nFns nFr (slotBase + p1)
  let aW := mwwSlotWidth witBs nFns nFr (slotBase + p1)
  let bOff := mwwSlotLitOff witBs nFns nFr (slotBase + p2)
  let bW := mwwSlotWidth witBs nFns nFr (slotBase + p2)
  have haFit : aOff + aW ≤ nSL := hPrior p1 haLt
  have hbFit : bOff + bW ≤ nSL := hPrior p2 hbLt
  have haWLt : aW < 2 ^ 32 := (rdU32At witBs (metaBase + 12 * (slotBase + p1) + 4)).toNat_lt
  have hbWLt : bW < 2 ^ 32 := (rdU32At witBs (metaBase + 12 * (slotBase + p2) + 4)).toNat_lt
  refine wp_jnz_eq_split (fun hAW => ?_) (fun _ => by t_wp_unfold; exact hRet0)
  have haW : aW = p0 := (bv64_ofNat_eq_iff (by omega) (by omega)).mp hAW
  wa_step_straight
  refine wp_jnz_eq_split (fun hBW => ?_) (fun _ => by t_wp_unfold; exact hRet0)
  have hbW : bW = p0 := (bv64_ofNat_eq_iff (by omega) (by omega)).mp hBW
  wa_step_straight
  have haOffEq : (rdU32At witBs (metaBase + 12 * (slotBase + p1))).toNat = aOff := rfl
  have hbOffEq : (rdU32At witBs (metaBase + 12 * (slotBase + p2))).toNat = bOff := rfl
  rw [houtOffEq, haOffEq, hbOffEq, hax0Eq,
    show (BitVec.ofNat 64 outOff <<< 2) = BitVec.ofNat 64 (4 * outOff) by
      simpa [Nat.mul_comm] using bv64_shl_nat (n := outOff) (s := 2) (by omega),
    bv64_add_ofNat wit (by omega : slBase + 4 * outOff < 2 ^ 64),
    show (BitVec.ofNat 64 aOff <<< 2) = BitVec.ofNat 64 (4 * aOff) by
      simpa [Nat.mul_comm] using bv64_shl_nat (n := aOff) (s := 2) (by omega),
    bv64_add_ofNat wit (by omega : slBase + 4 * aOff < 2 ^ 64),
    show (BitVec.ofNat 64 bOff <<< 2) = BitVec.ofNat 64 (4 * bOff) by
      simpa [Nat.mul_comm] using bv64_shl_nat (n := bOff) (s := 2) (by omega),
    bv64_add_ofNat wit (by omega : slBase + 4 * bOff < 2 ^ 64)]
  refine wp_jnz_eq_split (fun hT2 => ?_) (fun hNe2 => ?_)
  · exfalso; have := (bv64_ofNat_eq_iff (y := 2) (by omega) (by decide)).mp hT2; omega
  · wa_step_straight
    refine wp_jnz_eq_split (fun hT3 => ?_) (fun hNe3 => ?_)
    · exfalso; have := (bv64_ofNat_eq_iff (y := 3) (by omega) (by decide)).mp hT3; omega
    · wa_step_straight
      refine wp_jnz_eq_split (fun hT4 => ?_) (fun hNe4 => ?_)
      · exfalso; have := (bv64_ofNat_eq_iff (y := 4) (by omega) (by decide)).mp hT4; omega
      · wa_step_straight; rw [bv64_ule_lit (by omega) (by decide)]
        refine wp_jnz_split (fun hT56 => ?_) (fun hT7' => ?_)
        · -- Cases 5 (add) & 6 (sub)
          have hLe6 : (rdU32At pkgBs opOff).toNat ≤ 6 := of_decide_eq_true hT56
          have h56 : (rdU32At pkgBs opOff).toNat = 5 ∨ (rdU32At pkgBs opOff).toNat = 6 := by
            have h2 : (rdU32At pkgBs opOff).toNat ≠ 2 := fun h => hNe2 (by rw [h]; rfl)
            have h3 : (rdU32At pkgBs opOff).toNat ≠ 3 := fun h => hNe3 (by rw [h]; rfl)
            have h4 : (rdU32At pkgBs opOff).toNat ≠ 4 := fun h => hNe4 (by rw [h]; rfl)
            omega
          wa_step_straight
          rw [bv64_8mul_toNat (by omega : p0 < 2 ^ 64),
            bv64_ofNat_add (by omega : ax0 + 8 * p0 < 2 ^ 64),
            bv64_ule_ofNat (by omega) (by omega)]
          refine wp_jnz_split (fun hAxOk => ?_) (fun _ => by t_wp_unfold; exact hRet0)
          have haxFit : ax0 + 8 * p0 ≤ nAux := of_decide_eq_true hAxOk
          wa_step_straight
          rw [show (BitVec.ofNat 64 ax0 <<< 2) = BitVec.ofNat 64 (4 * ax0) by
              simpa [Nat.mul_comm] using bv64_shl_nat (n := ax0) (s := 2) (by omega),
            bv64_add_ofNat wit (by omega : auxBase + 4 * ax0 < 2 ^ 64),
            bv64_sub_lit (rdU32At pkgBs opOff).toNat 5 (by omega) (by omega),
            show (BitVec.ofNat 64 p0 <<< 1) = BitVec.ofNat 64 (2 * p0) by
              simpa [Nat.mul_comm] using bv64_shl_nat (n := p0) (s := 1) (by omega),
            bv64_or_2mul_bit (by omega) (by omega)]
          let isSub : Bool := (rdU32At pkgBs opOff).toNat == 6
          have hSubBit : (rdU32At pkgBs opOff).toNat - 5 = if isSub then 1 else 0 := by
            rcases h56 with h | h <;> simp [isSub, h]
          rw [hSubBit]
          refine stepCall (fun (rc, ()) m1 => m = m1 ∧ (rc = 0#64 ∨ (rc = 1#64 ∧
              ModOpPost pkgBs cecBs witBs fnIdx fr slotBase s opOff)))
            (hAddSub (cec, _, _, _, _, _, ()) m _ X ⟨cecBs, witBs, wit, slBase + 4 * aOff,
              slBase + 4 * bOff, slBase + 4 * outOff, auxBase + 4 * ax0, p0, isSub, _, _,
              hAGWf, hW64, hp0Lt, by omega, by omega, by omega, by omega, rfl, rfl, rfl, rfl, rfl,
              hmC, hmW, fun rc h => ⟨rfl, by
                rcases h with rfl | ⟨rfl, hfa⟩
                · exact Or.inl rfl
                · right; refine ⟨rfl, fun g hA hSz hNd => ?_⟩
                  have hBody :
                      outOff + outW ≤ nSL ∧ outW ≤ waMaxWidth ∧ outW = p0 ∧
                      p1 < 1 + s ∧ p2 < 1 + s ∧ aW = p0 ∧ bW = p0 ∧ ax0 + 8 * p0 ≤ nAux ∧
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
                    refine ⟨hOutFit, hOutBd, hOutWEq, haLt, hbLt, haW, hbW, haxFit, fun j hj => ?_⟩
                    have hf := checkFaRaw_to_cec_aig hCMag hA hSz hNd (hfa j hj)
                    have hSlO : rdU32At witBs (slBase + 4 * outOff + 4 * j) =
                        mwwSlotLit witBs nFns nFr nSl (slotBase + (1 + s)) j := by
                      change rdU32At witBs _ =
                        rdU32At witBs (slBase + 4 * (mwwSlotLitOff witBs nFns nFr (slotBase +
                        (1 + s)) + j))
                      rw [hGSlotEq]; exact rdU32At_congr (by omega)
                    have hSlA : rdU32At witBs (slBase + 4 * aOff + 4 * j) =
                        mwwSlotLit witBs nFns nFr nSl (slotBase + p1) j := rdU32At_congr (by omega)
                    have hSlB : rdU32At witBs (slBase + 4 * bOff + 4 * j) =
                        mwwSlotLit witBs nFns nFr nSl (slotBase + p2) j := rdU32At_congr (by omega)
                    have hCin : (if j = 0 then (if isSub then (1 : UInt32) else 0)
                        else rdU32At witBs (auxBase + 4 * ax0 + 32 * (j - 1) + 28)) =
                        (if j = 0 then (if isSub then 1 else 0)
                        else mwwAuxLit witBs nFns nFr nSl nSL (ax0 + (8 * (j - 1) + 7))) := by
                      cases j <;> simp [mwwAuxLit]; exact rdU32At_congr (by omega)
                    have hF (d : Nat) : rdU32At witBs (auxBase + 4 * ax0 + 32 * j + 4 * d) =
                        mwwAuxLit witBs nFns nFr nSl nSL (ax0 + (8 * j + d)) :=
                      rdU32At_congr (by omega)
                    have h0 := by simpa only [Nat.mul_zero, Nat.add_zero] using hF 0
                    simpa only [hSlO, hSlA, hSlB, hCin, h0, hF 1, hF 2, hF 3, hF 4, hF 5, hF 6,
                      hF 7] using hf
                  rcases h56 with h | h <;>
                    (dsimp only [ModOpWitOk]; rw [h]; simpa only [isSub, h] using hBody)⟩⟩)
            fun ⟨rc1, ⟨⟩⟩ m1 ⟨hm1, hrc1⟩ => by rcases hm1 with rfl; t_wp_unfold; exact hQ rc1 hrc1
        · -- Case 7: mul
          wa_step_straight
          refine wp_jnz_eq_split (fun hT7 => ?_) (fun _ => by t_wp_unfold; exact hRet0)
          have hTag7 : (rdU32At pkgBs opOff).toNat = 7 :=
            (bv64_ofNat_eq_iff (by omega) (by decide)).mp hT7
          wa_step_straight
          refine wp_jnz_eq_split (fun hW0 => ?_) (fun hWNe => ?_)
          · have hp00 : p0 = 0 := (bv64_ofNat_eq_iff (by omega) (by decide)).mp hW0
            t_wp_unfold; refine hQ 1#64 (Or.inr ⟨rfl, fun g _ _ _ => ?_⟩)
            dsimp only [ModOpWitOk]; rw [hTag7]
            exact ⟨hOutFit, hOutBd, hOutWEq, haLt, hbLt, haW, hbW, fun hp => by omega⟩
          · have hp0Pos : 0 < p0 := by
              have : p0 ≠ 0 := fun h => hWNe (by dsimp only [p0] at h; rw [h]; rfl); omega
            have hp0Bd : p0 ≤ 1048576 := by rw [← hOutWEq]; exact hOutBd
            have hMulLt50 : 12 * p0 * (p0 - 1) < 2 ^ 50 := by
              have h1 : 12 * p0 ≤ 12 * 1048576 := by omega
              have h2 : p0 - 1 ≤ 1048576 := by omega
              have := Nat.mul_le_mul h1 h2; omega
            wa_step_straight
            rw [bv64_sub_lit p0 1 (by omega) (by omega),
              bv64_mul_lit p0 3 (by omega) (by omega) (by decide), show p0 * 3 = 3 * p0 by omega,
              bv64_mul_lit p0 12 (by omega) (by omega) (by decide), show p0 * 12 = 12 * p0 by omega,
              bv64_mul_ofNat (by omega) (by omega) (by omega),
              bv64_ofNat_add (by omega : 3 * p0 + 12 * p0 * (p0 - 1) < 2 ^ 64),
              bv64_ofNat_add (by omega : ax0 + (3 * p0 + 12 * p0 * (p0 - 1)) < 2 ^ 64),
              bv64_ule_ofNat (by omega) (by omega)]
            refine wp_jnz_split (fun hAxOk => ?_) (fun _ => by t_wp_unfold; exact hRet0)
            have haxFit : ax0 + 3 * p0 + 12 * p0 * (p0 - 1) ≤ nAux := by
              have := of_decide_eq_true hAxOk; omega
            rw [show (BitVec.ofNat 64 ax0 <<< 2) = BitVec.ofNat 64 (4 * ax0) by
                simpa [Nat.mul_comm] using bv64_shl_nat (n := ax0) (s := 2) (by omega),
              bv64_add_ofNat wit (by omega : auxBase + 4 * ax0 < 2 ^ 64)]
            have h48 : 48 * p0 * (p0 - 1) = 4 * (12 * p0 * (p0 - 1)) := by
              rw [show 48 * p0 = 4 * (12 * p0) by omega, Nat.mul_assoc]
            refine stepCall (fun (rc, ()) m1 => m = m1 ∧ (rc = 0#64 ∨ (rc = 1#64 ∧
                ModOpPost pkgBs cecBs witBs fnIdx fr slotBase s opOff)))
              (hMul (cec, _, _, _, _, _, ()) m _ X ⟨cecBs, witBs, wit, slBase + 4 * aOff,
                slBase + 4 * bOff, slBase + 4 * outOff, auxBase + 4 * ax0, p0, _, _,
                hAGWf, hW64, hp0Bd, by omega, by omega, by omega, fun _ => by rw [h48]; omega,
                rfl, rfl, rfl, rfl, rfl, hmC, hmW, fun rc h => ⟨rfl, by
                  rcases h with rfl | ⟨rfl, hmul⟩
                  · exact Or.inl rfl
                  · right; exact ⟨rfl, mwMul_to_modOpPost hCMag hTag7 hp0Pos hOutFit hOutBd hOutWEq
                      haLt hbLt haW hbW haxFit hmul⟩⟩⟩)
              fun ⟨rc1, ⟨⟩⟩ m1 ⟨hm1, hrc1⟩ => by rcases hm1 with rfl; t_wp_unfold; exact hQ rc1 hrc1

/-! ## 3. `mw_check_gate_hi` WP Proof (`shl`, `lshr`, `ashr`, `eq`, `ult`, `slt`, `ite`) -/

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
    ⟨pkgBs, cecBs, witBs, fnIdx, fr, slotBase, s, opOff, R, hCecWf, hMww, hSlLt, hTagLo,
      hTagHi, hOpEnd, hOutFit, hOutBd, hPrior, hOpEq, hSbEq, hSEq, hm, hQ⟩
  by_cases h4 : (rdU32At pkgBs opOff).toNat ≤ 4
  · exact mwCheckGateLo_wp_2_4 Γ hAnd hXor hAddSub hMul _ m Q X ⟨pkgBs, cecBs, witBs, fnIdx,
      fr, slotBase, s, opOff, R, hCecWf, hMww, hSlLt, hTagLo, h4, hOpEnd, hOutFit,
      hOutBd, hPrior, hOpEq, hSbEq, hSEq, hm, hQ⟩
  · exact mwCheckGateLo_wp_5_7 Γ hAnd hXor hAddSub hMul _ m Q X ⟨pkgBs, cecBs, witBs, fnIdx,
      fr, slotBase, s, opOff, R, hCecWf, hMww, hSlLt, by omega, hTagHi, hOpEnd, hOutFit,
      hOutBd, hPrior, hOpEq, hSbEq, hSEq, hm, hQ⟩

private theorem mwCheckGateHi_wp_19 (Γ : Env)
    (hIte : ∀ xs m Q X, waCheckIteSpec xs m Q X →
      Γ "wa_check_ite" [i64, i32, i32, i32, i32, i64] [i64] xs m Q X)
    (_hCmp : ∀ xs m Q X, waCheckCmpSpec xs m Q X →
      Γ "wa_check_cmp" [i64, i64, i64, i64, i64, i64] [i64] xs m Q X)
    (_hEq : ∀ xs m Q X, waCheckEqSpec xs m Q X →
      Γ "wa_check_eq" [i64, i64, i64, i64, i64, i64] [i64] xs m Q X)
    (_hSh : ∀ xs m Q X, waCheckShiftSpec xs m Q X →
      Γ "wa_check_shift" [i64, i64, i64, i64, i64, i64] [i64] xs m Q X) :
    ∀ xs m Q X, mwCheckGateSpec 19 19 xs m Q X → Func.wp Γ mwCheckGateHiBody xs m Q X := by
  rintro ⟨pkg, cec, wit, opOffV, slotBaseV, sV, ⟨⟩⟩ m Q X
    ⟨pkgBs, cecBs, witBs, fnIdx, fr, slotBase, s, opOff, R, hCecWf, hMww, hSlLt, hTagLo, hTagHi,
      hOpEnd, hOutFit, hOutBd, hPrior, hOpEq, hSbEq, hSEq, hm, hQ⟩
  subst hOpEq hSbEq hSEq
  have hmP : (Eq (pkgBs.At pkg) ⋆ (Eq (cecBs.At cec) ⋆ Eq (witBs.At wit) ⋆ R)) m := sep_ac hm
  have hmC : (Eq (cecBs.At cec) ⋆ (Eq (pkgBs.At pkg) ⋆ Eq (witBs.At wit) ⋆ R)) m := sep_ac hm
  have hmW : (Eq (witBs.At wit) ⋆ (Eq (pkgBs.At pkg) ⋆ Eq (cecBs.At cec) ⋆ R)) m := sep_ac hm
  have hAGWf := hCecWf.toAigGatesWf
  have hCMag : rdU32At cecBs 0 = cec2Magic := hCecWf.2.2.1
  have hLay := mww_layout_bounds hMww
  rcases hMww with ⟨hP12, hP64, _, _, hW40, hW64, _, _, hFnsPos, hFnsBd, hFrPos, hFrBd,
    hSlBd, hSLBd, hAxBd, _, hWLen⟩
  let nFns := (rdU32At witBs 4).toNat; let nFr := (rdU32At witBs 8).toNat
  let nSl := (rdU32At witBs 12).toNat; let nSL := (rdU32At witBs 16).toNat
  let nAux := (rdU32At witBs 20).toNat
  let metaBase := mwwSlotMetaOff nFns nFr
  let slBase := mwwSlotLitsOff nFns nFr nSl
  let auxBase := mwwAuxOff nFns nFr nSl nSL
  let gSlot := slotBase + 1 + s
  let outOff := mwwSlotLitOff witBs nFns nFr gSlot
  let outW := mwwSlotWidth witBs nFns nFr gSlot
  let ax0 := mwwSlotAux witBs nFns nFr gSlot
  have hRet0 : Q (0#64, ()) m := hQ 0#64 (Or.inl rfl)
  have hMetaEq : 40 + 8 * (nFns + nFr) = metaBase := hLay.2.1.symm
  have hSlEq : metaBase + 12 * nSl = slBase := by
    dsimp only [metaBase, slBase]; rw [hLay.2.1, hLay.2.2.1]
  have hAuxEq : slBase + 4 * nSL = auxBase := by
    dsimp only [slBase, auxBase]; rw [hLay.2.2.1, hLay.2.2.2.1]
  have hSlBaseLt : slBase + 4 * nSL ≤ witBs.length := by
    dsimp only [slBase]; rw [hLay.2.2.1]; omega
  have hAuxBaseLt : auxBase + 4 * nAux ≤ witBs.length := by
    dsimp only [auxBase]; rw [hLay.2.2.2.1]; omega
  have hOutFit' : outOff + outW ≤ nSL := hOutFit
  have hGSlotEq : slotBase + (1 + s) = gSlot := by omega
  have hOp16 : opOff + 16 ≤ pkgBs.length := by
    have : (rdU32At pkgBs opOff).toNat = 8 ∨ (rdU32At pkgBs opOff).toNat = 9 ∨
        (rdU32At pkgBs opOff).toNat = 10 ∨ (rdU32At pkgBs opOff).toNat = 11 ∨
        (rdU32At pkgBs opOff).toNat = 12 ∨ (rdU32At pkgBs opOff).toNat = 13 ∨
        (rdU32At pkgBs opOff).toNat = 14 ∨ (rdU32At pkgBs opOff).toNat = 15 ∨
        (rdU32At pkgBs opOff).toNat = 16 ∨ (rdU32At pkgBs opOff).toNat = 17 ∨
        (rdU32At pkgBs opOff).toNat = 18 ∨ (rdU32At pkgBs opOff).toNat = 19 := by omega
    rcases this with h | h | h | h | h | h | h | h | h | h | h | h <;>
      rw [h] at hOpEnd <;> simp only [w2agOpBytes] at hOpEnd <;> omega
  have houtOffLt : outOff < 2 ^ 32 := (rdU32At witBs (metaBase + 12 * gSlot)).toNat_lt
  have houtWLt : outW < 2 ^ 32 := (rdU32At witBs (metaBase + 12 * gSlot + 4)).toNat_lt
  have hax0Lt : ax0 < 2 ^ 32 := (rdU32At witBs (metaBase + 12 * gSlot + 8)).toNat_lt
  dsimp only [Func.wp, mwCheckGateHiBody]; wa_step_straight
  refine ⟨_, loadVal_u32_At (off := 4) (by omega) hW64 hmW, ?_⟩
  refine ⟨_, loadVal_u32_At (off := 8) (by omega) hW64 hmW, ?_⟩
  refine ⟨_, loadVal_u32_At (off := 12) (by omega) hW64 hmW, ?_⟩
  refine ⟨_, loadVal_u32_At (off := 16) (by omega) hW64 hmW, ?_⟩
  refine ⟨_, loadVal_u32_At (off := 20) (by omega) hW64 hmW, ?_⟩
  simp only [extuw_toBitVec]
  rw [bv64_ofNat_add (by omega : nFns + nFr < 2 ^ 64),
    bv64_8mul_toNat (by omega : nFns + nFr < 2 ^ 64),
    bv64_lit_add wit 40 (8 * (nFns + nFr)) (by omega), hMetaEq,
    bv64_mul_lit nSl 12 (by omega) (by omega) (by decide), show nSl * 12 = 12 * nSl by omega,
    bv64_add_ofNat wit (by omega : metaBase + 12 * nSl < 2 ^ 64), hSlEq,
    show (BitVec.ofNat 64 nSL <<< 2) = BitVec.ofNat 64 (4 * nSL) by
      simpa [Nat.mul_comm] using bv64_shl_nat (n := nSL) (s := 2) (by omega),
    bv64_add_ofNat wit (by omega : slBase + 4 * nSL < 2 ^ 64), hAuxEq,
    bv64_lit_add_ofNat 1 s (by omega), bv64_ofNat_add (by omega : slotBase + (1 + s) < 2 ^ 64),
    hGSlotEq, bv64_mul_lit gSlot 12 (by omega) (by omega) (by decide),
    show gSlot * 12 = 12 * gSlot by omega,
    bv64_add_ofNat wit (by omega : metaBase + 12 * gSlot < 2 ^ 64)]
  refine ⟨_, loadVal_u32_At (off := metaBase + 12 * gSlot) (by omega) hW64 hmW, ?_⟩
  rw [bv64_add_lit wit (metaBase + 12 * gSlot) 4 (by omega)]
  refine ⟨_, loadVal_u32_At (off := metaBase + 12 * gSlot + 4) (by omega) hW64 hmW, ?_⟩
  rw [bv64_add_lit wit (metaBase + 12 * gSlot) 8 (by omega)]
  refine ⟨_, loadVal_u32_At (off := metaBase + 12 * gSlot + 8) (by omega) hW64 hmW, ?_⟩
  refine ⟨_, loadVal_u32_At (off := opOff) (by omega) hP64 hmP, ?_⟩
  rw [bv64_add_lit pkg opOff 4 (by omega)]
  refine ⟨_, loadVal_u32_At (off := opOff + 4) (by omega) hP64 hmP, ?_⟩
  rw [bv64_add_lit pkg opOff 8 (by omega)]
  refine ⟨_, loadVal_u32_At (off := opOff + 8) (by omega) hP64 hmP, ?_⟩
  rw [bv64_add_lit pkg opOff 12 (by omega)]
  refine ⟨_, loadVal_u32_At (off := opOff + 12) (by omega) hP64 hmP, ?_⟩
  simp only [extuw_toBitVec]
  let p0 := (rdU32At pkgBs (opOff + 4)).toNat
  let p1 := (rdU32At pkgBs (opOff + 8)).toNat
  let p2 := (rdU32At pkgBs (opOff + 12)).toNat
  have hp0Lt : p0 < 2 ^ 32 := (rdU32At pkgBs (opOff + 4)).toNat_lt
  have hp1Lt : p1 < 2 ^ 32 := (rdU32At pkgBs (opOff + 8)).toNat_lt
  have hp2Lt : p2 < 2 ^ 32 := (rdU32At pkgBs (opOff + 12)).toNat_lt
  have houtOffEq : (rdU32At witBs (metaBase + 12 * gSlot)).toNat = outOff := rfl
  have hax0Eq : (rdU32At witBs (metaBase + 12 * gSlot + 8)).toNat = ax0 := rfl
  rw [houtOffEq, hax0Eq,
    show (BitVec.ofNat 64 outOff <<< 2) = BitVec.ofNat 64 (4 * outOff) by
      simpa [Nat.mul_comm] using bv64_shl_nat (n := outOff) (s := 2) (by omega),
    bv64_add_ofNat wit (by omega : slBase + 4 * outOff < 2 ^ 64),
    show (BitVec.ofNat 64 ax0 <<< 2) = BitVec.ofNat 64 (4 * ax0) by
      simpa [Nat.mul_comm] using bv64_shl_nat (n := ax0) (s := 2) (by omega),
    bv64_add_ofNat wit (by omega : auxBase + 4 * ax0 < 2 ^ 64)]
  refine wp_jnz_eq_split (fun hT19 => ?_) (fun hNe19 => ?_)
  · -- Case 19: ite(w=p0, c=p1, t=p2, f=p3)
    have hTag19 : (rdU32At pkgBs opOff).toNat = 19 :=
      (bv64_ofNat_eq_iff (by omega) (by decide)).mp hT19
    have hOp20 : opOff + 20 ≤ pkgBs.length := by
      rw [hTag19] at hOpEnd; simp only [w2agOpBytes] at hOpEnd; omega
    wa_step_straight; rw [bv64_add_lit pkg opOff 16 (by omega)]
    refine ⟨_, loadVal_u32_At (off := opOff + 16) (by omega) hP64 hmP, ?_⟩
    simp only [extuw_toBitVec]
    let p3 := (rdU32At pkgBs (opOff + 16)).toNat
    have hp3Lt : p3 < 2 ^ 32 := (rdU32At pkgBs (opOff + 16)).toNat_lt
    refine wp_jnz_eq_split (fun hWEq => ?_) (fun _ => by t_wp_unfold; exact hRet0)
    have hOutWEq : outW = p0 := (bv64_ofNat_eq_iff (by omega) (by omega)).mp hWEq
    wa_step_straight; rw [bv64_ult_ofNat (by omega) (by omega)]
    refine wp_jnz_split (fun hCLt => ?_) (fun _ => by t_wp_unfold; exact hRet0)
    have hcLt : p1 < 1 + s := of_decide_eq_true hCLt
    wa_step_straight; rw [bv64_ult_ofNat (by omega) (by omega)]
    refine wp_jnz_split (fun hTLt => ?_) (fun _ => by t_wp_unfold; exact hRet0)
    have htLt : p2 < 1 + s := of_decide_eq_true hTLt
    wa_step_straight; rw [bv64_ult_ofNat (by omega) (by omega)]
    refine wp_jnz_split (fun hFLt => ?_) (fun _ => by t_wp_unfold; exact hRet0)
    have hfLt : p3 < 1 + s := of_decide_eq_true hFLt
    wa_step_straight
    rw [bv64_ofNat_add (by omega : slotBase + p1 < 2 ^ 64),
      bv64_mul_lit (slotBase + p1) 12 (by omega) (by omega) (by decide),
      show (slotBase + p1) * 12 = 12 * (slotBase + p1) by omega,
      bv64_add_ofNat wit (by omega : metaBase + 12 * (slotBase + p1) < 2 ^ 64)]
    refine ⟨_, loadVal_u32_At (off := metaBase + 12 * (slotBase + p1)) (by omega) hW64 hmW, ?_⟩
    rw [bv64_add_lit wit (metaBase + 12 * (slotBase + p1)) 4 (by omega)]
    refine ⟨_, loadVal_u32_At (off := metaBase + 12 * (slotBase + p1) + 4) (by omega) hW64 hmW, ?_⟩
    rw [bv64_ofNat_add (by omega : slotBase + p2 < 2 ^ 64),
      bv64_mul_lit (slotBase + p2) 12 (by omega) (by omega) (by decide),
      show (slotBase + p2) * 12 = 12 * (slotBase + p2) by omega,
      bv64_add_ofNat wit (by omega : metaBase + 12 * (slotBase + p2) < 2 ^ 64)]
    refine ⟨_, loadVal_u32_At (off := metaBase + 12 * (slotBase + p2)) (by omega) hW64 hmW, ?_⟩
    rw [bv64_add_lit wit (metaBase + 12 * (slotBase + p2)) 4 (by omega)]
    refine ⟨_, loadVal_u32_At (off := metaBase + 12 * (slotBase + p2) + 4) (by omega) hW64 hmW, ?_⟩
    rw [bv64_ofNat_add (by omega : slotBase + p3 < 2 ^ 64),
      bv64_mul_lit (slotBase + p3) 12 (by omega) (by omega) (by decide),
      show (slotBase + p3) * 12 = 12 * (slotBase + p3) by omega,
      bv64_add_ofNat wit (by omega : metaBase + 12 * (slotBase + p3) < 2 ^ 64)]
    refine ⟨_, loadVal_u32_At (off := metaBase + 12 * (slotBase + p3)) (by omega) hW64 hmW, ?_⟩
    rw [bv64_add_lit wit (metaBase + 12 * (slotBase + p3)) 4 (by omega)]
    refine ⟨_, loadVal_u32_At (off := metaBase + 12 * (slotBase + p3) + 4) (by omega) hW64 hmW, ?_⟩
    simp only [extuw_toBitVec]
    let cOff := mwwSlotLitOff witBs nFns nFr (slotBase + p1)
    let cW := mwwSlotWidth witBs nFns nFr (slotBase + p1)
    let tOff := mwwSlotLitOff witBs nFns nFr (slotBase + p2)
    let tW := mwwSlotWidth witBs nFns nFr (slotBase + p2)
    let fOff := mwwSlotLitOff witBs nFns nFr (slotBase + p3)
    let fW := mwwSlotWidth witBs nFns nFr (slotBase + p3)
    have hcFit : cOff + cW ≤ nSL := hPrior p1 hcLt
    have htFit : tOff + tW ≤ nSL := hPrior p2 htLt
    have hfFit : fOff + fW ≤ nSL := hPrior p3 hfLt
    have hcWLt : cW < 2 ^ 32 := (rdU32At witBs (metaBase + 12 * (slotBase + p1) + 4)).toNat_lt
    have htWLt : tW < 2 ^ 32 := (rdU32At witBs (metaBase + 12 * (slotBase + p2) + 4)).toNat_lt
    have hfWLt : fW < 2 ^ 32 := (rdU32At witBs (metaBase + 12 * (slotBase + p3) + 4)).toNat_lt
    refine wp_jnz_eq_split (fun hCW => ?_) (fun _ => by t_wp_unfold; exact hRet0)
    have hcW : cW = 1 := (bv64_ofNat_eq_iff (by omega) (by decide)).mp hCW
    wa_step_straight
    refine wp_jnz_eq_split (fun hTW => ?_) (fun _ => by t_wp_unfold; exact hRet0)
    have htW : tW = p0 := (bv64_ofNat_eq_iff (by omega) (by omega)).mp hTW
    wa_step_straight
    refine wp_jnz_eq_split (fun hFW => ?_) (fun _ => by t_wp_unfold; exact hRet0)
    have hfW : fW = p0 := (bv64_ofNat_eq_iff (by omega) (by omega)).mp hFW
    wa_step_straight
    rw [show (BitVec.ofNat 64 p0 <<< 1) = BitVec.ofNat 64 (2 * p0) by
        simpa [Nat.mul_comm] using bv64_shl_nat (n := p0) (s := 1) (by omega),
      bv64_ofNat_add (by omega : ax0 + 2 * p0 < 2 ^ 64),
      bv64_ule_ofNat (by omega) (by omega)]
    refine wp_jnz_split (fun hAxOk => ?_) (fun _ => by t_wp_unfold; exact hRet0)
    have haxFit : ax0 + 2 * p0 ≤ nAux := of_decide_eq_true hAxOk
    wa_step_straight
    refine wp_jnz_eq_split (fun hW0 => ?_) (fun hWNe => ?_)
    · have hp00 : p0 = 0 := (bv64_ofNat_eq_iff (by omega) (by decide)).mp hW0
      t_wp_unfold; refine hQ 1#64 (Or.inr ⟨rfl, fun g _ _ _ => ?_⟩)
      dsimp only [ModOpWitOk]; rw [hTag19]
      exact ⟨hOutFit, hOutBd, hOutWEq, hcLt, htLt, hfLt, hcW, htW, hfW, haxFit,
        fun j hj => by omega⟩
    · have hp0Pos : 0 < p0 := by
        have : p0 ≠ 0 := fun h => hWNe (by dsimp only [p0] at h; rw [h]; rfl); omega
      wa_step_straight
      have hcOffEq : (rdU32At witBs (metaBase + 12 * (slotBase + p1))).toNat = cOff := rfl
      have htOffEq : (rdU32At witBs (metaBase + 12 * (slotBase + p2))).toNat = tOff := rfl
      have hfOffEq : (rdU32At witBs (metaBase + 12 * (slotBase + p3))).toNat = fOff := rfl
      rw [hcOffEq, htOffEq, hfOffEq,
        show (BitVec.ofNat 64 cOff <<< 2) = BitVec.ofNat 64 (4 * cOff) by
          simpa [Nat.mul_comm] using bv64_shl_nat (n := cOff) (s := 2) (by omega),
        bv64_add_ofNat wit (by omega : slBase + 4 * cOff < 2 ^ 64)]
      refine ⟨_, loadVal_u32_At (off := slBase + 4 * cOff) (by omega) hW64 hmW, ?_⟩
      rw [show (BitVec.ofNat 64 tOff <<< 2) = BitVec.ofNat 64 (4 * tOff) by
          simpa [Nat.mul_comm] using bv64_shl_nat (n := tOff) (s := 2) (by omega),
        bv64_add_ofNat wit (by omega : slBase + 4 * tOff < 2 ^ 64),
        show (BitVec.ofNat 64 fOff <<< 2) = BitVec.ofNat 64 (4 * fOff) by
          simpa [Nat.mul_comm] using bv64_shl_nat (n := fOff) (s := 2) (by omega),
        bv64_add_ofNat wit (by omega : slBase + 4 * fOff < 2 ^ 64)]
      refine wp_loop_break_group
        (fun () mEnd => m = mEnd ∧ ModOpPost pkgBs cecBs witBs fnIdx fr slotBase s opOff)
        (fun rem (jv, ()) mL =>
          ∃ j : Nat, j < p0 ∧ rem = p0 - j ∧ jv = BitVec.ofNat 64 j ∧ m = mL ∧
          ∀ k < j, CheckIteRaw cecBs
            (mwwSlotLit witBs nFns nFr nSl (slotBase + (1 + s)) k)
            (mwwSlotLit witBs nFns nFr nSl (slotBase + p1) 0)
            (mwwSlotLit witBs nFns nFr nSl (slotBase + p2) k)
            (mwwSlotLit witBs nFns nFr nSl (slotBase + p3) k)
            (mwwAuxLit witBs nFns nFr nSl nSL (ax0 + 2 * k))
            (mwwAuxLit witBs nFns nFr nSl nSL (ax0 + (2 * k + 1))))
        (fun _ () mEnd ⟨hmEnd, hPost⟩ => by
          rcases hmEnd with rfl; dsimp only [Blocks.get_here]; t_wp_unfold
          exact hQ 1#64 (Or.inr ⟨rfl, hPost⟩))
        ?_
        (fun _ L _ hL => by
          t_wp_unfold;
            exact hL p0 (0, ()) m ⟨0, hp0Pos, by omega, rfl, rfl, fun _ hk => nomatch hk⟩)
      rintro B L rem ⟨jv, ⟨⟩⟩ mL hB hL ⟨j, hjLt, hrem, rfl, rfl, hPrev⟩
      dsimp only [Blocks.get_here]; wa_step_straight
      rw [show (BitVec.ofNat 64 j <<< 2) = BitVec.ofNat 64 (4 * j) by
          simpa [Nat.mul_comm] using bv64_shl_nat (n := j) (s := 2) (by omega),
        bv64_add_ofNat wit (by omega : slBase + 4 * tOff + 4 * j < 2 ^ 64)]
      refine ⟨_, loadVal_u32_At (off := slBase + 4 * tOff + 4 * j) (by omega) hW64 hmW, ?_⟩
      rw [bv64_add_ofNat wit (by omega : slBase + 4 * fOff + 4 * j < 2 ^ 64)]
      refine ⟨_, loadVal_u32_At (off := slBase + 4 * fOff + 4 * j) (by omega) hW64 hmW, ?_⟩
      rw [bv64_add_ofNat wit (by omega : slBase + 4 * outOff + 4 * j < 2 ^ 64)]
      refine ⟨_, loadVal_u32_At (off := slBase + 4 * outOff + 4 * j) (by omega) hW64 hmW, ?_⟩
      rw [bv64_8mul_toNat (by omega : j < 2 ^ 64),
        bv64_add_ofNat wit (by omega : auxBase + 4 * ax0 + 8 * j < 2 ^ 64)]
      refine stepCall (fun (rc, ()) m1 => m = m1 ∧ (rc = 0#64 ∨ (rc = 1#64 ∧
          CheckIteRaw cecBs
            (mwwSlotLit witBs nFns nFr nSl (slotBase + (1 + s)) j)
            (mwwSlotLit witBs nFns nFr nSl (slotBase + p1) 0)
            (mwwSlotLit witBs nFns nFr nSl (slotBase + p2) j)
            (mwwSlotLit witBs nFns nFr nSl (slotBase + p3) j)
            (mwwAuxLit witBs nFns nFr nSl nSL (ax0 + 2 * j))
            (mwwAuxLit witBs nFns nFr nSl nSL (ax0 + (2 * j + 1))))))
        (hIte (cec, _, _, _, _, _, ()) m _ X ⟨cecBs, witBs, wit, auxBase + 4 * ax0 + 8 * j, _, _,
          hAGWf, hW64, by omega, rfl, hmC, hmW, fun rc h => ⟨rfl, by
            rcases h with rfl | ⟨rfl, hc⟩
            · exact Or.inl rfl
            · right; refine ⟨rfl, ?_⟩
              change CheckIteRaw cecBs
                (rdU32At witBs (slBase + 4 * (mwwSlotLitOff witBs nFns nFr (slotBase +
                  (1 + s)) + j)))
                (rdU32At witBs (slBase + 4 * (cOff + 0)))
                (rdU32At witBs (slBase + 4 * (tOff + j)))
                (rdU32At witBs (slBase + 4 * (fOff + j)))
                (rdU32At witBs (auxBase + 4 * (ax0 + 2 * j)))
                (rdU32At witBs (auxBase + 4 * (ax0 + (2 * j + 1))))
              rw [hGSlotEq, show slBase + 4 * (outOff + j) = slBase + 4 * outOff + 4 * j by omega,
                show slBase + 4 * (cOff + 0) = slBase + 4 * cOff by omega,
                show slBase + 4 * (tOff + j) = slBase + 4 * tOff + 4 * j by omega,
                show slBase + 4 * (fOff + j) = slBase + 4 * fOff + 4 * j by omega,
                show auxBase + 4 * (ax0 + 2 * j) = auxBase + 4 * ax0 + 8 * j by omega,
                show auxBase + 4 * (ax0 + (2 * j + 1)) = auxBase + 4 * ax0 + 8 * j + 4 by omega]
              exact hc⟩⟩)
        fun ⟨rc1, ⟨⟩⟩ m1 ⟨hm1, hrc1⟩ => ?_
      rcases hm1 with rfl; wa_step_straight
      rcases hrc1 with rfl | ⟨rfl, hc⟩
      · refine wp_jnz_eq_split (fun _ => by t_wp_unfold; exact hRet0) (fun h => absurd rfl h)
      · refine wp_jnz_eq_split (fun h => absurd h (by decide)) (fun _ => ?_)
        wa_step_straight
        rw [bv64_ofNat_add_lit j 1 (by omega), bv64_ult_ofNat (by omega) (by omega)]
        refine wp_jnz_split (fun hMore => ?_) (fun hDone => ?_)
        · exact hL (p0 - (j + 1)) _ m (by omega)
            ⟨j + 1, of_decide_eq_true hMore, rfl, rfl, rfl, fun k hk => by
              by_cases hkj : k < j
              · exact hPrev k hkj
              · have hkj' : k = j := by omega
                subst hkj'; exact hc⟩
        · have hjEnd : j + 1 = p0 := by have := of_decide_eq_false hDone; omega
          refine hB () m ⟨rfl, fun g hA hSz hNd => ?_⟩
          dsimp only [ModOpWitOk]; rw [hTag19]
          exact ⟨hOutFit, hOutBd, hOutWEq, hcLt, htLt, hfLt, hcW, htW, hfW, haxFit, fun k hk =>
            checkIteRaw_to_cec_aig hCMag hA hSz hNd (by
              by_cases hkj : k < j
              · exact hPrev k hkj
              · have hkj' : k = j := by omega
                subst hkj'; exact hc)⟩
  · exfalso
    have : (rdU32At pkgBs opOff).toNat ≠ 19 := fun h => hNe19 (by rw [h]; rfl)
    omega

private theorem mwCheckGateHi_wp_8_10 (Γ : Env)
    (_hIte : ∀ xs m Q X, waCheckIteSpec xs m Q X →
      Γ "wa_check_ite" [i64, i32, i32, i32, i32, i64] [i64] xs m Q X)
    (_hCmp : ∀ xs m Q X, waCheckCmpSpec xs m Q X →
      Γ "wa_check_cmp" [i64, i64, i64, i64, i64, i64] [i64] xs m Q X)
    (_hEq : ∀ xs m Q X, waCheckEqSpec xs m Q X →
      Γ "wa_check_eq" [i64, i64, i64, i64, i64, i64] [i64] xs m Q X)
    (hSh : ∀ xs m Q X, waCheckShiftSpec xs m Q X →
      Γ "wa_check_shift" [i64, i64, i64, i64, i64, i64] [i64] xs m Q X) :
    ∀ xs m Q X, mwCheckGateSpec 8 10 xs m Q X → Func.wp Γ mwCheckGateHiBody xs m Q X := by
  rintro ⟨pkg, cec, wit, opOffV, slotBaseV, sV, ⟨⟩⟩ m Q X
    ⟨pkgBs, cecBs, witBs, fnIdx, fr, slotBase, s, opOff, R, hCecWf, hMww, hSlLt, hTagLo, hTagHi,
      hOpEnd, hOutFit, hOutBd, hPrior, hOpEq, hSbEq, hSEq, hm, hQ⟩
  subst hOpEq hSbEq hSEq
  have hmP : (Eq (pkgBs.At pkg) ⋆ (Eq (cecBs.At cec) ⋆ Eq (witBs.At wit) ⋆ R)) m := sep_ac hm
  have hmC : (Eq (cecBs.At cec) ⋆ (Eq (pkgBs.At pkg) ⋆ Eq (witBs.At wit) ⋆ R)) m := sep_ac hm
  have hmW : (Eq (witBs.At wit) ⋆ (Eq (pkgBs.At pkg) ⋆ Eq (cecBs.At cec) ⋆ R)) m := sep_ac hm
  have hAGWf := hCecWf.toAigGatesWf
  have hCMag : rdU32At cecBs 0 = cec2Magic := hCecWf.2.2.1
  have hLay := mww_layout_bounds hMww
  rcases hMww with ⟨hP12, hP64, _, _, hW40, hW64, _, _, hFnsPos, hFnsBd, hFrPos, hFrBd,
    hSlBd, hSLBd, hAxBd, _, hWLen⟩
  let nFns := (rdU32At witBs 4).toNat; let nFr := (rdU32At witBs 8).toNat
  let nSl := (rdU32At witBs 12).toNat; let nSL := (rdU32At witBs 16).toNat
  let nAux := (rdU32At witBs 20).toNat
  let metaBase := mwwSlotMetaOff nFns nFr
  let slBase := mwwSlotLitsOff nFns nFr nSl
  let auxBase := mwwAuxOff nFns nFr nSl nSL
  let gSlot := slotBase + 1 + s
  let outOff := mwwSlotLitOff witBs nFns nFr gSlot
  let outW := mwwSlotWidth witBs nFns nFr gSlot
  let ax0 := mwwSlotAux witBs nFns nFr gSlot
  have hRet0 : Q (0#64, ()) m := hQ 0#64 (Or.inl rfl)
  have hMetaEq : 40 + 8 * (nFns + nFr) = metaBase := hLay.2.1.symm
  have hSlEq : metaBase + 12 * nSl = slBase := by
    dsimp only [metaBase, slBase]; rw [hLay.2.1, hLay.2.2.1]
  have hAuxEq : slBase + 4 * nSL = auxBase := by
    dsimp only [slBase, auxBase]; rw [hLay.2.2.1, hLay.2.2.2.1]
  have hSlBaseLt : slBase + 4 * nSL ≤ witBs.length := by
    dsimp only [slBase]; rw [hLay.2.2.1]; omega
  have hAuxBaseLt : auxBase + 4 * nAux ≤ witBs.length := by
    dsimp only [auxBase]; rw [hLay.2.2.2.1]; omega
  have hOutFit' : outOff + outW ≤ nSL := hOutFit
  have hGSlotEq : slotBase + (1 + s) = gSlot := by omega
  have hOp16 : opOff + 16 ≤ pkgBs.length := by
    have : (rdU32At pkgBs opOff).toNat = 8 ∨ (rdU32At pkgBs opOff).toNat = 9 ∨
        (rdU32At pkgBs opOff).toNat = 10 ∨ (rdU32At pkgBs opOff).toNat = 11 ∨
        (rdU32At pkgBs opOff).toNat = 12 ∨ (rdU32At pkgBs opOff).toNat = 13 ∨
        (rdU32At pkgBs opOff).toNat = 14 ∨ (rdU32At pkgBs opOff).toNat = 15 ∨
        (rdU32At pkgBs opOff).toNat = 16 ∨ (rdU32At pkgBs opOff).toNat = 17 ∨
        (rdU32At pkgBs opOff).toNat = 18 ∨ (rdU32At pkgBs opOff).toNat = 19 := by omega
    rcases this with h | h | h | h | h | h | h | h | h | h | h | h <;>
      rw [h] at hOpEnd <;> simp only [w2agOpBytes] at hOpEnd <;> omega
  have houtOffLt : outOff < 2 ^ 32 := (rdU32At witBs (metaBase + 12 * gSlot)).toNat_lt
  have houtWLt : outW < 2 ^ 32 := (rdU32At witBs (metaBase + 12 * gSlot + 4)).toNat_lt
  have hax0Lt : ax0 < 2 ^ 32 := (rdU32At witBs (metaBase + 12 * gSlot + 8)).toNat_lt
  dsimp only [Func.wp, mwCheckGateHiBody]; wa_step_straight
  refine ⟨_, loadVal_u32_At (off := 4) (by omega) hW64 hmW, ?_⟩
  refine ⟨_, loadVal_u32_At (off := 8) (by omega) hW64 hmW, ?_⟩
  refine ⟨_, loadVal_u32_At (off := 12) (by omega) hW64 hmW, ?_⟩
  refine ⟨_, loadVal_u32_At (off := 16) (by omega) hW64 hmW, ?_⟩
  refine ⟨_, loadVal_u32_At (off := 20) (by omega) hW64 hmW, ?_⟩
  simp only [extuw_toBitVec]
  rw [bv64_ofNat_add (by omega : nFns + nFr < 2 ^ 64),
    bv64_8mul_toNat (by omega : nFns + nFr < 2 ^ 64),
    bv64_lit_add wit 40 (8 * (nFns + nFr)) (by omega), hMetaEq,
    bv64_mul_lit nSl 12 (by omega) (by omega) (by decide), show nSl * 12 = 12 * nSl by omega,
    bv64_add_ofNat wit (by omega : metaBase + 12 * nSl < 2 ^ 64), hSlEq,
    show (BitVec.ofNat 64 nSL <<< 2) = BitVec.ofNat 64 (4 * nSL) by
      simpa [Nat.mul_comm] using bv64_shl_nat (n := nSL) (s := 2) (by omega),
    bv64_add_ofNat wit (by omega : slBase + 4 * nSL < 2 ^ 64), hAuxEq,
    bv64_lit_add_ofNat 1 s (by omega), bv64_ofNat_add (by omega : slotBase + (1 + s) < 2 ^ 64),
    hGSlotEq, bv64_mul_lit gSlot 12 (by omega) (by omega) (by decide),
    show gSlot * 12 = 12 * gSlot by omega,
    bv64_add_ofNat wit (by omega : metaBase + 12 * gSlot < 2 ^ 64)]
  refine ⟨_, loadVal_u32_At (off := metaBase + 12 * gSlot) (by omega) hW64 hmW, ?_⟩
  rw [bv64_add_lit wit (metaBase + 12 * gSlot) 4 (by omega)]
  refine ⟨_, loadVal_u32_At (off := metaBase + 12 * gSlot + 4) (by omega) hW64 hmW, ?_⟩
  rw [bv64_add_lit wit (metaBase + 12 * gSlot) 8 (by omega)]
  refine ⟨_, loadVal_u32_At (off := metaBase + 12 * gSlot + 8) (by omega) hW64 hmW, ?_⟩
  refine ⟨_, loadVal_u32_At (off := opOff) (by omega) hP64 hmP, ?_⟩
  rw [bv64_add_lit pkg opOff 4 (by omega)]
  refine ⟨_, loadVal_u32_At (off := opOff + 4) (by omega) hP64 hmP, ?_⟩
  rw [bv64_add_lit pkg opOff 8 (by omega)]
  refine ⟨_, loadVal_u32_At (off := opOff + 8) (by omega) hP64 hmP, ?_⟩
  rw [bv64_add_lit pkg opOff 12 (by omega)]
  refine ⟨_, loadVal_u32_At (off := opOff + 12) (by omega) hP64 hmP, ?_⟩
  simp only [extuw_toBitVec]
  let p0 := (rdU32At pkgBs (opOff + 4)).toNat
  let p1 := (rdU32At pkgBs (opOff + 8)).toNat
  let p2 := (rdU32At pkgBs (opOff + 12)).toNat
  have hp0Lt : p0 < 2 ^ 32 := (rdU32At pkgBs (opOff + 4)).toNat_lt
  have hp1Lt : p1 < 2 ^ 32 := (rdU32At pkgBs (opOff + 8)).toNat_lt
  have hp2Lt : p2 < 2 ^ 32 := (rdU32At pkgBs (opOff + 12)).toNat_lt
  have houtOffEq : (rdU32At witBs (metaBase + 12 * gSlot)).toNat = outOff := rfl
  have hax0Eq : (rdU32At witBs (metaBase + 12 * gSlot + 8)).toNat = ax0 := rfl
  rw [houtOffEq, hax0Eq,
    show (BitVec.ofNat 64 outOff <<< 2) = BitVec.ofNat 64 (4 * outOff) by
      simpa [Nat.mul_comm] using bv64_shl_nat (n := outOff) (s := 2) (by omega),
    bv64_add_ofNat wit (by omega : slBase + 4 * outOff < 2 ^ 64),
    show (BitVec.ofNat 64 ax0 <<< 2) = BitVec.ofNat 64 (4 * ax0) by
      simpa [Nat.mul_comm] using bv64_shl_nat (n := ax0) (s := 2) (by omega),
    bv64_add_ofNat wit (by omega : auxBase + 4 * ax0 < 2 ^ 64)]
  refine wp_jnz_eq_split (fun hT19 => ?_) (fun _ => ?_)
  · exfalso; have := (bv64_ofNat_eq_iff (y := 19) (by omega) (by decide)).mp hT19; omega
  · wa_step_straight; rw [bv64_lit_ule (by decide) (by omega)]
    refine wp_jnz_split (fun hGe8 => ?_) (fun _ => by t_wp_unfold; exact hRet0)
    have hge8N : 8 ≤ (rdU32At pkgBs opOff).toNat := of_decide_eq_true hGe8
    wa_step_straight; rw [bv64_ule_lit (y := 10) (by omega) (by decide)]
    refine wp_jnz_split (fun hLe10 => ?_) (fun hGt10 => ?_)
    · -- Cases 8, 9, 10: shl/lshr/ashr(w=p0, nw=p1, a=p2, s=p3)
      have hle10N : (rdU32At pkgBs opOff).toNat ≤ 10 := of_decide_eq_true hLe10
      have h8910 : (rdU32At pkgBs opOff).toNat = 8 ∨ (rdU32At pkgBs opOff).toNat = 9 ∨
          (rdU32At pkgBs opOff).toNat = 10 := by omega
      have hOp20 : opOff + 20 ≤ pkgBs.length := by
        rcases h8910 with h | h | h <;> rw [h] at hOpEnd <;> simp only [w2agOpBytes] at hOpEnd <;>
          omega
      wa_step_straight; rw [bv64_add_lit pkg opOff 16 (by omega)]
      refine ⟨_, loadVal_u32_At (off := opOff + 16) (by omega) hP64 hmP, ?_⟩
      simp only [extuw_toBitVec]
      let p3 := (rdU32At pkgBs (opOff + 16)).toNat
      have hp3Lt : p3 < 2 ^ 32 := (rdU32At pkgBs (opOff + 16)).toNat_lt
      refine wp_jnz_eq_split (fun hWEq => ?_) (fun _ => by t_wp_unfold; exact hRet0)
      have hOutWEq : outW = p0 := (bv64_ofNat_eq_iff (by omega) (by omega)).mp hWEq
      wa_step_straight; rw [bv64_ult_lit (by omega) (by decide)]
      refine wp_jnz_split (fun hWBd => ?_) (fun _ => by t_wp_unfold; exact hRet0)
      have hp024 : p0 < 2 ^ 24 := of_decide_eq_true hWBd
      wa_step_straight; rw [bv64_ult_lit (by omega) (by decide)]
      refine wp_jnz_split (fun hNwBd => ?_) (fun _ => by t_wp_unfold; exact hRet0)
      have hp124 : p1 < 2 ^ 24 := of_decide_eq_true hNwBd
      wa_step_straight; rw [bv64_ult_ofNat (by omega) (by omega)]
      refine wp_jnz_split (fun hALt => ?_) (fun _ => by t_wp_unfold; exact hRet0)
      have haLt : p2 < 1 + s := of_decide_eq_true hALt
      wa_step_straight; rw [bv64_ult_ofNat (by omega) (by omega)]
      refine wp_jnz_split (fun hSLt => ?_) (fun _ => by t_wp_unfold; exact hRet0)
      have hsLt : p3 < 1 + s := of_decide_eq_true hSLt
      wa_step_straight
      rw [bv64_ofNat_add (by omega : slotBase + p2 < 2 ^ 64),
        bv64_mul_lit (slotBase + p2) 12 (by omega) (by omega) (by decide),
        show (slotBase + p2) * 12 = 12 * (slotBase + p2) by omega,
        bv64_add_ofNat wit (by omega : metaBase + 12 * (slotBase + p2) < 2 ^ 64)]
      refine ⟨_, loadVal_u32_At (off := metaBase + 12 * (slotBase + p2)) (by omega) hW64 hmW, ?_⟩
      rw [bv64_add_lit wit (metaBase + 12 * (slotBase + p2)) 4 (by omega)]
      refine ⟨_, loadVal_u32_At (off :=
        metaBase + 12 * (slotBase + p2) + 4) (by omega) hW64 hmW, ?_⟩
      rw [bv64_ofNat_add (by omega : slotBase + p3 < 2 ^ 64),
        bv64_mul_lit (slotBase + p3) 12 (by omega) (by omega) (by decide),
        show (slotBase + p3) * 12 = 12 * (slotBase + p3) by omega,
        bv64_add_ofNat wit (by omega : metaBase + 12 * (slotBase + p3) < 2 ^ 64)]
      refine ⟨_, loadVal_u32_At (off := metaBase + 12 * (slotBase + p3)) (by omega) hW64 hmW, ?_⟩
      rw [bv64_add_lit wit (metaBase + 12 * (slotBase + p3)) 4 (by omega)]
      refine ⟨_, loadVal_u32_At (off :=
        metaBase + 12 * (slotBase + p3) + 4) (by omega) hW64 hmW, ?_⟩
      simp only [extuw_toBitVec]
      let aOff := mwwSlotLitOff witBs nFns nFr (slotBase + p2)
      let aW := mwwSlotWidth witBs nFns nFr (slotBase + p2)
      let sOff := mwwSlotLitOff witBs nFns nFr (slotBase + p3)
      let sW := mwwSlotWidth witBs nFns nFr (slotBase + p3)
      have haFit : aOff + aW ≤ nSL := hPrior p2 haLt
      have hsFit : sOff + sW ≤ nSL := hPrior p3 hsLt
      have haWLt : aW < 2 ^ 32 := (rdU32At witBs (metaBase + 12 * (slotBase + p2) + 4)).toNat_lt
      have hsWLt : sW < 2 ^ 32 := (rdU32At witBs (metaBase + 12 * (slotBase + p3) + 4)).toNat_lt
      refine wp_jnz_eq_split (fun hAW => ?_) (fun _ => by t_wp_unfold; exact hRet0)
      have haW : aW = p0 := (bv64_ofNat_eq_iff (by omega) (by omega)).mp hAW
      wa_step_straight
      refine wp_jnz_eq_split (fun hSW => ?_) (fun _ => by t_wp_unfold; exact hRet0)
      have hsW : sW = p1 := (bv64_ofNat_eq_iff (by omega) (by omega)).mp hSW
      wa_step_straight
      have h3pLt52 : 3 * p0 * p1 < 2 ^ 52 := by
        have h1 : 3 * p0 < 3 * 2 ^ 24 := by omega
        have := Nat.mul_lt_mul_of_lt_of_lt h1 hp124; omega
      have h3pLt64 : 3 * p0 * p1 < 2 ^ 64 := Nat.lt_trans h3pLt52 (by decide)
      rw [bv64_mul_lit p0 3 (by omega) (by omega) (by decide), show p0 * 3 = 3 * p0 by omega,
        bv64_mul_ofNat h3pLt64 (by omega) (by omega),
        bv64_ofNat_add (by omega : ax0 + 3 * p0 * p1 < 2 ^ 64),
        bv64_ule_ofNat (by omega) (by omega)]
      refine wp_jnz_split (fun hAxOk => ?_) (fun _ => by t_wp_unfold; exact hRet0)
      have haxFit : ax0 + 3 * p1 * p0 ≤ nAux := by
        have := of_decide_eq_true hAxOk
        rw [show 3 * p1 * p0 = 3 * p0 * p1 by rw [Nat.mul_assoc, Nat.mul_comm p1 p0,
          ← Nat.mul_assoc]]
        exact this
      wa_step_straight
      have haOffEq : (rdU32At witBs (metaBase + 12 * (slotBase + p2))).toNat = aOff := rfl
      have hsOffEq : (rdU32At witBs (metaBase + 12 * (slotBase + p3))).toNat = sOff := rfl
      let kind := (rdU32At pkgBs opOff).toNat - 8
      rw [haOffEq, hsOffEq,
        show (BitVec.ofNat 64 aOff <<< 2) = BitVec.ofNat 64 (4 * aOff) by
          simpa [Nat.mul_comm] using bv64_shl_nat (n := aOff) (s := 2) (by omega),
        bv64_add_ofNat wit (by omega : slBase + 4 * aOff < 2 ^ 64),
        show (BitVec.ofNat 64 sOff <<< 2) = BitVec.ofNat 64 (4 * sOff) by
          simpa [Nat.mul_comm] using bv64_shl_nat (n := sOff) (s := 2) (by omega),
        bv64_add_ofNat wit (by omega : slBase + 4 * sOff < 2 ^ 64),
        bv64_sub_lit (rdU32At pkgBs opOff).toNat 8 (by omega) (by omega),
        bv64_shl_nat (n := p1) (s := 24) (by omega),
        bv64_shl_nat (n := kind) (s := 48) (by omega),
        bv64_pack_shift hp024 hp124 (by omega : kind < 3)]
      have h12 : 12 * p0 * p1 = 4 * (3 * p1 * p0) := by
        rw [show 12 * p0 = 4 * (3 * p0) by omega, Nat.mul_assoc, Nat.mul_assoc,
          Nat.mul_comm p0 p1, ← Nat.mul_assoc]
        exact Nat.mul_assoc 4 3 (p1 * p0) |>.trans (by rw [Nat.mul_assoc])
      refine stepCall (fun (rc, ()) m1 => m = m1 ∧ (rc = 0#64 ∨ (rc = 1#64 ∧
          ModOpPost pkgBs cecBs witBs fnIdx fr slotBase s opOff)))
        (hSh (cec, _, _, _, _, _, ()) m _ X ⟨cecBs, witBs, wit, slBase + 4 * aOff,
          slBase + 4 * sOff, slBase + 4 * outOff, auxBase + 4 * ax0, p0, p1, kind, _, _,
          hAGWf, hW64, hp024, hp124, by omega, by omega, by omega, by omega, by rw [h12]; omega,
          rfl, rfl, rfl, rfl, rfl, hmC, hmW, fun rc h => ⟨rfl, by
            rcases h with rfl | ⟨rfl, hsh⟩
            · exact Or.inl rfl
            · right; refine ⟨rfl, fun g hA hSz hNd => ?_⟩
              have hBody :
                  outOff + outW ≤ nSL ∧ outW ≤ waMaxWidth ∧ outW = p0 ∧
                  p0 < 2 ^ 24 ∧ p1 < 2 ^ 24 ∧ p2 < 1 + s ∧ p3 < 1 + s ∧
                  aW = p0 ∧ sW = p1 ∧ ax0 + 3 * p1 * p0 ≤ nAux ∧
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
                refine ⟨hOutFit, hOutBd, hOutWEq, hp024, hp124, haLt, hsLt, haW, hsW, haxFit,
                  fun p hp j hj => ?_, fun j hj => ?_⟩
                · have hi := checkIteRaw_to_cec_aig hCMag hA hSz hNd (hsh.1 p hp j hj)
                  have h12p (q : Nat) : 12 * p0 * q = 4 * (3 * p0 * q) := by
                    rw [show 12 * p0 = 4 * (3 * p0) by omega, Nat.mul_assoc]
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
                      mwwSlotLit witBs nFns nFr nSl (slotBase + p3) p := rdU32At_congr (by omega)
                  have hX0 : rdU32At witBs (auxBase + 4 * ax0 + 12 * p0 * p + 4 * p0 + 8 * j) =
                      mwwAuxLit witBs nFns nFr nSl nSL (ax0 + (3 * p0 * p + p0 + 2 * j)) :=
                    rdU32At_congr (by rw [h12p]; omega)
                  have hX1 : rdU32At witBs (auxBase + 4 * ax0 + 12 * p0 * p + 4 * p0 + 8 * j + 4) =
                      mwwAuxLit witBs nFns nFr nSl nSL (ax0 + (3 * p0 * p + p0 + 2 * j + 1)) :=
                    rdU32At_congr (by rw [h12p]; omega)
                  have hPrevJ := congrFun hPrev j
                  simpa only [hPrev, hPrevJ, hRes, hSp, hX0, hX1] using hi
                · have hSlO : rdU32At witBs (slBase + 4 * outOff + 4 * j) =
                      mwwSlotLit witBs nFns nFr nSl (slotBase + (1 + s)) j := by
                    change rdU32At witBs _ =
                      rdU32At witBs (slBase + 4 * (mwwSlotLitOff witBs nFns nFr (slotBase +
                      (1 + s)) + j))
                    rw [hGSlotEq]; exact rdU32At_congr (by omega)
                  have hRhs : (if p1 = 0 then rdU32At witBs (slBase + 4 * aOff + 4 * j)
                      else rdU32At witBs (auxBase + 4 * ax0 + 12 * p0 * (p1 - 1) + 4 * j)) =
                      (if p1 = 0 then mwwSlotLit witBs nFns nFr nSl (slotBase + p2) j
                      else mwwAuxLit witBs nFns nFr nSl nSL (ax0 + (3 * p0 * (p1 - 1) + j))) := by
                    cases p1 with
                    | zero => simp only [↓reduceIte, mwwSlotLit]; exact rdU32At_congr (by omega)
                    | succ n =>
                        simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, mwwAuxLit]
                        have h12n : 12 * p0 * n = 4 * (3 * p0 * n) := by
                          rw [show 12 * p0 = 4 * (3 * p0) by omega, Nat.mul_assoc]
                        exact rdU32At_congr (by rw [h12n]; omega)
                  simpa only [hSlO, hRhs] using hsh.2 j hj
              rcases h8910 with h | h | h <;>
                (dsimp only [ModOpWitOk]; rw [h]; simpa only [kind, h] using hBody)⟩⟩)
        fun ⟨rc1, ⟨⟩⟩ m1 ⟨hm1, hrc1⟩ => by rcases hm1 with rfl; t_wp_unfold; exact hQ rc1 hrc1
    · exfalso; have := of_decide_eq_false hGt10; omega

private theorem mwCheckGateHi_wp_11_18 (Γ : Env)
    (_hIte : ∀ xs m Q X, waCheckIteSpec xs m Q X →
      Γ "wa_check_ite" [i64, i32, i32, i32, i32, i64] [i64] xs m Q X)
    (hCmp : ∀ xs m Q X, waCheckCmpSpec xs m Q X →
      Γ "wa_check_cmp" [i64, i64, i64, i64, i64, i64] [i64] xs m Q X)
    (hEq : ∀ xs m Q X, waCheckEqSpec xs m Q X →
      Γ "wa_check_eq" [i64, i64, i64, i64, i64, i64] [i64] xs m Q X)
    (_hSh : ∀ xs m Q X, waCheckShiftSpec xs m Q X →
      Γ "wa_check_shift" [i64, i64, i64, i64, i64, i64] [i64] xs m Q X) :
    ∀ xs m Q X, mwCheckGateSpec 11 18 xs m Q X → Func.wp Γ mwCheckGateHiBody xs m Q X := by
  rintro ⟨pkg, cec, wit, opOffV, slotBaseV, sV, ⟨⟩⟩ m Q X
    ⟨pkgBs, cecBs, witBs, fnIdx, fr, slotBase, s, opOff, R, hCecWf, hMww, hSlLt, hTagLo, hTagHi,
      hOpEnd, hOutFit, hOutBd, hPrior, hOpEq, hSbEq, hSEq, hm, hQ⟩
  subst hOpEq hSbEq hSEq
  have hmP : (Eq (pkgBs.At pkg) ⋆ (Eq (cecBs.At cec) ⋆ Eq (witBs.At wit) ⋆ R)) m := sep_ac hm
  have hmC : (Eq (cecBs.At cec) ⋆ (Eq (pkgBs.At pkg) ⋆ Eq (witBs.At wit) ⋆ R)) m := sep_ac hm
  have hmW : (Eq (witBs.At wit) ⋆ (Eq (pkgBs.At pkg) ⋆ Eq (cecBs.At cec) ⋆ R)) m := sep_ac hm
  have hAGWf := hCecWf.toAigGatesWf
  have hCMag : rdU32At cecBs 0 = cec2Magic := hCecWf.2.2.1
  have hLay := mww_layout_bounds hMww
  rcases hMww with ⟨hP12, hP64, _, _, hW40, hW64, _, _, hFnsPos, hFnsBd, hFrPos, hFrBd,
    hSlBd, hSLBd, hAxBd, _, hWLen⟩
  let nFns := (rdU32At witBs 4).toNat; let nFr := (rdU32At witBs 8).toNat
  let nSl := (rdU32At witBs 12).toNat; let nSL := (rdU32At witBs 16).toNat
  let nAux := (rdU32At witBs 20).toNat
  let metaBase := mwwSlotMetaOff nFns nFr
  let slBase := mwwSlotLitsOff nFns nFr nSl
  let auxBase := mwwAuxOff nFns nFr nSl nSL
  let gSlot := slotBase + 1 + s
  let outOff := mwwSlotLitOff witBs nFns nFr gSlot
  let outW := mwwSlotWidth witBs nFns nFr gSlot
  let ax0 := mwwSlotAux witBs nFns nFr gSlot
  have hRet0 : Q (0#64, ()) m := hQ 0#64 (Or.inl rfl)
  have hMetaEq : 40 + 8 * (nFns + nFr) = metaBase := hLay.2.1.symm
  have hSlEq : metaBase + 12 * nSl = slBase := by
    dsimp only [metaBase, slBase]; rw [hLay.2.1, hLay.2.2.1]
  have hAuxEq : slBase + 4 * nSL = auxBase := by
    dsimp only [slBase, auxBase]; rw [hLay.2.2.1, hLay.2.2.2.1]
  have hSlBaseLt : slBase + 4 * nSL ≤ witBs.length := by
    dsimp only [slBase]; rw [hLay.2.2.1]; omega
  have hAuxBaseLt : auxBase + 4 * nAux ≤ witBs.length := by
    dsimp only [auxBase]; rw [hLay.2.2.2.1]; omega
  have hOutFit' : outOff + outW ≤ nSL := hOutFit
  have hGSlotEq : slotBase + (1 + s) = gSlot := by omega
  have hOp16 : opOff + 16 ≤ pkgBs.length := by
    have : (rdU32At pkgBs opOff).toNat = 8 ∨ (rdU32At pkgBs opOff).toNat = 9 ∨
        (rdU32At pkgBs opOff).toNat = 10 ∨ (rdU32At pkgBs opOff).toNat = 11 ∨
        (rdU32At pkgBs opOff).toNat = 12 ∨ (rdU32At pkgBs opOff).toNat = 13 ∨
        (rdU32At pkgBs opOff).toNat = 14 ∨ (rdU32At pkgBs opOff).toNat = 15 ∨
        (rdU32At pkgBs opOff).toNat = 16 ∨ (rdU32At pkgBs opOff).toNat = 17 ∨
        (rdU32At pkgBs opOff).toNat = 18 ∨ (rdU32At pkgBs opOff).toNat = 19 := by omega
    rcases this with h | h | h | h | h | h | h | h | h | h | h | h <;>
      rw [h] at hOpEnd <;> simp only [w2agOpBytes] at hOpEnd <;> omega
  have houtOffLt : outOff < 2 ^ 32 := (rdU32At witBs (metaBase + 12 * gSlot)).toNat_lt
  have houtWLt : outW < 2 ^ 32 := (rdU32At witBs (metaBase + 12 * gSlot + 4)).toNat_lt
  have hax0Lt : ax0 < 2 ^ 32 := (rdU32At witBs (metaBase + 12 * gSlot + 8)).toNat_lt
  dsimp only [Func.wp, mwCheckGateHiBody]; wa_step_straight
  refine ⟨_, loadVal_u32_At (off := 4) (by omega) hW64 hmW, ?_⟩
  refine ⟨_, loadVal_u32_At (off := 8) (by omega) hW64 hmW, ?_⟩
  refine ⟨_, loadVal_u32_At (off := 12) (by omega) hW64 hmW, ?_⟩
  refine ⟨_, loadVal_u32_At (off := 16) (by omega) hW64 hmW, ?_⟩
  refine ⟨_, loadVal_u32_At (off := 20) (by omega) hW64 hmW, ?_⟩
  simp only [extuw_toBitVec]
  rw [bv64_ofNat_add (by omega : nFns + nFr < 2 ^ 64),
    bv64_8mul_toNat (by omega : nFns + nFr < 2 ^ 64),
    bv64_lit_add wit 40 (8 * (nFns + nFr)) (by omega), hMetaEq,
    bv64_mul_lit nSl 12 (by omega) (by omega) (by decide), show nSl * 12 = 12 * nSl by omega,
    bv64_add_ofNat wit (by omega : metaBase + 12 * nSl < 2 ^ 64), hSlEq,
    show (BitVec.ofNat 64 nSL <<< 2) = BitVec.ofNat 64 (4 * nSL) by
      simpa [Nat.mul_comm] using bv64_shl_nat (n := nSL) (s := 2) (by omega),
    bv64_add_ofNat wit (by omega : slBase + 4 * nSL < 2 ^ 64), hAuxEq,
    bv64_lit_add_ofNat 1 s (by omega), bv64_ofNat_add (by omega : slotBase + (1 + s) < 2 ^ 64),
    hGSlotEq, bv64_mul_lit gSlot 12 (by omega) (by omega) (by decide),
    show gSlot * 12 = 12 * gSlot by omega,
    bv64_add_ofNat wit (by omega : metaBase + 12 * gSlot < 2 ^ 64)]
  refine ⟨_, loadVal_u32_At (off := metaBase + 12 * gSlot) (by omega) hW64 hmW, ?_⟩
  rw [bv64_add_lit wit (metaBase + 12 * gSlot) 4 (by omega)]
  refine ⟨_, loadVal_u32_At (off := metaBase + 12 * gSlot + 4) (by omega) hW64 hmW, ?_⟩
  rw [bv64_add_lit wit (metaBase + 12 * gSlot) 8 (by omega)]
  refine ⟨_, loadVal_u32_At (off := metaBase + 12 * gSlot + 8) (by omega) hW64 hmW, ?_⟩
  refine ⟨_, loadVal_u32_At (off := opOff) (by omega) hP64 hmP, ?_⟩
  rw [bv64_add_lit pkg opOff 4 (by omega)]
  refine ⟨_, loadVal_u32_At (off := opOff + 4) (by omega) hP64 hmP, ?_⟩
  rw [bv64_add_lit pkg opOff 8 (by omega)]
  refine ⟨_, loadVal_u32_At (off := opOff + 8) (by omega) hP64 hmP, ?_⟩
  rw [bv64_add_lit pkg opOff 12 (by omega)]
  refine ⟨_, loadVal_u32_At (off := opOff + 12) (by omega) hP64 hmP, ?_⟩
  simp only [extuw_toBitVec]
  let p0 := (rdU32At pkgBs (opOff + 4)).toNat
  let p1 := (rdU32At pkgBs (opOff + 8)).toNat
  let p2 := (rdU32At pkgBs (opOff + 12)).toNat
  have hp0Lt : p0 < 2 ^ 32 := (rdU32At pkgBs (opOff + 4)).toNat_lt
  have hp1Lt : p1 < 2 ^ 32 := (rdU32At pkgBs (opOff + 8)).toNat_lt
  have hp2Lt : p2 < 2 ^ 32 := (rdU32At pkgBs (opOff + 12)).toNat_lt
  have houtOffEq : (rdU32At witBs (metaBase + 12 * gSlot)).toNat = outOff := rfl
  have hax0Eq : (rdU32At witBs (metaBase + 12 * gSlot + 8)).toNat = ax0 := rfl
  rw [houtOffEq, hax0Eq,
    show (BitVec.ofNat 64 outOff <<< 2) = BitVec.ofNat 64 (4 * outOff) by
      simpa [Nat.mul_comm] using bv64_shl_nat (n := outOff) (s := 2) (by omega),
    bv64_add_ofNat wit (by omega : slBase + 4 * outOff < 2 ^ 64),
    show (BitVec.ofNat 64 ax0 <<< 2) = BitVec.ofNat 64 (4 * ax0) by
      simpa [Nat.mul_comm] using bv64_shl_nat (n := ax0) (s := 2) (by omega),
    bv64_add_ofNat wit (by omega : auxBase + 4 * ax0 < 2 ^ 64)]
  refine wp_jnz_eq_split (fun hT19 => ?_) (fun _ => ?_)
  · exfalso; have := (bv64_ofNat_eq_iff (y := 19) (by omega) (by decide)).mp hT19; omega
  · wa_step_straight; rw [bv64_lit_ule (by decide) (by omega)]
    refine wp_jnz_split (fun hGe8 => ?_) (fun _ => by t_wp_unfold; exact hRet0)
    have hge8N : 8 ≤ (rdU32At pkgBs opOff).toNat := of_decide_eq_true hGe8
    wa_step_straight; rw [bv64_ule_lit (y := 10) (by omega) (by decide)]
    refine wp_jnz_split (fun hLe10 => ?_) (fun hGt10 => ?_)
    · exfalso; have := of_decide_eq_true hLe10; omega
    · -- Cases 11 (eq), 12 (ult), 13 (slt)
      have hGt10N : 11 ≤ (rdU32At pkgBs opOff).toNat := by
        have hNotLe : ¬ (rdU32At pkgBs opOff).toNat ≤ 10 := of_decide_eq_false hGt10
        omega
      wa_step_straight
      refine wp_jnz_eq_split (fun hWEq1 => ?_) (fun _ => by t_wp_unfold; exact hRet0)
      have hOutWEq : outW = 1 := (bv64_ofNat_eq_iff (by omega) (by decide)).mp hWEq1
      wa_step_straight; rw [bv64_ult_ofNat (by omega) (by omega)]
      refine wp_jnz_split (fun hALt => ?_) (fun _ => by t_wp_unfold; exact hRet0)
      have haLt : p1 < 1 + s := of_decide_eq_true hALt
      wa_step_straight; rw [bv64_ult_ofNat (by omega) (by omega)]
      refine wp_jnz_split (fun hBLt => ?_) (fun _ => by t_wp_unfold; exact hRet0)
      have hbLt : p2 < 1 + s := of_decide_eq_true hBLt
      wa_step_straight
      rw [bv64_ofNat_add (by omega : slotBase + p1 < 2 ^ 64),
        bv64_mul_lit (slotBase + p1) 12 (by omega) (by omega) (by decide),
        show (slotBase + p1) * 12 = 12 * (slotBase + p1) by omega,
        bv64_add_ofNat wit (by omega : metaBase + 12 * (slotBase + p1) < 2 ^ 64)]
      refine ⟨_, loadVal_u32_At (off := metaBase + 12 * (slotBase + p1)) (by omega) hW64 hmW, ?_⟩
      rw [bv64_add_lit wit (metaBase + 12 * (slotBase + p1)) 4 (by omega)]
      refine ⟨_, loadVal_u32_At (off :=
        metaBase + 12 * (slotBase + p1) + 4) (by omega) hW64 hmW, ?_⟩
      rw [bv64_ofNat_add (by omega : slotBase + p2 < 2 ^ 64),
        bv64_mul_lit (slotBase + p2) 12 (by omega) (by omega) (by decide),
        show (slotBase + p2) * 12 = 12 * (slotBase + p2) by omega,
        bv64_add_ofNat wit (by omega : metaBase + 12 * (slotBase + p2) < 2 ^ 64)]
      refine ⟨_, loadVal_u32_At (off := metaBase + 12 * (slotBase + p2)) (by omega) hW64 hmW, ?_⟩
      rw [bv64_add_lit wit (metaBase + 12 * (slotBase + p2)) 4 (by omega)]
      refine ⟨_, loadVal_u32_At (off :=
        metaBase + 12 * (slotBase + p2) + 4) (by omega) hW64 hmW, ?_⟩
      simp only [extuw_toBitVec]
      let aOff := mwwSlotLitOff witBs nFns nFr (slotBase + p1)
      let aW := mwwSlotWidth witBs nFns nFr (slotBase + p1)
      let bOff := mwwSlotLitOff witBs nFns nFr (slotBase + p2)
      let bW := mwwSlotWidth witBs nFns nFr (slotBase + p2)
      have haFit : aOff + aW ≤ nSL := hPrior p1 haLt
      have hbFit : bOff + bW ≤ nSL := hPrior p2 hbLt
      have haWLt : aW < 2 ^ 32 := (rdU32At witBs (metaBase + 12 * (slotBase + p1) + 4)).toNat_lt
      have hbWLt : bW < 2 ^ 32 := (rdU32At witBs (metaBase + 12 * (slotBase + p2) + 4)).toNat_lt
      refine wp_jnz_eq_split (fun hAW => ?_) (fun _ => by t_wp_unfold; exact hRet0)
      have haW : aW = p0 := (bv64_ofNat_eq_iff (by omega) (by omega)).mp hAW
      wa_step_straight
      refine wp_jnz_eq_split (fun hBW => ?_) (fun _ => by t_wp_unfold; exact hRet0)
      have hbW : bW = p0 := (bv64_ofNat_eq_iff (by omega) (by omega)).mp hBW
      wa_step_straight
      have haOffEq : (rdU32At witBs (metaBase + 12 * (slotBase + p1))).toNat = aOff := rfl
      have hbOffEq : (rdU32At witBs (metaBase + 12 * (slotBase + p2))).toNat = bOff := rfl
      rw [haOffEq, hbOffEq,
        show (BitVec.ofNat 64 aOff <<< 2) = BitVec.ofNat 64 (4 * aOff) by
          simpa [Nat.mul_comm] using bv64_shl_nat (n := aOff) (s := 2) (by omega),
        bv64_add_ofNat wit (by omega : slBase + 4 * aOff < 2 ^ 64),
        show (BitVec.ofNat 64 bOff <<< 2) = BitVec.ofNat 64 (4 * bOff) by
          simpa [Nat.mul_comm] using bv64_shl_nat (n := bOff) (s := 2) (by omega),
        bv64_add_ofNat wit (by omega : slBase + 4 * bOff < 2 ^ 64)]
      refine wp_jnz_eq_split (fun hT11 => ?_) (fun hNe11 => ?_)
      · -- Case 11: eq
        have hTag11 : (rdU32At pkgBs opOff).toNat = 11 :=
          (bv64_ofNat_eq_iff (by omega) (by decide)).mp hT11
        wa_step_straight
        rw [show (BitVec.ofNat 64 p0 <<< 2) = BitVec.ofNat 64 (4 * p0) by
            simpa [Nat.mul_comm] using bv64_shl_nat (n := p0) (s := 2) (by omega),
          bv64_ofNat_add (by omega : ax0 + 4 * p0 < 2 ^ 64),
          bv64_ule_ofNat (by omega) (by omega)]
        refine wp_jnz_split (fun hAxOk => ?_) (fun _ => by t_wp_unfold; exact hRet0)
        have haxFit : ax0 + 4 * p0 ≤ nAux := of_decide_eq_true hAxOk
        refine stepCall (fun (rc, ()) m1 => m = m1 ∧ (rc = 0#64 ∨ (rc = 1#64 ∧
            ModOpPost pkgBs cecBs witBs fnIdx fr slotBase s opOff)))
          (hEq (cec, _, _, _, _, _, ()) m _ X ⟨cecBs, witBs, wit, slBase + 4 * aOff,
            slBase + 4 * bOff, slBase + 4 * outOff, auxBase + 4 * ax0, p0, _, _,
            hAGWf, hW64, hp0Lt, by omega, by omega, by omega, by omega,
            rfl, rfl, rfl, rfl, rfl, hmC, hmW, fun rc h => ⟨rfl, by
              rcases h with rfl | ⟨rfl, heq⟩
              · exact Or.inl rfl
              · right; refine ⟨rfl, fun g hA hSz hNd => ?_⟩
                dsimp only [ModOpWitOk]; rw [hTag11]
                refine ⟨hOutFit, hOutBd, hOutWEq, haLt, hbLt, haW, hbW, haxFit, fun j hj => ?_, ?_⟩
                · obtain ⟨hx, ha⟩ := heq.1 j hj
                  have hx' := checkXorRaw_to_cec_aig hCMag hA hSz hNd hx
                  have ha' := checkAndRaw_to_cec_aig hCMag hA hSz hNd ha
                  have hSlA : rdU32At witBs (slBase + 4 * aOff + 4 * j) =
                      mwwSlotLit witBs nFns nFr nSl (slotBase + p1) j := rdU32At_congr (by omega)
                  have hSlB : rdU32At witBs (slBase + 4 * bOff + 4 * j) =
                      mwwSlotLit witBs nFns nFr nSl (slotBase + p2) j := rdU32At_congr (by omega)
                  have hPrev : (if j = 0 then (1 : UInt32)
                      else rdU32At witBs (auxBase + 4 * ax0 + 16 * (j - 1) + 12)) =
                      (if j = 0 then 1
                      else mwwAuxLit witBs nFns nFr nSl nSL (ax0 + (4 * (j - 1) + 3))) := by
                    cases j <;> simp [mwwAuxLit]; exact rdU32At_congr (by omega)
                  have hF (d : Nat) : rdU32At witBs (auxBase + 4 * ax0 + 16 * j + 4 * d) =
                      mwwAuxLit witBs nFns nFr nSl nSL (ax0 + (4 * j + d)) :=
                    rdU32At_congr (by omega)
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
                    change rdU32At witBs _ =
                      rdU32At witBs (slBase + 4 * (mwwSlotLitOff witBs nFns nFr (slotBase +
                      (1 + s)) + 0))
                    rw [hGSlotEq]; exact rdU32At_congr (by omega)
                  have hRhs : (if p0 = 0 then (1 : UInt32)
                      else rdU32At witBs (auxBase + 4 * ax0 + 16 * (p0 - 1) + 12)) =
                      (if p0 = 0 then 1
                      else mwwAuxLit witBs nFns nFr nSl nSL (ax0 + (4 * (p0 - 1) + 3))) := by
                    cases p0 <;> simp [mwwAuxLit]; exact rdU32At_congr (by omega)
                  simpa only [hSlO, hRhs] using heq.2⟩⟩)
          fun ⟨rc1, ⟨⟩⟩ m1 ⟨hm1, hrc1⟩ => by rcases hm1 with rfl; t_wp_unfold; exact hQ rc1 hrc1
      · -- Cases 12 (ult) & 13 (slt)
        wa_step_straight; rw [bv64_ule_lit (by omega) (by decide)]
        refine wp_jnz_split (fun hLe13 => ?_) (fun _ => by t_wp_unfold; exact hRet0)
        have h1213 : (rdU32At pkgBs opOff).toNat = 12 ∨ (rdU32At pkgBs opOff).toNat = 13 := by
          have hle13N : (rdU32At pkgBs opOff).toNat ≤ 13 := of_decide_eq_true hLe13
          have hne11N : (rdU32At pkgBs opOff).toNat ≠ 11 := fun h => hNe11 (by rw [h]; rfl)
          omega
        wa_step_straight
        rw [bv64_mul_lit p0 9 (by omega) (by omega) (by decide), show p0 * 9 = 9 * p0 by omega,
          bv64_ofNat_add (by omega : ax0 + 9 * p0 < 2 ^ 64),
          bv64_ule_ofNat (by omega) (by omega)]
        refine wp_jnz_split (fun hAxOk => ?_) (fun _ => by t_wp_unfold; exact hRet0)
        have haxFit : ax0 + 9 * p0 ≤ nAux := of_decide_eq_true hAxOk
        wa_step_straight
        rw [bv64_sub_lit (rdU32At pkgBs opOff).toNat 12 (by omega) (by omega),
          show (BitVec.ofNat 64 p0 <<< 1) = BitVec.ofNat 64 (2 * p0) by
            simpa [Nat.mul_comm] using bv64_shl_nat (n := p0) (s := 1) (by omega),
          bv64_or_2mul_bit (by omega) (by omega)]
        let isSlt : Bool := (rdU32At pkgBs opOff).toNat == 13
        have hSltBit : (rdU32At pkgBs opOff).toNat - 12 = if isSlt then 1 else 0 := by
          rcases h1213 with h | h <;> simp [isSlt, h]
        rw [hSltBit]
        refine stepCall (fun (rc, ()) m1 => m = m1 ∧ (rc = 0#64 ∨ (rc = 1#64 ∧
            ModOpPost pkgBs cecBs witBs fnIdx fr slotBase s opOff)))
          (hCmp (cec, _, _, _, _, _, ()) m _ X ⟨cecBs, witBs, wit, slBase + 4 * aOff,
            slBase + 4 * bOff, slBase + 4 * outOff, auxBase + 4 * ax0, p0, isSlt, _, _,
            hAGWf, hW64, hp0Lt, by omega, by omega, by omega, by omega,
            rfl, rfl, rfl, rfl, rfl, hmC, hmW, fun rc h => ⟨rfl, by
              rcases h with rfl | ⟨rfl, hcmp⟩
              · exact Or.inl rfl
              · right; refine ⟨rfl, fun g hA hSz hNd => ?_⟩
                have hBody :
                    outOff + outW ≤ nSL ∧ outW ≤ waMaxWidth ∧ outW = 1 ∧
                    p1 < 1 + s ∧ p2 < 1 + s ∧ aW = p0 ∧ bW = p0 ∧ ax0 + 9 * p0 ≤ nAux ∧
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
                  have hSlO : rdU32At witBs (slBase + 4 * outOff) =
                      mwwSlotLit witBs nFns nFr nSl (slotBase + (1 + s)) 0 := by
                    change rdU32At witBs _ =
                      rdU32At witBs (slBase + 4 * (mwwSlotLitOff witBs nFns nFr (slotBase +
                      (1 + s)) + 0))
                    rw [hGSlotEq]; exact rdU32At_congr (by omega)
                  by_cases hp00 : p0 = 0
                  · simp only [hp00, ↓reduceIte] at hcmp
                    refine ⟨hOutFit, hOutBd, hOutWEq, haLt, hbLt, haW, hbW, haxFit,
                      fun j hj => by omega, ?_⟩
                    simp only [hp00, ↓reduceIte]; rw [← hSlO]; exact hcmp
                  · simp only [hp00, ↓reduceIte] at hcmp
                    refine ⟨hOutFit, hOutBd, hOutWEq, haLt, hbLt, haW, hbW, haxFit,
                      fun j hj => ?_, ?_⟩
                    · have hf := checkFaRaw_to_cec_aig hCMag hA hSz hNd (hcmp.1 j hj)
                      have hSlA : rdU32At witBs (slBase + 4 * aOff + 4 * j) =
                          mwwSlotLit witBs nFns nFr nSl (slotBase + p1) j :=
                            rdU32At_congr (by omega)
                      have hSlB : rdU32At witBs (slBase + 4 * bOff + 4 * j) =
                          mwwSlotLit witBs nFns nFr nSl (slotBase + p2) j :=
                            rdU32At_congr (by omega)
                      have hCin : (if j = 0 then (1 : UInt32)
                          else rdU32At witBs (auxBase + 4 * ax0 + 36 * (j - 1) + 32)) =
                          (if j = 0 then 1
                          else mwwAuxLit witBs nFns nFr nSl nSL (ax0 + (9 * (j - 1) + 8))) := by
                        cases j <;> simp [mwwAuxLit]; exact rdU32At_congr (by omega)
                      have hF (d : Nat) : rdU32At witBs (auxBase + 4 * ax0 + 36 * j + 4 * d) =
                          mwwAuxLit witBs nFns nFr nSl nSL (ax0 + (9 * j + d)) :=
                        rdU32At_congr (by omega)
                      have h0 := by simpa only [Nat.mul_zero, Nat.add_zero] using hF 0
                      simpa only [hSlA, hSlB, hCin, h0, hF 1, hF 2, hF 3, hF 4, hF 5, hF 6,
                        hF 7, hF 8] using hf
                    · simp only [hp00, ↓reduceIte]
                      have hRhs : rdU32At witBs (auxBase + 4 * ax0 + 36 * (p0 - 1) + 32) =
                          mwwAuxLit witBs nFns nFr nSl nSL (ax0 + (9 * (p0 - 1) + 8)) :=
                        rdU32At_congr (by omega)
                      simpa only [hp00, ↓reduceIte, hSlO, hRhs] using hcmp.2
                rcases h1213 with h | h <;>
                  (dsimp only [ModOpWitOk]; rw [h]; simpa only [isSlt, h] using hBody)⟩⟩)
          fun ⟨rc1, ⟨⟩⟩ m1 ⟨hm1, hrc1⟩ => by rcases hm1 with rfl; t_wp_unfold; exact hQ rc1 hrc1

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
    ⟨pkgBs, cecBs, witBs, fnIdx, fr, slotBase, s, opOff, R, hCecWf, hMww, hSlLt, hTagLo,
      hTagHi, hOpEnd, hOutFit, hOutBd, hPrior, hOpEq, hSbEq, hSEq, hm, hQ⟩
  by_cases h19 : (rdU32At pkgBs opOff).toNat = 19
  · exact mwCheckGateHi_wp_19 Γ hIte hCmp hEq hSh _ m Q X ⟨pkgBs, cecBs, witBs, fnIdx,
      fr, slotBase, s, opOff, R, hCecWf, hMww, hSlLt, by omega, by omega, hOpEnd, hOutFit,
      hOutBd, hPrior, hOpEq, hSbEq, hSEq, hm, hQ⟩
  · by_cases h10 : (rdU32At pkgBs opOff).toNat ≤ 10
    · exact mwCheckGateHi_wp_8_10 Γ hIte hCmp hEq hSh _ m Q X ⟨pkgBs, cecBs, witBs, fnIdx,
        fr, slotBase, s, opOff, R, hCecWf, hMww, hSlLt, hTagLo, h10, hOpEnd, hOutFit,
        hOutBd, hPrior, hOpEq, hSbEq, hSEq, hm, hQ⟩
    · exact mwCheckGateHi_wp_11_18 Γ hIte hCmp hEq hSh _ m Q X ⟨pkgBs, cecBs, witBs, fnIdx,
        fr, slotBase, s, opOff, R, hCecWf, hMww, hSlLt, by omega, by omega, hOpEnd, hOutFit,
        hOutBd, hPrior, hOpEq, hSbEq, hSEq, hm, hQ⟩

end

end LeanQbe.T.Examples.Quartz.Backend.WordAigNative
