/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.Convex.CscSpecs
public import LeanQbe.T.Examples.NumOpt.Proofs.Convex.CheckerHelpers
public import LeanQbe.T.Examples.NumOpt.Proofs.PrimalResMath
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude
import Init.Grind

/-!
# `NumOpt.Proofs.CscHelpers`: Shared Pure & Framing Lemmas for `BWN2` Sparse CSC Proofs

Zero-duplication shared library imported by all parallel `Proofs/Csc/*` leaf modules:
1. `BWN2` sizing bounds (`bwen2ProbBytesSize_eq_of_valid`, `bwen2ProbBytesSize_lt_2_60`).
2. Bidirectional `BWN2` wire-buffer split (`bwn2_probBuf_split`) and `work_csc_check_split`.
3. Exact `decodeBwn2ProbWords` reconstruction (`decodeBwn2ProbWords_of_parsed_validated`).
4. Monotonicity of `PrimalResRowState` in update count (`primalResRowState_mono`) for sparse
   scatter updates.
5. Sparse column Rump dot-product invariant (`CscDotAccState`, `cscDotAccState_init`,
   `cscDotAccState_step`, `cscDotAccState_enclosure`) bridged via `WireCsc.finSum_eq_csc_sum_slice`.
6. Group-accessor and `CscProbMem` framing helpers.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Proofs.CscHelpers

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC FC.Head LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.PrimalResMath
open LeanQbe.T.Examples.NumOpt.Proofs.CscSpecs
open LeanQbe.T.Examples.GrindCheckers.Common
open Float.Model

public section

/-! ## 1. `BWN2` Sizing Bounds -/

theorem bwen2ProbBytesSize_eq_of_valid {n p ng nnz : Nat}
    (hn1 : 1 ≤ n) (hnM : n ≤ bwenMaxDim) (hp1 : 1 ≤ p) (hpM : p ≤ bwenMaxDim)
    (hng : ng ≤ p) (hnnz : nnz ≤ n * p) :
    bwen2ProbBytesSize n p ng nnz =
      let base := bwen2WireHdrBytes + (p + 1) * 8 + bwenAlign8 (nnz * 4) + nnz * 8 +
        n * 8 + p * 40
      if ng > 0 then base + bwenAlign8 ((ng + 1) * 4) + bwenAlign8 (ng * 4) + ng * 8
      else base := by
  unfold bwenMaxDim at hnM hpM
  unfold bwen2ProbBytesSize bwenMaxDim
  have hfalse : (n == 0 || p == 0 || n > 1048576 || p > 1048576 ||
      ng > p || nnz > n * p) = false := by
    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not]
    omega
  simp only [hfalse, Bool.false_eq_true, ↓reduceIte]

theorem bwen2ProbBytesSize_lt_2_60 (n p ng nnz : Nat) :
    bwen2ProbBytesSize n p ng nnz < 2 ^ 60 := by
  unfold bwen2ProbBytesSize bwenMaxDim bwen2WireHdrBytes bwenAlign8
  split
  · decide
  · rename_i h
    simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or] at h
    dsimp only
    have hn : n ≤ 1048576 := by omega
    have hp : p ≤ 1048576 := by omega
    have hng : ng ≤ p := by omega
    have hnp : n * p ≤ 1048576 * 1048576 := Nat.mul_le_mul hn hp
    have hnnz : nnz ≤ n * p := by omega
    split <;> omega

/-! ## 2. Bidirectional `BWN2` Wire-Buffer & Work-Buffer Splits -/

theorem bwn2_probBuf_split {bufPtr probOutPtr : BitVec 64} {pws : List (BitVec 64)}
    {ps : BwenCscProbStruct} {pb : CscProbBufs} {R : Mem 64 → Prop}
    (hlay : ParsedCscProbLayout bufPtr pws ps pb) :
    ∃ Rtail : Mem 64 → Prop,
      (∀ m0, (bytes bufPtr (bytes64 pws) ⋆ BwenCscProbMem probOutPtr ps ⋆ R) m0 →
        (CscProbMem probOutPtr ps pb ⋆ Rtail) m0) ∧
      (∀ m0, (CscProbMem probOutPtr ps pb ⋆ Rtail) m0 →
        (bytes bufPtr (bytes64 pws) ⋆ BwenCscProbMem probOutPtr ps ⋆ R) m0) := by
  rcases hlay with ⟨h8, _, _, _, hnE, hpE, hngE, hnnzE, hn1, hnM, hp1, hpM, hngP, hnnzLe,
    hsz, _, hpCol, hpRow, hpVal, hpY, hpLp, hpLn, hpRho, hpLo, hpHi,
    hcolW, hrowW, hvalW, hyW, hlpW, hlnW, hrhoW, hloW, hhiW, hgPos, _⟩
  let n := ps.n.toNat; let p := ps.p.toNat
  let ng := ps.nGroups.toNat; let nnz := ps.nnz.toNat
  let offCol := 8
  let offRow := offCol + (p + 1)
  let wRow := bwenAlign8 (nnz * 4) / 8
  let offVal := offRow + wRow
  let offY := offVal + nnz
  let offLp := offY + n
  let offLn := offLp + p
  let offRho := offLn + p
  let offLo := offRho + p
  let offHi := offLo + p
  let offGPtr := offHi + p
  let wGPtr := bwenAlign8 ((ng + 1) * 4) / 8
  let offGKind := offGPtr + wGPtr
  let wGKind := bwenAlign8 (ng * 4) / 8
  let offGW := offGKind + wGKind
  have hlenLt : 8 * pws.length < 2 ^ 64 := by
    have hlt := bwen2ProbBytesSize_lt_2_60 n p ng nnz; omega
  have hrowA := bwenAlign8_div8_mul8 (nnz * 4)
  have hrowLen : nnz ≤ 2 * wRow := by dsimp only [wRow, bwenAlign8] at hrowA ⊢; omega
  have hlenEq : pws.length = if ng = 0 then offGPtr else offGW + ng := by
    have hsz' := hsz
    rw [bwen2ProbBytesSize_eq_of_valid hn1 hnM hp1 hpM hngP hnnzLe] at hsz'
    dsimp only [bwen2WireHdrBytes] at hsz'
    by_cases h0 : ng = 0
    · have hngt : ¬(ps.nGroups.toNat > 0) := by dsimp only [ng] at h0; omega
      simp only [hngt, ↓reduceIte] at hsz'; simp only [h0, ↓reduceIte]
      dsimp only [offGPtr, offHi, offLo, offRho, offLn, offLp, offY, offVal, offRow, offCol,
        wRow, n, p, ng, nnz] at hsz' hrowA ⊢
      omega
    · have hgt : ps.nGroups.toNat > 0 := by dsimp only [ng] at h0; omega
      simp only [hgt, ↓reduceIte] at hsz'; simp only [h0, ↓reduceIte]
      have h1 := bwenAlign8_div8_mul8 ((ps.nGroups.toNat + 1) * 4)
      have h2 := bwenAlign8_div8_mul8 (ps.nGroups.toNat * 4)
      dsimp only [offGW, offGKind, offGPtr, offHi, offLo, offRho, offLn, offLp, offY, offVal,
        offRow, offCol, wRow, wGPtr, wGKind, n, p, ng, nnz] at hsz' hrowA h1 h2 ⊢
      omega
  have hbytesEq : bytes bufPtr (bytes64 pws) = array64 bufPtr pws :=
    (array64_eq_bytes bufPtr pws (by omega)).symm
  have hgeCore : offGPtr ≤ pws.length := by
    by_cases h0 : ng = 0 <;>
      simp only [h0, ↓reduceIte] at hlenEq <;>
      dsimp only [offGW, offGKind, offGPtr, wGPtr, wGKind] at hlenEq ⊢ <;> omega
  have hSplitCore : array64 bufPtr pws =
      (array64 bufPtr (pws.take offCol) ⋆
        array64 ps.pColPtr pb.colPtrWs ⋆
        array (t := i32) ps.pRowIdx pb.rowIdxWs ⋆
        array (t := i32) (ps.pRowIdx + BitVec.ofNat 64 (4 * nnz))
          ((unpackU64ToU32 ((pws.drop offRow).take wRow)).drop nnz) ⋆
        array64 ps.pVals pb.valsWs ⋆
        array64 ps.pY pb.yWs ⋆
        array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
        array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆
        array64 ps.pHi pb.hiWs ⋆
        array64 (bufPtr + BitVec.ofNat 64 (8 * offGPtr)) (pws.drop offGPtr)) := by
    have step : ∀ (k len : Nat), k + len ≤ pws.length →
        array64 (bufPtr + BitVec.ofNat 64 (8 * k)) (pws.drop k) =
        (array64 (bufPtr + BitVec.ofNat 64 (8 * k)) ((pws.drop k).take len) ⋆
          array64 (bufPtr + BitVec.ofNat 64 (8 * (k + len))) (pws.drop (k + len))) := by
      intro k len hkl
      rw [array64_split_at _ (pws.drop k) len (by simp; omega), List.drop_drop,
        BitVec.add_assoc, ← BitVec.ofNat_add, show 8 * k + 8 * len = 8 * (k + len) by omega]
    rw [array64_split_at bufPtr pws offCol (by omega)]
    rw [step offCol (p + 1) (by omega)]
    rw [show offCol + (p + 1) = offRow from rfl, step offRow wRow (by omega)]
    rw [show offRow + wRow = offVal from rfl, step offVal nnz (by omega)]
    rw [show offVal + nnz = offY from rfl, step offY n (by omega)]
    rw [show offY + n = offLp from rfl, step offLp p (by omega)]
    rw [show offLp + p = offLn from rfl, step offLn p (by omega)]
    rw [show offLn + p = offRho from rfl, step offRho p (by omega)]
    rw [show offRho + p = offLo from rfl, step offLo p (by omega)]
    rw [show offLo + p = offHi from rfl, step offHi p (by omega)]
    rw [show offHi + p = offGPtr from rfl]
    rw [← hpCol, ← hpRow, ← hpVal, ← hpY, ← hpLp, ← hpLn, ← hpRho, ← hpLo, ← hpHi,
      ← hcolW, ← hvalW, ← hyW, ← hlpW, ← hlnW, ← hrhoW, ← hloW, ← hhiW]
    rw [array64_eq_array_i32_unpack ps.pRowIdx ((pws.drop offRow).take wRow),
      array_i32_split_at ps.pRowIdx _ nnz (by simp; omega), ← hrowW]
    ac_rfl
  by_cases hng0 : ng = 0
  · have hps0 : ps.nGroups = 0#64 := BitVec.eq_of_toNat_eq hng0
    refine ⟨array64 bufPtr (pws.take offCol) ⋆
        array (t := i32) (ps.pRowIdx + BitVec.ofNat 64 (4 * nnz))
          ((unpackU64ToU32 ((pws.drop offRow).take wRow)).drop nnz) ⋆
        array64 (bufPtr + BitVec.ofNat 64 (8 * offGPtr)) (pws.drop offGPtr) ⋆ R, ?_, ?_⟩
    · intro m0 hm0
      rw [hbytesEq, hSplitCore] at hm0
      unfold CscProbMem; simp only [hps0, ↓reduceIte, sep_emp]
      exact sep_cast hm0 (by ac_rfl)
    · intro m0 hm0
      unfold CscProbMem at hm0; simp only [hps0, ↓reduceIte, sep_emp] at hm0
      rw [hbytesEq, hSplitCore]
      exact sep_cast hm0 (by ac_rfl)
  · have hngPos' : ng > 0 := by omega
    have hpsNe : ps.nGroups ≠ 0#64 := fun h => hng0 (congrArg BitVec.toNat h)
    obtain ⟨hpGp, hpGk, hpGw, hgpW, hgkW, hgwW⟩ := hgPos hngPos'
    simp only [hng0, ↓reduceIte] at hlenEq
    have hGpLen : ng + 1 ≤ 2 * wGPtr := by
      have h1 := bwenAlign8_div8_mul8 ((ng + 1) * 4)
      dsimp only [wGPtr, bwenAlign8] at h1 ⊢; omega
    have hGkLen : ng ≤ 2 * wGKind := by
      have h1 := bwenAlign8_div8_mul8 (ng * 4)
      dsimp only [wGKind, bwenAlign8] at h1 ⊢; omega
    have hSplitTail :
        array64 (bufPtr + BitVec.ofNat 64 (8 * offGPtr)) (pws.drop offGPtr) =
        (array (t := i32) ps.pGroupPtr pb.gPtrWs ⋆
          array (t := i32) (ps.pGroupPtr + BitVec.ofNat 64 (4 * (ng + 1)))
            ((unpackU64ToU32 ((pws.drop offGPtr).take wGPtr)).drop (ng + 1)) ⋆
          array (t := i32) ps.pGroupKind pb.gKindWs ⋆
          array (t := i32) (ps.pGroupKind + BitVec.ofNat 64 (4 * ng))
            ((unpackU64ToU32 ((pws.drop offGKind).take wGKind)).drop ng) ⋆
          array64 ps.pGroupW pb.gWws ⋆
          array64 (bufPtr + BitVec.ofNat 64 (8 * (offGW + ng))) (pws.drop (offGW + ng))) := by
      rw [array64_split_at _ (pws.drop offGPtr) wGPtr (by simp; omega), List.drop_drop,
        BitVec.add_assoc, ← BitVec.ofNat_add,
        show 8 * offGPtr + 8 * wGPtr = 8 * offGKind by dsimp only [offGKind]; omega]
      rw [array64_split_at _ (pws.drop offGKind) wGKind (by simp; omega), List.drop_drop,
        BitVec.add_assoc, ← BitVec.ofNat_add,
        show 8 * offGKind + 8 * wGKind = 8 * offGW by dsimp only [offGW]; omega]
      rw [array64_split_at _ (pws.drop offGW) ng (by simp; omega), List.drop_drop,
        BitVec.add_assoc, ← BitVec.ofNat_add,
        show 8 * offGW + 8 * ng = 8 * (offGW + ng) by omega]
      rw [← hpGp, ← hpGk, ← hpGw, ← hgwW]
      rw [array64_eq_array_i32_unpack ps.pGroupPtr ((pws.drop offGPtr).take wGPtr),
        array_i32_split_at ps.pGroupPtr _ (ng + 1) (by simp; omega), ← hgpW]
      rw [array64_eq_array_i32_unpack ps.pGroupKind ((pws.drop offGKind).take wGKind),
        array_i32_split_at ps.pGroupKind _ ng (by simp; omega), ← hgkW]
      ac_rfl
    refine ⟨array64 bufPtr (pws.take offCol) ⋆
        array (t := i32) (ps.pRowIdx + BitVec.ofNat 64 (4 * nnz))
          ((unpackU64ToU32 ((pws.drop offRow).take wRow)).drop nnz) ⋆
        array (t := i32) (ps.pGroupPtr + BitVec.ofNat 64 (4 * (ng + 1)))
          ((unpackU64ToU32 ((pws.drop offGPtr).take wGPtr)).drop (ng + 1)) ⋆
        array (t := i32) (ps.pGroupKind + BitVec.ofNat 64 (4 * ng))
          ((unpackU64ToU32 ((pws.drop offGKind).take wGKind)).drop ng) ⋆
        array64 (bufPtr + BitVec.ofNat 64 (8 * (offGW + ng))) (pws.drop (offGW + ng)) ⋆ R,
      ?_, ?_⟩
    · intro m0 hm0
      rw [hbytesEq, hSplitCore, hSplitTail] at hm0
      unfold CscProbMem; simp only [hpsNe, ↓reduceIte]
      exact sep_cast hm0 (by ac_rfl)
    · intro m0 hm0
      unfold CscProbMem at hm0; simp only [hpsNe, ↓reduceIte] at hm0
      rw [hbytesEq, hSplitCore, hSplitTail]
      exact sep_cast hm0 (by ac_rfl)

/-- Split `work` for `bwen_csc_check_bytes`: `64` hdr + `128` `BwenCscProb` + `72` `BwenCertOut` +
`2*n*8` `work_2n` + `n*8` `theta_tmp` + tail. -/
theorem work_csc_check_split (workPtr : BitVec 64) (ws : List (BitVec 64)) (n : Nat)
    (hfit : 33 + 3 * n ≤ ws.length) (hlim : 8 * ws.length < 2 ^ 64) :
    let wHdr := ws.take 8
    let wProb := (ws.drop 8).take 16
    let wOut := (ws.drop 24).take 9
    let w2n := (ws.drop 33).take (2 * n)
    let wTh := (ws.drop (33 + 2 * n)).take n
    let wRest := ws.drop (33 + 3 * n)
    bytes workPtr (bytes64 ws) =
      (array64 workPtr wHdr ⋆
       array64 (workPtr + 64#64) wProb ⋆
       array64 (workPtr + 192#64) wOut ⋆
       array64 (workPtr + 264#64) w2n ⋆
       array64 (workPtr + 264#64 + BitVec.ofNat 64 (16 * n)) wTh ⋆
       array64 (workPtr + 264#64 + BitVec.ofNat 64 (24 * n)) wRest) := by
  dsimp only
  have h1 : bytes workPtr (bytes64 ws) = array64 workPtr ws :=
    (array64_eq_bytes workPtr ws (by omega)).symm
  rw [h1]
  rw [array64_split_at workPtr ws 8 (by omega)]
  rw [show workPtr + BitVec.ofNat 64 (8 * 8) = workPtr + 64#64 from rfl]
  rw [array64_split_at (workPtr + 64#64) (ws.drop 8) 16 (by simp; omega), List.drop_drop,
    show 8 + 16 = 24 from rfl,
    show (workPtr + 64#64) + BitVec.ofNat 64 (8 * 16) = workPtr + 192#64 by
      rw [BitVec.add_assoc]; rfl]
  rw [array64_split_at (workPtr + 192#64) (ws.drop 24) 9 (by simp; omega), List.drop_drop,
    show 24 + 9 = 33 from rfl,
    show (workPtr + 192#64) + BitVec.ofNat 64 (8 * 9) = workPtr + 264#64 by
      rw [BitVec.add_assoc]; rfl]
  rw [array64_split_at (workPtr + 264#64) (ws.drop 33) (2 * n) (by simp; omega), List.drop_drop,
    show 8 * (2 * n) = 16 * n by omega]
  rw [array64_split_at (workPtr + 264#64 + BitVec.ofNat 64 (16 * n))
      (ws.drop (33 + 2 * n)) n (by simp; omega), List.drop_drop,
    show (workPtr + 264#64 + BitVec.ofNat 64 (16 * n)) + BitVec.ofNat 64 (8 * n) =
      workPtr + 264#64 + BitVec.ofNat 64 (24 * n) by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 16 * n + 8 * n = 24 * n by omega]]
  have h33 : 33 + 2 * n + n = 33 + 3 * n := by omega
  rw [h33]
  ac_rfl

/-! ## 3. Exact `decodeBwn2ProbWords` Reconstruction -/

private theorem congrArg₂ {α β γ : Sort _} (f : α → β → γ) {a₁ a₂ : α} {b₁ b₂ : β}
    (ha : a₁ = a₂) (hb : b₁ = b₂) : f a₁ b₁ = f a₂ b₂ :=
  ha ▸ hb ▸ rfl

private theorem exists_of_dite_some {c : Prop} [Decidable c] {α : Type} {f : c → α}
    {Q : α → Prop} (hc : c) (hQ : Q (f hc)) :
    ∃ a, (if h : c then some (f h) else none) = some a ∧ Q a :=
  ⟨f hc, by simp [hc], hQ⟩

private theorem extractCscMat_eq_of_parsed_validated {bufPtr : BitVec 64}
    {pws : List (BitVec 64)} {ps : BwenCscProbStruct} {pb : CscProbBufs}
    {M : CscMat} {P : UnifiedProb}
    (hpars : ParsedCscProbLayout bufPtr pws ps pb) (hval : ValidatedCscProb ps pb M P) :
    let M' := extractCscMat pws (pws.getD 2 0#64).toNat (pws.getD 3 0#64).toNat
      (pws.getD 5 0#64).toNat
    M' = M ∧ checkCscMatValid M' = true := by
  rcases hpars with ⟨_, _, _, _, hnE, hpE, _, hnnzE, hn1, hnM, hp1, hpM, hngP,
    hnnzLe, hsz, _, _, _, _, _, _, _, _, _, _, hcolW, hrowW, hvalW, _, _, _, _, _, _, _, _⟩
  have hnW : (pws.getD 2 0#64).toNat = ps.n.toNat := congrArg BitVec.toNat hnE.symm
  have hpW : (pws.getD 3 0#64).toNat = ps.p.toNat := congrArg BitVec.toNat hpE.symm
  have hnnzW : (pws.getD 5 0#64).toNat = ps.nnz.toNat := congrArg BitVec.toNat hnnzE.symm
  have hPn := hval.hn; have hPp := hval.hp
  have hMnnz := hval.hnnz; have hMn := hval.hMn; have hMp := hval.hMp
  have hMval := hval.hMval; have hColEq := hval.hColEq; have hRowValEq := hval.hRowValEq
  have hgetSlice : ∀ (off len k : Nat), k < len → off + len ≤ pws.length →
      ((pws.drop off).take len).getD k 0#64 = pws.getD (off + k) 0#64 := by
    intro off len k hk hfit
    rw [getD_eq_getElem _ _ _ (by simp; omega), List.getElem_take, List.getElem_drop,
      getElem_eq_getD pws 0#64 (by omega) rfl]
  have hrowA := bwenAlign8_div8_mul8 (ps.nnz.toNat * 4)
  have hlenGe : 8 + (ps.p.toNat + 1) + bwenAlign8 (ps.nnz.toNat * 4) / 8 + ps.nnz.toNat ≤
      pws.length := by
    have hsz' := hsz
    rw [bwen2ProbBytesSize_eq_of_valid hn1 hnM hp1 hpM hngP hnnzLe] at hsz'
    dsimp only [bwen2WireHdrBytes] at hsz'
    split at hsz'
    · have h1 := bwenAlign8_div8_mul8 ((ps.nGroups.toNat + 1) * 4)
      have h2 := bwenAlign8_div8_mul8 (ps.nGroups.toNat * 4); omega
    · omega
  let M' := extractCscMat pws (pws.getD 2 0#64).toNat (pws.getD 3 0#64).toNat
    (pws.getD 5 0#64).toNat
  have hM'Eq : M' = M := by
    have hMn' : M'.n = M.n := by dsimp only [M', extractCscMat]; omega
    have hMp' : M'.p = M.p := by dsimp only [M', extractCscMat]; omega
    have hMnnz' : M'.nnz = M.nnz := by dsimp only [M', extractCscMat]; omega
    have hColM : ∀ j : Fin (M'.p + 1), M'.colPtr j = M.colPtr ⟨j.val, by omega⟩ := by
      intro j; dsimp only [M', extractCscMat]
      have hjLt : j.val < ps.p.toNat + 1 := by omega
      rw [← hColEq ⟨j.val, by omega⟩, hcolW, hgetSlice 8 (ps.p.toNat + 1) j.val hjLt (by omega)]
    have hRowM : ∀ k : Fin M'.nnz, M'.rowIdx k = M.rowIdx ⟨k.val, by omega⟩ := by
      intro k
      have hkLt : k.val < ps.nnz.toNat := by dsimp only [M', extractCscMat] at k; omega
      have hoffR : 8 + ((pws.getD 3 0#64).toNat + 1) = 8 + (ps.p.toNat + 1) :=
        congrArg (fun x => 8 + (x + 1)) hpW
      change getU32Word pws (8 + ((pws.getD 3 0#64).toNat + 1)) k.val = M.rowIdx ⟨k.val, by omega⟩
      refine (congrArg (fun off => getU32Word pws off k.val) hoffR).trans ?_
      rw [← (hRowValEq ⟨k.val, by omega⟩).1, hrowW, List.getD_eq_getElem?_getD,
        List.getElem?_take_of_lt hkLt, ← List.getD_eq_getElem?_getD]
      exact (unpackU64ToU32_getD_eq_getU32Word pws _ _ k.val
        (by unfold bwenAlign8 at hrowA ⊢; omega) (by omega)).symm
    have hValM : ∀ k : Fin M'.nnz, M'.valsBits k = M.valsBits ⟨k.val, by omega⟩ := by
      intro k; dsimp only [M', extractCscMat]
      have hkLt : k.val < ps.nnz.toNat := by omega
      have hoffV : 8 + ((pws.getD 3 0#64).toNat + 1) +
          bwenAlign8 ((pws.getD 5 0#64).toNat * 4) / 8 + k.val =
          8 + (ps.p.toNat + 1) + bwenAlign8 (ps.nnz.toNat * 4) / 8 + k.val := by
        rw [hpW, hnnzW]
      rw [hoffV, ← (hRowValEq ⟨k.val, by omega⟩).2, hvalW,
        hgetSlice _ ps.nnz.toNat k.val hkLt (by omega)]
    cases M with
    | mk nM pM nnzM cpM riM vbM =>
      dsimp only [M', extractCscMat] at hMn' hMp' hMnnz' hColM hRowM hValM ⊢
      have h1 : (pws.getD 2 0#64).toNat = nM := hMn'
      have h2 : (pws.getD 3 0#64).toNat = pM := hMp'
      have h3 : (pws.getD 5 0#64).toNat = nnzM := hMnnz'
      subst h1; subst h2; subst h3
      congr 1
      · funext j; exact hColM j
      · funext k; exact hRowM k
      · funext k; exact hValM k
  have hfinAll : ∀ {m : Nat} (f : Fin m → Bool),
      (∀ i, f i = true) → (List.finRange m).all f = true :=
    fun f hf => List.all_eq_true.mpr (fun i _ => hf i)
  refine ⟨hM'Eq, ?_⟩
  change checkCscMatValid M' = true
  rw [hM'Eq]; unfold checkCscMatValid
  refine Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
    ⟨Bool.and_eq_true_iff.mpr ⟨decide_eq_true hMval.ptr0, decide_eq_true hMval.ptrLast⟩,
     hfinAll _ fun j => decide_eq_true (hMval.ptrMono j)⟩,
     hfinAll _ fun k => Bool.and_eq_true_iff.mpr
       ⟨decide_eq_true (hMval.rowLt k), hMval.valsFinite k⟩⟩,
     hfinAll _ fun j => hfinAll _ fun k => ?_⟩
  split
  · rename_i hc
    exact decide_eq_true
      (hMval.rowStrict j k ⟨k.val + 1, hc.2.2⟩ hc.1 (Nat.lt_succ_self _) hc.2.1)
  · rfl

theorem decodeBwn2ProbWords_of_parsed_validated {bufPtr : BitVec 64} {pws : List (BitVec 64)}
    {ps : BwenCscProbStruct} {pb : CscProbBufs} {M : CscMat} {P : UnifiedProb}
    (hpars : ParsedCscProbLayout bufPtr pws ps pb) (hval : ValidatedCscProb ps pb M P) :
    ∃ (P' : UnifiedProb) (hn : P'.n = P.n) (hp : P'.p = P.p) (hng : P'.ng = P.ng),
      decodeBwn2ProbWords pws = some P' ∧
      (∀ i j, P'.X i j = P.X ⟨i.val, by omega⟩ ⟨j.val, by omega⟩) ∧
      (∀ i, P'.y i = P.y ⟨i.val, by omega⟩) ∧
      (∀ j, P'.lamPos j = P.lamPos ⟨j.val, by omega⟩ ∧
            P'.lamNeg j = P.lamNeg ⟨j.val, by omega⟩ ∧
            P'.rho j = P.rho ⟨j.val, by omega⟩ ∧
            P'.lo j = P.lo ⟨j.val, by omega⟩ ∧
            P'.hi j = P.hi ⟨j.val, by omega⟩) ∧
      (∀ k, P'.gPtr k = P.gPtr ⟨k.val, Nat.lt_of_lt_of_eq k.isLt (by rw [hng])⟩) ∧
      (∀ g, P'.gKind g = P.gKind ⟨g.val, Nat.lt_of_lt_of_eq g.isLt (by rw [hng])⟩ ∧
            P'.gWeight g = P.gWeight ⟨g.val, Nat.lt_of_lt_of_eq g.isLt (by rw [hng])⟩) := by
  suffices h : ∃ P' : UnifiedProb, decodeBwn2ProbWords pws = some P' ∧
      ∃ (hn : P'.n = P.n) (hp : P'.p = P.p) (hng : P'.ng = P.ng),
        (∀ i j, P'.X i j = P.X ⟨i.val, by omega⟩ ⟨j.val, by omega⟩) ∧
        (∀ i, P'.y i = P.y ⟨i.val, by omega⟩) ∧
        (∀ j, P'.lamPos j = P.lamPos ⟨j.val, by omega⟩ ∧
              P'.lamNeg j = P.lamNeg ⟨j.val, by omega⟩ ∧
              P'.rho j = P.rho ⟨j.val, by omega⟩ ∧
              P'.lo j = P.lo ⟨j.val, by omega⟩ ∧
              P'.hi j = P.hi ⟨j.val, by omega⟩) ∧
        (∀ k, P'.gPtr k = P.gPtr ⟨k.val, Nat.lt_of_lt_of_eq k.isLt (by rw [hng])⟩) ∧
        (∀ g, P'.gKind g = P.gKind ⟨g.val, Nat.lt_of_lt_of_eq g.isLt (by rw [hng])⟩ ∧
              P'.gWeight g = P.gWeight ⟨g.val, Nat.lt_of_lt_of_eq g.isLt (by rw [hng])⟩) by
    obtain ⟨P', hdec, hn, hp, hng, rest⟩ := h
    exact ⟨P', hn, hp, hng, hdec, rest⟩
  unfold decodeBwn2ProbWords buildUnifiedProbFromValidated probYOk probNonnegVecOk probBoxOk
    probGrpOk probGPtrFn probGKindOpt probGWFn
  have ⟨hM'Eq, hCscOk⟩ := extractCscMat_eq_of_parsed_validated hpars hval
  rcases hpars with ⟨h8, hmag, hver, hfl, hnE, hpE, hngE, hnnzE, hn1, hnM, hp1, hpM, hngP,
    hnnzLe, hsz, htot, _, _, _, _, _, _, _, _, _,
    _, _, _, hyW, hlpW, hlnW, hrhoW, hloW, hhiW, hgPos, _⟩
  have hlen8 : ¬(pws.length < 8) := by omega
  have hszPos : bwen2ProbBytesSize ps.n.toNat ps.p.toNat ps.nGroups.toNat ps.nnz.toNat ≠ 0 := by
    rw [bwen2ProbBytesSize_eq_of_valid hn1 hnM hp1 hpM hngP hnnzLe]
    dsimp only [bwen2WireHdrBytes]; split <;> omega
  have hnW : (pws.getD 2 0#64).toNat = ps.n.toNat := congrArg BitVec.toNat hnE.symm
  have hpW : (pws.getD 3 0#64).toNat = ps.p.toNat := congrArg BitVec.toNat hpE.symm
  have hngW : (pws.getD 4 0#64).toNat = ps.nGroups.toNat := congrArg BitVec.toNat hngE.symm
  have hnnzW : (pws.getD 5 0#64).toNat = ps.nnz.toNat := congrArg BitVec.toNat hnnzE.symm
  have hhdr : pws.getD 0 0#64 = bwen2WireMagic ∧ pws.getD 1 0#64 = bwen2WireVersion ∧
      pws.getD 6 0#64 = 0#64 ∧
      1 ≤ (pws.getD 2 0#64).toNat ∧ (pws.getD 2 0#64).toNat ≤ bwenMaxDim ∧
      1 ≤ (pws.getD 3 0#64).toNat ∧ (pws.getD 3 0#64).toNat ≤ bwenMaxDim ∧
      (pws.getD 4 0#64).toNat ≤ (pws.getD 3 0#64).toNat ∧
      (pws.getD 5 0#64).toNat ≤ (pws.getD 2 0#64).toNat * (pws.getD 3 0#64).toNat ∧
      bwen2ProbBytesSize (pws.getD 2 0#64).toNat (pws.getD 3 0#64).toNat
        (pws.getD 4 0#64).toNat (pws.getD 5 0#64).toNat ≠ 0 ∧
      (pws.getD 7 0#64).toNat =
        bwen2ProbBytesSize (pws.getD 2 0#64).toNat (pws.getD 3 0#64).toNat
          (pws.getD 4 0#64).toNat (pws.getD 5 0#64).toNat ∧
      pws.length * 8 =
        bwen2ProbBytesSize (pws.getD 2 0#64).toNat (pws.getD 3 0#64).toNat
          (pws.getD 4 0#64).toNat (pws.getD 5 0#64).toNat := by
    rw [hnW, hpW, hngW, hnnzW]
    exact ⟨hmag, hver, hfl, hn1, hnM, hp1, hpM, hngP, hnnzLe, hszPos, by omega, hsz.symm⟩
  simp only [eq_false hlen8, ↓reduceIte]
  simp only [eq_true hhdr, ↓reduceDIte]
  have hPn := hval.hn; have hPp := hval.hp; have hPng := hval.hng
  have hMn := hval.hMn; have hMp := hval.hMp
  have hPXeq := hval.hX; have hY := hval.hY; have hC := hval.hC
  let M' := extractCscMat pws (pws.getD 2 0#64).toNat (pws.getD 3 0#64).toNat
    (pws.getD 5 0#64).toNat
  have hGpos := hval.hGpos; have hGzero := hval.hGzero
  have hgetSlice : ∀ (off len k : Nat), k < len → off + len ≤ pws.length →
      ((pws.drop off).take len).getD k 0#64 = pws.getD (off + k) 0#64 := by
    intro off len k hk hfit
    rw [getD_eq_getElem _ _ _ (by simp; omega), List.getElem_take, List.getElem_drop,
      getElem_eq_getD pws 0#64 (by omega) rfl]
  let offY0 := 8 + (ps.p.toNat + 1) + bwenAlign8 (ps.nnz.toNat * 4) / 8 + ps.nnz.toNat
  have hlenEq : pws.length =
      if ps.nGroups.toNat = 0 then offY0 + ps.n.toNat + 5 * ps.p.toNat
      else offY0 + ps.n.toNat + 5 * ps.p.toNat +
        bwenAlign8 ((ps.nGroups.toNat + 1) * 4) / 8 +
        bwenAlign8 (ps.nGroups.toNat * 4) / 8 + ps.nGroups.toNat := by
    have hsz' := hsz
    rw [bwen2ProbBytesSize_eq_of_valid hn1 hnM hp1 hpM hngP hnnzLe] at hsz'
    dsimp only [bwen2WireHdrBytes] at hsz'
    by_cases h0 : ps.nGroups.toNat = 0
    · have hngt : ¬(ps.nGroups.toNat > 0) := by omega
      simp only [hngt, ↓reduceIte] at hsz'; simp only [h0, ↓reduceIte]
      dsimp only [offY0]; omega
    · have hgt : ps.nGroups.toNat > 0 := by omega
      simp only [hgt, ↓reduceIte] at hsz'; simp only [h0, ↓reduceIte]
      have h1 := bwenAlign8_div8_mul8 ((ps.nGroups.toNat + 1) * 4)
      have h2 := bwenAlign8_div8_mul8 (ps.nGroups.toNat * 4)
      dsimp only [offY0]; omega
  have hfinAll : ∀ {m : Nat} (f : Fin m → Bool),
      (∀ i, f i = true) → (List.finRange m).all f = true :=
    fun f hf => List.all_eq_true.mpr (fun i _ => hf i)
  have hoffYEq : 8 + ((pws.getD 3 0#64).toNat + 1) +
      bwenAlign8 ((pws.getD 5 0#64).toNat * 4) / 8 + (pws.getD 5 0#64).toNat = offY0 := by
    dsimp only [offY0]; rw [hpW, hnnzW]
  have hYeq : ∀ i : Fin ps.n.toNat, pws.getD (offY0 + i.val) 0#64 = pb.yWs.getD i.val 0#64 :=
    fun i => by rw [hyW, hgetSlice _ ps.n.toNat i.val i.isLt (by split at hlenEq <;> omega)]
  have hLpEq : ∀ j : Fin ps.p.toNat,
      pws.getD (offY0 + ps.n.toNat + j.val) 0#64 = pb.lpWs.getD j.val 0#64 :=
    fun j => by rw [hlpW, hgetSlice _ ps.p.toNat j.val j.isLt (by split at hlenEq <;> omega)]
  have hLnEq : ∀ j : Fin ps.p.toNat,
      pws.getD (offY0 + ps.n.toNat + ps.p.toNat + j.val) 0#64 = pb.lnWs.getD j.val 0#64 :=
    fun j => by rw [hlnW, hgetSlice _ ps.p.toNat j.val j.isLt (by split at hlenEq <;> omega)]
  have hRhoEq : ∀ j : Fin ps.p.toNat,
      pws.getD (offY0 + ps.n.toNat + ps.p.toNat + ps.p.toNat + j.val) 0#64 =
        pb.rhoWs.getD j.val 0#64 :=
    fun j => by rw [hrhoW, hgetSlice _ ps.p.toNat j.val j.isLt (by split at hlenEq <;> omega)]
  have hLoEq : ∀ j : Fin ps.p.toNat,
      pws.getD (offY0 + ps.n.toNat + ps.p.toNat + ps.p.toNat + ps.p.toNat + j.val) 0#64 =
        pb.loWs.getD j.val 0#64 :=
    fun j => by rw [hloW, hgetSlice _ ps.p.toNat j.val j.isLt (by split at hlenEq <;> omega)]
  have hHiEq : ∀ j : Fin ps.p.toNat,
      pws.getD (offY0 + ps.n.toNat + ps.p.toNat + ps.p.toNat + ps.p.toNat +
        ps.p.toNat + j.val) 0#64 = pb.hiWs.getD j.val 0#64 :=
    fun j => by rw [hhiW, hgetSlice _ ps.p.toNat j.val j.isLt (by split at hlenEq <;> omega)]
  have hGPtrEq : ∀ (hpos : ps.nGroups.toNat > 0) (k : Fin (ps.nGroups.toNat + 1)),
      getU32Word pws (offY0 + ps.n.toNat + ps.p.toNat + ps.p.toNat + ps.p.toNat +
        ps.p.toNat + ps.p.toNat) k.val =
      P.gPtr ⟨k.val, by
        have hPne : (P.ng == 0) = false := beq_false_of_ne (by omega)
        simp only [hPne, Bool.false_eq_true, ↓reduceIte]; omega⟩ := by
    intro hpos k
    have hPpos : P.ng > 0 := by omega
    have hPne : (P.ng == 0) = false := beq_false_of_ne (by omega)
    rw [← (hGpos hPpos).1
      ⟨k.val, by unfold UnifiedProb.effNg; simp only [hPne, Bool.false_eq_true, ↓reduceIte]; omega⟩,
      (hgPos hpos).2.2.2.1, List.getD_eq_getElem?_getD,
      List.getElem?_take_of_lt k.isLt, ← List.getD_eq_getElem?_getD]
    have halign := bwenAlign8_div8_mul8 ((ps.nGroups.toNat + 1) * 4)
    have hne0 : ps.nGroups.toNat ≠ 0 := by omega
    simp only [hne0, ↓reduceIte] at hlenEq
    exact (unpackU64ToU32_getD_eq_getU32Word pws _ _ k.val
      (by unfold bwenAlign8 at halign ⊢; omega) (by omega)).symm
  have hGKindEq : ∀ (hpos : ps.nGroups.toNat > 0) (g : Fin ps.nGroups.toNat),
      getU32Word pws (offY0 + ps.n.toNat + ps.p.toNat + ps.p.toNat + ps.p.toNat +
        ps.p.toNat + ps.p.toNat + bwenAlign8 ((ps.nGroups.toNat + 1) * 4) / 8) g.val =
      (pb.gKindWs.getD g.val 0#32).toNat := by
    intro hpos g
    rw [(hgPos hpos).2.2.2.2.1, List.getD_eq_getElem?_getD,
      List.getElem?_take_of_lt g.isLt, ← List.getD_eq_getElem?_getD]
    have halign := bwenAlign8_div8_mul8 (ps.nGroups.toNat * 4)
    have hne0 : ps.nGroups.toNat ≠ 0 := by omega
    simp only [hne0, ↓reduceIte] at hlenEq
    exact (unpackU64ToU32_getD_eq_getU32Word pws _ _ g.val
      (by unfold bwenAlign8 at halign ⊢; omega) (by omega)).symm
  have hGWEq : ∀ (hpos : ps.nGroups.toNat > 0) (g : Fin ps.nGroups.toNat),
      pws.getD (offY0 + ps.n.toNat + ps.p.toNat + ps.p.toNat + ps.p.toNat +
        ps.p.toNat + ps.p.toNat + bwenAlign8 ((ps.nGroups.toNat + 1) * 4) / 8 +
        bwenAlign8 (ps.nGroups.toNat * 4) / 8 + g.val) 0#64 = pb.gWws.getD g.val 0#64 := by
    intro hpos g
    have hne0 : ps.nGroups.toNat ≠ 0 := by omega
    simp only [hne0, ↓reduceIte] at hlenEq
    rw [(hgPos hpos).2.2.2.2.2, hgetSlice _ ps.nGroups.toNat g.val g.isLt (by omega)]
  refine exists_of_dite_some ?_ ?_
  · refine ⟨hCscOk, hfinAll _ fun i => ?_, hfinAll _ fun j => ?_, hfinAll _ fun j => ?_,
      hfinAll _ fun j => ?_, hfinAll _ fun j => ?_, ?_⟩
    · have hi : i.val < ps.n.toNat := by omega
      rw [hoffYEq, hYeq ⟨i.val, hi⟩]; exact (hY ⟨i.val, by omega⟩).1
    · have hj : j.val < ps.p.toNat := by omega
      have hidx : 8 + ((pws.getD 3 0#64).toNat + 1) +
          bwenAlign8 ((pws.getD 5 0#64).toNat * 4) / 8 + (pws.getD 5 0#64).toNat +
          (pws.getD 2 0#64).toNat + j.val = offY0 + ps.n.toNat + j.val :=
        congrArg (· + j.val) (by dsimp only [offY0]; rw [hpW, hnnzW, hnW])
      rw [hidx, hLpEq ⟨j.val, hj⟩]
      have hCj := hC ⟨j.val, by omega⟩
      exact Bool.and_eq_true_iff.mpr ⟨hCj.1, decide_eq_true (hCj.2.1 ▸ P.hlamPos ⟨j.val, by omega⟩)⟩
    · have hj : j.val < ps.p.toNat := by omega
      have hidx : 8 + ((pws.getD 3 0#64).toNat + 1) +
          bwenAlign8 ((pws.getD 5 0#64).toNat * 4) / 8 + (pws.getD 5 0#64).toNat +
          (pws.getD 2 0#64).toNat + (pws.getD 3 0#64).toNat + j.val =
          offY0 + ps.n.toNat + ps.p.toNat + j.val :=
        congrArg (· + j.val) (by dsimp only [offY0]; rw [hpW, hnnzW, hnW])
      rw [hidx, hLnEq ⟨j.val, hj⟩]
      have hCj := hC ⟨j.val, by omega⟩
      exact Bool.and_eq_true_iff.mpr
        ⟨hCj.2.2.1, decide_eq_true (hCj.2.2.2.1 ▸ P.hlamNeg ⟨j.val, by omega⟩)⟩
    · have hj : j.val < ps.p.toNat := by omega
      have hidx : 8 + ((pws.getD 3 0#64).toNat + 1) +
          bwenAlign8 ((pws.getD 5 0#64).toNat * 4) / 8 + (pws.getD 5 0#64).toNat +
          (pws.getD 2 0#64).toNat + (pws.getD 3 0#64).toNat + (pws.getD 3 0#64).toNat + j.val =
          offY0 + ps.n.toNat + ps.p.toNat + ps.p.toNat + j.val :=
        congrArg (· + j.val) (by dsimp only [offY0]; rw [hpW, hnnzW, hnW])
      rw [hidx, hRhoEq ⟨j.val, hj⟩]
      have hCj := hC ⟨j.val, by omega⟩
      exact Bool.and_eq_true_iff.mpr
        ⟨hCj.2.2.2.2.1, decide_eq_true (hCj.2.2.2.2.2.1 ▸ P.hrho ⟨j.val, by omega⟩)⟩
    · have hj : j.val < ps.p.toNat := by omega
      have hidx1 : 8 + ((pws.getD 3 0#64).toNat + 1) +
          bwenAlign8 ((pws.getD 5 0#64).toNat * 4) / 8 + (pws.getD 5 0#64).toNat +
          (pws.getD 2 0#64).toNat + (pws.getD 3 0#64).toNat + (pws.getD 3 0#64).toNat +
          (pws.getD 3 0#64).toNat + j.val =
          offY0 + ps.n.toNat + ps.p.toNat + ps.p.toNat + ps.p.toNat + j.val :=
        congrArg (· + j.val) (by dsimp only [offY0]; rw [hpW, hnnzW, hnW])
      have hidx2 : 8 + ((pws.getD 3 0#64).toNat + 1) +
          bwenAlign8 ((pws.getD 5 0#64).toNat * 4) / 8 + (pws.getD 5 0#64).toNat +
          (pws.getD 2 0#64).toNat + (pws.getD 3 0#64).toNat + (pws.getD 3 0#64).toNat +
          (pws.getD 3 0#64).toNat + (pws.getD 3 0#64).toNat + j.val =
          offY0 + ps.n.toNat + ps.p.toNat + ps.p.toNat + ps.p.toNat + ps.p.toNat + j.val :=
        congrArg (· + j.val) (by dsimp only [offY0]; rw [hpW, hnnzW, hnW])
      rw [hidx1, hidx2, hLoEq ⟨j.val, hj⟩, hHiEq ⟨j.val, hj⟩]
      have hCj := hC ⟨j.val, by omega⟩
      rw [hCj.2.2.2.2.2.2.1, hCj.2.2.2.2.2.2.2]; exact P.hbox ⟨j.val, by omega⟩
    · by_cases hng0 : ps.nGroups.toNat = 0
      · have h0b : ((pws.getD 4 0#64).toNat == 0) = true := beq_iff_eq.mpr (hngW.trans hng0)
        simp only [h0b, ↓reduceIte]
        have h1 : decide ((if (0 == 0) = true then 0 else (pws.getD 3 0#64).toNat) = 0) =
            true := rfl
        have h2 : decide ((if (1 == 0) = true then 0 else (pws.getD 3 0#64).toNat) =
            (pws.getD 3 0#64).toNat) = true := decide_eq_true rfl
        refine Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨h1, h2⟩, hfinAll _ fun g => ?_⟩
        have hg0 : g.val = 0 := by have := g.isLt; simp only [h0b, ↓reduceIte] at this; omega
        simp only [Fin.val_castSucc, Fin.val_succ, hg0, beq_self_eq_true, ↓reduceIte,
          show (0 + 1 == 0) = false from rfl, Bool.false_eq_true, Option.isSome_some,
          Bool.and_true, decide_eq_true_eq]
        omega
      · have hng0b : ((pws.getD 4 0#64).toNat == 0) = false := beq_false_of_ne (by omega)
        have hPne : (P.ng == 0) = false := beq_false_of_ne (by omega)
        simp only [hng0b, Bool.false_eq_true, ↓reduceIte]
        have hGOff : 8 + ((pws.getD 3 0#64).toNat + 1) +
            bwenAlign8 ((pws.getD 5 0#64).toNat * 4) / 8 + (pws.getD 5 0#64).toNat +
            (pws.getD 2 0#64).toNat + (pws.getD 3 0#64).toNat + (pws.getD 3 0#64).toNat +
            (pws.getD 3 0#64).toNat + (pws.getD 3 0#64).toNat + (pws.getD 3 0#64).toNat =
            offY0 + ps.n.toNat + ps.p.toNat + ps.p.toNat + ps.p.toNat +
            ps.p.toNat + ps.p.toNat := by dsimp only [offY0]; rw [hpW, hnnzW, hnW]
        refine Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨?_, ?_⟩, hfinAll _ fun g => ?_⟩
        · rw [decide_eq_true_eq, hGOff, hGPtrEq (by omega) ⟨0, by omega⟩]; exact P.hgPtr0
        · rw [decide_eq_true_eq, hGOff, hngW,
            hGPtrEq (by omega) ⟨ps.nGroups.toNat, Nat.lt_succ_self _⟩]
          have hlast := P.hgPtrLast
          have hEqFin : (⟨ps.nGroups.toNat, by
              simp only [hPne, Bool.false_eq_true, ↓reduceIte]; omega⟩ :
              Fin ((if P.ng == 0 then 1 else P.ng) + 1)) =
              ⟨if P.ng == 0 then 1 else P.ng, Nat.lt_succ_self _⟩ := by
            apply Fin.ext; simp only [hPne, Bool.false_eq_true, ↓reduceIte]; omega
          rw [hEqFin, hlast, ← hPp, hpW]
        · have hglt : g.val < ps.nGroups.toNat := by
            have := g.isLt; simp only [hng0b, Bool.false_eq_true, ↓reduceIte] at this; omega
          refine Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨?_, ?_⟩, ?_⟩
          · rw [decide_eq_true_eq]
            have h1 := hGPtrEq (by omega) ⟨g.val, by omega⟩
            have h2 := hGPtrEq (by omega) ⟨g.val + 1, by omega⟩
            change getU32Word pws _ g.val < getU32Word pws _ (g.val + 1)
            rw [hGOff, h1, h2]
            exact P.hgPtrMono ⟨g.val, by simp only [hPne, Bool.false_eq_true, ↓reduceIte]; omega⟩
          · have hKOff : 8 + ((pws.getD 3 0#64).toNat + 1) +
                bwenAlign8 ((pws.getD 5 0#64).toNat * 4) / 8 + (pws.getD 5 0#64).toNat +
                (pws.getD 2 0#64).toNat + (pws.getD 3 0#64).toNat + (pws.getD 3 0#64).toNat +
                (pws.getD 3 0#64).toNat + (pws.getD 3 0#64).toNat + (pws.getD 3 0#64).toNat +
                bwenAlign8 (((pws.getD 4 0#64).toNat + 1) * 4) / 8 =
                offY0 + ps.n.toNat + ps.p.toNat + ps.p.toNat + ps.p.toNat +
                ps.p.toNat + ps.p.toNat + bwenAlign8 ((ps.nGroups.toNat + 1) * 4) / 8 := by
              dsimp only [offY0]; rw [hpW, hnnzW, hnW, hngW]
            rw [hKOff, hGKindEq (by omega) ⟨g.val, hglt⟩]
            have hgk := (hGpos (by omega)).2
              ⟨g.val, by
                unfold UnifiedProb.effNg; simp only [hPne, Bool.false_eq_true, ↓reduceIte]; omega⟩
            rw [hgk.1]; rfl
          · have hWOff : 8 + ((pws.getD 3 0#64).toNat + 1) +
                bwenAlign8 ((pws.getD 5 0#64).toNat * 4) / 8 + (pws.getD 5 0#64).toNat +
                (pws.getD 2 0#64).toNat + (pws.getD 3 0#64).toNat + (pws.getD 3 0#64).toNat +
                (pws.getD 3 0#64).toNat + (pws.getD 3 0#64).toNat + (pws.getD 3 0#64).toNat +
                bwenAlign8 (((pws.getD 4 0#64).toNat + 1) * 4) / 8 +
                bwenAlign8 ((pws.getD 4 0#64).toNat * 4) / 8 + g.val =
                offY0 + ps.n.toNat + ps.p.toNat + ps.p.toNat + ps.p.toNat +
                ps.p.toNat + ps.p.toNat + bwenAlign8 ((ps.nGroups.toNat + 1) * 4) / 8 +
                bwenAlign8 (ps.nGroups.toNat * 4) / 8 + g.val :=
              congrArg (· + g.val) (by dsimp only [offY0]; rw [hpW, hnnzW, hnW, hngW])
            rw [hWOff, hGWEq (by omega) ⟨g.val, hglt⟩]
            have hgk := (hGpos (by omega)).2
              ⟨g.val, by
                unfold UnifiedProb.effNg; simp only [hPne, Bool.false_eq_true, ↓reduceIte]; omega⟩
            exact Bool.and_eq_true_iff.mpr
              ⟨hgk.2.1, decide_eq_true (hgk.2.2 ▸ P.hgWeight
                ⟨g.val, by simp only [hPne, Bool.false_eq_true, ↓reduceIte]; omega⟩)⟩
  · dsimp only
    refine ⟨hnW.trans hPn, hpW.trans hPp, hngW.trans hPng, ?_, ?_, ?_, ?_, ?_⟩
    · intro i j
      rw [hPXeq ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ (by omega) (by omega)]
      change cscEntry M' i j = cscEntry M ⟨i.val, by omega⟩ ⟨j.val, by omega⟩
      have hcast : ∀ (A B : CscMat) (h : A = B) (iA : Fin A.n) (jA : Fin A.p),
          cscEntry A iA jA = cscEntry B ⟨iA.val, h ▸ iA.isLt⟩ ⟨jA.val, h ▸ jA.isLt⟩ := by
        intro A B h; subst h; intro _ _; rfl
      exact hcast M' M hM'Eq i j
    · intro i
      have hi : i.val < ps.n.toNat := by omega
      exact (congrArg (fun idx => f64ValRat (pws.getD idx 0#64))
        (congrArg (· + i.val) hoffYEq)).trans
        (by rw [hYeq ⟨i.val, hi⟩]; exact (hY ⟨i.val, by omega⟩).2)
    · intro j
      have hj : j.val < ps.p.toNat := by omega
      have h1 : 8 + ((pws.getD 3 0#64).toNat + 1) +
          bwenAlign8 ((pws.getD 5 0#64).toNat * 4) / 8 + (pws.getD 5 0#64).toNat +
          (pws.getD 2 0#64).toNat + j.val = offY0 + ps.n.toNat + j.val :=
        congrArg (· + j.val) (by dsimp only [offY0]; rw [hpW, hnnzW, hnW])
      have h2 : 8 + ((pws.getD 3 0#64).toNat + 1) +
          bwenAlign8 ((pws.getD 5 0#64).toNat * 4) / 8 + (pws.getD 5 0#64).toNat +
          (pws.getD 2 0#64).toNat + (pws.getD 3 0#64).toNat + j.val =
          offY0 + ps.n.toNat + ps.p.toNat + j.val :=
        congrArg (· + j.val) (by dsimp only [offY0]; rw [hpW, hnnzW, hnW])
      have h3 : 8 + ((pws.getD 3 0#64).toNat + 1) +
          bwenAlign8 ((pws.getD 5 0#64).toNat * 4) / 8 + (pws.getD 5 0#64).toNat +
          (pws.getD 2 0#64).toNat + (pws.getD 3 0#64).toNat + (pws.getD 3 0#64).toNat + j.val =
          offY0 + ps.n.toNat + ps.p.toNat + ps.p.toNat + j.val :=
        congrArg (· + j.val) (by dsimp only [offY0]; rw [hpW, hnnzW, hnW])
      have h4 : 8 + ((pws.getD 3 0#64).toNat + 1) +
          bwenAlign8 ((pws.getD 5 0#64).toNat * 4) / 8 + (pws.getD 5 0#64).toNat +
          (pws.getD 2 0#64).toNat + (pws.getD 3 0#64).toNat + (pws.getD 3 0#64).toNat +
          (pws.getD 3 0#64).toNat + j.val =
          offY0 + ps.n.toNat + ps.p.toNat + ps.p.toNat + ps.p.toNat + j.val :=
        congrArg (· + j.val) (by dsimp only [offY0]; rw [hpW, hnnzW, hnW])
      have h5 : 8 + ((pws.getD 3 0#64).toNat + 1) +
          bwenAlign8 ((pws.getD 5 0#64).toNat * 4) / 8 + (pws.getD 5 0#64).toNat +
          (pws.getD 2 0#64).toNat + (pws.getD 3 0#64).toNat + (pws.getD 3 0#64).toNat +
          (pws.getD 3 0#64).toNat + (pws.getD 3 0#64).toNat + j.val =
          offY0 + ps.n.toNat + ps.p.toNat + ps.p.toNat + ps.p.toNat + ps.p.toNat + j.val :=
        congrArg (· + j.val) (by dsimp only [offY0]; rw [hpW, hnnzW, hnW])
      rw [h1, h2, h3, h4, h5, hLpEq ⟨j.val, hj⟩, hLnEq ⟨j.val, hj⟩, hRhoEq ⟨j.val, hj⟩,
        hLoEq ⟨j.val, hj⟩, hHiEq ⟨j.val, hj⟩]
      have hCj := hC ⟨j.val, by omega⟩
      exact ⟨hCj.2.1, hCj.2.2.2.1, hCj.2.2.2.2.2.1,
        by rw [hCj.2.2.2.2.2.2.1]; rfl, by rw [hCj.2.2.2.2.2.2.2]; rfl⟩
    · have heff1 : (if (pws.getD 4 0#64).toNat == 0 then 1 else (pws.getD 4 0#64).toNat) + 1 =
          P.effNg + 1 := by unfold UnifiedProb.effNg; rw [hngW, hPng]
      intro k
      by_cases hng0 : ps.nGroups.toNat = 0
      · have hP0 : P.ng = 0 := by omega
        have hgz := hGzero hP0
        have h0b : ((pws.getD 4 0#64).toNat == 0) = true := beq_iff_eq.mpr (hngW.trans hng0)
        simp only [h0b, ↓reduceIte]
        by_cases hk0 : k.val = 0
        · simp only [hk0, beq_self_eq_true, ↓reduceIte]; exact hgz.1.symm
        · have hk0b : (k.val == 0) = false := beq_false_of_ne hk0
          simp only [hk0b, Bool.false_eq_true, ↓reduceIte, hpW]
          have hke : (⟨k.val, Nat.lt_of_lt_of_eq k.isLt heff1⟩ : Fin (P.effNg + 1)) =
              ⟨P.effNg, Nat.lt_succ_self _⟩ := by
            apply Fin.ext
            have hklt := k.isLt; simp only [h0b, ↓reduceIte] at hklt
            unfold UnifiedProb.effNg; simp only [hP0, beq_self_eq_true, ↓reduceIte]; omega
          rw [hke, hgz.2.1, hPp]
      · have hng0b : ((pws.getD 4 0#64).toNat == 0) = false := beq_false_of_ne (by omega)
        simp only [hng0b, Bool.false_eq_true, ↓reduceIte]
        have hklt : k.val < ps.nGroups.toNat + 1 := by
          have hk' := k.isLt; simp only [hng0b, Bool.false_eq_true, ↓reduceIte] at hk'; omega
        have hGOff : 8 + ((pws.getD 3 0#64).toNat + 1) +
            bwenAlign8 ((pws.getD 5 0#64).toNat * 4) / 8 + (pws.getD 5 0#64).toNat +
            (pws.getD 2 0#64).toNat + (pws.getD 3 0#64).toNat + (pws.getD 3 0#64).toNat +
            (pws.getD 3 0#64).toNat + (pws.getD 3 0#64).toNat + (pws.getD 3 0#64).toNat =
            offY0 + ps.n.toNat + ps.p.toNat + ps.p.toNat + ps.p.toNat +
            ps.p.toNat + ps.p.toNat := by dsimp only [offY0]; rw [hpW, hnnzW, hnW]
        exact (congrArg (fun off => getU32Word pws off k.val) hGOff).trans
          ((hGPtrEq (by omega) ⟨k.val, hklt⟩).trans (congrArg P.gPtr (Fin.ext rfl)))
    · have heff : (if (pws.getD 4 0#64).toNat == 0 then 1 else (pws.getD 4 0#64).toNat) =
          P.effNg := by unfold UnifiedProb.effNg; rw [hngW, hPng]
      intro g
      by_cases hng0 : ps.nGroups.toNat = 0
      · have hP0 : P.ng = 0 := by omega
        have h0b : ((pws.getD 4 0#64).toNat == 0) = true := beq_iff_eq.mpr (hngW.trans hng0)
        have hgz := (hGzero hP0).2.2 ⟨g.val, Nat.lt_of_lt_of_eq g.isLt heff⟩
        simp only [h0b, ↓reduceIte, Option.getD_some]
        exact ⟨hgz.1.symm, hgz.2.symm⟩
      · have hng0b : ((pws.getD 4 0#64).toNat == 0) = false := beq_false_of_ne (by omega)
        simp only [hng0b, Bool.false_eq_true, ↓reduceIte]
        have hglt : g.val < ps.nGroups.toNat := by
          have hg' := g.isLt; simp only [hng0b, Bool.false_eq_true, ↓reduceIte] at hg'; omega
        have hPne : (P.ng == 0) = false := beq_false_of_ne (by omega)
        have hgk := (hGpos (by omega)).2
          ⟨g.val, by
            unfold UnifiedProb.effNg; simp only [hPne, Bool.false_eq_true, ↓reduceIte]; omega⟩
        have hKOff : 8 + ((pws.getD 3 0#64).toNat + 1) +
            bwenAlign8 ((pws.getD 5 0#64).toNat * 4) / 8 + (pws.getD 5 0#64).toNat +
            (pws.getD 2 0#64).toNat + (pws.getD 3 0#64).toNat + (pws.getD 3 0#64).toNat +
            (pws.getD 3 0#64).toNat + (pws.getD 3 0#64).toNat + (pws.getD 3 0#64).toNat +
            bwenAlign8 (((pws.getD 4 0#64).toNat + 1) * 4) / 8 =
            offY0 + ps.n.toNat + ps.p.toNat + ps.p.toNat + ps.p.toNat +
            ps.p.toNat + ps.p.toNat + bwenAlign8 ((ps.nGroups.toNat + 1) * 4) / 8 := by
          dsimp only [offY0]; rw [hpW, hnnzW, hnW, hngW]
        have hWOff : 8 + ((pws.getD 3 0#64).toNat + 1) +
            bwenAlign8 ((pws.getD 5 0#64).toNat * 4) / 8 + (pws.getD 5 0#64).toNat +
            (pws.getD 2 0#64).toNat + (pws.getD 3 0#64).toNat + (pws.getD 3 0#64).toNat +
            (pws.getD 3 0#64).toNat + (pws.getD 3 0#64).toNat + (pws.getD 3 0#64).toNat +
            bwenAlign8 (((pws.getD 4 0#64).toNat + 1) * 4) / 8 +
            bwenAlign8 ((pws.getD 4 0#64).toNat * 4) / 8 + g.val =
            offY0 + ps.n.toNat + ps.p.toNat + ps.p.toNat + ps.p.toNat +
            ps.p.toNat + ps.p.toNat + bwenAlign8 ((ps.nGroups.toNat + 1) * 4) / 8 +
            bwenAlign8 (ps.nGroups.toNat * 4) / 8 + g.val :=
          congrArg (· + g.val) (by dsimp only [offY0]; rw [hpW, hnnzW, hnW, hngW])
        refine ⟨?_, ?_⟩
        · have hkEq := (congrArg (fun off => getU32Word pws off g.val) hKOff).trans
            (hGKindEq (by omega) ⟨g.val, hglt⟩)
          have hk1 := hgk.1
          dsimp only at hkEq hk1
          exact (congrArg (fun x => (decodeBlockKind x).getD .bwen) hkEq).trans
            (by rw [hk1, Option.getD_some])
        · have hwEq := (congrArg (fun idx => pws.getD idx 0#64) hWOff).trans
            (hGWEq (by omega) ⟨g.val, hglt⟩)
          exact (congrArg f64ValRat hwEq).trans
            (hgk.2.2.trans (congrArg P.gWeight (Fin.ext rfl)))

/-! ## 4. Monotonicity of `PrimalResRowState` & Sparse Dot Rump Lemmas -/

private theorem ratPow_antitone_unit {u : Rat} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    ∀ {a b : Nat}, a ≤ b → ratPow (1 - u) b ≤ ratPow (1 - u) a
  | _, _, h => by
    induction h with
    | refl => exact Rat.le_refl
    | @step m _ ih =>
      rw [ratPow_succ]
      have hnn : 0 ≤ ratPow (1 - u) m := ratPow_nonneg (by grind) m
      have h1 : (1 - u) * ratPow (1 - u) m ≤ 1 * ratPow (1 - u) m :=
        Rat.mul_le_mul_of_nonneg_right (by grind) hnn
      grind

/-- `PrimalResRowState` is monotone in update count `nnz` (`d ≤ d'`), allowing sparse CSC column
scatter to leave untouched rows at `d` and advance the whole vector's outer bound to `d'`. -/
theorem primalResRowState_mono {rBit aBit : BitVec 64} {d d' : Nat} {exactR : Rat}
    (hle : d ≤ d') (h : PrimalResRowState rBit aBit d exactR) :
    PrimalResRowState rBit aBit d' exactR := by
  rcases h with ⟨Sp, Pabs, hPnn, hSpAbs, h0, hfin⟩
  have hu0 : 0 ≤ u64 := Rat.le_of_lt u64_pos
  have hu1 : u64 ≤ 1 := by
    unfold u64; rw [← pow2Z_zero]; exact pow2Z_le_of_le (by omega)
  have huLt1 : u64 < 1 := by
    have h1 := pow2Z_le_of_le (show (-53 : Int) ≤ -1 by omega)
    rw [pow2Z_neg_one] at h1; unfold u64; grind
  refine ⟨Sp, Pabs, hPnn, hSpAbs, fun hd' => h0 (by omega), fun hf => ?_⟩
  obtain ⟨haNN, hsum, habs, hprod⟩ := hfin hf
  have hp1 := ratPow_mono_of_ge_one (by grind : (1 : Rat) ≤ 1 + u64) hle
  have hp2 := ratPow_antitone_unit hu0 hu1 hle
  have h1 := Rat.mul_le_mul_of_nonneg_right (by grind : ratPow (1 + u64) d - 1 ≤
    ratPow (1 + u64) d' - 1) hPnn
  have h2 := Rat.mul_le_mul_of_nonneg_right hp2 hPnn
  have h3 := Rat.mul_le_mul_of_nonneg_right
    (Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr hle)
      (rat_div_nonneg (a := (1 : Rat)) (by decide) (by grind : 0 < 1 - u64)))
    (Rat.le_of_lt eta64_pos)
  have heD1 : (d : Rat) * (1 / (1 - u64)) = (d : Rat) / (1 - u64) := by grind
  have heD2 : (d' : Rat) * (1 / (1 - u64)) = (d' : Rat) / (1 - u64) := by grind
  rw [heD1, heD2] at h3
  exact ⟨haNN, Rat.le_trans hsum h1, Rat.le_trans h2 habs, by grind⟩

/-- Per-column Rump dot-product accumulator state after `k` sparse terms (`bwen_csc_dot_col`). -/
@[expose] def CscDotAccState (sBit aBit : BitVec 64) (k : Nat) (exactS : Rat) : Prop :=
  ∃ Sp Pabs : Rat,
    0 ≤ Pabs ∧
    Sp.abs ≤ Pabs ∧
    (k = 0 → Sp = 0 ∧ Pabs = 0 ∧ exactS = 0) ∧
    (f64IsFinite sBit = true ∧ f64IsFinite aBit = true →
      0 ≤ f64ValRat aBit ∧
      (f64ValRat sBit - Sp).abs ≤ (ratPow (1 + u64) k - 1) * Pabs ∧
      ratPow (1 - u64) k * Pabs ≤ f64ValRat aBit ∧
      (Sp - exactS).abs ≤ (u64 / (1 - u64)) * Pabs + ((k : Rat) / (1 - u64)) * eta64)

theorem cscDotAccState_init : CscDotAccState 0#64 0#64 0 0 := by
  refine ⟨0, 0, Rat.le_refl, by rw [rat_abs_eq]; simp, fun _ => ⟨rfl, rfl, rfl⟩, fun _ => ?_⟩
  rw [f64ValRat_zero, ratPow_zero, ratPow_zero]
  refine ⟨Rat.le_refl, ?_, by grind, ?_⟩
  · rw [show (0 : Rat) - 0 = 0 by grind, rat_abs_eq]; simp
  · rw [show (0 : Rat) - 0 = 0 by grind, rat_abs_eq]; simp; grind

theorem cscDotAccState_step {sOld aOld xBit vBit pNew sNew aNew : BitVec 64}
    {k : Nat} {exactOld : Rat}
    (hOld : CscDotAccState sOld aOld k exactOld)
    (hpRel : floatResultRel .d (UnpackedFloat.mul .binary64
      (unpackFloat .d xBit) (unpackFloat .d vBit)) pNew)
    (hsRel : floatResultRel .d (UnpackedFloat.add .binary64
      (unpackFloat .d sOld) (unpackFloat .d pNew)) sNew)
    (haRel : floatResultRel .d (UnpackedFloat.add .binary64
      (unpackFloat .d aOld) (unpackFloat .d (pNew &&& ivAbsMask))) aNew) :
    CscDotAccState sNew aNew (k + 1) (exactOld + f64ValRat xBit * f64ValRat vBit) := by
  rcases hOld with ⟨SpOld, PabsOld, hPnn, hSpAbs, _, hOldFin⟩
  have hu0 : 0 ≤ u64 := Rat.le_of_lt u64_pos
  have hu1 : u64 ≤ 1 := by
    unfold u64; rw [← pow2Z_zero]; exact pow2Z_le_of_le (by omega)
  have huLt1 : u64 < 1 := by
    have h1 := pow2Z_le_of_le (show (-53 : Int) ≤ -1 by omega)
    rw [pow2Z_neg_one] at h1; unfold u64; grind
  let prodR : Rat := f64ValRat (f64Mul xBit vBit)
  refine ⟨SpOld + prodR, PabsOld + prodR.abs, by have := rat_abs_nonneg prodR; grind, ?_,
    fun h => by omega, fun ⟨hsNewF, haNewF⟩ => ?_⟩
  · have h1 := rat_abs_add_le SpOld prodR; grind
  · have hsEq : sNew = f64Add sOld pNew := (floatResultRel_eq_pack_of_finite hsRel hsNewF).2
    have haEq : aNew = f64Add aOld (pNew &&& ivAbsMask) :=
      (floatResultRel_eq_pack_of_finite haRel haNewF).2
    obtain ⟨hsOldF, hpF⟩ := f64IsFinite_operands_of_fadd (hsEq ▸ hsNewF)
    obtain ⟨haOldF, hpAbsF⟩ := f64IsFinite_operands_of_fadd (haEq ▸ haNewF)
    have hpEq : pNew = f64Mul xBit vBit := (floatResultRel_eq_pack_of_finite hpRel hpF).2
    obtain ⟨hxF, hvF⟩ := f64IsFinite_operands_of_fmul (hpEq ▸ hpF)
    obtain ⟨haOldNN, hsumOld, habsOld, hprodOld⟩ := hOldFin ⟨hsOldF, haOldF⟩
    have haNewNN : 0 ≤ f64ValRat aNew := by
      rw [haEq]
      exact fadd_nonneg_of_nonneg haOldF hpAbsF (haEq ▸ haNewF) haOldNN
        (f64ValRat_nonneg_of_fabs pNew)
    have haddErr := fadd_exact_subnormal_relErr hsOldF hpF (hsEq ▸ hsNewF)
    rw [← hsEq, hpEq] at haddErr
    have habsErr := fadd_exact_subnormal_relErr haOldF hpAbsF (haEq ▸ haNewF)
    rw [← haEq, ivAbsMask, f64ValRat_fabs, hpEq] at habsErr
    have hsumNew : (f64ValRat sNew - (SpOld + prodR)).abs ≤
        (ratPow (1 + u64) (k + 1) - 1) * (PabsOld + prodR.abs) := by
      have hc := pureRelAdd_combine (dL := k) (dR := 0) (sL := f64ValRat sOld)
        (sR := prodR) (E_L := SpOld) (E_R := prodR) (A_L := PabsOld) (A_R := prodR.abs)
        (s := f64ValRat sNew) hu0 hPnn (rat_abs_nonneg prodR) hSpAbs Rat.le_refl hsumOld
        (by rw [ratPow_zero, show prodR - prodR = 0 by grind, rat_abs_eq]; simp; grind)
        haddErr
      rw [Nat.max_eq_left (Nat.zero_le _)] at hc; exact hc
    have habsNew : ratPow (1 - u64) (k + 1) * (PabsOld + prodR.abs) ≤ f64ValRat aNew := by
      have hc := pureRelAbsAdd_combine (dL := k) (dR := 0) (aL := f64ValRat aOld)
        (aR := prodR.abs) (A_L := PabsOld) (A_R := prodR.abs) (a := f64ValRat aNew)
        hu0 hu1 hPnn (rat_abs_nonneg prodR) habsOld (by rw [ratPow_zero]; grind) habsErr
      rw [Nat.max_eq_left (Nat.zero_le _)] at hc; exact hc
    have hprodNew : ((SpOld + prodR) - (exactOld + f64ValRat xBit * f64ValRat vBit)).abs ≤
        (u64 / (1 - u64)) * (PabsOld + prodR.abs) +
        (((k + 1 : Nat) : Rat) / (1 - u64)) * eta64 := by
      have hmix := fmul_mixedRnErr hxF hvF (hpEq ▸ hpF)
      have hinv := mixedRnErr_inv_bound hu0 huLt1 hmix
      have htri := rat_abs_add_le (SpOld - exactOld) (prodR - f64ValRat xBit * f64ValRat vBit)
      rw [show SpOld - exactOld + (prodR - f64ValRat xBit * f64ValRat vBit) =
            (SpOld + prodR) - (exactOld + f64ValRat xBit * f64ValRat vBit) by grind] at htri
      have hden : 1 - u64 ≠ 0 := by grind
      rw [Rat.natCast_add]
      change ((SpOld + prodR) - (exactOld + f64ValRat xBit * f64ValRat vBit)).abs ≤ _
      dsimp only [prodR] at htri hinv ⊢; grind
    exact ⟨haNewNN, hsumNew, habsNew, hprodNew⟩

/-- Final Rump enclosure for `bwen_csc_dot_col`: given `1 ≤ m ≤ n < 2^50` and
`CscDotDenomCtx n uOverDenHi`, concludes `f64ValRat lo ≤ exactS ∧ exactS ≤ f64ValRat hi`. -/
theorem cscDotAccState_enclosure {n m : Nat} (hm1 : 1 ≤ m) (hmn : m ≤ n) (hnMax : n + 1 < 2 ^ 51)
    {sBit aBit uOverDenHi coeffHi mEtaHi ca errHi lo hi : BitVec 64} {exactS : Rat}
    (hAcc : CscDotAccState sBit aBit m exactS)
    (hCtx : CscDotDenomCtx n uOverDenHi)
    (hsF : f64IsFinite sBit = true) (haF : f64IsFinite aBit = true)
    (hloF : f64IsFinite lo = true) (hhiF : f64IsFinite hi = true)
    (hcoeff : f64IsFinite coeffHi = true →
      ((m + 1 : Nat) : Rat) * f64ValRat uOverDenHi ≤ f64ValRat coeffHi)
    (hmeta : f64IsFinite mEtaHi = true → (m : Rat) * (2 * eta64) ≤ f64ValRat mEtaHi)
    (hca : f64IsFinite ca = true → f64IsFinite coeffHi = true ∧ f64IsFinite aBit = true ∧
      f64ValRat coeffHi * f64ValRat aBit ≤ f64ValRat ca)
    (herr : f64IsFinite errHi = true → f64IsFinite ca = true ∧ f64IsFinite mEtaHi = true ∧
      f64ValRat ca + f64ValRat mEtaHi ≤ f64ValRat errHi)
    (hlo : f64IsFinite lo = true → f64IsFinite sBit = true ∧ f64IsFinite errHi = true ∧
      f64ValRat lo ≤ f64ValRat sBit - f64ValRat errHi)
    (hhi : f64IsFinite hi = true → f64IsFinite sBit = true ∧ f64IsFinite errHi = true ∧
      f64ValRat sBit + f64ValRat errHi ≤ f64ValRat hi) :
    f64ValRat lo ≤ exactS ∧ exactS ≤ f64ValRat hi := by
  obtain ⟨kuHi, twoKuHi, denomLo, hdenPos, hku, h2ku, hden, _, huOverDen⟩ := hCtx
  obtain ⟨_, herrF, hloLe⟩ := hlo hloF
  obtain ⟨_, _, hhiLe⟩ := hhi hhiF
  obtain ⟨hcaF, hmetaF, herrLe⟩ := herr herrF
  obtain ⟨hcoeffF, _, hcaLe⟩ := hca hcaF
  have hcoeffLe := hcoeff hcoeffF
  have hmetaLe := hmeta hmetaF
  rcases hAcc with ⟨Sp, Pabs, hPnn, _, _, hfin⟩
  obtain ⟨haNN, hsum, habsPow, hprod⟩ := hfin ⟨hsF, haF⟩
  have hu0 : 0 ≤ u64 := Rat.le_of_lt u64_pos
  have hu1 : u64 ≤ 1 := by
    unfold u64; rw [← pow2Z_zero]; exact pow2Z_le_of_le (by omega)
  have huHalf : u64 ≤ 1 / 2 := by
    unfold u64; rw [← pow2Z_neg_one]; exact pow2Z_le_of_le (by omega)
  have hBern := one_sub_mul_le_pow hu0 hu1 m
  have habsLin : (1 - (m : Rat) * u64) * Pabs ≤ f64ValRat aBit :=
    Rat.le_trans (Rat.mul_le_mul_of_nonneg_right hBern hPnn) habsPow
  have h2mu_lt1 : 2 * (((m + 1 : Nat) : Rat) * u64) < 1 := by
    have hlt51 : ((m + 1 : Nat) : Rat) < ((2 ^ 51 : Nat) : Rat) :=
      Rat.natCast_lt_natCast.mpr (by omega)
    have hmul : 0 < (((2 ^ 51 : Nat) : Rat) - ((m + 1 : Nat) : Rat)) * u64 :=
      rat_mul_pos (by grind) u64_pos
    have hpow : ((2 ^ 51 : Nat) : Rat) * u64 = pow2Z (-2) := by
      unfold u64; rw [← pow2Z_ofNat_eq 51, ← pow2Z_add]; congr 1
    have hp2 : pow2Z (-2) = (1 : Rat) / 4 := by
      rw [show (-2 : Int) = -1 + -1 by omega, pow2Z_add, pow2Z_neg_one]; grind
    have hlt14 : ((m + 1 : Nat) : Rat) * u64 < 1 / 4 := by
      have he : (((2 ^ 51 : Nat) : Rat) - ((m + 1 : Nat) : Rat)) * u64 =
          ((2 ^ 51 : Nat) : Rat) * u64 - ((m + 1 : Nat) : Rat) * u64 := by grind
      rw [he, hpow, hp2] at hmul; grind
    grind
  have hden_le : f64ValRat denomLo ≤ 1 - 2 * (((m + 1 : Nat) : Rat) * u64) := by
    have hmnR : ((m + 1 : Nat) : Rat) ≤ ((n + 1 : Nat) : Rat) :=
      Rat.natCast_le_natCast.mpr (by omega)
    have hmul := Rat.mul_le_mul_of_nonneg_right hmnR hu0
    grind
  have hcf : (((m + 1 : Nat) : Rat) * u64) / (1 - 2 * (((m + 1 : Nat) : Rat) * u64)) ≤
      f64ValRat coeffHi := by
    have hmu_nn : 0 ≤ ((m + 1 : Nat) : Rat) * u64 := Rat.mul_nonneg Rat.natCast_nonneg hu0
    have h1 := rat_one_div_le_one_div hdenPos hden_le
    have h2 := Rat.mul_le_mul_of_nonneg_left h1 hmu_nn
    have h3 := Rat.mul_le_mul_of_nonneg_left huOverDen (Rat.natCast_nonneg (a := m + 1))
    have he1 : (((m + 1 : Nat) : Rat) * u64) * (1 / (1 - 2 * (((m + 1 : Nat) : Rat) * u64))) =
        (((m + 1 : Nat) : Rat) * u64) / (1 - 2 * (((m + 1 : Nat) : Rat) * u64)) := by grind
    have he2 : (((m + 1 : Nat) : Rat) * u64) * (1 / f64ValRat denomLo) =
        ((m + 1 : Nat) : Rat) * (u64 / f64ValRat denomLo) := by grind
    have h4 : (((m + 1 : Nat) : Rat) * u64) / (1 - 2 * (((m + 1 : Nat) : Rat) * u64)) ≤
        ((m + 1 : Nat) : Rat) * (u64 / f64ValRat denomLo) := by
      rw [← he1, ← he2]; exact h2
    exact Rat.le_trans h4 (Rat.le_trans h3 hcoeffLe)
  have hrump := rump_enclosure (k := m + 1) (m_prod := m)
    hu0 huHalf (Rat.le_of_lt eta64_pos) (by omega) h2mu_lt1 hPnn haNN
    (by simpa using hsum) (by simpa using habsLin) hprod
  have hcfMul := Rat.mul_le_mul_of_nonneg_right hcf haNN
  have herrBd : (f64ValRat sBit - exactS).abs ≤ f64ValRat errHi := by grind
  rw [rat_abs_le_iff] at herrBd; grind

/-- Exact bridge from `P.xtVec v j` to `cscColDotSlice M hV j' v` via
`WireCsc.finSum_eq_csc_sum_slice`. -/
theorem xtVec_eq_cscColDotSlice {ps : BwenCscProbStruct} {pb : CscProbBufs}
    {M : CscMat} {P : UnifiedProb} (hVal : ValidatedCscProb ps pb M P)
    (j : Fin P.p) (v : RVec P.n) :
    P.xtVec v j =
      cscColDotSlice M hVal.hMval ⟨j.val, hVal.hMp.symm ▸ j.isLt⟩
        (fun i => v ⟨i.val, hVal.hMn ▸ i.isLt⟩) := by
  have hMn := hVal.hMn
  have hMp := hVal.hMp
  have hMv := hVal.hMval
  rw [← finSum_eq_csc_sum_slice hMv ⟨j.val, hMp.symm ▸ j.isLt⟩ (fun i => v ⟨i.val, hMn ▸ i.isLt⟩)]
  unfold UnifiedProb.xtVec UnifiedProb.col dot
  have hcast : ∀ (n1 n2 : Nat) (hn : n1 = n2) (f1 : Fin n1 → Rat) (f2 : Fin n2 → Rat),
      (∀ i : Fin n1, f1 i = f2 ⟨i.val, hn ▸ i.isLt⟩) → finSum f1 = finSum f2 := by
    intro n1 n2 hn; subst hn; intro f1 f2 hf; exact finSum_congr hf
  exact hcast P.n M.n hMn.symm _ _ fun i => by
    dsimp only
    rw [hVal.hX i j (hMn.symm ▸ i.isLt) (hMp.symm ▸ j.isLt)]

/-! ## 5. Group-Accessor & `CscProbMem` Framing Helpers -/

theorem cscValid_ng_pos {ps : BwenCscProbStruct} {pb : CscProbBufs} {M : CscMat} {P : UnifiedProb}
    (hVal : ValidatedCscProb ps pb M P) (hne : ps.nGroups ≠ 0#64) : P.ng > 0 := by
  have hPng := hVal.hng
  cases h : P.ng with
  | zero => exact absurd (BitVec.eq_of_toNat_eq (by rw [hPng, h]; rfl)) hne
  | succ _ => exact Nat.succ_pos _

theorem cscValid_effNg {ps : BwenCscProbStruct} {pb : CscProbBufs} {M : CscMat} {P : UnifiedProb}
    (hVal : ValidatedCscProb ps pb M P) :
    (ps.nGroups = 0#64 → (1#64 : BitVec 64).toNat = P.effNg) ∧
    (ps.nGroups ≠ 0#64 → ps.nGroups.toNat = P.effNg) := by
  have hPng := hVal.hng
  constructor
  · intro h0
    have hP0 : P.ng = 0 := by rw [← hPng, h0]; rfl
    unfold UnifiedProb.effNg; simp [hP0]
  · intro hne
    have hPpos := cscValid_ng_pos hVal hne
    have hneB : (P.ng == 0) = false := beq_false_of_ne (by omega)
    unfold UnifiedProb.effNg; simp [hneB, hPng]

theorem cscValid_grp_g0 {ps : BwenCscProbStruct} {pb : CscProbBufs} {M : CscMat} {P : UnifiedProb}
    {g : BitVec 64} (hVal : ValidatedCscProb ps pb M P) (hg : g.toNat < P.effNg) :
    (ps.nGroups = 0#64 → (0#64 : BitVec 64).toNat = P.g0 ⟨g.toNat, hg⟩) ∧
    (ps.nGroups ≠ 0#64 →
      g.toNat < pb.gPtrWs.length ∧
      (pb.gPtrWs.getD g.toNat 0#32).toNat = P.g0 ⟨g.toNat, hg⟩) := by
  have hPng := hVal.hng
  constructor
  · intro h0
    have hP0 : P.ng = 0 := by rw [← hPng, h0]; rfl
    have hg0 : g.toNat = 0 := by
      unfold UnifiedProb.effNg at hg
      simp only [hP0, beq_self_eq_true, ↓reduceIte] at hg; omega
    unfold UnifiedProb.g0
    have hfin : (⟨g.toNat, hg⟩ : Fin P.effNg).castSucc = ⟨0, Nat.zero_lt_succ _⟩ :=
      Fin.ext (by simp [hg0])
    rw [hfin, P.hgPtr0]; rfl
  · intro hne
    have hPpos := cscValid_ng_pos hVal hne
    have hlen := (hVal.hgL hPpos).1
    have hneB : (P.ng == 0) = false := beq_false_of_ne (by omega)
    have hglt : g.toNat < P.ng := by
      unfold UnifiedProb.effNg at hg; simp only [hneB, Bool.false_eq_true, ↓reduceIte] at hg; omega
    exact ⟨by omega, (hVal.hGpos hPpos).1 (⟨g.toNat, hg⟩ : Fin P.effNg).castSucc⟩

theorem cscValid_grp_g1 {ps : BwenCscProbStruct} {pb : CscProbBufs} {M : CscMat} {P : UnifiedProb}
    {g : BitVec 64} (hVal : ValidatedCscProb ps pb M P) (hg : g.toNat < P.effNg) :
    (ps.nGroups = 0#64 → ps.p.toNat = P.g1 ⟨g.toNat, hg⟩) ∧
    (ps.nGroups ≠ 0#64 →
      g.toNat + 1 < pb.gPtrWs.length ∧
      (pb.gPtrWs.getD (g.toNat + 1) 0#32).toNat = P.g1 ⟨g.toNat, hg⟩) := by
  have hPp := hVal.hp
  have hPng := hVal.hng
  constructor
  · intro h0
    have hP0 : P.ng = 0 := by rw [← hPng, h0]; rfl
    have hg0 : g.toNat = 0 := by
      unfold UnifiedProb.effNg at hg
      simp only [hP0, beq_self_eq_true, ↓reduceIte] at hg; omega
    unfold UnifiedProb.g1
    have hfin : (⟨g.toNat, hg⟩ : Fin P.effNg).succ = ⟨P.effNg, Nat.lt_succ_self _⟩ := by
      apply Fin.ext; unfold UnifiedProb.effNg
      simp only [hP0, beq_self_eq_true, ↓reduceIte, Fin.val_succ, hg0]
    rw [hfin, P.hgPtrLast, hPp]
  · intro hne
    have hPpos := cscValid_ng_pos hVal hne
    have hlen := (hVal.hgL hPpos).1
    have hneB : (P.ng == 0) = false := beq_false_of_ne (by omega)
    have hglt : g.toNat < P.ng := by
      unfold UnifiedProb.effNg at hg; simp only [hneB, Bool.false_eq_true, ↓reduceIte] at hg; omega
    exact ⟨by omega, (hVal.hGpos hPpos).1 (⟨g.toNat, hg⟩ : Fin P.effNg).succ⟩

theorem cscValid_grp_kind_w {ps : BwenCscProbStruct} {pb : CscProbBufs} {M : CscMat}
    {P : UnifiedProb} {g : BitVec 64} (hVal : ValidatedCscProb ps pb M P) (hg : g.toNat < P.effNg) :
    (ps.nGroups = 0#64 →
      P.gKind ⟨g.toNat, hg⟩ = .bwen ∧ P.gWeight ⟨g.toNat, hg⟩ = 0) ∧
    (ps.nGroups ≠ 0#64 →
      g.toNat < pb.gKindWs.length ∧ g.toNat < pb.gWws.length ∧
      decodeBlockKind (pb.gKindWs.getD g.toNat 0#32).toNat = some (P.gKind ⟨g.toNat, hg⟩) ∧
      f64IsFinite (pb.gWws.getD g.toNat 0#64) = true ∧
      f64ValRat (pb.gWws.getD g.toNat 0#64) = P.gWeight ⟨g.toNat, hg⟩) := by
  have hPng := hVal.hng
  constructor
  · intro h0
    have hP0 : P.ng = 0 := by rw [← hPng, h0]; rfl
    exact (hVal.hGzero hP0).2.2 ⟨g.toNat, hg⟩
  · intro hne
    have hPpos := cscValid_ng_pos hVal hne
    have hlens := hVal.hgL hPpos
    have hneB : (P.ng == 0) = false := beq_false_of_ne (by omega)
    have hglt : g.toNat < P.ng := by
      unfold UnifiedProb.effNg at hg; simp only [hneB, Bool.false_eq_true, ↓reduceIte] at hg; omega
    have hgk := (hVal.hGpos hPpos).2 ⟨g.toNat, hg⟩
    exact ⟨by omega, by omega, hgk.1, hgk.2.1, hgk.2.2⟩

end

end LeanQbe.T.Examples.NumOpt.Proofs.CscHelpers
