/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.Convex.CheckerSpecs
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude
import LeanQbe.T.Examples.NumOpt.Proofs.Tactics
import Init.Grind
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Examples.NumOpt.Proofs.Tactics

/-!
# `NumOpt.Proofs.CheckerHelpers`: Shared Pure & Framing Lemmas for Checker Leaves

Shared zero-duplication lemmas imported by all parallel `Proofs/Checker/*` leaves:
1. Alignment & sizing arithmetic (`bwenAlign8_bv_eq`, `bwenProbBytesSize_lt_2_60`).
2. Exact bidirectional `BWN1` wire-buffer slab split (`bwn1_probBuf_split`), carving `ProbMem`
   (including `array (t := i32)` `group_ptr` / `group_kind` via `array64_eq_array_i32_unpack`)
   directly from `bytes bufPtr (bytes64 pws)` and rejoining it losslessly.
3. Exact `decodeProbWords` reconstruction (`decodeProbWords_of_parsed_validated`) and
   `UnifiedCertWitness` congruence (`unifiedCertWitness_congr`).
4. `bwen_check_bytes` work-buffer split (`work_check_split`).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.foldPk true
set_option framecalc.normIdx true

namespace LeanQbe.T.Examples.NumOpt.Proofs.CheckerHelpers

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext FC.Head LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
open LeanQbe.T.Examples.GrindCheckers.Common
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.C0Grind

public section

/-! ## 1. Alignment & Sizing Bounds -/

theorem bwenAlign8_bv_eq (x : BitVec 64) (hx : x.toNat + 7 < 2 ^ 64) :
    ((x + 7#64) &&& ~~~7#64).toNat = bwenAlign8 x.toNat := by
  rw [bv64_and_not7_toNat, bv64_add_toNat x 7#64 (by simp only [BitVec.toNat_ofNat]; omega)]
  simp only [BitVec.toNat_ofNat]
  unfold bwenAlign8; omega

theorem bwenProbBytesSize_eq_of_valid {n p ng : Nat}
    (hn1 : 1 ≤ n) (hnM : n ≤ bwenMaxDim) (hp1 : 1 ≤ p) (hpM : p ≤ bwenMaxDim) (hng : ng ≤ p) :
    bwenProbBytesSize n p ng =
      if ng > 0 then bwenWireHdrBytes + n * p * 8 + n * 8 + p * 40 +
        bwenAlign8 ((ng + 1) * 4) + bwenAlign8 (ng * 4) + ng * 8
      else bwenWireHdrBytes + n * p * 8 + n * 8 + p * 40 := by
  unfold bwenMaxDim at hnM hpM
  unfold bwenProbBytesSize bwenMaxDim
  have hfalse : (n == 0 || p == 0 || n > 1048576 || p > 1048576 || ng > p) = false := by
    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not]
    omega
  simp only [hfalse, Bool.false_eq_true, ↓reduceIte]

theorem bwenProbBytesSize_lt_2_60 (n p ng : Nat) :
    bwenProbBytesSize n p ng < 2 ^ 60 := by
  unfold bwenProbBytesSize bwenMaxDim bwenWireHdrBytes bwenAlign8
  split
  · decide
  · rename_i h
    simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or] at h
    dsimp only
    have hn : n ≤ 1048576 := by omega
    have hp : p ≤ 1048576 := by omega
    have hng : ng ≤ p := by omega
    have hnp : n * p ≤ 1048576 * 1048576 := Nat.mul_le_mul hn hp
    split <;> omega

theorem bwenAlign8_div8_mul8 (x : Nat) : (bwenAlign8 x / 8) * 8 = bwenAlign8 x := by
  unfold bwenAlign8; omega

/-! ## 2. Array Splitting Helpers (`array64`, `array i32`, `bytes`) -/

theorem array_i32_split_at (a : BitVec 64) (xs : List (BitVec 32)) (k : Nat) (hk : k ≤ xs.length) :
    array (t := i32) a xs =
      (array (t := i32) a (xs.take k) ⋆
        array (t := i32) (a + BitVec.ofNat 64 (4 * k)) (xs.drop k)) := by
  have hlen : (xs.take k).length = k := List.length_take_of_le hk
  have happ : xs = xs.take k ++ xs.drop k := (List.take_append_drop k xs).symm
  conv => lhs; rw [happ]
  rw [array_append, hlen]
  rfl

/-- Exact bidirectional `BWN1` buffer split: carves a `ProbMem probOutPtr ps pb` directly from
`bytes bufPtr (bytes64 pws) ⋆ BwenProbMem probOutPtr ps ⋆ R` whenever `ParsedProbLayout` holds! -/
theorem bwn1_probBuf_split {bufPtr probOutPtr : BitVec 64} {pws : List (BitVec 64)}
    {ps : BwenProbStruct} {pb : ProbBufs} {R : Mem 64 → Prop}
    (hlay : ParsedProbLayout bufPtr pws ps pb) :
    ∃ Rtail : Mem 64 → Prop,
      (∀ m0, (bytes bufPtr (bytes64 pws) ⋆ BwenProbMem probOutPtr ps ⋆ R) m0 →
        (ProbMem probOutPtr ps pb ⋆ Rtail) m0) ∧
      (∀ m0, (ProbMem probOutPtr ps pb ⋆ Rtail) m0 →
        (bytes bufPtr (bytes64 pws) ⋆ BwenProbMem probOutPtr ps ⋆ R) m0) := by
  rcases hlay with ⟨h8, _, _, _, hnE, hpE, hngE, hn1, hnM, hp1, hpM, hngP, hsz, _,
    hpX, hpY, hpLp, hpLn, hpRho, hpLo, hpHi,
    hxW, hyW, hlpW, hlnW, hrhoW, hloW, hhiW, hgPos, hgZero⟩
  let n := ps.n.toNat; let p := ps.p.toNat; let ng := ps.nGroups.toNat
  let offX := 8; let offY := offX + n * p; let offLp := offY + n
  let offLn := offLp + p; let offRho := offLn + p
  let offLo := offRho + p; let offHi := offLo + p
  let offGPtr := offHi + p
  let wGPtr := bwenAlign8 ((ng + 1) * 4) / 8
  let offGKind := offGPtr + wGPtr
  let wGKind := bwenAlign8 (ng * 4) / 8
  let offGW := offGKind + wGKind
  have hlenLt : 8 * pws.length < 2 ^ 64 := by
    have hlt := bwenProbBytesSize_lt_2_60 n p ng; omega
  have hlenEq : pws.length =
      if ng = 0 then offGPtr else offGW + ng := by
    have hsz' := hsz
    rw [bwenProbBytesSize_eq_of_valid hn1 hnM hp1 hpM hngP] at hsz'
    dsimp only [bwenWireHdrBytes] at hsz'
    by_cases h0 : ng = 0
    · have hngt : ¬(ps.nGroups.toNat > 0) := by dsimp only [ng] at h0; omega
      simp only [hngt, ↓reduceIte] at hsz'
      simp only [h0, ↓reduceIte]
      dsimp only [offGPtr, offHi, offLo, offRho, offLn, offLp, offY, offX, n, p, ng] at *
      omega
    · have hgt : ps.nGroups.toNat > 0 := by dsimp only [ng] at h0; omega
      simp only [hgt, ↓reduceIte] at hsz'
      simp only [h0, ↓reduceIte]
      have h1 := bwenAlign8_div8_mul8 ((ps.nGroups.toNat + 1) * 4)
      have h2 := bwenAlign8_div8_mul8 (ps.nGroups.toNat * 4)
      dsimp only [offGW, offGKind, offGPtr, offHi, offLo, offRho, offLn, offLp, offY, offX,
        wGPtr, wGKind, n, p, ng] at *
      omega
  have hbytesEq : bytes bufPtr (bytes64 pws) = array64 bufPtr pws :=
    (array64_eq_bytes bufPtr pws (by omega)).symm
  have hgeCore : offGPtr ≤ pws.length := by
    by_cases h0 : ng = 0 <;>
      simp only [h0, ↓reduceIte] at hlenEq <;>
      dsimp only [offGW, offGKind, offGPtr, wGPtr, wGKind] at hlenEq ⊢ <;> omega
  have hSplitCore : array64 bufPtr pws =
      (array64 bufPtr (pws.take offX) ⋆
        array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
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
    have hCoreDim : offX + n * p = offY ∧ offY + n = offLp ∧ offLp + p = offLn ∧
        offLn + p = offRho ∧ offRho + p = offLo ∧ offLo + p = offHi ∧ offHi + p = offGPtr :=
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    rw [array64_split_at bufPtr pws offX (by omega)]
    rw [step offX (n * p) (by omega)]
    rw [hCoreDim.1, step offY n (by omega)]
    rw [hCoreDim.2.1, step offLp p (by omega)]
    rw [hCoreDim.2.2.1, step offLn p (by omega)]
    rw [hCoreDim.2.2.2.1, step offRho p (by omega)]
    rw [hCoreDim.2.2.2.2.1, step offLo p (by omega)]
    rw [hCoreDim.2.2.2.2.2.1, step offHi p (by omega)]
    rw [hCoreDim.2.2.2.2.2.2]
    rw [← hpX, ← hpY, ← hpLp, ← hpLn, ← hpRho, ← hpLo, ← hpHi,
      ← hxW, ← hyW, ← hlpW, ← hlnW, ← hrhoW, ← hloW, ← hhiW]
    ac_rfl
  by_cases hng0 : ng = 0
  · have hps0 : ps.nGroups = 0#64 := BitVec.eq_of_toNat_eq hng0
    refine ⟨array64 bufPtr (pws.take offX) ⋆
        array64 (bufPtr + BitVec.ofNat 64 (8 * offGPtr)) (pws.drop offGPtr) ⋆ R, ?_, ?_⟩
    · intro m0 hm0
      rw [hbytesEq, hSplitCore] at hm0
      unfold ProbMem; simp only [hps0, ↓reduceIte, sep_emp]
      exact sep_cast hm0 (by ac_rfl)
    · intro m0 hm0
      unfold ProbMem at hm0; simp only [hps0, ↓reduceIte, sep_emp] at hm0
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
    refine ⟨array64 bufPtr (pws.take offX) ⋆
        array (t := i32) (ps.pGroupPtr + BitVec.ofNat 64 (4 * (ng + 1)))
          ((unpackU64ToU32 ((pws.drop offGPtr).take wGPtr)).drop (ng + 1)) ⋆
        array (t := i32) (ps.pGroupKind + BitVec.ofNat 64 (4 * ng))
          ((unpackU64ToU32 ((pws.drop offGKind).take wGKind)).drop ng) ⋆
        array64 (bufPtr + BitVec.ofNat 64 (8 * (offGW + ng))) (pws.drop (offGW + ng)) ⋆ R,
      ?_, ?_⟩
    · intro m0 hm0
      rw [hbytesEq, hSplitCore, hSplitTail] at hm0
      unfold ProbMem; simp only [hpsNe, ↓reduceIte]
      exact sep_cast hm0 (by ac_rfl)
    · intro m0 hm0
      unfold ProbMem at hm0; simp only [hpsNe, ↓reduceIte] at hm0
      rw [hbytesEq, hSplitCore, hSplitTail]
      exact sep_cast hm0 (by ac_rfl)

/-! ## 3. Exact `decodeProbWords` Reconstruction & `UnifiedCertWitness` Transfer -/

private theorem congrArg₂ {α β γ : Sort _} (f : α → β → γ) {a₁ a₂ : α} {b₁ b₂ : β}
    (ha : a₁ = a₂) (hb : b₁ = b₂) : f a₁ b₁ = f a₂ b₂ :=
  ha ▸ hb ▸ rfl

private theorem exists_of_dite_some {c : Prop} [Decidable c] {α : Type} {f : c → α}
    {Q : α → Prop} (hc : c) (hQ : Q (f hc)) :
    ∃ a, (if h : c then some (f h) else none) = some a ∧ Q a :=
  ⟨f hc, by simp [hc], hQ⟩

theorem decodeProbWords_of_parsed_validated {bufPtr : BitVec 64} {pws : List (BitVec 64)}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb}
    (hpars : ParsedProbLayout bufPtr pws ps pb) (hval : ValidatedProb ps pb P) :
    ∃ (P' : UnifiedProb) (hn : P'.n = P.n) (hp : P'.p = P.p) (hng : P'.ng = P.ng),
      decodeProbWords pws = some P' ∧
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
  suffices h : ∃ P' : UnifiedProb, decodeProbWords pws = some P' ∧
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
  unfold decodeProbWords buildUnifiedProbFromValidated probYOk probNonnegVecOk probBoxOk
    probGrpOk probGPtrFn probGKindOpt probGWFn
  rcases hpars with ⟨h8, hmag, hver, hfl, hnE, hpE, hngE, hn1, hnM, hp1, hpM, hngP, hsz, htot,
    _, _, _, _, _, _, _, hxW, hyW, hlpW, hlnW, hrhoW, hloW, hhiW, hgPos, _⟩
  have hlen8 : ¬(pws.length < 8) := by omega
  have hszPos : bwenProbBytesSize ps.n.toNat ps.p.toNat ps.nGroups.toNat ≠ 0 := by
    rw [bwenProbBytesSize_eq_of_valid hn1 hnM hp1 hpM hngP]
    dsimp only [bwenWireHdrBytes]; split <;> omega
  have hnW : (pws.getD 2 0#64).toNat = ps.n.toNat := congrArg BitVec.toNat hnE.symm
  have hpW : (pws.getD 3 0#64).toNat = ps.p.toNat := congrArg BitVec.toNat hpE.symm
  have hngW : (pws.getD 4 0#64).toNat = ps.nGroups.toNat := congrArg BitVec.toNat hngE.symm
  have hhdr : pws.getD 0 0#64 = bwenWireMagic ∧ pws.getD 1 0#64 = bwenWireVersion ∧
      pws.getD 5 0#64 = 0#64 ∧
      1 ≤ (pws.getD 2 0#64).toNat ∧ (pws.getD 2 0#64).toNat ≤ bwenMaxDim ∧
      1 ≤ (pws.getD 3 0#64).toNat ∧ (pws.getD 3 0#64).toNat ≤ bwenMaxDim ∧
      (pws.getD 4 0#64).toNat ≤ (pws.getD 3 0#64).toNat ∧
      bwenProbBytesSize (pws.getD 2 0#64).toNat (pws.getD 3 0#64).toNat
        (pws.getD 4 0#64).toNat ≠ 0 ∧
      (pws.getD 7 0#64).toNat =
        bwenProbBytesSize (pws.getD 2 0#64).toNat (pws.getD 3 0#64).toNat
          (pws.getD 4 0#64).toNat ∧
      pws.length * 8 =
        bwenProbBytesSize (pws.getD 2 0#64).toNat (pws.getD 3 0#64).toNat
          (pws.getD 4 0#64).toNat := by
    rw [hnW, hpW, hngW]
    exact ⟨hmag, hver, hfl, hn1, hnM, hp1, hpM, hngP, hszPos, by omega, hsz.symm⟩
  simp only [eq_false hlen8, ↓reduceIte]
  simp only [eq_true hhdr, ↓reduceDIte]
  rcases hval with ⟨hPn, hPp, hPng, _, _, _, _, _, _, _, _,
    hxL, hyL, hlpL, hlnL, hrhoL, hloL, hhiL, hgL, hX, hY, hC, hGpos, hGzero⟩
  have hgetSlice : ∀ (off len k : Nat), k < len → off + len ≤ pws.length →
      ((pws.drop off).take len).getD k 0#64 = pws.getD (off + k) 0#64 := by
    intro off len k hk hfit
    rw [getD_eq_getElem _ _ _ (by simp; omega), List.getElem_take, List.getElem_drop,
      getElem_eq_getD pws 0#64 (by omega) rfl]
  have hlenEq : pws.length =
      if ps.nGroups.toNat = 0 then
        8 + ps.n.toNat * ps.p.toNat + ps.n.toNat + 5 * ps.p.toNat
      else
        8 + ps.n.toNat * ps.p.toNat + ps.n.toNat + 5 * ps.p.toNat +
          bwenAlign8 ((ps.nGroups.toNat + 1) * 4) / 8 +
          bwenAlign8 (ps.nGroups.toNat * 4) / 8 + ps.nGroups.toNat := by
    have hsz' := hsz
    rw [bwenProbBytesSize_eq_of_valid hn1 hnM hp1 hpM hngP] at hsz'
    dsimp only [bwenWireHdrBytes] at hsz'
    by_cases h0 : ps.nGroups.toNat = 0
    · have hngt : ¬(ps.nGroups.toNat > 0) := by omega
      simp only [hngt, ↓reduceIte] at hsz'
      simp only [h0, ↓reduceIte]; omega
    · have hgt : ps.nGroups.toNat > 0 := by omega
      simp only [hgt, ↓reduceIte] at hsz'
      simp only [h0, ↓reduceIte]
      have h1 := bwenAlign8_div8_mul8 ((ps.nGroups.toNat + 1) * 4)
      have h2 := bwenAlign8_div8_mul8 (ps.nGroups.toNat * 4)
      omega
  have hXeq : ∀ (i : Fin ps.n.toNat) (j : Fin ps.p.toNat),
      pws.getD (8 + j.val * ps.n.toNat + i.val) 0#64 =
        pb.xWs.getD (j.val * ps.n.toNat + i.val) 0#64 := fun i j => by
    have hlt : j.val * ps.n.toNat + i.val < ps.n.toNat * ps.p.toNat := by
      have : (j.val + 1) * ps.n.toNat ≤ ps.p.toNat * ps.n.toNat :=
        Nat.mul_le_mul_right _ (by omega)
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm ps.p.toNat] at this; omega
    rw [hxW, Nat.add_assoc,
      hgetSlice 8 (ps.n.toNat * ps.p.toNat) _ hlt (by split at hlenEq <;> omega)]
  have hYeq : ∀ i : Fin ps.n.toNat,
      pws.getD (8 + ps.n.toNat * ps.p.toNat + i.val) 0#64 = pb.yWs.getD i.val 0#64 := fun i => by
    rw [hyW, hgetSlice _ ps.n.toNat i.val i.isLt (by split at hlenEq <;> omega)]
  have hLpEq : ∀ j : Fin ps.p.toNat,
      pws.getD (8 + ps.n.toNat * ps.p.toNat + ps.n.toNat + j.val) 0#64 =
        pb.lpWs.getD j.val 0#64 := fun j => by
    rw [hlpW, hgetSlice _ ps.p.toNat j.val j.isLt (by split at hlenEq <;> omega)]
  have hLnEq : ∀ j : Fin ps.p.toNat,
      pws.getD (8 + ps.n.toNat * ps.p.toNat + ps.n.toNat + ps.p.toNat + j.val) 0#64 =
        pb.lnWs.getD j.val 0#64 := fun j => by
    rw [hlnW, hgetSlice _ ps.p.toNat j.val j.isLt (by split at hlenEq <;> omega)]
  have hRhoEq : ∀ j : Fin ps.p.toNat,
      pws.getD (8 + ps.n.toNat * ps.p.toNat + ps.n.toNat + ps.p.toNat + ps.p.toNat + j.val) 0#64 =
        pb.rhoWs.getD j.val 0#64 := fun j => by
    rw [hrhoW, hgetSlice _ ps.p.toNat j.val j.isLt (by split at hlenEq <;> omega)]
  have hLoEq : ∀ j : Fin ps.p.toNat,
      pws.getD (8 + ps.n.toNat * ps.p.toNat + ps.n.toNat + ps.p.toNat + ps.p.toNat +
        ps.p.toNat + j.val) 0#64 = pb.loWs.getD j.val 0#64 := fun j => by
    rw [hloW, hgetSlice _ ps.p.toNat j.val j.isLt (by split at hlenEq <;> omega)]
  have hHiEq : ∀ j : Fin ps.p.toNat,
      pws.getD (8 + ps.n.toNat * ps.p.toNat + ps.n.toNat + ps.p.toNat + ps.p.toNat +
        ps.p.toNat + ps.p.toNat + j.val) 0#64 = pb.hiWs.getD j.val 0#64 := fun j => by
    rw [hhiW, hgetSlice _ ps.p.toNat j.val j.isLt (by split at hlenEq <;> omega)]
  have hfinAll : ∀ {m : Nat} (f : Fin m → Bool),
      (∀ i, f i = true) → (List.finRange m).all f = true :=
    fun f hf => List.all_eq_true.mpr (fun i _ => hf i)
  have hGPtrEq : ∀ (hpos : ps.nGroups.toNat > 0) (k : Fin (ps.nGroups.toNat + 1)),
      getU32Word pws (8 + ps.n.toNat * ps.p.toNat + ps.n.toNat + ps.p.toNat + ps.p.toNat +
        ps.p.toNat + ps.p.toNat + ps.p.toNat) k.val =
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
      getU32Word pws (8 + ps.n.toNat * ps.p.toNat + ps.n.toNat + ps.p.toNat + ps.p.toNat +
        ps.p.toNat + ps.p.toNat + ps.p.toNat + bwenAlign8 ((ps.nGroups.toNat + 1) * 4) / 8) g.val =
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
      pws.getD (8 + ps.n.toNat * ps.p.toNat + ps.n.toNat + ps.p.toNat + ps.p.toNat +
        ps.p.toNat + ps.p.toNat + ps.p.toNat + bwenAlign8 ((ps.nGroups.toNat + 1) * 4) / 8 +
        bwenAlign8 (ps.nGroups.toNat * 4) / 8 + g.val) 0#64 = pb.gWws.getD g.val 0#64 := by
    intro hpos g
    have hne0 : ps.nGroups.toNat ≠ 0 := by omega
    simp only [hne0, ↓reduceIte] at hlenEq
    rw [(hgPos hpos).2.2.2.2.2, hgetSlice _ ps.nGroups.toNat g.val g.isLt (by omega)]
  refine exists_of_dite_some ?_ ?_
  · refine ⟨hfinAll _ fun i => hfinAll _ fun j => ?_,
            hfinAll _ fun i => ?_,
            hfinAll _ fun j => ?_,
            hfinAll _ fun j => ?_,
            hfinAll _ fun j => ?_,
            hfinAll _ fun j => ?_, ?_⟩
    · have hi : i.val < ps.n.toNat := by omega
      have hj : j.val < ps.p.toNat := by omega
      have hidx : 8 + j.val * (pws.getD 2 0#64).toNat + i.val = 8 + j.val * ps.n.toNat + i.val :=
        congrArg (fun x => 8 + j.val * x + i.val) hnW
      rw [hidx, hXeq ⟨i.val, hi⟩ ⟨j.val, hj⟩,
        congrArg (fun x => j.val * x + i.val) hPn]
      exact (hX ⟨i.val, by omega⟩ ⟨j.val, by omega⟩).1
    · have hi : i.val < ps.n.toNat := by omega
      have hidx : 8 + (pws.getD 2 0#64).toNat * (pws.getD 3 0#64).toNat + i.val =
          8 + ps.n.toNat * ps.p.toNat + i.val :=
        congrArg (· + i.val) (congrArg (8 + ·) (congrArg₂ (· * ·) hnW hpW))
      rw [hidx, hYeq ⟨i.val, hi⟩]; exact (hY ⟨i.val, by omega⟩).1
    · have hj : j.val < ps.p.toNat := by omega
      have hidx : 8 + (pws.getD 2 0#64).toNat * (pws.getD 3 0#64).toNat +
          (pws.getD 2 0#64).toNat + j.val =
          8 + ps.n.toNat * ps.p.toNat + ps.n.toNat + j.val :=
        congrArg (· + j.val) (congrArg₂ (fun a b => 8 + a * b + a) hnW hpW)
      rw [hidx, hLpEq ⟨j.val, hj⟩]
      have hCj := hC ⟨j.val, by omega⟩
      exact Bool.and_eq_true_iff.mpr
        ⟨hCj.1, decide_eq_true (hCj.2.1 ▸ P.hlamPos ⟨j.val, by omega⟩)⟩
    · have hj : j.val < ps.p.toNat := by omega
      have hidx : 8 + (pws.getD 2 0#64).toNat * (pws.getD 3 0#64).toNat +
          (pws.getD 2 0#64).toNat + (pws.getD 3 0#64).toNat + j.val =
          8 + ps.n.toNat * ps.p.toNat + ps.n.toNat + ps.p.toNat + j.val :=
        congrArg (· + j.val) (congrArg₂ (fun a b => 8 + a * b + a + b) hnW hpW)
      rw [hidx, hLnEq ⟨j.val, hj⟩]
      have hCj := hC ⟨j.val, by omega⟩
      exact Bool.and_eq_true_iff.mpr
        ⟨hCj.2.2.1, decide_eq_true (hCj.2.2.2.1 ▸ P.hlamNeg ⟨j.val, by omega⟩)⟩
    · have hj : j.val < ps.p.toNat := by omega
      have hidx : 8 + (pws.getD 2 0#64).toNat * (pws.getD 3 0#64).toNat +
          (pws.getD 2 0#64).toNat + (pws.getD 3 0#64).toNat + (pws.getD 3 0#64).toNat + j.val =
          8 + ps.n.toNat * ps.p.toNat + ps.n.toNat + ps.p.toNat + ps.p.toNat + j.val :=
        congrArg (· + j.val) (congrArg₂ (fun a b => 8 + a * b + a + b + b) hnW hpW)
      rw [hidx, hRhoEq ⟨j.val, hj⟩]
      have hCj := hC ⟨j.val, by omega⟩
      exact Bool.and_eq_true_iff.mpr
        ⟨hCj.2.2.2.2.1, decide_eq_true (hCj.2.2.2.2.2.1 ▸ P.hrho ⟨j.val, by omega⟩)⟩
    · have hj : j.val < ps.p.toNat := by omega
      have hidxLo : 8 + (pws.getD 2 0#64).toNat * (pws.getD 3 0#64).toNat +
          (pws.getD 2 0#64).toNat + (pws.getD 3 0#64).toNat + (pws.getD 3 0#64).toNat +
          (pws.getD 3 0#64).toNat + j.val =
          8 + ps.n.toNat * ps.p.toNat + ps.n.toNat + ps.p.toNat + ps.p.toNat +
          ps.p.toNat + j.val :=
        congrArg (· + j.val) (congrArg₂ (fun a b => 8 + a * b + a + b + b + b) hnW hpW)
      have hidxHi : 8 + (pws.getD 2 0#64).toNat * (pws.getD 3 0#64).toNat +
          (pws.getD 2 0#64).toNat + (pws.getD 3 0#64).toNat + (pws.getD 3 0#64).toNat +
          (pws.getD 3 0#64).toNat + (pws.getD 3 0#64).toNat + j.val =
          8 + ps.n.toNat * ps.p.toNat + ps.n.toNat + ps.p.toNat + ps.p.toNat +
          ps.p.toNat + ps.p.toNat + j.val :=
        congrArg (· + j.val) (congrArg₂ (fun a b => 8 + a * b + a + b + b + b + b) hnW hpW)
      rw [hidxLo, hidxHi, hLoEq ⟨j.val, hj⟩, hHiEq ⟨j.val, hj⟩]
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
        refine Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨?_, ?_⟩, hfinAll _ fun g => ?_⟩
        · rw [decide_eq_true_eq, hnW, hpW, hGPtrEq (by omega) ⟨0, by omega⟩]; exact P.hgPtr0
        · rw [decide_eq_true_eq, hnW, hpW, hngW,
            hGPtrEq (by omega) ⟨ps.nGroups.toNat, Nat.lt_succ_self _⟩]
          have hlast := P.hgPtrLast
          have hEqFin : (⟨ps.nGroups.toNat, by
              simp only [hPne, Bool.false_eq_true, ↓reduceIte]; omega⟩ :
              Fin ((if P.ng == 0 then 1 else P.ng) + 1)) =
              ⟨if P.ng == 0 then 1 else P.ng, Nat.lt_succ_self _⟩ := by
            apply Fin.ext; simp only [hPne, Bool.false_eq_true, ↓reduceIte]; omega
          rw [hEqFin, hlast, hPp]
        · have hglt : g.val < ps.nGroups.toNat := by
            have := g.isLt; simp only [hng0b, Bool.false_eq_true, ↓reduceIte] at this; omega
          refine Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨?_, ?_⟩, ?_⟩
          · rw [decide_eq_true_eq]
            have h1 := hGPtrEq (by omega) ⟨g.val, by omega⟩
            have h2 := hGPtrEq (by omega) ⟨g.val + 1, by omega⟩
            have hoff : 8 + (pws.getD 2 0#64).toNat * (pws.getD 3 0#64).toNat +
                (pws.getD 2 0#64).toNat + (pws.getD 3 0#64).toNat + (pws.getD 3 0#64).toNat +
                (pws.getD 3 0#64).toNat + (pws.getD 3 0#64).toNat + (pws.getD 3 0#64).toNat =
                8 + ps.n.toNat * ps.p.toNat + ps.n.toNat + ps.p.toNat + ps.p.toNat +
                ps.p.toNat + ps.p.toNat + ps.p.toNat := by rw [hnW, hpW]
            change getU32Word pws _ g.val < getU32Word pws _ (g.val + 1)
            rw [hoff, h1, h2]
            exact P.hgPtrMono ⟨g.val, by simp only [hPne, Bool.false_eq_true, ↓reduceIte]; omega⟩
          · have hoff : 8 + (pws.getD 2 0#64).toNat * (pws.getD 3 0#64).toNat +
                (pws.getD 2 0#64).toNat + (pws.getD 3 0#64).toNat + (pws.getD 3 0#64).toNat +
                (pws.getD 3 0#64).toNat + (pws.getD 3 0#64).toNat + (pws.getD 3 0#64).toNat +
                bwenAlign8 (((pws.getD 4 0#64).toNat + 1) * 4) / 8 =
                8 + ps.n.toNat * ps.p.toNat + ps.n.toNat + ps.p.toNat + ps.p.toNat +
                ps.p.toNat + ps.p.toNat + ps.p.toNat +
                bwenAlign8 ((ps.nGroups.toNat + 1) * 4) / 8 := by rw [hnW, hpW, hngW]
            rw [hoff, hGKindEq (by omega) ⟨g.val, hglt⟩]
            have hgk := (hGpos (by omega)).2
              ⟨g.val, by
                unfold UnifiedProb.effNg; simp only [hPne, Bool.false_eq_true, ↓reduceIte]; omega⟩
            rw [hgk.1]; rfl
          · have hoff : 8 + (pws.getD 2 0#64).toNat * (pws.getD 3 0#64).toNat +
                (pws.getD 2 0#64).toNat + (pws.getD 3 0#64).toNat + (pws.getD 3 0#64).toNat +
                (pws.getD 3 0#64).toNat + (pws.getD 3 0#64).toNat + (pws.getD 3 0#64).toNat +
                bwenAlign8 (((pws.getD 4 0#64).toNat + 1) * 4) / 8 +
                bwenAlign8 ((pws.getD 4 0#64).toNat * 4) / 8 + g.val =
                8 + ps.n.toNat * ps.p.toNat + ps.n.toNat + ps.p.toNat + ps.p.toNat +
                ps.p.toNat + ps.p.toNat + ps.p.toNat +
                bwenAlign8 ((ps.nGroups.toNat + 1) * 4) / 8 +
                bwenAlign8 (ps.nGroups.toNat * 4) / 8 + g.val :=
              congrArg (· + g.val) (by rw [hnW, hpW, hngW])
            rw [hoff, hGWEq (by omega) ⟨g.val, hglt⟩]
            have hgk := (hGpos (by omega)).2
              ⟨g.val, by
                unfold UnifiedProb.effNg; simp only [hPne, Bool.false_eq_true, ↓reduceIte]; omega⟩
            exact Bool.and_eq_true_iff.mpr
              ⟨hgk.2.1, decide_eq_true (hgk.2.2 ▸ P.hgWeight
                ⟨g.val, by simp only [hPne, Bool.false_eq_true, ↓reduceIte]; omega⟩)⟩
  · dsimp only
    refine ⟨hnW.trans hPn, hpW.trans hPp, hngW.trans hPng, ?_, ?_, ?_, ?_, ?_⟩
    · intro i j
      have hi : i.val < ps.n.toNat := by omega
      have hj : j.val < ps.p.toNat := by omega
      have hidx : 8 + j.val * (pws.getD 2 0#64).toNat + i.val = 8 + j.val * ps.n.toNat + i.val :=
        congrArg (fun x => 8 + j.val * x + i.val) hnW
      rw [hidx, hXeq ⟨i.val, hi⟩ ⟨j.val, hj⟩, congrArg (fun x => j.val * x + i.val) hPn]
      exact (hX ⟨i.val, by omega⟩ ⟨j.val, by omega⟩).2
    · intro i
      have hi : i.val < ps.n.toNat := by omega
      have hidx : 8 + (pws.getD 2 0#64).toNat * (pws.getD 3 0#64).toNat + i.val =
          8 + ps.n.toNat * ps.p.toNat + i.val :=
        congrArg (· + i.val) (congrArg (8 + ·) (congrArg₂ (· * ·) hnW hpW))
      rw [hidx, hYeq ⟨i.val, hi⟩]; exact (hY ⟨i.val, by omega⟩).2
    · intro j
      have hj : j.val < ps.p.toNat := by omega
      have h1 : 8 + (pws.getD 2 0#64).toNat * (pws.getD 3 0#64).toNat +
          (pws.getD 2 0#64).toNat + j.val =
          8 + ps.n.toNat * ps.p.toNat + ps.n.toNat + j.val :=
        congrArg (· + j.val) (congrArg₂ (fun a b => 8 + a * b + a) hnW hpW)
      have h2 : 8 + (pws.getD 2 0#64).toNat * (pws.getD 3 0#64).toNat +
          (pws.getD 2 0#64).toNat + (pws.getD 3 0#64).toNat + j.val =
          8 + ps.n.toNat * ps.p.toNat + ps.n.toNat + ps.p.toNat + j.val :=
        congrArg (· + j.val) (congrArg₂ (fun a b => 8 + a * b + a + b) hnW hpW)
      have h3 : 8 + (pws.getD 2 0#64).toNat * (pws.getD 3 0#64).toNat +
          (pws.getD 2 0#64).toNat + (pws.getD 3 0#64).toNat + (pws.getD 3 0#64).toNat + j.val =
          8 + ps.n.toNat * ps.p.toNat + ps.n.toNat + ps.p.toNat + ps.p.toNat + j.val :=
        congrArg (· + j.val) (congrArg₂ (fun a b => 8 + a * b + a + b + b) hnW hpW)
      have h4 : 8 + (pws.getD 2 0#64).toNat * (pws.getD 3 0#64).toNat +
          (pws.getD 2 0#64).toNat + (pws.getD 3 0#64).toNat + (pws.getD 3 0#64).toNat +
          (pws.getD 3 0#64).toNat + j.val =
          8 + ps.n.toNat * ps.p.toNat + ps.n.toNat + ps.p.toNat + ps.p.toNat +
          ps.p.toNat + j.val :=
        congrArg (· + j.val) (congrArg₂ (fun a b => 8 + a * b + a + b + b + b) hnW hpW)
      have h5 : 8 + (pws.getD 2 0#64).toNat * (pws.getD 3 0#64).toNat +
          (pws.getD 2 0#64).toNat + (pws.getD 3 0#64).toNat + (pws.getD 3 0#64).toNat +
          (pws.getD 3 0#64).toNat + (pws.getD 3 0#64).toNat + j.val =
          8 + ps.n.toNat * ps.p.toNat + ps.n.toNat + ps.p.toNat + ps.p.toNat +
          ps.p.toNat + ps.p.toNat + j.val :=
        congrArg (· + j.val) (congrArg₂ (fun a b => 8 + a * b + a + b + b + b + b) hnW hpW)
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
        · simp only [hk0, beq_self_eq_true, ↓reduceIte]
          exact hgz.1.symm
        · have hk0b : (k.val == 0) = false := beq_false_of_ne hk0
          simp only [hk0b, Bool.false_eq_true, ↓reduceIte, hpW]
          have hke : (⟨k.val, Nat.lt_of_lt_of_eq k.isLt heff1⟩ : Fin (P.effNg + 1)) =
              ⟨P.effNg, Nat.lt_succ_self _⟩ := by
            apply Fin.ext
            have hklt := k.isLt
            simp only [h0b, ↓reduceIte] at hklt
            unfold UnifiedProb.effNg; simp only [hP0, beq_self_eq_true, ↓reduceIte]; omega
          rw [hke, hgz.2.1, hPp]
      · have hng0b : ((pws.getD 4 0#64).toNat == 0) = false := beq_false_of_ne (by omega)
        simp only [hng0b, Bool.false_eq_true, ↓reduceIte]
        have hklt : k.val < ps.nGroups.toNat + 1 := by
          have hk' := k.isLt; simp only [hng0b, Bool.false_eq_true, ↓reduceIte] at hk'; omega
        have hoff : 8 + (pws.getD 2 0#64).toNat * (pws.getD 3 0#64).toNat +
            (pws.getD 2 0#64).toNat + (pws.getD 3 0#64).toNat + (pws.getD 3 0#64).toNat +
            (pws.getD 3 0#64).toNat + (pws.getD 3 0#64).toNat + (pws.getD 3 0#64).toNat =
            8 + ps.n.toNat * ps.p.toNat + ps.n.toNat + ps.p.toNat + ps.p.toNat +
            ps.p.toNat + ps.p.toNat + ps.p.toNat := by rw [hnW, hpW]
        exact (congrArg (fun off => getU32Word pws off k.val) hoff).trans
          ((hGPtrEq (by omega) ⟨k.val, hklt⟩).trans (congrArg P.gPtr (Fin.ext rfl)))
    · have heff : (if (pws.getD 4 0#64).toNat == 0 then 1 else (pws.getD 4 0#64).toNat) =
          P.effNg := by unfold UnifiedProb.effNg; rw [hngW, hPng]
      intro g
      by_cases hng0 : ps.nGroups.toNat = 0
      · have hP0 : P.ng = 0 := by omega
        have h0b : ((pws.getD 4 0#64).toNat == 0) = true := beq_iff_eq.mpr (hngW.trans hng0)
        have hgz := (hGzero hP0).2.2 ⟨g.val, Nat.lt_of_lt_of_eq g.isLt heff⟩
        simp only [h0b, ↓reduceIte, hgz.1, hgz.2, and_self, Option.getD_some]
      · have hng0b : ((pws.getD 4 0#64).toNat == 0) = false := beq_false_of_ne (by omega)
        simp only [hng0b, Bool.false_eq_true, ↓reduceIte]
        have hglt : g.val < ps.nGroups.toNat := by
          have hg' := g.isLt; simp only [hng0b, Bool.false_eq_true, ↓reduceIte] at hg'; omega
        have hPne : (P.ng == 0) = false := beq_false_of_ne (by omega)
        have hgk := (hGpos (by omega)).2
          ⟨g.val, by
            unfold UnifiedProb.effNg; simp only [hPne, Bool.false_eq_true, ↓reduceIte]; omega⟩
        have hoffK : 8 + (pws.getD 2 0#64).toNat * (pws.getD 3 0#64).toNat +
            (pws.getD 2 0#64).toNat + (pws.getD 3 0#64).toNat + (pws.getD 3 0#64).toNat +
            (pws.getD 3 0#64).toNat + (pws.getD 3 0#64).toNat + (pws.getD 3 0#64).toNat +
            bwenAlign8 (((pws.getD 4 0#64).toNat + 1) * 4) / 8 =
            8 + ps.n.toNat * ps.p.toNat + ps.n.toNat + ps.p.toNat + ps.p.toNat +
            ps.p.toNat + ps.p.toNat + ps.p.toNat +
            bwenAlign8 ((ps.nGroups.toNat + 1) * 4) / 8 := by rw [hnW, hpW, hngW]
        have hoffW : 8 + (pws.getD 2 0#64).toNat * (pws.getD 3 0#64).toNat +
            (pws.getD 2 0#64).toNat + (pws.getD 3 0#64).toNat + (pws.getD 3 0#64).toNat +
            (pws.getD 3 0#64).toNat + (pws.getD 3 0#64).toNat + (pws.getD 3 0#64).toNat +
            bwenAlign8 (((pws.getD 4 0#64).toNat + 1) * 4) / 8 +
            bwenAlign8 ((pws.getD 4 0#64).toNat * 4) / 8 + g.val =
            8 + ps.n.toNat * ps.p.toNat + ps.n.toNat + ps.p.toNat + ps.p.toNat +
            ps.p.toNat + ps.p.toNat + ps.p.toNat +
            bwenAlign8 ((ps.nGroups.toNat + 1) * 4) / 8 +
            bwenAlign8 (ps.nGroups.toNat * 4) / 8 + g.val :=
          congrArg (· + g.val) (by rw [hnW, hpW, hngW])
        refine ⟨?_, ?_⟩
        · have hkEq := (congrArg (fun off => getU32Word pws off g.val) hoffK).trans
            (hGKindEq (by omega) ⟨g.val, hglt⟩)
          exact (congrArg (fun x => (decodeBlockKind x).getD .bwen) hkEq).trans
            (by rw [hgk.1]; exact congrArg P.gKind (Fin.ext rfl))
        · have hwEq := (congrArg (fun idx => pws.getD idx 0#64) hoffW).trans
            (hGWEq (by omega) ⟨g.val, hglt⟩)
          exact (congrArg f64ValRat hwEq).trans
            (hgk.2.2.trans (congrArg P.gWeight (Fin.ext rfl)))

/-- Transfer a `UnifiedCertWitness` across structurally identical `UnifiedProb` records. -/
theorem unifiedCertWitness_congr {P P' : UnifiedProb} {betaWs : List (BitVec 64)}
    {tol Dlo Phi ghi : BitVec 64}
    (hn : P'.n = P.n) (hp : P'.p = P.p) (hng : P'.ng = P.ng)
    (hX : ∀ i j, P'.X i j = P.X ⟨i.val, by omega⟩ ⟨j.val, by omega⟩)
    (hY : ∀ i, P'.y i = P.y ⟨i.val, by omega⟩)
    (hC : ∀ j, P'.lamPos j = P.lamPos ⟨j.val, by omega⟩ ∧
               P'.lamNeg j = P.lamNeg ⟨j.val, by omega⟩ ∧
               P'.rho j = P.rho ⟨j.val, by omega⟩ ∧
               P'.lo j = P.lo ⟨j.val, by omega⟩ ∧
               P'.hi j = P.hi ⟨j.val, by omega⟩)
    (hGp : ∀ k, P'.gPtr k = P.gPtr ⟨k.val, Nat.lt_of_lt_of_eq k.isLt (by rw [hng])⟩)
    (hGk : ∀ g, P'.gKind g = P.gKind ⟨g.val, Nat.lt_of_lt_of_eq g.isLt (by rw [hng])⟩ ∧
                P'.gWeight g = P.gWeight ⟨g.val, Nat.lt_of_lt_of_eq g.isLt (by rw [hng])⟩)
    (hw : UnifiedCertWitness P betaWs tol Dlo Phi ghi) :
    UnifiedCertWitness P' betaWs tol Dlo Phi ghi := by
  have hPeq : P' = P := by
    cases P; cases P'
    dsimp only at hn hp hng hX hY hC hGp hGk
    subst hn; subst hp; subst hng
    have hX' : _ = _ := funext fun i => funext fun j => by simpa using hX i j
    have hY' : _ = _ := funext fun i => by simpa using hY i
    have hLp : _ = _ := funext fun j => by simpa using (hC j).1
    have hLn : _ = _ := funext fun j => by simpa using (hC j).2.1
    have hRh : _ = _ := funext fun j => by simpa using (hC j).2.2.1
    have hLo : _ = _ := funext fun j => by simpa using (hC j).2.2.2.1
    have hHi : _ = _ := funext fun j => by simpa using (hC j).2.2.2.2
    have hGp' : _ = _ := funext fun k => by simpa using hGp k
    have hGk' : _ = _ := funext fun g => by simpa using (hGk g).1
    have hGw' : _ = _ := funext fun g => by simpa using (hGk g).2
    subst hX'; subst hY'; subst hLp; subst hLn; subst hRh; subst hLo; subst hHi
    subst hGp'; subst hGk'; subst hGw'
    rfl
  exact hPeq ▸ hw

/-- Precomputed per-group Cauchy–Schwarz context for zero-`abs_s` norm-bounded dot products. -/
structure NormDotCtx (n : Nat) (θ : RVec n)
    (inv1mcHi ctHi etaN : BitVec 64) : Type where
  nuHi : BitVec 64
  denomLo : BitVec 64
  coeffHi : BitVec 64
  oneMcLo : BitVec 64
  tauHi : BitVec 64
  hnu : (n : Rat) * u64 ≤ f64ValRat nuHi
  hden : f64ValRat denomLo ≤ 1 - f64ValRat nuHi
  hdenPos : 0 < f64ValRat denomLo
  hcoeff : f64ValRat nuHi / f64ValRat denomLo ≤ f64ValRat coeffHi
  hetaN : ((n : Rat) * eta64) / f64ValRat denomLo ≤ f64ValRat etaN
  honeMc : f64ValRat oneMcLo ≤ 1 - f64ValRat coeffHi
  honeMcPos : 0 < f64ValRat oneMcLo
  hinv1mc : 1 / f64ValRat oneMcLo ≤ f64ValRat inv1mcHi
  hinv1mcNN : 0 ≤ f64ValRat inv1mcHi
  htauNN : 0 ≤ f64ValRat tauHi
  htauSq : normSq θ ≤ ratSq (f64ValRat tauHi)
  hct : f64ValRat coeffHi * f64ValRat tauHi ≤ f64ValRat ctHi
  hctNN : 0 ≤ f64ValRat ctHi

theorem norm_dot_enclosure_of_ctx {n : Nat} {a θ : RVec n}
    {s a2 inv1mcHi ctHi etaN errHi vLo vHi : BitVec 64}
    (hctx : NormDotCtx n θ inv1mcHi ctHi etaN)
    (hS : ∃ d c_eta, d ≤ n ∧ c_eta ≤ (n : Rat) * ratPow (1 + u64) d ∧
      (f64ValRat s - dot a θ).abs ≤
        (ratPow (1 + u64) d - 1) * finSum (fun i => (a i * θ i).abs) + c_eta * eta64)
    (hX : ∃ d c_eta, d ≤ n ∧ c_eta ≤ (n : Rat) * ratPow (1 + u64) d ∧
      (f64ValRat a2 - normSq a).abs ≤
        (ratPow (1 + u64) d - 1) * normSq a + c_eta * eta64)
    (hErr : ∃ ca : BitVec 64, f64IsFinite ca = true ∧ 0 ≤ f64ValRat ca ∧
      f64ValRat inv1mcHi * (f64ValRat a2 + f64ValRat etaN) ≤ ratSq (f64ValRat ca) ∧
      f64ValRat ctHi * f64ValRat ca + f64ValRat etaN ≤ f64ValRat errHi)
    (hlo : f64ValRat vLo ≤ f64ValRat s - f64ValRat errHi)
    (hhi : f64ValRat s + f64ValRat errHi ≤ f64ValRat vHi) :
    f64ValRat vLo ≤ dot a θ ∧ dot a θ ≤ f64ValRat vHi := by
  obtain ⟨hnu_lt1, hcf, heta_bd⟩ :=
    norm_coeff_hi_bound hctx.hnu hctx.hden hctx.hdenPos hctx.hcoeff
  obtain ⟨dS, cS, hdS, hcS, hbdS⟩ := hS
  obtain ⟨dX, cX, hdX, hcX, hbdX⟩ := hX
  obtain ⟨ca, _, hca0, hcaSq0, herr0⟩ := hErr
  have hu0 : 0 ≤ u64 := Rat.le_of_lt u64_pos
  have heta0 : 0 ≤ eta64 := Rat.le_of_lt eta64_pos
  have hden_pos : 0 < 1 - (n : Rat) * u64 := by grind
  have hpowX : ratPow (1 + u64) dX ≤ ratPow (1 + u64) n :=
    ratPow_mono_of_ge_one (by grind) hdX
  have hgam := one_add_pow_sub_one_le_gamma hu0 n hnu_lt1
  unfold highamGamma at hgam
  have hpow_n : ratPow (1 + u64) n ≤ 1 / (1 - (n : Rat) * u64) := by
    have heq : ((n : Rat) * u64) / (1 - (n : Rat) * u64) + 1 = 1 / (1 - (n : Rat) * u64) := by
      have hne : 1 - (n : Rat) * u64 ≠ 0 := by grind
      grind
    grind
  have hcx_le : cX * eta64 ≤ f64ValRat etaN := by
    have h1 := Rat.mul_le_mul_of_nonneg_left (Rat.le_trans hpowX hpow_n)
      (Rat.natCast_nonneg (a := n))
    have h2 := Rat.mul_le_mul_of_nonneg_right (Rat.le_trans hcX h1) heta0
    have heq : (n : Rat) * (1 / (1 - (n : Rat) * u64)) * eta64 =
        ((n : Rat) * eta64) / (1 - (n : Rat) * u64) := by grind
    have h3 := hctx.hetaN
    grind
  have hna_nn : 0 ≤ normSq a := normSq_nonneg a
  have hmul_na := Rat.mul_le_mul_of_nonneg_right
    (show ratPow (1 + u64) dX - 1 ≤ f64ValRat hctx.coeffHi by grind) hna_nn
  rw [rat_abs_le_iff] at hbdX
  have h1mc_na : f64ValRat hctx.oneMcLo * normSq a ≤ f64ValRat a2 + f64ValRat etaN := by
    have h1 := Rat.mul_le_mul_of_nonneg_right hctx.honeMc hna_nn
    grind
  have hna_le_ca : normSq a ≤ ratSq (f64ValRat ca) := by
    have h1 := Rat.mul_le_mul_of_nonneg_left h1mc_na
      (rat_div_nonneg (a := (1 : Rat)) (by decide) hctx.honeMcPos)
    have h2 : (1 / f64ValRat hctx.oneMcLo) * (f64ValRat hctx.oneMcLo * normSq a) = normSq a := by
      have hpos := hctx.honeMcPos
      have hne : f64ValRat hctx.oneMcLo ≠ 0 := by grind
      grind
    have hsum_nn : 0 ≤ f64ValRat a2 + f64ValRat etaN := by
      have := Rat.mul_nonneg (Rat.le_of_lt hctx.honeMcPos) hna_nn; grind
    have h3 := Rat.mul_le_mul_of_nonneg_right hctx.hinv1mc hsum_nn
    grind
  have herr_le : f64ValRat hctx.coeffHi * (f64ValRat ca * f64ValRat hctx.tauHi) + f64ValRat etaN ≤
      f64ValRat errHi := by
    have h1 := Rat.mul_le_mul_of_nonneg_right hctx.hct hca0
    grind
  exact iv_dot_norm_fma_enclosure hdS hca0 hctx.htauNN hna_le_ca hctx.htauSq hcS hbdS
    hctx.hnu hctx.hden hctx.hdenPos hctx.hcoeff hctx.hetaN herr_le hlo hhi

theorem finSum_abs_col_eq {n n' : Nat} (hn : n' = n)
    {colWs thetaWs : List (BitVec 64)} {xCol : RVec n}
    (hx : ∀ i : Fin n', f64ValRat (colWs.getD i.val 0#64) = xCol ⟨i.val, by omega⟩) :
    finSum (fun i : Fin n' =>
        (f64ValRat (colWs.getD i.val 0#64) * f64ValRat (thetaWs.getD i.val 0#64)).abs) =
      finSum (fun i : Fin n => (xCol i * f64ValRat (thetaWs.getD i.val 0#64)).abs) := by
  subst hn; exact finSum_congr fun i => by rw [hx i]

theorem normSq_col_eq {n n' : Nat} (hn : n' = n)
    {colWs : List (BitVec 64)} {xCol : RVec n}
    (hx : ∀ i : Fin n', f64ValRat (colWs.getD i.val 0#64) = xCol ⟨i.val, by omega⟩) :
    normSq (fun i : Fin n' => f64ValRat (colWs.getD i.val 0#64)) = normSq xCol := by
  subst hn; unfold normSq; exact finSum_congr fun i => by dsimp only; rw [hx i]

/-! ## 5. Protected Spatial Shield, CertOut Tmp Split, Column Slice & Group Accessors -/

/-- Protected opaque spatial wrapper registered with `FC.registerProtectedSpatialHead` in
`Proofs.Tactics` so `framecalc` keeps untouched heap regions collapsed to a single atom. -/
@[expose] def Shield (P : Mem 64 → Prop) : Mem 64 → Prop := P

theorem shield_intro {P : Mem 64 → Prop} {m : Mem 64} (h : P m) : Shield P m := h
theorem shield_elim {P : Mem 64 → Prop} {m : Mem 64} (h : Shield P m) : P m := h

/-- Canonical `BwenCertOutMem` split isolating `tmp_lo` (+32) and `tmp_hi` (+40) while shielding
the remaining 7 words. -/
theorem bwenCertOutMem_split_tmp (outPtr : BitVec 64) (s : BwenCertOutStruct) :
    BwenCertOutMem outPtr s =
      (cell64 (outPtr + 32#64) s.tmp_lo ⋆ cell64 (outPtr + 40#64) s.tmp_hi ⋆
        Shield (array64 outPtr [s.D_lo, s.P_hi, s.gap_hi, s.rad_hi] ⋆
                array64 (outPtr + 48#64) [s.certified, s.screenedCount, s.errCode])) := by
  unfold BwenCertOutMem BwenCertOutStruct.toWords Shield
  have h1 := array64_split_at outPtr
    [s.D_lo, s.P_hi, s.gap_hi, s.rad_hi, s.tmp_lo, s.tmp_hi,
     s.certified, s.screenedCount, s.errCode] 4 (by simp)
  have h2 := array64_split_add outPtr
    [s.tmp_lo, s.tmp_hi, s.certified, s.screenedCount, s.errCode] 4 2 (by simp)
  rw [h1]
  change (array64 outPtr [s.D_lo, s.P_hi, s.gap_hi, s.rad_hi] ⋆
    array64 (outPtr + BitVec.ofNat 64 (8 * 4))
      [s.tmp_lo, s.tmp_hi, s.certified, s.screenedCount, s.errCode]) = _
  rw [h2]
  change (array64 outPtr [s.D_lo, s.P_hi, s.gap_hi, s.rad_hi] ⋆
    (array64 (outPtr + 32#64) [s.tmp_lo, s.tmp_hi] ⋆
     array64 (outPtr + 48#64) [s.certified, s.screenedCount, s.errCode])) = _
  have hpair : array64 (outPtr + 32#64) [s.tmp_lo, s.tmp_hi] =
      (cell64 (outPtr + 32#64) s.tmp_lo ⋆ cell64 (outPtr + 40#64) s.tmp_hi) := by
    simp only [array64, sep_emp, BitVec.add_assoc]; rfl
  rw [hpair]; ac_rfl

theorem bwenCertOutMem_join_tmp (outPtr : BitVec 64) (s : BwenCertOutStruct)
    (lo' hi' : BitVec 64) :
    (cell64 (outPtr + 32#64) lo' ⋆ cell64 (outPtr + 40#64) hi' ⋆
      Shield (array64 outPtr [s.D_lo, s.P_hi, s.gap_hi, s.rad_hi] ⋆
              array64 (outPtr + 48#64) [s.certified, s.screenedCount, s.errCode])) =
      BwenCertOutMem outPtr { s with tmp_lo := lo', tmp_hi := hi' } :=
  (bwenCertOutMem_split_tmp outPtr { s with tmp_lo := lo', tmp_hi := hi' }).symm

theorem col_addr_eq {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb}
    {j : BitVec 64} (hVal : ValidatedProb ps pb P) (hj : j.toNat < P.p) :
    ps.pX + j * ps.n * 8#64 = ps.pX + BitVec.ofNat 64 (8 * (j.toNat * P.n)) := by
  have hPn : ps.n.toNat = P.n := hVal.1
  have hnM : P.n ≤ bwenMaxDim := P.hn.2
  have hpM : P.p ≤ bwenMaxDim := P.hp.2
  unfold bwenMaxDim at hnM hpM
  congr 1; apply BitVec.eq_of_toNat_eq
  have hjnLt : j.toNat * P.n < 2 ^ 41 := by
    have := Nat.mul_le_mul (show j.toNat ≤ 1048576 by omega) hnM; omega
  rw [BitVec.toNat_mul, BitVec.toNat_mul, hPn, show (8#64 : BitVec 64).toNat = 8 from rfl,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega), Nat.mul_comm 8]

theorem col_fit {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb}
    {j : BitVec 64} (hVal : ValidatedProb ps pb P) (hj : j.toNat < P.p) :
    j.toNat * P.n + P.n ≤ pb.xWs.length := by
  have hxL : pb.xWs.length = P.n * P.p := hVal.2.2.2.2.2.2.2.2.2.2.2.1
  have h1 : (j.toNat + 1) * P.n ≤ P.p * P.n := Nat.mul_le_mul_right P.n (by omega)
  rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm P.p] at h1; omega

theorem probMem_col_slice {probPtr j : BitVec 64} {ps : BwenProbStruct}
    {pb : ProbBufs} {P : UnifiedProb} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (ProbMem probPtr ps pb ⋆ R) m)
    (hVal : ValidatedProb ps pb P) (hj : j.toNat < P.p) :
    ∃ Ra, (array64 (ps.pX + j * ps.n * 8#64) ((pb.xWs.drop (j.toNat * P.n)).take P.n) ⋆ Ra) m := by
  rw [col_addr_eq hVal hj]
  unfold ProbMem at hm
  rw [array64_slice_out ps.pX pb.xWs (j.toNat * P.n) P.n (col_fit hVal hj)] at hm
  refine ⟨BwenProbMem probPtr ps ⋆
    array64 ps.pX (pb.xWs.take (j.toNat * P.n)) ⋆
    array64 (ps.pX + BitVec.ofNat 64 (8 * (j.toNat * P.n + P.n)))
      (pb.xWs.drop (j.toNat * P.n + P.n)) ⋆
    array64 ps.pY pb.yWs ⋆ array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
    array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
    (if ps.nGroups = 0#64 then emp
     else array (t := i32) ps.pGroupPtr pb.gPtrWs ⋆
          array (t := i32) ps.pGroupKind pb.gKindWs ⋆
          array64 ps.pGroupW pb.gWws) ⋆ R, sep_cast hm (by ac_rfl)⟩

theorem gPtr_le_of_le (P : UnifiedProb)
    (a b : Fin ((if P.ng == 0 then 1 else P.ng) + 1)) (hab : a.val ≤ b.val) :
    P.gPtr a ≤ P.gPtr b := by
  have aux : ∀ d i : Nat, (hi : i + d < (if P.ng == 0 then 1 else P.ng) + 1) →
      P.gPtr ⟨i, by omega⟩ ≤ P.gPtr ⟨i + d, hi⟩ := by
    intro d
    induction d with
    | zero => intro i _; exact Nat.le_refl _
    | succ d ih =>
      intro i hi
      exact Nat.le_trans (ih i (by omega))
        (Nat.le_of_lt (P.hgPtrMono ⟨i + d, by omega⟩))
  have hb := b.isLt
  have h := aux (b.val - a.val) a.val (by omega)
  have heq : (⟨a.val + (b.val - a.val), by omega⟩ :
      Fin ((if P.ng == 0 then 1 else P.ng) + 1)) = b :=
    Fin.ext (by dsimp only; omega)
  rwa [heq] at h

theorem gPtr_bounds (P : UnifiedProb) (g : Nat) (hg : g < P.effNg) :
    P.g0 ⟨g, hg⟩ < P.g1 ⟨g, hg⟩ ∧ P.g1 ⟨g, hg⟩ ≤ P.p := by
  unfold UnifiedProb.g0 UnifiedProb.g1
  refine ⟨P.hgPtrMono ⟨g, hg⟩, ?_⟩
  have hle := gPtr_le_of_le P (⟨g, hg⟩ : Fin P.effNg).succ
    ⟨if P.ng == 0 then 1 else P.ng, Nat.lt_succ_self _⟩ (by
      unfold UnifiedProb.effNg at hg; dsimp only [Fin.succ]; omega)
  rwa [P.hgPtrLast] at hle

theorem valid_ng_pos {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb}
    (hVal : ValidatedProb ps pb P) (hne : ps.nGroups ≠ 0#64) : P.ng > 0 := by
  have hPng : ps.nGroups.toNat = P.ng := hVal.2.2.1
  cases h : P.ng with
  | zero => exact absurd (BitVec.eq_of_toNat_eq (by rw [hPng, h]; rfl)) hne
  | succ _ => exact Nat.succ_pos _

theorem valid_effNg {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb}
    (hVal : ValidatedProb ps pb P) :
    (ps.nGroups = 0#64 → (1#64 : BitVec 64).toNat = P.effNg) ∧
    (ps.nGroups ≠ 0#64 → ps.nGroups.toNat = P.effNg) := by
  have hPng : ps.nGroups.toNat = P.ng := hVal.2.2.1
  constructor
  · intro h0
    have hP0 : P.ng = 0 := by rw [← hPng, h0]; rfl
    unfold UnifiedProb.effNg; simp [hP0]
  · intro hne
    have hPpos := valid_ng_pos hVal hne
    have hneB : (P.ng == 0) = false := beq_false_of_ne (by omega)
    unfold UnifiedProb.effNg; simp [hneB, hPng]

theorem valid_grp_g0 {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb}
    {g : BitVec 64} (hVal : ValidatedProb ps pb P) (hg : g.toNat < P.effNg) :
    (ps.nGroups = 0#64 → (0#64 : BitVec 64).toNat = P.g0 ⟨g.toNat, hg⟩) ∧
    (ps.nGroups ≠ 0#64 →
      g.toNat < pb.gPtrWs.length ∧
      (pb.gPtrWs.getD g.toNat 0#32).toNat = P.g0 ⟨g.toNat, hg⟩) := by
  have hPng : ps.nGroups.toNat = P.ng := hVal.2.2.1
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
    have hPpos := valid_ng_pos hVal hne
    have hlen := (hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hPpos).1
    have hneB : (P.ng == 0) = false := beq_false_of_ne (by omega)
    have hglt : g.toNat < P.ng := by
      unfold UnifiedProb.effNg at hg; simp only [hneB, Bool.false_eq_true, ↓reduceIte] at hg; omega
    exact ⟨by omega,
      (hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hPpos).1
        (⟨g.toNat, hg⟩ : Fin P.effNg).castSucc⟩

theorem valid_grp_g1 {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb}
    {g : BitVec 64} (hVal : ValidatedProb ps pb P) (hg : g.toNat < P.effNg) :
    (ps.nGroups = 0#64 → ps.p.toNat = P.g1 ⟨g.toNat, hg⟩) ∧
    (ps.nGroups ≠ 0#64 →
      g.toNat + 1 < pb.gPtrWs.length ∧
      (pb.gPtrWs.getD (g.toNat + 1) 0#32).toNat = P.g1 ⟨g.toNat, hg⟩) := by
  have hPp : ps.p.toNat = P.p := hVal.2.1
  have hPng : ps.nGroups.toNat = P.ng := hVal.2.2.1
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
    have hPpos := valid_ng_pos hVal hne
    have hlen := (hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hPpos).1
    have hneB : (P.ng == 0) = false := beq_false_of_ne (by omega)
    have hglt : g.toNat < P.ng := by
      unfold UnifiedProb.effNg at hg; simp only [hneB, Bool.false_eq_true, ↓reduceIte] at hg; omega
    exact ⟨by omega,
      (hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hPpos).1
        (⟨g.toNat, hg⟩ : Fin P.effNg).succ⟩

theorem valid_grp_lens {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb}
    {g : BitVec 64} (hVal : ValidatedProb ps pb P) (hg : g.toNat < P.effNg)
    (hne : ps.nGroups ≠ 0#64) :
    g.toNat < P.ng ∧ g.toNat < pb.gPtrWs.length ∧ g.toNat + 1 < pb.gPtrWs.length ∧
    g.toNat < pb.gKindWs.length ∧ g.toNat < pb.gWws.length ∧
    (g + 1#64).toNat = g.toNat + 1 ∧
    (pb.gPtrWs.getD g.toNat 0#32).toNat = P.g0 ⟨g.toNat, hg⟩ ∧
    (pb.gPtrWs.getD (g.toNat + 1) 0#32).toNat = P.g1 ⟨g.toNat, hg⟩ := by
  have hPpos := valid_ng_pos hVal hne
  have hlens := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hPpos
  have hneB : (P.ng == 0) = false := beq_false_of_ne (by omega)
  have hglt : g.toNat < P.ng := by
    unfold UnifiedProb.effNg at hg; simp only [hneB, Bool.false_eq_true, ↓reduceIte] at hg; omega
  have hpM := P.hp.2; have hngP := P.hng
  have hadd : (g + 1#64).toNat = g.toNat + 1 :=
    bv64_add1_toNat g (by unfold bwenMaxDim at hpM; omega)
  exact ⟨hglt, by omega, by omega, by omega, by omega, hadd,
    ((valid_grp_g0 hVal hg).2 hne).2, ((valid_grp_g1 hVal hg).2 hne).2⟩

theorem probMem_view_hdr {probPtr : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs}
    {F : Mem 64 → Prop} {m : Mem 64} (hm : (ProbMem probPtr ps pb ⋆ F) m) :
    ∃ R', (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
        ps.pRho, ps.pLo, ps.pHi, ps.pGroupPtr, ps.pGroupKind, ps.pGroupW] ⋆ Shield R') m := by
  unfold ProbMem BwenProbMem BwenProbStruct.toWords at hm
  exact ⟨array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
    array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
    array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
    (if ps.nGroups = 0#64 then emp
     else array (t := i32) ps.pGroupPtr pb.gPtrWs ⋆
          array (t := i32) ps.pGroupKind pb.gKindWs ⋆
          array64 ps.pGroupW pb.gWws) ⋆ F,
    sep_cast hm (by unfold Shield; ac_rfl)⟩

theorem probMem_view_grp_pos {probPtr : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs}
    {F : Mem 64 → Prop} {m : Mem 64} (hm : (ProbMem probPtr ps pb ⋆ F) m)
    (hne : ps.nGroups ≠ 0#64) :
    ∃ R', (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
        ps.pRho, ps.pLo, ps.pHi, ps.pGroupPtr, ps.pGroupKind, ps.pGroupW] ⋆
      array (t := i32) ps.pGroupPtr pb.gPtrWs ⋆
      array (t := i32) ps.pGroupKind pb.gKindWs ⋆
      array64 ps.pGroupW pb.gWws ⋆ Shield R') m := by
  unfold ProbMem BwenProbMem BwenProbStruct.toWords at hm
  rw [ite_eq_right hne] at hm
  exact ⟨array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
    array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
    array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆ F,
    sep_cast hm (by unfold Shield; ac_rfl)⟩

/-- Frame-polymorphic WP combinator for inline `bwen_grp_start(prob, g)`. -/
theorem wp_bwen_grp_start {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {probPtr g : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb}
    {F : Mem 64 → Prop} {m : Mem 64} {k : Tup Cont [[i64]] → Tup Val [i64] → Expr Val Cont rs}
    (hm : (ProbMem probPtr ps pb ⋆ F) m)
    (hVal : ValidatedProb ps pb P) (hg : g.toNat < P.effNg)
    (hk : ∀ (J : Cont [i64]) (g0 : BitVec 64), g0.toNat = P.g0 ⟨g.toNat, hg⟩ →
      wp Γ Q X (k (J, ()) (g0, ())) m) :
    wp Γ Q X
      (Expr.group (sig := [[i64]]) (fun Js => Blocks.cons (k Js) Blocks.nil) (fun Js =>
        .let_ (Op.mk (.add i64) (Arg.var probPtr, Arg.imm 16, ())) fun p =>
        .load i64 (Arg.var p.fst) fun ld =>
        .let_ (Op.mk (.cmp .eq i64 .bool (by decide)) (Arg.var ld, Arg.imm 0, ())) fun p =>
        .jnz (Arg.var p.fst)
          (.jump Js.fst (Arg.imm 0, ()))
          (.let_ (Op.mk (.add i64) (Arg.var probPtr, Arg.imm 80, ())) fun p =>
           .load i64 (Arg.var p.fst) fun ld =>
           .let_ (Op.mk (.mul i64) (Arg.var g, Arg.imm 4, ())) fun p =>
           .let_ (Op.mk (.add i64) (Arg.var ld, Arg.var p.fst, ())) fun p =>
           .load i32 (Arg.var p.fst) fun ld =>
           .let_ (Op.mk (.zext 32 64) (Arg.var ld, ())) fun p =>
           .jump Js.fst (Arg.var p.fst, ())))) m := by
  refine wp_join_same (fun (g0, ()) => g0.toNat = P.g0 ⟨g.toNat, hg⟩)
    (fun J (g0, ()) h => hk J g0 h) (fun J hJ => ?_)
  by_cases hng0 : ps.nGroups = 0#64
  · obtain ⟨_, hH⟩ := probMem_view_hdr hm
    sym => fsteps; tactic => exact (valid_grp_g0 hVal hg).1 hng0
  · obtain ⟨_, h1, _, _, _, _, hEq, _⟩ := valid_grp_lens hVal hg hng0
    obtain ⟨_, hmP⟩ := probMem_view_grp_pos hm hng0
    sym =>
      fsteps
      tactic =>
        rw [setWidth64_toNat_32, getElem_eq_getD pb.gPtrWs 0#32 (by omega) rfl]
        exact hEq

/-- Frame-polymorphic WP combinator for inline `bwen_grp_end(prob, g)`. -/
theorem wp_bwen_grp_end {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {probPtr g : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb}
    {F : Mem 64 → Prop} {m : Mem 64} {k : Tup Cont [[i64]] → Tup Val [i64] → Expr Val Cont rs}
    (hm : (ProbMem probPtr ps pb ⋆ F) m)
    (hVal : ValidatedProb ps pb P) (hg : g.toNat < P.effNg)
    (hk : ∀ (J : Cont [i64]) (g1 : BitVec 64), g1.toNat = P.g1 ⟨g.toNat, hg⟩ →
      wp Γ Q X (k (J, ()) (g1, ())) m) :
    wp Γ Q X
      (Expr.group (sig := [[i64]]) (fun Js => Blocks.cons (k Js) Blocks.nil) (fun Js =>
        .let_ (Op.mk (.add i64) (Arg.var probPtr, Arg.imm 16, ())) fun p =>
        .load i64 (Arg.var p.fst) fun ld =>
        .let_ (Op.mk (.cmp .eq i64 .bool (by decide)) (Arg.var ld, Arg.imm 0, ())) fun p =>
        .jnz (Arg.var p.fst)
          (.let_ (Op.mk (.add i64) (Arg.var probPtr, Arg.imm 8, ())) fun p =>
           .load i64 (Arg.var p.fst) fun ld =>
           .jump Js.fst (Arg.var ld, ()))
          (.let_ (Op.mk (.add i64) (Arg.var probPtr, Arg.imm 80, ())) fun p =>
           .load i64 (Arg.var p.fst) fun ld =>
           .let_ (Op.mk (.add i64) (Arg.var g, Arg.imm 1, ())) fun p =>
           .let_ (Op.mk (.mul i64) (Arg.var p.fst, Arg.imm 4, ())) fun p =>
           .let_ (Op.mk (.add i64) (Arg.var ld, Arg.var p.fst, ())) fun p =>
           .load i32 (Arg.var p.fst) fun ld =>
           .let_ (Op.mk (.zext 32 64) (Arg.var ld, ())) fun p =>
           .jump Js.fst (Arg.var p.fst, ())))) m := by
  refine wp_join_same (fun (g1, ()) => g1.toNat = P.g1 ⟨g.toNat, hg⟩)
    (fun J (g1, ()) h => hk J g1 h) (fun J hJ => ?_)
  by_cases hng0 : ps.nGroups = 0#64
  · obtain ⟨_, hH⟩ := probMem_view_hdr hm
    sym => fsteps; tactic => exact (valid_grp_g1 hVal hg).1 hng0
  · obtain ⟨_, _, h2, _, _, hadd, _, hEq⟩ := valid_grp_lens hVal hg hng0
    obtain ⟨_, hmP⟩ := probMem_view_grp_pos hm hng0
    sym =>
      fsteps
      tactic =>
        rw [setWidth64_toNat_32, getElem_eq_getD pb.gPtrWs 0#32 (by omega) rfl]
        exact hEq

/-- Frame-polymorphic WP combinator for inline `bwen_grp_kind(prob, g)`. -/
theorem wp_bwen_grp_kind {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {probPtr g : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb}
    {F : Mem 64 → Prop} {m : Mem 64} {k : Tup Cont [[i32]] → Tup Val [i32] → Expr Val Cont rs}
    (hm : (ProbMem probPtr ps pb ⋆ F) m)
    (hVal : ValidatedProb ps pb P) (hg : g.toNat < P.effNg)
    (hk : ∀ (J : Cont [i32]) (kd : BitVec 32), wp Γ Q X (k (J, ()) (kd, ())) m) :
    wp Γ Q X
      (Expr.group (sig := [[i32]]) (fun Js => Blocks.cons (k Js) Blocks.nil) (fun Js =>
        .let_ (Op.mk (.add i64) (Arg.var probPtr, Arg.imm 16, ())) fun p =>
        .load i64 (Arg.var p.fst) fun ld =>
        .let_ (Op.mk (.cmp .eq i64 .bool (by decide)) (Arg.var ld, Arg.imm 0, ())) fun p =>
        .jnz (Arg.var p.fst)
          (.jump Js.fst (Arg.imm 0, ()))
          (.let_ (Op.mk (.add i64) (Arg.var probPtr, Arg.imm 88, ())) fun p =>
           .load i64 (Arg.var p.fst) fun ld =>
           .let_ (Op.mk (.mul i64) (Arg.var g, Arg.imm 4, ())) fun p =>
           .let_ (Op.mk (.add i64) (Arg.var ld, Arg.var p.fst, ())) fun p =>
           .load i32 (Arg.var p.fst) fun ld =>
           .jump Js.fst (Arg.var ld, ())))) m := by
  refine wp_join_same_uncond (fun J (kd, ()) => hk J kd) (fun J hJ => ?_)
  by_cases hng0 : ps.nGroups = 0#64
  · obtain ⟨_, hH⟩ := probMem_view_hdr hm; sym => fsteps
  · obtain ⟨_, _, _, h3, _, _, _, _⟩ := valid_grp_lens hVal hg hng0
    obtain ⟨_, hmP⟩ := probMem_view_grp_pos hm hng0; sym => fsteps

/-- Frame-polymorphic WP combinator for inline `bwen_grp_weight(prob, g)`. -/
theorem wp_bwen_grp_weight {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {probPtr g : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb}
    {F : Mem 64 → Prop} {m : Mem 64} {k : Tup Cont [[f64]] → Tup Val [f64] → Expr Val Cont rs}
    (hm : (ProbMem probPtr ps pb ⋆ F) m)
    (hVal : ValidatedProb ps pb P) (hg : g.toNat < P.effNg)
    (hk : ∀ (J : Cont [f64]) (gw : BitVec 64), wp Γ Q X (k (J, ()) (gw, ())) m) :
    wp Γ Q X
      (Expr.group (sig := [[f64]]) (fun Js => Blocks.cons (k Js) Blocks.nil) (fun Js =>
        .let_ (Op.mk (.add i64) (Arg.var probPtr, Arg.imm 16, ())) fun p =>
        .load i64 (Arg.var p.fst) fun ld =>
        .let_ (Op.mk (.cmp .eq i64 .bool (by decide)) (Arg.var ld, Arg.imm 0, ())) fun p =>
        .jnz (Arg.var p.fst)
          (.jump Js.fst (Arg.imm 0, ()))
          (.let_ (Op.mk (.add i64) (Arg.var probPtr, Arg.imm 96, ())) fun p =>
           .load i64 (Arg.var p.fst) fun ld =>
           .let_ (Op.mk (.mul i64) (Arg.var g, Arg.imm 8, ())) fun p =>
           .let_ (Op.mk (.add i64) (Arg.var ld, Arg.var p.fst, ())) fun p =>
           .load f64 (Arg.var p.fst) fun ld =>
           .jump Js.fst (Arg.var ld, ())))) m := by
  refine wp_join_same_uncond (fun J (gw, ()) => hk J gw) (fun J hJ => ?_)
  by_cases hng0 : ps.nGroups = 0#64
  · obtain ⟨_, hH⟩ := probMem_view_hdr hm; sym => fsteps
  · obtain ⟨_, _, _, _, h4, _, _, _⟩ := valid_grp_lens hVal hg hng0
    obtain ⟨_, hmP⟩ := probMem_view_grp_pos hm hng0; sym => fsteps

/-- Fused 4-accessor combinator (`g0`, `g1`, `kd`, `gw`) for any `ProbMem ⋆ F` heap. -/
theorem wp_bwen_grp_all {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {probPtr g : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb}
    {F : Mem 64 → Prop} {m : Mem 64}
    {k : Tup Cont [[i64]] → Tup Val [i64] → Tup Cont [[i64]] → Tup Val [i64] →
      Tup Cont [[i32]] → Tup Val [i32] → Tup Cont [[f64]] → Tup Val [f64] → Expr Val Cont rs}
    (hm : (ProbMem probPtr ps pb ⋆ F) m)
    (hVal : ValidatedProb ps pb P) (hg : g.toNat < P.effNg)
    (hk : ∀ (J0 : Cont [i64]) (g0 : BitVec 64) (J1 : Cont [i64]) (g1 : BitVec 64)
      (Jk : Cont [i32]) (kd : BitVec 32) (Jw : Cont [f64]) (gw : BitVec 64),
      g0.toNat ≤ g1.toNat → g1.toNat ≤ P.p →
      wp Γ Q X (k (J0, ()) (g0, ()) (J1, ()) (g1, ()) (Jk, ()) (kd, ()) (Jw, ()) (gw, ())) m) :
    wp Γ Q X
      (Expr.group (sig := [[i64]]) (fun Js0 => Blocks.cons (fun p0 =>
        Expr.group (sig := [[i64]]) (fun Js1 => Blocks.cons (fun p1 =>
          Expr.group (sig := [[i32]]) (fun Jsk => Blocks.cons (fun pk =>
            Expr.group (sig := [[f64]])
              (fun Jsw => Blocks.cons (fun pw => k Js0 p0 Js1 p1 Jsk pk Jsw pw) Blocks.nil)
              (fun Js =>
                .let_ (Op.mk (.add i64) (Arg.var probPtr, Arg.imm 16, ())) fun p =>
                .load i64 (Arg.var p.fst) fun ld =>
                .let_ (Op.mk (.cmp .eq i64 .bool (by decide)) (Arg.var ld, Arg.imm 0, ())) fun p =>
                .jnz (Arg.var p.fst)
                  (.jump Js.fst (Arg.imm 0, ()))
                  (.let_ (Op.mk (.add i64) (Arg.var probPtr, Arg.imm 96, ())) fun p =>
                   .load i64 (Arg.var p.fst) fun ld =>
                   .let_ (Op.mk (.mul i64) (Arg.var g, Arg.imm 8, ())) fun p =>
                   .let_ (Op.mk (.add i64) (Arg.var ld, Arg.var p.fst, ())) fun p =>
                   .load f64 (Arg.var p.fst) fun ld =>
                   .jump Js.fst (Arg.var ld, ())))) Blocks.nil)
            (fun Js =>
              .let_ (Op.mk (.add i64) (Arg.var probPtr, Arg.imm 16, ())) fun p =>
              .load i64 (Arg.var p.fst) fun ld =>
              .let_ (Op.mk (.cmp .eq i64 .bool (by decide)) (Arg.var ld, Arg.imm 0, ())) fun p =>
              .jnz (Arg.var p.fst)
                (.jump Js.fst (Arg.imm 0, ()))
                (.let_ (Op.mk (.add i64) (Arg.var probPtr, Arg.imm 88, ())) fun p =>
                 .load i64 (Arg.var p.fst) fun ld =>
                 .let_ (Op.mk (.mul i64) (Arg.var g, Arg.imm 4, ())) fun p =>
                 .let_ (Op.mk (.add i64) (Arg.var ld, Arg.var p.fst, ())) fun p =>
                 .load i32 (Arg.var p.fst) fun ld =>
                 .jump Js.fst (Arg.var ld, ())))) Blocks.nil)
          (fun Js =>
            .let_ (Op.mk (.add i64) (Arg.var probPtr, Arg.imm 16, ())) fun p =>
            .load i64 (Arg.var p.fst) fun ld =>
            .let_ (Op.mk (.cmp .eq i64 .bool (by decide)) (Arg.var ld, Arg.imm 0, ())) fun p =>
            .jnz (Arg.var p.fst)
              (.let_ (Op.mk (.add i64) (Arg.var probPtr, Arg.imm 8, ())) fun p =>
               .load i64 (Arg.var p.fst) fun ld =>
               .jump Js.fst (Arg.var ld, ()))
              (.let_ (Op.mk (.add i64) (Arg.var probPtr, Arg.imm 80, ())) fun p =>
               .load i64 (Arg.var p.fst) fun ld =>
               .let_ (Op.mk (.add i64) (Arg.var g, Arg.imm 1, ())) fun p =>
               .let_ (Op.mk (.mul i64) (Arg.var p.fst, Arg.imm 4, ())) fun p =>
               .let_ (Op.mk (.add i64) (Arg.var ld, Arg.var p.fst, ())) fun p =>
               .load i32 (Arg.var p.fst) fun ld =>
               .let_ (Op.mk (.zext 32 64) (Arg.var ld, ())) fun p =>
               .jump Js.fst (Arg.var p.fst, ())))) Blocks.nil)
        (fun Js =>
          .let_ (Op.mk (.add i64) (Arg.var probPtr, Arg.imm 16, ())) fun p =>
          .load i64 (Arg.var p.fst) fun ld =>
          .let_ (Op.mk (.cmp .eq i64 .bool (by decide)) (Arg.var ld, Arg.imm 0, ())) fun p =>
          .jnz (Arg.var p.fst)
            (.jump Js.fst (Arg.imm 0, ()))
            (.let_ (Op.mk (.add i64) (Arg.var probPtr, Arg.imm 80, ())) fun p =>
             .load i64 (Arg.var p.fst) fun ld =>
             .let_ (Op.mk (.mul i64) (Arg.var g, Arg.imm 4, ())) fun p =>
             .let_ (Op.mk (.add i64) (Arg.var ld, Arg.var p.fst, ())) fun p =>
             .load i32 (Arg.var p.fst) fun ld =>
             .let_ (Op.mk (.zext 32 64) (Arg.var ld, ())) fun p =>
             .jump Js.fst (Arg.var p.fst, ())))) m := by
  have hgBd := gPtr_bounds P g.toNat hg
  refine wp_bwen_grp_start hm hVal hg fun J0 g0 hg0 => ?_
  refine wp_bwen_grp_end hm hVal hg fun J1 g1 hg1 => ?_
  refine wp_bwen_grp_kind hm hVal hg fun Jk kd => ?_
  refine wp_bwen_grp_weight hm hVal hg fun Jw gw => ?_
  exact hk J0 g0 J1 g1 Jk kd Jw gw (by omega) (by omega)

end

end LeanQbe.T.Examples.NumOpt.Proofs.CheckerHelpers
