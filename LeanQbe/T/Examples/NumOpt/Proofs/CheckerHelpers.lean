/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
import LeanQbe.T.FlatLemmas
import Init.Grind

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

namespace LeanQbe.T.Examples.NumOpt.Proofs.CheckerHelpers

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC FC.Head LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
open LeanQbe.T.Examples.GrindCheckers.Common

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

theorem bwenProbBytesSize_mod8 (n p ng : Nat) :
    bwenProbBytesSize n p ng % 8 = 0 := by
  unfold bwenProbBytesSize bwenWireHdrBytes bwenAlign8
  split
  · rfl
  · dsimp only; split <;> omega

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
  unfold decodeProbWords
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
  simp only [eq_false hlen8, ↓reduceDIte]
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

end

end LeanQbe.T.Examples.NumOpt.Proofs.CheckerHelpers
