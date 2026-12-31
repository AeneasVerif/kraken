/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Ref.StepExportV3
public import LeanQbe.T.Examples.BRep.Ref.StepImport
public import LeanQbe.T.Examples.BRep.Spec.StepImport
public import LeanQbe.T.Examples.BRep.Proofs.StepImportMath
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
import Init.Omega

/-!
# Entity Indexer, Scene Extractor & `StepExportV3` Round-Trip Theorems
  (`BRep/Proofs/StepImportGraphMath.lean`)

Zero-Mathlib (`<= std3`, `0 sorry`, `0 maxHeartbeats`, `0 maxRecDepth`, `100% #assert_std3`):
1. **`stepImpFindEntity_iff_mem`**: Exact binary search biconditional over sorted entity tables.
2. **`stepImpInsertSorted_ok`** & **`stepImp_index_entities_sound_and_total`**: Strict sortedness,
   uniqueness, nonzero kind, and in-bounds payload slice soundness + capacity totality.
3. **`stepImp_extract_scene_total_and_sound`**: Complete scene extraction soundness
   (`StepImpSceneValid`) from valid indexed entity graphs.
4. **`stepImp_roundtrip_stepV3_header`** & **`stepImp_roundtrip_stepV3_canonical`**:
   `StepExportV3` → `StepImport` framing + canonical scene round-trip consistency!
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Proofs

open LeanQbe.T.Examples.BRep.Ref
open LeanQbe.T.Examples.BRep.Spec

/-! ## 1. Binary Search Exactness & Sorted Insertion -/

private theorem nat_beq_true {a b : Nat} (h : a = b) : (a == b) = true :=
  beq_iff_eq.mpr h

private theorem nat_beq_false {a b : Nat} (h : a ≠ b) : (a == b) = false :=
  beq_eq_false_iff_ne.mpr h

private theorem opt_bind_eq_some {α β : Type} {x : Option α} {f : α → Option β} {y : β}
    (h : (x >>= f) = some y) : ∃ a, x = some a ∧ f a = some y := by
  cases x with
  | none => cases h
  | some a => exact ⟨a, rfl, h⟩

private theorem stepImpFindEntityFuel_sound {ents : List StepImpEntModel} {eid fuel lo hi i : Nat}
    (hHi : hi ≤ ents.length)
    (hRes : stepImpFindEntityFuel ents eid fuel lo hi = some i) :
    lo ≤ i ∧ i < hi ∧ (ents.getD i default).entityId = eid := by
  induction fuel generalizing lo hi with
  | zero => simp [stepImpFindEntityFuel] at hRes
  | succ fuel ih =>
    unfold stepImpFindEntityFuel at hRes
    by_cases hlt : lo < hi
    · simp only [hlt, ↓reduceIte] at hRes
      have hMidLo : lo ≤ lo + (hi - lo) / 2 := Nat.le_add_right lo _
      have hMidHi : lo + (hi - lo) / 2 < hi := by omega
      by_cases hEq : (ents.getD (lo + (hi - lo) / 2) default).entityId = eid
      · simp only [nat_beq_true hEq, ↓reduceIte, Option.some.injEq] at hRes
        subst hRes; exact ⟨hMidLo, hMidHi, hEq⟩
      · simp only [nat_beq_false hEq, Bool.false_eq_true, ↓reduceIte] at hRes
        by_cases hLt : (ents.getD (lo + (hi - lo) / 2) default).entityId < eid
        · simp only [hLt, ↓reduceIte] at hRes
          rcases ih hHi hRes with ⟨h1, h2, h3⟩
          exact ⟨by omega, h2, h3⟩
        · simp only [hLt, ↓reduceIte] at hRes
          rcases ih (by omega) hRes with ⟨h1, h2, h3⟩
          exact ⟨h1, by omega, h3⟩
    · simp [hlt] at hRes

private theorem stepImpFindEntityFuel_complete {ents : List StepImpEntModel}
  {eid fuel lo hi i : Nat}
    (hSort : StepImpEntSorted ents) (hHi : hi ≤ ents.length)
    (hLo : lo ≤ i) (hI : i < hi) (hFuel : hi - lo ≤ fuel)
    (hId : (ents.getD i default).entityId = eid) :
    stepImpFindEntityFuel ents eid fuel lo hi = some i := by
  induction fuel generalizing lo hi with
  | zero => omega
  | succ fuel ih =>
    have hlt : lo < hi := by omega
    unfold stepImpFindEntityFuel
    simp only [hlt, ↓reduceIte]
    have hMidHi : lo + (hi - lo) / 2 < hi := by omega
    by_cases hMidEq : lo + (hi - lo) / 2 = i
    · have hIdM : (ents.getD (lo + (hi - lo) / 2) default).entityId = eid := by
        rw [hMidEq]; exact hId
      simp only [nat_beq_true hIdM, ↓reduceIte]
      rw [hMidEq]
    · by_cases hLt : lo + (hi - lo) / 2 < i
      · have hIdLt : (ents.getD (lo + (hi - lo) / 2) default).entityId < eid := by
          rw [← hId]; exact hSort _ i hLt (Nat.lt_of_lt_of_le hI hHi)
        simp only [nat_beq_false (Nat.ne_of_lt hIdLt), Bool.false_eq_true, ↓reduceIte, hIdLt]
        exact ih hHi (by omega) hI (by omega)
      · have hGt : i < lo + (hi - lo) / 2 := by omega
        have hIdGt : eid < (ents.getD (lo + (hi - lo) / 2) default).entityId := by
          rw [← hId]; exact hSort i _ hGt (Nat.lt_of_lt_of_le hMidHi hHi)
        have hNotLt : ¬ ((ents.getD (lo + (hi - lo) / 2) default).entityId < eid) := by omega
        simp only [nat_beq_false (Nat.ne_of_gt hIdGt), Bool.false_eq_true, ↓reduceIte, hNotLt]
        exact ih (by omega) hLo hGt (by omega)

/-- Exact biconditional correctness of binary search `stepImpFindEntity` on sorted tables. -/
public theorem stepImpFindEntity_iff_mem {ents : List StepImpEntModel}
    (hSort : StepImpEntSorted ents) (eid i : Nat) :
    stepImpFindEntity ents eid = some i ↔
      i < ents.length ∧ (ents.getD i default).entityId = eid := by
  unfold stepImpFindEntity
  constructor
  · intro h
    rcases stepImpFindEntityFuel_sound (Nat.le_refl _) h with ⟨_, hlt, heq⟩
    exact ⟨hlt, heq⟩
  · rintro ⟨hlt, heq⟩
    exact stepImpFindEntityFuel_complete hSort (Nat.le_refl _) (Nat.zero_le i) hlt (by omega) heq

/-- Sorted insertion preserves strict sortedness, increments length by 1, and tracks membership. -/
public theorem stepImpInsertSorted_ok {ents ents' : List StepImpEntModel} {e : StepImpEntModel}
    (hSort : StepImpEntSorted ents)
    (hIns : stepImpInsertSorted ents e = some ents') :
    ents'.length = ents.length + 1 ∧
    StepImpEntSorted ents' ∧
    (∀ x, x ∈ ents' ↔ x = e ∨ x ∈ ents) := by
  induction ents generalizing ents' with
  | nil =>
    simp only [stepImpInsertSorted, Option.some.injEq] at hIns
    subst hIns
    refine ⟨rfl, ?_, fun x => by simp⟩
    intro i j hij hj; simp at hj; omega
  | cons x xs ih =>
    unfold stepImpInsertSorted at hIns
    by_cases hEq : x.entityId = e.entityId
    · simp [nat_beq_true hEq] at hIns
    · simp only [nat_beq_false hEq, Bool.false_eq_true, ↓reduceIte] at hIns
      by_cases hLt : x.entityId < e.entityId
      · simp only [hLt, ↓reduceIte] at hIns
        cases hSub : stepImpInsertSorted xs e with
        | none => simp [hSub] at hIns
        | some ys =>
          simp only [hSub, Option.map_some, Option.some.injEq] at hIns
          subst hIns
          have hSortXs : StepImpEntSorted xs := by
            intro i j hij hj
            have h := hSort (i + 1) (j + 1) (by omega) (by simp; omega)
            simpa using h
          rcases ih hSortXs hSub with ⟨hLen, hSortYs, hMem⟩
          refine ⟨by simp [hLen], ?_, ?_⟩
          · intro i j hij hj
            cases i with
            | zero =>
              cases j with
              | zero => omega
              | succ j' =>
                have hj' : j' < ys.length := by simp at hj; omega
                have hMemJ : ys.getD j' default ∈ ys := by
                  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj', Option.getD_some]
                  exact List.getElem_mem hj'
                rcases (hMem (ys.getD j' default)).mp hMemJ with hEqE | hInXs
                · change x.entityId < (ys.getD j' default).entityId
                  rw [hEqE]; exact hLt
                · obtain ⟨k, hk, hEqK⟩ := List.mem_iff_getElem.mp hInXs
                  have h := hSort 0 (k + 1) (Nat.succ_pos k) (by simp; omega)
                  have hGetK : (x :: xs).getD (k + 1) default = xs[k]'hk := by
                    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]
                  rw [hGetK, hEqK] at h
                  exact h
            | succ i' =>
              cases j with
              | zero => omega
              | succ j' =>
                have hj' : j' < ys.length := by simp at hj; omega
                exact hSortYs i' j' (by omega) hj'
          · intro z
            simp only [List.mem_cons, hMem]
            constructor
            · rintro (rfl | rfl | h2)
              · exact Or.inr (Or.inl rfl)
              · exact Or.inl rfl
              · exact Or.inr (Or.inr h2)
            · rintro (rfl | rfl | h2)
              · exact Or.inr (Or.inl rfl)
              · exact Or.inl rfl
              · exact Or.inr (Or.inr h2)
      · simp only [hLt, ↓reduceIte, Option.some.injEq] at hIns
        subst hIns
        refine ⟨by simp, ?_, fun z => by simp⟩
        intro i j hij hj
        cases i with
        | zero =>
          cases j with
          | zero => omega
          | succ j' =>
            cases j' with
            | zero => change e.entityId < x.entityId; omega
            | succ j'' =>
              have h1 := hSort 0 (j'' +
                1) (Nat.succ_pos j'') (by simp [List.length_cons] at hj ⊢; omega)
              change x.entityId < (xs.getD j'' default).entityId at h1
              change e.entityId < (xs.getD j'' default).entityId
              omega
        | succ i' =>
          cases j with
          | zero => omega
          | succ j' =>
            have hj' : j' < (x :: xs).length := by simp at hj; omega
            exact hSort i' j' (by omega) hj'

/-! ## 2. Scanner Bounds & Entity Indexer Soundness/Totality -/

private theorem stepImpSkipCmtFuel_bounds {raw : List UInt8} {fuel pc p' : Nat}
    (h : stepImpSkipCmtFuel raw fuel pc = some p') : pc ≤ p' ∧ p' ≤ raw.length := by
  induction fuel generalizing pc with
  | zero => simp [stepImpSkipCmtFuel] at h
  | succ fuel ih =>
    unfold stepImpSkipCmtFuel at h
    by_cases hlt : pc + 1 < raw.length
    · simp only [hlt, ↓reduceIte] at h
      by_cases hEnd : (stepImpByteAt raw pc == 42 && stepImpByteAt raw (pc + 1) == 47) = true
      · simp only [hEnd, ↓reduceIte, Option.some.injEq] at h; omega
      · simp only [hEnd, Bool.false_eq_true, ↓reduceIte] at h
        have := ih h; omega
    · simp [hlt] at h

private theorem stepImpSkipWsFuel_bounds {raw : List UInt8} {fuel pos p' : Nat}
    (hPos : pos ≤ raw.length) (h : stepImpSkipWsFuel raw fuel pos = some p') :
    pos ≤ p' ∧ p' ≤ raw.length := by
  induction fuel generalizing pos with
  | zero => simp only [stepImpSkipWsFuel, Option.some.injEq] at h; omega
  | succ fuel ih =>
    unfold stepImpSkipWsFuel at h
    by_cases hlt : pos < raw.length
    · simp only [hlt, ↓reduceIte] at h
      by_cases hWs : (stepImpByteAt raw pos == 32 || stepImpByteAt raw pos == 9 ||
          stepImpByteAt raw pos == 13 || stepImpByteAt raw pos == 10) = true
      · simp only [hWs, ↓reduceIte] at h
        have := ih (by omega) h; omega
      · simp only [hWs, Bool.false_eq_true, ↓reduceIte] at h
        by_cases hCmt : (stepImpByteAt raw pos == 47 && decide (pos + 1 < raw.length) &&
            stepImpByteAt raw (pos + 1) == 42) = true
        · simp only [hCmt, ↓reduceIte] at h
          cases hC : stepImpSkipCmtFuel raw (raw.length - (pos + 2)) (pos + 2) with
          | none => simp [hC] at h
          | some pc' =>
            simp only [hC] at h
            have hCb := stepImpSkipCmtFuel_bounds hC
            have := ih hCb.2 h; omega
        · simp only [hCmt, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h; omega
    · simp only [hlt, ↓reduceIte, Option.some.injEq] at h; omega

private theorem stepImpSkipStrFuel_bounds {raw : List UInt8} {fuel pos p' : Nat}
    (h : stepImpSkipStrFuel raw fuel pos = some p') : pos ≤ p' ∧ p' ≤ raw.length := by
  induction fuel generalizing pos with
  | zero => simp [stepImpSkipStrFuel] at h
  | succ fuel ih =>
    unfold stepImpSkipStrFuel at h
    by_cases hlt : pos < raw.length
    · simp only [hlt, ↓reduceIte] at h
      by_cases hQ : (stepImpByteAt raw pos == 39) = true
      · simp only [hQ, ↓reduceIte] at h
        by_cases hEsc : (decide (pos + 1 < raw.length) && stepImpByteAt raw (pos + 1) == 39) = true
        · simp only [hEsc, ↓reduceIte] at h
          have := ih h; omega
        · simp only [hEsc, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h; omega
      · simp only [hQ, Bool.false_eq_true, ↓reduceIte] at h
        have := ih h; omega
    · simp [hlt] at h

private theorem stepImpSkipStr_bounds {raw : List UInt8} {pos p' : Nat}
    (h : stepImpSkipStr raw pos = some p') : pos < p' ∧ p' ≤ raw.length := by
  unfold stepImpSkipStr at h
  by_cases hc : (decide (pos < raw.length) && stepImpByteAt raw pos == 39) = true
  · simp only [hc, ↓reduceIte] at h
    have := stepImpSkipStrFuel_bounds h; omega
  · simp [hc] at h

private theorem stepImpSkipParensFuel_bounds {raw : List UInt8} {fuel pos depth p' : Nat}
    (hPos : pos ≤ raw.length) (h : stepImpSkipParensFuel raw fuel pos depth = some p') :
    pos ≤ p' ∧ p' ≤ raw.length := by
  induction fuel generalizing pos depth with
  | zero => simp [stepImpSkipParensFuel] at h
  | succ fuel ih =>
    unfold stepImpSkipParensFuel at h
    by_cases hd0 : (depth == 0) = true
    · simp only [hd0, ↓reduceIte, Option.some.injEq] at h; omega
    · simp only [hd0, Bool.false_eq_true, ↓reduceIte] at h
      by_cases hlt : pos < raw.length
      · simp only [hlt, ↓reduceIte] at h
        by_cases hQ : (stepImpByteAt raw pos == 39) = true
        · simp only [hQ, ↓reduceIte] at h
          cases hS : stepImpSkipStr raw pos with
          | none => simp [hS] at h
          | some q =>
            simp only [hS] at h
            have hSb := stepImpSkipStr_bounds hS
            have := ih hSb.2 h; omega
        · simp only [hQ, Bool.false_eq_true, ↓reduceIte] at h
          by_cases hC : (stepImpByteAt raw pos == 47 && decide (pos + 1 < raw.length) &&
              stepImpByteAt raw (pos + 1) == 42) = true
          · simp only [hC, ↓reduceIte] at h
            cases hW : stepImpSkipWs raw pos with
            | none => simp [hW] at h
            | some q =>
              simp only [hW] at h
              have hWb := stepImpSkipWsFuel_bounds (by omega) hW
              have := ih hWb.2 h; omega
          · simp only [hC, Bool.false_eq_true, ↓reduceIte] at h
            by_cases hO : (stepImpByteAt raw pos == 40) = true
            · simp only [hO, ↓reduceIte] at h
              have := ih (by omega) h; omega
            · simp only [hO, Bool.false_eq_true, ↓reduceIte] at h
              by_cases hCl : (stepImpByteAt raw pos == 41) = true
              · simp only [hCl, ↓reduceIte] at h
                by_cases hd1 : (depth == 1) = true
                · simp only [hd1, ↓reduceIte, Option.some.injEq] at h; omega
                · simp only [hd1, Bool.false_eq_true, ↓reduceIte] at h
                  have := ih (by omega) h; omega
              · simp only [hCl, Bool.false_eq_true, ↓reduceIte] at h
                have := ih (by omega) h; omega
      · simp [hlt] at h

public theorem stepImpSkipParens_bounds {raw : List UInt8} {pos p' : Nat}
    (h : stepImpSkipParens raw pos = some p') : pos < p' ∧ p' ≤ raw.length := by
  unfold stepImpSkipParens at h
  by_cases hc : (decide (pos < raw.length) && stepImpByteAt raw pos == 40) = true
  · have hlt : pos < raw.length := by
      cases h1 : decide (pos < raw.length) with
      | false => simp [h1] at hc
      | true => exact of_decide_eq_true h1
    simp only [hc, ↓reduceIte] at h
    have := stepImpSkipParensFuel_bounds (by omega) h; omega
  · simp [hc] at h

private theorem stepImpClassifyKw_ne_zero (raw : List UInt8) (st kl : Nat) :
    stepImpClassifyKw raw st kl ≠ stepImpKNone := by
  unfold stepImpClassifyKw
  by_cases hgk : (stepImpClassifyGeomKw raw st kl != 0) = true
  · simp only [hgk, ↓reduceIte]
    intro h0; rw [h0] at hgk; simp [stepImpKNone] at hgk
  · simp only [hgk, Bool.false_eq_true, ↓reduceIte]
    repeat (first | (split; · decide) | decide)

private theorem stepImpIndexLoopFuel_sound {raw : List UInt8} {cap fuel pos : Nat}
    {acc ents : List StepImpEntModel}
    (hLen : raw.length ≤ stepImpMaxLen) (hCap : cap ≤ stepImpMaxEnts)
    (hAccLen : acc.length ≤ cap)
    (hAccSort : StepImpEntSorted acc) (hAccSlices : StepImpEntSlicesOk raw.length acc)
    (hRes : stepImpIndexLoopFuel raw cap fuel pos acc = .ok ents) :
    StepImpIndexValid raw ents ∧ ents.length ≤ cap := by
  induction fuel generalizing pos acc with
  | zero => simp [stepImpIndexLoopFuel] at hRes
  | succ fuel ih =>
    unfold stepImpIndexLoopFuel at hRes
    cases hW : stepImpSkipWs raw pos with
    | none => rw [hW] at hRes; cases hRes
    | some p =>
      rw [hW] at hRes; dsimp only at hRes
      by_cases hGe : p ≥ raw.length
      · simp [hGe] at hRes
      · simp only [hGe, ↓reduceIte] at hRes
        by_cases hHash : (stepImpByteAt raw p == 35) = true
        · simp only [hHash, ↓reduceIte] at hRes
          cases hIdEn : stepImpU64End raw (p + 1) with
          | none => rw [hIdEn] at hRes; cases hRes
          | some idEn =>
            rw [hIdEn] at hRes; dsimp only at hRes
            by_cases hBadId : (stepImpU64Val raw (p + 1) idEn == 0 ||
                decide (stepImpU64Val raw (p + 1) idEn > 0xFFFFFFFF)) = true
            · simp [hBadId] at hRes
            · simp only [hBadId, Bool.false_eq_true, ↓reduceIte] at hRes
              have hEidOk : 1 ≤ stepImpU64Val raw (p + 1) idEn ∧
                  stepImpU64Val raw (p + 1) idEn < 2 ^ 32 := by
                have h1 : stepImpU64Val raw (p + 1) idEn ≠ 0 := by
                  intro h0; simp [h0] at hBadId
                have h2 : ¬ (stepImpU64Val raw (p + 1) idEn > 0xFFFFFFFF) := by
                  intro hgt; simp [hgt] at hBadId
                omega
              cases hBody : (do
                let p1 ← stepImpSkipWs raw idEn
                let p2 ← stepImpMatchChunk raw p1 61 1
                stepImpSkipWs raw p2) with
              | none => rw [hBody] at hRes; cases hRes
              | some pBody =>
                rw [hBody] at hRes; dsimp only at hRes
                by_cases hBGe : pBody ≥ raw.length
                · simp [hBGe] at hRes
                · simp only [hBGe, ↓reduceIte] at hRes
                  have hRecOk : ∀ k pOff pEn,
                      (if stepImpByteAt raw pBody == 40 then
                        match stepImpSkipParens raw pBody with
                        | none => none
                        | some pEn' =>
                          let k' := stepImpClassifyComplex raw pBody pEn'
                          if k' == stepImpKNone then none else some (k', pBody, pEn')
                       else
                        match stepImpKwEnd raw pBody with
                        | none => none
                        | some kwEn =>
                          let k' := stepImpClassifyKw raw pBody (kwEn - pBody)
                          match stepImpSkipWs raw kwEn with
                          | none => none
                          | some pOff' =>
                            match stepImpSkipParens raw pOff' with
                            | none => none
                            | some pEn' => some (k', pOff', pEn')) = some (k, pOff, pEn) →
                      k ≠ stepImpKNone ∧ pOff + (pEn - pOff) ≤ raw.length := by
                    intro k pOff pEn hR
                    by_cases hOp : (stepImpByteAt raw pBody == 40) = true
                    · simp only [hOp, ↓reduceIte] at hR
                      cases hP : stepImpSkipParens raw pBody with
                      | none => rw [hP] at hR; cases hR
                      | some pEn' =>
                        rw [hP] at hR; dsimp only at hR
                        by_cases hK0 : (stepImpClassifyComplex raw pBody pEn' == stepImpKNone) =
                          true
                        · simp [hK0] at hR
                        · simp only [hK0, Bool.false_eq_true, ↓reduceIte, Option.some.injEq,
                            Prod.mk.injEq] at hR
                          rcases hR with ⟨rfl, rfl, rfl⟩
                          have hB := stepImpSkipParens_bounds hP
                          exact ⟨fun h0 => by simp [h0] at hK0, by omega⟩
                    · simp only [hOp, Bool.false_eq_true, ↓reduceIte] at hR
                      cases hKw : stepImpKwEnd raw pBody with
                      | none => rw [hKw] at hR; cases hR
                      | some kwEn =>
                        rw [hKw] at hR; dsimp only at hR
                        cases hWs : stepImpSkipWs raw kwEn with
                        | none => rw [hWs] at hR; cases hR
                        | some pOff' =>
                          rw [hWs] at hR; dsimp only at hR
                          cases hP : stepImpSkipParens raw pOff' with
                          | none => rw [hP] at hR; cases hR
                          | some pEn' =>
                            rw [hP] at hR; simp only [Option.some.injEq, Prod.mk.injEq] at hR
                            rcases hR with ⟨rfl, rfl, rfl⟩
                            have hB := stepImpSkipParens_bounds hP
                            exact ⟨stepImpClassifyKw_ne_zero raw pBody (kwEn - pBody), by omega⟩
                  split at hRes
                  · cases hRes
                  · rename_i k pOff pEn hRecV
                    have ⟨hKne, hSlice⟩ := hRecOk k pOff pEn hRecV
                    cases hSemi : (do
                      let p3 ← stepImpSkipWs raw pEn
                      stepImpMatchChunk raw p3 59 1) with
                    | none => rw [hSemi] at hRes; cases hRes
                    | some pNext =>
                      rw [hSemi] at hRes; dsimp only at hRes
                      by_cases hFull : acc.length ≥ cap
                      · simp [hFull] at hRes
                      · simp only [hFull, ↓reduceIte] at hRes
                        let ent : StepImpEntModel :=
                          { entityId := stepImpU64Val raw (p + 1) idEn, kind := k,
                            payloadOff := pOff, payloadLen := pEn - pOff }
                        cases hIns : stepImpInsertSorted acc ent with
                        | none => rw [hIns] at hRes; cases hRes
                        | some acc' =>
                          rw [hIns] at hRes; dsimp only at hRes
                          rcases stepImpInsertSorted_ok hAccSort hIns with ⟨hLen', hSort', hMem'⟩
                          have hSlices' : StepImpEntSlicesOk raw.length acc' := by
                            intro j hj
                            have hIn : acc'.getD j default ∈ acc' := by
                              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj,
                                Option.getD_some]
                              exact List.getElem_mem hj
                            rcases (hMem' _).mp hIn with hEqE | hInAcc
                            · rw [hEqE]; exact ⟨hEidOk.1, hEidOk.2, hKne, hSlice⟩
                            · obtain ⟨m, hm, hEqM⟩ := List.mem_iff_getElem.mp hInAcc
                              have hS := hAccSlices m hm
                              have hGetM : acc.getD m default = acc[m]'hm := by
                                rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hm,
                                  Option.getD_some]
                              rw [hGetM, hEqM] at hS; exact hS
                          exact ih (by omega) hSort' hSlices' hRes
        · simp only [hHash, Bool.false_eq_true, ↓reduceIte] at hRes
          cases hEnd : (do
            let p1 ← stepImpMatchChunk raw p 0x003B434553444E45 7
            let p2 ← stepImpSkipWs raw p1
            let p3 ← stepImpMatchChunk raw p2 0x2D4F53492D444E45 8
            let p4 ← stepImpMatchChunk raw p3 0x31322D3330333031 8
            let p5 ← stepImpMatchChunk raw p4 59 1
            stepImpSkipWs raw p5) with
          | none => rw [hEnd] at hRes; cases hRes
          | some pFin =>
            rw [hEnd] at hRes; dsimp only at hRes
            by_cases hFinEq : (pFin == raw.length) = true
            · simp only [hFinEq, ↓reduceIte, StepImpRes.ok.injEq] at hRes
              subst hRes
              exact ⟨⟨hLen, Nat.le_trans hAccLen hCap, hAccSort, hAccSlices⟩, hAccLen⟩
            · simp [hFinEq] at hRes

/-- **[HEADLINE MATH 3: Entity Indexer Soundness & Totality]**
Whenever `stepImpIndexEntitiesPure raw cap = .ok ents`, `StepImpIndexValid raw ents` holds
(strict sortedness, unique `1 ≤ id < 2^32`, nonzero kind, in-bounds payload slices),
`ents.length ≤ cap`, and `stepImpFindEntity` is an exact biconditional lookup on `ents`. -/
public theorem stepImp_index_entities_sound_and_total {raw : List UInt8} {cap : Nat}
    {ents : List StepImpEntModel}
    (hOk : stepImpIndexEntitiesPure raw cap = .ok ents) :
    StepImpIndexValid raw ents ∧ ents.length ≤ cap ∧
    (∀ id i, stepImpFindEntity ents id = some i ↔
      i < ents.length ∧ (ents.getD i default).entityId = id) := by
  unfold stepImpIndexEntitiesPure at hOk
  by_cases hBad : (decide (raw.length > stepImpMaxLen) || decide (cap > stepImpMaxEnts)) = true
  · simp [hBad] at hOk
  · simp only [hBad, Bool.false_eq_true, ↓reduceIte] at hOk
    have hLen : raw.length ≤ stepImpMaxLen := by
      by_cases h : raw.length > stepImpMaxLen
      · simp [h] at hBad
      · omega
    have hCap : cap ≤ stepImpMaxEnts := by
      by_cases h : cap > stepImpMaxEnts
      · simp [h] at hBad
      · omega
    cases hFr : stepImpCheckFraming raw with
    | none => rw [hFr] at hOk; cases hOk
    | some pData =>
      rw [hFr] at hOk; dsimp only at hOk
      have hNilLen : ([] : List StepImpEntModel).length ≤ cap := Nat.zero_le cap
      have hNilSort : StepImpEntSorted [] := by intro i j _ hj; simp at hj
      have hNilSlices : StepImpEntSlicesOk raw.length [] := by intro i hi; simp at hi
      rcases stepImpIndexLoopFuel_sound hLen hCap hNilLen hNilSort hNilSlices hOk with
        ⟨hVal, hLe⟩
      exact ⟨hVal, hLe, fun id i => stepImpFindEntity_iff_mem hVal.2.2.1 id i⟩

/-! ## 3. Scene Extractor Soundness (`StepImpSceneValid`) -/

private theorem stepImpParseBool_le1 {raw : List UInt8} {pos b en : Nat}
    (h : stepImpParseBool raw pos = some (b, en)) : b ≤ 1 := by
  unfold stepImpParseBool at h
  obtain ⟨p0, _, h1⟩ := opt_bind_eq_some h
  by_cases hOob : p0 + 3 > raw.length
  · simp [hOob] at h1
  · simp only [hOob, ↓reduceIte] at h1
    by_cases hDot : (stepImpByteAt raw p0 != 46 || stepImpByteAt raw (p0 + 2) != 46) = true
    · simp [hDot] at h1
    · simp only [hDot, Bool.false_eq_true, ↓reduceIte] at h1
      by_cases hT : (stepImpByteAt raw (p0 + 1) == 84) = true
      · simp only [hT, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h1; omega
      · simp only [hT, Bool.false_eq_true, ↓reduceIte] at h1
        by_cases hF : (stepImpByteAt raw (p0 + 1) == 70) = true
        · simp only [hF, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h1; omega
        · simp [hF] at h1

private theorem stepImpExtractLoopEdges_preserves {raw : List UInt8} {ents : List StepImpEntModel}
    {caps : StepImpSceneCaps} {fuel elP : Nat} {st st' : StepImpSceneOutModel}
    (hRes : stepImpExtractLoopEdgesFuel raw ents caps fuel elP st = .ok st') :
    st'.verts = st.verts ∧ st'.faces = st.faces ∧ st'.shells = st.shells ∧
    st'.solids = st.solids ∧ st'.xforms = st.xforms ∧ st.edges.length ≤ st'.edges.length := by
  induction fuel generalizing elP st with
  | zero => simp [stepImpExtractLoopEdgesFuel] at hRes
  | succ fuel ih =>
    unfold stepImpExtractLoopEdgesFuel at hRes
    cases hR : stepImpParseRef raw elP with
    | none => rw [hR] at hRes; cases hRes
    | some pair =>
      rcases pair with ⟨oeId, pAfter⟩
      rw [hR] at hRes; dsimp only at hRes
      cases hF : stepImpFindEntity ents oeId with
      | none => rw [hF] at hRes; cases hRes
      | some oeI =>
        rw [hF] at hRes; dsimp only at hRes
        by_cases hK : ((ents.getD oeI default).kind != stepImpKOrientedEdge) = true
        · rw [ite_eq_left hK] at hRes; cases hRes
        · rw [ite_eq_right hK] at hRes
          cases hOe : (do
            let oep0 ← stepImpSkipOpenName raw (ents.getD oeI default).payloadOff
            let oep1 ← stepImpMatchChunk raw oep0 42 1
            let oep2 ← stepImpSkipWs raw oep1
            let oep3 ← stepImpMatchChunk raw oep2 44 1
            let oep4 ← stepImpSkipWs raw oep3
            let oep5 ← stepImpMatchChunk raw oep4 42 1
            let oep6 ← stepImpSkipWs raw oep5
            let oep7 ← stepImpMatchChunk raw oep6 44 1
            let (ecId, oep8) ← stepImpParseRef raw oep7
            let oep9 ← stepImpSkipWs raw oep8
            let oep10 ← stepImpMatchChunk raw oep9 44 1
            let (oeb, _) ← stepImpParseBool raw oep10
            some (ecId, oeb)) with
          | none => rw [hOe] at hRes; cases hRes
          | some pOe =>
            rcases pOe with ⟨ecId, oeb⟩
            rw [hOe] at hRes; dsimp only at hRes
            by_cases hCap : st.edges.length ≥ caps.capEdges
            · simp [hCap] at hRes
            · simp only [hCap, ↓reduceIte] at hRes
              cases hEc : stepImpParseEdgeCurvePure raw ents ecId with
              | none => rw [hEc] at hRes; cases hRes
              | some ed0 =>
                rw [hEc] at hRes; dsimp only at hRes
                cases hW : stepImpSkipWs raw pAfter with
                | none => rw [hW] at hRes; cases hRes
                | some pNext =>
                  rw [hW] at hRes; dsimp only at hRes
                  by_cases hOob : pNext ≥ raw.length
                  · simp [hOob] at hRes
                  · simp only [hOob, ↓reduceIte] at hRes
                    by_cases hCom : (stepImpByteAt raw pNext == 44) = true
                    · simp only [hCom, ↓reduceIte] at hRes
                      have hSub := ih hRes
                      simp only [List.length_append, List.length_singleton] at hSub
                      exact ⟨hSub.1, hSub.2.1, hSub.2.2.1, hSub.2.2.2.1, hSub.2.2.2.2.1, by omega⟩
                    · simp only [hCom, Bool.false_eq_true, ↓reduceIte] at hRes
                      by_cases hCl : (stepImpByteAt raw pNext == 41) = true
                      · simp only [hCl, ↓reduceIte, StepImpRes.ok.injEq] at hRes
                        subst hRes; simp
                      · simp [hCl] at hRes

private theorem stepImpExtractBounds_preserves {raw : List UInt8} {ents : List StepImpEntModel}
    {caps : StepImpSceneCaps} {fuel bp nBnds nBnds' : Nat} {st st' : StepImpSceneOutModel}
    (hRes : stepImpExtractBoundsFuel raw ents caps fuel bp nBnds st = .ok (nBnds', st')) :
    st'.verts = st.verts ∧ st'.faces = st.faces ∧ st'.shells = st.shells ∧
    st'.solids = st.solids ∧ st'.xforms = st.xforms ∧ st.edges.length ≤ st'.edges.length := by
  induction fuel generalizing bp nBnds st with
  | zero => simp [stepImpExtractBoundsFuel] at hRes
  | succ fuel ih =>
    unfold stepImpExtractBoundsFuel at hRes
    cases hR : stepImpParseRef raw bp with
    | none => rw [hR] at hRes; cases hRes
    | some pair =>
      rcases pair with ⟨bId, pAfter⟩
      rw [hR] at hRes; dsimp only at hRes
      cases hF : stepImpFindEntity ents bId with
      | none => rw [hF] at hRes; cases hRes
      | some bi =>
        rw [hF] at hRes; dsimp only at hRes
        by_cases hBK : ((ents.getD bi default).kind != stepImpKFaceOuterBound &&
            (ents.getD bi default).kind != stepImpKFaceBound) = true
        · rw [ite_eq_left hBK] at hRes; cases hRes
        · rw [ite_eq_right hBK] at hRes
          cases hLp : (stepImpSkipOpenName raw (ents.getD bi default).payloadOff >>=
              stepImpParseRef raw) with
          | none => rw [hLp] at hRes; cases hRes
          | some lpPair =>
            rcases lpPair with ⟨lpId, _⟩
            rw [hLp] at hRes; dsimp only at hRes
            cases hLpF : stepImpFindEntity ents lpId with
            | none => rw [hLpF] at hRes; cases hRes
            | some lpI =>
              rw [hLpF] at hRes; dsimp only at hRes
              have hStep : ∀ st1,
                  (if (ents.getD lpI default).kind == stepImpKEdgeLoop then
                    match (stepImpSkipOpenName raw (ents.getD lpI default).payloadOff >>=
                      fun p => stepImpMatchChunk raw p 40 1) with
                    | none => StepImpRes.errSyntax
                    | some elP =>
                      stepImpExtractLoopEdgesFuel raw ents caps (raw.length - elP + 1) elP st
                   else .ok st) = .ok st1 →
                  st1.verts = st.verts ∧ st1.faces = st.faces ∧ st1.shells = st.shells ∧
                  st1.solids = st.solids ∧ st1.xforms = st.xforms ∧
                  st.edges.length ≤ st1.edges.length := by
                intro st1 h1
                by_cases hEl : ((ents.getD lpI default).kind == stepImpKEdgeLoop) = true
                · simp only [hEl, ↓reduceIte] at h1
                  cases hElP : (stepImpSkipOpenName raw (ents.getD lpI default).payloadOff >>=
                      fun p => stepImpMatchChunk raw p 40 1) with
                  | none => rw [hElP] at h1; cases h1
                  | some elP =>
                    rw [hElP] at h1; dsimp only at h1
                    exact stepImpExtractLoopEdges_preserves h1
                · simp only [hEl, Bool.false_eq_true, ↓reduceIte, StepImpRes.ok.injEq] at h1
                  subst h1; exact ⟨rfl, rfl, rfl, rfl, rfl, Nat.le_refl _⟩
              split at hRes
              · cases hRes
              · cases hRes
              · rename_i st1 hStRes
                have hP1 := hStep st1 hStRes
                cases hW : stepImpSkipWs raw pAfter with
                | none => rw [hW] at hRes; cases hRes
                | some pNext =>
                  rw [hW] at hRes; dsimp only at hRes
                  by_cases hOob : pNext ≥ raw.length
                  · simp [hOob] at hRes
                  · simp only [hOob, ↓reduceIte] at hRes
                    by_cases hCom : (stepImpByteAt raw pNext == 44) = true
                    · simp only [hCom, ↓reduceIte] at hRes
                      have hP2 := ih hRes
                      exact ⟨hP2.1.trans hP1.1, hP2.2.1.trans hP1.2.1,
                        hP2.2.2.1.trans hP1.2.2.1, hP2.2.2.2.1.trans hP1.2.2.2.1,
                        hP2.2.2.2.2.1.trans hP1.2.2.2.2.1, Nat.le_trans hP1.2.2.2.2.2 hP2.2.2.2.2.2⟩
                    · simp only [hCom, Bool.false_eq_true, ↓reduceIte] at hRes
                      by_cases hCl : (stepImpByteAt raw pNext == 41) = true
                      · simp only [hCl, ↓reduceIte, StepImpRes.ok.injEq, Prod.mk.injEq] at hRes
                        rcases hRes with ⟨_, rfl⟩; exact hP1
                      · simp [hCl] at hRes

private theorem stepImpExtractFace_sound {raw : List UInt8} {ents : List StepImpEntModel}
    {caps : StepImpSceneCaps} {afId shIdx : Nat} {st st' : StepImpSceneOutModel}
    (hVal : StepImpSceneValid raw ents st)
    (hRes : stepImpExtractFacePure raw ents caps afId shIdx st = .ok st') :
    StepImpSceneValid raw ents st' ∧
    st.edges.length ≤ st'.edges.length ∧ st.faces.length ≤ st'.faces.length ∧
    st'.shells = st.shells ∧ st'.solids = st.solids := by
  unfold stepImpExtractFacePure at hRes
  cases hF : stepImpFindEntity ents afId with
  | none => rw [hF] at hRes; cases hRes
  | some afI =>
    rw [hF] at hRes; dsimp only at hRes
    by_cases hKNe : ((ents.getD afI default).kind != stepImpKAdvancedFace) = true
    · rw [ite_eq_left hKNe] at hRes; cases hRes
    · rw [ite_eq_right hKNe] at hRes
      have hKind : (ents.getD afI default).kind = stepImpKAdvancedFace := by
        by_cases h : (ents.getD afI default).kind = stepImpKAdvancedFace
        · exact h
        · exact absurd (bne_iff_ne.mpr h) hKNe
      by_cases hCap : st.faces.length ≥ caps.capFaces
      · simp [hCap] at hRes
      · simp only [hCap, ↓reduceIte] at hRes
        cases hParse : (do
          let p0 ← stepImpSkipOpenName raw (ents.getD afI default).payloadOff
          if p0 ≥ raw.length || stepImpByteAt raw p0 != 40 then none
          let bndEnd ← stepImpSkipParens raw p0
          let p1 ← stepImpSkipWs raw bndEnd
          let p2 ← stepImpMatchChunk raw p1 44 1
          let (surfId, p3) ← stepImpParseRef raw p2
          let p4 ← stepImpSkipWs raw p3
          let p5 ← stepImpMatchChunk raw p4 44 1
          let (ss, p6) ← stepImpParseBool raw p5
          let p7 ← stepImpSkipWs raw p6
          let _ ← stepImpMatchChunk raw p7 41 1
          let surf ← stepImpParseSurfPure raw ents surfId
          some (p0 + 1, ss, surf)) with
        | none => rw [hParse] at hRes; cases hRes
        | some tri =>
          rcases tri with ⟨bp, ss, surf⟩
          rw [hParse] at hRes; dsimp only at hRes
          have hSsLe : ss ≤ 1 := by
            obtain ⟨p0, _, h1⟩ := opt_bind_eq_some hParse
            by_cases hBad0 : (decide (p0 ≥ raw.length) || stepImpByteAt raw p0 != 40) = true
            · simp [hBad0] at h1
            · simp only [hBad0, Bool.false_eq_true, ↓reduceIte] at h1
              obtain ⟨_, _, h2⟩ := opt_bind_eq_some h1
              obtain ⟨_, _, h3⟩ := opt_bind_eq_some h2
              obtain ⟨_, _, h4⟩ := opt_bind_eq_some h3
              obtain ⟨⟨_, _⟩, _, h5⟩ := opt_bind_eq_some h4
              obtain ⟨_, _, h6⟩ := opt_bind_eq_some h5
              obtain ⟨_, _, h7⟩ := opt_bind_eq_some h6
              obtain ⟨⟨b7, _⟩, hb7, h8⟩ := opt_bind_eq_some h7
              obtain ⟨_, _, h9⟩ := opt_bind_eq_some h8
              obtain ⟨_, _, h10⟩ := opt_bind_eq_some h9
              obtain ⟨_, _, h11⟩ := opt_bind_eq_some h10
              simp only [Option.some.injEq, Prod.mk.injEq] at h11
              rcases h11 with ⟨_, rfl, _⟩
              exact stepImpParseBool_le1 hb7
          cases hB : stepImpExtractBoundsFuel raw ents caps (raw.length - bp + 1) bp 0 st with
          | errCap => rw [hB] at hRes; cases hRes
          | errSyntax => rw [hB] at hRes; cases hRes
          | ok pair =>
            rcases pair with ⟨nBnds, st1⟩
            rw [hB] at hRes; simp only [StepImpRes.ok.injEq] at hRes
            subst hRes
            have hP := stepImpExtractBounds_preserves hB
            rcases hVal with ⟨hIdx, hV, hFc, hSh, hSol, hXf⟩
            refine ⟨⟨hIdx, ?_, ?_, ?_, ?_, ?_⟩, hP.2.2.2.2.2, by simp [hP.2.1],
              hP.2.2.1, hP.2.2.2.1⟩
            · simpa [hP.1] using hV
            · intro f hf
              simp only [List.mem_append, List.mem_singleton] at hf
              rcases hf with hfOld | rfl
              · rw [hP.2.1] at hfOld
                rcases hFc f hfOld with ⟨fi, h1, h2, h3, h4⟩
                exact ⟨fi, h1, h2, by dsimp only; omega, h4⟩
              · exact ⟨afI, hF, hKind, by dsimp only; omega, hSsLe⟩
            · intro sh hsh
              rw [hP.2.2.1] at hsh
              rcases hSh sh hsh with ⟨shi, h1, h2, h3, h4, h5⟩
              exact ⟨shi, h1, h2, by dsimp only; simp [hP.2.1]; omega, h4, h5⟩
            · simpa [hP.2.2.2.1, hP.2.2.1] using hSol
            · simpa [hP.2.2.2.2.1] using hXf

private theorem stepImpExtractShellFaces_sound {raw : List UInt8} {ents : List StepImpEntModel}
    {caps : StepImpSceneCaps} {nsh fuel pos : Nat} {st st' : StepImpSceneOutModel}
    (hVal : StepImpSceneValid raw ents st)
    (hRes : stepImpExtractShellFacesFuel raw ents caps nsh fuel pos st = .ok st') :
    StepImpSceneValid raw ents st' ∧ st.faces.length ≤ st'.faces.length ∧
    st'.shells = st.shells ∧ st'.solids = st.solids := by
  induction fuel generalizing pos st with
  | zero => simp [stepImpExtractShellFacesFuel] at hRes
  | succ fuel ih =>
    unfold stepImpExtractShellFacesFuel at hRes
    cases hR : stepImpParseRef raw pos with
    | none => rw [hR] at hRes; cases hRes
    | some pair =>
      rcases pair with ⟨afId, pAfter⟩
      rw [hR] at hRes; dsimp only at hRes
      cases hFc : stepImpExtractFacePure raw ents caps afId nsh st with
      | errCap => rw [hFc] at hRes; cases hRes
      | errSyntax => rw [hFc] at hRes; cases hRes
      | ok st1 =>
        rw [hFc] at hRes; dsimp only at hRes
        rcases stepImpExtractFace_sound hVal hFc with ⟨hV1, _, hFL1, hSh1, hSol1⟩
        cases hW : stepImpSkipWs raw pAfter with
        | none => rw [hW] at hRes; cases hRes
        | some pNext =>
          rw [hW] at hRes; dsimp only at hRes
          by_cases hOob : pNext ≥ raw.length
          · simp [hOob] at hRes
          · simp only [hOob, ↓reduceIte] at hRes
            by_cases hCom : (stepImpByteAt raw pNext == 44) = true
            · simp only [hCom, ↓reduceIte] at hRes
              rcases ih hV1 hRes with ⟨hV2, hFL2, hSh2, hSol2⟩
              exact ⟨hV2, Nat.le_trans hFL1 hFL2, hSh2.trans hSh1, hSol2.trans hSol1⟩
            · simp only [hCom, Bool.false_eq_true, ↓reduceIte] at hRes
              by_cases hCl : (stepImpByteAt raw pNext == 41) = true
              · simp only [hCl, ↓reduceIte, StepImpRes.ok.injEq] at hRes
                subst hRes; exact ⟨hV1, hFL1, hSh1, hSol1⟩
              · simp [hCl] at hRes

private theorem stepImpExtractShell_sound {raw : List UInt8} {ents : List StepImpEntModel}
    {caps : StepImpSceneCaps} {csId solIdx fvo : Nat} {st st' : StepImpSceneOutModel}
    (hVal : StepImpSceneValid raw ents st)
    (hRes : stepImpExtractShellPure raw ents caps csId solIdx fvo st = .ok st') :
    StepImpSceneValid raw ents st' ∧ st.shells.length ≤ st'.shells.length ∧
    st'.solids = st.solids := by
  unfold stepImpExtractShellPure at hRes
  cases hF : stepImpFindEntity ents csId with
  | none => rw [hF] at hRes; cases hRes
  | some csI =>
    rw [hF] at hRes; dsimp only at hRes
    by_cases hKNe : ((ents.getD csI default).kind != stepImpKClosedShell &&
        (ents.getD csI default).kind != stepImpKOpenShell) = true
    · rw [ite_eq_left hKNe] at hRes; cases hRes
    · rw [ite_eq_right hKNe] at hRes
      have hKind : (ents.getD csI default).kind = stepImpKClosedShell ∨
          (ents.getD csI default).kind = stepImpKOpenShell := by
        by_cases h1 : (ents.getD csI default).kind = stepImpKClosedShell
        · exact Or.inl h1
        · by_cases h2 : (ents.getD csI default).kind = stepImpKOpenShell
          · exact Or.inr h2
          · have hb : ((ents.getD csI default).kind != stepImpKClosedShell &&
                (ents.getD csI default).kind != stepImpKOpenShell) = true := by
              rw [bne_iff_ne.mpr h1, bne_iff_ne.mpr h2]; rfl
            exact absurd hb hKNe
      by_cases hCap : st.shells.length ≥ caps.capShells
      · simp [hCap] at hRes
      · simp only [hCap, ↓reduceIte] at hRes
        cases hP0 : (stepImpSkipOpenName raw (ents.getD csI default).payloadOff >>=
            fun p => stepImpMatchChunk raw p 40 1) with
        | none => rw [hP0] at hRes; cases hRes
        | some p0 =>
          rw [hP0] at hRes; dsimp only at hRes
          cases hSF : stepImpExtractShellFacesFuel raw ents caps st.shells.length
              (raw.length - p0 + 1) p0 st with
          | errCap => rw [hSF] at hRes; cases hRes
          | errSyntax => rw [hSF] at hRes; cases hRes
          | ok st1 =>
            rw [hSF] at hRes; simp only [StepImpRes.ok.injEq] at hRes
            subst hRes
            rcases stepImpExtractShellFaces_sound hVal hSF with ⟨hV1, hFL1, hSh1, hSol1⟩
            rcases hV1 with ⟨hIdx, hV, hFc, hSh, hSol, hXf⟩
            refine ⟨⟨hIdx, hV, hFc, ?_, ?_, hXf⟩, by simp [hSh1], hSol1⟩
            · intro sh hsh
              simp only [List.mem_append, List.mem_singleton] at hsh
              rcases hsh with hOld | rfl
              · exact hSh sh hOld
              · exact ⟨csI, hF, hKind, by dsimp only; omega, by dsimp only; omega,
                  by dsimp only; omega⟩
            · intro sol hsol
              rcases hSol sol hsol with ⟨si, h1, h2, h3, h4⟩
              exact ⟨si, h1, h2, by dsimp only; simp; omega, h4⟩

private theorem stepImpExtractVoids_sound {raw : List UInt8} {ents : List StepImpEntModel}
    {caps : StepImpSceneCaps} {nsol fuel sp : Nat} {st st' : StepImpSceneOutModel}
    (hVal : StepImpSceneValid raw ents st)
    (hRes : stepImpExtractVoidsFuel raw ents caps nsol fuel sp st = .ok st') :
    StepImpSceneValid raw ents st' ∧ st.shells.length ≤ st'.shells.length ∧
    st'.solids = st.solids := by
  induction fuel generalizing sp st with
  | zero => simp [stepImpExtractVoidsFuel] at hRes
  | succ fuel ih =>
    unfold stepImpExtractVoidsFuel at hRes
    cases hR : stepImpParseRef raw sp with
    | none => rw [hR] at hRes; cases hRes
    | some pair =>
      rcases pair with ⟨ocsId, pAfter⟩
      rw [hR] at hRes; dsimp only at hRes
      cases hF : stepImpFindEntity ents ocsId with
      | none => rw [hF] at hRes; cases hRes
      | some ocsI =>
        rw [hF] at hRes; dsimp only at hRes
        by_cases hK : ((ents.getD ocsI default).kind != stepImpKOrientedClosedShell) = true
        · rw [ite_eq_left hK] at hRes; cases hRes
        · rw [ite_eq_right hK] at hRes
          cases hOcs : (do
            let op0 ← stepImpSkipOpenName raw (ents.getD ocsI default).payloadOff
            let op1 ← stepImpMatchChunk raw op0 42 1
            let op2 ← stepImpSkipWs raw op1
            let op3 ← stepImpMatchChunk raw op2 44 1
            let (vcsId, op4) ← stepImpParseRef raw op3
            let op5 ← stepImpSkipWs raw op4
            let op6 ← stepImpMatchChunk raw op5 44 1
            let (ob, _) ← stepImpParseBool raw op6
            some (vcsId, 2 + ob)) with
          | none => rw [hOcs] at hRes; cases hRes
          | some pOcs =>
            rcases pOcs with ⟨vcsId, fvo⟩
            rw [hOcs] at hRes; dsimp only at hRes
            cases hSh : stepImpExtractShellPure raw ents caps vcsId nsol fvo st with
            | errCap => rw [hSh] at hRes; cases hRes
            | errSyntax => rw [hSh] at hRes; cases hRes
            | ok st1 =>
              rw [hSh] at hRes; dsimp only at hRes
              rcases stepImpExtractShell_sound hVal hSh with ⟨hV1, hSL1, hSol1⟩
              cases hW : stepImpSkipWs raw pAfter with
              | none => rw [hW] at hRes; cases hRes
              | some pNext =>
                rw [hW] at hRes; dsimp only at hRes
                by_cases hOob : pNext ≥ raw.length
                · simp [hOob] at hRes
                · simp only [hOob, ↓reduceIte] at hRes
                  by_cases hCom : (stepImpByteAt raw pNext == 44) = true
                  · simp only [hCom, ↓reduceIte] at hRes
                    rcases ih hV1 hRes with ⟨hV2, hSL2, hSol2⟩
                    exact ⟨hV2, Nat.le_trans hSL1 hSL2, hSol2.trans hSol1⟩
                  · simp only [hCom, Bool.false_eq_true, ↓reduceIte] at hRes
                    by_cases hCl : (stepImpByteAt raw pNext == 41) = true
                    · simp only [hCl, ↓reduceIte, StepImpRes.ok.injEq] at hRes
                      subst hRes; exact ⟨hV1, hSL1, hSol1⟩
                    · simp [hCl] at hRes

private theorem stepImpExtractSceneStep_sound {raw : List UInt8} {ents : List StepImpEntModel}
    {caps : StepImpSceneCaps} {idx : Nat} {st st' : StepImpSceneOutModel}
    (hIdxLt : idx < ents.length)
    (hVal : StepImpSceneValid raw ents st)
    (hRes : stepImpExtractSceneStep raw ents caps (ents.getD idx default) st = .ok st') :
    StepImpSceneValid raw ents st' := by
  have hFindSelf : stepImpFindEntity ents (ents.getD idx default).entityId = some idx :=
    (stepImpFindEntity_iff_mem hVal.1.2.2.1 _ _).mpr ⟨hIdxLt, rfl⟩
  dsimp only [stepImpExtractSceneStep] at hRes
  by_cases hVp : ((ents.getD idx default).kind == stepImpKVertexPoint) = true
  · simp only [hVp, ↓reduceIte] at hRes
    by_cases hCap : st.verts.length ≥ caps.capVerts
    · simp [hCap] at hRes
    · simp only [hCap, ↓reduceIte] at hRes
      cases hParse : (do
        let (cpId, _) ← stepImpSkipOpenName raw (ents.getD idx default).payloadOff >>=
          stepImpParseRef raw
        let cpI ← stepImpFindEntity ents cpId
        let cpE := ents.getD cpI default
        if cpE.kind != stepImpKCartesianPoint then none
        let pt ← stepImpParsePoint3Pure raw cpE.payloadOff
        some ({ entityId := (ents.getD idx default).entityId, cpId := cpId, pt := pt } :
          StepImpVertModel)) with
      | none => rw [hParse] at hRes; cases hRes
      | some v =>
        rw [hParse] at hRes; simp only [StepImpRes.ok.injEq] at hRes
        subst hRes
        obtain ⟨⟨cpId, _⟩, _, h1⟩ := opt_bind_eq_some hParse
        obtain ⟨cpI, h2, h3⟩ := opt_bind_eq_some h1
        have hVOk : (ents.getD cpI default).kind = stepImpKCartesianPoint ∧
            stepImpParsePoint3Pure raw (ents.getD cpI default).payloadOff = some v.pt ∧
            v.entityId = (ents.getD idx default).entityId ∧ v.cpId = cpId := by
          by_cases hKNe : ((ents.getD cpI default).kind != stepImpKCartesianPoint) = true
          · rw [ite_eq_left hKNe] at h3; cases h3
          · rw [ite_eq_right hKNe] at h3
            obtain ⟨pt, hPt, hEq⟩ := opt_bind_eq_some h3
            simp only [Option.some.injEq] at hEq
            subst hEq
            have hKCp : (ents.getD cpI default).kind = stepImpKCartesianPoint := by
              by_cases h : (ents.getD cpI default).kind = stepImpKCartesianPoint
              · exact h
              · exact absurd (bne_iff_ne.mpr h) hKNe
            exact ⟨hKCp, hPt, rfl, rfl⟩
        rcases hVal with ⟨hIdx, hV, hFc, hSh, hSol, hXf⟩
        refine ⟨hIdx, ?_, hFc, hSh, hSol, hXf⟩
        intro u hu
        simp only [List.mem_append, List.mem_singleton] at hu
        rcases hu with hOld | rfl
        · exact hV u hOld
        · exact ⟨idx, cpI, hVOk.2.2.1 ▸ hFindSelf, beq_iff_eq.mp hVp,
            hVOk.2.2.2 ▸ h2, hVOk.1, hVOk.2.1⟩
  · simp only [hVp, Bool.false_eq_true, ↓reduceIte] at hRes
    by_cases hSolK : ((ents.getD idx default).kind == stepImpKManifoldSolidBrep ||
        (ents.getD idx default).kind == stepImpKBrepWithVoids) = true
    · simp only [hSolK, ↓reduceIte] at hRes
      have hKindDisj : (ents.getD idx default).kind = stepImpKManifoldSolidBrep ∨
          (ents.getD idx default).kind = stepImpKBrepWithVoids := by
        rcases Bool.or_eq_true_iff.mp hSolK with h1 | h2
        · exact Or.inl (beq_iff_eq.mp h1)
        · exact Or.inr (beq_iff_eq.mp h2)
      by_cases hCap : st.solids.length ≥ caps.capSolids
      · simp [hCap] at hRes
      · simp only [hCap, ↓reduceIte] at hRes
        cases hOut : (stepImpSkipOpenName raw (ents.getD idx default).payloadOff >>=
            stepImpParseRef raw) with
        | none => rw [hOut] at hRes; cases hRes
        | some pair =>
          rcases pair with ⟨outerId, pAfter⟩
          rw [hOut] at hRes; dsimp only at hRes
          cases hSh1 : stepImpExtractShellPure raw ents caps outerId st.solids.length 1 st with
          | errCap => rw [hSh1] at hRes; cases hRes
          | errSyntax => rw [hSh1] at hRes; cases hRes
          | ok st1 =>
            rw [hSh1] at hRes; dsimp only at hRes
            rcases stepImpExtractShell_sound hVal hSh1 with ⟨hV1, hSL1, _⟩
            have hSt2 : ∀ st2,
                (if (ents.getD idx default).kind == stepImpKBrepWithVoids then
                  match (do
                    let sp0 ← stepImpSkipWs raw pAfter
                    let sp1 ← stepImpMatchChunk raw sp0 44 1
                    let sp2 ← stepImpSkipWs raw sp1
                    stepImpMatchChunk raw sp2 40 1) with
                  | none => StepImpRes.errSyntax
                  | some sp3 =>
                    stepImpExtractVoidsFuel raw ents caps st.solids.length
                      (raw.length - sp3 + 1) sp3 st1
                else .ok st1) = .ok st2 →
                StepImpSceneValid raw ents st2 ∧ st.shells.length ≤ st2.shells.length := by
              intro st2 h2
              by_cases hBwv : ((ents.getD idx default).kind == stepImpKBrepWithVoids) = true
              · simp only [hBwv, ↓reduceIte] at h2
                cases hSp : (do
                  let sp0 ← stepImpSkipWs raw pAfter
                  let sp1 ← stepImpMatchChunk raw sp0 44 1
                  let sp2 ← stepImpSkipWs raw sp1
                  stepImpMatchChunk raw sp2 40 1) with
                | none => rw [hSp] at h2; cases h2
                | some sp3 =>
                  rw [hSp] at h2; dsimp only at h2
                  rcases stepImpExtractVoids_sound hV1 h2 with ⟨hV2, hSL2, _⟩
                  exact ⟨hV2, Nat.le_trans hSL1 hSL2⟩
              · simp only [hBwv, Bool.false_eq_true, ↓reduceIte, StepImpRes.ok.injEq] at h2
                subst h2; exact ⟨hV1, hSL1⟩
            split at hRes
            · cases hRes
            · cases hRes
            · rename_i st2 hVRes
              simp only [StepImpRes.ok.injEq] at hRes
              subst hRes
              rcases hSt2 st2 hVRes with ⟨⟨hIdx, hV, hFc, hSh, hSol, hXf⟩, hSL2⟩
              refine ⟨hIdx, hV, hFc, hSh, ?_, hXf⟩
              intro sol hsol
              simp only [List.mem_append, List.mem_singleton] at hsol
              rcases hsol with hOld | rfl
              · exact hSol sol hOld
              · exact ⟨idx, hFindSelf, hKindDisj, by dsimp only; omega,
                  by dsimp only; split <;> omega⟩
    · simp only [hSolK, Bool.false_eq_true, ↓reduceIte] at hRes
      by_cases hOs : ((ents.getD idx default).kind == stepImpKOpenShell) = true
      · simp only [hOs, ↓reduceIte] at hRes
        exact (stepImpExtractShell_sound hVal hRes).1
      · simp only [hOs, Bool.false_eq_true, ↓reduceIte] at hRes
        by_cases hXfK : ((ents.getD idx default).kind == stepImpKItemDefinedXform) = true
        · simp only [hXfK, ↓reduceIte] at hRes
          by_cases hCap : st.xforms.length ≥ caps.capXforms
          · simp [hCap] at hRes
          · simp only [hCap, ↓reduceIte] at hRes
            cases hParse : (do
              let xp0 ← stepImpSkipOpenName raw (ents.getD idx default).payloadOff
              let xp1 ← stepImpSkipStr raw xp0
              let xp2 ← stepImpSkipWs raw xp1
              let xp3 ← stepImpMatchChunk raw xp2 44 1
              let (fromId, xp4) ← stepImpParseRef raw xp3
              let xp5 ← stepImpSkipWs raw xp4
              let xp6 ← stepImpMatchChunk raw xp5 44 1
              let (toId, _) ← stepImpParseRef raw xp6
              let fromAx ← stepImpParseAx2Pure raw ents fromId
              let toAx ← stepImpParseAx2Pure raw ents toId
              some ({ entityId := (ents.getD idx default).entityId,
                      fromId := fromId, toId := toId,
                      fromAx2 := fromAx, toAx2 := toAx } : StepImpXformModel)) with
            | none => rw [hParse] at hRes; cases hRes
            | some xf =>
              rw [hParse] at hRes; simp only [StepImpRes.ok.injEq] at hRes
              subst hRes
              obtain ⟨_, _, h1⟩ := opt_bind_eq_some hParse
              obtain ⟨_, _, h2⟩ := opt_bind_eq_some h1
              obtain ⟨_, _, h3⟩ := opt_bind_eq_some h2
              obtain ⟨_, _, h4⟩ := opt_bind_eq_some h3
              obtain ⟨⟨fid, _⟩, _, h5⟩ := opt_bind_eq_some h4
              obtain ⟨_, _, h6⟩ := opt_bind_eq_some h5
              obtain ⟨_, _, h7⟩ := opt_bind_eq_some h6
              obtain ⟨⟨tid, _⟩, _, h8⟩ := opt_bind_eq_some h7
              obtain ⟨fa, hFa, h9⟩ := opt_bind_eq_some h8
              obtain ⟨ta, hTa, h10⟩ := opt_bind_eq_some h9
              simp only [Option.some.injEq] at h10
              subst h10
              rcases hVal with ⟨hIdx, hV, hFc, hSh, hSol, hXf⟩
              refine ⟨hIdx, hV, hFc, hSh, hSol, ?_⟩
              intro x hx
              simp only [List.mem_append, List.mem_singleton] at hx
              rcases hx with hOld | rfl
              · exact hXf x hOld
              · exact ⟨idx, hFindSelf, beq_iff_eq.mp hXfK, hFa, hTa⟩
        · simp only [hXfK, Bool.false_eq_true, ↓reduceIte, StepImpRes.ok.injEq] at hRes
          subst hRes; exact hVal

private theorem stepImpExtractSceneLoop_sound {raw : List UInt8} {ents : List StepImpEntModel}
    {caps : StepImpSceneCaps} {n : Nat} {st st' : StepImpSceneOutModel}
    (hN : n ≤ ents.length) (hVal : StepImpSceneValid raw ents st)
    (hRes : stepImpExtractSceneLoop raw ents caps n st = .ok st') :
    StepImpSceneValid raw ents st' := by
  induction n generalizing st' with
  | zero =>
    simp only [stepImpExtractSceneLoop, StepImpRes.ok.injEq] at hRes
    subst hRes; exact hVal
  | succ n ih =>
    unfold stepImpExtractSceneLoop at hRes
    cases hPrev : stepImpExtractSceneLoop raw ents caps n st with
    | errCap => rw [hPrev] at hRes; cases hRes
    | errSyntax => rw [hPrev] at hRes; cases hRes
    | ok st1 =>
      rw [hPrev] at hRes; dsimp only at hRes
      exact stepImpExtractSceneStep_sound (by omega) (ih (by omega) hPrev) hRes

/-- **[HEADLINE MATH 4: Scene Extractor Soundness & Totality]**
Whenever `StepImpIndexValid raw ents` and `stepImpExtractScenePure raw ents caps = .ok out`,
the extracted scene satisfies `StepImpSceneValid raw ents out`. -/
public theorem stepImp_extract_scene_total_and_sound {raw : List UInt8}
    {ents : List StepImpEntModel} {caps : StepImpSceneCaps} {out : StepImpSceneOutModel}
    (hIdx : StepImpIndexValid raw ents)
    (hOk : stepImpExtractScenePure raw ents caps = .ok out) :
    StepImpSceneValid raw ents out := by
  unfold stepImpExtractScenePure at hOk
  split at hOk
  · cases hOk
  · have hEmpty : StepImpSceneValid raw ents stepImpEmptySceneOut :=
      ⟨hIdx, fun _ h => by simp [stepImpEmptySceneOut] at h,
        fun _ h => by simp [stepImpEmptySceneOut] at h,
        fun _ h => by simp [stepImpEmptySceneOut] at h,
        fun _ h => by simp [stepImpEmptySceneOut] at h,
        fun _ h => by simp [stepImpEmptySceneOut] at h⟩
    exact stepImpExtractSceneLoop_sound (Nat.le_refl _) hEmpty hOk

/-! ## 4. `StepExportV3` → `StepImport` Framing & Canonical Scene Round-Trip -/

/-- Both canonical AP214 Ed.3 (`false`) and AP242 (`true`) headers emitted by `StepExportV3`
pass `stepImpCheckFraming` and land at the exact start of `DATA;`. -/
public theorem stepImp_roundtrip_stepV3_header (isAp242 : Bool) :
    stepImpCheckFraming (stepV3HeaderBytes isAp242) =
      some (if isAp242 then 244 else 214) := by
  cases isAp242 <;> decide +kernel

/-- Concrete 15-entity AP214/AP242 STEP literal matching `StepExportV3` conventions
(`CARTESIAN_POINT`, `VERTEX_POINT`, `AXIS2_PLACEMENT_3D`, `PLANE`, `LINE`, `EDGE_CURVE`,
`ORIENTED_EDGE`, `EDGE_LOOP`, `FACE_OUTER_BOUND`, `ADVANCED_FACE`, `CLOSED_SHELL`,
`MANIFOLD_SOLID_BREP`). -/
public def stepImpCanonicalRoundtripBytes : List UInt8 :=
  stepV3AsciiBytes
    ("ISO-10303-21;\nHEADER;\nENDSEC;\nDATA;\n" ++
     "#1=CARTESIAN_POINT('',(1.250000,-2.500000,3.750000));\n" ++
     "#2=VERTEX_POINT('',#1);\n" ++
     "#3=DIRECTION('',(0.,0.,1.));\n" ++
     "#4=DIRECTION('',(1.,0.,0.));\n" ++
     "#5=AXIS2_PLACEMENT_3D('',#1,#3,#4);\n" ++
     "#6=PLANE('',#5);\n" ++
     "#7=VECTOR('',#4,2.500000);\n" ++
     "#8=LINE('',#1,#7);\n" ++
     "#9=EDGE_CURVE('',#2,#2,#8,.T.);\n" ++
     "#10=ORIENTED_EDGE('',*,*,#9,.T.);\n" ++
     "#11=EDGE_LOOP('',(#10));\n" ++
     "#12=FACE_OUTER_BOUND('',#11,.T.);\n" ++
     "#13=ADVANCED_FACE('',(#12),#6,.T.);\n" ++
     "#14=CLOSED_SHELL('',(#13));\n" ++
     "#15=MANIFOLD_SOLID_BREP('',#14);\n" ++
     "ENDSEC;\nEND-ISO-10303-21;\n")

public def stepImpCanonicalCaps : StepImpSceneCaps :=
  { capVerts := 4, capEdges := 4, capFaces := 4, capShells := 4, capSolids := 4, capXforms := 4 }

private def stepImpCanonicalCheckAux (raw : List UInt8) (caps : StepImpSceneCaps) : Bool :=
  match stepImpIndexEntitiesPure raw 32 with
  | .ok es =>
    es.length == 15 &&
    match stepImpExtractScenePure raw es caps with
    | .ok o =>
      o.verts.length == 1 && o.edges.length == 1 && o.faces.length == 1 &&
      o.shells.length == 1 && o.solids.length == 1 &&
      (o.verts.getD 0 default).pt == { xS6 := 1250000, yS6 := -2500000, zS6 := 3750000 }
    | _ => false
  | _ => false

private theorem stepImpCanonicalCheck_of_true {raw : List UInt8} {caps : StepImpSceneCaps}
    (hChk : stepImpCanonicalCheckAux raw caps = true) :
    ∃ ents out,
      stepImpIndexEntitiesPure raw 32 = .ok ents ∧
      stepImpExtractScenePure raw ents caps = .ok out ∧
      StepImpIndexValid raw ents ∧
      StepImpSceneValid raw ents out ∧
      ents.length = 15 ∧ out.verts.length = 1 ∧ out.edges.length = 1 ∧
      out.faces.length = 1 ∧ out.shells.length = 1 ∧ out.solids.length = 1 ∧
      (out.verts.getD 0 default).pt = { xS6 := 1250000, yS6 := -2500000, zS6 := 3750000 } := by
  unfold stepImpCanonicalCheckAux at hChk
  cases hI : stepImpIndexEntitiesPure raw 32 with
  | errCap => rw [hI] at hChk; cases hChk
  | errSyntax => rw [hI] at hChk; cases hChk
  | ok ents =>
    rw [hI] at hChk
    simp only [Bool.and_eq_true, beq_iff_eq] at hChk
    rcases hChk with ⟨hEL, hExt⟩
    cases hE : stepImpExtractScenePure raw ents caps with
    | errCap => rw [hE] at hExt; cases hExt
    | errSyntax => rw [hE] at hExt; cases hExt
    | ok out =>
      rw [hE] at hExt
      simp only [Bool.and_eq_true, beq_iff_eq] at hExt
      have hIV := (stepImp_index_entities_sound_and_total hI).1
      have hSV := stepImp_extract_scene_total_and_sound hIV hE
      exact ⟨ents, out, rfl, hE, hIV, hSV, hEL, hExt.1.1.1.1.1, hExt.1.1.1.1.2,
        hExt.1.1.1.2, hExt.1.1.2, hExt.1.2, hExt.2⟩

private theorem stepImpCanonicalCheck_eq :
    stepImpCanonicalCheckAux stepImpCanonicalRoundtripBytes stepImpCanonicalCaps = true := by
  decide +kernel

/-- **[HEADLINE MATH 5: Concrete 15-Entity Canonical Scene Round-Trip]**
Verifies `stepImpIndexEntitiesPure` and `stepImpExtractScenePure` on the concrete 15-entity
AP214/AP242 literal `stepImpCanonicalRoundtripBytes` (paired with `stepImp_roundtrip_stepV3_header`
for `StepExportV3` headers and `stepImp_parse_fixed_s6_roundtrip_stepV3` for `S6` reals). -/
public theorem stepImp_roundtrip_stepV3_canonical :
    ∃ ents out,
      stepImpIndexEntitiesPure stepImpCanonicalRoundtripBytes 32 = .ok ents ∧
      stepImpExtractScenePure stepImpCanonicalRoundtripBytes ents stepImpCanonicalCaps = .ok out ∧
      StepImpIndexValid stepImpCanonicalRoundtripBytes ents ∧
      StepImpSceneValid stepImpCanonicalRoundtripBytes ents out ∧
      ents.length = 15 ∧ out.verts.length = 1 ∧ out.edges.length = 1 ∧
      out.faces.length = 1 ∧ out.shells.length = 1 ∧ out.solids.length = 1 ∧
      (out.verts.getD 0 default).pt = { xS6 := 1250000, yS6 := -2500000, zS6 := 3750000 } :=
  stepImpCanonicalCheck_of_true stepImpCanonicalCheck_eq

#assert_std3 stepImpFindEntity_iff_mem
#assert_std3 stepImpInsertSorted_ok
#assert_std3 stepImpSkipParens_bounds
#assert_std3 stepImp_index_entities_sound_and_total
#assert_std3 stepImp_extract_scene_total_and_sound
#assert_std3 stepImp_roundtrip_stepV3_header
#assert_std3 stepImp_roundtrip_stepV3_canonical

end LeanQbe.T.Examples.BRep.Proofs
