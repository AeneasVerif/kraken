/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.Ref.Aig
public import LeanQbe.T.Examples.Cec.Ref.Miter
public import LeanQbe.T.Examples.Cec.Ref.Wire

/-!
# `O(N)` `ByteArray` Equivalence & `@[csimp]` Registration (`Cec.Model.WireFast`)

Proves unconditional equivalence (`<= std3`) between the `O(N)` `ByteArray`-indexed decoders
(`*BA` / `*Fast` in `Cec.Ref.Wire`) and the `List UInt8` specification decoders (`rd32LE`,
`rd32List`, `rdNatList`, `parseGates`, `parseOutPairs`, `parseCecProb`, `parseCeh2Payload`,
`parseCeh2OpsAux`, `parseCecHints`), and registers `@[csimp]` replacements for compiled code.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cec.Model

open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Cec.Ref

public section

/-! ## 1. `CEC2` Decoder Equivalences -/

/-- Exact equivalence between `O(1)` `rd32LEBA` and specification `rd32LE`. -/
theorem rd32LEBA_eq (ba : ByteArray) (pos : Nat) :
    rd32LEBA ba pos = rd32LE ba.data.toList pos := by
  unfold rd32LEBA rd32LE
  have hlen : ba.data.toList.length = ba.size := by
    rw [Array.length_toList, ByteArray.size_data]
  by_cases h : pos + 4 ≤ ba.size
  · simp only [h, ↓reduceDIte, hlen, ByteArray.getElem_eq_getElem_data, Array.getElem_toList]
  · simp only [h, ↓reduceDIte, hlen]

/-- Exact equivalence between `rd32ListBA` and specification `rd32List`. -/
theorem rd32ListBA_eq (ba : ByteArray) (k pos : Nat) (acc : Array UInt32) :
    rd32ListBA ba k pos acc = rd32List ba.data.toList k pos acc := by
  induction k generalizing pos acc with
  | zero => rfl
  | succ k ih =>
    unfold rd32ListBA rd32List
    rw [rd32LEBA_eq]
    cases rd32LE ba.data.toList pos with
    | none => rfl
    | some p => exact ih p.2 (acc.push p.1)

/-- Exact equivalence between `rdNatListBA` and specification `rdNatList`. -/
theorem rdNatListBA_eq (ba : ByteArray) (k pos : Nat) (acc : List Nat) :
    rdNatListBA ba k pos acc = rdNatList ba.data.toList k pos acc := by
  induction k generalizing pos acc with
  | zero => rfl
  | succ k ih =>
    unfold rdNatListBA rdNatList
    rw [rd32LEBA_eq]
    cases rd32LE ba.data.toList pos with
    | none => rfl
    | some p => exact ih p.2 (p.1.toNat :: acc)

/-- Exact equivalence between `parseGatesBA` and specification `parseGates`. -/
theorem parseGatesBA_eq (ba : ByteArray) (nPi total pos idx : Nat)
    (acc : Array (UInt32 × UInt32)) :
    parseGatesBA ba nPi total pos idx acc =
      parseGates ba.data.toList nPi total pos idx acc := by
  unfold parseGatesBA parseGates
  split
  · rw [rd32LEBA_eq]
    cases rd32LE ba.data.toList pos with
    | none => rfl
    | some p1 =>
      dsimp only
      rw [rd32LEBA_eq]
      cases rd32LE ba.data.toList p1.2 with
      | none => rfl
      | some p2 =>
        dsimp only
        split
        · exact parseGatesBA_eq ba nPi total p2.2 (idx + 1) (acc.push (p1.1, p2.1))
        · rfl
  · rfl
termination_by total - idx

/-- Exact equivalence between `parseOutPairsBA` and specification `parseOutPairs`. -/
theorem parseOutPairsBA_eq (ba : ByteArray) (origLen k pos : Nat)
    (acc : List (UInt32 × UInt32)) :
    parseOutPairsBA ba origLen k pos acc =
      parseOutPairs ba.data.toList origLen k pos acc := by
  induction k generalizing pos acc with
  | zero => rfl
  | succ k ih =>
    unfold parseOutPairsBA parseOutPairs
    rw [rd32LEBA_eq]
    cases rd32LE ba.data.toList pos with
    | none => rfl
    | some p1 =>
      dsimp only
      rw [rd32LEBA_eq]
      cases rd32LE ba.data.toList p1.2 with
      | none => rfl
      | some p2 =>
        dsimp only
        split
        · exact ih p2.2 ((p1.1, p2.1) :: acc)
        · rfl

/-- Exact equivalence between `parseCecProbBA` and specification `parseCecProb`. -/
theorem parseCecProbBA_eq (ba : ByteArray) :
    parseCecProbBA ba = parseCecProb ba.data.toList := by
  unfold parseCecProbBA parseCecProb
  rw [rd32ListBA_eq]
  cases rd32List ba.data.toList 5 0 #[] with
  | none => rfl
  | some p0 =>
    dsimp only
    split
    · rw [parseGatesBA_eq]
      cases parseGates ba.data.toList (p0.1.getD 2 0).toNat (p0.1.getD 3 0).toNat p0.2 0 #[] with
      | none => rfl
      | some p1 =>
        dsimp only
        rw [parseOutPairsBA_eq]
        cases parseOutPairs ba.data.toList
            ((p0.1.getD 2 0).toNat + 1 + (p0.1.getD 3 0).toNat)
            (p0.1.getD 4 0).toNat p1.2 [] with
        | none => rfl
        | some p2 =>
          dsimp only
          have hlen : ba.data.toList.length = ba.size := by
            rw [Array.length_toList, ByteArray.size_data]
          rw [hlen]
    · rfl

/-! ## 2. `CEH2` Slice-Based Payload & Stream Equivalences -/

private theorem slice_length (ba : ByteArray) (start len : Nat)
    (hbd : start + len ≤ ba.size) :
    ((ba.data.toList.drop start).take len).length = len := by
  have hlen : ba.data.toList.length = ba.size := by
    rw [Array.length_toList, ByteArray.size_data]
  rw [List.length_take, List.length_drop, hlen]
  omega

private theorem slice_getElem (ba : ByteArray) (start len j : Nat)
    (hbd : start + len ≤ ba.size) (hj : j < len) :
    ((ba.data.toList.drop start).take len)[j]'(by rw [slice_length ba start len hbd]; exact hj) =
      ba[start + j]'(by omega) := by
  have hlen : ba.data.toList.length = ba.size := by
    rw [Array.length_toList, ByteArray.size_data]
  rw [List.getElem_take, List.getElem_drop, ByteArray.getElem_eq_getElem_data, Array.getElem_toList]

private theorem rd32LE_none_of_lt {bs : List UInt8} {pos : Nat}
    (h : bs.length < pos + 4) : rd32LE bs pos = none := by
  unfold rd32LE
  split
  · omega
  · rfl

private theorem rd32List_none_of_lt {bs : List UInt8} {k pos : Nat} {acc : Array UInt32}
    (hk : 0 < k) (h : bs.length < pos + 4 * k) : rd32List bs k pos acc = none := by
  induction k generalizing pos acc with
  | zero => omega
  | succ k ih =>
    unfold rd32List
    cases h0 : rd32LE bs pos with
    | none => rfl
    | some p =>
      cases p with
      | mk w pos' =>
        unfold rd32LE at h0
        split at h0
        · next hlt =>
          simp only [Option.some.injEq, Prod.mk.injEq] at h0
          rcases h0 with ⟨_, rfl⟩
          cases k with
          | zero => omega
          | succ m => exact ih (by omega) (by omega)
        · simp at h0

private theorem rd32LEBA_slice (ba : ByteArray) (start len pos : Nat)
    (hbd : start + len ≤ ba.size) (hp : pos + 4 ≤ len) :
    ∃ w : UInt32,
      rd32LEBA ba (start + pos) = some (w, start + (pos + 4)) ∧
      rd32LE ((ba.data.toList.drop start).take len) pos = some (w, pos + 4) := by
  have hsl : ((ba.data.toList.drop start).take len).length = len :=
    slice_length ba start len hbd
  unfold rd32LEBA rd32LE
  have h1 : (start + pos) + 4 ≤ ba.size := by omega
  have h2 : pos + 4 ≤ ((ba.data.toList.drop start).take len).length := by rw [hsl]; exact hp
  simp only [h1, h2, ↓reduceDIte]
  have hb0 : ba[start + pos]'(by omega) =
      ((ba.data.toList.drop start).take len)[pos]'(by rw [hsl]; omega) :=
    (slice_getElem ba start len pos hbd (by omega)).symm
  have hb1 : ba[start + pos + 1]'(by omega) =
      ((ba.data.toList.drop start).take len)[pos + 1]'(by rw [hsl]; omega) := by
    simpa [Nat.add_assoc] using (slice_getElem ba start len (pos + 1) hbd (by omega)).symm
  have hb2 : ba[start + pos + 2]'(by omega) =
      ((ba.data.toList.drop start).take len)[pos + 2]'(by rw [hsl]; omega) := by
    simpa [Nat.add_assoc] using (slice_getElem ba start len (pos + 2) hbd (by omega)).symm
  have hb3 : ba[start + pos + 3]'(by omega) =
      ((ba.data.toList.drop start).take len)[pos + 3]'(by rw [hsl]; omega) := by
    simpa [Nat.add_assoc] using (slice_getElem ba start len (pos + 3) hbd (by omega)).symm
  refine ⟨_, ⟨rfl, ?_⟩⟩
  simp only [hb0, hb1, hb2, hb3]

private theorem rd32ListBA_slice (ba : ByteArray) (start len k pos : Nat)
    (acc : Array UInt32) (hbd : start + len ≤ ba.size) (hp : pos + 4 * k ≤ len) :
    ∃ arr : Array UInt32,
      rd32ListBA ba k (start + pos) acc = some (arr, start + (pos + 4 * k)) ∧
      rd32List ((ba.data.toList.drop start).take len) k pos acc = some (arr, pos + 4 * k) := by
  induction k generalizing pos acc with
  | zero => exact ⟨acc, rfl, rfl⟩
  | succ k ih =>
    obtain ⟨w, hwBA, hwList⟩ := rd32LEBA_slice ba start len pos hbd (by omega)
    obtain ⟨arr, hBA, hList⟩ := ih (pos + 4) (acc.push w) (by omega)
    refine ⟨arr, ?_, ?_⟩
    · unfold rd32ListBA
      rw [hwBA, show pos + 4 * (k + 1) = (pos + 4) + 4 * k by omega]
      exact hBA
    · unfold rd32List
      rw [hwList, show pos + 4 * (k + 1) = (pos + 4) + 4 * k by omega]
      exact hList

private theorem rdNatListBA_slice (ba : ByteArray) (start len k pos : Nat)
    (acc : List Nat) (hbd : start + len ≤ ba.size) (hp : pos + 4 * k ≤ len) :
    ∃ xs : List Nat,
      rdNatListBA ba k (start + pos) acc = some (xs, start + (pos + 4 * k)) ∧
      rdNatList ((ba.data.toList.drop start).take len) k pos acc = some (xs, pos + 4 * k) := by
  induction k generalizing pos acc with
  | zero => exact ⟨acc.reverse, rfl, rfl⟩
  | succ k ih =>
    obtain ⟨w, hwBA, hwList⟩ := rd32LEBA_slice ba start len pos hbd (by omega)
    obtain ⟨xs, hBA, hList⟩ := ih (pos + 4) (w.toNat :: acc) (by omega)
    refine ⟨xs, ?_, ?_⟩
    · unfold rdNatListBA
      rw [hwBA, show pos + 4 * (k + 1) = (pos + 4) + 4 * k by omega]
      exact hBA
    · unfold rdNatList
      rw [hwList, show pos + 4 * (k + 1) = (pos + 4) + 4 * k by omega]
      exact hList

private theorem guard_rd32LE {β : Type} (ba : ByteArray) (start len : Nat)
    (hbd : start + len ≤ ba.size) (fBA fL : UInt32 → Nat → Option β)
    (hf : 4 ≤ len → ∀ w, fBA w (start + 4) = fL w 4) :
    (if 4 ≤ len then
      match rd32LEBA ba start with | none => none | some (w, p) => fBA w p
    else none) =
      (match rd32LE ((ba.data.toList.drop start).take len) 0 with
      | none => none | some (w, p) => fL w p) := by
  by_cases h4 : 4 ≤ len
  · obtain ⟨w, h1, h2⟩ := rd32LEBA_slice ba start len 0 hbd (by omega)
    have h1' : rd32LEBA ba start = some (w, start + 4) := by simpa using h1
    simp only [h4, ↓reduceIte, h1', h2]
    exact hf h4 w
  · simp only [h4, ↓reduceIte]
    rw [rd32LE_none_of_lt (by rw [slice_length ba start len hbd]; omega)]

private theorem guard_rd32List {β : Type} (ba : ByteArray) (start len k c : Nat)
    (hc : c = 4 * k) (hk : 0 < k) (hbd : start + len ≤ ba.size)
    (fBA fL : Array UInt32 → Nat → Option β)
    (hf : c ≤ len → ∀ hdr, fBA hdr (start + c) = fL hdr c) :
    (if c ≤ len then
      match rd32ListBA ba k start #[] with | none => none | some (hdr, p) => fBA hdr p
    else none) =
      (match rd32List ((ba.data.toList.drop start).take len) k 0 #[] with
      | none => none | some (hdr, p) => fL hdr p) := by
  subst hc
  by_cases hck : 4 * k ≤ len
  · obtain ⟨hdr, h1, h2⟩ := rd32ListBA_slice ba start len k 0 #[] hbd (by omega)
    have h1' : rd32ListBA ba k start #[] = some (hdr, start + 4 * k) := by simpa using h1
    have h2' : rd32List ((ba.data.toList.drop start).take len) k 0 #[] = some (hdr, 4 * k) := by
      simpa using h2
    simp only [hck, ↓reduceIte, h1', h2']
    exact hf hck hdr
  · simp only [hck, ↓reduceIte]
    rw [rd32List_none_of_lt hk (by rw [slice_length ba start len hbd]; omega)]

private theorem step_rd32List {β : Type} (ba : ByteArray) (start len k pos : Nat)
    (hbd : start + len ≤ ba.size) (hp : pos + 4 * k ≤ len)
    (fBA fL : Array UInt32 → Nat → Option β)
    (hf : ∀ arr, fBA arr (start + (pos + 4 * k)) = fL arr (pos + 4 * k)) :
    (match rd32ListBA ba k (start + pos) #[] with | none => none | some (arr, p) => fBA arr p) =
      (match rd32List ((ba.data.toList.drop start).take len) k pos #[] with
      | none => none | some (arr, p) => fL arr p) := by
  obtain ⟨arr, h1, h2⟩ := rd32ListBA_slice ba start len k pos #[] hbd hp
  rw [h1, h2]; exact hf arr

private theorem step_rdNatList {β : Type} (ba : ByteArray) (start len k pos : Nat)
    (hbd : start + len ≤ ba.size) (hp : pos + 4 * k ≤ len)
    (fBA fL : List Nat → Nat → Option β)
    (hf : ∀ xs, fBA xs (start + (pos + 4 * k)) = fL xs (pos + 4 * k)) :
    (match rdNatListBA ba k (start + pos) [] with | none => none | some (xs, p) => fBA xs p) =
      (match rdNatList ((ba.data.toList.drop start).take len) k pos [] with
      | none => none | some (xs, p) => fL xs p) := by
  obtain ⟨xs, h1, h2⟩ := rdNatListBA_slice ba start len k pos [] hbd hp
  rw [h1, h2]; exact hf xs

private theorem ite_eq_pair {α : Type} (c : Prop) [Decidable c] {t1 e1 t2 e2 : α}
    (ht : t1 = t2) (he : e1 = e2) : (if c then t1 else e1) = (if c then t2 else e2) := by
  rw [ht, he]

/-- Exact equivalence between slice-based `parseCeh2PayloadBA` and `parseCeh2Payload`. -/
theorem parseCeh2PayloadBA_eq (tag : UInt32) (ba : ByteArray) (start len : Nat)
    (hbd : start + len ≤ ba.size) :
    parseCeh2PayloadBA tag ba start len =
      parseCeh2Payload tag ((ba.data.toList.drop start).take len) := by
  have hsl := slice_length ba start len hbd
  unfold parseCeh2PayloadBA parseCeh2Payload
  rw [ite_eq_left hbd]
  apply ite_eq_pair
  · rw [hsl]
    by_cases h4 : len = 4
    · subst h4
      obtain ⟨w, h1, h2⟩ := rd32LEBA_slice ba start 4 0 hbd (by omega)
      have h1' : rd32LEBA ba start = some (w, start + 4) := by simpa using h1
      simp [h1', h2]
    · simp [h4]
  apply ite_eq_pair
  · refine guard_rd32List ba start len 4 16 rfl (by decide) hbd _ _ fun _ hdr => ?_
    dsimp only; rw [hsl]; split
    · next hlen =>
      have := beq_iff_eq.mp hlen
      obtain ⟨cone, h1, h2⟩ := rdNatListBA_slice ba start len (hdr.getD 3 0).toNat 16 [] hbd
        (by omega)
      rw [h1, h2]
    · rfl
  apply ite_eq_pair
  · refine guard_rd32List ba start len 3 12 rfl (by decide) hbd _ _ fun _ hdr => ?_
    dsimp only; rw [hsl]; split
    · next hcond =>
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcond
      have := hcond.2
      refine step_rd32List ba start len _ 12 hbd (by omega) _ _ fun _ => ?_
      refine step_rd32List ba start len _ _ hbd (by omega) _ _ fun _ => ?_
      refine step_rdNatList ba start len _ _ hbd (by omega) _ _ fun _ => ?_
      refine step_rdNatList ba start len _ _ hbd (by omega) _ _ fun _ => ?_
      exact step_rdNatList ba start len _ _ hbd (by omega) _ _ fun _ => rfl
    · rfl
  apply ite_eq_pair
  · refine guard_rd32LE ba start len hbd _ _ fun _ n32 => ?_
    dsimp only; rw [hsl]; split
    · next hlen =>
      have := beq_iff_eq.mp hlen
      obtain ⟨xs, h1, h2⟩ := rdNatListBA_slice ba start len n32.toNat 4 [] hbd (by omega)
      rw [h1, h2]
    · rfl
  apply ite_eq_pair
  · refine guard_rd32LE ba start len hbd _ _ fun _ n32 => ?_
    dsimp only; rw [hsl]; split
    · next hlen =>
      have := beq_iff_eq.mp hlen
      obtain ⟨ws, h1, h2⟩ := rd32ListBA_slice ba start len n32.toNat 4 #[] hbd (by omega)
      rw [h1, h2]
    · rfl
  apply ite_eq_pair
  · refine guard_rd32List ba start len 5 20 rfl (by decide) hbd _ _ fun _ hdr => ?_
    dsimp only; rw [hsl]; split
    · next hcond =>
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcond
      have := hcond.2
      refine step_rdNatList ba start len _ 20 hbd (by omega) _ _ fun _ => ?_
      exact step_rdNatList ba start len _ _ hbd (by omega) _ _ fun _ => rfl
    · rfl
  apply ite_eq_pair
  · refine guard_rd32LE ba start len hbd _ _ fun _ n32 => ?_
    dsimp only; rw [hsl]; split
    · next hlen =>
      have := beq_iff_eq.mp hlen
      obtain ⟨xs, h1, h2⟩ := rdNatListBA_slice ba start len n32.toNat 4 [] hbd (by omega)
      rw [h1, h2]
    · rfl
  apply ite_eq_pair
  · refine guard_rd32List ba start len 5 20 rfl (by decide) hbd _ _ fun _ hdr => ?_
    dsimp only; rw [hsl]; split
    · next hcond =>
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcond
      have := hcond.2
      refine step_rd32List ba start len _ 20 hbd (by omega) _ _ fun _ => ?_
      refine step_rd32List ba start len _ _ hbd (by omega) _ _ fun _ => ?_
      refine step_rdNatList ba start len _ _ hbd (by omega) _ _ fun _ => ?_
      refine step_rdNatList ba start len _ _ hbd (by omega) _ _ fun _ => ?_
      refine step_rd32List ba start len _ _ hbd (by omega) _ _ fun _ => ?_
      refine step_rd32List ba start len _ _ hbd (by omega) _ _ fun _ => ?_
      exact step_rdNatList ba start len _ _ hbd (by omega) _ _ fun _ => rfl
    · rfl
  · rfl

/-- Exact equivalence between `parseCeh2OpsAuxBA` and specification `parseCeh2OpsAux`. -/
theorem parseCeh2OpsAuxBA_eq (ba : ByteArray) (k pos : Nat) (acc : List Ceh2Op) :
    parseCeh2OpsAuxBA ba k pos acc = parseCeh2OpsAux ba.data.toList k pos acc := by
  induction k generalizing pos acc with
  | zero => rfl
  | succ k ih =>
    unfold parseCeh2OpsAuxBA parseCeh2OpsAux
    rw [rd32LEBA_eq]
    cases rd32LE ba.data.toList pos with
    | none => rfl
    | some p1 =>
      dsimp only
      rw [rd32LEBA_eq]
      cases rd32LE ba.data.toList p1.2 with
      | none => rfl
      | some p2 =>
        dsimp only
        unfold rdBytesSlice
        have hlen : ba.data.toList.length = ba.size := by
          rw [Array.length_toList, ByteArray.size_data]
        rw [hlen]
        split
        · next hbd =>
          dsimp only
          rw [parseCeh2PayloadBA_eq p1.1 ba p2.2 p2.1.toNat hbd]
          cases parseCeh2Payload p1.1 ((ba.data.toList.drop p2.2).take p2.1.toNat) with
          | none => rfl
          | some op => exact ih (p2.2 + p2.1.toNat) (op :: acc)
        · rfl

/-- Exact equivalence between `parseCecHintsBA` and specification `parseCecHints`. -/
theorem parseCecHintsBA_eq (ba : ByteArray) :
    parseCecHintsBA ba = parseCecHints ba.data.toList := by
  unfold parseCecHintsBA parseCecHints
  rw [rd32LEBA_eq]
  cases rd32LE ba.data.toList 0 with
  | none => rfl
  | some p1 =>
    dsimp only
    split
    · rw [rd32LEBA_eq]
      cases rd32LE ba.data.toList p1.2 with
      | none => rfl
      | some p2 =>
        dsimp only
        rw [parseCeh2OpsAuxBA_eq]
        cases parseCeh2OpsAux ba.data.toList p2.1.toNat p2.2 [] with
        | none => rfl
        | some p3 =>
          dsimp only
          have hlen : ba.data.toList.length = ba.size := by
            rw [Array.length_toList, ByteArray.size_data]
          rw [hlen]
    · rfl

/-! ## 3. `@[csimp]` Compiler Replacements (`<= std3`) -/

/-- `@[csimp]` compiler replacement of `parseCecProb` with `O(N)` `parseCecProbFast`. -/
@[csimp] theorem parseCecProb_csimp : @parseCecProb = @parseCecProbFast := by
  funext bs
  simpa [parseCecProbFast, ByteArray.data, List.toList_toArray] using
    (parseCecProbBA_eq ⟨bs.toArray⟩).symm

/-- `@[csimp]` compiler replacement of `parseCecHints` with `O(N)` `parseCecHintsFast`. -/
@[csimp] theorem parseCecHints_csimp : @parseCecHints = @parseCecHintsFast := by
  funext bs
  simpa [parseCecHintsFast, ByteArray.data, List.toList_toArray] using
    (parseCecHintsBA_eq ⟨bs.toArray⟩).symm

/-- `@[csimp]` compiler replacement of `rd32List` with `O(N)` `rd32ListFast`. -/
@[csimp] theorem rd32List_csimp : @rd32List = @rd32ListFast := by
  funext bs k pos acc
  simpa [rd32ListFast, ByteArray.data, List.toList_toArray] using
    (rd32ListBA_eq ⟨bs.toArray⟩ k pos acc).symm

/-- `@[csimp]` compiler replacement of `rdNatList` with `O(N)` `rdNatListFast`. -/
@[csimp] theorem rdNatList_csimp : @rdNatList = @rdNatListFast := by
  funext bs k pos acc
  simpa [rdNatListFast, ByteArray.data, List.toList_toArray] using
    (rdNatListBA_eq ⟨bs.toArray⟩ k pos acc).symm

/-- `@[csimp]` compiler replacement of `parseGates` with `O(N)` `parseGatesFast`. -/
@[csimp] theorem parseGates_csimp : @parseGates = @parseGatesFast := by
  funext bs nPi total pos idx acc
  simpa [parseGatesFast, ByteArray.data, List.toList_toArray] using
    (parseGatesBA_eq ⟨bs.toArray⟩ nPi total pos idx acc).symm

/-- `@[csimp]` compiler replacement of `parseOutPairs` with `O(N)` `parseOutPairsFast`. -/
@[csimp] theorem parseOutPairs_csimp : @parseOutPairs = @parseOutPairsFast := by
  funext bs origLen k pos acc
  simpa [parseOutPairsFast, ByteArray.data, List.toList_toArray] using
    (parseOutPairsBA_eq ⟨bs.toArray⟩ origLen k pos acc).symm

/-- `@[csimp]` compiler replacement of `parseCeh2OpsAux` with `O(N)` `parseCeh2OpsAuxFast`. -/
@[csimp] theorem parseCeh2OpsAux_csimp : @parseCeh2OpsAux = @parseCeh2OpsAuxFast := by
  funext bs k pos acc
  simpa [parseCeh2OpsAuxFast, ByteArray.data, List.toList_toArray] using
    (parseCeh2OpsAuxBA_eq ⟨bs.toArray⟩ k pos acc).symm

end

end LeanQbe.T.Examples.Cec.Model
