/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.FastInterp.Instr

/-!
# Shared Bytecode Code-Slice Helpers (`LeanQbe.T.FastInterp.CodeLemmas`)

Provides contiguous `Array Instr` slice predicates and structural split/join lemmas
(`CodeSliceAt`, `codeSliceAt_*`) used by `EnvRelLemmas`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.FastInterp

/-- `code` contains `xs` contiguously starting at `pc`. -/
@[expose] def CodeSliceAt (code : Array Instr) (pc : Nat) (xs : List Instr) : Prop :=
  pc + xs.length ≤ code.size ∧ ∀ (i : Nat), i < xs.length → code[pc + i]? = xs[i]?

theorem codeSliceAt_nil (code : Array Instr) (pc : Nat) (h : pc ≤ code.size) :
    CodeSliceAt code pc [] :=
  ⟨by simpa using h, fun _ hi => by simp at hi⟩

theorem codeSliceAt_singleton_get {code : Array Instr} {pc : Nat} {x : Instr}
    (h : CodeSliceAt code pc [x]) : code[pc]? = some x := by
  have h0 := h.2 0 (by simp)
  simpa using h0

theorem codeSliceAt_append_left {code : Array Instr} {pc : Nat} {xs ys : List Instr}
    (h : CodeSliceAt code pc (xs ++ ys)) : CodeSliceAt code pc xs := by
  refine ⟨by have := h.1; simp only [List.length_append] at this; omega, fun i hi => ?_⟩
  have hi' : i < (xs ++ ys).length := by simp only [List.length_append]; omega
  have hget := h.2 i hi'
  rw [List.getElem?_append_left hi] at hget
  exact hget

theorem codeSliceAt_append_right {code : Array Instr} {pc : Nat} {xs ys : List Instr}
    (h : CodeSliceAt code pc (xs ++ ys)) : CodeSliceAt code (pc + xs.length) ys := by
  refine ⟨by have := h.1; simp only [List.length_append] at this; omega, fun i hi => ?_⟩
  have hi' : xs.length + i < (xs ++ ys).length := by simp only [List.length_append]; omega
  have hget := h.2 (xs.length + i) hi'
  rw [List.getElem?_append_right (Nat.le_add_right xs.length i)] at hget
  simp only [Nat.add_sub_cancel_left] at hget
  simpa [Nat.add_assoc] using hget

theorem codeSliceAt_of_append {code : Array Instr} {pc : Nat} {xs ys : List Instr}
    (h1 : CodeSliceAt code pc xs) (h2 : CodeSliceAt code (pc + xs.length) ys) :
    CodeSliceAt code pc (xs ++ ys) := by
  refine ⟨by have := h2.1; simp only [List.length_append]; omega, fun i hi => ?_⟩
  by_cases hix : i < xs.length
  · rw [List.getElem?_append_left hix]
    exact h1.2 i hix
  · have hge : xs.length ≤ i := Nat.le_of_not_lt hix
    have hj : i - xs.length < ys.length := by
      simp only [List.length_append] at hi; omega
    have hget := h2.2 (i - xs.length) hj
    rw [show pc + xs.length + (i - xs.length) = pc + i by omega] at hget
    rw [List.getElem?_append_right hge]
    exact hget

theorem codeSliceAt_array_append_left {a b : Array Instr} {pc : Nat} {xs : List Instr}
    (h : CodeSliceAt a pc xs) : CodeSliceAt (a ++ b) pc xs := by
  refine ⟨by have := h.1; simp only [Array.size_append]; omega, fun i hi => ?_⟩
  have hlt : pc + i < a.size := by have := h.1; omega
  rw [Array.getElem?_append_left hlt]
  exact h.2 i hi

end LeanQbe.T.FastInterp
