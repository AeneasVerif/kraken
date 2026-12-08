module

public import KrakenSDM.Encodable

/-!
# EVEX memory operands against legacy ones

`memFieldsN` (an EVEX memory operand, whose 8-bit displacement is compressed) differs from
`memFields` only in the `mod` field and the displacement bytes: the same operands encode, with the
same `r/m`, `REX.B` and `REX.X` (`memFieldsN_some`, `memFieldsN_none`), and with 32-bit displacements
the two agree (`memFieldsN_true`). The lemmas about `memFields` carry over through these.
-/

@[expose] public section

namespace KrakenSDM.Spec

theorem dispFieldsN_true (nb n : Nat) (d : Int) : dispFieldsN nb true n d = dispFields nb true d := by
  simp [dispFieldsN, dispFields]

theorem dispFieldsN_bounds (nb : Nat) (wide : Bool) (n : Nat) (d : Int) :
    (dispFieldsN nb wide n d).1 < 3 ∧ (dispFieldsN nb wide n d).2.length ≤ 4 := by
  simp only [dispFieldsN]
  split
  · simp
  · split <;> simp [leBytes]

/-- An operand without a base has no compressed displacement: EVEX and legacy forms encode it alike. -/
theorem memFieldsN_noBase (val : Val) (wide : Bool) (n : Nat) (m : AddrExpr) (hb : m.base = none) :
    memFieldsN val wide n m = memFields val wide m := by
  obtain ⟨base, idx, disp⟩ := m
  simp only at hb; subst hb
  simp only [memFieldsN, memFields]

/-- The fields `noBaseFields` gives: `mod = 00`, `r/m = 100`, no REX.B, and a SIB byte with a
32-bit displacement. -/
theorem noBaseFields_spec (d : Int) (idx : Option AddrIndex) (mod rm b x : Nat) (t : List UInt8)
    (h : noBaseFields d idx = some (mod, rm, b, x, t)) :
    mod = 0 ∧ rm = 4 ∧ b = 0 ∧ x ≤ 1 ∧ t.length = 5 := by
  rcases idx with _ | ⟨i, sc⟩
  · simp only [noBaseFields, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h
    simp [leBytes]
  · simp only [noBaseFields] at h
    split at h
    · cases h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h
      have hi : i.num < 16 := by cases i <;> decide
      exact ⟨rfl, rfl, rfl, by omega, by simp [leBytes]⟩

/-- `memFields` of an operand without a base is `noBaseFields` of its displacement's value. -/
theorem memFields_noBase (val : Val) (wide : Bool) (m : AddrExpr) (hb : m.base = none)
    (r : Nat × Nat × Nat × Nat × List UInt8) (h : memFields val wide m = some r) :
    ∃ d, val m.disp = some d ∧ fitsSigned 32 d.toInt = true ∧ noBaseFields d.toInt m.idx = some r := by
  obtain ⟨base, idx, disp⟩ := m
  simp only at hb ⊢; subst hb
  simp only [memFields] at h
  cases hv : val disp with
  | none => simp [hv] at h
  | some d =>
    cases hf : fitsSigned 32 d.toInt
    · simp [hv, hf, guard, failure] at h
    · simp only [hv, hf, guard, Option.bind_eq_bind, Option.bind_some, ite_true, Option.pure_def] at h
      exact ⟨d, rfl, hf, h⟩

/-- The fields of an operand without a base: `mod = 00`, `r/m = 100`, no REX.B, and 5 bytes of
SIB byte and displacement. -/
theorem memFields_noBase_spec (val : Val) (wide : Bool) (m : AddrExpr) (hb : m.base = none)
    (mod rm b x : Nat) (t : List UInt8) (h : memFields val wide m = some (mod, rm, b, x, t)) :
    mod = 0 ∧ rm = 4 ∧ b = 0 ∧ x ≤ 1 ∧ t.length = 5 := by
  obtain ⟨d, -, -, hn⟩ := memFields_noBase val wide m hb _ h
  exact noBaseFields_spec _ _ mod rm b x t hn

/-- With 32-bit displacements, an EVEX memory operand is encoded as a legacy one. -/
theorem memFieldsN_true (val : Val) (n : Nat) (m : AddrExpr) : memFieldsN val true n m = memFields val true m := by
  simp only [memFieldsN, memFields, dispFieldsN_true]

theorem memFieldsN_none (val : Val) (wide : Bool) (n : Nat) (m : AddrExpr) :
    memFieldsN val wide n m = none ↔ memFields val wide m = none := by
  obtain ⟨base, idx, disp⟩ := m
  cases hv : val disp
  · simp [memFieldsN, memFields, hv]
  rename_i d
  by_cases hf : fitsSigned 32 d.toInt = true
  · rcases base with _ | bb | _
    · simp [memFieldsN, memFields, hv, guard, failure]
    · rcases idx with _ | ⟨i, sc⟩
      · by_cases h4 : bb.num % 8 = 4 <;> simp [memFieldsN, memFields, hv, hf, guard, failure, h4]
      · by_cases hi : (i != Reg64.rsp) = true <;> simp [memFieldsN, memFields, hv, hf, guard, failure, hi]
    · rcases idx with _ | _ <;> simp [memFieldsN, memFields, hv, hf, guard, failure]
  · simp [memFieldsN, memFields, hv, hf, guard, failure]

/-- An EVEX memory operand has the `r/m`, `REX.B` and `REX.X` of the legacy one, a `mod` below 3,
and at most 5 bytes of SIB byte and displacement. -/
theorem memFieldsN_some (val : Val) (wide : Bool) (n : Nat) (m : AddrExpr) (mod rm b x : Nat) (t : List UInt8)
    (h : memFieldsN val wide n m = some (mod, rm, b, x, t)) :
    ∃ mod' t', memFields val wide m = some (mod', rm, b, x, t') ∧ mod < 3 ∧ t.length ≤ 5 := by
  by_cases hb : m.base = none
  · rw [memFieldsN_noBase val wide n m hb] at h
    obtain ⟨h0, -, -, -, ht⟩ := memFields_noBase_spec val wide m hb mod rm b x t h
    exact ⟨mod, t, h, by omega, by omega⟩
  obtain ⟨base, idx, disp⟩ := m
  cases hv : val disp
  · simp [memFieldsN, hv] at h
  rename_i d
  by_cases hf : fitsSigned 32 d.toInt = true
  · rcases base with _ | bb | _
    · exact absurd rfl hb
    · have hdn := dispFieldsN_bounds bb.num wide n d.toInt
      rcases idx with _ | ⟨i, sc⟩
      · by_cases h4 : bb.num % 8 = 4
        · simp [memFieldsN, hv, hf, guard, failure, h4] at h
          obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h
          refine ⟨_, _, by simp [memFields, hv, hf, guard, failure, h4]; exact ⟨rfl, rfl⟩, hdn.1, by simp; omega⟩
        · simp [memFieldsN, hv, hf, guard, failure, h4] at h
          obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h
          refine ⟨_, _, by simp [memFields, hv, hf, guard, failure, h4]; exact ⟨rfl, rfl⟩, hdn.1, by omega⟩
      · by_cases hi : (i != Reg64.rsp) = true
        · simp [memFieldsN, hv, hf, guard, failure, hi] at h
          obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h
          refine ⟨_, _, by simp [memFields, hv, hf, guard, failure, hi]; exact ⟨rfl, rfl⟩, hdn.1, by simp; omega⟩
        · simp [memFieldsN, hv, guard, failure, hi] at h
    · rcases idx with _ | _
      · simp [memFieldsN, hv, hf, guard, failure] at h
        obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h
        exact ⟨_, _, by simp [memFields, hv, hf, guard, failure]; exact ⟨rfl, rfl⟩, by omega, by simp [leBytes]⟩
      · simp [memFieldsN, hv, guard, failure] at h
  · simp [memFieldsN, hv, hf, guard, failure] at h

theorem memFieldsN_isSome (val : Val) (wide : Bool) (n : Nat) (m : AddrExpr) :
    (memFieldsN val wide n m).isSome = (memFields val wide m).isSome := by
  cases h : memFieldsN val wide n m with
  | none => rw [(memFieldsN_none val wide n m).mp h]
  | some r =>
    obtain ⟨mod, rm, b, x, t⟩ := r
    obtain ⟨_, _, h', -⟩ := memFieldsN_some val wide n m mod rm b x t h
    rw [h']; rfl

theorem memFieldsN_bx (val : Val) (wide : Bool) (n : Nat) (m : AddrExpr) :
    (memFieldsN val wide n m).map (fun (_, _, b, x, _) => (b, x)) =
      (memFields val wide m).map (fun (_, _, b, x, _) => (b, x)) := by
  cases h : memFieldsN val wide n m with
  | none => rw [(memFieldsN_none val wide n m).mp h]
  | some r =>
    obtain ⟨mod, rm, b, x, t⟩ := r
    obtain ⟨_, _, h', -⟩ := memFieldsN_some val wide n m mod rm b x t h
    rw [h']; rfl

end KrakenSDM.Spec
