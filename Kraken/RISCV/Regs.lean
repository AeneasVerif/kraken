module

public import Kraken.RISCV.Semantics

@[expose] public section

namespace Kraken.RISCV

namespace Reg

@[simp]
theorem toFin_inj {r₁ r₂ : Reg} : r₁.toFin = r₂.toFin ↔ r₁ = r₂ := by
  constructor
  · intro h
    have := congrArg ofFin h
    rwa [ofFin_toFin, ofFin_toFin] at this
  · intro h
    rw [h]

end Reg

namespace RegFile

@[ext]
theorem ext {w : Nat} {regs₁ regs₂ : RegFile w}
    (h : ∀ r : Reg, regs₁.get r = regs₂.get r) : regs₁ = regs₂ := by
  cases regs₁
  cases regs₂
  congr
  · exact h .x1
  · exact h .x2
  · exact h .x3
  · exact h .x4
  · exact h .x5
  · exact h .x6
  · exact h .x7
  · exact h .x8
  · exact h .x9
  · exact h .x10
  · exact h .x11
  · exact h .x12
  · exact h .x13
  · exact h .x14
  · exact h .x15
  · exact h .x16
  · exact h .x17
  · exact h .x18
  · exact h .x19
  · exact h .x20
  · exact h .x21
  · exact h .x22
  · exact h .x23
  · exact h .x24
  · exact h .x25
  · exact h .x26
  · exact h .x27
  · exact h .x28
  · exact h .x29
  · exact h .x30
  · exact h .x31

@[simp, grind =]
theorem get_x0 {w : Nat} (regs : RegFile w) : regs.get .x0 = 0#w := rfl

@[simp, grind =]
theorem set_x0 {w : Nat} (regs : RegFile w) (v : BitVec w) : regs.set .x0 v = regs := rfl

@[simp, grind =]
theorem get_set_same {w : Nat} (regs : RegFile w) {r : Reg} (hr : r ≠ .x0) (v : BitVec w) :
    (regs.set r v).get r = v := by
  cases r
  · exact absurd rfl hr
  all_goals rfl

@[simp, grind =]
theorem get_set_of_ne {w : Nat} (regs : RegFile w) {r₁ r₂ : Reg} (hne : r₁ ≠ r₂) (v : BitVec w) :
    (regs.set r₁ v).get r₂ = regs.get r₂ := by
  cases r₁ <;> cases r₂ <;> first | exact absurd rfl hne | rfl

@[grind =]
theorem get_set {w : Nat} (regs : RegFile w) (r₁ r₂ : Reg) (v : BitVec w) :
    (regs.set r₁ v).get r₂ = if r₁ = r₂ ∧ r₁ ≠ .x0 then v else regs.get r₂ := by
  by_cases h12 : r₁ = r₂
  · subst h12
    by_cases h0 : r₁ = .x0
    · subst h0
      simp
    · simp [h0]
  · simp [h12]

@[simp, grind =]
theorem set_set_same {w : Nat} (regs : RegFile w) (r : Reg) (v₁ v₂ : BitVec w) :
    (regs.set r v₁).set r v₂ = regs.set r v₂ := by
  ext r'
  by_cases h : r = r'
  · subst h
    by_cases h0 : r = .x0
    · subst h0; simp
    · simp [h0]
  · simp [h]

theorem set_set_comm {w : Nat} (regs : RegFile w) {r₁ r₂ : Reg} (hne : r₁ ≠ r₂)
    (v₁ v₂ : BitVec w) :
    (regs.set r₁ v₁).set r₂ v₂ = (regs.set r₂ v₂).set r₁ v₁ := by
  ext r'
  by_cases h1 : r₁ = r'
  · subst h1
    by_cases h0 : r₁ = .x0
    · subst h0; simp
    · simp [hne.symm, h0]
  · by_cases h2 : r₂ = r'
    · subst h2
      by_cases h0 : r₂ = .x0
      · subst h0; simp
      · simp [h1, h0]
    · simp [h1, h2]

@[simp, grind =]
theorem set_get_self {w : Nat} (regs : RegFile w) (r : Reg) :
    regs.set r (regs.get r) = regs := by
  ext r'
  by_cases h : r = r'
  · subst h
    by_cases h0 : r = .x0
    · subst h0; simp
    · simp [h0]
  · simp [h]

end RegFile

/-- info: 'Kraken.RISCV.RegFile.get_x0' does not depend on any axioms -/
#guard_msgs in #print axioms RegFile.get_x0

/-- info: 'Kraken.RISCV.RegFile.set_x0' does not depend on any axioms -/
#guard_msgs in #print axioms RegFile.set_x0

/-- info: 'Kraken.RISCV.RegFile.get_set_same' does not depend on any axioms -/
#guard_msgs in #print axioms RegFile.get_set_same

/-- info: 'Kraken.RISCV.RegFile.get_set_of_ne' does not depend on any axioms -/
#guard_msgs in #print axioms RegFile.get_set_of_ne

/-- info: 'Kraken.RISCV.RegFile.get_set' depends on axioms: [propext] -/
#guard_msgs in #print axioms RegFile.get_set

/-- info: 'Kraken.RISCV.RegFile.set_set_same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms RegFile.set_set_same

/-- info: 'Kraken.RISCV.RegFile.set_set_comm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms RegFile.set_set_comm

/-- info: 'Kraken.RISCV.RegFile.set_get_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms RegFile.set_get_self

end Kraken.RISCV
