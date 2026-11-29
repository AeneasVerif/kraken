module

import LeanQbe.T.Logic.FrameCalc.Std
meta import LeanQbe.T.Logic.FrameCalc.Std

/-!
# framecalc v2: spike S1, the shared-context monad (§3.3, rules 2–4)

1. A proc-level rule opens an `∃` mid-search; the witness flows into private unknowns.
2. A residual goal mentions the witness.
3. The same goal with caller-created `?bs`, `?F`: rule 4 fails and names the hypothesis.

Cases 1 and 2 run in `by` and `sym =>` mode with every proof checked by the Lean kernel (G1).
-/

set_option autoImplicit false
set_option framecalc.check true

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC

namespace FCMonadTest

-- 1. `region_open` (a `→` rule) opens `∃ bs` mid-search; `bytesSlice` carves from the witness.
theorem s1_open_by (m : Mem 64) (a : BitVec 64) (R : Mem 64 → Prop) (h : (region a 16 ⋆ R) m) :
    ∃ (bs : List UInt8) (F : Mem 64 → Prop), (Eq (bs.At (a + 4)) ⋆ F) m ∧ bs.length = 4 := by
  framecalc

theorem s1_open_sym (m : Mem 64) (a : BitVec 64) (R : Mem 64 → Prop) (h : (region a 16 ⋆ R) m) :
    ∃ (bs : List UInt8) (F : Mem 64 → Prop), (Eq (bs.At (a + 4)) ⋆ F) m ∧ bs.length = 4 := by
  sym => framecalc

-- 2. The residual goal `P bs` mentions the opened witness and lives in the extended context.
theorem s1_residual_by (m : Mem 64) (a : BitVec 64) (R : Mem 64 → Prop)
    (P : List UInt8 → Prop) (hP : ∀ bs : List UInt8, bs.length = 16 → P bs)
    (h : (region a 16 ⋆ R) m) :
    ∃ (bs : List UInt8) (F : Mem 64 → Prop), (Eq (bs.At a) ⋆ F) m ∧ bs.length = 16 ∧ P bs := by
  framecalc
  exact hP _ ‹_ ∧ _›.1

theorem s1_residual_sym (m : Mem 64) (a : BitVec 64) (R : Mem 64 → Prop)
    (P : List UInt8 → Prop) (hP : ∀ bs : List UInt8, bs.length = 16 → P bs)
    (h : (region a 16 ⋆ R) m) :
    ∃ (bs : List UInt8) (F : Mem 64 → Prop), (Eq (bs.At a) ⋆ F) m ∧ bs.length = 16 ∧ P bs := by
  sym =>
    framecalc
    exact hP _ ‹_ ∧ _›.1

-- 3. Caller-created `?bs`, `?F` (from `apply`) cannot receive the witness: rule 4.
theorem use_slice (m : Mem 64) (a : BitVec 64) (bs : List UInt8) (F : Mem 64 → Prop)
    (_h : (Eq (bs.At a) ⋆ F) m) (_hl : bs.length = 4) : True := trivial

/-- framecalc: caller-created metavariable ?bs would need the witness bs✝ -/
#guard_msgs (substring := true) in
example (m : Mem 64) (a : BitVec 64) (R : Mem 64 → Prop) (h : (region a 16 ⋆ R) m) : True := by
  apply use_slice m a
  framecalc

-- … and the remedy the diagnostic names: open the hypothesis first.
example (m : Mem 64) (a : BitVec 64) (R : Mem 64 → Prop) (h : (region a 16 ⋆ R) m) : True := by
  obtain ⟨bs, hl, h'⟩ := sep_ex_l (region_open a 16) h
  apply use_slice m a
  framecalc

#eval Lean.collectAxioms ``s1_open_by
#eval Lean.collectAxioms ``s1_open_sym
#eval Lean.collectAxioms ``s1_residual_by
#eval Lean.collectAxioms ``s1_residual_sym

end FCMonadTest
