module

import LeanQbe.T.Logic.FrameCalc.Std
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Logic.FrameCalc.Std
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# framecalc v2: negative tests with asserted diagnostics (gate G2)

One test per `GrindContextM` rule and per documented limitation. Rule 4 is in `MonadTest`.
-/

set_option autoImplicit false
set_option framecalc.check true

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC

namespace FCNegativeTest

opaque pt : BitVec 64 → Nat → Mem 64 → Prop

-- One hypothesis per spatial goal: atoms are never combined from two hypotheses.
/-- error: framecalc: no hypothesis frames -/
#guard_msgs (substring := true) in
example (m : Mem 64) (a : BitVec 64) (P Q : Mem 64 → Prop) (h1 : (pt a 1 ⋆ P) m)
    (h2 : (pt (a + 8) 2 ⋆ Q) m) : ∃ F, (pt a 1 ⋆ pt (a + 8) 2 ⋆ F) m := by
  framecalc

-- Candidate policy: blocked procedures report their blocking guard conditions.
/-- proc FC.Bytes.bytesSlice on bytes a xs: blocked by 4 + 4 ≤ xs.length (guard)
    proc FC.Bytes.bytesSlice on bytes a ys: blocked by 4 + 4 ≤ ys.length (guard) -/
#guard_msgs (substring := true) in
example (m : Mem 64) (a : BitVec 64) (xs ys : List UInt8) (R : Mem 64 → Prop)
    (h : (bytes a xs ⋆ bytes a ys ⋆ R) m) :
    ∃ (bs : List UInt8) (F : Mem 64 → Prop), (bytes (a + 4) bs ⋆ F) m ∧ bs.length = 4 := by
  framecalc

-- Guard policy: an unproved bound on known terms is a guard; the step blocks and reports it,
-- and passes once the bound is supplied as a hypothesis.
/-- proc FC.Bytes.bytesSlice on bytes a xs: blocked by 4 + 4 ≤ xs.length (guard) -/
#guard_msgs (substring := true) in
example (m : Mem 64) (a : BitVec 64) (xs ys zs : List UInt8) (R : Mem 64 → Prop)
    (hxs : xs = ys ++ zs) (hys : ys.length = 8) (hzs : zs.length = 8) (h : (bytes a xs ⋆ R) m) :
    ∃ (bs : List UInt8) (F : Mem 64 → Prop), (bytes (a + 4) bs ⋆ F) m ∧ bs.length = 4 := by
  framecalc

theorem sole_candidate_with_bounds (m : Mem 64) (a : BitVec 64)
    (xs ys zs : List UInt8) (R : Mem 64 → Prop)
    (_hxs : xs = ys ++ zs) (_hys : ys.length = 8) (_hzs : zs.length = 8)
    (hb : 4 + 4 ≤ xs.length) (hfit : xs.length ≤ 2 ^ 64) (h : (bytes a xs ⋆ R) m) :
    ∃ (bs : List UInt8) (F : Mem 64 → Prop), (bytes (a + 4) bs ⋆ F) m ∧ bs.length = 4 := by
  framecalc

-- Atom opacity: no `rfl` between atoms that are not identical, even when definitionally equal.
def pt' := pt
/-- error: framecalc: no hypothesis frames -/
#guard_msgs (substring := true) in
example (m : Mem 64) (a : BitVec 64) (h : pt a 1 m) : pt' a 1 m := by
  framecalc

-- No frame in the goal: leftover source atoms are reported.
/-- the goal has no frame, but these source atoms are left over: -/
#guard_msgs (substring := true) in
example (m : Mem 64) (a : BitVec 64) (P : Mem 64 → Prop) (h : (pt a 1 ⋆ P) m) : pt a 1 m := by
  framecalc

-- Undecided address: the diagnostic names the argument pair and the candidates.
/-- error: framecalc: no hypothesis frames -/
#guard_msgs (substring := true) in
example (m : Mem 64) (a b : BitVec 64) (h : pt a 1 m) : pt b 1 m := by
  framecalc

-- Termination under a bidirectional bundle: two equations that unfold into each other.
opaque qa : Mem 64 → Prop
opaque qb : Mem 64 → Prop
opaque qc : Mem 64 → Prop
theorem qa_eq (h : qa = qb ⋆ emp) : qa = qb ⋆ emp := h
section
variable (hab : qa = (qb ⋆ emp)) (hba : qb = (qa ⋆ emp))
/-- error: framecalc: -/
#guard_msgs (substring := true) in
example (m : Mem 64) (h : qa m) : qc m := by
  framecalc
end

-- Obligation policy on `bytesSlice`: without the length fit bound, framing leaves
-- `(xs ++ xs).length ≤ 2 ^ 64` as a residual obligation; once supplied, framing closes it.
/--
error: unsolved goals
-/
#guard_msgs (substring := true) in
example (m : Mem 64) (a : BitVec 64) (xs : List UInt8) (R : Mem 64 → Prop)
    (hxs : 8 ≤ (xs ++ xs).length) (h : (bytes a (xs ++ xs) ⋆ R) m) :
    ∃ (bs : List UInt8) (F : Mem 64 → Prop), (bytes (a + 2) bs ⋆ F) m ∧ bs.length = 2 := by
  framecalc

theorem no_ematching_with_bounds (m : Mem 64) (a : BitVec 64) (xs : List UInt8) (R : Mem 64 → Prop)
    (hxs : 8 ≤ (xs ++ xs).length) (hfit : xs.length ≤ 100) (h : (bytes a (xs ++ xs) ⋆ R) m) :
    ∃ (bs : List UInt8) (F : Mem 64 → Prop), (bytes (a + 2) bs ⋆ F) m ∧ bs.length = 2 := by
  framecalc

-- `@[framecalc norm]` rejects rules that are not unconditional equations between heap predicates.
/-- error: @[framecalc norm]: expected an equation between heap predicates, got -/
#guard_msgs (substring := true) in
@[framecalc norm] private theorem norm_bad_not_heap (n : Nat) : n + 0 = n := Nat.add_zero n

/-- error: @[framecalc norm]: norm rules cannot have hypotheses -/
#guard_msgs (substring := true) in
@[framecalc norm] private theorem norm_bad_hyp (a : BitVec 64) (bs : List UInt8)
    (h : bs.length = 8) : Eq (bs.At a) = bytes a bs := rfl

/-- error: @[framecalc norm]: left-hand side has no constant head -/
#guard_msgs (substring := true) in
@[framecalc norm] private theorem norm_bad_head (P : Mem 64 → Prop) : P = P := rfl


#eval LeanQbeTest.T.Common.AxiomAudit.checkAllowedAxioms [
  ``sole_candidate_with_bounds, ``no_ematching_with_bounds]
end FCNegativeTest
