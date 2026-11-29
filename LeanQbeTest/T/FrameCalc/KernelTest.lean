module

import LeanQbe.T.Logic.Mem
import LeanQbe.T.Logic.FrameCalc.Tactic
meta import LeanQbe.T.Logic.FrameCalc.Tactic

/-! # framecalc v2: kernel tests (AC builder, E-graph matching, `GrindContextM` rules) -/

set_option autoImplicit false
set_option framecalc.check true

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC

namespace FCKernelTest

/-- Opaque points-to atoms: the kernel sees only heads and arguments. -/
opaque pt : BitVec 64 → Nat → Mem 64 → Prop
opaque pt8 : BitVec 8 → Mem 64 → Prop
opaque blob : Nat → Mem 64 → Prop

variable (m : Mem 64) (P Q R S : Mem 64 → Prop)

-- AC only
theorem ac_only (h : (P ⋆ Q ⋆ R) m) : (R ⋆ (Q ⋆ P)) m := by framecalc
example (h : (P ⋆ (Q ⋆ (R ⋆ S))) m) : ((S ⋆ R) ⋆ (Q ⋆ P)) m := by framecalc
-- frames
example (h : (P ⋆ Q ⋆ R) m) : ∃ F, (Q ⋆ F) m := by framecalc
example (h : (P ⋆ Q ⋆ R) m) : ∃ F, (F ⋆ (R ⋆ P)) m := by framecalc
-- single atom, no frame (prototype bug B1)
theorem b1_single_atom_frameless (h : P m) : ∃ F, (P ⋆ F) m := by framecalc
example (h : P m) : P m := by framecalc
-- emp
example (h : (P ⋆ emp) m) : (emp ⋆ P) m := by framecalc

-- E-graph matching on arguments: ring normalisation and hypotheses
example (a : BitVec 64) (h : (pt (a + 8 + 8) 3 ⋆ P) m) : ∃ F, (pt (a + 16) 3 ⋆ F) m := by framecalc
theorem egraph_alias (a b : BitVec 64) (hb : b = a + 8) (h : (P ⋆ pt (b + 8) 1) m) :
    ∃ F, (pt (a + 16) 1 ⋆ F) m := by framecalc
example (a : BitVec 64) (i : Nat) (hi : i = 2) (h : (blob (i + 1) ⋆ pt a 0) m) :
    (pt a 0 ⋆ blob 3) m := by framecalc

-- predicate equalities (replacement for `ecancel`)
theorem pred_eq : (P ⋆ Q ⋆ R) = (R ⋆ (P ⋆ Q)) := by framecalc
example (a : BitVec 64) : (pt (a + 4 + 4) 0 ⋆ Q) = (Q ⋆ pt (a + 8) 0) := by framecalc

-- witnesses in the goal
example (a : BitVec 64) (h : (pt a 7 ⋆ P) m) : ∃ v F, (pt a v ⋆ F) m := by framecalc
example (a : BitVec 64) (h : (pt a 7 ⋆ P) m) : ∃ v F, (pt a v ⋆ F) m ∧ v = 7 := by framecalc

-- prototype bug B2: same-head atoms whose differing argument has a 0-ary type
structure St where
  x : Nat
opaque stp : St → Mem 64 → Prop
theorem b2_zero_ary_arg (s t : St) (hst : s = t) (h : (stp s ⋆ P) m) : ∃ F, (stp t ⋆ F) m := by
  framecalc

-- containment hypotheses (`m =*> P`): opened on the root (rule 2)
example (a : BitVec 64) (h : m =*> pt a 1) : m =*> pt a 1 := by framecalc

-- caller-created metavariables (rule 4): stand-ins assigned at exit
theorem use_framed (a : BitVec 64) (v : Nat) (F : Mem 64 → Prop) (_h : (pt a v ⋆ F) m) : True :=
  trivial
example (a : BitVec 64) (h : (P ⋆ pt a 5) m) : True := by
  apply use_framed m a
  framecalc

-- several hypotheses about one memory: one hypothesis per spatial goal
example (a : BitVec 64) (h1 : (pt a 1 ⋆ P) m) (h2 : (Q ⋆ pt (a + 8) 2) m) :
    (∃ F, (pt (a + 8) 2 ⋆ F) m) ∧ ∃ G, (pt a 1 ⋆ G) m := by framecalc

-- `distinctLits` reduces `BitVec w` literals modulo `2 ^ w`: `256#8` matches `0#8` via the solver
theorem bitvec_lit_mod (h : (pt8 256#8 ⋆ P) m) : ∃ F, (pt8 0#8 ⋆ F) m := by framecalc
example (h : (pt8 (256 : BitVec 8) ⋆ P) m) : ∃ F, (pt8 (0 : BitVec 8) ⋆ F) m := by framecalc
-- In-range distinct `BitVec` literals are rejected by the filter without a solver query
/-- distinct literals -/
#guard_msgs (substring := true) in
example (h : pt8 5#8 m) : pt8 6#8 m := by framecalc

#eval Lean.collectAxioms ``ac_only
#eval Lean.collectAxioms ``b1_single_atom_frameless
#eval Lean.collectAxioms ``egraph_alias
#eval Lean.collectAxioms ``b2_zero_ary_arg
#eval Lean.collectAxioms ``pred_eq
#eval Lean.collectAxioms ``bitvec_lit_mod

end FCKernelTest
