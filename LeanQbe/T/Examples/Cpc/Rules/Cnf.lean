/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cpc.SmtLib2.Ops
public import LeanQbe.T.Examples.Cpc.Wire.AuxWire
public import LeanQbe.T.Examples.Cpc.Dag.View
public import LeanQbe.T.Examples.Cpc.Rules.Proof

/-!
# Shared 21 Tseitin CNF Axiom Rules (`0x0040..0x0054`) (`Cpc.Rules.Cnf`)

Canonical L3 specification and `<= std3` soundness for all 21 propositional Tseitin CNF axiom
rules (`StepOp.cnfAndPos`..`StepOp.cnfIteNeg3`, `0x0040..0x0054`, fixing `S4-29` `22 → 21`
docstrings) over the unified `Cpc.Dag.DagView` layer, shared by `Cpc` and `Sundance`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cpc.Rules

open LeanQbe.T.Examples.Cpc.SmtLib2
open LeanQbe.T.Examples.Cpc.SmtLib2.Ops
open LeanQbe.T.Examples.Cpc.Wire
open LeanQbe.T.Examples.Cpc.Dag

@[expose] public section

/-- Semantic specification of the 21 propositional Tseitin CNF axiom rules (`0x0040..0x0054`)
expressed over component propositions `(p, q, r)` and variadic conjunction/disjunction `ps`. -/
def TseitinRuleProp : StepOp → List Prop → Prop → Prop → Prop → Prop
  | .cnfAndPos,      ps, p, _, _ => Core.smtAndN ps → (p ∈ ps → p)
  | .cnfAndNeg,      ps, _, _, _ => Core.smtAndN ps ∨ ∃ p ∈ ps, ¬ p
  | .cnfOrPos,       ps, _, _, _ => ¬ Core.smtOrN ps ∨ ∃ p ∈ ps, p
  | .cnfOrNeg,       ps, p, _, _ => p ∈ ps → (Core.smtOrN ps ∨ ¬ p)
  | .cnfImpliesPos,  _,  p, q, _ => ¬ Core.smtImp p q ∨ ¬ p ∨ q
  | .cnfImpliesNeg1, _,  p, q, _ => Core.smtImp p q ∨ p
  | .cnfImpliesNeg2, _,  p, q, _ => Core.smtImp p q ∨ ¬ q
  | .cnfEquivPos1,   _,  p, q, _ => ¬ (p = q) ∨ ¬ p ∨ q
  | .cnfEquivPos2,   _,  p, q, _ => ¬ (p = q) ∨ p ∨ ¬ q
  | .cnfEquivNeg1,   _,  p, q, _ => (p = q) ∨ p ∨ q
  | .cnfEquivNeg2,   _,  p, q, _ => (p = q) ∨ ¬ p ∨ ¬ q
  | .cnfXorPos1,     _,  p, q, _ => ¬ Core.smtXor p q ∨ p ∨ q
  | .cnfXorPos2,     _,  p, q, _ => ¬ Core.smtXor p q ∨ ¬ p ∨ ¬ q
  | .cnfXorNeg1,     _,  p, q, _ => Core.smtXor p q ∨ ¬ p ∨ q
  | .cnfXorNeg2,     _,  p, q, _ => Core.smtXor p q ∨ p ∨ ¬ q
  | .cnfItePos1,     _,  c, t, e => ¬ Core.smtIte c t e ∨ ¬ c ∨ t
  | .cnfItePos2,     _,  c, t, e => ¬ Core.smtIte c t e ∨ c ∨ e
  | .cnfItePos3,     _,  c, t, e => ¬ Core.smtIte c t e ∨ t ∨ e
  | .cnfIteNeg1,     _,  c, t, e => Core.smtIte c t e ∨ ¬ c ∨ ¬ t
  | .cnfIteNeg2,     _,  c, t, e => Core.smtIte c t e ∨ c ∨ ¬ e
  | .cnfIteNeg3,     _,  c, t, e => Core.smtIte c t e ∨ ¬ t ∨ ¬ e
  | _,               _,  _, _, _ => False

/-- L3 `StepRulePred` for the 21 Tseitin CNF axiom rules (`0x0040..0x0054`) over `DagView`. -/
def cnfRulePred : StepRulePred :=
  fun p c step _premTerms =>
    ∃ opc : StepOp,
      StepOp.ofUInt16? step.header.opc = some opc ∧
      isTseitinStepOp opc = true ∧
      ∀ (M : Model p.sig),
        ∃ (ps : List Prop) (a b d : Prop),
          (TseitinRuleProp opc ps a b d →
            dagHolds p c ((DagView.mk p c).liftModel M) step.header.concl)

end

/-- **Soundness of all 21 Tseitin CNF axiom rules (`0x0040..0x0054`) (`<= std3`).** -/
public theorem tseitin_rule_prop_valid (opc : StepOp) (hopc : isTseitinStepOp opc = true)
    (ps : List Prop) (p q r : Prop) :
    TseitinRuleProp opc ps p q r := by
  cases opc <;> first | cases hopc | dsimp only [TseitinRuleProp]
  · -- cnfAndPos
    intro hand hp
    exact (Core.andN_iff ps).mp hand p hp
  · -- cnfAndNeg
    cases Classical.em (Core.smtAndN ps) with
    | inl h => exact Or.inl h
    | inr h =>
      apply Or.inr
      apply Classical.byContradiction
      intro hne
      apply h
      refine (Core.andN_iff ps).mpr fun x hx => ?_
      apply Classical.byContradiction
      intro hnx
      exact hne ⟨x, hx, hnx⟩
  · -- cnfOrPos
    cases Classical.em (Core.smtOrN ps) with
    | inl h => exact Or.inr ((Core.orN_iff ps).mp h)
    | inr h => exact Or.inl h
  · -- cnfOrNeg
    intro hp
    cases Classical.em p with
    | inl h => exact Or.inl ((Core.orN_iff ps).mpr ⟨p, hp, h⟩)
    | inr h => exact Or.inr h
  · -- cnfImpliesPos
    cases Classical.em (Core.smtImp p q) with
    | inr h => exact Or.inl h
    | inl h =>
      cases Classical.em p with
      | inl hp => exact Or.inr (Or.inr (h hp))
      | inr hnp => exact Or.inr (Or.inl hnp)
  · -- cnfImpliesNeg1
    cases Classical.em p with
    | inl hp => exact Or.inr hp
    | inr hnp => exact Or.inl fun hp => (hnp hp).elim
  · -- cnfImpliesNeg2
    cases Classical.em q with
    | inl hq => exact Or.inl fun _ => hq
    | inr hnq => exact Or.inr hnq
  · -- cnfEquivPos1
    cases Classical.em (p = q) with
    | inr h => exact Or.inl h
    | inl h =>
      cases Classical.em p with
      | inl hp => exact Or.inr (Or.inr (h ▸ hp))
      | inr hnp => exact Or.inr (Or.inl hnp)
  · -- cnfEquivPos2
    cases Classical.em (p = q) with
    | inr h => exact Or.inl h
    | inl h =>
      cases Classical.em q with
      | inl hq => exact Or.inr (Or.inl (h ▸ hq))
      | inr hnq => exact Or.inr (Or.inr hnq)
  · -- cnfEquivNeg1
    cases Classical.em p with
    | inl hp => exact Or.inr (Or.inl hp)
    | inr hnp =>
      cases Classical.em q with
      | inl hq => exact Or.inr (Or.inr hq)
      | inr hnq => exact Or.inl (propext ⟨fun hp => (hnp hp).elim, fun hq => (hnq hq).elim⟩)
  · -- cnfEquivNeg2
    cases Classical.em p with
    | inr hnp => exact Or.inr (Or.inl hnp)
    | inl hp =>
      cases Classical.em q with
      | inr hnq => exact Or.inr (Or.inr hnq)
      | inl hq => exact Or.inl (propext ⟨fun _ => hq, fun _ => hp⟩)
  · -- cnfXorPos1
    cases Classical.em (Core.smtXor p q) with
    | inr h => exact Or.inl h
    | inl h =>
      rcases h with ⟨hp, _⟩ | ⟨_, hq⟩
      · exact Or.inr (Or.inl hp)
      · exact Or.inr (Or.inr hq)
  · -- cnfXorPos2
    cases Classical.em (Core.smtXor p q) with
    | inr h => exact Or.inl h
    | inl h =>
      rcases h with ⟨_, hnq⟩ | ⟨hnp, _⟩
      · exact Or.inr (Or.inr hnq)
      · exact Or.inr (Or.inl hnp)
  · -- cnfXorNeg1
    cases Classical.em p with
    | inr hnp => exact Or.inr (Or.inl hnp)
    | inl hp =>
      cases Classical.em q with
      | inl hq => exact Or.inr (Or.inr hq)
      | inr hnq => exact Or.inl (Or.inl ⟨hp, hnq⟩)
  · -- cnfXorNeg2
    cases Classical.em p with
    | inl hp => exact Or.inr (Or.inl hp)
    | inr hnp =>
      cases Classical.em q with
      | inr hnq => exact Or.inr (Or.inr hnq)
      | inl hq => exact Or.inl (Or.inr ⟨hnp, hq⟩)
  · -- cnfItePos1
    cases Classical.em p with
    | inr hnp => exact Or.inr (Or.inl hnp)
    | inl hp =>
      cases Classical.em q with
      | inl hq => exact Or.inr (Or.inr hq)
      | inr hnq => exact Or.inl fun h => hnq (by rwa [Core.ite_of_pos hp] at h)
  · -- cnfItePos2
    cases Classical.em p with
    | inl hp => exact Or.inr (Or.inl hp)
    | inr hnp =>
      cases Classical.em r with
      | inl hr => exact Or.inr (Or.inr hr)
      | inr hnr => exact Or.inl fun h => hnr (by rwa [Core.ite_of_neg hnp] at h)
  · -- cnfItePos3
    cases Classical.em p with
    | inl hp =>
      cases Classical.em q with
      | inl hq => exact Or.inr (Or.inl hq)
      | inr hnq => exact Or.inl fun h => hnq (by rwa [Core.ite_of_pos hp] at h)
    | inr hnp =>
      cases Classical.em r with
      | inl hr => exact Or.inr (Or.inr hr)
      | inr hnr => exact Or.inl fun h => hnr (by rwa [Core.ite_of_neg hnp] at h)
  · -- cnfIteNeg1
    cases Classical.em p with
    | inr hnp => exact Or.inr (Or.inl hnp)
    | inl hp =>
      cases Classical.em q with
      | inr hnq => exact Or.inr (Or.inr hnq)
      | inl hq => exact Or.inl (by rw [Core.ite_of_pos hp]; exact hq)
  · -- cnfIteNeg2
    cases Classical.em p with
    | inl hp => exact Or.inr (Or.inl hp)
    | inr hnp =>
      cases Classical.em r with
      | inr hnr => exact Or.inr (Or.inr hnr)
      | inl hr => exact Or.inl (by rw [Core.ite_of_neg hnp]; exact hr)
  · -- cnfIteNeg3
    cases Classical.em p with
    | inl hp =>
      cases Classical.em q with
      | inr hnq => exact Or.inr (Or.inl hnq)
      | inl hq => exact Or.inl (by rw [Core.ite_of_pos hp]; exact hq)
    | inr hnp =>
      cases Classical.em r with
      | inr hnr => exact Or.inr (Or.inr hnr)
      | inl hr => exact Or.inl (by rw [Core.ite_of_neg hnp]; exact hr)

/-- **L3 Soundness of `cnfRulePred` under `anyModelPred` (`<= std3`).** -/
public theorem cnfRulePred_sound : StepRuleSoundUnder anyModelPred cnfRulePred := by
  intro p c step _premTerms _ hR M _ _
  rcases hR with ⟨opc, _, hopc, hinst⟩
  rcases hinst M with ⟨ps, a, b, d, himp⟩
  exact himp (tseitin_rule_prop_valid opc hopc ps a b d)

end LeanQbe.T.Examples.Cpc.Rules
