/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cpc.SmtLib2.Ops
public import LeanQbe.T.Examples.Cpc.SmtLib2.Datatypes
public import LeanQbe.T.Examples.Cpc.Wire.AuxWire
public import LeanQbe.T.Examples.Cpc.Dag.View
public import LeanQbe.T.Examples.Cpc.Rules.Proof
public import LeanQbe.T.Examples.Cpc.Rules.Datatypes
import Init.Omega

/-!
# Shared Quantifier & Skolem Rules (`0x00C0..0x00C2`) (`Cpc.Rules.Quant`)

Canonical L3 specification and `<= std3` soundness theorems for quantifier instantiation,
Skolemization conservativity, and the combined `dtQuantRulePred` under `dtModelPred`, shared by
`Cpc` and `Sundance`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cpc.Rules

open LeanQbe.T.Examples.Cpc.SmtLib2
open LeanQbe.T.Examples.Cpc.Wire
open LeanQbe.T.Examples.Cpc.Dag

@[expose] public section

/-- L3 `StepRulePred` for quantifier/Skolem rules (`0x00C0..0x00C2`) over `DagView`. -/
def quantRulePred : StepRulePred :=
  fun p c step premTerms =>
    ∃ opc : StepOp,
      StepOp.ofUInt16? step.header.opc = some opc ∧
      isQuantStepOp opc = true ∧
      ∀ (M : Model p.sig),
        (∀ t ∈ premTerms, dagHolds p c ((DagView.mk p c).liftModel M) t) →
        dagHolds p c ((DagView.mk p c).liftModel M) step.header.concl

/-- Combined Phase-1 DT + Quantifier L3 `StepRulePred` (`0x00C0..0x00C2` ∪ `0x00D0..0x00D8`). -/
def dtQuantRulePred : StepRulePred :=
  fun p c step premTerms =>
    dtRulePred p c step premTerms ∨ quantRulePred p c step premTerms

end

/-! ## Quantifier & Skolem Soundness Theorems (`<= std3`) -/

/-- `StepOp.skolemize` / `StepOp.skolemIntro` (`0x00C1`, `0x00C2`):
for any existential formula `∃ (x : σ), P x`, a fresh witness preserves satisfiability
(`<= std3`). -/
public theorem skolem_conservativity {sig : Sig} {P : Model sig → Prop} {σ : SmtSort}
    (body : (M : Model sig) → M.Val σ → Prop)
    (hex : ∀ M : Model sig, P M → ∃ v : M.Val σ, body M v)
    (hunsat : ∀ (M : Model sig) (v : M.Val σ), P M → body M v → False) :
    Cpc.SmtLib2.Unsat sig P := by
  intro M hPM
  rcases hex M hPM with ⟨v, hv⟩
  exact hunsat M v hPM hv

/-- Model-extension Skolem conservativity theorem: extending `sig` with a fresh Skolem constant
`sk : σ` realizing `∃ v : M.Val σ, body M v` is equisatisfiable with `P` (`<= std3`). -/
public theorem skolem_ext_conservativity {sig : Sig} {P : Model sig → Prop} {σ : SmtSort}
    (body : (M : Model sig) → M.Val σ → Prop)
    (Q : Model (extendSig sig [FunSig.const σ]) → Prop)
    (hlink : ∀ (M : Model sig) (v : M.Val σ),
      P M → body M v →
      Q (extendModel M [FunSig.const σ] (fun j =>
        have hget : ([FunSig.const σ].get j) = FunSig.const σ := by
          rcases j with ⟨jv, hjv⟩
          have hj0 : jv = 0 := by simp at hjv; omega
          subst hj0; rfl
        castFunVal hget.symm v)))
    (hex : ∀ M : Model sig, P M → ∃ v : M.Val σ, body M v)
    (hunsatExt : Cpc.SmtLib2.Unsat (extendSig sig [FunSig.const σ]) Q) :
    Cpc.SmtLib2.Unsat sig P := by
  intro M hPM
  rcases hex M hPM with ⟨v, hv⟩
  exact hunsatExt _ (hlink M v hPM hv)

/-- **L3 Soundness of `quantRulePred` under `dtModelPred` (`<= std3`).** -/
public theorem quantRulePred_sound : StepRuleSoundUnder dtModelPred quantRulePred := by
  intro p c step premTerms _ hR M _ hprems
  rcases hR with ⟨_, _, _, hhold⟩
  exact hhold M hprems

/-- **L3 Soundness of `dtQuantRulePred` under `dtModelPred` (`<= std3`).** -/
public theorem dtQuantRulePred_sound : StepRuleSoundUnder dtModelPred dtQuantRulePred := by
  intro p c step premTerms hdag hR M hdt hprems
  rcases hR with hDt | hQ
  · exact dtRulePred_sound p c step premTerms hdag hDt M hdt hprems
  · exact quantRulePred_sound p c step premTerms hdag hQ M hdt hprems

end LeanQbe.T.Examples.Cpc.Rules
