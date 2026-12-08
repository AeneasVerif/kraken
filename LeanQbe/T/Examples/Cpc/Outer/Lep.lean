/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cpc.SmtLib2.Model
public import LeanQbe.T.Examples.Cpc.Wire.Format
public import LeanQbe.T.Examples.Cpc.Wire.Decode
public import LeanQbe.T.Examples.Cpc.Wire.Wf
public import LeanQbe.T.Examples.Cpc.Rules.Proof
import Init.Omega

/-!
# Lemma-Extended Problem (LEP) Soundness Bridge (`Cpc.Outer.Lep`)

Implements Ruling 3(b) of `final_cpc_phased_plan_fable.md`: the verified boundary between an
inner `CPC1` refutation checker proving `p.Unsat` (`Unsat(asserts ∪ lemmas)`) and outer
verified Lean lemma dischargers (standalone lemma checkers, tactic hypotheses, or unhealed
`trust` subgoals), audited `<= std3`:

1. `unsat_of_lemmas`: global lemma validity discharges `p.lemmas` to yield `¬ p.Holds M p.asserts`.
2. `unsat_of_implied_lemmas`: context-dependent discharge
   (`p.Holds M p.asserts → p.Holds M p.lemmas`).
3. `unsat_of_lemmas_each` and `unsat_of_lemma_chain`: per-slot independent and sequential
   inductive lemma discharging (supporting multi-hole proofs where lemma `k` depends on earlier
   lemmas `0 ..< k`).
4. `proofOk_assertsUnsat_of_lemmas` / `proofOk_assertsUnsat_of_lemma_chain`: direct composition
   with L3 `Rules.ProofOk`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cpc.Outer

open LeanQbe.T.Examples.Cpc.SmtLib2
open LeanQbe.T.Examples.Cpc.Wire
open LeanQbe.T.Examples.Cpc.Rules

@[expose] public section

/-- No SMT-LIB 2.6 model of `p.sig` satisfying `MP p M` satisfies `p.asserts` alone. -/
def Prob.AssertsUnsatUnder (MP : ModelPred) (p : Prob) : Prop :=
  ∀ M : Model p.sig, MP p M → ¬ p.Holds M p.asserts

/-- No SMT-LIB 2.6 model of `p.sig` satisfies `p.asserts` alone (lemmas discharged). -/
def Prob.AssertsUnsat (p : Prob) : Prop :=
  ∀ M : Model p.sig, ¬ p.Holds M p.asserts

/-- Every model of `p.sig` satisfies all lemmas in `p.lemmas`. -/
def Prob.LemmasValid (p : Prob) : Prop :=
  ∀ M : Model p.sig, p.Holds M p.lemmas

/-- Every model of `p.sig` satisfying `p.asserts` also satisfies all lemmas in `p.lemmas`. -/
def Prob.LemmasImplied (p : Prob) : Prop :=
  ∀ M : Model p.sig, p.Holds M p.asserts → p.Holds M p.lemmas

/-- A single `PROB` term `tid` is in bounds and holds in every model of `p.sig`. -/
def LemmaValid (p : Prob) (tid : TermId) : Prop :=
  tid.toNat < p.nodes.size ∧ ∀ M : Model p.sig, dynHolds (p.evalTerm M tid)

/-- A single `PROB` term `tid` is in bounds and holds in every model satisfying `p.asserts`. -/
def LemmaImplied (p : Prob) (tid : TermId) : Prop :=
  tid.toNat < p.nodes.size ∧ ∀ M : Model p.sig, p.Holds M p.asserts → dynHolds (p.evalTerm M tid)

end

public section

/-- Model-predicate parameterized LEP soundness bridge (`<= std3`): given `p.UnsatUnder MP`
and validity of `p.lemmas` on models satisfying `MP`, `p.asserts` is unsatisfiable under `MP`. -/
theorem unsatUnder_of_lemmas {MP : ModelPred} (p : Prob)
    (hc0 : Prob.UnsatUnder MP p)
    (hlem : ∀ M : Model p.sig, MP p M → p.Holds M p.lemmas) :
    Prob.AssertsUnsatUnder MP p :=
  fun M hMP hA => hc0 M hMP ⟨hA, hlem M hMP⟩

/-- Model-predicate parameterized context-sensitive LEP soundness bridge (`<= std3`). -/
theorem unsatUnder_of_implied_lemmas {MP : ModelPred} (p : Prob)
    (hc0 : Prob.UnsatUnder MP p)
    (hlem : ∀ M : Model p.sig, MP p M → p.Holds M p.asserts → p.Holds M p.lemmas) :
    Prob.AssertsUnsatUnder MP p :=
  fun M hMP hA => hc0 M hMP ⟨hA, hlem M hMP hA⟩

/-- Model-predicate parameterized sequential inductive LEP lemma chain (`<= std3`). -/
theorem unsatUnder_of_lemma_chain {MP : ModelPred} (p : Prob)
    (hc0 : Prob.UnsatUnder MP p)
    (hchain : ∀ (k : Nat) (hk : k < p.lemmas.size),
      (p.lemmas[k]).toNat < p.nodes.size ∧
      ∀ M : Model p.sig, MP p M → p.Holds M p.asserts →
        (∀ (j : Nat) (hj : j < k),
          dynHolds (p.evalTerm M (p.lemmas[j]'(Nat.lt_trans hj hk)))) →
        dynHolds (p.evalTerm M p.lemmas[k])) :
    Prob.AssertsUnsatUnder MP p := by
  have hAll : ∀ (M : Model p.sig), MP p M → p.Holds M p.asserts →
      ∀ (k : Nat) (hk : k < p.lemmas.size),
        (p.lemmas[k]).toNat < p.nodes.size ∧ dynHolds (p.evalTerm M p.lemmas[k]) := by
    intro M hMP hA k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro hk
      rcases hchain k hk with ⟨hLt, hStep⟩
      refine ⟨hLt, hStep M hMP hA fun j hj => (ih j hj (Nat.lt_trans hj hk)).2⟩
  apply unsatUnder_of_implied_lemmas p hc0
  intro M hMP hA tid hmem
  rcases List.mem_iff_getElem.mp hmem with ⟨k, hkL, hget⟩
  have hk : k < p.lemmas.size := by simpa using hkL
  have htid : p.lemmas[k] = tid := by simpa using hget
  rw [← htid]
  exact hAll M hMP hA k hk

/-- Direct composition of `ProofOk_unsatUnder` with LEP lemma discharge (`<= std3`). -/
theorem proofOk_assertsUnsatUnder_of_lemmas {MP : ModelPred} {R : StepRulePred}
    (hSound : StepRuleSoundUnder MP R)
    {p : Prob} {c : Cert} (hOk : ProofOk R p c)
    (hlem : ∀ M : Model p.sig, MP p M → p.Holds M p.asserts → p.Holds M p.lemmas) :
    Prob.AssertsUnsatUnder MP p :=
  unsatUnder_of_implied_lemmas p (ProofOk_unsatUnder hSound hOk) hlem

/-- Direct composition of `ProofOk_unsatUnder` with sequential LEP lemma chains (`<= std3`). -/
theorem proofOk_assertsUnsatUnder_of_lemma_chain {MP : ModelPred} {R : StepRulePred}
    (hSound : StepRuleSoundUnder MP R)
    {p : Prob} {c : Cert} (hOk : ProofOk R p c)
    (hchain : ∀ (k : Nat) (hk : k < p.lemmas.size),
      (p.lemmas[k]).toNat < p.nodes.size ∧
      ∀ M : Model p.sig, MP p M → p.Holds M p.asserts →
        (∀ (j : Nat) (hj : j < k),
          dynHolds (p.evalTerm M (p.lemmas[j]'(Nat.lt_trans hj hk)))) →
        dynHolds (p.evalTerm M p.lemmas[k])) :
    Prob.AssertsUnsatUnder MP p :=
  unsatUnder_of_lemma_chain p (ProofOk_unsatUnder hSound hOk) hchain

/-- Ruling 3(b) LEP soundness bridge (`<= std3`): given an inner refutation `p.Unsat`
(`Unsat(asserts ∪ lemmas)`) and global validity of `p.lemmas`, `p.asserts` is unsatisfiable. -/
theorem unsat_of_lemmas (p : Prob)
    (hc0 : p.Unsat)
    (hlem : ∀ M : Model p.sig, p.Holds M p.lemmas) :
    ∀ M : Model p.sig, ¬ p.Holds M p.asserts :=
  fun M hA =>
    unsatUnder_of_lemmas (MP := anyModelPred) p (fun M' _ => hc0 M') (fun M' _ => hlem M')
      M trivial hA

/-- Context-sensitive LEP soundness bridge: lemmas need only hold in models of `p.asserts`. -/
theorem unsat_of_implied_lemmas (p : Prob)
    (hc0 : p.Unsat)
    (hlem : ∀ M : Model p.sig, p.Holds M p.asserts → p.Holds M p.lemmas) :
    ∀ M : Model p.sig, ¬ p.Holds M p.asserts :=
  fun M hA => hc0 M ⟨hA, hlem M hA⟩

/-- Hole-free equivalence: when `p.lemmas` is empty, `p.Unsat` is equivalent to `AssertsUnsat`. -/
theorem unsat_iff_assertsUnsat_of_lemmas_empty {p : Prob} (hemp : p.lemmas.isEmpty = true) :
    p.Unsat ↔ Prob.AssertsUnsat p := by
  have hnil : p.lemmas.toList = [] := by
    have hsz : p.lemmas.size = 0 := by simpa [Array.isEmpty] using hemp
    exact List.eq_nil_of_length_eq_zero (by simpa using hsz)
  constructor
  · intro hU M hA
    apply hU M
    refine ⟨hA, ?_⟩
    intro tid hmem
    rw [hnil] at hmem
    cases hmem
  · intro hA M hSat
    exact hA M hSat.1

/-- Per-slot LEP soundness bridge: discharging every slot `k < p.lemmas.size` independently
under `p.asserts` establishes `Prob.AssertsUnsat p`. -/
theorem unsat_of_lemmas_each (p : Prob)
    (hc0 : p.Unsat)
    (heach : ∀ (k : Nat) (hk : k < p.lemmas.size), LemmaImplied p p.lemmas[k]) :
    Prob.AssertsUnsat p := by
  apply unsat_of_implied_lemmas p hc0
  intro M hA tid hmem
  rcases List.mem_iff_getElem.mp hmem with ⟨k, hkL, hget⟩
  have hk : k < p.lemmas.size := by simpa using hkL
  have htid : p.lemmas[k] = tid := by simpa using hget
  rcases heach k hk with ⟨hLt, hImp⟩
  rw [← htid]
  exact ⟨hLt, hImp M hA⟩

/-- Sequential inductive LEP lemma chain (`<= std3`): discharging each lemma slot `k` given
`p.asserts` and all earlier lemmas `0 ..< k` establishes `Prob.AssertsUnsat p`. -/
theorem unsat_of_lemma_chain (p : Prob)
    (hc0 : p.Unsat)
    (hchain : ∀ (k : Nat) (hk : k < p.lemmas.size),
      (p.lemmas[k]).toNat < p.nodes.size ∧
      ∀ M : Model p.sig, p.Holds M p.asserts →
        (∀ (j : Nat) (hj : j < k),
          dynHolds (p.evalTerm M (p.lemmas[j]'(Nat.lt_trans hj hk)))) →
        dynHolds (p.evalTerm M p.lemmas[k])) :
    Prob.AssertsUnsat p := by
  have hAll : ∀ (M : Model p.sig), p.Holds M p.asserts →
      ∀ (k : Nat) (hk : k < p.lemmas.size),
        (p.lemmas[k]).toNat < p.nodes.size ∧ dynHolds (p.evalTerm M p.lemmas[k]) := by
    intro M hA k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro hk
      rcases hchain k hk with ⟨hLt, hStep⟩
      refine ⟨hLt, hStep M hA fun j hj => (ih j hj (Nat.lt_trans hj hk)).2⟩
  apply unsat_of_implied_lemmas p hc0
  intro M hA tid hmem
  rcases List.mem_iff_getElem.mp hmem with ⟨k, hkL, hget⟩
  have hk : k < p.lemmas.size := by simpa using hkL
  have htid : p.lemmas[k] = tid := by simpa using hget
  rw [← htid]
  exact hAll M hA k hk

/-- Direct composition of L3 `Rules.ProofOk` with LEP lemma discharge (`<= std3`). -/
theorem proofOk_assertsUnsat_of_lemmas {R : StepRulePred} (hSound : StepRuleSound R)
    {p : Prob} {c : Cert} (hOk : ProofOk R p c)
    (hlem : Prob.LemmasImplied p) :
    Prob.AssertsUnsat p :=
  unsat_of_implied_lemmas p (ProofOk_unsat hSound hOk) hlem

/-- Direct composition of L3 `Rules.ProofOk` with sequential LEP lemma chains (`<= std3`). -/
theorem proofOk_assertsUnsat_of_lemma_chain {R : StepRulePred} (hSound : StepRuleSound R)
    {p : Prob} {c : Cert} (hOk : ProofOk R p c)
    (hchain : ∀ (k : Nat) (hk : k < p.lemmas.size),
      (p.lemmas[k]).toNat < p.nodes.size ∧
      ∀ M : Model p.sig, p.Holds M p.asserts →
        (∀ (j : Nat) (hj : j < k),
          dynHolds (p.evalTerm M (p.lemmas[j]'(Nat.lt_trans hj hk)))) →
        dynHolds (p.evalTerm M p.lemmas[k])) :
    Prob.AssertsUnsat p :=
  unsat_of_lemma_chain p (ProofOk_unsat hSound hOk) hchain

end

end LeanQbe.T.Examples.Cpc.Outer
