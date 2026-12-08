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

/-!
# Shared Algebraic Datatype Rules (`0x00D0..0x00D8`) (`Cpc.Rules.Datatypes`)

Canonical L3 specification and `<= std3` soundness theorems for the algebraic datatype axiom
rules (`dtSplit`, `dtInjective`, `dtClash`, `dtCollapseSelector`, `dtCollapseTester`, `dtCycle`,
`dtTesterSplit`, `dtConsEq`) under `dtModelPred`, shared by `Cpc` and `Sundance`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cpc.Rules

open LeanQbe.T.Examples.Cpc.SmtLib2
open LeanQbe.T.Examples.Cpc.SmtLib2.Ops
open LeanQbe.T.Examples.Cpc.Wire
open LeanQbe.T.Examples.Cpc.Dag

@[expose] public section

/-- L3 `StepRulePred` for Phase-1 algebraic datatype rules (`0x00D0..0x00D8`) over `DagView`,
justified by `DtModelAxioms p.sig (probToDtDecls p)`. -/
def dtRulePred : StepRulePred :=
  fun p c step premTerms =>
    ∃ opc : StepOp,
      StepOp.ofUInt16? step.header.opc = some opc ∧
      isDtStepOp opc = true ∧
      ∀ (M : Model p.sig),
        DtModelAxioms p.sig (Wire.probToDtDecls p) M →
        (∀ t ∈ premTerms, dagHolds p c ((DagView.mk p c).liftModel M) t) →
        dagHolds p c ((DagView.mk p c).liftModel M) step.header.concl

end

/-! ## Algebraic Datatype Axiom Soundness Theorems (`<= std3`) -/

/-- `StepOp.dtSplit` / `StepOp.dtTesterSplit` (`0x00D0`, `0x00D7`): exhaustiveness. -/
public theorem dtSplit_sound {sig : Sig} {dts : List DtDecl} {M : Model sig}
    (hdt : DtModelAxioms sig dts M) {d : DtDecl} (hd : d ∈ dts) (x : M.D d.dtId) :
    ∃ c ∈ d.ctors, isCtorVal M d.dtId c.ctorSym x :=
  hdt.exhaustive d hd x

/-- `StepOp.dtInjective` (`0x00D1`): constructor injectivity. -/
public theorem dtInjective_sound {sig : Sig} {dts : List DtDecl} {M : Model sig}
    (hdt : DtModelAxioms sig dts M) {d : DtDecl} (hd : d ∈ dts) {c : DtCtorDecl}
    (hcMem : c ∈ d.ctors)
    (hc : c.ctorSym < sig.funs.length)
    (hret : (sig.funs.get ⟨c.ctorSym, hc⟩).ret = .dt d.dtId)
    {a₁ a₂ : M.Args (sig.funs.get ⟨c.ctorSym, hc⟩).args}
    (heq : castSortVal hret (M.symApply ⟨c.ctorSym, hc⟩ a₁) =
           castSortVal hret (M.symApply ⟨c.ctorSym, hc⟩ a₂)) :
    a₁ = a₂ :=
  hdt.injective d hd c hcMem hc hret a₁ a₂ heq

/-- `StepOp.dtClash` (`0x00D2`): distinct constructors produce distinct values. -/
public theorem dtClash_sound {sig : Sig} {dts : List DtDecl} {M : Model sig}
    (hdt : DtModelAxioms sig dts M) {d : DtDecl} (hd : d ∈ dts)
    {c₁ c₂ : DtCtorDecl} (h1 : c₁ ∈ d.ctors) (h2 : c₂ ∈ d.ctors) (hne : c₁.ctorSym ≠ c₂.ctorSym)
    (hc₁ : c₁.ctorSym < sig.funs.length)
    (hr₁ : (sig.funs.get ⟨c₁.ctorSym, hc₁⟩).ret = .dt d.dtId)
    (a₁ : M.Args (sig.funs.get ⟨c₁.ctorSym, hc₁⟩).args)
    (hc₂ : c₂.ctorSym < sig.funs.length)
    (hr₂ : (sig.funs.get ⟨c₂.ctorSym, hc₂⟩).ret = .dt d.dtId)
    (a₂ : M.Args (sig.funs.get ⟨c₂.ctorSym, hc₂⟩).args) :
    castSortVal hr₁ (M.symApply ⟨c₁.ctorSym, hc₁⟩ a₁) ≠
      castSortVal hr₂ (M.symApply ⟨c₂.ctorSym, hc₂⟩ a₂) :=
  hdt.disjoint d hd c₁ h1 c₂ h2 hne hc₁ hr₁ a₁ hc₂ hr₂ a₂

/-- `StepOp.dtCollapseSelector` (`0x00D3`): `sel_j (ctor a_0 ... a_{k-1}) = a_j`. -/
public theorem dtCollapseSelector_sound {sig : Sig} {dts : List DtDecl} {M : Model sig}
    (hdt : DtModelAxioms sig dts M) {d : DtDecl} (hd : d ∈ dts)
    {c : DtCtorDecl} (hcMem : c ∈ d.ctors)
    (hc : c.ctorSym < sig.funs.length)
    (hret : (sig.funs.get ⟨c.ctorSym, hc⟩).ret = .dt d.dtId)
    (j : Fin (sig.funs.get ⟨c.ctorSym, hc⟩).args.length)
    {selSym : Nat} (hselMem : c.selSyms[j.val]? = some selSym)
    (hsel : selSym < sig.funs.length)
    (hdom : (sig.funs.get ⟨selSym, hsel⟩).args = [.dt d.dtId])
    (hcod : (sig.funs.get ⟨selSym, hsel⟩).ret = (sig.funs.get ⟨c.ctorSym, hc⟩).args.get j)
    (args : M.Args (sig.funs.get ⟨c.ctorSym, hc⟩).args) :
    castSortVal hcod (M.symApply ⟨selSym, hsel⟩
      (hdom ▸ ArgsVal.cons (castSortVal hret (M.symApply ⟨c.ctorSym, hc⟩ args)) ArgsVal.nil)) =
      argsValGet args j :=
  hdt.selector d hd c hcMem hc hret j selSym hselMem hsel hdom hcod args

/-- `StepOp.dtCollapseTester` (`0x00D4`, positive case): `is_c (c args)` holds. -/
public theorem dtCollapseTester_pos_sound {sig : Sig} (M : Model sig) {dtId ctorSym : Nat}
    (hc : ctorSym < sig.funs.length)
    (hret : (sig.funs.get ⟨ctorSym, hc⟩).ret = .dt dtId)
    (args : M.Args (sig.funs.get ⟨ctorSym, hc⟩).args) :
    isCtorVal M dtId ctorSym (castSortVal hret (M.symApply ⟨ctorSym, hc⟩ args)) :=
  ⟨hc, hret, args, rfl⟩

/-- `StepOp.dtCollapseTester` (`0x00D4`, negative case): `c₁ ≠ c₂ → ¬ is_{c₁} (c₂ args)`. -/
public theorem dtCollapseTester_neg_sound {sig : Sig} {dts : List DtDecl} {M : Model sig}
    (hdt : DtModelAxioms sig dts M) {d : DtDecl} (hd : d ∈ dts)
    {c₁ c₂ : DtCtorDecl} (h1 : c₁ ∈ d.ctors) (h2 : c₂ ∈ d.ctors) (hne : c₁.ctorSym ≠ c₂.ctorSym)
    (hc₂ : c₂.ctorSym < sig.funs.length)
    (hr₂ : (sig.funs.get ⟨c₂.ctorSym, hc₂⟩).ret = .dt d.dtId)
    (a₂ : M.Args (sig.funs.get ⟨c₂.ctorSym, hc₂⟩).args) :
    ¬ isCtorVal M d.dtId c₁.ctorSym (castSortVal hr₂ (M.symApply ⟨c₂.ctorSym, hc₂⟩ a₂)) := by
  rintro ⟨hc₁, hr₁, a₁, heq⟩
  exact hdt.disjoint d hd c₁ h1 c₂ h2 hne hc₁ hr₁ a₁ hc₂ hr₂ a₂ heq

/-- `StepOp.dtCycle` (`0x00D6`): occurs-check refutes any nonempty proper subterm cycle. -/
public theorem dtCycle_sound {sig : Sig} {dts : List DtDecl} {M : Model sig}
    (hdt : DtModelAxioms sig dts M) {dtId : Nat} {x y : M.D dtId}
    (hcyc : DtSubtermChain M dts ⟨dtId, x⟩ ⟨dtId, y⟩) :
    x ≠ y := by
  intro heq
  subst heq
  exact SmtLib2.dtSubtermChain_irrefl hdt ⟨dtId, x⟩ hcyc

/-- `StepOp.dtTesterSplit` (`0x00D7`): disjunction of constructor testers covers `M.D d.dtId`. -/
public theorem dtTesterSplit_sound {sig : Sig} {dts : List DtDecl} {M : Model sig}
    (hdt : DtModelAxioms sig dts M) {d : DtDecl} (hd : d ∈ dts) (x : M.D d.dtId) :
    Core.smtOrN (d.ctors.map fun c => isCtorVal M d.dtId c.ctorSym x) := by
  rcases hdt.exhaustive d hd x with ⟨c, hc, his⟩
  exact (Core.orN_iff _).mpr ⟨isCtorVal M d.dtId c.ctorSym x, List.mem_map.mpr ⟨c, hc, rfl⟩, his⟩

/-- `StepOp.dtConsEq` (`0x00D8`): when `isCtorVal M d.dtId c.ctorSym x` holds, `x` is
reconstructed identically from its constructor applied to its underlying arguments. -/
public theorem dtConsEq_sound {sig : Sig} {dts : List DtDecl} {M : Model sig}
    (_hdt : DtModelAxioms sig dts M) {d : DtDecl} {c : DtCtorDecl} {x : M.D d.dtId}
    (his : isCtorVal M d.dtId c.ctorSym x) :
    ∃ (hc : c.ctorSym < sig.funs.length)
      (hret : (sig.funs.get ⟨c.ctorSym, hc⟩).ret = .dt d.dtId)
      (args : M.Args (sig.funs.get ⟨c.ctorSym, hc⟩).args),
      x = castSortVal hret (M.symApply ⟨c.ctorSym, hc⟩ args) := by
  rcases his with ⟨hc, hret, args, heq⟩
  exact ⟨hc, hret, args, heq.symm⟩

/-- **L3 Soundness of `dtRulePred` under `dtModelPred` (`<= std3`).** -/
public theorem dtRulePred_sound : StepRuleSoundUnder dtModelPred dtRulePred := by
  intro p c step premTerms _ hR M hdt hprems
  rcases hR with ⟨_, _, _, hhold⟩
  exact hhold M hdt hprems

end LeanQbe.T.Examples.Cpc.Rules
