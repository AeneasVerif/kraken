/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cpc.SmtLib2.Sort
public import LeanQbe.T.Examples.Cpc.SmtLib2.RealField
public import LeanQbe.T.Examples.Cpc.SmtLib2.Value
public import LeanQbe.T.Examples.Cpc.SmtLib2.Model
public import LeanQbe.T.Examples.Cpc.SmtLib2.Ops
public import LeanQbe.T.Examples.Cpc.SmtLib2.Datatypes
public import LeanQbe.T.Examples.Cpc.Wire.Format
public import LeanQbe.T.Examples.Cpc.Wire.Opcodes
public import LeanQbe.T.Examples.Cpc.Wire.Decode
public import LeanQbe.T.Examples.Cpc.Wire.Wf
public import LeanQbe.T.Examples.Cpc.Dag.View
public import LeanQbe.T.Examples.Cpc.Dag.Typing
public import LeanQbe.T.Examples.Cpc.Dag.Eval
public import LeanQbe.T.Examples.Cpc.Dag.Sound

/-!
# CPC L3 Replay Spec (`ProofOk`), `ModelPred` & `ProofOk → Unsat` (`Cpc.Rules.Proof`)

Rebased directly on the canonical `Cpc.Dag.{View,Typing,Eval,Sound}` layer (zero duplicate DAG
semantics/typing code) and parameterized by `ModelPred : (p : Prob) → Model p.sig → Prop` so a
single L3 soundness theorem serves both CPC Phase 0–2 (`anyModelPred`) and Sundance / CPC Phase 3
(`dtModelPred`):

1. **Thin aliases over `Dag.DagView`**: `dagTotalSorts`, `dagTotalSyms`, `dagTotalNodes`,
   `dagResolvedSorts`, `dagSortOf`, `dagNodeRec?`, `dagNodeSort`, `dagSig`, `dagEvalNode`,
   `dagEvalTerm`, `dagHolds`, `isFalseNodeB`.
2. **Model-predicate parameterized soundness**: `ModelPred`, `anyModelPred`, `dtModelPred`,
   `Prob.UnsatUnder`, `StepRulePred`, `StepRuleSoundUnder`, `StepRuleSound`, and `noExtraRule`.
3. **Scope-stack invariant & replay transitions (`ProofOk`)**: `ReplayScope`, `ReplayState`,
   `ScopeStackWf`, `ActiveScopeHyps`, `ReplayInv`, `StepOk`, `StepsOk`, and `ProofOk`.
4. **Main soundness theorems (`<= std3`)**: `ProofOk_unsatUnder`, `ProofOk_unsat`, and
   `ProofOk_control_unsat`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cpc.Rules

open LeanQbe.T.Examples.Cpc.SmtLib2
open LeanQbe.T.Examples.Cpc.Wire
open LeanQbe.T.Examples.Cpc.Dag

@[expose] public section

/-! ## 1. Combined `(PROB, CERT)` DAG Accessors (Delegated to `Cpc.Dag.DagView`) -/

/-- Total sort count across `PROB.SORT` and `CERT.SORTX`. -/
abbrev dagTotalSorts (p : Prob) (c : Cert) : Nat :=
  (DagView.mk p c).nSorts

/-- Total symbol count across `PROB.SYM` and `CERT.SYMX`. -/
abbrev dagTotalSyms (p : Prob) (c : Cert) : Nat :=
  (DagView.mk p c).nSyms

/-- Total DAG node count across `PROB.NODE` and `CERT.NODEX`. -/
abbrev dagTotalNodes (p : Prob) (c : Cert) : Nat :=
  (DagView.mk p c).nNodes

/-- Total sort resolution across `PROB.SORT ++ CERT.SORTX` (extends `p.resolvedSorts`). -/
abbrev dagResolvedSorts (p : Prob) (c : Cert) : Array SmtSort :=
  (DagView.mk p c).resolvedSorts

/-- Sort denoted by global `SortId` `sid` in `(p, c)` (defaults to `.bool` out of bounds). -/
abbrev dagSortOf (p : Prob) (c : Cert) (sid : Nat) : SmtSort :=
  (DagView.mk p c).sortOf sid

/-- Look up global `NodeRec` at index `idx` in `(p, c)`. -/
abbrev dagNodeRec? (p : Prob) (c : Cert) (idx : Nat) : Option NodeRec :=
  (DagView.mk p c).nodeRec? idx

/-- Declared sort of global node `idx` in `(p, c)`. -/
abbrev dagNodeSort (p : Prob) (c : Cert) (idx : Nat) : SmtSort :=
  (DagView.mk p c).nodeSort idx

/-- Combined first-order SMT-LIB 2.6 signature over `PROB ‖ CERT`. -/
abbrev dagSig (p : Prob) (c : Cert) : Sig :=
  (DagView.mk p c).sig

/-- Well-founded denotational evaluation of global DAG node `i` in `(p, c)`. -/
noncomputable abbrev dagEvalNode (p : Prob) (c : Cert) (M : Model (dagSig p c)) (i : Nat)
    (env : VarEnv M.R M.U M.D) : DynVal M.R M.U M.D :=
  (DagView.mk p c).evalDagNode M i env

/-- Closed top-level denotation of `TermId` `tid` in `(p, c)` under model `M`. -/
noncomputable abbrev dagEvalTerm (p : Prob) (c : Cert) (M : Model (dagSig p c)) (tid : TermId) :
    DynVal M.R M.U M.D :=
  (DagView.mk p c).evalDagTerm M tid

/-- Proposition asserting that global node `tid` evaluates to a true Boolean formula in `M`. -/
abbrev dagHolds (p : Prob) (c : Cert) (M : Model (dagSig p c)) (tid : TermId) : Prop :=
  (DagView.mk p c).holdsTerm M tid

/-- True iff `tid` is a canonical `boolFalse` constant node in `(p, c)`. -/
abbrev isFalseNodeB (p : Prob) (c : Cert) (tid : TermId) : Bool :=
  (DagView.mk p c).isFalseNodeB tid

/-! ## 2. Model Predicates, Pass-1 Tables, `StepRulePred`, Scope Stack & `ProofOk` -/

/-- Model-class predicate parameterizing L3 soundness (`anyModelPred` for QF/Core–BV–Arith–Seq;
`dtModelPred` for algebraic datatypes). -/
abbrev ModelPred := (p : Prob) → Model p.sig → Prop

/-- Unconstrained SMT-LIB 2.6 model predicate (CPC Phase 0–2). -/
def anyModelPred : ModelPred := fun _ _ => True

/-- Algebraic datatype model predicate enforcing `DtModelAxioms` on `probToDtDecls p`. -/
def dtModelPred : ModelPred := fun p M =>
  DtModelAxioms p.sig (Wire.probToDtDecls p) M

/-- Unsatisfiability of `p` restricted to models satisfying `MP p M`. -/
def Prob.UnsatUnder (MP : ModelPred) (p : Prob) : Prop :=
  ∀ M : Model p.sig, MP p M → ¬ (p.Holds M p.asserts ∧ p.Holds M p.lemmas)

/-- Pass-1 DAG well-formedness for `(p, c)` yielding validated `(allSorts, allSyms, allNodes)`. -/
def DagTablesWf (p : Prob) (c : Cert) (allSorts : Array SmtSort)
    (allSyms : Array (SymKind × FunSig)) (allNodes : Array ValidNodeInfo) : Prop :=
  p.WellFramed ∧ c.WellFramed ∧
  ∃ pSorts pSyms pNodes,
    validateProbTables? p = some (pSorts, pSyms, pNodes) ∧
    resolveSortTable? c.sortsX.toList pSorts = some allSorts ∧
    resolveSymTable? c.poolX allSorts c.symsX.toList pSyms = some allSyms ∧
    validateNodeTable? c.poolX c.litsX allSorts allSyms c.nodesX.toList pNodes = some allNodes

/-- Existential Pass-1 DAG well-formedness predicate on `(p, c)`. -/
def DagWfTables (p : Prob) (c : Cert) : Prop :=
  ∃ allSorts allSyms allNodes, DagTablesWf p c allSorts allSyms allNodes

/-- Relational soundness predicate for non-control proof rules (Phases 1–4 plug in here). -/
abbrev StepRulePred :=
  (p : Prob) → (c : Cert) → (step : StepRec) → (premTerms : List TermId) → Prop

/-- Phase-0 control-only extra-rule predicate: rejects all non-control opcodes fail-closed. -/
def noExtraRule : StepRulePred :=
  fun _ _ _ _ => False

/-- Model-predicate parameterized semantic soundness contract for an extra rule predicate `R`. -/
def StepRuleSoundUnder (MP : ModelPred) (R : StepRulePred) : Prop :=
  ∀ (p : Prob) (c : Cert) (step : StepRec) (premTerms : List TermId),
    DagWfTables p c →
    R p c step premTerms →
    ∀ (M : Model p.sig),
      MP p M →
      (∀ t ∈ premTerms, dagHolds p c ((DagView.mk p c).liftModel M) t) →
      dagHolds p c ((DagView.mk p c).liftModel M) step.header.concl

/-- Unconstrained semantic soundness contract for an extra rule predicate `R`. -/
def StepRuleSound (R : StepRulePred) : Prop :=
  ∀ (p : Prob) (c : Cert) (step : StepRec) (premTerms : List TermId),
    DagWfTables p c →
    R p c step premTerms →
    ∀ (M : Model (dagSig p c)),
      (∀ t ∈ premTerms, dagHolds p c M t) →
      dagHolds p c M step.header.concl

/-- One open `PUSH` frame `(startStep, hypTid)` on the replay scope stack. -/
structure ReplayScope where
  startStep : Nat
  hypTid    : TermId

/-- Abstract L3 replay state across `CERT.STEP` transitions. -/
structure ReplayState where
  stepIdx : Nat
  facts   : Array (Option TermId)
  scopes  : List ReplayScope

/-- Initial L3 replay state before step `0`. -/
def ReplayState.init : ReplayState :=
  { stepIdx := 0, facts := #[], scopes := [] }

/-- Strictly descending scope start indices, all strictly below `bound`. -/
def ScopeStackWf : Nat → List ReplayScope → Prop
  | _, [] => True
  | bound, sc :: rest => sc.startStep < bound ∧ ScopeStackWf sc.startStep rest

/-- Resolve premise `FactId`s against `st.facts`, enforcing strict causality (`pf < st.stepIdx`)
and liveness (`st.facts[pf]? = some (some tid)`). -/
def resolvePrems? (st : ReplayState) : List FactId → Option (List TermId)
  | [] => some []
  | pf :: rest =>
    if pf.toNat < st.stepIdx then
      match st.facts[pf.toNat]? with
      | some (some tid) =>
        match resolvePrems? st rest with
        | some tids => some (tid :: tids)
        | none => none
      | _ => none
    else none

/-- Fact-table update condition for `POP`: preserves all indices `< pushIdx`, clears all
indices in `[pushIdx, stepIdx)` to `none`, and records `some concl` at `stepIdx`. -/
def PopFactsUpdated (oldFacts newFacts : Array (Option TermId))
    (pushIdx stepIdx : Nat) (concl : TermId) : Prop :=
  newFacts.size = stepIdx + 1 ∧
  newFacts[stepIdx]? = some (some concl) ∧
  (∀ j, j < pushIdx → newFacts[j]? = oldFacts[j]?) ∧
  (∀ j, pushIdx ≤ j → j < stepIdx → newFacts[j]? = some none)

/-- Single-step L3 transition relation (`ASSUME`, `LEMMA`, `PUSH`, `POP`, or extra rule `R`). -/
def StepOk (R : StepRulePred) (p : Prob) (c : Cert) (allNodes : Array ValidNodeInfo)
    (st : ReplayState) (step : StepRec) (st' : ReplayState) : Prop :=
  step.header.flags = stepFlagNone ∧
  step.frameValidB = true ∧
  (∃ hConcl : step.header.concl.toNat < allNodes.size,
    allNodes[step.header.concl.toNat].sort = .bool) ∧
  ∃ opc premTerms,
    StepOp.ofUInt16? step.header.opc = some opc ∧
    resolvePrems? st step.prems.toList = some premTerms ∧
    let pushNext : ReplayState :=
      { stepIdx := st.stepIdx + 1, facts := st.facts.push (some step.header.concl),
        scopes := st.scopes }
    opc.casesCtrl
      (st.scopes = [] ∧ step.prems.size = 0 ∧
        (∃ slot : UInt32, step.args.toList = [slot] ∧
          ∃ hSlot : slot.toNat < p.asserts.size, p.asserts[slot.toNat] = step.header.concl) ∧
        st' = pushNext)
      (step.prems.size = 0 ∧
        (∃ slot : UInt32, step.args.toList = [slot] ∧
          ∃ hSlot : slot.toNat < p.lemmas.size, p.lemmas[slot.toNat] = step.header.concl) ∧
        st' = pushNext)
      (step.prems.size = 0 ∧ step.args.size = 0 ∧
        st.scopes.length + 1 ≤ c.header.maxDepth.toNat ∧
        st' = { stepIdx := st.stepIdx + 1
                facts   := st.facts.push (some step.header.concl)
                scopes  := ⟨st.stepIdx, step.header.concl⟩ :: st.scopes })
      (∃ sc rest bodyTid,
        st.scopes = sc :: rest ∧
        step.prems.size = 1 ∧ step.args.size = 0 ∧
        premTerms = [bodyTid] ∧
        isImpliesNodeB p c step.header.concl sc.hypTid bodyTid = true ∧
        st'.stepIdx = st.stepIdx + 1 ∧
        st'.scopes = rest ∧
        PopFactsUpdated st.facts st'.facts sc.startStep st.stepIdx step.header.concl)
      (R p c step premTerms ∧ st' = pushNext)

end

public section

/-- Multi-step L3 replay derivation across a list of `StepRec`s. -/
inductive StepsOk (R : StepRulePred) (p : Prob) (c : Cert) (allNodes : Array ValidNodeInfo) :
    ReplayState → List StepRec → ReplayState → Prop where
  | nil (st : ReplayState) : StepsOk R p c allNodes st [] st
  | cons {st st1 st2 : ReplayState} {s : StepRec} {ss : List StepRec} :
      StepOk R p c allNodes st s st1 →
      StepsOk R p c allNodes st1 ss st2 →
      StepsOk R p c allNodes st (s :: ss) st2

/-- Ruling 2 L3 `ProofOk`: valid Pass-1 DAG tables plus valid step replay ending at scope depth
`0` with the final step concluding `boolFalse`. -/
@[expose] def ProofOk (R : StepRulePred) (p : Prob) (c : Cert) : Prop :=
  ∃ allSorts allSyms allNodes stFin lastTid,
    DagTablesWf p c allSorts allSyms allNodes ∧
    StepsOk R p c allNodes ReplayState.init c.steps.toList stFin ∧
    stFin.scopes = [] ∧
    0 < stFin.stepIdx ∧
    stFin.facts[stFin.stepIdx - 1]? = some (some lastTid) ∧
    isFalseNodeB p c lastTid = true

/-- Strip `steps`/`aux` from `c` while leaving all Pass-1 extension tables (`sortsX..litsX`)
definitionally unchanged, lifting `DagTablesWf p c` directly to `(DagView.mk p _).Wf`. -/
abbrev stripCertSteps (c : Cert) : Cert :=
  { c with
    header := { c.header with nSteps := 0, stepWords := 0 }
    steps := #[] }

deriving instance DecidableEq, Repr, BEq, Inhabited for ReplayScope, ReplayState

/-- All open scope hypotheses opened at or before fact index `j` hold in `M`. -/
def ActiveScopeHyps (p : Prob) (c : Cert) (M : Model (dagSig p c))
    (scopes : List ReplayScope) (j : Nat) : Prop :=
  ∀ sc ∈ scopes, sc.startStep ≤ j → dagHolds p c M sc.hypTid

/-- All currently open scope hypotheses hold in `M`. -/
def AllScopeHyps (p : Prob) (c : Cert) (M : Model (dagSig p c))
    (scopes : List ReplayScope) : Prop :=
  ∀ sc ∈ scopes, dagHolds p c M sc.hypTid

/-- L3 replay invariant: fact table length matches `stepIdx`, scope stack is strictly ordered,
and every live fact `j` holds in `M` under all open scopes opened at or before `j`. -/
def ReplayInv (p : Prob) (c : Cert) (M : Model (dagSig p c)) (st : ReplayState) : Prop :=
  st.facts.size = st.stepIdx ∧
  ScopeStackWf st.stepIdx st.scopes ∧
  (∀ j tid, st.facts[j]? = some (some tid) →
    tid.toNat < dagTotalNodes p c ∧
    (ActiveScopeHyps p c M st.scopes j → dagHolds p c M tid))
end

/-! ## 3. Thin `Cpc.Dag.*` Bridges (`<= std3`, zero duplicated DAG proofs) -/

private theorem bool_and_strip {p a1 a2 b1 b2 a3 : Bool}
    (h : ((((p && a1) && a2) && b1) && b2) && a3 = true) :
    ((((p && true) && true) && b1) && b2) && true = true := by
  have h1 := (Bool.and_eq_true _ _).mp h
  have h2 := (Bool.and_eq_true _ _).mp h1.1
  have h3 := (Bool.and_eq_true _ _).mp h2.1
  have h4 := (Bool.and_eq_true _ _).mp h3.1
  have h5 := (Bool.and_eq_true _ _).mp h4.1
  rw [h5.1, h3.2, h2.2]; rfl
private theorem stripCertSteps_wellFramed {c : Cert} (hc : c.WellFramed) :
    (stripCertSteps c).WellFramed := by
  unfold Cert.WellFramed Cert.wellFramedB at hc ⊢
  exact bool_and_strip hc
private theorem dagTablesWf_validateTables {p : Prob} {c : Cert} {allSorts allSyms allNodes}
    (hdag : DagTablesWf p c allSorts allSyms allNodes) :
    (DagView.mk p (stripCertSteps c)).validateTables? = some (allSorts, allSyms, allNodes) := by
  rcases hdag with ⟨_, hcw, pSorts, pSyms, pNodes, hvp, hs, hy, hn⟩
  have hcw' : (stripCertSteps c).wellFramedB = true := stripCertSteps_wellFramed hcw
  unfold DagView.validateTables?
  dsimp only
  rw [hcw']
  dsimp only [Bool.not_true, Bool.false_eq_true, ite_false, bind, Option.bind]
  rw [hvp]; dsimp only [bind, Option.bind]
  rw [hs]; dsimp only [bind, Option.bind]
  rw [hy]; dsimp only [bind, Option.bind]
  rw [hn]; rfl

/-- Lift `DagTablesWf p c` directly to `(DagView.mk p (stripCertSteps c)).Wf`. -/
public theorem dagView_wf_of_dagTablesWf {p : Prob} {c : Cert} {allSorts allSyms allNodes}
    (hdag : DagTablesWf p c allSorts allSyms allNodes) :
    (DagView.mk p (stripCertSteps c)).Wf := by
  rw [DagView.wf_iff_validateTables]
  exact ⟨allSorts, allSyms, allNodes, dagTablesWf_validateTables hdag, rfl⟩

public theorem dagTablesWf_probWf {p : Prob} {c : Cert} {allSorts allSyms allNodes}
    (hdag : DagTablesWf p c allSorts allSyms allNodes) : p.Wf := by
  rcases hdag with ⟨_, _, pSorts, pSyms, pNodes, hvp, _, _, _⟩
  unfold Prob.Wf Prob.checkWf
  rw [hvp]; rfl
private theorem resolveBinderVars?_stripCertSteps (p : Prob) (c : Cert) :
    ∀ cs : List Nat,
      (DagView.mk p (stripCertSteps c)).resolveBinderVars? cs =
      (DagView.mk p c).resolveBinderVars? cs
  | [] => rfl
  | x :: xs => by
    dsimp only [DagView.resolveBinderVars?]
    rw [resolveBinderVars?_stripCertSteps p c xs]; rfl
private theorem evalDagStep?_stripCertSteps (p : Prob) (c : Cert) (M : Model (dagSig p c))
    (i : Nat) (f : ∀ y < i, VarEnv M.R M.U M.D → DynVal M.R M.U M.D)
    (env : VarEnv M.R M.U M.D) :
    evalDagStep? (DagView.mk p (stripCertSteps c)) M i f env =
    evalDagStep? (DagView.mk p c) M i f env := by
  unfold evalDagStep?
  have hrb : (DagView.mk p (stripCertSteps c)).resolveBinderVars? =
      (DagView.mk p c).resolveBinderVars? :=
    funext (resolveBinderVars?_stripCertSteps p c)
  rw [hrb]; rfl

/-- `evalDagNode` is invariant under `stripCertSteps` (which only clears `c.steps`). -/
public theorem evalDagNode_stripCertSteps (p : Prob) (c : Cert) (M : Model (dagSig p c)) :
    ∀ (i : Nat) (env : VarEnv M.R M.U M.D),
      (DagView.mk p (stripCertSteps c)).evalDagNode M i env = dagEvalNode p c M i env := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro env
    have hL := (DagView.mk p (stripCertSteps c)).evalDagNode_eq M i env
    have hR := (DagView.mk p c).evalDagNode_eq M i env
    refine hL.trans (Eq.trans ?_ hR.symm)
    have hfn : (fun (y : Nat) (_ : y < i) (env' : VarEnv M.R M.U M.D) =>
        (DagView.mk p (stripCertSteps c)).evalDagNode M y env') =
      (fun (y : Nat) (_ : y < i) (env' : VarEnv M.R M.U M.D) =>
        (DagView.mk p c).evalDagNode M y env') := by
      funext y hy env'; exact ih y hy env'
    unfold evalDagStep; rw [hfn, evalDagStep?_stripCertSteps]; rfl

public theorem dagTablesWf_allNodes_size {p : Prob} {c : Cert} {allSorts allSyms allNodes}
    (hdag : DagTablesWf p c allSorts allSyms allNodes) :
    allNodes.size = dagTotalNodes p c := by
  rcases DagView.validateTables?_inv (dagTablesWf_validateTables hdag) with
    ⟨_, _, _, _, _, _, _, _, _, _, _, hszN, _⟩
  exact hszN

public theorem dagSig_funs_take {p : Prob} {c : Cert} (_hwf : p.Wf) :
    (dagSig p c).funs.take p.sig.funs.length = p.sig.funs :=
  (DagView.mk p c).sig_funs_take

public theorem dagEvalNode_sort {p : Prob} {c : Cert} {allSorts allSyms allNodes}
    (hdag : DagTablesWf p c allSorts allSyms allNodes)
    (M : Model (dagSig p c)) (i : Nat) (hi : i < allNodes.size)
    (env : VarEnv M.R M.U M.D) :
    (dagEvalNode p c M i env).1 = allNodes[i].sort := by
  have hvt := dagTablesWf_validateTables hdag
  have hsz := dagTablesWf_allNodes_size hdag
  have hiN : i < (DagView.mk p (stripCertSteps c)).nNodes := by
    change i < dagTotalNodes p c; rw [← hsz]; exact hi
  have h1 := DagView.dagWf_evalDagNode_sort (dagView_wf_of_dagTablesWf hdag) M hiN env
  rw [evalDagNode_stripCertSteps] at h1
  rcases DagView.allNodes_node_spec hvt hiN with ⟨_, _, _, hget, hsort, _, _⟩
  rw [Array.getElem?_eq_getElem hi] at hget
  rcases Option.some.inj hget with rfl
  exact h1.trans hsort.symm

public theorem dagEvalNode_prob_eq {p : Prob} {c : Cert} (hwf : p.Wf)
    (hPfx : (dagSig p c).funs.take p.sig.funs.length = p.sig.funs)
    (M : Model p.sig) (i : Nat) (hi : i < p.nodes.size)
    (env : VarEnv M.R M.U M.D) :
    dagEvalNode p c (liftModel hPfx M) i env = p.evalNode M i env :=
  (DagView.mk p c).evalDagNode_lift_eq_prob hwf M hi env

public theorem dagHolds_of_probHolds {p : Prob} {c : Cert} (hwf : p.Wf)
    (hPfx : (dagSig p c).funs.take p.sig.funs.length = p.sig.funs)
    {M : Model p.sig} {ids : Array TermId} (hHolds : p.Holds M ids)
    {slot : Nat} (hSlot : slot < ids.size) :
    dagHolds p c (liftModel hPfx M) ids[slot] := by
  rcases hHolds ids[slot] (Array.getElem_mem_toList hSlot) with ⟨hlt, hdy⟩
  change dynHolds (dagEvalNode p c (liftModel hPfx M) ids[slot].toNat VarEnv.empty)
  rw [dagEvalNode_prob_eq hwf hPfx M _ hlt VarEnv.empty]
  exact hdy
private theorem bool_and4_12 {a b c d : Bool} (h : ((a && b) && c) && d = true) :
    a = true ∧ b = true :=
  (Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp h).1).1

public theorem dagHolds_false_elim {p : Prob} {c : Cert} {M : Model (dagSig p c)} {tid : TermId}
    (hf : isFalseNodeB p c tid = true) :
    ¬ dagHolds p c M tid := by
  unfold isFalseNodeB DagView.isFalseNodeB at hf
  cases hr : (DagView.mk p c).nodeRec? tid.toNat with
  | none => rw [hr] at hf; cases hf
  | some r =>
    rw [hr] at hf
    rcases bool_and4_12 hf with ⟨hopB, harB⟩
    have hop : r.op = NodeOp.boolFalse.toUInt16 := eq_of_beq hopB
    rw [arityCode_beq_iff] at harB
    change ¬ dynHolds ((DagView.mk p c).evalDagNode M tid.toNat VarEnv.empty)
    rw [(DagView.mk p c).evalDagNode_eq M tid.toNat VarEnv.empty]
    unfold evalDagStep evalDagStep?
    rw [hr]; dsimp only [bind, Option.bind]
    rw [hop, NodeOp.ofUInt16?_toUInt16, harB]
    exact False.elim

public theorem dagHolds_implies_of {p : Prob} {c : Cert} {allSorts allSyms allNodes}
    (hdag : DagTablesWf p c allSorts allSyms allNodes)
    (M : Model (dagSig p c)) {concl lhs rhs : TermId}
    (_hConcl : concl.toNat < allNodes.size)
    (hImp : isImpliesNodeB p c concl lhs rhs = true)
    (hFn : dagHolds p c M lhs → dagHolds p c M rhs) :
    dagHolds p c M concl := by
  have hiff :=
    (DagView.evalDagNode_isImpliesNodeB (dagView_wf_of_dagTablesWf hdag) M hImp VarEnv.empty).2.2.2
  change dynHolds (dagEvalNode p c M concl.toNat VarEnv.empty)
  rw [← evalDagNode_stripCertSteps]
  refine hiff.mpr fun hL => ?_
  change dynHolds ((DagView.mk p (stripCertSteps c)).evalDagNode M rhs.toNat VarEnv.empty)
  rw [evalDagNode_stripCertSteps]
  apply hFn
  change dynHolds (dagEvalNode p c M lhs.toNat VarEnv.empty)
  rw [← evalDagNode_stripCertSteps]
  exact hL

/-! ## 4. Scope-Stack Invariant & Main Induction (`ProofOk_unsatUnder`, `<= std3`) -/

public theorem noExtraRule_soundUnder (MP : ModelPred) : StepRuleSoundUnder MP noExtraRule :=
  fun _ _ _ _ _ hR => False.elim hR

public theorem noExtraRule_sound : StepRuleSound noExtraRule :=
  fun _ _ _ _ _ hR => False.elim hR

public theorem stepRuleSoundUnder_of_sound {MP : ModelPred} {R : StepRulePred}
    (hSound : StepRuleSound R) : StepRuleSoundUnder MP R :=
  fun p c step premTerms hdag hR M _ hprems =>
    hSound p c step premTerms hdag hR ((DagView.mk p c).liftModel M) hprems

public theorem scopeStackWf_lt_of_mem {bound : Nat} {scopes : List ReplayScope}
    (hwf : ScopeStackWf bound scopes) : ∀ sc ∈ scopes, sc.startStep < bound := by
  induction scopes generalizing bound with
  | nil => intro _ hm; cases hm
  | cons sc rest ih =>
    intro x hx; rcases hwf with ⟨hlt, hrest⟩
    rcases List.mem_cons.mp hx with rfl | hmem
    · exact hlt
    · exact Nat.lt_trans (ih hrest x hmem) hlt
public theorem scopeStackWf_mono {b1 b2 : Nat} {scopes : List ReplayScope}
    (hwf : ScopeStackWf b1 scopes) (hle : b1 ≤ b2) : ScopeStackWf b2 scopes := by
  cases scopes with
  | nil => trivial
  | cons sc rest => exact ⟨Nat.lt_of_lt_of_le hwf.1 hle, hwf.2⟩
public theorem activeScopeHyps_of_all {p : Prob} {c : Cert} {M : Model (dagSig p c)}
    {scopes : List ReplayScope} (hall : AllScopeHyps p c M scopes) (j : Nat) :
    ActiveScopeHyps p c M scopes j := fun sc hmem _ => hall sc hmem
public theorem allScopeHyps_of_active {p : Prob} {c : Cert} {M : Model (dagSig p c)}
    {bound : Nat} {scopes : List ReplayScope}
    (hwf : ScopeStackWf bound scopes) (hact : ActiveScopeHyps p c M scopes bound) :
    AllScopeHyps p c M scopes :=
  fun sc hmem => hact sc hmem (Nat.le_of_lt (scopeStackWf_lt_of_mem hwf sc hmem))
private theorem resolvePrems?_holds {p : Prob} {c : Cert} {M : Model (dagSig p c)}
    {st : ReplayState} {prems : List FactId} {premTerms : List TermId}
    (hInv : ReplayInv p c M st) (hall : AllScopeHyps p c M st.scopes)
    (hRes : resolvePrems? st prems = some premTerms) :
    ∀ t ∈ premTerms, dagHolds p c M t := by
  induction prems generalizing premTerms with
  | nil =>
    dsimp only [resolvePrems?] at hRes; rcases Option.some.inj hRes with rfl; intro _ hm; cases hm
  | cons pf rest ih =>
    dsimp only [resolvePrems?] at hRes
    by_cases hlt : pf.toNat < st.stepIdx
    · rw [ite_eq_left hlt] at hRes
      cases hf : st.facts[pf.toNat]? with
      | none => rw [hf] at hRes; cases hRes
      | some o =>
        rw [hf] at hRes; cases o with
        | none => cases hRes
        | some tid =>
          cases hRest : resolvePrems? st rest with
          | none => rw [hRest] at hRes; cases hRes
          | some tids =>
            rw [hRest] at hRes; rcases Option.some.inj hRes with rfl
            intro t ht; rcases List.mem_cons.mp ht with rfl | hmem
            · exact (hInv.2.2 pf.toNat t hf).2 (activeScopeHyps_of_all hall pf.toNat)
            · exact ih hRest t hmem
    · rw [ite_eq_right hlt] at hRes; cases hRes
private theorem replayInv_push {p : Prob} {c : Cert} {M : Model (dagSig p c)}
    {st : ReplayState} {concl : TermId} {scopes' : List ReplayScope}
    (hInv : ReplayInv p c M st) (hScWf' : ScopeStackWf (st.stepIdx + 1) scopes')
    (hOld : ∀ j, j < st.stepIdx → ActiveScopeHyps p c M scopes' j →
      ActiveScopeHyps p c M st.scopes j)
    (hTot : concl.toNat < dagTotalNodes p c)
    (hHold : ActiveScopeHyps p c M scopes' st.stepIdx → dagHolds p c M concl) :
    ReplayInv p c M { stepIdx := st.stepIdx + 1, facts := st.facts.push (some concl),
                      scopes := scopes' } := by
  rcases hInv with ⟨hSz, _, hFacts⟩
  refine ⟨by rw [Array.size_push, hSz], hScWf', fun j tid hfj => ?_⟩
  rcases Nat.lt_trichotomy j st.stepIdx with hlt | rfl | hgt
  · have hlt' : j < st.facts.size := hSz.symm ▸ hlt
    rw [Array.getElem?_push_lt hlt', ← Array.getElem?_eq_getElem hlt'] at hfj
    rcases hFacts j tid hfj with ⟨hTidLt, hH⟩; exact ⟨hTidLt, fun hAct => hH (hOld j hlt hAct)⟩
  · rw [← hSz, Array.getElem?_push_size] at hfj
    rcases Option.some.inj (Option.some.inj hfj) with rfl; exact ⟨hTot, hHold⟩
  · rw [Array.getElem?_eq_none (by rw [Array.size_push, hSz]; exact Nat.succ_le_of_lt hgt)] at hfj
    cases hfj

/-- Every valid L3 `StepOk` transition preserves `ReplayInv` under `MP p M`. -/
public theorem stepOk_preserves_inv_under {MP : ModelPred} {R : StepRulePred}
    (hSound : StepRuleSoundUnder MP R)
    {p : Prob} {c : Cert} {allSorts allSyms allNodes}
    (hdag : DagTablesWf p c allSorts allSyms allNodes)
    (hPfx : (dagSig p c).funs.take p.sig.funs.length = p.sig.funs)
    {M : Model p.sig} (hMP : MP p M)
    (hAsserts : p.Holds M p.asserts) (hLemmas : p.Holds M p.lemmas)
    {st st' : ReplayState} {step : StepRec}
    (hInv : ReplayInv p c (liftModel hPfx M) st)
    (hStep : StepOk R p c allNodes st step st') :
    ReplayInv p c (liftModel hPfx M) st' := by
  let M' := liftModel hPfx M; have hpwf : p.Wf := dagTablesWf_probWf hdag
  rcases hStep with ⟨_, _, ⟨hConclLt, _⟩, opc, premTerms, _, hRes, hBody⟩
  have hConclTot : step.header.concl.toNat < dagTotalNodes p c :=
    dagTablesWf_allNodes_size hdag ▸ hConclLt
  have hScMono : ScopeStackWf (st.stepIdx + 1) st.scopes :=
    scopeStackWf_mono hInv.2.1 (Nat.le_succ _)
  rcases StepOp.casesCtrl_elim opc with rfl | rfl | rfl | rfl | hOther
  · rcases hBody with ⟨_, _, ⟨slot, _, hSlotLt, hSlotEq⟩, rfl⟩
    exact replayInv_push hInv hScMono (fun _ _ h => h) hConclTot fun _ =>
      hSlotEq ▸ dagHolds_of_probHolds hpwf hPfx hAsserts hSlotLt
  · rcases hBody with ⟨_, ⟨slot, _, hSlotLt, hSlotEq⟩, rfl⟩
    exact replayInv_push hInv hScMono (fun _ _ h => h) hConclTot fun _ =>
      hSlotEq ▸ dagHolds_of_probHolds hpwf hPfx hLemmas hSlotLt
  · rcases hBody with ⟨_, _, _, rfl⟩
    exact replayInv_push hInv ⟨Nat.lt_succ_self st.stepIdx, hInv.2.1⟩
      (fun _ _ hAct sc hmem hle => hAct sc (List.mem_cons_of_mem _ hmem) hle) hConclTot
      fun hAct => hAct ⟨st.stepIdx, step.header.concl⟩ (List.mem_cons_self ..) (Nat.le_refl _)
  · rcases hInv with ⟨hSz, hScWf, hFacts⟩
    rcases hBody with ⟨sc, rest, bodyTid, hScEq, _, _, hPremEq, hImp, hIdx', hSc', hPopUpd⟩
    rcases hPopUpd with ⟨hSz', hNewAt, hKeepLt, hCleared⟩
    rw [hScEq] at hScWf hFacts; rcases hScWf with ⟨hStartLt, hRestWf⟩
    refine ⟨hSz'.trans hIdx'.symm, by
        rw [hIdx', hSc']
        exact scopeStackWf_mono hRestWf (Nat.le_of_lt (Nat.lt_succ_of_lt hStartLt)),
      fun j tid hfj => ?_⟩
    rw [hSc']
    by_cases hjLt : j < sc.startStep
    · rw [hKeepLt j hjLt] at hfj; rcases hFacts j tid hfj with ⟨hTidLt, hHold⟩
      refine ⟨hTidLt, fun hAct => hHold fun sc' hmem hle => ?_⟩
      rcases List.mem_cons.mp hmem with rfl | hmemRest
      · exact absurd hle (Nat.not_le_of_gt hjLt)
      · exact hAct sc' hmemRest hle
    · rcases Nat.lt_trichotomy j st.stepIdx with hjMid | rfl | hjGt
      · rw [hCleared j (Nat.le_of_not_lt hjLt) hjMid] at hfj; cases hfj
      · rw [hNewAt] at hfj; rcases Option.some.inj (Option.some.inj hfj) with rfl
        refine ⟨hConclTot, fun hAct => dagHolds_implies_of hdag M' hConclLt hImp fun hAsm => ?_⟩
        have hAllRest : AllScopeHyps p c M' rest :=
          allScopeHyps_of_active (scopeStackWf_mono hRestWf (Nat.le_of_lt hStartLt)) hAct
        have hAllCur : AllScopeHyps p c M' (sc :: rest) := fun sc' hmem => by
          rcases List.mem_cons.mp hmem with rfl | hmemRest
          · exact hAsm
          · exact hAllRest sc' hmemRest
        exact (resolvePrems?_holds ⟨hSz, by rw [hScEq]; exact ⟨hStartLt, hRestWf⟩,
          by rw [hScEq]; exact hFacts⟩ (by rw [hScEq]; exact hAllCur) hRes)
          bodyTid (hPremEq ▸ List.mem_cons_self ..)
      · rw [Array.getElem?_eq_none (hSz'.symm ▸ Nat.succ_le_of_lt hjGt)] at hfj; cases hfj
  · dsimp only at hBody; rw [hOther] at hBody
    rcases hBody with ⟨hR, rfl⟩
    exact replayInv_push hInv hScMono (fun _ _ h => h) hConclTot fun hAct =>
      hSound p c step premTerms ⟨allSorts, allSyms, allNodes, hdag⟩ hR M hMP
        (resolvePrems?_holds hInv (allScopeHyps_of_active hInv.2.1 hAct) hRes)

/-- Every valid L3 `StepOk` transition preserves `ReplayInv`. -/
public theorem stepOk_preserves_inv {R : StepRulePred} (hSound : StepRuleSound R)
    {p : Prob} {c : Cert} {allSorts allSyms allNodes}
    (hdag : DagTablesWf p c allSorts allSyms allNodes)
    (hPfx : (dagSig p c).funs.take p.sig.funs.length = p.sig.funs)
    {M : Model p.sig} (hAsserts : p.Holds M p.asserts) (hLemmas : p.Holds M p.lemmas)
    {st st' : ReplayState} {step : StepRec}
    (hInv : ReplayInv p c (liftModel hPfx M) st)
    (hStep : StepOk R p c allNodes st step st') :
    ReplayInv p c (liftModel hPfx M) st' :=
  stepOk_preserves_inv_under (stepRuleSoundUnder_of_sound (MP := anyModelPred) hSound)
    hdag hPfx trivial hAsserts hLemmas hInv hStep

/-- Multi-step L3 replay preserves `ReplayInv` under `MP p M`. -/
public theorem stepsOk_preserves_inv_under {MP : ModelPred} {R : StepRulePred}
    (hSound : StepRuleSoundUnder MP R)
    {p : Prob} {c : Cert} {allSorts allSyms allNodes}
    (hdag : DagTablesWf p c allSorts allSyms allNodes)
    (hPfx : (dagSig p c).funs.take p.sig.funs.length = p.sig.funs)
    {M : Model p.sig} (hMP : MP p M)
    (hAsserts : p.Holds M p.asserts) (hLemmas : p.Holds M p.lemmas)
    {st stFin : ReplayState} {steps : List StepRec}
    (hInv : ReplayInv p c (liftModel hPfx M) st)
    (hSteps : StepsOk R p c allNodes st steps stFin) :
    ReplayInv p c (liftModel hPfx M) stFin := by
  induction hSteps with
  | nil _ => exact hInv
  | cons hStep _ ih =>
    exact ih (stepOk_preserves_inv_under hSound hdag hPfx hMP hAsserts hLemmas hInv hStep)

/-- Multi-step L3 replay preserves `ReplayInv`. -/
public theorem stepsOk_preserves_inv {R : StepRulePred} (hSound : StepRuleSound R)
    {p : Prob} {c : Cert} {allSorts allSyms allNodes}
    (hdag : DagTablesWf p c allSorts allSyms allNodes)
    (hPfx : (dagSig p c).funs.take p.sig.funs.length = p.sig.funs)
    {M : Model p.sig} (hAsserts : p.Holds M p.asserts) (hLemmas : p.Holds M p.lemmas)
    {st stFin : ReplayState} {steps : List StepRec}
    (hInv : ReplayInv p c (liftModel hPfx M) st)
    (hSteps : StepsOk R p c allNodes st steps stFin) :
    ReplayInv p c (liftModel hPfx M) stFin :=
  stepsOk_preserves_inv_under (stepRuleSoundUnder_of_sound (MP := anyModelPred) hSound)
    hdag hPfx trivial hAsserts hLemmas hInv hSteps

/-- `ProofOk R p c` implies `p.Wf`. -/
public theorem ProofOk_probWf {R : StepRulePred} {p : Prob} {c : Cert}
    (hOk : ProofOk R p c) : p.Wf := by
  rcases hOk with ⟨_, _, _, _, _, hdag, _, _, _, _, _⟩
  exact dagTablesWf_probWf hdag

/-- Main Model-Predicate Parameterized L3 Soundness Theorem (`<= std3`):
any `ProofOk` derivation with rule predicate `R` sound under `MP` establishes `p.UnsatUnder MP`. -/
public theorem ProofOk_unsatUnder {MP : ModelPred} {R : StepRulePred}
    (hSound : StepRuleSoundUnder MP R) {p : Prob} {c : Cert}
    (hOk : ProofOk R p c) : Prob.UnsatUnder MP p := by
  rcases hOk with ⟨allSorts, allSyms, allNodes, stFin, lastTid,
    hdag, hSteps, hScEmpty, _, hLast, hFalse⟩
  have hPfx : (dagSig p c).funs.take p.sig.funs.length = p.sig.funs :=
    (DagView.mk p c).sig_funs_take
  intro M hMP hSat
  have hInitInv : ReplayInv p c (liftModel hPfx M) ReplayState.init :=
    ⟨rfl, trivial, fun _ _ hf => by
      dsimp only [ReplayState.init] at hf; rw [Array.getElem?_eq_none (Nat.zero_le _)] at hf
      cases hf⟩
  have hFinInv :=
    stepsOk_preserves_inv_under hSound hdag hPfx hMP hSat.1 hSat.2 hInitInv hSteps
  exact dagHolds_false_elim hFalse ((hFinInv.2.2 (stFin.stepIdx - 1) lastTid hLast).2
    fun _ hmem => by rw [hScEmpty] at hmem; cases hmem)

/-- Main L3 Soundness Theorem (`<= std3`): any `ProofOk` derivation with sound rule predicate `R`
establishes `p.Unsat` over all SMT-LIB 2.6 models `M : Model p.sig`. -/
public theorem ProofOk_unsat {R : StepRulePred} (hSound : StepRuleSound R)
    {p : Prob} {c : Cert} (hOk : ProofOk R p c) : p.Unsat :=
  fun M hSat =>
    ProofOk_unsatUnder (stepRuleSoundUnder_of_sound (MP := anyModelPred) hSound) hOk M trivial hSat

/-- Phase-0 control-only specialization of `ProofOk_unsat` (`<= std3`). -/
public theorem ProofOk_control_unsat {p : Prob} {c : Cert}
    (hOk : ProofOk noExtraRule p c) : p.Unsat :=
  ProofOk_unsat noExtraRule_sound hOk

end LeanQbe.T.Examples.Cpc.Rules
