/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cpc.Wire.Format
public import LeanQbe.T.Examples.Cpc.Wire.Opcodes
public import LeanQbe.T.Examples.Cpc.Wire.Decode
public import LeanQbe.T.Examples.Cpc.Wire.Wf
public import LeanQbe.T.Examples.Cpc.Ref.Validate
public import LeanQbe.T.Examples.Cpc.Ref.Replay
public import LeanQbe.T.Examples.Cpc.Ref.Check
public import LeanQbe.T.Examples.Cpc.Rules.Proof
import Init.Omega

/-!
# Soundness of the Pure Reference `CPC1` Checker (`Cpc.Rules.RefSound`)

Proves end-to-end refinement and soundness (`<= std3`) from the pure computable reference checker
(`Cpc.Ref.{Validate,Replay,Check}`) to L3 `Cpc.Rules.ProofOk` and SMT-LIB 2.6 unsatisfiability
(`Wire.Prob.Unsat`):

1. Pass-1 soundness (`validateProb_wf`, `validateDagTables_sound`, `validateBytes_sound`).
2. Amortized-`O(1)` scope-unwinding refinement (`unwindLiveFacts_spec` → `PopFactsUpdated`).
3. Single-step and multi-step Pass-2 replay refinement (`replayStep_sound`, `replayWith_proofOk`).
4. Two-pass reference checker soundness (`refCheckWith_unsat`, `refCheck_proofOk`,
   `refCheck_sound`, `refCheckBytes_sound`, `refCheckByteArrays_sound`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cpc.Rules

open LeanQbe.T.Examples.Cpc.SmtLib2
open LeanQbe.T.Examples.Cpc.Wire
open LeanQbe.T.Examples.Cpc.Ref

@[expose] public section

/-- Refinement projection from computable `RefScope` to L3 `ReplayScope`. -/
def refScopeToReplay (sc : RefScope) : ReplayScope :=
  { startStep := sc.startStep, hypTid := sc.hypTid }

/-- Refinement projection from computable `RefState` to L3 `ReplayState`. -/
def refStateToReplay (st : RefState) : ReplayState :=
  { stepIdx := st.stepIdx
    facts   := st.facts
    scopes  := st.scopes.map refScopeToReplay }

/-- Structural invariant on `(facts, live)` maintained by `Ref.Replay`:
1. `facts.size = stepIdx`,
2. every index in `live` is `< stepIdx`,
3. `live` is strictly ascending,
4. every live fact slot `facts[j]? = some (some tid)` appears in `live`. -/
def LiveFactsInv (stepIdx : Nat) (facts : Array (Option TermId)) (live : Array Nat) : Prop :=
  facts.size = stepIdx ∧
  (∀ i (hi : i < live.size), live[i] < stepIdx) ∧
  (∀ i j (hi : i < live.size) (hj : j < live.size), i < j → live[i] < live[j]) ∧
  (∀ j tid, facts[j]? = some (some tid) → ∃ i, ∃ (_ : i < live.size), live[i] = j)

/-- Combined structural invariant on `RefState` during Pass-2 replay. -/
def RefStateInv (st : RefState) : Prop :=
  LiveFactsInv st.stepIdx st.facts st.liveIndices ∧
  ScopeStackWf st.stepIdx (st.scopes.map refScopeToReplay)

/-- Refinement contract connecting a computable `ExtraRuleChecker` to an L3 `StepRulePred`. -/
def ExtraRuleRefines (checkExtra : ExtraRuleChecker) (R : StepRulePred) : Prop :=
  ∀ (vd : ValidatedDag) (step : StepRec) (premTerms : List TermId),
    DagTablesWf vd.prob vd.cert vd.allSorts vd.allSyms vd.allNodes →
    checkExtra vd step premTerms = true →
    R vd.prob vd.cert step premTerms

end

public section

/-! ## 1. Pass-1 Validator Soundness -/

theorem validateProb_wf {p : Prob} {vp : ValidatedProb}
    (h : validateProb p = some vp) : vp.prob = p ∧ p.Wf := by
  unfold validateProb at h
  cases hv : validateProbTables? p with
  | none => simp [hv] at h
  | some triple =>
    rcases triple with ⟨s, y, n⟩
    simp only [hv, Option.some.injEq] at h
    subst h
    refine ⟨rfl, ?_⟩
    unfold Prob.Wf Prob.checkWf
    simp [hv]

theorem validateDagTables_sound {p : Prob} {c : Cert} {vd : ValidatedDag}
    (h : validateDagTables p c = some vd) :
    vd.prob = p ∧ vd.cert = c ∧
    DagTablesWf p c vd.allSorts vd.allSyms vd.allNodes := by
  unfold validateDagTables at h
  by_cases hc : c.wellFramedB = true
  · simp only [hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    cases hvp : validateProbTables? p with
    | none => simp [hvp] at h
    | some pt =>
      rcases pt with ⟨pS, pY, pN⟩
      simp only [hvp] at h
      cases hs : resolveSortTable? c.sortsX.toList pS with
      | none => simp [hs] at h
      | some allSorts =>
        simp only [hs] at h
        cases hy : resolveSymTable? c.poolX allSorts c.symsX.toList pY with
        | none => simp [hy] at h
        | some allSyms =>
          simp only [hy] at h
          cases hn : validateNodeTable? c.poolX c.litsX allSorts allSyms c.nodesX.toList pN with
          | none => simp [hn] at h
          | some allNodes =>
            simp only [hn, Option.some.injEq] at h
            subst h
            have hpWf : p.WellFramed := by
              unfold validateProbTables? at hvp
              by_cases hpf : p.wellFramedB = true
              · exact hpf
              · have hpf' : p.wellFramedB = false := Bool.eq_false_iff.mpr hpf
                simp [hpf'] at hvp
            exact ⟨rfl, rfl, hpWf, hc, pS, pY, pN, hvp, hs, hy, hn⟩
  · have hc' : c.wellFramedB = false := Bool.eq_false_iff.mpr hc
    simp [hc'] at h

theorem validateBytes_sound {in0 cert : List UInt8} {vd : ValidatedDag} {rom : List UInt8}
    (h : validateBytes in0 cert = some (vd, rom)) :
    splitIn0 in0 = some (vd.prob, rom) ∧
    decodeCert cert = some vd.cert ∧
    DagTablesWf vd.prob vd.cert vd.allSorts vd.allSyms vd.allNodes := by
  unfold validateBytes at h
  cases hsp : splitIn0 in0 with
  | none => simp [hsp] at h
  | some pr =>
    rcases pr with ⟨p, r⟩
    cases hdc : decodeCert cert with
    | none => simp [hsp, hdc] at h
    | some c =>
      simp only [hsp, hdc] at h
      cases hvd : validateDagTables p c with
      | none => simp [hvd] at h
      | some vd' =>
        simp only [hvd, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        rcases validateDagTables_sound hvd with ⟨hp, hc, hdag⟩
        rw [hp, hc]
        exact ⟨rfl, rfl, hdag⟩

/-! ## 2. Helper Equalities Between `Ref` and `Rules` Predicates -/

private theorem vd_nodeRec?_eq (vd : ValidatedDag) (tid : Nat) :
    vd.nodeRec? tid = dagNodeRec? vd.prob vd.cert tid := by
  unfold ValidatedDag.nodeRec? dagNodeRec? Dag.DagView.nodeRec?
  rfl

private theorem vd_isFalseNode_eq (vd : ValidatedDag) (tid : TermId) :
    vd.isFalseNode tid = isFalseNodeB vd.prob vd.cert tid := by
  unfold ValidatedDag.isFalseNode isFalseNodeB Dag.DagView.isFalseNodeB
  rw [vd_nodeRec?_eq]
  rfl

private theorem vd_isImpliesNode_eq (vd : ValidatedDag) (tid lhs rhs : TermId) :
    vd.isImpliesNode tid lhs rhs = isImpliesNodeB vd.prob vd.cert tid lhs rhs := by
  unfold ValidatedDag.isImpliesNode isImpliesNodeB ValidatedDag.nodeRec?
  by_cases h1 : tid.toNat < vd.prob.nodes.size
  · simp [h1]
  · simp only [h1, ↓reduceDIte]
    by_cases h2 : tid.toNat - vd.prob.nodes.size < vd.cert.nodesX.size
    · simp [h2]
    · simp [h2]

private theorem resolveRefPrems?_eq (st : RefState) (prems : List FactId) :
    resolveRefPrems? st prems = resolvePrems? (refStateToReplay st) prems := by
  induction prems with
  | nil => rfl
  | cons pf rest ih =>
    simp only [resolveRefPrems?, resolvePrems?, refStateToReplay]
    by_cases hlt : pf.toNat < st.stepIdx
    · simp only [hlt, ↓reduceIte]
      cases st.facts[pf.toNat]? with
      | none => rfl
      | some o =>
        cases o with
        | none => rfl
        | some tid => simp only [ih]; rfl
    · simp [hlt]

/-! ## 3. Amortized-`O(1)` Scope Unwinding Specification -/

private theorem liveFactsInv_init : LiveFactsInv 0 #[] #[] := by
  refine ⟨rfl, ?_, ?_, ?_⟩
  · intro _ hi; simp at hi
  · intro _ _ hi; simp at hi
  · intro _ _ hf; simp at hf

private theorem liveFactsInv_push {stepIdx : Nat} {facts : Array (Option TermId)}
    {live : Array Nat} (hInv : LiveFactsInv stepIdx facts live) (concl : TermId) :
    LiveFactsInv (stepIdx + 1) (facts.push (some concl)) (live.push stepIdx) := by
  rcases hInv with ⟨hSz, hLt, hAsc, hCov⟩
  refine ⟨by simp [hSz], ?_, ?_, ?_⟩
  · intro i hi
    simp only [Array.size_push] at hi
    by_cases h1 : i < live.size
    · rw [Array.getElem_push_lt h1]
      exact Nat.lt_trans (hLt i h1) (Nat.lt_succ_self _)
    · have heq : i = live.size := by omega
      subst heq
      rw [Array.getElem_push_eq]
      exact Nat.lt_succ_self _
  · intro i j hi hj hij
    simp only [Array.size_push] at hi hj
    by_cases hj1 : j < live.size
    · have hi1 : i < live.size := Nat.lt_trans hij hj1
      rw [Array.getElem_push_lt hi1, Array.getElem_push_lt hj1]
      exact hAsc i j hi1 hj1 hij
    · have hjeq : j = live.size := by omega
      subst hjeq
      have hi1 : i < live.size := hij
      rw [Array.getElem_push_lt hi1, Array.getElem_push_eq]
      exact hLt i hi1
  · intro j tid hfj
    by_cases hj1 : j < facts.size
    · have hne : j ≠ facts.size := Nat.ne_of_lt hj1
      simp only [Array.getElem?_push, hne, ↓reduceIte] at hfj
      rcases hCov j tid hfj with ⟨i, hi, hli⟩
      refine ⟨i, by simp; omega, ?_⟩
      rw [Array.getElem_push_lt hi]
      exact hli
    · by_cases hjeq : j = facts.size
      · subst hjeq
        refine ⟨live.size, by simp, ?_⟩
        rw [Array.getElem_push_eq, hSz]
      · simp only [Array.getElem?_push, hjeq, ↓reduceIte] at hfj
        rw [Array.getElem?_eq_none (by omega)] at hfj
        cases hfj

private theorem set!_size_eq {α : Type} [Inhabited α] (xs : Array α) (i : Nat) (v : α) :
    (xs.set! i v).size = xs.size := by
  simp [Array.set!, Array.size_setIfInBounds]

private theorem getElem?_set!_eq {α : Type} [Inhabited α] (xs : Array α)
    {i j : Nat} (v : α) (hi : i < xs.size) :
    (xs.set! i v)[j]? = if j = i then some v else xs[j]? := by
  simp only [Array.set!, Array.getElem?_setIfInBounds]
  by_cases hj : j = i
  · subst hj
    simp [hi]
  · have hne : i ≠ j := Ne.symm hj
    simp [hj, hne]

private theorem unwindLiveFacts_spec_aux (n : Nat) :
    ∀ (pushIdx stepIdx : Nat) (facts : Array (Option TermId)) (live : Array Nat),
      live.size = n →
      LiveFactsInv stepIdx facts live →
      let res := unwindLiveFacts pushIdx facts live
      LiveFactsInv stepIdx res.1 res.2 ∧
      (∀ j, j < pushIdx → res.1[j]? = facts[j]?) ∧
      (∀ j, pushIdx ≤ j → j < stepIdx → res.1[j]? = some none) := by
  induction n with
  | zero =>
    intro pushIdx stepIdx facts live hLen hInv
    rcases hInv with ⟨hSz, hLt, hAsc, hCov⟩
    have hUnw : unwindLiveFacts pushIdx facts live = (facts, live) := by
      unfold unwindLiveFacts
      split
      · rfl
      · omega
    rw [hUnw]
    refine ⟨⟨hSz, hLt, hAsc, hCov⟩, fun _ _ => rfl, ?_⟩
    intro j _ hjLt
    have hjF : j < facts.size := by omega
    rw [Array.getElem?_eq_getElem hjF]
    cases hfj : facts[j] with
    | none => rfl
    | some tid =>
      have hOpt : facts[j]? = some (some tid) := by
        rw [Array.getElem?_eq_getElem hjF, hfj]
      rcases hCov j tid hOpt with ⟨i, hi, _⟩
      omega
  | succ m ih =>
    intro pushIdx stepIdx facts live hLen hInv
    rcases hInv with ⟨hSz, hLt, hAsc, hCov⟩
    have hmLt : m < live.size := by omega
    let top := live[m]'hmLt
    have hTopLt : top < stepIdx := hLt m hmLt
    have hTopF : top < facts.size := by omega
    by_cases hge : pushIdx ≤ top
    · have hUnw : unwindLiveFacts pushIdx facts live =
          unwindLiveFacts pushIdx (facts.set! top none) live.pop := by
        conv => lhs; unfold unwindLiveFacts
        split
        · omega
        · rename_i m' hm'
          have hmeq : m' = m := by omega
          subst hmeq
          simp only [top, hge, ↓reduceIte]
      rw [hUnw]
      have hPopSz : live.pop.size = m := by simp [Array.size_pop, hLen]
      have hInv1 : LiveFactsInv stepIdx (facts.set! top none) live.pop := by
        refine ⟨by rw [set!_size_eq, hSz], ?_, ?_, ?_⟩
        · intro i hi
          have hiL : i < live.size := by omega
          rw [Array.getElem_pop]
          exact hLt i hiL
        · intro i j hi hj hij
          have hiL : i < live.size := by omega
          have hjL : j < live.size := by omega
          rw [Array.getElem_pop, Array.getElem_pop]
          exact hAsc i j hiL hjL hij
        · intro j tid hfj
          rw [getElem?_set!_eq facts none hTopF] at hfj
          by_cases hje : j = top
          · simp [hje] at hfj
          · simp only [hje, ↓reduceIte] at hfj
            rcases hCov j tid hfj with ⟨i, hi, hli⟩
            have hiNe : i ≠ m := by
              intro him; subst him; exact hje hli.symm
            have hiPop : i < live.pop.size := by omega
            refine ⟨i, hiPop, ?_⟩
            rw [Array.getElem_pop]
            exact hli
      rcases ih pushIdx stepIdx (facts.set! top none) live.pop hPopSz hInv1 with
        ⟨hInv', hKeep, hClr⟩
      refine ⟨hInv', ?_, hClr⟩
      intro j hjLt
      rw [hKeep j hjLt, getElem?_set!_eq facts none hTopF]
      have hne : j ≠ top := by omega
      simp [hne]
    · have hUnw : unwindLiveFacts pushIdx facts live = (facts, live) := by
        conv => lhs; unfold unwindLiveFacts
        split
        · omega
        · rename_i m' hm'
          have hmeq : m' = m := by omega
          subst hmeq
          simp only [top, hge, ↓reduceIte]
      rw [hUnw]
      refine ⟨⟨hSz, hLt, hAsc, hCov⟩, fun _ _ => rfl, ?_⟩
      intro j hjGe hjLt
      have hjF : j < facts.size := by omega
      rw [Array.getElem?_eq_getElem hjF]
      cases hfj : facts[j] with
      | none => rfl
      | some tid =>
        have hOpt : facts[j]? = some (some tid) := by
          rw [Array.getElem?_eq_getElem hjF, hfj]
        rcases hCov j tid hOpt with ⟨i, hi, hli⟩
        by_cases him : i < m
        · have hltTop : live[i] < top := hAsc i m hi hmLt him
          omega
        · have himeq : i = m := by omega
          subst himeq
          have : j = top := hli.symm
          omega

theorem unwindLiveFacts_nil (pushIdx : Nat) (facts : Array (Option TermId)) :
    unwindLiveFacts pushIdx facts #[] = (facts, #[]) := by
  unfold unwindLiveFacts
  split
  · rfl
  · rename_i _ h; simp at h

theorem unwindLiveFacts_pop_eq (pushIdx : Nat) (facts : Array (Option TermId))
    (live : Array Nat) {n : Nat} (hsz : live.size = n + 1)
    (hge : pushIdx ≤ live[n]'(by omega)) :
    unwindLiveFacts pushIdx facts live =
      unwindLiveFacts pushIdx (facts.set! (live[n]'(by omega)) none) live.pop := by
  conv => lhs; unfold unwindLiveFacts
  split
  · omega
  · rename_i m hm
    have hmn : m = n := by omega
    subst hmn
    simp [hge]

theorem unwindLiveFacts_stop_eq (pushIdx : Nat) (facts : Array (Option TermId))
    (live : Array Nat) {n : Nat} (hsz : live.size = n + 1)
    (hlt : ¬ pushIdx ≤ live[n]'(by omega)) :
    unwindLiveFacts pushIdx facts live = (facts, live) := by
  conv => lhs; unfold unwindLiveFacts
  split
  · omega
  · rename_i m hm
    have hmn : m = n := by omega
    subst hmn
    simp [hlt]

theorem unwindLiveFacts_spec {pushIdx stepIdx : Nat} {facts : Array (Option TermId)}
    {live : Array Nat} (hInv : LiveFactsInv stepIdx facts live) :
    let res := unwindLiveFacts pushIdx facts live
    LiveFactsInv stepIdx res.1 res.2 ∧
    (∀ j, j < pushIdx → res.1[j]? = facts[j]?) ∧
    (∀ j, pushIdx ≤ j → j < stepIdx → res.1[j]? = some none) :=
  unwindLiveFacts_spec_aux live.size pushIdx stepIdx facts live rfl hInv

/-! ## 4. Single-Step and Multi-Step Pass-2 Replay Refinement -/

theorem noExtraRuleChecker_refines : ExtraRuleRefines noExtraRuleChecker noExtraRule := by
  intro _ _ _ _ h
  simp [noExtraRuleChecker] at h

private theorem replayStep_nonCtrl_eq (checkExtra : ExtraRuleChecker) (vd : ValidatedDag)
    (st : RefState) (step : StepRec) (opc : StepOp) (premTerms : List TermId)
    (hop : StepOp.ofUInt16? step.header.opc = some opc)
    (hFrm : (step.header.flags != stepFlagNone || !step.frameValidB) = false)
    (hConcl : step.header.concl.toNat < vd.allNodes.size)
    (hSort : (vd.allNodes[step.header.concl.toNat].sort != .bool) = false)
    (hPrems : resolveRefPrems? st step.prems.toList = some premTerms)
    (hCtrl : ∀ (a l pu po dflt : Bool), opc.casesCtrl a l pu po dflt = dflt) :
    replayStep checkExtra vd st step =
      if checkExtra vd step premTerms then some (st.pushFact step.header.concl st.scopes)
      else none := by
  have hf : opc.casesCtrl true true true true false = false := hCtrl true true true true false
  unfold replayStep; rw [hop]
  simp only [hFrm, Bool.false_eq_true, ↓reduceIte, hConcl, ↓reduceDIte, hSort, hPrems]
  cases opc <;> first | (cases hf; done) | dsimp only

private theorem replaySlot_inv {tbl : Array TermId} {args : Array UInt32} {concl : TermId}
    {st st' : RefState}
    (hStep : (match args.toList with
      | [slot] => if hSlot : slot.toNat < tbl.size then
          if tbl[slot.toNat] == concl then some (st.pushFact concl st.scopes) else none
        else none
      | _ => none) = some st') :
    (∃ slot : UInt32, args.toList = [slot] ∧
      ∃ hSlot : slot.toNat < tbl.size, tbl[slot.toNat] = concl) ∧
    st' = st.pushFact concl st.scopes := by
  rcases hArgs : args.toList with _ | ⟨slot, _ | _⟩ <;> rw [hArgs] at hStep <;>
    try (cases hStep; done)
  dsimp only at hStep
  by_cases hSlot : slot.toNat < tbl.size
  · simp only [hSlot, ↓reduceDIte] at hStep
    by_cases hEq : tbl[slot.toNat] == concl
    · simp only [hEq, ↓reduceIte, Option.some.injEq] at hStep
      exact ⟨⟨slot, rfl, hSlot, beq_iff_eq.mp hEq⟩, hStep.symm⟩
    · simp [hEq] at hStep
  · simp [hSlot] at hStep

theorem replayStep_sound {checkExtra : ExtraRuleChecker} {R : StepRulePred}
    (hRef : ExtraRuleRefines checkExtra R) {vd : ValidatedDag}
    (hdag : DagTablesWf vd.prob vd.cert vd.allSorts vd.allSyms vd.allNodes)
    {st st' : RefState} {step : StepRec}
    (hInv : RefStateInv st)
    (hStep : replayStep checkExtra vd st step = some st') :
    RefStateInv st' ∧
    StepOk R vd.prob vd.cert vd.allNodes (refStateToReplay st) step (refStateToReplay st') := by
  rcases hInv with ⟨hLive, hScWf⟩
  have hStep0 := hStep
  unfold replayStep at hStep
  cases hop : StepOp.ofUInt16? step.header.opc with
  | none => simp [hop] at hStep
  | some opc =>
    simp only [hop] at hStep
    by_cases hFrm : step.header.flags != stepFlagNone || !step.frameValidB
    · simp [hFrm] at hStep
    · simp only [hFrm, Bool.false_eq_true, ↓reduceIte] at hStep
      have hFrm' := Bool.eq_false_iff.mpr hFrm
      simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq, Bool.not_eq_false'] at hFrm'
      rcases hFrm' with ⟨hFlags, hFrame⟩
      by_cases hConcl : step.header.concl.toNat < vd.allNodes.size
      · simp only [hConcl, ↓reduceDIte] at hStep
        by_cases hSort : vd.allNodes[step.header.concl.toNat].sort != .bool
        · simp [hSort] at hStep
        · simp only [hSort, Bool.false_eq_true, ↓reduceIte] at hStep
          have hConclBool : vd.allNodes[step.header.concl.toNat].sort = .bool := by
            have hs' := Bool.eq_false_iff.mpr hSort
            simpa [bne_eq_false_iff_eq] using hs'
          cases hPrems : resolveRefPrems? st step.prems.toList with
          | none => simp [hPrems] at hStep
          | some premTerms =>
            simp only [hPrems] at hStep
            have hPremsRep : resolvePrems? (refStateToReplay st) step.prems.toList =
                some premTerms := by
              rw [← resolveRefPrems?_eq]; exact hPrems
            rcases StepOp.casesCtrl_elim opc with rfl | rfl | rfl | rfl | hother
            · dsimp only at hStep
              by_cases hCond : !st.scopes.isEmpty || step.prems.size != 0
              · simp [hCond] at hStep
              · simp only [hCond, Bool.false_eq_true, ↓reduceIte] at hStep
                have hCond' := Bool.eq_false_iff.mpr hCond
                simp only [Bool.or_eq_false_iff, Bool.not_eq_false', bne_eq_false_iff_eq] at hCond'
                have hScNil : st.scopes = [] := by
                  cases hs : st.scopes with | nil => rfl | cons _ _ => simp [hs] at hCond'
                rcases replaySlot_inv hStep with ⟨hSlot, rfl⟩
                exact ⟨⟨liveFactsInv_push hLive _, scopeStackWf_mono hScWf (Nat.le_succ _)⟩,
                  hFlags, hFrame, ⟨hConcl, hConclBool⟩, .assume, premTerms, hop, hPremsRep,
                  by simp [refStateToReplay, hScNil], hCond'.2, hSlot, rfl⟩
            · dsimp only at hStep
              by_cases hPrems0 : step.prems.size != 0
              · simp [hPrems0] at hStep
              · simp only [hPrems0, Bool.false_eq_true, ↓reduceIte] at hStep
                have hP0 : step.prems.size = 0 := by
                  simpa [bne_eq_false_iff_eq] using Bool.eq_false_iff.mpr hPrems0
                rcases replaySlot_inv hStep with ⟨hSlot, rfl⟩
                exact ⟨⟨liveFactsInv_push hLive _, scopeStackWf_mono hScWf (Nat.le_succ _)⟩,
                  hFlags, hFrame, ⟨hConcl, hConclBool⟩, .lemma, premTerms, hop, hPremsRep,
                  hP0, hSlot, rfl⟩
            · dsimp only at hStep
              by_cases hBad : step.prems.size != 0 || step.args.size != 0
              · simp [hBad] at hStep
              · simp only [hBad, Bool.false_eq_true, ↓reduceIte] at hStep
                have hBad' := Bool.eq_false_iff.mpr hBad
                simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hBad'
                by_cases hDep : st.scopes.length + 1 ≤ vd.cert.header.maxDepth.toNat
                · simp only [hDep, ↓reduceIte, Option.some.injEq] at hStep
                  subst hStep
                  refine ⟨⟨liveFactsInv_push hLive _,
                    ⟨Nat.lt_succ_self st.stepIdx, hScWf⟩⟩, ?_⟩
                  refine ⟨hFlags, hFrame, ⟨hConcl, hConclBool⟩, .push, premTerms,
                    hop, hPremsRep, ?_⟩
                  refine ⟨hBad'.1, hBad'.2, by simpa [refStateToReplay] using hDep, ?_⟩
                  rfl
                · simp [hDep] at hStep
            · dsimp only at hStep
              cases hSc : st.scopes with
              | nil => simp [hSc] at hStep
              | cons sc rest =>
                cases premTerms with
                | nil => simp [hSc] at hStep
                | cons bodyTid pTail =>
                  cases pTail with
                  | cons _ _ => simp [hSc] at hStep
                  | nil =>
                    simp only [hSc] at hStep
                    by_cases hBad : step.prems.size != 1 || step.args.size != 0
                    · simp [hBad] at hStep
                    · simp only [hBad, Bool.false_eq_true, ↓reduceIte] at hStep
                      have hBad' := Bool.eq_false_iff.mpr hBad
                      simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hBad'
                      by_cases hImp : vd.isImpliesNode step.header.concl sc.hypTid bodyTid = true
                      · simp only [hImp, ↓reduceIte, Option.some.injEq] at hStep
                        subst hStep
                        have hScWf' : sc.startStep < st.stepIdx ∧
                            ScopeStackWf sc.startStep (rest.map refScopeToReplay) := by
                          simpa [hSc, refScopeToReplay, ScopeStackWf] using hScWf
                        have hUnw := unwindLiveFacts_spec (pushIdx := sc.startStep) hLive
                        rcases hUnw with ⟨hLive1, hKeep, hClr⟩
                        have hPopUpd : PopFactsUpdated st.facts
                            ((unwindLiveFacts sc.startStep st.facts st.liveIndices).1.push
                              (some step.header.concl))
                            sc.startStep st.stepIdx step.header.concl := by
                          have hSz1 : (unwindLiveFacts sc.startStep st.facts
                              st.liveIndices).1.size = st.stepIdx := hLive1.1
                          refine ⟨by simp [hSz1], ?_, ?_, ?_⟩
                          · rw [Array.getElem?_push]; simp [hSz1]
                          · intro j hjLt
                            have hjNe : j ≠ (unwindLiveFacts sc.startStep st.facts
                                st.liveIndices).1.size := by omega
                            simp only [Array.getElem?_push, hjNe, ↓reduceIte]
                            exact hKeep j hjLt
                          · intro j hjGe hjLt
                            have hjNe : j ≠ (unwindLiveFacts sc.startStep st.facts
                                st.liveIndices).1.size := by omega
                            simp only [Array.getElem?_push, hjNe, ↓reduceIte]
                            exact hClr j hjGe hjLt
                        have hImpB : isImpliesNodeB vd.prob vd.cert step.header.concl
                            sc.hypTid bodyTid = true := by
                          rw [← vd_isImpliesNode_eq]; exact hImp
                        refine ⟨⟨liveFactsInv_push hLive1 _,
                          scopeStackWf_mono hScWf'.2
                            (Nat.le_of_lt (Nat.lt_succ_of_lt hScWf'.1))⟩, ?_⟩
                        refine ⟨hFlags, hFrame, ⟨hConcl, hConclBool⟩, .pop, [bodyTid],
                          hop, hPremsRep, ?_⟩
                        exact ⟨refScopeToReplay sc, rest.map refScopeToReplay, bodyTid,
                          by simp [refStateToReplay, hSc], hBad'.1, hBad'.2, rfl, hImpB,
                          rfl, rfl, hPopUpd⟩
                      · simp [hImp] at hStep
            · rw [replayStep_nonCtrl_eq checkExtra vd st step opc premTerms hop
                (Bool.eq_false_iff.mpr hFrm) hConcl (Bool.eq_false_iff.mpr hSort) hPrems
                (fun a l pu po dflt => hother a l pu po dflt)] at hStep0
              by_cases hEx : checkExtra vd step premTerms = true
              · simp only [hEx, ↓reduceIte, Option.some.injEq] at hStep0
                subst hStep0
                refine ⟨⟨liveFactsInv_push hLive _,
                  scopeStackWf_mono hScWf (Nat.le_succ _)⟩, ?_⟩
                refine ⟨hFlags, hFrame, ⟨hConcl, hConclBool⟩, opc, premTerms,
                  hop, hPremsRep, ?_⟩
                rw [hother]
                exact ⟨hRef vd step premTerms hdag hEx, rfl⟩
              · simp [hEx] at hStep0
      · simp [hConcl] at hStep

theorem replayStepsLoop_sound {checkExtra : ExtraRuleChecker} {R : StepRulePred}
    (hRef : ExtraRuleRefines checkExtra R) {vd : ValidatedDag}
    (hdag : DagTablesWf vd.prob vd.cert vd.allSorts vd.allSyms vd.allNodes)
    {steps : List StepRec} {st stFin : RefState}
    (hInv : RefStateInv st)
    (hLoop : replayStepsLoop checkExtra vd st steps = some stFin) :
    RefStateInv stFin ∧
    StepsOk R vd.prob vd.cert vd.allNodes
      (refStateToReplay st) steps (refStateToReplay stFin) := by
  induction steps generalizing st with
  | nil =>
    simp only [replayStepsLoop, Option.some.injEq] at hLoop
    subst hLoop
    exact ⟨hInv, StepsOk.nil _⟩
  | cons s rest ih =>
    simp only [replayStepsLoop] at hLoop
    cases hs : replayStep checkExtra vd st s with
    | none => simp [hs] at hLoop
    | some st1 =>
      simp only [hs] at hLoop
      rcases replayStep_sound hRef hdag hInv hs with ⟨hInv1, hStepOk⟩
      rcases ih hInv1 hLoop with ⟨hInvFin, hRestOk⟩
      exact ⟨hInvFin, StepsOk.cons hStepOk hRestOk⟩

theorem replayWith_proofOk {checkExtra : ExtraRuleChecker} {R : StepRulePred}
    (hRef : ExtraRuleRefines checkExtra R) {vd : ValidatedDag}
    (hdag : DagTablesWf vd.prob vd.cert vd.allSorts vd.allSyms vd.allNodes)
    (hRep : replayWith checkExtra vd = true) :
    ProofOk R vd.prob vd.cert := by
  unfold replayWith at hRep
  cases hLoop : replayStepsLoop checkExtra vd RefState.init vd.cert.steps.toList with
  | none => simp [hLoop] at hRep
  | some stFin =>
    simp only [hLoop] at hRep
    by_cases hBad : !stFin.scopes.isEmpty || stFin.stepIdx == 0
    · simp [hBad] at hRep
    · simp only [hBad, Bool.false_eq_true, ↓reduceIte] at hRep
      have hBad' := Bool.eq_false_iff.mpr hBad
      simp only [Bool.or_eq_false_iff, Bool.not_eq_false', beq_eq_false_iff_ne] at hBad'
      have hScNil : stFin.scopes = [] := by
        cases hs : stFin.scopes with
        | nil => rfl
        | cons _ _ => simp [hs] at hBad'
      have hPos : stFin.stepIdx > 0 := Nat.pos_of_ne_zero hBad'.2
      cases hLast : stFin.facts[stFin.stepIdx - 1]? with
      | none => simp [hLast] at hRep
      | some o =>
        cases o with
        | none => simp [hLast] at hRep
        | some lastTid =>
          simp only [hLast] at hRep
          have hInitInv : RefStateInv RefState.init := ⟨liveFactsInv_init, trivial⟩
          rcases replayStepsLoop_sound hRef hdag hInitInv hLoop with ⟨_, hStepsOk⟩
          have hFalseB : isFalseNodeB vd.prob vd.cert lastTid = true := by
            rw [← vd_isFalseNode_eq]; exact hRep
          exact ⟨vd.allSorts, vd.allSyms, vd.allNodes, refStateToReplay stFin, lastTid,
            hdag, hStepsOk, by simp [refStateToReplay, hScNil], hPos, hLast, hFalseB⟩

/-! ## 5. End-to-End Two-Pass Reference Checker Soundness (`<= std3`) -/

/-- Any accepted `(p, c)` under a refining extra-rule checker yields an L3 `ProofOk` derivation. -/
theorem refCheckWith_proofOk {checkExtra : ExtraRuleChecker} {R : StepRulePred}
    (hRef : ExtraRuleRefines checkExtra R) {p : Prob} {c : Cert}
    (hChk : checkWith checkExtra p c = true) :
    ProofOk R p c := by
  unfold checkWith at hChk
  cases hvd : validateDagTables p c with
  | none => simp [hvd] at hChk
  | some vd =>
    simp only [hvd] at hChk
    rcases validateDagTables_sound hvd with ⟨hp, hc, hdag⟩
    have hOk := replayWith_proofOk hRef (by rw [hp, hc]; exact hdag) hChk
    simpa [hp, hc] using hOk

/-- End-to-end soundness for `Ref.checkWith` under any sound refining rule extension (`<= std3`). -/
theorem refCheckWith_unsat {checkExtra : ExtraRuleChecker} {R : StepRulePred}
    (hRef : ExtraRuleRefines checkExtra R) (hSound : StepRuleSound R)
    {p : Prob} {c : Cert} (hChk : checkWith checkExtra p c = true) :
    p.Wf ∧ p.Unsat := by
  have hOk := refCheckWith_proofOk hRef hChk
  exact ⟨ProofOk_probWf hOk, ProofOk_unsat hSound hOk⟩

/-- Phase-0 control-only `Ref.check` acceptance yields `ProofOk noExtraRule p c`. -/
theorem refCheck_proofOk {p : Prob} {c : Cert}
    (hChk : Ref.check p c = true) :
    ProofOk noExtraRule p c :=
  refCheckWith_proofOk noExtraRuleChecker_refines hChk

/-- Phase-0 control-only `Ref.check` soundness (`<= std3`):
`Ref.check p c = true → p.Wf ∧ p.Unsat`. -/
theorem refCheck_sound {p : Prob} {c : Cert}
    (hChk : Ref.check p c = true) :
    p.Wf ∧ p.Unsat :=
  refCheckWith_unsat noExtraRuleChecker_refines noExtraRule_sound hChk

/-- End-to-end byte-level soundness for `Ref.checkBytesWith` (`<= std3`). -/
theorem refCheckBytesWith_sound {checkExtra : ExtraRuleChecker} {R : StepRulePred}
    (hRef : ExtraRuleRefines checkExtra R) (hSound : StepRuleSound R)
    {in0 cert : List UInt8} (hChk : checkBytesWith checkExtra in0 cert = true) :
    ∃ p rom, splitIn0 in0 = some (p, rom) ∧ p.Wf ∧ p.Unsat := by
  unfold checkBytesWith at hChk
  cases hvb : validateBytes in0 cert with
  | none => simp [hvb] at hChk
  | some pr =>
    rcases pr with ⟨vd, rom⟩
    simp only [hvb] at hChk
    rcases validateBytes_sound hvb with ⟨hsp, _, hdag⟩
    have hOk := replayWith_proofOk hRef hdag hChk
    exact ⟨vd.prob, rom, hsp, ProofOk_probWf hOk, ProofOk_unsat hSound hOk⟩

/-- End-to-end byte-level soundness for Phase-0 `Ref.checkBytes` (`<= std3`). -/
theorem refCheckBytes_sound {in0 cert : List UInt8}
    (hChk : checkBytes in0 cert = true) :
    ∃ p rom, splitIn0 in0 = some (p, rom) ∧ p.Wf ∧ p.Unsat :=
  refCheckBytesWith_sound noExtraRuleChecker_refines noExtraRule_sound hChk

/-- End-to-end `ByteArray`-level soundness for Phase-0 `Ref.checkByteArrays` (`<= std3`). -/
theorem refCheckByteArrays_sound {in0 cert : ByteArray}
    (hChk : checkByteArrays in0 cert = true) :
    ∃ p rom, splitIn0 in0.toList = some (p, rom) ∧ p.Wf ∧ p.Unsat :=
  refCheckBytes_sound hChk

end

end LeanQbe.T.Examples.Cpc.Rules
