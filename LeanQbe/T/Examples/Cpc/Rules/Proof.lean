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
public import LeanQbe.T.Examples.Cpc.Wire.Format
public import LeanQbe.T.Examples.Cpc.Wire.Opcodes
public import LeanQbe.T.Examples.Cpc.Wire.Decode
public import LeanQbe.T.Examples.Cpc.Wire.Wf
import Init.Omega

/-!
# CPC L3 Replay Spec (`ProofOk`), Scope-Stack Invariant & `ProofOk → Unsat` (`Cpc.Rules.Proof`)

Implements Ruling 2's L3 proof-replay specification and main soundness induction over the merged
`Wire.{Format,Opcodes,Decode,Wf}` layer (zero dependency on `Dag/*` or `Stage1/*`):

1. **Combined `(PROB, CERT)` DAG semantics**: `dagResolvedSorts`, `dagSig`, `dagEvalNode`,
   `dagEvalTerm`, `dagHolds`, together with `PROB`-prefix agreement (`dagEvalNode_prob_eq`) and
   typing soundness (`dagEvalNode_sort`) across all `PROB` and `CERT` nodes.
2. **Extensible rule-step interface**: `StepRulePred`, `StepRuleSound`, and Phase-0 fail-closed
   `noExtraRule` (so Phases 1–4 plug rule families directly into `ProofOk` without modifying this
   module).
3. **Scope-stack invariant & replay transitions (`ProofOk`)**: `ReplayScope`, `ReplayState`,
   `ScopeStackWf`, `ActiveScopeHyps`, `ReplayInv`, `StepOk` (`ASSUME`, `LEMMA`, `PUSH`, `POP`,
   and generic `StepRulePred`), `StepsOk`, and `ProofOk`.
4. **Main soundness theorem (`<= std3`)**: `ProofOk_unsat : StepRuleSound R → ProofOk R p c →
   p.Unsat` and `ProofOk_control_unsat : ProofOk noExtraRule p c → p.Unsat`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cpc.Rules

open LeanQbe.T.Examples.Cpc.SmtLib2
open LeanQbe.T.Examples.Cpc.Wire

@[expose] public section

/-! ## 1. Combined `(PROB, CERT)` DAG Accessors & Denotational Semantics -/

/-- Total sort count across `PROB.SORT` and `CERT.SORTX`. -/
def dagTotalSorts (p : Prob) (c : Cert) : Nat :=
  p.sorts.size + c.sortsX.size

/-- Total symbol count across `PROB.SYM` and `CERT.SYMX`. -/
def dagTotalSyms (p : Prob) (c : Cert) : Nat :=
  p.syms.size + c.symsX.size

/-- Total DAG node count across `PROB.NODE` and `CERT.NODEX`. -/
def dagTotalNodes (p : Prob) (c : Cert) : Nat :=
  p.nodes.size + c.nodesX.size

/-- Total sort resolution across `PROB.SORT ++ CERT.SORTX` (extends `p.resolvedSorts`). -/
def dagResolvedSorts (p : Prob) (c : Cert) : Array SmtSort :=
  resolveSortsTotal c.sortsX.toList p.resolvedSorts

/-- Sort denoted by global `SortId` `sid` in `(p, c)` (defaults to `.bool` out of bounds). -/
def dagSortOf (p : Prob) (c : Cert) (sid : Nat) : SmtSort :=
  ((dagResolvedSorts p c)[sid]?).getD .bool

/-- Look up global symbol `idx` together with its owning buffer's pool (`PROB` vs `CERT`). -/
def dagSymAt? (p : Prob) (c : Cert) (idx : Nat) : Option (SymRec × Array UInt32) :=
  if h1 : idx < p.syms.size then
    some (p.syms[idx], p.pool)
  else if h2 : idx - p.syms.size < c.symsX.size then
    some (c.symsX[idx - p.syms.size], c.poolX)
  else
    none

/-- Look up global node `idx` together with its owning buffer's pool and literal table. -/
def dagNodeAt? (p : Prob) (c : Cert) (idx : Nat) :
    Option (NodeRec × Array UInt32 × Array UInt64) :=
  if h1 : idx < p.nodes.size then
    some (p.nodes[idx], p.pool, p.lits)
  else if h2 : idx - p.nodes.size < c.nodesX.size then
    some (c.nodesX[idx - p.nodes.size], c.poolX, c.litsX)
  else
    none

/-- Look up global `NodeRec` at index `idx` in `(p, c)`. -/
def dagNodeRec? (p : Prob) (c : Cert) (idx : Nat) : Option NodeRec :=
  (dagNodeAt? p c idx).map Prod.fst

/-- Declared sort of global node `idx` in `(p, c)`. -/
def dagNodeSort (p : Prob) (c : Cert) (idx : Nat) : SmtSort :=
  match dagNodeRec? p c idx with
  | some r => dagSortOf p c r.sortId.toNat
  | none => .bool

/-- Total `FunSig` resolver for a symbol record using a resolved sort table and local pool. -/
def symFunSigWith (sorts : Array SmtSort) (localPool : Array UInt32) (r : SymRec) : FunSig :=
  let getS (sid : Nat) : SmtSort := (sorts[sid]?).getD .bool
  let args := (List.range r.arity.toNat).map fun j =>
    getS ((localPool[r.argPoolOff.toNat + j]?).getD 0).toNat
  { args, ret := getS r.retSort.toNat }

/-- Combined SMT-LIB 2.6 signature of `(p, c)`, whose `funs` extends `p.sig.funs` as a prefix. -/
def dagSig (p : Prob) (c : Cert) : Sig :=
  let sorts := dagResolvedSorts p c
  { usorts := maxUsortBound sorts.toList
    dts    := 0
    funs   := p.syms.toList.map (symFunSigWith sorts p.pool) ++
              c.symsX.toList.map (symFunSigWith sorts c.poolX) }

/-- Extract the static non-negative `Nat` value of an `intPos` literal node `tid` in `(p, c)`. -/
def dagNatLitAt? (p : Prob) (c : Cert) (tid : Nat) : Option Nat := do
  let (r, _, localLits) ← dagNodeAt? p c tid
  if r.ar != .literal || r.op != NodeOp.intPos.toUInt16 then none
  else if dagSortOf p c r.sortId.toNat != .int || r.a0.toNat + r.a1.toNat > localLits.size then
    none
  else do
    let limbs ← extractLitLimbs? localLits r.a0.toNat r.a1.toNat
    if nonZeroTopLimbB limbs then some (limbsToNat limbs) else none

/-- Extract `(varSymId, sort)` from a `.varSym` `symRef` node `tid` in `(p, c)`. -/
def dagVarBinderAt? (p : Prob) (c : Cert) (tid : Nat) : Option (Nat × SmtSort) := do
  let r ← dagNodeRec? p c tid
  if r.ar != .symRef || r.op != NodeOp.symRef.toUInt16 || r.a1 != 0 then none
  else do
    let (sym, _) ← dagSymAt? p c r.a0.toNat
    if sym.kind == .varSym && sym.arity == 0 && sym.retSort == r.sortId then
      some (r.a0.toNat, dagSortOf p c r.sortId.toNat)
    else none

/-- Resolve binder variable node indices in `(p, c)` into `(varSymId, sort)` pairs. -/
def dagResolveBinderVars? (p : Prob) (c : Cert) : List Nat → Option (List (Nat × SmtSort))
  | [] => some []
  | v :: vs => do
    let b ← dagVarBinderAt? p c v
    let bs ← dagResolveBinderVars? p c vs
    some (b :: bs)

/-- Evaluate a non-binder operator `op` in `(p, c)` reusing `Wire.evalTheoryOp?`. -/
noncomputable def evalDagPureOp? {sig : Sig} (p : Prob) (c : Cert) (M : Model sig)
    (op : NodeOp) (declSort : SmtSort) (children : List Nat)
    (vals : List (DynVal M.R M.U M.D)) : Option (DynVal M.R M.U M.D) :=
  match op with
  | .bvextract =>
    match children, vals with
    | [cHi, cLo, _], [_, _, ⟨.bv _, x⟩] => do
      let hi ← dagNatLitAt? p c cHi
      let lo ← dagNatLitAt? p c cLo
      some ⟨.bv (hi - lo + 1), Ops.Bv.bvextract hi lo x⟩
    | _, _ => none
  | .bvZeroExtend =>
    match children, vals with
    | [cK, _], [_, ⟨.bv w, x⟩] => do
      let k ← dagNatLitAt? p c cK
      some ⟨.bv (w + k), Ops.Bv.bvzeroExtend k x⟩
    | _, _ => none
  | .bvSignExtend =>
    match children, vals with
    | [cK, _], [_, ⟨.bv w, x⟩] => do
      let k ← dagNatLitAt? p c cK
      some ⟨.bv (w + k), Ops.Bv.bvsignExtend k x⟩
    | _, _ => none
  | .bvRepeat =>
    match children, vals with
    | [cK, _], [_, ⟨.bv w, x⟩] => do
      let k ← dagNatLitAt? p c cK
      some ⟨.bv (w * k), Ops.Bv.bvrepeat k x⟩
    | _, _ => none
  | .bvRotateLeft =>
    match children, vals with
    | [cK, _], [_, ⟨.bv w, x⟩] => do
      let k ← dagNatLitAt? p c cK
      some ⟨.bv w, Ops.Bv.bvrotateLeft k x⟩
    | _, _ => none
  | .bvRotateRight =>
    match children, vals with
    | [cK, _], [_, ⟨.bv w, x⟩] => do
      let k ← dagNatLitAt? p c cK
      some ⟨.bv w, Ops.Bv.bvrotateRight k x⟩
    | _, _ => none
  | .intToBv =>
    match children, vals with
    | [cW, _], [_, ⟨.int, n⟩] => do
      let w ← dagNatLitAt? p c cW
      some ⟨.bv w, Ops.Bv.intToBv w n⟩
    | _, _ => none
  | _ => evalTheoryOp? (toTheoryModel M) op declSort vals

/-- Option-valued evaluation body of `evalDagNodeStep` at global node `i`. -/
noncomputable def evalDagNodeOpt (p : Prob) (c : Cert) (M : Model (dagSig p c)) (i : Nat)
    (ih : (y : Nat) → y < i → VarEnv M.R M.U M.D → DynVal M.R M.U M.D)
    (env : VarEnv M.R M.U M.D) : Option (DynVal M.R M.U M.D) := do
  let declSort := dagNodeSort p c i
  let (r, localPool, localLits) ← dagNodeAt? p c i
  let op ← NodeOp.ofUInt16? r.op
  match r.ar with
  | .symRef =>
    if op != .symRef || r.a1 != 0 then none
    else if hSym : r.a0.toNat < dagTotalSyms p c then
      let (sym, _) ← dagSymAt? p c r.a0.toNat
      if sym.arity != 0 then none
      else if sym.kind == .varSym then
        some ⟨declSort, (env r.a0.toNat declSort).getD (M.defaultVal declSort)⟩
      else if sym.kind == .funSym then
        have hFin : r.a0.toNat < (dagSig p c).funs.length := by
          simp [dagSig, dagTotalSyms] at hSym ⊢; exact hSym
        let fIdx : Fin (dagSig p c).funs.length := ⟨r.a0.toNat, hFin⟩
        let dom := ((dagSig p c).funs.get fIdx).args
        let argsVal ← castDynArgs? dom []
        some ⟨((dagSig p c).funs.get fIdx).ret, M.symApply fIdx argsVal⟩
      else none
    else none
  | .symApp =>
    if op != .symApp || r.a1.toNat < 2 || r.a0.toNat + r.a1.toNat > localPool.size then none
    else if hOff : r.a0.toNat < localPool.size then
      let symId := localPool[r.a0.toNat].toNat
      if hSym : symId < dagTotalSyms p c then
        let argCnt := r.a1.toNat - 1
        let bArgs ← extractBoundedPoolChildren? localPool i (r.a0.toNat + 1) argCnt
        let vals := bArgs.map fun ⟨ch, hc⟩ => ih ch hc env
        have hFin : symId < (dagSig p c).funs.length := by
          simp [dagSig, dagTotalSyms] at hSym ⊢; exact hSym
        let fIdx : Fin (dagSig p c).funs.length := ⟨symId, hFin⟩
        let dom := ((dagSig p c).funs.get fIdx).args
        let argsVal ← castDynArgs? dom vals
        some ⟨((dagSig p c).funs.get fIdx).ret, M.symApply fIdx argsVal⟩
      else none
    else none
  | .literal => do
    let limbs ← extractLitLimbs? localLits r.a0.toNat r.a1.toNat
    match op with
    | .intPos => some ⟨.int, (limbsToNat limbs : Int)⟩
    | .intNeg => some ⟨.int, -(limbsToNat limbs : Int)⟩
    | .realLit => do
      let q ← limbsToRat? limbs
      letI : RealField M.R := M.realField
      some ⟨.real, RealField.ofRat (R := M.R) q⟩
    | .bvLit =>
      match declSort with
      | .bv w => some ⟨.bv w, BitVec.ofNat w (limbsToNat limbs)⟩
      | _ => none
    | .strLit => do
      let cs ← limbsToSmtString? limbs
      some ⟨.seq .char, cs⟩
    | _ => none
  | .inline0 =>
    evalDagPureOp? p c M op declSort [] []
  | .inline1 =>
    if hc0 : r.a0.toNat < i then
      let v0 := ih r.a0.toNat hc0 env
      evalDagPureOp? p c M op declSort [r.a0.toNat] [v0]
    else none
  | .inline2 =>
    if hc0 : r.a0.toNat < i then
      if hc1 : r.a1.toNat < i then
        let v0 := ih r.a0.toNat hc0 env
        let v1 := ih r.a1.toNat hc1 env
        evalDagPureOp? p c M op declSort [r.a0.toNat, r.a1.toNat] [v0, v1]
      else none
    else none
  | .pooled => do
    let bChildren ← extractBoundedPoolChildren? localPool i r.a0.toNat r.a1.toNat
    if op == .forallOp then do
      let (bVars, bBody) ← splitBoundedInitLast? bChildren
      let vars ← dagResolveBinderVars? p c (bVars.map Subtype.val)
      some ⟨.bool, evalForallVars vars (fun env' => dynHolds (ih bBody.1 bBody.2 env')) env⟩
    else if op == .existsOp then do
      let (bVars, bBody) ← splitBoundedInitLast? bChildren
      let vars ← dagResolveBinderVars? p c (bVars.map Subtype.val)
      some ⟨.bool, evalExistsVars vars (fun env' => dynHolds (ih bBody.1 bBody.2 env')) env⟩
    else
      let rawIds := bChildren.map Subtype.val
      let vals := bChildren.map fun ⟨ch, hc⟩ => ih ch hc env
      evalDagPureOp? p c M op declSort rawIds vals

/-- Single well-founded step for `dagEvalNode` at global node index `i` in `(p, c)`. -/
noncomputable def evalDagNodeStep (p : Prob) (c : Cert) (M : Model (dagSig p c)) (i : Nat)
    (ih : (y : Nat) → y < i → VarEnv M.R M.U M.D → DynVal M.R M.U M.D)
    (env : VarEnv M.R M.U M.D) : DynVal M.R M.U M.D :=
  let declSort := dagNodeSort p c i
  (evalDagNodeOpt p c M i ih env).getD ⟨declSort, M.defaultVal declSort⟩

/-- Well-founded denotational evaluation of global DAG node `i` in `(p, c)`. -/
noncomputable def dagEvalNode (p : Prob) (c : Cert) (M : Model (dagSig p c)) (i : Nat)
    (env : VarEnv M.R M.U M.D) : DynVal M.R M.U M.D :=
  WellFounded.fix Nat.lt_wfRel.wf (evalDagNodeStep p c M) i env

/-- Closed top-level denotation of `TermId` `tid` in `(p, c)` under model `M`. -/
noncomputable def dagEvalTerm (p : Prob) (c : Cert) (M : Model (dagSig p c)) (tid : TermId) :
    DynVal M.R M.U M.D :=
  dagEvalNode p c M tid.toNat VarEnv.empty

/-- Proposition asserting that global node `tid` evaluates to a true Boolean formula in `M`. -/
def dagHolds (p : Prob) (c : Cert) (M : Model (dagSig p c)) (tid : TermId) : Prop :=
  dynHolds (dagEvalTerm p c M tid)

/-- True iff `tid` is a canonical `boolFalse` constant node in `(p, c)`. -/
def isFalseNodeB (p : Prob) (c : Cert) (tid : TermId) : Bool :=
  match dagNodeRec? p c tid.toNat with
  | some r => r.op == NodeOp.boolFalse.toUInt16 && r.ar == .inline0 && r.a0 == 0 && r.a1 == 0
  | none => false

/-! ## 2. Pass-1 DAG Well-Formedness, Extensible `StepRulePred`, Scope Stack & `ProofOk` -/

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

/-- Semantic soundness contract for an extra rule predicate `R`. -/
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
  deriving DecidableEq, Repr, BEq, Inhabited

/-- Abstract L3 replay state across `CERT.STEP` transitions. -/
structure ReplayState where
  stepIdx : Nat
  facts   : Array (Option TermId)
  scopes  : List ReplayScope
  deriving DecidableEq, Repr, BEq, Inhabited

/-- Initial L3 replay state before step `0`. -/
def ReplayState.init : ReplayState :=
  { stepIdx := 0, facts := #[], scopes := [] }

/-- Strictly descending scope start indices, all strictly below `bound`. -/
def ScopeStackWf : Nat → List ReplayScope → Prop
  | _, [] => True
  | bound, sc :: rest => sc.startStep < bound ∧ ScopeStackWf sc.startStep rest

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
    match opc with
    | .assume =>
      st.scopes = [] ∧ step.prems.size = 0 ∧
      (∃ slot : UInt32, step.args.toList = [slot] ∧
        ∃ hSlot : slot.toNat < p.asserts.size, p.asserts[slot.toNat] = step.header.concl) ∧
      st' = { stepIdx := st.stepIdx + 1
              facts   := st.facts.push (some step.header.concl)
              scopes  := st.scopes }
    | .lemma =>
      step.prems.size = 0 ∧
      (∃ slot : UInt32, step.args.toList = [slot] ∧
        ∃ hSlot : slot.toNat < p.lemmas.size, p.lemmas[slot.toNat] = step.header.concl) ∧
      st' = { stepIdx := st.stepIdx + 1
              facts   := st.facts.push (some step.header.concl)
              scopes  := st.scopes }
    | .push =>
      step.prems.size = 0 ∧ step.args.size = 0 ∧
      st.scopes.length + 1 ≤ c.header.maxDepth.toNat ∧
      st' = { stepIdx := st.stepIdx + 1
              facts   := st.facts.push (some step.header.concl)
              scopes  := ⟨st.stepIdx, step.header.concl⟩ :: st.scopes }
    | .pop =>
      ∃ sc rest bodyTid,
        st.scopes = sc :: rest ∧
        step.prems.size = 1 ∧ step.args.size = 0 ∧
        premTerms = [bodyTid] ∧
        isImpliesNodeB p c step.header.concl sc.hypTid bodyTid = true ∧
        st'.stepIdx = st.stepIdx + 1 ∧
        st'.scopes = rest ∧
        PopFactsUpdated st.facts st'.facts sc.startStep st.stepIdx step.header.concl
    | _ =>
      R p c step premTerms ∧
      st' = { stepIdx := st.stepIdx + 1
              facts   := st.facts.push (some step.header.concl)
              scopes  := st.scopes }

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
def ProofOk (R : StepRulePred) (p : Prob) (c : Cert) : Prop :=
  ∃ allSorts allSyms allNodes stFin lastTid,
    DagTablesWf p c allSorts allSyms allNodes ∧
    StepsOk R p c allNodes ReplayState.init c.steps.toList stFin ∧
    stFin.scopes = [] ∧
    0 < stFin.stepIdx ∧
    stFin.facts[stFin.stepIdx - 1]? = some (some lastTid) ∧
    isFalseNodeB p c lastTid = true

end

/-! ## 3. Table-Resolution & DAG-Evaluation Lemmas (`<= std3`) -/

public section

theorem dagEvalNode_eq (p : Prob) (c : Cert) (M : Model (dagSig p c)) (i : Nat)
    (env : VarEnv M.R M.U M.D) :
    dagEvalNode p c M i env =
      evalDagNodeStep p c M i (fun y _ env' => dagEvalNode p c M y env') env := by
  unfold dagEvalNode
  exact congrFun (WellFounded.fix_eq Nat.lt_wfRel.wf (evalDagNodeStep p c M) i) env

theorem dagTablesWf_probWf {p : Prob} {c : Cert} {s y n}
    (h : DagTablesWf p c s y n) : p.Wf := by
  rcases h with ⟨_, _, pSorts, pSyms, pNodes, hvp, _, _, _⟩
  simp [Prob.Wf, Prob.checkWf, hvp]

theorem dagWfTables_of_dagWf {p : Prob} {c : Cert} (hdag : DagWf p c) : DagWfTables p c := by
  have hpc := dagWf_imp_probWf hdag
  have hpw := Prob.wellFramed_of_wf hpc.1
  unfold DagWf checkDagWf at hdag
  have hcF : (!c.wellFramedB) = false := by simp [Cert.WellFramed] at hpc; simp [hpc.2]
  simp only [hcF, Bool.false_eq_true, ↓reduceIte] at hdag
  cases hvp : validateProbTables? p with
  | none => simp [hvp] at hdag
  | some pT =>
    rcases pT with ⟨pSorts, pSyms, pNodes⟩
    simp only [hvp] at hdag
    cases hs : resolveSortTable? c.sortsX.toList pSorts with
    | none => simp [hs] at hdag
    | some allSorts =>
      simp only [hs] at hdag
      cases hy : resolveSymTable? c.poolX allSorts c.symsX.toList pSyms with
      | none => simp [hy] at hdag
      | some allSyms =>
        simp only [hy] at hdag
        cases hn : validateNodeTable? c.poolX c.litsX allSorts allSyms c.nodesX.toList pNodes with
        | none => simp [hn] at hdag
        | some allNodes =>
          exact ⟨allSorts, allSyms, allNodes, hpw, hpc.2, pSorts, pSyms, pNodes, hvp, hs, hy, hn⟩

theorem resolveSortTable?_eq_total {rs : List SortRec} {acc out : Array SmtSort}
    (h : resolveSortTable? rs acc = some out) :
    out = resolveSortsTotal rs acc ∧ out.size = acc.size + rs.length ∧ ArrayPrefix acc out := by
  induction rs generalizing acc with
  | nil =>
    simp only [resolveSortTable?, Option.some.injEq] at h
    subst h
    exact ⟨rfl, by simp, arrayPrefix_refl acc⟩
  | cons r rs ih =>
    simp only [resolveSortTable?] at h
    cases hr : resolveSortRec? acc r with
    | none => simp [hr] at h
    | some s =>
      simp only [hr] at h
      rcases ih h with ⟨heq, hsz, hpfx⟩
      have htot : resolveSortRecTotal acc r = s := by simp [resolveSortRecTotal, hr]
      refine ⟨by simpa [resolveSortsTotal, htot] using heq, ?_, ?_⟩
      · simpa [Array.size_push, List.length_cons, Nat.add_right_comm, Nat.add_assoc] using hsz
      · exact arrayPrefix_trans (arrayPrefix_push acc s) hpfx

theorem dagSortOf_prob_eq {p : Prob} {c : Cert} {sid : Nat} (hsid : sid < p.sorts.size) :
    dagSortOf p c sid = p.sortOf sid := by
  have hpfx := (resolveSortsTotal_step c.sortsX.toList p.resolvedSorts).1
  have hsz : p.resolvedSorts.size = p.sorts.size := by
    simpa [Prob.resolvedSorts] using (resolveSortsTotal_step p.sorts.toList #[]).2
  have hsid' : sid < p.resolvedSorts.size := by omega
  unfold dagSortOf dagResolvedSorts Prob.sortOf
  rw [hpfx.2 sid hsid', Array.getElem?_eq_getElem hsid']

private theorem resolvePoolSorts?_spec {localPool : Array UInt32} {sorts : Array SmtSort}
    {off k : Nat} {argSorts : List SmtSort}
    (h : resolvePoolSorts? localPool sorts off k = some argSorts) :
    argSorts.length = k ∧
    (∀ j < k, ∃ hOff : off + j < localPool.size,
      (localPool[off + j]).toNat < sorts.size) ∧
    argSorts = (List.range k).map fun j =>
      (sorts[((localPool[off + j]?).getD 0).toNat]?).getD .bool := by
  induction k generalizing off argSorts with
  | zero =>
    simp only [resolvePoolSorts?, Option.some.injEq] at h
    subst h
    exact ⟨rfl, fun _ hj => by omega, rfl⟩
  | succ k ih =>
    simp only [resolvePoolSorts?] at h
    by_cases h1 : off < localPool.size
    · simp only [h1, ↓reduceDIte] at h
      by_cases h2 : localPool[off].toNat < sorts.size
      · simp only [h2, ↓reduceDIte] at h
        cases hrest : resolvePoolSorts? localPool sorts (off + 1) k with
        | none => simp [hrest] at h
        | some rest =>
          simp only [hrest, Option.some.injEq] at h
          subst h
          rcases ih hrest with ⟨hlen, hbnd, hmap⟩
          refine ⟨by simp [hlen], ?_, ?_⟩
          · intro j hj
            cases j with
            | zero => exact ⟨by simpa using h1, by simpa using h2⟩
            | succ j' =>
              have hj' : j' < k := by omega
              rcases hbnd j' hj' with ⟨ho, hs⟩
              have hidx : off + (j' + 1) = (off + 1) + j' := by omega
              refine ⟨by omega, ?_⟩
              simpa [hidx] using hs
          · rw [List.range_succ_eq_map, List.map_cons, List.map_map]
            congr 1
            · rw [Nat.add_zero, Array.getElem?_eq_getElem h1]
              simp only [Option.getD_some, Array.getElem?_eq_getElem h2]
            · rw [hmap]
              apply List.map_congr_left
              intro j _
              have hidx : off + (j + 1) = (off + 1) + j := by omega
              simp [Function.comp, hidx]
      · simp [h2] at h
    · simp [h1] at h

private theorem resolveSymRec?_spec {localPool : Array UInt32} {sorts : Array SmtSort}
    {acc : Array (SymKind × FunSig)} {r : SymRec} {entry : SymKind × FunSig}
    (h : resolveSymRec? localPool sorts acc r = some entry) :
    entry.1 = r.kind ∧
    r.retSort.toNat < sorts.size ∧
    entry.2.args.length = r.arity.toNat ∧
    (∀ j < r.arity.toNat, ∃ hOff : r.argPoolOff.toNat + j < localPool.size,
      (localPool[r.argPoolOff.toNat + j]).toNat < sorts.size) ∧
    entry.2 = symFunSigWith sorts localPool r := by
  unfold resolveSymRec? at h
  by_cases h1 : r.self.toNat != acc.size || !SymRec.arityValid r.arity
  · simp [h1] at h
  · simp only [h1, Bool.false_eq_true, ↓reduceIte] at h
    by_cases h2 : !((r.kind == .funSym) || (r.kind == .varSym && r.arity == 0))
    · simp [h2] at h
    · simp only [h2, Bool.false_eq_true, ↓reduceIte] at h
      by_cases hret : r.retSort.toNat < sorts.size
      · simp only [hret, ↓reduceDIte] at h
        by_cases hlim : r.argPoolOff.toNat + r.arity.toNat ≤ localPool.size
        · simp only [hlim, ↓reduceIte] at h
          cases hp : resolvePoolSorts? localPool sorts r.argPoolOff.toNat r.arity.toNat with
          | none => simp [hp] at h
          | some argSorts =>
            simp only [hp, Option.some.injEq] at h
            subst h
            rcases resolvePoolSorts?_spec hp with ⟨hlen, hbnd, hmap⟩
            refine ⟨rfl, hret, hlen, hbnd, ?_⟩
            unfold symFunSigWith
            dsimp only
            rw [Array.getElem?_eq_getElem hret, Option.getD_some, hmap]
        · simp [hlim] at h
      · simp [hret] at h

private theorem resolveSymTable?_spec {localPool : Array UInt32} {sorts : Array SmtSort}
    {syms : List SymRec} {acc out : Array (SymKind × FunSig)}
    (h : resolveSymTable? localPool sorts syms acc = some out) :
    out.size = acc.size + syms.length ∧
    ArrayPrefix acc out ∧
    ∀ j (hj : j < syms.length),
      ∃ entry,
        out[acc.size + j]? = some entry ∧
        entry.1 = syms[j].kind ∧
        syms[j].retSort.toNat < sorts.size ∧
        entry.2.args.length = syms[j].arity.toNat ∧
        (∀ t < syms[j].arity.toNat,
          ∃ hOff : syms[j].argPoolOff.toNat + t < localPool.size,
            (localPool[syms[j].argPoolOff.toNat + t]).toNat < sorts.size) ∧
        entry.2 = symFunSigWith sorts localPool syms[j] := by
  induction syms generalizing acc with
  | nil =>
    simp only [resolveSymTable?, Option.some.injEq] at h
    subst h
    exact ⟨by simp, arrayPrefix_refl acc, fun j hj => by simp at hj⟩
  | cons r rs ih =>
    simp only [resolveSymTable?] at h
    cases hr : resolveSymRec? localPool sorts acc r with
    | none => simp [hr] at h
    | some entry =>
      simp only [hr] at h
      rcases ih h with ⟨hsz, hpfx, hrest⟩
      rcases resolveSymRec?_spec hr with ⟨hk, hret, har, hbnd, hsig⟩
      have hsz' : out.size = acc.size + (r :: rs).length := by
        simpa [Array.size_push, List.length_cons, Nat.add_right_comm, Nat.add_assoc] using hsz
      refine ⟨hsz', arrayPrefix_trans (arrayPrefix_push acc entry) hpfx, ?_⟩
      intro j hj
      cases j with
      | zero =>
        have hltPush : acc.size < (acc.push entry).size := by simp
        have hget : out[acc.size]? = some entry := by
          have h1 := hpfx.2 acc.size hltPush
          have h2 : (acc.push entry)[acc.size] = entry := by simp
          rw [h2] at h1
          exact h1
        exact ⟨entry, by simpa using hget, hk, hret, har, hbnd, hsig⟩
      | succ j' =>
        have hj' : j' < rs.length := by simp at hj; omega
        rcases hrest j' hj' with ⟨e, hget, h1, h2, h3, h4, h5⟩
        have hidx : (acc.push entry).size + j' = acc.size + (j' + 1) := by
          simp [Array.size_push]; omega
        rw [hidx] at hget
        exact ⟨e, hget, h1, h2, h3, h4, h5⟩

theorem symFunSigWith_prefix {s1 s2 : Array SmtSort} {localPool : Array UInt32} {r : SymRec}
    (hpfx : ArrayPrefix s1 s2)
    (hret : r.retSort.toNat < s1.size)
    (hbnd : ∀ t < r.arity.toNat, ∃ hOff : r.argPoolOff.toNat + t < localPool.size,
      (localPool[r.argPoolOff.toNat + t]).toNat < s1.size) :
    symFunSigWith s2 localPool r = symFunSigWith s1 localPool r := by
  unfold symFunSigWith
  dsimp only
  congr 1
  · apply List.map_congr_left
    intro j hj
    have hjLt : j < r.arity.toNat := List.mem_range.mp hj
    rcases hbnd j hjLt with ⟨hOff, hsLt⟩
    rw [Array.getElem?_eq_getElem hOff, Option.getD_some,
        hpfx.2 _ hsLt, Array.getElem?_eq_getElem hsLt]
  · rw [hpfx.2 _ hret, Array.getElem?_eq_getElem hret]

theorem dagSig_funs_take {p : Prob} {c : Cert} (hwf : p.Wf) :
    (dagSig p c).funs.take p.sig.funs.length = p.sig.funs := by
  unfold Prob.Wf Prob.checkWf validateProbTables? at hwf
  by_cases hbad : !p.wellFramedB || p.header.nDt != 0
  · simp [hbad] at hwf
  · simp only [hbad, Bool.false_eq_true, ↓reduceIte, bind, Option.bind] at hwf
    cases hs : resolveSortTable? p.sorts.toList #[] with
    | none => simp [hs] at hwf
    | some pSorts =>
      simp only [hs] at hwf
      cases hy : resolveSymTable? p.pool pSorts p.syms.toList #[] with
      | none => simp [hy] at hwf
      | some pSyms =>
        rcases resolveSortTable?_eq_total hs with ⟨hSortsEq, _, _⟩
        rcases resolveSymTable?_spec hy with ⟨_, _, hSymAll⟩
        have hPfxSorts : ArrayPrefix pSorts (dagResolvedSorts p c) := by
          rw [hSortsEq]
          exact (resolveSortsTotal_step c.sortsX.toList p.resolvedSorts).1
        have hmapEq : p.syms.toList.map (symFunSigWith (dagResolvedSorts p c) p.pool) =
            p.syms.toList.map p.symFunSig := by
          apply List.ext_getElem
          · simp
          · intro j hj1 hj2
            simp only [List.length_map] at hj1
            rw [List.getElem_map, List.getElem_map]
            rcases hSymAll j hj1 with ⟨_, _, _, hret, _, hbnd, _⟩
            have h1 := symFunSigWith_prefix hPfxSorts hret hbnd
            rw [h1, hSortsEq]
            rfl
        unfold dagSig Prob.sig
        dsimp only
        rw [hmapEq, List.take_left' (by simp)]

private theorem extractBounded_imp_pool {pool : Array UInt32} {bound off k : Nat}
    {bcs : List { c : Nat // c < bound }}
    (h : extractBoundedPoolChildren? pool bound off k = some bcs) :
    extractPoolChildren? pool bound off k = some (bcs.map Subtype.val) := by
  induction k generalizing off bcs with
  | zero =>
    simp only [extractBoundedPoolChildren?, Option.some.injEq] at h
    subst h; rfl
  | succ k ih =>
    simp only [extractBoundedPoolChildren?] at h
    by_cases h1 : off < pool.size
    · simp only [h1, ↓reduceDIte] at h
      by_cases h2 : pool[off].toNat < bound
      · simp only [h2, ↓reduceDIte] at h
        cases hrest : extractBoundedPoolChildren? pool bound (off + 1) k with
        | none => simp [hrest] at h
        | some rest =>
          simp only [hrest, Option.some.injEq] at h
          subst h
          simp [extractPoolChildren?, h1, h2, ih hrest]
      · simp [h2] at h
    · simp [h1] at h

private theorem arityCode_beq_iff {a b : ArityCode} : (a == b) = true ↔ a = b := by
  cases a <;> cases b <;> decide

private theorem nodeOp_toUInt16_of_ofUInt16? {w : UInt16} {op : NodeOp}
    (h : NodeOp.ofUInt16? w = some op) : op.toUInt16 = w := by
  unfold NodeOp.ofUInt16? at h
  split at h <;> cases h <;> rfl

private theorem natLitOfRec_eq (r : NodeRec) (lits : Array UInt64) (s : SmtSort) :
    (if (r.ar != .literal || r.op != NodeOp.intPos.toUInt16) = true then none
     else if (s != .int || decide (r.a0.toNat + r.a1.toNat > lits.size)) = true then none
     else (extractLitLimbs? lits r.a0.toNat r.a1.toNat).bind fun limbs =>
       if nonZeroTopLimbB limbs = true then some (limbsToNat limbs) else none) =
    (if (r.ar == .literal && r.op == NodeOp.intPos.toUInt16 &&
         s == .int && decide (r.a0.toNat + r.a1.toNat ≤ lits.size)) = true then
       match extractLitLimbs? lits r.a0.toNat r.a1.toNat with
       | some limbs => if nonZeroTopLimbB limbs = true then some (limbsToNat limbs) else none
       | none => none
     else none) := by
  cases r.ar <;> try rfl
  by_cases hop : r.op = NodeOp.intPos.toUInt16
  · rw [hop]
    by_cases hs : s = .int
    · subst hs
      by_cases hle : r.a0.toNat + r.a1.toNat ≤ lits.size
      · have hgt : ¬ (r.a0.toNat + r.a1.toNat > lits.size) := Nat.not_lt.mpr hle
        simp only [bne, beq_self_eq_true, Bool.not_true, Bool.false_or, decide_eq_true hle,
          decide_eq_false hgt, Bool.false_eq_true, ↓reduceIte]
        cases extractLitLimbs? lits r.a0.toNat r.a1.toNat <;> rfl
      · have hgt : r.a0.toNat + r.a1.toNat > lits.size := Nat.lt_of_not_le hle
        simp [bne, hle, hgt]
    · have hsf : (s == .int) = false := beq_false_of_ne hs
      simp [bne, hsf]
  · have hopf : (r.op == NodeOp.intPos.toUInt16) = false := beq_false_of_ne hop
    simp [bne, hopf]

private theorem validateNodeRec?_pooled {localPool : Array UInt32} {localLits : Array UInt64}
    {sorts : Array SmtSort} {syms : Array (SymKind × FunSig)}
    {acc : Array ValidNodeInfo} {r : NodeRec} {op : NodeOp} {info : ValidNodeInfo}
    (hSrt : r.sortId.toNat < sorts.size) (hop : NodeOp.ofUInt16? r.op = some op)
    (har : r.ar = .pooled)
    (h : validateNodeRec? localPool localLits sorts syms acc r = some info) :
    ∃ cs, extractPoolChildren? localPool acc.size r.a0.toNat r.a1.toNat = some cs ∧
      checkOpTypingB acc op cs sorts[r.sortId.toNat] = true ∧
      info = { sort := sorts[r.sortId.toNat] } := by
  unfold validateNodeRec? at h
  simp only [hSrt, ↓reduceDIte, hop, har, bind, Option.bind] at h
  generalize hb :
    (isNonOpNodeTag op ||
      !decide (if isBinderNodeOp op = true then r.a1.toNat ≥ 2 else r.a1.toNat ≥ 3) ||
      decide (r.a0.toNat + r.a1.toNat > localPool.size)) = b at h
  cases b with
  | true => simp at h
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    cases hex : extractPoolChildren? localPool acc.size r.a0.toNat r.a1.toNat with
    | none => simp [hex] at h
    | some cs =>
      simp only [hex] at h
      by_cases htyp : checkOpTypingB acc op cs sorts[r.sortId.toNat] = true
      · simp only [htyp, ↓reduceIte, Option.some.injEq] at h
        exact ⟨cs, rfl, htyp, h.symm⟩
      · simp [htyp] at h

private theorem validateNodeRec?_sort {localPool : Array UInt32} {localLits : Array UInt64}
    {sorts : Array SmtSort} {syms : Array (SymKind × FunSig)}
    {acc : Array ValidNodeInfo} {r : NodeRec} {info : ValidNodeInfo}
    (h : validateNodeRec? localPool localLits sorts syms acc r = some info) :
    r.sortId.toNat < sorts.size ∧ info.sort = (sorts[r.sortId.toNat]?).getD .bool := by
  have hOrig := h
  unfold validateNodeRec? at h
  by_cases hSort : r.sortId.toNat < sorts.size
  · simp only [hSort, ↓reduceDIte, bind, Option.bind] at h
    have hGet : (sorts[r.sortId.toNat]?).getD .bool = sorts[r.sortId.toNat] := by
      rw [Array.getElem?_eq_getElem hSort]; rfl
    rw [hGet]
    cases hop : NodeOp.ofUInt16? r.op with
    | none => simp [hop] at h
    | some op =>
      simp only [hop] at h
      cases har : r.ar with
      | symRef =>
        simp only [har] at h
        split at h
        · cases h
        · split at h
          · split at h
            · cases h; exact ⟨hSort, rfl⟩
            · cases h
          · cases h
      | symApp =>
        simp only [har] at h
        split at h
        · cases h
        · split at h
          · split at h
            · split at h
              · cases h
              · cases hex : extractPoolChildren? localPool acc.size (r.a0.toNat + 1)
                    (r.a1.toNat - 1) with
                | none => simp [hex] at h
                | some argIds =>
                  simp only [hex] at h
                  split at h
                  · cases h; exact ⟨hSort, rfl⟩
                  · cases h
            · cases h
          · cases h
      | literal =>
        simp only [har] at h
        split at h
        · cases h
        · cases hex : extractLitLimbs? localLits r.a0.toNat r.a1.toNat with
          | none => simp [hex] at h
          | some limbs =>
            simp only [hex] at h
            cases op <;> simp only [] at h <;> try cases h
            · split at h
              · rename_i hc
                cases h
                have hs : sorts[r.sortId.toNat] = .int := by
                  simp only [Bool.and_eq_true, beq_iff_eq] at hc; exact hc.1
                exact ⟨hSort, hs.symm⟩
              · cases h
            · split at h
              · rename_i hc
                cases h
                have hs : sorts[r.sortId.toNat] = .int := by
                  simp only [Bool.and_eq_true, beq_iff_eq] at hc; exact hc.1.1
                exact ⟨hSort, hs.symm⟩
              · cases h
            · split at h
              · rename_i hs
                split at h
                · cases h; exact ⟨hSort, hs.symm⟩
                · cases h
              · cases h
            · split at h
              · rename_i hc
                cases h
                have hs : sorts[r.sortId.toNat] = .seq .char := by
                  simp only [Bool.and_eq_true, beq_iff_eq] at hc; exact hc.1
                exact ⟨hSort, hs.symm⟩
              · cases h
            · split at h
              · rename_i hc
                cases h
                have hs : sorts[r.sortId.toNat] = .real := by
                  simp only [Bool.and_eq_true, beq_iff_eq] at hc; exact hc.1
                exact ⟨hSort, hs.symm⟩
              · cases h
      | inline0 | inline1 | inline2 =>
        simp only [har] at h
        split at h
        · cases h
        · split at h
          · cases h; exact ⟨hSort, rfl⟩
          · cases h
      | pooled =>
        rcases validateNodeRec?_pooled hSort hop har hOrig with ⟨_, _, _, rfl⟩
        exact ⟨hSort, rfl⟩
  · simp [hSort] at h

private theorem validateNodeRec?_natLit {localPool : Array UInt32} {localLits : Array UInt64}
    {sorts : Array SmtSort} {syms : Array (SymKind × FunSig)}
    {acc : Array ValidNodeInfo} {r : NodeRec} {info : ValidNodeInfo}
    (h : validateNodeRec? localPool localLits sorts syms acc r = some info) :
    info.natLit? =
      if (r.ar == .literal && r.op == NodeOp.intPos.toUInt16 &&
          (sorts[r.sortId.toNat]?).getD .bool == .int &&
          decide (r.a0.toNat + r.a1.toNat ≤ localLits.size)) = true then
        match extractLitLimbs? localLits r.a0.toNat r.a1.toNat with
        | some limbs => if nonZeroTopLimbB limbs = true then some (limbsToNat limbs) else none
        | none => none
      else none := by
  have hOrig := h
  have hSrt := (validateNodeRec?_sort h).1
  unfold validateNodeRec? at h
  simp only [hSrt, ↓reduceDIte, bind, Option.bind] at h
  cases hop : NodeOp.ofUInt16? r.op with
  | none => simp [hop] at h
  | some op =>
    simp only [hop] at h
    have hopW : op.toUInt16 = r.op := nodeOp_toUInt16_of_ofUInt16? hop
    cases har : r.ar with
    | literal =>
      simp only [har] at h
      by_cases hlim : r.a0.toNat + r.a1.toNat > localLits.size
      · simp [hlim] at h
      · simp only [hlim, ↓reduceIte] at h
        cases hex : extractLitLimbs? localLits r.a0.toNat r.a1.toNat with
        | none => simp [hex] at h
        | some limbs =>
          simp only [hex] at h
          cases op with
          | intPos =>
            by_cases hc : (sorts[r.sortId.toNat] == .int && nonZeroTopLimbB limbs) = true
            · simp only [hc, ↓reduceIte, Option.some.injEq] at h
              subst h
              simp only [Bool.and_eq_true, beq_iff_eq] at hc
              have hle : r.a0.toNat + r.a1.toNat ≤ localLits.size := Nat.le_of_not_lt hlim
              have harT : (ArityCode.literal == .literal) = true := rfl
              simp [harT, ← hopW, Array.getElem?_eq_getElem hSrt, hc.1, hc.2, hle]
            · simp [hc] at h
          | intNeg =>
            have hopNe : (r.op == NodeOp.intPos.toUInt16) = false := by rw [← hopW]; decide
            by_cases hc : (sorts[r.sortId.toNat] == .int && !limbs.isEmpty &&
                nonZeroTopLimbB limbs) = true
            · simp only [hc, ↓reduceIte, Option.some.injEq] at h; subst h; simp [hopNe]
            · simp [hc] at h
          | realLit =>
            have hopNe : (r.op == NodeOp.intPos.toUInt16) = false := by rw [← hopW]; decide
            by_cases hc : (sorts[r.sortId.toNat] == .real && (limbsToRat? limbs).isSome) = true
            · simp only [hc, ↓reduceIte, Option.some.injEq] at h; subst h; simp [hopNe]
            · simp [hc] at h
          | bvLit =>
            have hopNe : (r.op == NodeOp.intPos.toUInt16) = false := by rw [← hopW]; decide
            cases hs : sorts[r.sortId.toNat] with
            | bv w =>
              simp only [hs] at h
              by_cases hc : bvLitCanonicalB w limbs = true
              · simp only [hc, ↓reduceIte, Option.some.injEq] at h; subst h; simp [hopNe]
              · simp [hc] at h
            | _ => simp [hs] at h
          | strLit =>
            have hopNe : (r.op == NodeOp.intPos.toUInt16) = false := by rw [← hopW]; decide
            by_cases hc : (sorts[r.sortId.toNat] == .seq .char &&
                (limbsToSmtString? limbs).isSome) = true
            · simp only [hc, ↓reduceIte, Option.some.injEq] at h; subst h; simp [hopNe]
            · simp [hc] at h
          | _ => simp at h
    | symRef =>
      simp only [har] at h
      have hnone : info.natLit? = none := by
        split at h
        · cases h
        · split at h
          · split at h
            · cases h; rfl
            · cases h
          · cases h
      rw [hnone]; rfl
    | symApp =>
      simp only [har] at h
      have hnone : info.natLit? = none := by
        split at h
        · cases h
        · split at h
          · split at h
            · split at h
              · cases h
              · cases hex : extractPoolChildren? localPool acc.size (r.a0.toNat + 1)
                    (r.a1.toNat - 1) with
                | none => simp [hex] at h
                | some _ =>
                  simp only [hex] at h
                  split at h
                  · cases h; rfl
                  · cases h
            · cases h
          · cases h
      rw [hnone]; rfl
    | inline0 | inline1 | inline2 =>
      simp only [har] at h
      have hnone : info.natLit? = none := by
        split at h
        · cases h
        · split at h
          · cases h; rfl
          · cases h
      rw [hnone]; rfl
    | pooled =>
      rcases validateNodeRec?_pooled hSrt hop har hOrig with ⟨_, _, _, rfl⟩
      rfl

private theorem validateNodeTable?_spec {localPool : Array UInt32} {localLits : Array UInt64}
    {sorts : Array SmtSort} {syms : Array (SymKind × FunSig)}
    {nodes : List NodeRec} {acc out : Array ValidNodeInfo}
    (h : validateNodeTable? localPool localLits sorts syms nodes acc = some out) :
    out.size = acc.size + nodes.length ∧
    ArrayPrefix acc out ∧
    ∀ j (hj : j < nodes.length),
      ∃ pfx info,
        ArrayPrefix pfx out ∧
        pfx.size = acc.size + j ∧
        out[acc.size + j]? = some info ∧
        validateNodeRec? localPool localLits sorts syms pfx nodes[j] = some info := by
  induction nodes generalizing acc with
  | nil =>
    simp only [validateNodeTable?, Option.some.injEq] at h
    subst h
    exact ⟨by simp, arrayPrefix_refl acc, fun j hj => by simp at hj⟩
  | cons r rs ih =>
    simp only [validateNodeTable?] at h
    cases hr : validateNodeRec? localPool localLits sorts syms acc r with
    | none => simp [hr] at h
    | some info =>
      simp only [hr] at h
      rcases ih h with ⟨hsz, hpfx, hrest⟩
      have hsz' : out.size = acc.size + (r :: rs).length := by
        simpa [Array.size_push, List.length_cons, Nat.add_right_comm, Nat.add_assoc] using hsz
      refine ⟨hsz', arrayPrefix_trans (arrayPrefix_push acc info) hpfx, ?_⟩
      intro j hj
      cases j with
      | zero =>
        have hltPush : acc.size < (acc.push info).size := by simp
        have hget : out[acc.size]? = some info := by
          have h1 := hpfx.2 acc.size hltPush
          have h2 : (acc.push info)[acc.size] = info := by simp
          rw [h2] at h1
          exact h1
        exact ⟨acc, info, arrayPrefix_trans (arrayPrefix_push acc info) hpfx,
          by simp, by simpa using hget, hr⟩
      | succ j' =>
        have hj' : j' < rs.length := by simp at hj; omega
        rcases hrest j' hj' with ⟨pfx, e, hp, hps, hget, hrec⟩
        have hidx : (acc.push info).size + j' = acc.size + (j' + 1) := by
          simp [Array.size_push]; omega
        rw [hidx] at hget
        exact ⟨pfx, e, hp, by omega, hget, hrec⟩

private theorem dagTablesWf_node_rec {p : Prob} {c : Cert} {allSorts allSyms allNodes}
    (h : DagTablesWf p c allSorts allSyms allNodes) :
    allSorts = dagResolvedSorts p c ∧
    allSorts.size = dagTotalSorts p c ∧
    allSyms.size = dagTotalSyms p c ∧
    allNodes.size = dagTotalNodes p c ∧
    (∀ k (hk : k < allSyms.size),
      ∃ sr lpool,
        dagSymAt? p c k = some (sr, lpool) ∧
        allSyms[k].1 = sr.kind ∧
        (dagSig p c).funs[k]? = some allSyms[k].2) ∧
    (∀ i (hi : i < allNodes.size),
      ∃ r lpool llits pfx,
        dagNodeAt? p c i = some (r, lpool, llits) ∧
        ArrayPrefix pfx allNodes ∧
        pfx.size = i ∧
        r.sortId.toNat < allSorts.size ∧
        allNodes[i].sort = dagNodeSort p c i ∧
        dagNatLitAt? p c i = allNodes[i].natLit? ∧
        (∃ sorts' syms',
          ArrayPrefix sorts' allSorts ∧
          ArrayPrefix syms' allSyms ∧
          validateNodeRec? lpool llits sorts' syms' pfx r = some allNodes[i])) := by
  rcases h with ⟨_, _, pSorts, pSyms, pNodes, hvp, hsC, hyC, hnC⟩
  unfold validateProbTables? at hvp
  by_cases hbad : !p.wellFramedB || p.header.nDt != 0
  · simp [hbad] at hvp
  · simp only [hbad, Bool.false_eq_true, ↓reduceIte, bind, Option.bind] at hvp
    cases hsP : resolveSortTable? p.sorts.toList #[] with
    | none => simp [hsP] at hvp
    | some pS =>
      simp only [hsP] at hvp
      cases hyP : resolveSymTable? p.pool pS p.syms.toList #[] with
      | none => simp [hyP] at hvp
      | some pY =>
        simp only [hyP] at hvp
        cases hnP : validateNodeTable? p.pool p.lits pS pY p.nodes.toList #[] with
        | none => simp [hnP] at hvp
        | some pN =>
          simp only [hnP] at hvp
          split at hvp
          · simp only [Option.some.injEq, Prod.mk.injEq] at hvp
            rcases hvp with ⟨hEqS, hEqY, hEqN⟩
            subst hEqS; subst hEqY; subst hEqN
            rcases resolveSortTable?_eq_total hsP with ⟨hSpEq, hSpSz, _⟩
            rcases resolveSortTable?_eq_total hsC with ⟨hScEq, hScSz, hSpPfx⟩
            rcases resolveSymTable?_spec hyP with ⟨hYpSz, _, hYpAll⟩
            rcases resolveSymTable?_spec hyC with ⟨hYcSz, hYpPfx, hYcAll⟩
            rcases validateNodeTable?_spec hnP with ⟨hNpSz, _, hNpAll⟩
            rcases validateNodeTable?_spec hnC with ⟨hNcSz, hNpPfx, hNcAll⟩
            have hSortsEq : allSorts = dagResolvedSorts p c := by
              rw [hScEq, hSpEq]; rfl
            have hSortsSz : allSorts.size = dagTotalSorts p c := by
              unfold dagTotalSorts; simp at hSpSz hScSz; omega
            have hSymsSz : allSyms.size = dagTotalSyms p c := by
              unfold dagTotalSyms; simp at hYpSz hYcSz; omega
            have hNodesSz : allNodes.size = dagTotalNodes p c := by
              unfold dagTotalNodes; simp at hNpSz hNcSz; omega
            refine ⟨hSortsEq, hSortsSz, hSymsSz, hNodesSz, ?_, ?_⟩
            · intro k hk
              by_cases hkp : k < p.syms.size
              · have hkPy : k < pY.size := by simp at hYpSz; omega
                have hkL : k < p.syms.toList.length := by simpa using hkp
                rcases hYpAll k hkL with ⟨entry, hEntGet, hKind, hRet, _, hBnd, hSig⟩
                have hEntEq : pY[k] = entry := by
                  simp only [Array.size_empty, Nat.zero_add, Array.getElem?_eq_getElem hkPy,
                    Option.some.injEq] at hEntGet
                  exact hEntGet
                have hgetAll : allSyms[k] = entry := by
                  have h1 := hYpPfx.2 k hkPy
                  rw [Array.getElem?_eq_getElem hk] at h1
                  rw [← hEntEq]; exact Option.some.inj h1
                have hfsEq : symFunSigWith allSorts p.pool p.syms[k] =
                    symFunSigWith pS p.pool p.syms[k] :=
                  symFunSigWith_prefix hSpPfx hRet hBnd
                refine ⟨p.syms[k], p.pool, by simp [dagSymAt?, hkp], by rw [hgetAll]; exact hKind,
                  ?_⟩
                have hkFuns : k < (dagSig p c).funs.length := by
                  simp [dagSig, dagTotalSyms] at hk hSymsSz ⊢; omega
                rw [List.getElem?_eq_getElem hkFuns]
                congr 1
                simp only [dagSig, ← hSortsEq]
                rw [List.getElem_append_left (by simp [hkp]), List.getElem_map]
                change symFunSigWith allSorts p.pool p.syms[k] = allSyms[k].2
                rw [hfsEq, hgetAll]; exact hSig.symm
              · have hkC : k - p.syms.size < c.symsX.size := by
                  unfold dagTotalSyms at hSymsSz; omega
                have hkL : k - p.syms.size < c.symsX.toList.length := by simpa using hkC
                rcases hYcAll (k - p.syms.size) hkL with
                  ⟨entry, hEntGet, hKind, _, _, _, hSig⟩
                have hidx : pY.size + (k - p.syms.size) = k := by simp at hYpSz; omega
                rw [hidx, Array.getElem?_eq_getElem hk, Option.some.injEq] at hEntGet
                refine ⟨c.symsX[k - p.syms.size], c.poolX, by simp [dagSymAt?, hkp, hkC],
                  by rw [hEntGet]; exact hKind, ?_⟩
                have hkFuns : k < (dagSig p c).funs.length := by
                  simp [dagSig, dagTotalSyms] at hk hSymsSz ⊢; omega
                rw [List.getElem?_eq_getElem hkFuns]
                congr 1
                simp only [dagSig, ← hSortsEq]
                rw [List.getElem_append_right (by simp; omega)]
                simp only [List.length_map, Array.length_toList, List.getElem_map]
                change symFunSigWith allSorts c.poolX c.symsX[k - p.syms.size] = allSyms[k].2
                rw [hEntGet]; exact hSig.symm
            · intro i hi
              by_cases hip : i < p.nodes.size
              · have hiPn : i < pN.size := by simp at hNpSz; omega
                have hiL : i < p.nodes.toList.length := by simpa using hip
                rcases hNpAll i hiL with ⟨pfx, info, hpfxPn, hps, hInfoGet, hrec⟩
                have hInfoEq : pN[i] = info := by
                  simp only [Array.size_empty, Nat.zero_add, Array.getElem?_eq_getElem hiPn,
                    Option.some.injEq] at hInfoGet
                  exact hInfoGet
                have hgetAll : allNodes[i] = info := by
                  have h1 := hNpPfx.2 i hiPn
                  rw [Array.getElem?_eq_getElem hi] at h1
                  rw [← hInfoEq]; exact Option.some.inj h1
                have hrec' : validateNodeRec? p.pool p.lits pS pY pfx p.nodes[i] =
                    some allNodes[i] := by
                  simpa [hgetAll] using hrec
                rcases validateNodeRec?_sort hrec' with ⟨hsLt, hsortEq⟩
                have hsortDag : allNodes[i].sort = dagNodeSort p c i := by
                  rw [hsortEq]
                  unfold dagNodeSort dagNodeRec? dagNodeAt? dagSortOf
                  simp only [hip, ↓reduceDIte, Option.map_some, ← hSortsEq]
                  rw [hSpPfx.2 _ hsLt, Array.getElem?_eq_getElem hsLt]
                have hnatEq : dagNatLitAt? p c i = allNodes[i].natLit? := by
                  rw [validateNodeRec?_natLit hrec']
                  unfold dagNatLitAt?
                  simp only [dagNodeAt?, hip, ↓reduceDIte, bind, Option.bind]
                  have hds : dagSortOf p c p.nodes[i].sortId.toNat =
                      (pS[p.nodes[i].sortId.toNat]?).getD .bool := by
                    unfold dagSortOf
                    rw [← hSortsEq, hSpPfx.2 _ hsLt, Array.getElem?_eq_getElem hsLt]
                  rw [hds]
                  exact natLitOfRec_eq p.nodes[i] p.lits _
                exact ⟨p.nodes[i], p.pool, p.lits, pfx, by simp [dagNodeAt?, hip],
                  arrayPrefix_trans hpfxPn hNpPfx, by simpa using hps,
                  Nat.lt_of_lt_of_le hsLt hSpPfx.1, hsortDag, hnatEq,
                  pS, pY, hSpPfx, hYpPfx, hrec'⟩
              · have hiC : i - p.nodes.size < c.nodesX.size := by
                  unfold dagTotalNodes at hNodesSz; omega
                have hiL : i - p.nodes.size < c.nodesX.toList.length := by simpa using hiC
                rcases hNcAll (i - p.nodes.size) hiL with ⟨pfx, info, hpfxAll, hps, hInfoGet, hrec⟩
                have hidx : pN.size + (i - p.nodes.size) = i := by simp at hNpSz; omega
                rw [hidx, Array.getElem?_eq_getElem hi, Option.some.injEq] at hInfoGet
                have hrec' : validateNodeRec? c.poolX c.litsX allSorts allSyms pfx
                    c.nodesX[i - p.nodes.size] = some allNodes[i] := by
                  simpa [hInfoGet] using hrec
                rcases validateNodeRec?_sort hrec' with ⟨hsLt, hsortEq⟩
                have hsortDag : allNodes[i].sort = dagNodeSort p c i := by
                  rw [hsortEq]
                  unfold dagNodeSort dagNodeRec? dagNodeAt? dagSortOf
                  simp only [hip, hiC, ↓reduceDIte, Option.map_some, ← hSortsEq]
                have hnatEq : dagNatLitAt? p c i = allNodes[i].natLit? := by
                  rw [validateNodeRec?_natLit hrec']
                  unfold dagNatLitAt?
                  simp only [dagNodeAt?, hip, hiC, ↓reduceDIte, bind, Option.bind]
                  have hds : dagSortOf p c c.nodesX[i - p.nodes.size].sortId.toNat =
                      (allSorts[c.nodesX[i - p.nodes.size].sortId.toNat]?).getD .bool := by
                    unfold dagSortOf; rw [← hSortsEq]
                  rw [hds]
                  exact natLitOfRec_eq c.nodesX[i - p.nodes.size] c.litsX _
                exact ⟨c.nodesX[i - p.nodes.size], c.poolX, c.litsX, pfx,
                  by simp [dagNodeAt?, hip, hiC], hpfxAll, by omega, hsLt, hsortDag, hnatEq,
                  allSorts, allSyms, arrayPrefix_refl _, arrayPrefix_refl _, hrec'⟩
          · simp at hvp

/-! ### Typing Soundness for `evalTheoryOp?`, `evalDagPureOp?`, and `dagEvalNode` -/

private theorem evalBvConcatLoop_sumBvWidths? {R : Type} {U D : Nat → Type}
    (wAcc : Nat) (acc : BitVec wAcc) (rest : List (DynVal R U D)) {tw : Nat} {v : BitVec tw}
    (h : evalBvConcatLoop wAcc acc rest = some ⟨tw, v⟩) :
    sumBvWidths?.loop wAcc (rest.map Sigma.fst) = some tw := by
  induction rest generalizing wAcc acc with
  | nil =>
    simp only [evalBvConcatLoop, Option.some.injEq] at h
    have htw : wAcc = tw := congrArg Sigma.fst h
    subst htw
    rfl
  | cons dv ds ih =>
    rcases dv with ⟨σ, val⟩
    cases σ with
    | bv w =>
      simp only [evalBvConcatLoop] at h
      simpa [List.map_cons, sumBvWidths?.loop] using ih (wAcc + w) (Ops.Bv.bvconcat acc val) h
    | _ => simp [evalBvConcatLoop] at h

private theorem evalBvConcat?_sumBvWidths? {R : Type} {U D : Nat → Type}
    {vals : List (DynVal R U D)} {tw : Nat} {v : BitVec tw}
    (h : evalBvConcat? vals = some ⟨tw, v⟩) :
    sumBvWidths? (vals.map Sigma.fst) = some tw := by
  cases vals with
  | nil => simp [evalBvConcat?] at h
  | cons dv rest =>
    rcases dv with ⟨σ, val⟩
    cases σ with
    | bv w0 =>
      simp only [evalBvConcat?] at h
      simpa [List.map_cons, sumBvWidths?] using evalBvConcatLoop_sumBvWidths? w0 val rest h
    | _ => simp [evalBvConcat?] at h

private theorem option_bind_some_fst {α : Type} {R : Type} {U D : Nat → Type}
    {o : Option α} {σ : SmtSort} {f : α → Value R U D σ} {res : DynVal R U D}
    (h : (o.bind fun x => some (⟨σ, f x⟩ : DynVal R U D)) = some res) : res.1 = σ := by
  cases o with
  | none => cases h
  | some x => cases h; rfl

private theorem evalTheoryOp?_fst_eq {tm : TheoryModel} {pfx : Array ValidNodeInfo}
    {op : NodeOp} {children : List Nat} {declSort : SmtSort}
    {vals : List (DynVal tm.R tm.U tm.D)} {res : DynVal tm.R tm.U tm.D}
    (hSorts : vals.map Sigma.fst =
      children.map fun ch => if h : ch < pfx.size then pfx[ch].sort else .bool)
    (hTyp : checkOpTypingB pfx op children declSort = true)
    (hEv : evalTheoryOp? tm op declSort vals = some res) :
    res.1 = declSort := by
  have hS : ∀ {σ : SmtSort}, (declSort == σ) = true → σ = declSort :=
    fun h => (beq_iff_eq.mp h).symm
  cases op with
  | boolTrue | boolFalse =>
    simp only [evalTheoryOp?, Option.some.injEq] at hEv; subst hEv
    simp only [checkOpTypingB, Bool.and_eq_true] at hTyp; exact hS hTyp.2
  | not | implies =>
    simp only [evalTheoryOp?] at hEv
    simp only [checkOpTypingB, Bool.and_eq_true] at hTyp
    split at hEv <;> cases hEv; exact hS hTyp.2
  | and | or | xor =>
    simp only [evalTheoryOp?, bind] at hEv
    simp only [checkOpTypingB, Bool.and_eq_true] at hTyp
    rw [option_bind_some_fst hEv]; exact hS hTyp.2
  | eq =>
    simp only [evalTheoryOp?, checkOpTypingB, ← hSorts] at hEv hTyp
    cases vals with
    | nil => cases hEv
    | cons dv rest =>
      rcases dv with ⟨σ, v⟩
      simp only [List.map_cons, bind, Option.bind] at hEv hTyp
      cases hc : castDynList? σ (⟨σ, v⟩ :: rest) with
      | none => simp [hc] at hEv
      | some xs =>
        simp only [hc] at hEv
        have hres : res.1 = .bool := by
          cases xs with
          | nil => cases hEv; rfl
          | cons a r1 =>
            cases r1 with
            | nil => cases hEv; rfl
            | cons b r2 =>
              cases r2 with
              | nil => cases hEv; rfl
              | cons c r3 => cases hEv; rfl
        cases rest with
        | nil => simp at hTyp
        | cons dv2 r2 =>
          simp only [List.map_cons, Bool.and_eq_true] at hTyp
          rw [hres]; exact hS hTyp.2
  | distinct =>
    simp only [evalTheoryOp?, checkOpTypingB, ← hSorts] at hEv hTyp
    cases vals with
    | nil => cases hEv
    | cons dv rest =>
      rcases dv with ⟨σ, v⟩
      simp only [List.map_cons, bind] at hEv hTyp
      rw [option_bind_some_fst hEv]
      cases rest with
      | nil => simp at hTyp
      | cons dv2 r2 =>
        simp only [List.map_cons, Bool.and_eq_true] at hTyp
        exact hS hTyp.2
  | ite =>
    simp only [evalTheoryOp?, checkOpTypingB, ← hSorts] at hEv hTyp
    rcases vals with _ | ⟨dvC, _ | ⟨⟨σ, t⟩, _ | ⟨dvE, _ | _⟩⟩⟩ <;> try (simp at hEv)
    simp only [List.map_cons, List.map_nil, Option.bind] at hEv hTyp
    cases hc : castDynVal? .bool dvC with
    | none => simp [hc] at hEv
    | some _ =>
      cases he : castDynVal? σ dvE with
      | none => simp [hc, he] at hEv
      | some _ =>
        simp only [hc, he, Option.some.injEq] at hEv; subst hEv
        cases hdvC : dvC.1 <;> simp [hdvC] at hTyp
        exact hTyp.2.symm
  | intNegOp | intAbs | intPow2 | intLog2 | intDivByZero | modByZero
  | intSub | intDiv | intMod | intDivTotal | intModTotal
  | intIsPow2 | intLe | intLt | intGe | intGt
  | toReal | toInt | isInt
  | realNegOp | realAbs | realDivByZero | realSub | realDiv | realDivTotal
  | realLe | realLt | realGe | realGt =>
    simp only [evalTheoryOp?] at hEv
    simp only [checkOpTypingB, Bool.and_eq_true] at hTyp
    split at hEv <;> cases hEv; exact hS hTyp.2
  | intAdd | intMul | realAdd | realMul =>
    simp only [evalTheoryOp?, bind] at hEv
    simp only [checkOpTypingB, Bool.and_eq_true] at hTyp
    rw [option_bind_some_fst hEv]; exact hS hTyp.2
  | bvnot | bvneg | bvnego | ubvToInt | sbvToInt | bvSize =>
    simp only [evalTheoryOp?, checkOpTypingB, ← hSorts] at hEv hTyp
    rcases vals with _ | ⟨⟨σ, x⟩, _ | _⟩ <;> try (simp at hEv)
    cases σ <;> try (simp at hEv)
    cases hEv
    simp only [List.map_cons, List.map_nil] at hTyp; exact hS hTyp
  | bvand | bvor | bvxor | bvadd | bvmul =>
    simp only [evalTheoryOp?, checkOpTypingB, ← hSorts] at hEv hTyp
    rcases vals with _ | ⟨⟨σ, x⟩, rest⟩ <;> try (simp at hEv)
    cases σ <;> try (simp at hEv)
    simp only [List.map_cons] at hEv hTyp
    rw [option_bind_some_fst hEv]
    rcases rest with _ | ⟨_, _⟩
    · simp at hTyp
    · simp only [List.map_cons, Bool.and_eq_true] at hTyp; exact hS hTyp.2
  | bvnand | bvnor | bvxnor | bvsub | bvudiv | bvurem | bvsdiv | bvsrem | bvsmod
  | bvshl | bvlshr | bvashr | bvcomp
  | bvult | bvule | bvugt | bvuge | bvslt | bvsle | bvsgt | bvsge
  | bvuaddo | bvsaddo | bvumulo | bvsmulo | bvusubo | bvssubo | bvsdivo =>
    simp only [evalTheoryOp?, checkOpTypingB, ← hSorts] at hEv hTyp
    rcases vals with _ | ⟨⟨σ, x⟩, _ | ⟨dv2, _ | _⟩⟩ <;> try (simp at hEv)
    cases σ <;> try (simp at hEv)
    simp only [List.map_cons, List.map_nil] at hEv hTyp
    rw [option_bind_some_fst hEv]
    cases h2 : dv2.1 <;> simp [h2] at hTyp
    exact hTyp.2.symm
  | bvconcat =>
    simp only [evalTheoryOp?, checkOpTypingB, ← hSorts, bind, Option.bind] at hEv hTyp
    cases hbc : evalBvConcat? vals with
    | none => simp [hbc] at hEv
    | some pBv =>
      rcases pBv with ⟨tw, v⟩
      simp only [hbc, Option.some.injEq] at hEv; subst hEv
      have hsum := evalBvConcat?_sumBvWidths? hbc
      by_cases hlen : children.length < 2
      · simp [hlen] at hTyp
      · simp only [hlen, ↓reduceIte, hsum, Bool.and_eq_true] at hTyp
        exact hS hTyp.2
  | arraySelect =>
    simp only [evalTheoryOp?, checkOpTypingB, ← hSorts] at hEv hTyp
    rcases vals with _ | ⟨⟨σ, arr⟩, _ | ⟨dvI, _ | _⟩⟩ <;> try (simp at hEv)
    cases σ <;> try (simp at hEv)
    simp only [List.map_cons, List.map_nil] at hEv hTyp
    rw [option_bind_some_fst hEv]
    simp only [Bool.and_eq_true] at hTyp; exact hS hTyp.2
  | arrayStore =>
    simp only [evalTheoryOp?, checkOpTypingB, ← hSorts] at hEv hTyp
    rcases vals with _ | ⟨⟨σ, arr⟩, _ | ⟨dvI, _ | ⟨dvE, _ | _⟩⟩⟩ <;> try (simp at hEv)
    cases σ with
    | array idx elem =>
      simp only [List.map_cons, List.map_nil, Option.bind] at hEv hTyp
      cases hci : castDynVal? idx dvI with
      | none => simp [hci] at hEv
      | some _ =>
        simp only [hci] at hEv
        rw [option_bind_some_fst hEv]
        simp only [Bool.and_eq_true] at hTyp; exact hS hTyp.2
    | _ => simp at hEv
  | arrayConst =>
    simp only [evalTheoryOp?] at hEv
    cases declSort <;> try (simp at hEv)
    rcases vals with _ | ⟨dvE, _ | _⟩ <;> try (simp at hEv)
    exact option_bind_some_fst hEv
  | purify =>
    simp only [evalTheoryOp?, checkOpTypingB, ← hSorts] at hEv hTyp
    rcases vals with _ | ⟨⟨σ, x⟩, _ | _⟩ <;> try (simp at hEv)
    cases hEv
    simp only [List.map_cons, List.map_nil] at hTyp; exact hS hTyp
  | arrayDeqDiff =>
    simp only [evalTheoryOp?, checkOpTypingB, ← hSorts] at hEv hTyp
    rcases vals with _ | ⟨⟨σ, a⟩, _ | ⟨dvB, _ | _⟩⟩ <;> try (simp at hEv)
    cases σ <;> try (simp at hEv)
    simp only [List.map_cons, List.map_nil] at hEv hTyp
    rw [option_bind_some_fst hEv]
    cases h2 : dvB.1 <;> simp [h2] at hTyp
    exact hTyp.2.symm
  | seqEmpty =>
    simp only [evalTheoryOp?] at hEv
    cases declSort <;> simp at hEv; subst hEv; rfl
  | seqUnit =>
    simp only [evalTheoryOp?, checkOpTypingB, ← hSorts] at hEv hTyp
    rcases vals with _ | ⟨⟨elem, x⟩, _ | _⟩ <;> try (simp at hEv)
    cases hEv
    simp only [List.map_cons, List.map_nil] at hTyp; exact hS hTyp
  | seqConcat =>
    simp only [evalTheoryOp?, checkOpTypingB, ← hSorts] at hEv hTyp
    rcases vals with _ | ⟨⟨σ, xs⟩, rest⟩ <;> try (simp at hEv)
    cases σ <;> try (simp at hEv)
    simp only [List.map_cons] at hEv hTyp
    rw [option_bind_some_fst hEv]
    rcases rest with _ | ⟨_, _⟩
    · simp at hTyp
    · simp only [List.map_cons, Bool.and_eq_true] at hTyp; exact hS hTyp.2
  | seqLen =>
    simp only [evalTheoryOp?, checkOpTypingB, ← hSorts] at hEv hTyp
    rcases vals with _ | ⟨⟨σ, xs⟩, _ | _⟩ <;> try (simp at hEv)
    cases σ <;> try (simp at hEv)
    cases hEv
    simp only [List.map_cons, List.map_nil] at hTyp; exact hS hTyp
  | _ => simp [evalTheoryOp?] at hEv

private theorem evalDagPureOp?_fst_eq {p : Prob} {c : Cert} {allSorts allSyms allNodes}
    (hdag : DagTablesWf p c allSorts allSyms allNodes)
    {pfx : Array ValidNodeInfo} (hpfx : ArrayPrefix pfx allNodes)
    {M : Model (dagSig p c)} {op : NodeOp} {children : List Nat} {declSort : SmtSort}
    {vals : List (DynVal M.R M.U M.D)} {res : DynVal M.R M.U M.D}
    (hChLt : ∀ ch ∈ children, ch < pfx.size)
    (hSorts : vals.map Sigma.fst =
      children.map fun ch => if h : ch < pfx.size then pfx[ch].sort else .bool)
    (hTyp : checkOpTypingB pfx op children declSort = true)
    (hEv : evalDagPureOp? p c M op declSort children vals = some res) :
    res.1 = declSort := by
  have hNat : ∀ ch ∈ children, dagNatLitAt? p c ch =
      (if h : ch < pfx.size then pfx[ch].natLit? else none) := by
    intro ch hmem
    have hltP : ch < pfx.size := hChLt ch hmem
    have hltA : ch < allNodes.size := Nat.lt_of_lt_of_le hltP hpfx.1
    rcases (dagTablesWf_node_rec hdag).2.2.2.2.2 ch hltA with
      ⟨_, _, _, _, _, _, _, _, _, hnat, _⟩
    have hpEq : pfx[ch] = allNodes[ch] := by
      have h1 := hpfx.2 ch hltP
      rw [Array.getElem?_eq_getElem hltA] at h1
      exact (Option.some.inj h1).symm
    simp [hltP, hnat, hpEq]
  unfold evalDagPureOp? at hEv
  cases op with
  | bvextract =>
    dsimp only at hEv
    rcases children with _ | ⟨cHi, _ | ⟨cLo, _ | ⟨cX, _ | _⟩⟩⟩ <;> try cases hEv
    rcases vals with _ | ⟨vHi, _ | ⟨vLo, _ | ⟨⟨σ, x⟩, rest⟩⟩⟩ <;> try cases hEv
    cases σ <;> cases rest <;> try cases hEv
    dsimp only [bind, Option.bind] at hEv
    cases hHi : dagNatLitAt? p c cHi with
    | none => simp [hHi] at hEv
    | some hi =>
      cases hLo : dagNatLitAt? p c cLo with
      | none => simp [hHi, hLo] at hEv
      | some lo =>
        simp only [hHi, hLo, Option.some.injEq] at hEv; subst hEv
        have hHiP := hNat cHi (by simp); rw [hHi] at hHiP
        have hLoP := hNat cLo (by simp); rw [hLo] at hLoP
        simp only [checkOpTypingB, ← hSorts, List.map_cons, List.map_nil] at hTyp
        cases h1 : vHi.1 <;> simp [h1] at hTyp
        cases h2 : vLo.1 <;> simp [h2] at hTyp
        rw [← hHiP, ← hLoP] at hTyp
        dsimp only at hTyp
        simp only [Bool.and_eq_true, beq_iff_eq] at hTyp
        exact hTyp.2.symm
  | bvZeroExtend | bvSignExtend | bvRepeat | bvRotateLeft | bvRotateRight | intToBv =>
    dsimp only at hEv
    rcases children with _ | ⟨cK, _ | ⟨cX, _ | _⟩⟩ <;> try cases hEv
    rcases vals with _ | ⟨vK, _ | ⟨⟨σ, x⟩, rest⟩⟩ <;> try cases hEv
    cases σ <;> cases rest <;> try cases hEv
    dsimp only [bind, Option.bind] at hEv
    cases hK : dagNatLitAt? p c cK with
    | none => simp [hK] at hEv
    | some k =>
      simp only [hK, Option.some.injEq] at hEv; subst hEv
      have hKP := hNat cK (by simp); rw [hK] at hKP
      simp only [checkOpTypingB, ← hSorts, List.map_cons, List.map_nil] at hTyp
      cases h1 : vK.1 <;> simp [h1] at hTyp
      rw [← hKP] at hTyp
      try dsimp only at hTyp
      first
        | (simp only [Bool.and_eq_true, beq_iff_eq] at hTyp; exact hTyp.2.symm)
        | exact hTyp.2.symm
  | _ => exact evalTheoryOp?_fst_eq hSorts hTyp hEv

private theorem getD_fst_eq {R : Type} {U D : Nat → Type} {σ : SmtSort}
    {opt : Option (DynVal R U D)} {dflt : Value R U D σ}
    (h : ∀ v, opt = some v → v.1 = σ) : (opt.getD ⟨σ, dflt⟩).1 = σ := by
  cases opt with
  | none => rfl
  | some v => exact h v rfl

/-- Every node `i < allNodes.size` in a well-formed `(PROB, CERT)` DAG evaluates to a `DynVal`
whose runtime sort tag equals its static validated sort `allNodes[i].sort`. -/
theorem dagEvalNode_sort {p : Prob} {c : Cert} {allSorts allSyms allNodes}
    (hdag : DagTablesWf p c allSorts allSyms allNodes)
    (M : Model (dagSig p c)) (i : Nat) (hi : i < allNodes.size)
    (env : VarEnv M.R M.U M.D) :
    (dagEvalNode p c M i env).1 = allNodes[i].sort := by
  induction i using Nat.strongRecOn generalizing env with
  | ind i ih =>
    rcases dagTablesWf_node_rec hdag with
      ⟨hSortsEq, _, hSymsSz, _, hSymAll, hNodeAll⟩
    rcases hNodeAll i hi with
      ⟨r, lpool, llits, pfx, hAt, hpfxAll, hps, _, hsortDag, _, sorts', syms', hSp, hYp, hRec⟩
    rw [dagEvalNode_eq p c M i env]
    unfold evalDagNodeStep
    dsimp only
    rw [← hsortDag]
    apply getD_fst_eq
    intro v hv
    unfold evalDagNodeOpt at hv
    simp only [hAt, bind, Option.bind] at hv
    have hRecOrig := hRec
    have hRecSort := validateNodeRec?_sort hRec
    unfold validateNodeRec? at hRec
    simp only [hRecSort.1, ↓reduceDIte, bind, Option.bind] at hRec
    cases hop : NodeOp.ofUInt16? r.op with
    | none => simp [hop] at hRec
    | some op =>
      simp only [hop] at hv hRec
      have hDeclEq : sorts'[r.sortId.toNat] = allNodes[i].sort := by
        have h1 := hRecSort.2
        rw [Array.getElem?_eq_getElem hRecSort.1, Option.getD_some] at h1
        exact h1.symm
      have hDeclDag : dagNodeSort p c i = allNodes[i].sort := hsortDag.symm
      cases har : r.ar with
      | symRef =>
        simp only [har] at hv hRec
        split at hRec
        · cases hRec
        · split at hRec
          · rename_i hSym'
            split at hRec
            · rename_i hFs
              simp only [Bool.and_eq_true, beq_iff_eq] at hFs
              have hSymAllLt : r.a0.toNat < allSyms.size := Nat.lt_of_lt_of_le hSym' hYp.1
              have hSymEq : allSyms[r.a0.toNat] = syms'[r.a0.toNat] := by
                have h1 := hYp.2 r.a0.toNat hSym'
                rw [Array.getElem?_eq_getElem hSymAllLt] at h1
                exact Option.some.inj h1
              rcases hSymAll r.a0.toNat hSymAllLt with ⟨_, _, _, _, hSigOpt⟩
              by_cases hbad : op != .symRef || r.a1 != 0
              · simp [hbad] at hv
              · simp only [hbad, Bool.false_eq_true, ↓reduceIte] at hv
                have hSymTot : r.a0.toNat < dagTotalSyms p c := by omega
                simp only [hSymTot, ↓reduceDIte] at hv
                cases hSa : dagSymAt? p c r.a0.toNat with
                | none => simp [hSa] at hv
                | some sp =>
                  simp only [hSa] at hv
                  split at hv
                  · cases hv
                  · split at hv
                    · cases hv; exact hDeclDag
                    · split at hv
                      · rw [option_bind_some_fst hv]
                        have hFin : r.a0.toNat < (dagSig p c).funs.length := by
                          simp [dagSig, dagTotalSyms] at hSymTot ⊢; exact hSymTot
                        rw [List.getElem?_eq_getElem hFin, Option.some.injEq] at hSigOpt
                        change ((dagSig p c).funs[r.a0.toNat]).ret = allNodes[i].sort
                        rw [hSigOpt, hSymEq, hFs.2, hDeclEq]
                      · cases hv
            · cases hRec
          · cases hRec
      | symApp =>
        simp only [har] at hv hRec
        split at hRec
        · cases hRec
        · split at hRec
          · rename_i hOff
            split at hRec
            · rename_i hSym'
              split at hRec
              · cases hRec
              · rename_i hFs
                have hFs' := Bool.eq_false_iff.mpr hFs
                simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hFs'
                have hSymAllLt : lpool[r.a0.toNat].toNat < allSyms.size :=
                  Nat.lt_of_lt_of_le hSym' hYp.1
                have hSymEq :
                    allSyms[lpool[r.a0.toNat].toNat] = syms'[lpool[r.a0.toNat].toNat] := by
                  have h1 := hYp.2 _ hSym'
                  rw [Array.getElem?_eq_getElem hSymAllLt] at h1
                  exact Option.some.inj h1
                rcases hSymAll _ hSymAllLt with ⟨_, _, _, _, hSigOpt⟩
                by_cases hbad : op != .symApp || r.a1.toNat < 2 ||
                    r.a0.toNat + r.a1.toNat > lpool.size
                · simp [hbad] at hv
                · simp only [hbad, Bool.false_eq_true, ↓reduceIte, hOff, ↓reduceDIte] at hv
                  have hSymTot : lpool[r.a0.toNat].toNat < dagTotalSyms p c := by omega
                  simp only [hSymTot, ↓reduceDIte] at hv
                  cases hba : extractBoundedPoolChildren? lpool i (r.a0.toNat + 1)
                      (r.a1.toNat - 1) with
                  | none => simp [hba] at hv
                  | some bArgs =>
                    simp only [hba] at hv
                    rw [option_bind_some_fst hv]
                    have hFin : lpool[r.a0.toNat].toNat < (dagSig p c).funs.length := by
                      simp [dagSig, dagTotalSyms] at hSymTot ⊢; exact hSymTot
                    rw [List.getElem?_eq_getElem hFin, Option.some.injEq] at hSigOpt
                    change ((dagSig p c).funs[lpool[r.a0.toNat].toNat]).ret = allNodes[i].sort
                    rw [hSigOpt, hSymEq, hFs'.2, hDeclEq]
            · cases hRec
          · cases hRec
      | literal =>
        simp only [har] at hv hRec
        split at hRec
        · cases hRec
        · cases hex : extractLitLimbs? llits r.a0.toNat r.a1.toNat with
          | none => simp [hex] at hv
          | some limbs =>
            simp only [hex] at hv hRec
            cases op <;> simp only [] at hv hRec <;> try cases hv
            · split at hRec
              · rename_i hc
                simp only [Bool.and_eq_true, beq_iff_eq] at hc
                rw [← hDeclEq, hc.1]
              · cases hRec
            · split at hRec
              · rename_i hc
                simp only [Bool.and_eq_true, beq_iff_eq] at hc
                rw [← hDeclEq, hc.1.1]
              · cases hRec
            · split at hv
              · rename_i w hds; cases hv; rw [← hDeclDag, hds]
              · cases hv
            · split at hRec
              · rename_i hc
                cases hs : limbsToSmtString? limbs with
                | none => simp [hs] at hv
                | some cs =>
                  simp only [hs, Option.some.injEq] at hv; subst hv
                  simp only [Bool.and_eq_true, beq_iff_eq] at hc
                  rw [← hDeclEq, hc.1]
              · cases hRec
            · split at hRec
              · rename_i hc
                cases hq : limbsToRat? limbs with
                | none => simp [hq] at hv
                | some q =>
                  simp only [hq, Option.some.injEq] at hv; subst hv
                  simp only [Bool.and_eq_true, beq_iff_eq] at hc
                  rw [← hDeclEq, hc.1]
              · cases hRec
      | inline0 =>
        simp only [har] at hv hRec
        split at hRec
        · cases hRec
        · split at hRec
          · rename_i hTyp
            rw [hDeclEq] at hTyp
            rw [hDeclDag] at hv
            exact evalDagPureOp?_fst_eq hdag hpfxAll (fun _ h => by cases h) rfl hTyp hv
          · cases hRec
      | inline1 =>
        simp only [har] at hv hRec
        split at hRec
        · cases hRec
        · split at hRec
          · rename_i hbad hTyp
            by_cases hc0 : r.a0.toNat < i
            · simp only [hc0, ↓reduceDIte] at hv
              have hc0P : r.a0.toNat < pfx.size := by omega
              have hS0 : (dagEvalNode p c M r.a0.toNat env).1 = pfx[r.a0.toNat].sort := by
                have hih := ih r.a0.toNat hc0 (Nat.lt_trans hc0 hi) env
                have h1 := hpfxAll.2 r.a0.toNat hc0P
                rw [Array.getElem?_eq_getElem (Nat.lt_trans hc0 hi)] at h1
                rw [hih, Option.some.inj h1]
              rw [hDeclEq] at hTyp
              rw [hDeclDag] at hv
              exact evalDagPureOp?_fst_eq hdag hpfxAll
                (by intro ch hm; simp at hm; subst hm; exact hc0P)
                (by simp [hc0P, hS0]) hTyp hv
            · simp [hc0] at hv
          · cases hRec
      | inline2 =>
        simp only [har] at hv hRec
        split at hRec
        · cases hRec
        · split at hRec
          · rename_i hbad hTyp
            by_cases hc0 : r.a0.toNat < i
            · by_cases hc1 : r.a1.toNat < i
              · simp only [hc0, hc1, ↓reduceDIte] at hv
                have hc0P : r.a0.toNat < pfx.size := by omega
                have hc1P : r.a1.toNat < pfx.size := by omega
                have hS0 : (dagEvalNode p c M r.a0.toNat env).1 = pfx[r.a0.toNat].sort := by
                  have hih := ih r.a0.toNat hc0 (Nat.lt_trans hc0 hi) env
                  have h1 := hpfxAll.2 r.a0.toNat hc0P
                  rw [Array.getElem?_eq_getElem (Nat.lt_trans hc0 hi)] at h1
                  rw [hih, Option.some.inj h1]
                have hS1 : (dagEvalNode p c M r.a1.toNat env).1 = pfx[r.a1.toNat].sort := by
                  have hih := ih r.a1.toNat hc1 (Nat.lt_trans hc1 hi) env
                  have h1 := hpfxAll.2 r.a1.toNat hc1P
                  rw [Array.getElem?_eq_getElem (Nat.lt_trans hc1 hi)] at h1
                  rw [hih, Option.some.inj h1]
                rw [hDeclEq] at hTyp
                rw [hDeclDag] at hv
                exact evalDagPureOp?_fst_eq hdag hpfxAll
                  (by intro ch hm; simp at hm; rcases hm with rfl | rfl <;> assumption)
                  (by simp [hc0P, hc1P, hS0, hS1]) hTyp hv
              · simp [hc0, hc1] at hv
            · simp [hc0] at hv
          · cases hRec
      | pooled =>
        rcases validateNodeRec?_pooled hRecSort.1 hop har hRecOrig with
          ⟨cs, hcsPool, hTyp, _⟩
        simp only [har] at hv
        cases hb : extractBoundedPoolChildren? lpool i r.a0.toNat r.a1.toNat with
        | none => simp [hb] at hv
        | some bChildren =>
          simp only [hb] at hv
          have hPool := extractBounded_imp_pool hb
          rw [hps] at hcsPool
          rw [hPool, Option.some.injEq] at hcsPool
          subst hcsPool
          rw [hDeclEq] at hTyp
          rw [hDeclDag] at hv
          by_cases hfa : op == .forallOp
          · simp only [hfa, ↓reduceIte] at hv
            have hopFa : op = .forallOp := by cases op <;> first | rfl | cases hfa
            subst hopFa
            cases hsp : splitBoundedInitLast? bChildren with
            | none => simp [hsp] at hv
            | some sp =>
              rcases sp with ⟨bVars, bBody⟩
              simp only [hsp] at hv
              cases hrv : dagResolveBinderVars? p c (bVars.map Subtype.val) with
              | none => rw [hrv] at hv; cases hv
              | some vars =>
                rw [hrv] at hv; cases hv
                simp only [checkOpTypingB] at hTyp
                split at hTyp
                · cases hTyp
                · split at hTyp
                  · simp only [Bool.and_eq_true, beq_iff_eq] at hTyp; exact hTyp.2.symm
                  · cases hTyp
          · simp only [hfa, Bool.false_eq_true, ↓reduceIte] at hv
            by_cases hex : op == .existsOp
            · simp only [hex, ↓reduceIte] at hv
              have hopEx : op = .existsOp := by cases op <;> first | rfl | cases hex
              subst hopEx
              cases hsp : splitBoundedInitLast? bChildren with
              | none => simp [hsp] at hv
              | some sp =>
                rcases sp with ⟨bVars, bBody⟩
                simp only [hsp] at hv
                cases hrv : dagResolveBinderVars? p c (bVars.map Subtype.val) with
                | none => rw [hrv] at hv; cases hv
                | some vars =>
                  rw [hrv] at hv; cases hv
                  simp only [checkOpTypingB] at hTyp
                  split at hTyp
                  · cases hTyp
                  · split at hTyp
                    · simp only [Bool.and_eq_true, beq_iff_eq] at hTyp; exact hTyp.2.symm
                    · cases hTyp
            · simp only [hex, Bool.false_eq_true, ↓reduceIte] at hv
              have hChLt : ∀ ch ∈ bChildren.map Subtype.val, ch < pfx.size := by
                intro ch hmem
                rcases List.mem_map.mp hmem with ⟨⟨ch', hc'⟩, _, rfl⟩
                rw [hps]; exact hc'
              have hSorts :
                  (bChildren.map fun ⟨ch, _⟩ => dagEvalNode p c M ch env).map Sigma.fst =
                  (bChildren.map Subtype.val).map fun ch =>
                    if h : ch < pfx.size then pfx[ch].sort else .bool := by
                rw [List.map_map, List.map_map]
                apply List.map_congr_left
                rintro ⟨ch, hc⟩ _
                have hcP : ch < pfx.size := hps ▸ hc
                have hih := ih ch hc (Nat.lt_trans hc hi) env
                have h1 := hpfxAll.2 ch hcP
                rw [Array.getElem?_eq_getElem (Nat.lt_trans hc hi)] at h1
                simp [Function.comp, hcP, hih, Option.some.inj h1]
              exact evalDagPureOp?_fst_eq hdag hpfxAll hChLt hSorts hTyp hv

/-! ### `PROB` Prefix Evaluation Agreement (`dagEvalNode_prob_eq`) -/

private theorem symApply_option_eq {R : Type} {U D : Nat → Type}
    {f₁ f₂ : FunSig} (hf : f₁ = f₂)
    (fn₁ : FunVal R U D f₁.args f₁.ret) (fn₂ : FunVal R U D f₂.args f₂.ret)
    (hfn : hf ▸ fn₁ = fn₂) (vals : List (DynVal R U D)) :
    (do let a ← castDynArgs? f₁.args vals;
        some (⟨f₁.ret, FunVal.apply fn₁ a⟩ : DynVal R U D)) =
    (do let a ← castDynArgs? f₂.args vals;
        some (⟨f₂.ret, FunVal.apply fn₂ a⟩ : DynVal R U D)) := by
  subst hf; subst hfn; rfl

private theorem probWf_node_bounds {p : Prob} (hwf : p.Wf) {i : Nat} (hi : i < p.nodes.size) :
    p.nodes[i].sortId.toNat < p.sorts.size ∧
    (p.nodes[i].ar = .symRef → p.nodes[i].a0.toNat < p.syms.size) ∧
    (p.nodes[i].ar = .symApp →
      p.nodes[i].a0.toNat < p.pool.size ∧
      p.pool[p.nodes[i].a0.toNat]!.toNat < p.syms.size) := by
  unfold Prob.Wf Prob.checkWf validateProbTables? at hwf
  by_cases hbad : !p.wellFramedB || p.header.nDt != 0
  · simp [hbad] at hwf
  · simp only [hbad, Bool.false_eq_true, ↓reduceIte, bind, Option.bind] at hwf
    cases hs : resolveSortTable? p.sorts.toList #[] with
    | none => simp [hs] at hwf
    | some pS =>
      simp only [hs] at hwf
      cases hy : resolveSymTable? p.pool pS p.syms.toList #[] with
      | none => simp [hy] at hwf
      | some pY =>
        simp only [hy] at hwf
        cases hn : validateNodeTable? p.pool p.lits pS pY p.nodes.toList #[] with
        | none => simp [hn] at hwf
        | some pN =>
          rcases resolveSortTable?_eq_total hs with ⟨_, hSpSz, _⟩
          rcases resolveSymTable?_spec hy with ⟨hYpSz, _, _⟩
          rcases validateNodeTable?_spec hn with ⟨_, _, hNpAll⟩
          have hiL : i < p.nodes.toList.length := by simpa using hi
          rcases hNpAll i hiL with ⟨pfx, _, _, _, _, hrec⟩
          have hEq : p.nodes.toList[i] = p.nodes[i] := rfl
          rw [hEq] at hrec
          have hSrt := (validateNodeRec?_sort hrec).1
          simp only [Array.size_empty, Nat.zero_add, Array.length_toList] at hSpSz hYpSz
          refine ⟨by omega, ?_, ?_⟩
          · intro har
            unfold validateNodeRec? at hrec
            simp only [hSrt, ↓reduceDIte, bind, Option.bind] at hrec
            cases hop : NodeOp.ofUInt16? p.nodes[i].op with
            | none => simp [hop] at hrec
            | some op =>
              simp only [hop, har] at hrec
              split at hrec
              · cases hrec
              · split at hrec
                · rename_i hlt; omega
                · cases hrec
          · intro har
            unfold validateNodeRec? at hrec
            simp only [hSrt, ↓reduceDIte, bind, Option.bind] at hrec
            cases hop : NodeOp.ofUInt16? p.nodes[i].op with
            | none => simp [hop] at hrec
            | some op =>
              simp only [hop, har] at hrec
              split at hrec
              · cases hrec
              · split at hrec
                · rename_i hOff
                  split at hrec
                  · rename_i hSym
                    refine ⟨hOff, ?_⟩
                    have hget : p.pool[p.nodes[i].a0.toNat]! = p.pool[p.nodes[i].a0.toNat] := by
                      simp [getElem!_pos, hOff]
                    rw [hget]; omega
                  · cases hrec
                · cases hrec

private theorem dagNatLitAt?_prob_eq {p : Prob} {c : Cert} (hwf : p.Wf)
    {tid : Nat} (htid : tid < p.nodes.size) :
    dagNatLitAt? p c tid = p.natLitAt? tid := by
  have hSrt := (probWf_node_bounds hwf htid).1
  unfold dagNatLitAt? Prob.natLitAt?
  simp only [dagNodeAt?, htid, ↓reduceDIte, Array.getElem?_eq_getElem htid, bind, Option.bind,
    dagSortOf_prob_eq hSrt]

private theorem dagVarBinderAt?_prob_eq {p : Prob} {c : Cert} (hwf : p.Wf)
    {tid : Nat} (htid : tid < p.nodes.size) :
    dagVarBinderAt? p c tid = p.varBinderAt? tid := by
  rcases probWf_node_bounds hwf htid with ⟨hSrt, hSymRef, _⟩
  unfold dagVarBinderAt? Prob.varBinderAt?
  simp only [dagNodeRec?, dagNodeAt?, htid, ↓reduceDIte, Option.map_some,
    Array.getElem?_eq_getElem htid, bind, Option.bind]
  by_cases h1 : p.nodes[tid].ar != .symRef || p.nodes[tid].op != NodeOp.symRef.toUInt16 ||
      p.nodes[tid].a1 != 0
  · simp [h1]
  · simp only [h1, Bool.false_eq_true, ↓reduceIte]
    have har : p.nodes[tid].ar = .symRef := by
      have h1' := Bool.eq_false_iff.mpr h1
      simp only [Bool.or_eq_false_iff, bne, Bool.not_eq_false', arityCode_beq_iff] at h1'
      exact h1'.1.1
    have hSymLt : p.nodes[tid].a0.toNat < p.syms.size := hSymRef har
    simp [dagSymAt?, hSymLt, dagSortOf_prob_eq hSrt]

private theorem dagResolveBinderVars?_prob_eq {p : Prob} {c : Cert} (hwf : p.Wf)
    {vs : List Nat} (hvs : ∀ v ∈ vs, v < p.nodes.size) :
    dagResolveBinderVars? p c vs = p.resolveBinderVars? vs := by
  induction vs with
  | nil => rfl
  | cons v rest ih =>
    simp only [dagResolveBinderVars?, Prob.resolveBinderVars?, bind, Option.bind]
    rw [dagVarBinderAt?_prob_eq hwf (hvs v (List.mem_cons_self ..)),
        ih (fun x hx => hvs x (List.mem_cons_of_mem _ hx))]

private theorem evalDagPureOp?_prob_eq {p : Prob} {c : Cert} (hwf : p.Wf)
    (hPfx : (dagSig p c).funs.take p.sig.funs.length = p.sig.funs)
    (M : Model p.sig) (op : NodeOp) (declSort : SmtSort)
    (children : List Nat) (hCh : ∀ ch ∈ children, ch < p.nodes.size)
    (vals : List (DynVal M.R M.U M.D)) :
    evalDagPureOp? p c (liftModel hPfx M) op declSort children vals =
      evalPureOp? p M op declSort children vals := by
  unfold evalDagPureOp? evalPureOp?
  cases op with
  | bvextract =>
    dsimp only
    rcases children with _ | ⟨cHi, _ | ⟨cLo, _ | ⟨cX, _ | _⟩⟩⟩ <;> try rfl
    rcases vals with _ | ⟨vHi, _ | ⟨vLo, _ | ⟨⟨σ, x⟩, rest⟩⟩⟩ <;> try rfl
    cases σ <;> cases rest <;> try rfl
    dsimp only
    rw [dagNatLitAt?_prob_eq hwf (hCh cHi (by simp)),
      dagNatLitAt?_prob_eq hwf (hCh cLo (by simp))]
  | bvZeroExtend | bvSignExtend | bvRepeat | bvRotateLeft | bvRotateRight | intToBv =>
    dsimp only
    rcases children with _ | ⟨cK, _ | ⟨cX, _ | _⟩⟩ <;> try rfl
    rcases vals with _ | ⟨vK, _ | ⟨⟨σ, x⟩, rest⟩⟩ <;> try rfl
    cases σ <;> cases rest <;> try rfl
    dsimp only
    rw [dagNatLitAt?_prob_eq hwf (hCh cK (by simp))]
  | _ => rfl

/-- On every `PROB` node `i < p.nodes.size`, evaluating in the combined `(p, c)` DAG under
`liftModel hPfx M` agrees identically with `p.evalNode M i env`. -/
theorem dagEvalNode_prob_eq {p : Prob} {c : Cert} (hwf : p.Wf)
    (hPfx : (dagSig p c).funs.take p.sig.funs.length = p.sig.funs)
    (M : Model p.sig) (i : Nat) (hi : i < p.nodes.size) (env : VarEnv M.R M.U M.D) :
    dagEvalNode p c (liftModel hPfx M) i env = p.evalNode M i env := by
  induction i using Nat.strongRecOn generalizing env with
  | ind i ih =>
    rcases probWf_node_bounds hwf hi with ⟨hSrt, hSymRef, hSymApp⟩
    have hNs : dagNodeSort p c i = p.nodeSort i := by
      unfold dagNodeSort dagNodeRec? dagNodeAt? Prob.nodeSort
      simp [hi, dagSortOf_prob_eq hSrt]
    rw [dagEvalNode_eq p c (liftModel hPfx M) i env, Prob.evalNode_eq p M i env]
    unfold evalDagNodeStep evalDagNodeOpt evalNodeStep
    dsimp only
    rw [hNs]
    congr 1
    simp only [dagNodeAt?, hi, ↓reduceDIte, Array.getElem?_eq_getElem hi, bind, Option.bind]
    cases hop : NodeOp.ofUInt16? p.nodes[i].op with
    | none => rfl
    | some op =>
      dsimp only
      cases har : p.nodes[i].ar with
      | symRef =>
        by_cases h1 : op != .symRef || p.nodes[i].a1 != 0
        · simp [h1]
        · simp only [h1, Bool.false_eq_true, ↓reduceIte]
          have hSymLt : p.nodes[i].a0.toNat < p.syms.size := hSymRef har
          have hSymTot : p.nodes[i].a0.toNat < dagTotalSyms p c := by
            unfold dagTotalSyms; omega
          simp only [hSymLt, hSymTot, ↓reduceDIte, dagSymAt?]
          by_cases har0 : p.syms[p.nodes[i].a0.toNat].arity != 0
          · simp [har0]
          · simp only [har0, Bool.false_eq_true, ↓reduceIte]
            by_cases hvk : p.syms[p.nodes[i].a0.toNat].kind == .varSym
            · simp only [hvk, ↓reduceIte]; rfl
            · simp only [hvk, Bool.false_eq_true, ↓reduceIte]
              by_cases hfk : p.syms[p.nodes[i].a0.toNat].kind == .funSym
              · simp only [hfk, ↓reduceIte]
                have hLenP : p.nodes[i].a0.toNat < p.sig.funs.length := by
                  simp [Prob.sig, hSymLt]
                have hLenD : p.nodes[i].a0.toNat < (dagSig p c).funs.length := by
                  simp [dagSig, dagTotalSyms] at hSymTot ⊢; exact hSymTot
                have hfEq : p.sig.funs.get ⟨p.nodes[i].a0.toNat, hLenP⟩ =
                    (dagSig p c).funs.get ⟨p.nodes[i].a0.toNat, hLenD⟩ :=
                  (funs_get_eq_of_take hPfx hLenP).symm
                have hfnEq : hfEq ▸ M.sym ⟨p.nodes[i].a0.toNat, hLenP⟩ =
                    (liftModel hPfx M).sym ⟨p.nodes[i].a0.toNat, hLenD⟩ := by
                  simp [liftModel, hLenP]
                exact (symApply_option_eq hfEq _ _ hfnEq []).symm
              · simp [hfk]
      | symApp =>
        by_cases h1 : op != .symApp || p.nodes[i].a1.toNat < 2 ||
            p.nodes[i].a0.toNat + p.nodes[i].a1.toNat > p.pool.size
        · simp [h1]
        · simp only [h1, Bool.false_eq_true, ↓reduceIte]
          rcases hSymApp har with ⟨hOff, hSymLt'⟩
          have hSymLt : p.pool[p.nodes[i].a0.toNat].toNat < p.syms.size := by
            simpa [getElem!_pos, hOff] using hSymLt'
          have hSymTot : p.pool[p.nodes[i].a0.toNat].toNat < dagTotalSyms p c := by
            unfold dagTotalSyms; omega
          simp only [hOff, hSymLt, hSymTot, ↓reduceDIte]
          cases hb : extractBoundedPoolChildren? p.pool i (p.nodes[i].a0.toNat + 1)
              (p.nodes[i].a1.toNat - 1) with
          | none => rfl
          | some bArgs =>
            dsimp only
            have hVals : (bArgs.map fun ⟨ch, _⟩ => dagEvalNode p c (liftModel hPfx M) ch env) =
                (bArgs.map fun ⟨ch, _⟩ => p.evalNode M ch env) := by
              apply List.map_congr_left
              rintro ⟨ch, hc⟩ _
              exact ih ch hc (Nat.lt_trans hc hi) env
            rw [hVals]
            have hLenP : p.pool[p.nodes[i].a0.toNat].toNat < p.sig.funs.length := by
              simp [Prob.sig, hSymLt]
            have hLenD : p.pool[p.nodes[i].a0.toNat].toNat < (dagSig p c).funs.length := by
              simp [dagSig, dagTotalSyms] at hSymTot ⊢; exact hSymTot
            have hfEq : p.sig.funs.get ⟨p.pool[p.nodes[i].a0.toNat].toNat, hLenP⟩ =
                (dagSig p c).funs.get ⟨p.pool[p.nodes[i].a0.toNat].toNat, hLenD⟩ :=
              (funs_get_eq_of_take hPfx hLenP).symm
            have hfnEq : hfEq ▸ M.sym ⟨p.pool[p.nodes[i].a0.toNat].toNat, hLenP⟩ =
                (liftModel hPfx M).sym ⟨p.pool[p.nodes[i].a0.toNat].toNat, hLenD⟩ := by
              simp [liftModel, hLenP]
            exact (symApply_option_eq hfEq _ _ hfnEq _).symm
      | literal => rfl
      | inline0 =>
        exact evalDagPureOp?_prob_eq hwf hPfx M op (p.nodeSort i) [] (fun _ h => by cases h) []
      | inline1 =>
        by_cases hc0 : p.nodes[i].a0.toNat < i
        · simp only [hc0, ↓reduceDIte]
          rw [ih _ hc0 (Nat.lt_trans hc0 hi) env]
          exact evalDagPureOp?_prob_eq hwf hPfx M op (p.nodeSort i) [p.nodes[i].a0.toNat]
            (by intro ch hm; simp at hm; subst hm; omega) _
        · simp [hc0]
      | inline2 =>
        by_cases hc0 : p.nodes[i].a0.toNat < i
        · by_cases hc1 : p.nodes[i].a1.toNat < i
          · simp only [hc0, hc1, ↓reduceDIte]
            rw [ih _ hc0 (Nat.lt_trans hc0 hi) env, ih _ hc1 (Nat.lt_trans hc1 hi) env]
            exact evalDagPureOp?_prob_eq hwf hPfx M op (p.nodeSort i)
              [p.nodes[i].a0.toNat, p.nodes[i].a1.toNat]
              (by intro ch hm; simp at hm; rcases hm with rfl | rfl <;> omega) _
          · simp [hc0, hc1]
        · simp [hc0]
      | pooled =>
        cases hb : extractBoundedPoolChildren? p.pool i p.nodes[i].a0.toNat p.nodes[i].a1.toNat with
        | none => rfl
        | some bChildren =>
          dsimp only
          by_cases hfa : op == .forallOp
          · simp only [hfa, ↓reduceIte]
            cases hsp : splitBoundedInitLast? bChildren with
            | none => rfl
            | some sp =>
              rcases sp with ⟨bVars, bBody⟩
              dsimp only
              have hVarsEq : dagResolveBinderVars? p c (bVars.map Subtype.val) =
                  p.resolveBinderVars? (bVars.map Subtype.val) :=
                dagResolveBinderVars?_prob_eq hwf fun v hv => by
                  rcases List.mem_map.mp hv with ⟨⟨v', hv'⟩, _, rfl⟩
                  exact Nat.lt_trans hv' hi
              rw [hVarsEq]
              cases hrv : p.resolveBinderVars? (bVars.map Subtype.val) with
              | none => rfl
              | some vars =>
                dsimp only
                have hBodyEq : (fun env' =>
                    dynHolds (dagEvalNode p c (liftModel hPfx M) bBody.1 env')) =
                    (fun env' => dynHolds (p.evalNode M bBody.1 env')) := by
                  funext env'
                  rw [ih bBody.1 bBody.2 (Nat.lt_trans bBody.2 hi) env']
                rw [hBodyEq]
          · simp only [hfa, Bool.false_eq_true, ↓reduceIte]
            by_cases hex : op == .existsOp
            · simp only [hex, ↓reduceIte]
              cases hsp : splitBoundedInitLast? bChildren with
              | none => rfl
              | some sp =>
                rcases sp with ⟨bVars, bBody⟩
                dsimp only
                have hVarsEq : dagResolveBinderVars? p c (bVars.map Subtype.val) =
                    p.resolveBinderVars? (bVars.map Subtype.val) :=
                  dagResolveBinderVars?_prob_eq hwf fun v hv => by
                    rcases List.mem_map.mp hv with ⟨⟨v', hv'⟩, _, rfl⟩
                    exact Nat.lt_trans hv' hi
                rw [hVarsEq]
                cases hrv : p.resolveBinderVars? (bVars.map Subtype.val) with
                | none => rfl
                | some vars =>
                  dsimp only
                  have hBodyEq : (fun env' =>
                      dynHolds (dagEvalNode p c (liftModel hPfx M) bBody.1 env')) =
                      (fun env' => dynHolds (p.evalNode M bBody.1 env')) := by
                    funext env'
                    rw [ih bBody.1 bBody.2 (Nat.lt_trans bBody.2 hi) env']
                  rw [hBodyEq]
            · simp only [hex, Bool.false_eq_true, ↓reduceIte]
              have hVals :
                  (bChildren.map fun ⟨ch, _⟩ => dagEvalNode p c (liftModel hPfx M) ch env) =
                  (bChildren.map fun ⟨ch, _⟩ => p.evalNode M ch env) := by
                apply List.map_congr_left
                rintro ⟨ch, hc⟩ _
                exact ih ch hc (Nat.lt_trans hc hi) env
              rw [hVals]
              exact evalDagPureOp?_prob_eq hwf hPfx M op (p.nodeSort i)
                (bChildren.map Subtype.val)
                (by intro ch hm; rcases List.mem_map.mp hm with ⟨⟨ch', hc'⟩, _, rfl⟩
                    exact Nat.lt_trans hc' hi) _

theorem dagHolds_of_probHolds {p : Prob} {c : Cert} (hwf : p.Wf)
    (hPfx : (dagSig p c).funs.take p.sig.funs.length = p.sig.funs)
    {M : Model p.sig} {ids : Array TermId} (hHolds : p.Holds M ids)
    {slot : Nat} (hSlot : slot < ids.size) :
    dagHolds p c (liftModel hPfx M) ids[slot] := by
  have hmem : ids[slot] ∈ ids.toList := by simp
  rcases hHolds ids[slot] hmem with ⟨hlt, hdy⟩
  unfold dagHolds dagEvalTerm
  rw [dagEvalNode_prob_eq hwf hPfx M _ hlt VarEnv.empty]
  exact hdy

/-! ### `boolFalse` and `implies` Semantic Lemmas -/

theorem dagHolds_false_elim {p : Prob} {c : Cert} {M : Model (dagSig p c)} {tid : TermId}
    (hf : isFalseNodeB p c tid = true) :
    ¬ dagHolds p c M tid := by
  unfold isFalseNodeB at hf
  cases hAt : dagNodeAt? p c tid.toNat with
  | none => simp [dagNodeRec?, hAt] at hf
  | some triple =>
    rcases triple with ⟨r, lpool, llits⟩
    simp only [dagNodeRec?, hAt, Option.map_some, Bool.and_eq_true, beq_iff_eq,
      arityCode_beq_iff] at hf
    rcases hf with ⟨⟨⟨hop, har⟩, _⟩, _⟩
    unfold dagHolds dagEvalTerm
    rw [dagEvalNode_eq p c M tid.toNat VarEnv.empty]
    unfold evalDagNodeStep evalDagNodeOpt
    simp only [hAt, bind, Option.bind, hop, NodeOp.ofUInt16?_toUInt16, har]
    unfold evalDagPureOp? evalTheoryOp?
    simp only [dynHolds]
    exact False.elim

theorem dagHolds_implies_of {p : Prob} {c : Cert} {allSorts allSyms allNodes}
    (hdag : DagTablesWf p c allSorts allSyms allNodes)
    (M : Model (dagSig p c)) {concl lhs rhs : TermId}
    (hConcl : concl.toNat < allNodes.size)
    (hImp : isImpliesNodeB p c concl lhs rhs = true)
    (hFn : dagHolds p c M lhs → dagHolds p c M rhs) :
    dagHolds p c M concl := by
  rcases (dagTablesWf_node_rec hdag).2.2.2.2.2 concl.toNat hConcl with
    ⟨r, lpool, llits, pfx, hAt, hpfxAll, hps, _, _, _, sorts', syms', _, _, hRec⟩
  have hrImp : r.op = NodeOp.implies.toUInt16 ∧ r.ar = .inline2 ∧ r.a0 = lhs ∧ r.a1 = rhs := by
    unfold isImpliesNodeB at hImp
    unfold dagNodeAt? at hAt
    by_cases h1 : concl.toNat < p.nodes.size
    · simp only [h1, ↓reduceDIte, Option.some.injEq, Prod.mk.injEq] at hAt hImp
      rcases hAt with ⟨rfl, _, _⟩
      simp only [Bool.and_eq_true, beq_iff_eq, arityCode_beq_iff] at hImp
      exact ⟨hImp.1.1.1, hImp.1.1.2, hImp.1.2, hImp.2⟩
    · simp only [h1, ↓reduceDIte] at hAt hImp
      by_cases h2 : concl.toNat - p.nodes.size < c.nodesX.size
      · simp only [h2, ↓reduceDIte, Option.some.injEq, Prod.mk.injEq] at hAt hImp
        rcases hAt with ⟨rfl, _, _⟩
        simp only [Bool.and_eq_true, beq_iff_eq, arityCode_beq_iff] at hImp
        exact ⟨hImp.1.1.1, hImp.1.1.2, hImp.1.2, hImp.2⟩
      · simp [h2] at hAt
  rcases hrImp with ⟨hop, har, ha0, ha1⟩
  have hRecSrt := (validateNodeRec?_sort hRec).1
  unfold validateNodeRec? at hRec
  simp only [hRecSrt, ↓reduceDIte, hop, NodeOp.ofUInt16?_toUInt16, har, bind, Option.bind] at hRec
  have hBounds : lhs.toNat < concl.toNat ∧ rhs.toNat < concl.toNat ∧
      checkOpTypingB pfx .implies [lhs.toNat, rhs.toNat] sorts'[r.sortId.toNat] = true := by
    split at hRec
    · cases hRec
    · rename_i hnb
      split at hRec
      · rename_i hTyp
        simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hnb
        rw [ha0, ha1] at hnb hTyp
        exact ⟨by omega, by omega, hTyp⟩
      · cases hRec
  rcases hBounds with ⟨hLhsLt, hRhsLt, hTyp⟩
  have hLhsP : lhs.toNat < pfx.size := by omega
  have hRhsP : rhs.toNat < pfx.size := by omega
  have hLhsS : pfx[lhs.toNat].sort = .bool ∧ pfx[rhs.toNat].sort = .bool := by
    simp only [checkOpTypingB, List.map_cons, List.map_nil, hLhsP, hRhsP, ↓reduceDIte,
      Bool.and_eq_true, beq_iff_eq, List.cons.injEq] at hTyp
    exact ⟨hTyp.1.1, hTyp.1.2.1⟩
  have hLhsTag : (dagEvalTerm p c M lhs).1 = .bool := by
    have h1 := dagEvalNode_sort hdag M lhs.toNat (Nat.lt_trans hLhsLt hConcl) VarEnv.empty
    have h2 := hpfxAll.2 lhs.toNat hLhsP
    rw [Array.getElem?_eq_getElem (Nat.lt_trans hLhsLt hConcl)] at h2
    rw [dagEvalTerm, h1, Option.some.inj h2, hLhsS.1]
  have hRhsTag : (dagEvalTerm p c M rhs).1 = .bool := by
    have h1 := dagEvalNode_sort hdag M rhs.toNat (Nat.lt_trans hRhsLt hConcl) VarEnv.empty
    have h2 := hpfxAll.2 rhs.toNat hRhsP
    rw [Array.getElem?_eq_getElem (Nat.lt_trans hRhsLt hConcl)] at h2
    rw [dagEvalTerm, h1, Option.some.inj h2, hLhsS.2]
  cases hEvL : dagEvalTerm p c M lhs with
  | mk σL vL =>
    cases hEvR : dagEvalTerm p c M rhs with
    | mk σR vR =>
      rw [hEvL] at hLhsTag
      rw [hEvR] at hRhsTag
      dsimp only at hLhsTag hRhsTag
      subst hLhsTag; subst hRhsTag
      unfold dagHolds dagEvalTerm at hFn ⊢
      unfold dagEvalTerm at hEvL hEvR
      rw [dagEvalNode_eq p c M concl.toNat VarEnv.empty]
      unfold evalDagNodeStep evalDagNodeOpt
      simp only [hAt, bind, Option.bind, hop, NodeOp.ofUInt16?_toUInt16, har, ha0, ha1,
        hLhsLt, hRhsLt, ↓reduceDIte, hEvL, hEvR]
      unfold evalDagPureOp? evalTheoryOp?
      simp only [castDynList?, castDynVal?, ↓reduceDIte, Ops.Core.smtImp]
      dsimp only [Option.getD, dynHolds]
      rw [hEvL, hEvR] at hFn
      simpa [dynHolds] using hFn

/-! ## 4. Scope-Stack Invariant & Main Induction (`ProofOk_unsat`, `<= std3`) -/

theorem noExtraRule_sound : StepRuleSound noExtraRule := by
  intro _ _ _ _ _ hR
  exact False.elim hR

theorem scopeStackWf_lt_of_mem {bound : Nat} {scopes : List ReplayScope}
    (hwf : ScopeStackWf bound scopes) :
    ∀ sc ∈ scopes, sc.startStep < bound := by
  induction scopes generalizing bound with
  | nil => intro _ hm; cases hm
  | cons sc rest ih =>
    intro x hx
    rcases hwf with ⟨hlt, hrest⟩
    rcases List.mem_cons.mp hx with rfl | hmem
    · exact hlt
    · exact Nat.lt_trans (ih hrest x hmem) hlt

theorem scopeStackWf_mono {b1 b2 : Nat} {scopes : List ReplayScope}
    (hwf : ScopeStackWf b1 scopes) (hle : b1 ≤ b2) :
    ScopeStackWf b2 scopes := by
  cases scopes with
  | nil => trivial
  | cons sc rest => exact ⟨Nat.lt_of_lt_of_le hwf.1 hle, hwf.2⟩

theorem activeScopeHyps_of_all {p : Prob} {c : Cert} {M : Model (dagSig p c)}
    {scopes : List ReplayScope} (hall : AllScopeHyps p c M scopes) (j : Nat) :
    ActiveScopeHyps p c M scopes j :=
  fun sc hmem _ => hall sc hmem

theorem allScopeHyps_of_active {p : Prob} {c : Cert} {M : Model (dagSig p c)}
    {bound : Nat} {scopes : List ReplayScope}
    (hwf : ScopeStackWf bound scopes) (hact : ActiveScopeHyps p c M scopes bound) :
    AllScopeHyps p c M scopes :=
  fun sc hmem => hact sc hmem (Nat.le_of_lt (scopeStackWf_lt_of_mem hwf sc hmem))

private theorem resolvePrems?_holds {p : Prob} {c : Cert} {M : Model (dagSig p c)}
    {st : ReplayState} {prems : List FactId} {premTerms : List TermId}
    (hInv : ReplayInv p c M st)
    (hall : AllScopeHyps p c M st.scopes)
    (hRes : resolvePrems? st prems = some premTerms) :
    ∀ t ∈ premTerms, dagHolds p c M t := by
  induction prems generalizing premTerms with
  | nil =>
    simp only [resolvePrems?, Option.some.injEq] at hRes
    subst hRes
    intro _ hm; cases hm
  | cons pf rest ih =>
    simp only [resolvePrems?] at hRes
    by_cases hlt : pf.toNat < st.stepIdx
    · simp only [hlt, ↓reduceIte] at hRes
      cases hf : st.facts[pf.toNat]? with
      | none => simp [hf] at hRes
      | some o =>
        cases o with
        | none => simp [hf] at hRes
        | some tid =>
          simp only [hf] at hRes
          cases hRest : resolvePrems? st rest with
          | none => simp [hRest] at hRes
          | some tids =>
            simp only [hRest, Option.some.injEq] at hRes
            subst hRes
            intro t ht
            rcases List.mem_cons.mp ht with rfl | hmem
            · exact (hInv.2.2 pf.toNat t hf).2 (activeScopeHyps_of_all hall pf.toNat)
            · exact ih hRest t hmem
    · simp [hlt] at hRes

/-- Every valid L3 `StepOk` transition preserves `ReplayInv`. -/
theorem stepOk_preserves_inv {R : StepRulePred} (hSound : StepRuleSound R)
    {p : Prob} {c : Cert} {allSorts allSyms allNodes}
    (hdag : DagTablesWf p c allSorts allSyms allNodes)
    (hPfx : (dagSig p c).funs.take p.sig.funs.length = p.sig.funs)
    {M : Model p.sig} (hAsserts : p.Holds M p.asserts) (hLemmas : p.Holds M p.lemmas)
    {st st' : ReplayState} {step : StepRec}
    (hInv : ReplayInv p c (liftModel hPfx M) st)
    (hStep : StepOk R p c allNodes st step st') :
    ReplayInv p c (liftModel hPfx M) st' := by
  let M' := liftModel hPfx M
  have hpwf : p.Wf := dagTablesWf_probWf hdag
  have hNodesSz : allNodes.size = dagTotalNodes p c := (dagTablesWf_node_rec hdag).2.2.2.1
  rcases hStep with ⟨_, _, ⟨hConclLt, _⟩, opc, premTerms, _, hRes, hBody⟩
  have hConclTot : step.header.concl.toNat < dagTotalNodes p c := by omega
  rcases hInv with ⟨hSz, hScWf, hFacts⟩
  cases opc with
  | assume =>
    rcases hBody with ⟨hScEmpty, _, ⟨slot, _, hSlotLt, hSlotEq⟩, rfl⟩
    refine ⟨by simp [hSz], scopeStackWf_mono hScWf (Nat.le_succ _), ?_⟩
    intro j tid hfj
    by_cases hlt : j < st.stepIdx
    · have hne : j ≠ st.facts.size := by omega
      simp only [Array.getElem?_push, hne, ↓reduceIte] at hfj
      exact hFacts j tid hfj
    · have heq : j = st.stepIdx := by
        by_cases he : j = st.facts.size
        · omega
        · simp only [Array.getElem?_push, he, ↓reduceIte] at hfj
          rw [Array.getElem?_eq_none (by omega)] at hfj; cases hfj
      subst heq
      simp only [hSz, Array.getElem?_push, ↓reduceIte, Option.some.injEq] at hfj
      subst hfj
      refine ⟨hConclTot, fun _ => ?_⟩
      rw [← hSlotEq]
      exact dagHolds_of_probHolds hpwf hPfx hAsserts hSlotLt
  | lemma =>
    rcases hBody with ⟨_, ⟨slot, _, hSlotLt, hSlotEq⟩, rfl⟩
    refine ⟨by simp [hSz], scopeStackWf_mono hScWf (Nat.le_succ _), ?_⟩
    intro j tid hfj
    by_cases hlt : j < st.stepIdx
    · have hne : j ≠ st.facts.size := by omega
      simp only [Array.getElem?_push, hne, ↓reduceIte] at hfj
      exact hFacts j tid hfj
    · have heq : j = st.stepIdx := by
        by_cases he : j = st.facts.size
        · omega
        · simp only [Array.getElem?_push, he, ↓reduceIte] at hfj
          rw [Array.getElem?_eq_none (by omega)] at hfj; cases hfj
      subst heq
      simp only [hSz, Array.getElem?_push, ↓reduceIte, Option.some.injEq] at hfj
      subst hfj
      refine ⟨hConclTot, fun _ => ?_⟩
      rw [← hSlotEq]
      exact dagHolds_of_probHolds hpwf hPfx hLemmas hSlotLt
  | push =>
    rcases hBody with ⟨_, _, _, rfl⟩
    refine ⟨by simp [hSz], ⟨Nat.lt_succ_self st.stepIdx, hScWf⟩, ?_⟩
    intro j tid hfj
    by_cases hlt : j < st.stepIdx
    · have hne : j ≠ st.facts.size := by omega
      simp only [Array.getElem?_push, hne, ↓reduceIte] at hfj
      rcases hFacts j tid hfj with ⟨hTidLt, hHold⟩
      refine ⟨hTidLt, fun hAct => hHold fun sc hmem hle =>
        hAct sc (List.mem_cons_of_mem _ hmem) hle⟩
    · have heq : j = st.stepIdx := by
        by_cases he : j = st.facts.size
        · omega
        · simp only [Array.getElem?_push, he, ↓reduceIte] at hfj
          rw [Array.getElem?_eq_none (by omega)] at hfj; cases hfj
      subst heq
      simp only [hSz, Array.getElem?_push, ↓reduceIte, Option.some.injEq] at hfj
      subst hfj
      exact ⟨hConclTot, fun hAct =>
        hAct ⟨st.stepIdx, step.header.concl⟩ (List.mem_cons_self ..) (Nat.le_refl _)⟩
  | pop =>
    rcases hBody with
      ⟨sc, rest, bodyTid, hScEq, _, _, hPremEq, hImp, hIdx', hSc', hPopUpd⟩
    rcases hPopUpd with ⟨hSz', hNewAt, hKeepLt, hCleared⟩
    rw [hScEq] at hScWf hFacts
    rcases hScWf with ⟨hStartLt, hRestWf⟩
    refine ⟨by omega, ?_, ?_⟩
    · rw [hIdx', hSc']
      exact scopeStackWf_mono hRestWf (by omega)
    · intro j tid hfj
      rw [hSc']
      by_cases hjLt : j < sc.startStep
      · rw [hKeepLt j hjLt] at hfj
        rcases hFacts j tid hfj with ⟨hTidLt, hHold⟩
        refine ⟨hTidLt, fun hAct => hHold ?_⟩
        intro sc' hmem hle
        rcases List.mem_cons.mp hmem with rfl | hmemRest
        · omega
        · exact hAct sc' hmemRest hle
      · by_cases hjMid : j < st.stepIdx
        · have hge : sc.startStep ≤ j := Nat.le_of_not_lt hjLt
          rw [hCleared j hge hjMid] at hfj
          cases hfj
        · by_cases hjEq : j = st.stepIdx
          · subst hjEq
            rw [hNewAt] at hfj
            cases hfj
            refine ⟨hConclTot, fun hAct => ?_⟩
            apply dagHolds_implies_of hdag M' hConclLt hImp
            intro hAsm
            have hAllRest : AllScopeHyps p c M' rest :=
              allScopeHyps_of_active (scopeStackWf_mono hRestWf (Nat.le_of_lt hStartLt)) hAct
            have hAllCur : AllScopeHyps p c M' (sc :: rest) := by
              intro sc' hmem
              rcases List.mem_cons.mp hmem with rfl | hmemRest
              · exact hAsm
              · exact hAllRest sc' hmemRest
            have hInvCur : ReplayInv p c M' st := ⟨hSz, by rw [hScEq]; exact ⟨hStartLt, hRestWf⟩,
              by rw [hScEq]; exact hFacts⟩
            have hPrems := resolvePrems?_holds hInvCur (by rw [hScEq]; exact hAllCur) hRes
            exact hPrems bodyTid (by simp [hPremEq])
          · rw [Array.getElem?_eq_none (by omega)] at hfj
            cases hfj
  | _ =>
    rcases hBody with ⟨hR, rfl⟩
    refine ⟨by simp [hSz], scopeStackWf_mono hScWf (Nat.le_succ _), ?_⟩
    intro j tid hfj
    by_cases hlt : j < st.stepIdx
    · have hne : j ≠ st.facts.size := by omega
      simp only [Array.getElem?_push, hne, ↓reduceIte] at hfj
      exact hFacts j tid hfj
    · have heq : j = st.stepIdx := by
        by_cases he : j = st.facts.size
        · omega
        · simp only [Array.getElem?_push, he, ↓reduceIte] at hfj
          rw [Array.getElem?_eq_none (by omega)] at hfj; cases hfj
      subst heq
      simp only [hSz, Array.getElem?_push, ↓reduceIte, Option.some.injEq] at hfj
      subst hfj
      refine ⟨hConclTot, fun hAct => ?_⟩
      have hAll := allScopeHyps_of_active hScWf hAct
      have hPrems := resolvePrems?_holds ⟨hSz, hScWf, hFacts⟩ hAll hRes
      exact hSound p c step premTerms ⟨allSorts, allSyms, allNodes, hdag⟩ hR M' hPrems

/-- Multi-step L3 replay preserves `ReplayInv`. -/
theorem stepsOk_preserves_inv {R : StepRulePred} (hSound : StepRuleSound R)
    {p : Prob} {c : Cert} {allSorts allSyms allNodes}
    (hdag : DagTablesWf p c allSorts allSyms allNodes)
    (hPfx : (dagSig p c).funs.take p.sig.funs.length = p.sig.funs)
    {M : Model p.sig} (hAsserts : p.Holds M p.asserts) (hLemmas : p.Holds M p.lemmas)
    {st stFin : ReplayState} {steps : List StepRec}
    (hInv : ReplayInv p c (liftModel hPfx M) st)
    (hSteps : StepsOk R p c allNodes st steps stFin) :
    ReplayInv p c (liftModel hPfx M) stFin := by
  induction hSteps with
  | nil _ => exact hInv
  | cons hStep _ ih =>
    exact ih (stepOk_preserves_inv hSound hdag hPfx hAsserts hLemmas hInv hStep)

/-- `ProofOk R p c` implies `p.Wf`. -/
theorem ProofOk_probWf {R : StepRulePred} {p : Prob} {c : Cert}
    (hOk : ProofOk R p c) : p.Wf := by
  rcases hOk with ⟨_, _, _, _, _, hdag, _, _, _, _, _⟩
  exact dagTablesWf_probWf hdag

/-- Main L3 Soundness Theorem (`<= std3`): any `ProofOk` derivation with sound rule predicate `R`
establishes `p.Unsat` over all SMT-LIB 2.6 models `M : Model p.sig`. -/
theorem ProofOk_unsat {R : StepRulePred} (hSound : StepRuleSound R)
    {p : Prob} {c : Cert} (hOk : ProofOk R p c) : p.Unsat := by
  rcases hOk with ⟨allSorts, allSyms, allNodes, stFin, lastTid,
    hdag, hSteps, hScEmpty, hPos, hLast, hFalse⟩
  have hpwf : p.Wf := dagTablesWf_probWf hdag
  have hPfx : (dagSig p c).funs.take p.sig.funs.length = p.sig.funs :=
    dagSig_funs_take hpwf
  intro M hSat
  have hInitInv : ReplayInv p c (liftModel hPfx M) ReplayState.init :=
    ⟨rfl, trivial, fun _ _ hf => by simp [ReplayState.init] at hf⟩
  have hFinInv :=
    stepsOk_preserves_inv hSound hdag hPfx hSat.1 hSat.2 hInitInv hSteps
  have hHoldLast : dagHolds p c (liftModel hPfx M) lastTid := by
    apply (hFinInv.2.2 (stFin.stepIdx - 1) lastTid hLast).2
    intro sc hmem
    rw [hScEmpty] at hmem
    cases hmem
  exact dagHolds_false_elim hFalse hHoldLast

/-- Phase-0 control-only specialization of `ProofOk_unsat` (`<= std3`). -/
theorem ProofOk_control_unsat {p : Prob} {c : Cert}
    (hOk : ProofOk noExtraRule p c) : p.Unsat :=
  ProofOk_unsat noExtraRule_sound hOk

end

end LeanQbe.T.Examples.Cpc.Rules
