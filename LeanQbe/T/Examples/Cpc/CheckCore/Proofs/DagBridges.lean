/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cpc.Dag.View
public import LeanQbe.T.Examples.Cpc.Dag.Typing
public import LeanQbe.T.Examples.Cpc.Dag.Eval
public import LeanQbe.T.Examples.Cpc.Dag.Sound
public import LeanQbe.T.Examples.Cpc.Rules.Proof
public import LeanQbe.T.Examples.Cpc.CheckCore.Spec.Solver
public import LeanQbe.T.Examples.Cpc.CheckCore.Spec.SubDispatch
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.DagProj
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
import Init.Omega

/-! # Mode-Complete DAG Evaluation, Homomorphisms & `UnsatDt` Bridge (`DagBridges`)
Pure `<= std3` semantic evaluation and homomorphism bridge over `DagView` (`d.nodeSortExt`). -/
set_option autoImplicit false
namespace LeanQbe.T.Examples.Cpc.CheckCore.Proofs
open LeanQbe.T.Native LeanQbe.T.Examples.Cpc.SmtLib2 LeanQbe.T.Examples.Cpc.Wire
open LeanQbe.T.Examples.Cpc.Dag LeanQbe.T.Examples.Cpc.Rules
open LeanQbe.T.Examples.Cpc.CheckCore.Spec LeanQbe.T.Examples.Cpc.CheckCore.Spec.SubDispatch
/-! ## 1. `.dt`-Aware Signatures (`Prob.sigExt`, `DagView.sigExt`) & `.dt`-Complete Evaluator -/
@[expose] public def sortDtBound : SmtSort → Nat
  | .dt id => id + 1 | .array i e => max (sortDtBound i) (sortDtBound e) | .seq e => sortDtBound e
  | .bool | .int | .real | .bv _ | .usort _ | .char | .regLan => 0
@[expose] public def maxDtBound (sorts : List SmtSort) : Nat :=
  sorts.foldl (fun acc s => max acc (sortDtBound s)) 0
end LeanQbe.T.Examples.Cpc.CheckCore.Proofs
namespace LeanQbe.T.Examples.Cpc
open SmtLib2 Wire Dag Rules CheckCore.Spec CheckCore.Proofs
@[expose] public def Wire.Prob.resolvedSortsExt (p : Prob) : Array SmtSort :=
  resolveSortsTotalMode .fullDtQuant p.sorts.toList #[]
@[expose] public def Wire.Prob.sortOfExt (p : Prob) (sid : Nat) : SmtSort :=
  (p.resolvedSortsExt[sid]?).getD .bool
@[expose] public def Wire.Prob.nodeSortExt (p : Prob) (nid : Nat) : SmtSort :=
  match p.nodes[nid]? with | some r => p.sortOfExt r.sortId.toNat | none => .bool
@[expose] public def Wire.Prob.symFunSigExt (p : Prob) (r : SymRec) : FunSig :=
  let getS (sid : Nat) : SmtSort := (p.resolvedSortsExt[sid]?).getD .bool
  { args := (List.range r.arity.toNat).map fun j =>
      getS ((p.pool[r.argPoolOff.toNat + j]?).getD 0).toNat, ret := getS r.retSort.toNat }
@[expose] public def Wire.Prob.sigExt (p : Prob) : Sig := let s := p.resolvedSortsExt.toList
  { usorts := maxUsortBound s, dts := maxDtBound s, funs := p.syms.toList.map p.symFunSigExt }
@[expose] public def Dag.DagView.certSymFunSigExt (d : DagView) (r : SymRec) : FunSig :=
  let getS (sid : Nat) : SmtSort := (d.resolvedSortsExt[sid]?).getD .bool
  { args := (List.range r.arity.toNat).map fun j =>
      getS ((d.cert.poolX[r.argPoolOff.toNat + j]?).getD 0).toNat, ret := getS r.retSort.toNat }
@[expose] public def Dag.DagView.symFunSigExt (d : DagView) (symId : Nat) : FunSig :=
  if h1 : symId < d.prob.syms.size then d.prob.symFunSigExt d.prob.syms[symId]
  else if h2 : symId - d.prob.syms.size < d.cert.symsX.size then
    d.certSymFunSigExt d.cert.symsX[symId - d.prob.syms.size] else { args := [], ret := .bool }
@[expose] public def Dag.DagView.sigExt (d : DagView) : Sig := let s := d.resolvedSortsExt.toList
  { usorts := maxUsortBound s, dts := maxDtBound s
    funs := d.prob.syms.toList.map d.prob.symFunSigExt ++
      d.cert.symsX.toList.map d.certSymFunSigExt }
public theorem Dag.DagView.sigExt_funs_take (d : DagView) :
    d.sigExt.funs.take d.prob.sigExt.funs.length = d.prob.sigExt.funs := by
  simp [DagView.sigExt, Prob.sigExt]
public theorem Dag.DagView.sigExt_funs_length (d : DagView) : d.sigExt.funs.length = d.nSyms := by
  simp [DagView.sigExt, DagView.nSyms]
public noncomputable abbrev Dag.DagView.liftModelExt (d : DagView)
    (M : Model d.prob.sigExt) : Model d.sigExt := Wire.liftModel d.sigExt_funs_take M
private abbrev Dag.DagView.restrictModelExt (d : DagView) (M : Model d.sigExt) :
    Model d.prob.sigExt := Wire.restrictModel d.sigExt_funs_take M
@[expose] public def Dag.DagView.varBinderAtExt? (d : DagView) (nid : Nat) :
    Option (Nat × SmtSort) := do
  let r ← d.nodeRec? nid
  if r.ar != .symRef || r.op != NodeOp.symRef.toUInt16 || r.a1 != 0 then none
  else
    let sym ← d.symRec? r.a0.toNat
    if sym.kind == .varSym && sym.arity == 0 && sym.retSort == r.sortId then
      some (r.a0.toNat, d.sortOfExt r.sortId.toNat) else none
@[expose] public def Dag.DagView.resolveBinderVarsExt? (d : DagView) :
    List Nat → Option (List (Nat × SmtSort))
  | [] => some []
  | c :: cs => do let v ← d.varBinderAtExt? c; let vs ← d.resolveBinderVarsExt? cs; some (v :: vs)
end LeanQbe.T.Examples.Cpc
namespace LeanQbe.T.Examples.Cpc.CheckCore.Proofs
open LeanQbe.T.Native LeanQbe.T.Examples.Cpc.SmtLib2 LeanQbe.T.Examples.Cpc.Wire
open LeanQbe.T.Examples.Cpc.Dag LeanQbe.T.Examples.Cpc.Rules
open LeanQbe.T.Examples.Cpc.CheckCore.Spec LeanQbe.T.Examples.Cpc.CheckCore.Spec.SubDispatch
@[expose] public def argsValSet {R : Type} {U D : Nat → Type} :
    {dom : List SmtSort} → ArgsVal R U D dom → (j : Fin dom.length) →
    Value R U D (dom.get j) → ArgsVal R U D dom
  | _ :: _, .cons _ xs, ⟨0, _⟩,     v => .cons v xs
  | _ :: _, .cons x xs, ⟨j + 1, h⟩, v => .cons x (argsValSet xs ⟨j, Nat.lt_of_succ_lt_succ h⟩ v)
@[expose] public def DtUpdateRel {sig : Sig} (dts : List DtDecl) (M : Model sig)
    (dtId selSymId : Nat) (σ : SmtSort) (x : M.D dtId) (newVal : M.Val σ) (y : M.D dtId) : Prop :=
  ∃ dDecl ∈ dts, dDecl.dtId = dtId ∧ ∃ c ∈ dDecl.ctors,
    ∃ (hc : c.ctorSym < sig.funs.length) (hret : (sig.funs.get ⟨c.ctorSym, hc⟩).ret = .dt dtId)
      (args : M.Args (sig.funs.get ⟨c.ctorSym, hc⟩).args)
      (j : Fin (sig.funs.get ⟨c.ctorSym, hc⟩).args.length)
      (harg : (sig.funs.get ⟨c.ctorSym, hc⟩).args.get j = σ),
      c.selSyms[j.val]? = some selSymId ∧ castSortVal hret (M.symApply ⟨c.ctorSym, hc⟩ args) = x ∧
      y = castSortVal hret
        (M.symApply ⟨c.ctorSym, hc⟩ (argsValSet args j (castSortVal harg.symm newVal)))
@[expose] public noncomputable def evalDtUpdateVal {sig : Sig} (dts : List DtDecl) (M : Model sig)
    (dtId selSymId : Nat) (σ : SmtSort) (x : M.D dtId) (newVal : M.Val σ) : M.D dtId :=
  @dite (M.D dtId) (∃ y, DtUpdateRel dts M dtId selSymId σ x newVal y)
    (Classical.propDecidable _) (fun h => Classical.choose h) (fun _ => x)
/-- Strict zero-fallback `.dt`-complete single evaluation step over `d : DagView` (`d.sigExt`). -/
@[expose] public noncomputable def evalDagStepExt? (d : DagView) (M : Model d.sigExt) (i : Nat)
    (ih : (y : Nat) → y < i → VarEnv M.R M.U M.D → Option (DynVal M.R M.U M.D))
    (env : VarEnv M.R M.U M.D) : Option (DynVal M.R M.U M.D) := do
  let r ← d.nodeRec? i; let op ← NodeOp.ofUInt16? r.op; let declSort := d.nodeSortExt i
  let localPool := d.poolForNode i; let localLits := d.litsForNode i
  match r.ar with
  | .symRef =>
    if op != .symRef || r.a1 != 0 then none
    else if hSym : r.a0.toNat < d.nSyms then
      let sym ← d.symRec? r.a0.toNat
      if sym.arity != 0 then none
      else if sym.kind == .varSym then
        some ⟨declSort, (env r.a0.toNat declSort).getD (M.defaultVal declSort)⟩
      else
        let fIdx : Fin d.sigExt.funs.length :=
          ⟨r.a0.toNat, by rw [d.sigExt_funs_length]; exact hSym⟩
        let argsVal ← castDynArgs? (d.sigExt.funs.get fIdx).args []
        some ⟨(d.sigExt.funs.get fIdx).ret, M.symApply fIdx argsVal⟩
    else none
  | .symApp =>
    if op != .symApp || r.a1.toNat < 2 || r.a0.toNat + r.a1.toNat > localPool.size then none
    else if hOff : r.a0.toNat < localPool.size then
      let symId := localPool[r.a0.toNat].toNat
      if hSym : symId < d.nSyms then
        let bArgs ← extractBoundedPoolChildren? localPool i (r.a0.toNat + 1) (r.a1.toNat - 1)
        let vals ← evalBoundedList? (fun y hy => ih y hy env) bArgs
        let fIdx : Fin d.sigExt.funs.length := ⟨symId, by rw [d.sigExt_funs_length]; exact hSym⟩
        let argsVal ← castDynArgs? (d.sigExt.funs.get fIdx).args vals
        some ⟨(d.sigExt.funs.get fIdx).ret, M.symApply fIdx argsVal⟩
      else none
    else none
  | .literal => do
    let limbs ← extractLitLimbs? localLits r.a0.toNat r.a1.toNat
    match op with
    | .intPos => some ⟨.int, (limbsToNat limbs : Int)⟩
    | .intNeg => some ⟨.int, -(limbsToNat limbs : Int)⟩
    | .realLit => do
      let q ← limbsToRat? limbs; letI : RealField M.R := M.realField
      some ⟨.real, RealField.ofRat (R := M.R) q⟩
    | .bvLit =>
      match declSort with | .bv w => some ⟨.bv w, BitVec.ofNat w (limbsToNat limbs)⟩ | _ => none
    | .strLit => do let cs ← limbsToSmtString? limbs; some ⟨.seq .char, cs⟩
    | _ => none
  | .inline0 => evalDagPureOp? d M op declSort [] []
  | .inline1 =>
    if hc0 : r.a0.toNat < i then do
      let v0 ← ih r.a0.toNat hc0 env; evalDagPureOp? d M op declSort [r.a0.toNat] [v0]
    else none
  | .inline2 =>
    if op == .dtTester then
      if hScrut : r.a1.toNat < i then do
        match ← ih r.a1.toNat hScrut env with
        | ⟨.dt dtId, x⟩ => some ⟨.bool, isCtorVal M dtId r.a0.toNat x⟩ | _ => none
      else none
    else if hc0 : r.a0.toNat < i then
      if hc1 : r.a1.toNat < i then do
        let v0 ← ih r.a0.toNat hc0 env; let v1 ← ih r.a1.toNat hc1 env
        evalDagPureOp? d M op declSort [r.a0.toNat, r.a1.toNat] [v0, v1]
      else none
    else none
  | .pooled =>
    if op == .dtUpdater then
      if r.a1.toNat != 3 || r.a0.toNat + 3 > localPool.size then none
      else if h0 : r.a0.toNat + 2 < localPool.size then
        let selSymId := localPool[r.a0.toNat].toNat
        let scrutId := localPool[r.a0.toNat + 1].toNat; let valId := localPool[r.a0.toNat + 2].toNat
        if hS : scrutId < i then
          if hV : valId < i then do
            let vScrut ← ih scrutId hS env; let vNew ← ih valId hV env
            match vScrut, declSort with
            | ⟨.dt dtId, x⟩, .dt dtId' =>
              if dtId == dtId' then some ⟨.dt dtId,
                evalDtUpdateVal (Wire.probToDtDecls d.prob) M dtId selSymId vNew.1 x vNew.2⟩
              else none
            | _, _ => none
          else none
        else none
      else none
    else do
      let bChildren ← extractBoundedPoolChildren? localPool i r.a0.toNat r.a1.toNat
      if op == .forallOp || op == .existsOp then do
        let (bVars, bBody) ← splitBoundedInitLast? bChildren
        let vars ← d.resolveBinderVarsExt? (bVars.map Subtype.val)
        if @ite Bool (∀ env', ∃ P : Prop, ih bBody.1 bBody.2 env' = some ⟨.bool, P⟩)
            (Classical.propDecidable _) true false then
          let bodyPred := fun env' =>
            match ih bBody.1 bBody.2 env' with | some dv => dynHolds dv | none => False
          some ⟨.bool, if op == .forallOp then evalForallVars vars bodyPred env
            else evalExistsVars vars bodyPred env⟩
        else none
      else do
        let vals ← evalBoundedList? (fun y hy => ih y hy env) bChildren
        evalDagPureOp? d M op declSort (bChildren.map Subtype.val) vals
end LeanQbe.T.Examples.Cpc.CheckCore.Proofs
namespace LeanQbe.T.Examples.Cpc
open SmtLib2 Wire Dag Rules CheckCore.Spec CheckCore.Proofs
/-- Strict `.dt`-complete well-founded evaluator over `PROB ‖ CERT` (`d.sigExt`). -/
@[expose] public noncomputable def Dag.DagView.evalNodeExt? (d : DagView) (M : Model d.sigExt)
    (i : Nat) (env : VarEnv M.R M.U M.D) : Option (DynVal M.R M.U M.D) :=
  WellFounded.fix Nat.lt_wfRel.wf (evalDagStepExt? d M) i env
/-- Typed semantic value of DAG node `i` in `M.Val (d.nodeSortExt i)`. -/
@[expose] public noncomputable def Dag.DagView.evalValExt (d : DagView) (M : Model d.sigExt)
    (i : Nat) (env : VarEnv M.R M.U M.D) : M.Val (d.nodeSortExt i) :=
  match d.evalNodeExt? M i env with
  | some dv => (castDynVal? (d.nodeSortExt i) dv).getD (M.defaultVal (d.nodeSortExt i))
  | none => M.defaultVal (d.nodeSortExt i)
@[expose] public def Dag.DagView.holdsNodeExt (d : DagView) (M : Model d.sigExt) (i : Nat)
    (env : VarEnv M.R M.U M.D) : Prop :=
  match d.evalNodeExt? M i env with | some dv => dynHolds dv | none => False
@[expose] public def Dag.DagView.holdsTermExt (d : DagView) (M : Model d.sigExt)
    (tid : TermId) : Prop :=
  d.holdsNodeExt M tid.toNat VarEnv.empty
@[expose] public noncomputable def Wire.Prob.evalNodeExt? (p : Prob) (M : Model p.sigExt) (i : Nat)
    (env : VarEnv M.R M.U M.D) : Option (DynVal M.R M.U M.D) :=
  (DagView.ofProb p).evalNodeExt? ((DagView.ofProb p).liftModelExt M) i env
@[expose] public def Wire.Prob.holdsTermExt (p : Prob) (M : Model p.sigExt) (tid : TermId) : Prop :=
  (DagView.ofProb p).holdsTermExt ((DagView.ofProb p).liftModelExt M) tid
@[expose] public def Wire.Prob.HoldsExt (p : Prob) (M : Model p.sigExt)
    (ids : Array TermId) : Prop :=
  ∀ tid ∈ ids.toList, tid.toNat < p.nodes.size ∧ p.holdsTermExt M tid
@[expose] public def Wire.Prob.UnsatDt (p : Prob) : Prop :=
  ∀ M : Model p.sigExt, DtModelAxioms p.sigExt (Wire.probToDtDecls p) M →
    ¬ (p.HoldsExt M p.asserts ∧ p.HoldsExt M p.lemmas)
@[expose] public noncomputable def Dag.DagView.evalIntVal (d : DagView) (M : Model d.sig)
    (env : VarEnv M.R M.U M.D) (i : Nat) : Int :=
  (castDynVal? .int (d.evalDagNode M i env)).getD 0
@[expose] public noncomputable def Dag.DagView.evalRealVal (d : DagView) (M : Model d.sig)
    (env : VarEnv M.R M.U M.D) (i : Nat) : M.R :=
  letI : RealField M.R := M.realField; (castDynVal? .real (d.evalDagNode M i env)).getD 0
@[expose] public noncomputable def Dag.DagView.evalBvVal (d : DagView) (M : Model d.sig) (w : Nat)
    (env : VarEnv M.R M.U M.D) (i : Nat) : BitVec w :=
  (castDynVal? (.bv w) (d.evalDagNode M i env)).getD 0#w
@[expose] public noncomputable def Dag.DagView.evalBoolVal (d : DagView) (M : Model d.sig)
    (env : VarEnv M.R M.U M.D) (i : Nat) : Bool :=
  @decide (d.holdsNode M i env) (Classical.propDecidable _)
@[expose] public noncomputable def Dag.DagView.evalIntValExt (d : DagView) (M : Model d.sigExt)
    (env : VarEnv M.R M.U M.D) (i : Nat) : Int :=
  (castDynVal? .int ⟨d.nodeSortExt i, d.evalValExt M i env⟩).getD 0
@[expose] public noncomputable def Dag.DagView.evalRealValExt (d : DagView) (M : Model d.sigExt)
    (env : VarEnv M.R M.U M.D) (i : Nat) : M.R :=
  letI : RealField M.R := M.realField
  (castDynVal? .real ⟨d.nodeSortExt i, d.evalValExt M i env⟩).getD 0
@[expose] public noncomputable def Dag.DagView.evalBvValExt (d : DagView) (M : Model d.sigExt)
    (w : Nat) (env : VarEnv M.R M.U M.D) (i : Nat) : BitVec w :=
  (castDynVal? (.bv w) ⟨d.nodeSortExt i, d.evalValExt M i env⟩).getD 0#w
@[expose] public noncomputable def Dag.DagView.evalBoolValExt (d : DagView) (M : Model d.sigExt)
    (env : VarEnv M.R M.U M.D) (i : Nat) : Bool :=
  @decide (d.holdsNodeExt M i env) (Classical.propDecidable _)
end LeanQbe.T.Examples.Cpc
namespace LeanQbe.T.Examples.Cpc.CheckCore.Proofs
open LeanQbe.T.Native LeanQbe.T.Examples.Cpc.SmtLib2 LeanQbe.T.Examples.Cpc.Wire
open LeanQbe.T.Examples.Cpc.Dag LeanQbe.T.Examples.Cpc.Rules
open LeanQbe.T.Examples.Cpc.CheckCore.Spec LeanQbe.T.Examples.Cpc.CheckCore.Spec.SubDispatch
/-- Step-soundness contract for extra rules `R` under `DtModelAxioms` and `holdsTermExt`. -/
@[expose] public def StepRuleSoundDt (R : RawStepRulePred) : Prop :=
  ∀ (p : Prob) (c : Cert) (allSorts : Array SmtSort) (allSyms : Array (SymKind × FunSig))
    (allNodes : Array ValidNodeInfo) (step : StepRec) (premTerms : List TermId),
    let d : DagView := ⟨p, c⟩; p.WellFramed → c.WellFramed →
    validateDagTablesMode? .fullDtQuant d = some (allSorts, allSyms, allNodes) →
    d.StrictBinders → Wire.DtDeclsWf p → step.header.concl.toNat < d.nNodes →
    d.nodeSortExt step.header.concl.toNat = .bool → R p c step premTerms →
    ∀ (M₀ : Model p.sigExt), DtModelAxioms p.sigExt (Wire.probToDtDecls p) M₀ →
      (∀ t ∈ premTerms, t.toNat < d.nNodes ∧ d.holdsTermExt (d.liftModelExt M₀) t) →
      d.holdsTermExt (d.liftModelExt M₀) step.header.concl
/-! ## 2. `.fullDtQuant` Table Inversions, `DtModelAxioms` Lifting & `evalNodeExt?_typed` -/
private instance : LawfulBEq NodeOp where
  eq_of_beq {a b} h :=
    have hidx : a.ctorIdx = b.ctorIdx := _root_.of_decide_eq_true h
    (NodeOp.ofNat_ctorIdx a).symm.trans
      ((congrArg NodeOp.ofNat hidx).trans (NodeOp.ofNat_ctorIdx b))
  rfl {a} := by change decide (a.ctorIdx = a.ctorIdx) = true; simp
private theorem isBinderNodeOp_eq_false_of_ne {op : NodeOp}
    (hF : op ≠ .forallOp) (hE : op ≠ .existsOp) (hL : op ≠ .lambdaOp) :
    isBinderNodeOp op = false := by
  cases op with
  | forallOp => exact (hF rfl).elim
  | existsOp => exact (hE rfl).elim
  | lambdaOp => exact (hL rfl).elim
  | _ => rfl
private noncomputable def carrierModelOfExt (d : DagView) (M : Model d.sigExt) : Model d.sig where
  R := M.R; realField := M.realField; U := M.U; uNonempty := M.uNonempty
  D := M.D; dNonempty := M.dNonempty; divZ := M.divZ; modZ := M.modZ; divR := M.divR
  sym := fun i => FunVal.const (d.sig.funs.get i).args (M.defaultVal (d.sig.funs.get i).ret)
private theorem evalDagPureOp?_ext_sound {d : DagView} (M : Model d.sigExt)
    {acc : Array ValidNodeInfo} {op : NodeOp} {declSort : SmtSort}
    {children : List Nat} {vals : List (DynVal M.R M.U M.D)}
    (hnb : isBinderNodeOp op = false) (htype : checkOpTypingB acc op children declSort = true)
    (hsort : vals.map Sigma.fst =
      children.map fun c => if h : c < acc.size then acc[c].sort else .bool)
    (hnat : ∀ c ∈ children, (if h : c < acc.size then acc[c].natLit? else none) = d.natLitAt? c) :
    ∃ v : M.Val declSort, evalDagPureOp? d M op declSort children vals = some ⟨declSort, v⟩ := by
  rcases evalDagPureOp?_sound (carrierModelOfExt d M) hnb htype hsort hnat with ⟨v, hv⟩
  have heq : evalDagPureOp? d (carrierModelOfExt d M) op declSort children vals =
      evalDagPureOp? d M op declSort children vals := by
    cases op with
    | bvextract =>
      rcases children with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | _⟩⟩⟩ <;> try rfl
      rcases vals with _ | ⟨_, _ | ⟨_, _ | ⟨⟨σ, _⟩, _ | _⟩⟩⟩ <;> try rfl
      all_goals (cases σ <;> rfl)
    | bvZeroExtend | bvSignExtend | bvRepeat | bvRotateLeft | bvRotateRight | intToBv =>
      rcases children with _ | ⟨_, _ | ⟨_, _ | _⟩⟩ <;> try rfl
      rcases vals with _ | ⟨_, _ | ⟨⟨σ, _⟩, _ | _⟩⟩ <;> try rfl
      all_goals (cases σ <;> rfl)
    | _ => rfl
  exact ⟨v, heq ▸ hv⟩
public theorem evalNodeExt?_eq (d : DagView) (M : Model d.sigExt) (i : Nat)
    (env : VarEnv M.R M.U M.D) : d.evalNodeExt? M i env =
      evalDagStepExt? d M i (fun y _ env' => d.evalNodeExt? M y env') env :=
  congrFun (WellFounded.fix_eq Nat.lt_wfRel.wf (evalDagStepExt? d M) i) env
private theorem dynVal_eq_cast_loc {R : Type} {U D : Nat → Type} {σ₁ σ₂ : SmtSort}
    (h : σ₁ = σ₂) (v : Value R U D σ₁) : (⟨σ₁, v⟩ : DynVal R U D) = ⟨σ₂, h ▸ v⟩ := by subst h; rfl
private theorem resolveSortsTotalMode_step (mode : WfMode) (rs : List SortRec)
    (acc : Array SmtSort) : ArrayPrefix acc (resolveSortsTotalMode mode rs acc) ∧
      (resolveSortsTotalMode mode rs acc).size = acc.size + rs.length := by
  induction rs generalizing acc with
  | nil => exact ⟨arrayPrefix_refl acc, by dsimp only [resolveSortsTotalMode]; simp⟩
  | cons r rs ih =>
    rcases ih (acc.push ((resolveSortRecMode? mode acc r).getD .bool)) with ⟨hpfx, hsz⟩
    exact ⟨arrayPrefix_trans (arrayPrefix_push acc _) hpfx,
      by dsimp only [resolveSortsTotalMode]; rw [hsz, Array.size_push, List.length_cons]; omega⟩
private theorem prob_resolvedSortsExt_size (p : Prob) : p.resolvedSortsExt.size = p.sorts.size := by
  simpa [Prob.resolvedSortsExt] using (resolveSortsTotalMode_step .fullDtQuant p.sorts.toList #[]).2
private theorem dag_resolvedSortsExt_size (d : DagView) : d.resolvedSortsExt.size = d.nSorts := by
  unfold DagView.resolvedSortsExt DagView.nSorts
  have h1 := (resolveSortsTotalMode_step .fullDtQuant d.cert.sortsX.toList
    (resolveSortsTotalMode .fullDtQuant d.prob.sorts.toList #[])).2
  have h2 := (resolveSortsTotalMode_step .fullDtQuant d.prob.sorts.toList #[]).2
  simp only [Array.size_empty, Nat.zero_add, Array.length_toList] at h1 h2; omega
private theorem sortOfExt_prob (d : DagView) {sid : Nat} (h : sid < d.prob.sorts.size) :
    d.sortOfExt sid = d.prob.sortOfExt sid := by
  unfold DagView.sortOfExt Prob.sortOfExt DagView.resolvedSortsExt Prob.resolvedSortsExt
  have hlt : sid < (resolveSortsTotalMode .fullDtQuant d.prob.sorts.toList #[]).size := by
    have := prob_resolvedSortsExt_size d.prob; unfold Prob.resolvedSortsExt at this; omega
  rw [(resolveSortsTotalMode_step .fullDtQuant d.cert.sortsX.toList _).1.2 sid hlt,
    Array.getElem?_eq_getElem hlt]
private theorem sigExt_funs_get_eq_symFunSigExt (d : DagView) {k : Nat} (hk : k < d.nSyms) :
    d.sigExt.funs.get ⟨k, by rw [d.sigExt_funs_length]; exact hk⟩ = d.symFunSigExt k := by
  by_cases hp : k < d.prob.syms.size
  · simpa [DagView.symFunSigExt, hp, Prob.sigExt] using
      funs_get_eq_of_take (k := k) d.sigExt_funs_take (by simp [Prob.sigExt]; exact hp)
  · have h2 : k - d.prob.syms.size < d.cert.symsX.size := by unfold DagView.nSyms at hk; omega
    simp only [DagView.symFunSigExt, hp, h2, ↓reduceDIte]
    change (d.prob.syms.toList.map d.prob.symFunSigExt ++ d.cert.symsX.toList.map
      d.certSymFunSigExt)[k]'(by simp [DagView.nSyms] at hk ⊢; exact hk) = _
    rw [List.getElem_append_right (by simp; omega)]; simp
private theorem resolveSortRec?_beq_int (acc : Array SmtSort) (r : SortRec) :
    ((resolveSortRec? acc r).getD .bool == .int) = (r.self.toNat == acc.size &&
      match r.kind with | .int => r.a == 0 && r.b == 0 | _ => false) := by
  unfold resolveSortRec?; by_cases hs : r.self.toNat == acc.size
  · simp only [hs, show (r.self.toNat != acc.size) = false by simp [bne, beq_iff_eq.mp hs],
      Bool.false_eq_true, ↓reduceIte, Bool.true_and]
    cases r.kind <;> dsimp only <;>
      cases hab : (r.a == 0 && r.b == 0) <;> (try rw [hab]) <;>
      repeat (first | rfl | contradiction | simp [beq_eq_false_iff_ne] | split)
  · simp [hs, show (r.self.toNat != acc.size) = true by simp [bne, hs]]
private theorem resolveSortRecMode_full_beq_int (acc : Array SmtSort) (r : SortRec) :
    ((resolveSortRecMode? .fullDtQuant acc r).getD .bool == .int) =
      ((resolveSortRec? acc r).getD .bool == .int) := by
  unfold resolveSortRecMode?; by_cases hne : (r.self.toNat != acc.size) = true
  · unfold resolveSortRec?; simp [hne]
  · simp only [hne, Bool.false_eq_true, ↓reduceIte]; cases hk : r.kind <;> try rfl
    dsimp only; unfold resolveSortRec?; simp only [hne, Bool.false_eq_true, ↓reduceIte, hk]
    by_cases hb : (r.b == 0) = true <;>
      simp [hb, beq_false_of_ne (a := SmtSort.dt r.a.toNat) (b := .int) (by simp),
        beq_false_of_ne (a := SmtSort.bool) (b := .int) (by simp)]
private theorem resolveSortsTotal_int_eq_ext (rs : List SortRec) :
    ∀ (a1 a2 : Array SmtSort), a1.size = a2.size →
      (∀ i (h1 : i < a1.size) (h2 : i < a2.size), (a1[i]'h1 == .int) = (a2[i]'h2 == .int)) →
      ∀ i (h1 : i < (resolveSortsTotal rs a1).size)
          (h2 : i < (resolveSortsTotalMode .fullDtQuant rs a2).size),
        ((resolveSortsTotal rs a1)[i]'h1 == .int) =
          ((resolveSortsTotalMode .fullDtQuant rs a2)[i]'h2 == .int)
  | a1, a2, hsz, hprev, i, h1, h2 => by
    cases rs with
    | nil => exact hprev i h1 h2
    | cons r rest =>
      apply resolveSortsTotal_int_eq_ext rest (a1.push (resolveSortRecTotal a1 r))
        (a2.push ((resolveSortRecMode? .fullDtQuant a2 r).getD .bool)) (by simp [hsz])
      intro j hj1 hj2; rw [Array.size_push] at hj1 hj2; by_cases hlt : j < a1.size
      · rw [Array.getElem_push_lt hlt, Array.getElem_push_lt (by omega)]; exact hprev j hlt _
      · have heq1 : j = a1.size := by omega
        subst heq1; rw [Array.getElem_push_eq, show (a2.push ((resolveSortRecMode? .fullDtQuant
            a2 r).getD .bool))[a1.size] = (resolveSortRecMode? .fullDtQuant a2 r).getD .bool by
          simp [hsz], resolveSortRecMode_full_beq_int, resolveSortRecTotal,
          resolveSortRec?_beq_int, resolveSortRec?_beq_int, hsz]
private theorem sortOf_beq_int_eq_sortOfExt (d : DagView) (sid : Nat) :
    (d.sortOf sid == .int) = (d.sortOfExt sid == .int) := by
  unfold DagView.sortOf DagView.sortOfExt; by_cases hlt : sid < d.nSorts
  · have h1 : sid < d.resolvedSorts.size := by rw [d.resolvedSorts_size]; exact hlt
    have h2 : sid < d.resolvedSortsExt.size := by rw [dag_resolvedSortsExt_size]; exact hlt
    simp only [Array.getElem?_eq_getElem h1, Array.getElem?_eq_getElem h2, Option.getD_some]
    exact resolveSortsTotal_int_eq_ext d.cert.sortsX.toList d.prob.resolvedSorts
      d.prob.resolvedSortsExt (by rw [DagView.prob_resolvedSorts_size, prob_resolvedSortsExt_size])
      (resolveSortsTotal_int_eq_ext d.prob.sorts.toList #[] #[] rfl
        fun _ h => absurd h (Nat.not_lt_zero _)) sid h1 h2
  · rw [Array.getElem?_eq_none (by rw [d.resolvedSorts_size]; omega),
      Array.getElem?_eq_none (by rw [dag_resolvedSortsExt_size]; omega)]
private theorem ite_some_eq {α : Type} {b : Bool} {x y : α}
    (h : (if b then some x else none) = some y) : b = true ∧ x = y := by
  cases b with | true => exact ⟨rfl, Option.some.inj h⟩ | false => cases h
private theorem ite_none_eq {α : Type} {b : Bool} {x : Option α} {y : α}
    (h : (if b then none else x) = some y) : b = false ∧ x = some y := by
  cases b with | true => cases h | false => exact ⟨rfl, h⟩
private theorem dite_none_inv {P : Prop} [Decidable P] {α : Type} {f : P → Option α} {y : α}
    (h : (if hp : P then f hp else none) = some y) : ∃ hp : P, f hp = some y :=
  if hp : P then ⟨hp, by simpa [hp] using h⟩ else by simp [hp] at h
private theorem bind_some_inv {α β : Type} {o : Option α} {f : α → Option β} {y : β}
    (h : (o >>= f) = some y) : ∃ x, o = some x ∧ f x = some y := by
  cases o with | none => cases h | some x => exact ⟨x, rfl, h⟩
private theorem optBindCongr {α β : Type} {o₁ o₂ : Option α} {f₁ f₂ : α → Option β}
    (ho : o₁ = o₂) (hf : ∀ a, f₁ a = f₂ a) : (o₁ >>= f₁) = (o₂ >>= f₂) := by
  subst ho; cases o₁ with | none => rfl | some a => exact hf a
private theorem getElem?_some_lt {α : Type} {a : Array α} {i : Nat} {v : α}
    (h : a[i]? = some v) : i < a.size := Classical.byContradiction fun hge => by
  rw [Array.getElem?_eq_none (Nat.le_of_not_lt hge)] at h; cases h
private theorem nonLit_natLit_cond {ar : ArityCode} (h : ar ≠ .literal) (c : UInt16) {α : Type}
    (e : Option α) : (if (ar != .literal || c != NodeOp.intPos.toUInt16) = true then none else e) =
      none := by
  simp [show (ar != .literal) = true by cases ar <;> first | exact (h rfl).elim | decide]
private abbrev FoldPushSpec {α β : Type} (step : Array β → α → Option β)
    (rs : List α) (acc out : Array β) : Prop :=
  ArrayPrefix acc out ∧ out.size = acc.size + rs.length ∧
  ∀ k (hk : k < rs.length), ∃ pref v, pref.size = acc.size + k ∧
    ArrayPrefix pref out ∧ out[acc.size + k]? = some v ∧ step pref (rs[k]'hk) = some v
private theorem foldPush_inv {α β : Type} (step : Array β → α → Option β)
    (loop : List α → Array β → Option (Array β)) (hnil : ∀ a, loop [] a = some a)
    (hcons : ∀ r rs a, loop (r :: rs) a =
      match step a r with | none => none | some v => loop rs (a.push v)) :
    ∀ (rs : List α) (acc out : Array β), loop rs acc = some out → FoldPushSpec step rs acc out
  | [], acc, out, h => by
    rw [hnil] at h; cases Option.some.inj h
    exact ⟨arrayPrefix_refl acc, by simp, fun _ hk => absurd hk (Nat.not_lt_zero _)⟩
  | r :: rs, acc, out, h => by
    rw [hcons] at h
    cases hr : step acc r with
    | none => simp [hr] at h
    | some v =>
      simp only [hr] at h
      rcases foldPush_inv step loop hnil hcons rs (acc.push v) out h with ⟨hp1, hsz, hitems⟩
      have hpfx := arrayPrefix_trans (arrayPrefix_push acc v) hp1
      refine ⟨hpfx, by rw [hsz, Array.size_push, List.length_cons]; omega, fun k hk => ?_⟩
      cases k with
      | zero =>
        have hget := hp1.2 acc.size (by rw [Array.size_push]; omega)
        rw [Array.getElem_push_eq] at hget; exact ⟨acc, v, by omega, hpfx, by simpa using hget, hr⟩
      | succ k' =>
        rcases hitems k' (Nat.lt_of_succ_lt_succ hk) with ⟨pref, v', hpsz, hppfx, hget', hr'⟩
        rw [Array.size_push] at hpsz hget'
        exact ⟨pref, v', by omega, hppfx,
          by simpa [Nat.add_assoc, Nat.add_comm 1 k'] using hget', hr'⟩
private theorem resolveSortTableMode?_full_inv :
    ∀ (rs : List SortRec) (acc out : Array SmtSort),
      resolveSortTableMode? .fullDtQuant rs acc = some out →
      out = resolveSortsTotalMode .fullDtQuant rs acc ∧
      ArrayPrefix acc out ∧ out.size = acc.size + rs.length
  | [], acc, out, h => by
    cases Option.some.inj h; exact ⟨rfl, arrayPrefix_refl acc, by simp⟩
  | r :: rs, acc, out, h => by
    unfold resolveSortTableMode? at h
    cases hr : resolveSortRecMode? .fullDtQuant acc r with
    | none => simp [hr] at h
    | some s =>
      simp only [hr] at h
      rcases resolveSortTableMode?_full_inv rs (acc.push s) out h with ⟨heq, hp1, hsz⟩
      exact ⟨by unfold resolveSortsTotalMode; rw [hr]; exact heq,
        arrayPrefix_trans (arrayPrefix_push acc s) hp1,
        by rw [hsz, Array.size_push, List.length_cons]; omega⟩
private theorem resolveSymTableMode?_full_inv (pool : Array UInt32) (sorts : Array SmtSort) :
    ∀ rs acc out, resolveSymTableMode? .fullDtQuant pool sorts rs acc = some out →
      FoldPushSpec (resolveSymRecMode? .fullDtQuant pool sorts) rs acc out :=
  foldPush_inv (resolveSymRecMode? .fullDtQuant pool sorts)
    (fun rs a => resolveSymTableMode? .fullDtQuant pool sorts rs a) (fun _ => rfl)
    fun r _ a => by
      rw [resolveSymTableMode?]; cases resolveSymRecMode? .fullDtQuant pool sorts a r <;> rfl
private theorem validateNodeTableMode?_full_inv (pool : Array UInt32) (lits : Array UInt64)
    (sorts : Array SmtSort) (syms : Array (SymKind × FunSig)) (symRecs : Array SymRec) :
    ∀ rs acc out, validateNodeTableMode? .fullDtQuant pool lits sorts syms symRecs rs acc =
      some out → FoldPushSpec (validateNodeRecMode? .fullDtQuant pool lits sorts syms symRecs)
        rs acc out :=
  foldPush_inv (validateNodeRecMode? .fullDtQuant pool lits sorts syms symRecs)
    (fun rs a => validateNodeTableMode? .fullDtQuant pool lits sorts syms symRecs rs a)
    (fun _ => rfl) fun r _ a => by
      rw [validateNodeTableMode?]
      cases validateNodeRecMode? .fullDtQuant pool lits sorts syms symRecs a r <;> rfl
private theorem resolveSymRecMode?_full_inv {localPool : Array UInt32} {sorts : Array SmtSort}
    {acc : Array (SymKind × FunSig)} {r : SymRec} {entry : SymKind × FunSig}
    (h : resolveSymRecMode? .fullDtQuant localPool sorts acc r = some entry) :
    (r.kind = .varSym → r.arity = 0) ∧ r.retSort.toNat < sorts.size ∧
    entry.1 = r.kind ∧ entry.2.args.length = r.arity.toNat ∧
    entry.2.args = ((List.range r.arity.toNat).map fun j =>
      (sorts[((localPool[r.argPoolOff.toNat + j]?).getD 0).toNat]?).getD .bool) ∧
    (∀ hret : r.retSort.toNat < sorts.size, entry.2.ret = sorts[r.retSort.toNat]) := by
  unfold resolveSymRecMode? at h; dsimp only at h
  rcases ite_none_eq h with ⟨_, h⟩; rcases ite_none_eq h with ⟨hbad2, h⟩
  rcases dite_none_inv h with ⟨hret, h⟩
  by_cases hpool : r.argPoolOff.toNat + r.arity.toNat ≤ localPool.size
  · simp only [hpool, ↓reduceIte] at h
    cases hps : resolvePoolSorts? localPool sorts r.argPoolOff.toNat r.arity.toNat with
    | none => simp [hps] at h
    | some argSorts =>
      simp only [hps, Option.some.injEq] at h; subst h
      rcases resolvePoolSorts?_spec localPool sorts r.arity.toNat r.argPoolOff.toNat argSorts hps
        with ⟨hlen, _, hmap⟩
      refine ⟨fun hvk => ?_, hret, rfl, hlen, hmap, fun _ => rfl⟩; rw [hvk] at hbad2
      by_cases ha0 : (r.arity == 0) = true
      · exact beq_iff_eq.mp ha0
      · simp [bne, ha0, show (SymKind.varSym == SymKind.varSym) = true from rfl] at hbad2
  · simp [hpool] at h
@[expose] public def ExtNodeSpec (pool : Array UInt32) (sorts : Array SmtSort)
    (syms : Array (SymKind × FunSig)) (acc : Array ValidNodeInfo) (r : NodeRec) (op : NodeOp) :
    Prop :=
  match r.ar with
  | .symRef => (op != .symRef || r.a1 != 0) = false ∧
    ∃ hSym : r.a0.toNat < syms.size, (syms[r.a0.toNat]'hSym).2.args = [] ∧
      ∀ hs : r.sortId.toNat < sorts.size, (syms[r.a0.toNat]'hSym).2.ret = sorts[r.sortId.toNat]
  | .symApp =>
    (op != .symApp || decide (r.a1.toNat < 2) ||
      decide (r.a0.toNat + r.a1.toNat > pool.size)) = false ∧
    ∃ (hOff : r.a0.toNat < pool.size) (hSym : (pool[r.a0.toNat]'hOff).toNat < syms.size)
      (argIds : List Nat),
      (∀ hs : r.sortId.toNat < sorts.size,
        (syms[(pool[r.a0.toNat]'hOff).toNat]'hSym).2.ret = sorts[r.sortId.toNat]) ∧
      extractPoolChildren? pool acc.size (r.a0.toNat + 1) (r.a1.toNat - 1) = some argIds ∧
      symAppArgsMatchB acc argIds (syms[(pool[r.a0.toNat]'hOff).toNat]'hSym).2.args = true
  | .inline2 => (op == .dtTester) = true → r.a0.toNat < syms.size ∧
    ∃ (hScrut : r.a1.toNat < acc.size) (dtId : Nat), (acc[r.a1.toNat]'hScrut).sort = .dt dtId ∧
      ∀ hs : r.sortId.toNat < sorts.size, SmtSort.bool = sorts[r.sortId.toNat]
  | .pooled => (op == .dtUpdater) = true →
    (r.a1.toNat != 3 || decide (r.a0.toNat + 3 > pool.size)) = false ∧
    ∃ (h0 : r.a0.toNat + 2 < pool.size) (hSP : pool[r.a0.toNat + 1].toNat < acc.size) (dtId : Nat),
      pool[r.a0.toNat + 2].toNat < acc.size ∧
      (acc[pool[r.a0.toNat + 1].toNat]'hSP).sort = .dt dtId ∧
      ∀ hs : r.sortId.toNat < sorts.size, sorts[r.sortId.toNat] = .dt dtId
  | _ => True
@[expose] public def NodeRecFullMeta (localPool : Array UInt32) (localLits : Array UInt64)
    (sorts : Array SmtSort) (syms : Array (SymKind × FunSig)) (acc : Array ValidNodeInfo)
    (r : NodeRec) (info : ValidNodeInfo) : Prop :=
  ∃ (hs : r.sortId.toNat < sorts.size) (op : NodeOp),
    NodeOp.ofUInt16? r.op = some op ∧ info.sort = sorts[r.sortId.toNat]'hs ∧
    info.natLit? = (if r.ar != .literal || r.op != NodeOp.intPos.toUInt16 then none
      else if sorts[r.sortId.toNat]'hs != .int || r.a0.toNat + r.a1.toNat > localLits.size then none
      else match extractLitLimbs? localLits r.a0.toNat r.a1.toNat with
        | some limbs => if nonZeroTopLimbB limbs then some (limbsToNat limbs) else none
        | none => none) ∧
    (∀ vid, info.varSymId? = some vid → r.ar = .symRef ∧ r.op = NodeOp.symRef.toUInt16 ∧
      r.a1 = 0 ∧ r.a0.toNat = vid ∧ vid < syms.size ∧
      ∀ hv : vid < syms.size, (syms[vid]'hv).1 = .varSym) ∧
    (¬ (r.ar = .inline2 ∧ r.op = NodeOp.dtTester.toUInt16) →
     ¬ (r.ar = .pooled ∧ r.op = NodeOp.dtUpdater.toUInt16) → r.ar ≠ .symRef → r.ar ≠ .symApp →
     validateNodeRec? localPool localLits sorts syms acc r = some info) ∧
    ExtNodeSpec localPool sorts syms acc r op
private theorem nodeRecFullMeta_of_qf {localPool : Array UInt32} {localLits : Array UInt64}
    {sorts : Array SmtSort} {syms : Array (SymKind × FunSig)} {acc : Array ValidNodeInfo}
    {r : NodeRec} {op : NodeOp} {info : ValidNodeInfo} (hop : NodeOp.ofUInt16? r.op = some op)
    (hext : ExtNodeSpec localPool sorts syms acc r op)
    (hv0 : validateNodeRec? localPool localLits sorts syms acc r = some info) :
    NodeRecFullMeta localPool localLits sorts syms acc r info := by
  rcases validateNodeRec?_inv hv0 with ⟨hs, ⟨_, hop'⟩, hsort, hnat, _, _, hvar⟩
  cases Option.some.inj (hop'.symm.trans hop)
  exact ⟨hs, op, hop, hsort hs, hnat hs, fun vid hv =>
    ⟨(hvar vid hv).1, (hvar vid hv).2.1, (hvar vid hv).2.2.1, (hvar vid hv).2.2.2.1,
      (hvar vid hv).2.2.2.2.1, fun hlt => ((hvar vid hv).2.2.2.2.2 hlt).1⟩,
    fun _ _ _ _ => hv0, hext⟩
public theorem validateNodeRecMode?_full_meta {localPool : Array UInt32}
    {localLits : Array UInt64}
    {sorts : Array SmtSort} {syms : Array (SymKind × FunSig)} {symRecs : Array SymRec}
    {acc : Array ValidNodeInfo} {r : NodeRec} {info : ValidNodeInfo}
    (h : validateNodeRecMode? .fullDtQuant localPool localLits sorts syms symRecs acc r =
      some info) : NodeRecFullMeta localPool localLits sorts syms acc r info := by
  have h1 := h; unfold validateNodeRecMode? at h1
  rcases dite_none_inv h1 with ⟨hs, h1⟩; rcases bind_some_inv h1 with ⟨op, hop, h1⟩
  have hopCode := toUInt16_of_nodeOpOfUInt16? hop
  cases har : r.ar with
  | inline0 | inline1 | literal =>
    simp only [har] at h1
    exact nodeRecFullMeta_of_qf hop (by dsimp only [ExtNodeSpec]; rw [har]; trivial) h1
  | symRef =>
    simp only [har] at h1; rcases ite_none_eq h1 with ⟨hbad, h1⟩
    have hbadP := Bool.or_eq_false_iff.mp hbad
    have hopS : op = .symRef := beq_iff_eq.mp (by simpa [bne] using hbadP.1)
    have ha1 : r.a1 = 0 := Classical.byContradiction fun hne => by
      rw [bne_iff_ne.mpr hne] at hbadP; cases hbadP.2
    rcases dite_none_inv h1 with ⟨hSym, h1⟩; rcases ite_some_eq h1 with ⟨hc, hinfo⟩; subst hinfo
    simp only [Bool.and_eq_true, List.isEmpty_iff, beq_iff_eq] at hc
    refine ⟨hs, op, hop, rfl, (nonLit_natLit_cond (by rw [har]; decide) _ _).symm,
      fun vid hvid => ?_, fun _ _ hnoSR _ => (hnoSR har).elim,
      by dsimp only [ExtNodeSpec]; rw [har]; exact ⟨hbad, hSym, hc.1.2, fun _ => hc.2⟩⟩
    dsimp only at hvid; rcases ite_some_eq hvid with ⟨hvk, rfl⟩
    exact ⟨har, by rw [← hopCode, hopS], ha1, rfl, hSym, fun _ => (symKind_beq_iff _ _).mp hvk⟩
  | symApp =>
    simp only [har] at h1; rcases ite_none_eq h1 with ⟨hbad, h1⟩
    rcases dite_none_inv h1 with ⟨hOff, h1⟩; rcases dite_none_inv h1 with ⟨hSym, h1⟩
    rcases ite_none_eq h1 with ⟨hchk, h1⟩; rcases bind_some_inv h1 with ⟨argIds, hpc, h1⟩
    rcases ite_some_eq h1 with ⟨hm, hinfo⟩; subst hinfo
    have hret : syms[localPool[r.a0.toNat].toNat].2.ret = sorts[r.sortId.toNat] := by
      by_cases he : syms[localPool[r.a0.toNat].toNat].2.ret == sorts[r.sortId.toNat]
      · exact beq_iff_eq.mp he
      · exfalso; apply Bool.false_ne_true; rw [← hchk]; simp [bne, he]
    exact ⟨hs, op, hop, rfl, (nonLit_natLit_cond (by rw [har]; decide) _ _).symm,
      (by intro _ hv; cases hv), fun _ _ _ hnoSA => (hnoSA har).elim,
      by dsimp only [ExtNodeSpec]; rw [har]
         exact ⟨hbad, hOff, hSym, argIds, fun _ => hret, hpc, hm⟩⟩
  | inline2 =>
    by_cases hdtT : op == .dtTester
    · simp only [har, hdtT, ↓reduceIte] at h1
      have hopT : op = .dtTester := beq_iff_eq.mp hdtT
      rcases dite_none_inv h1 with ⟨hScrut, h1⟩
      cases hsy : syms[r.a0.toNat]? with
      | none => rw [hsy] at h1; cases h1
      | some syPair =>
        rcases syPair with ⟨sk, _⟩; cases sk <;> try (rw [hsy] at h1; cases h1)
        cases hscrS : acc[r.a1.toNat].sort with
        | dt dtId =>
          rw [hsy, hscrS] at h1; rcases ite_some_eq h1 with ⟨hc, hinfo⟩; subst hinfo
          simp only [Bool.and_eq_true, beq_iff_eq] at hc
          exact ⟨hs, op, hop, hc.2.symm, (nonLit_natLit_cond (by rw [har]; decide) _ _).symm,
            (by intro _ hv; cases hv), fun hnoT _ _ _ => (hnoT ⟨har, by rw [← hopCode, hopT]⟩).elim,
            by dsimp only [ExtNodeSpec]; rw [har]
               exact fun _ => ⟨getElem?_some_lt hsy, hScrut, dtId, hscrS, fun _ => hc.2.symm⟩⟩
        | _ => rw [hsy, hscrS] at h1; cases h1
    · simp only [har, hdtT, Bool.false_eq_true, ↓reduceIte] at h1
      exact nodeRecFullMeta_of_qf hop
        (by dsimp only [ExtNodeSpec]; rw [har]; intro ht; exact absurd ht hdtT) h1
  | pooled =>
    by_cases hdtU : op == .dtUpdater
    · simp only [har, hdtU, ↓reduceIte] at h1
      have hopU : op = .dtUpdater := beq_iff_eq.mp hdtU
      rcases ite_none_eq h1 with ⟨hbad, h1⟩; rcases dite_none_inv h1 with ⟨h0, h1⟩
      rcases dite_none_inv h1 with ⟨hSP, h1⟩; rcases dite_none_inv h1 with ⟨hVP, h1⟩
      cases hsy : syms[localPool[r.a0.toNat].toNat]? with
      | none => rw [hsy] at h1; cases h1
      | some syPair =>
        rcases syPair with ⟨sk, _⟩; cases sk <;> try (rw [hsy] at h1; cases h1)
        cases hscrS : acc[localPool[r.a0.toNat + 1].toNat].sort with
        | dt dtId =>
          rw [hsy, hscrS] at h1; rcases ite_some_eq h1 with ⟨hc, hinfo⟩; subst hinfo
          simp only [Bool.and_eq_true, beq_iff_eq] at hc
          exact ⟨hs, op, hop, rfl, (nonLit_natLit_cond (by rw [har]; decide) _ _).symm,
            (by intro _ hv; cases hv), fun _ hnoU _ _ => (hnoU ⟨har, by rw [← hopCode, hopU]⟩).elim,
            by dsimp only [ExtNodeSpec]; rw [har]
               exact fun _ => ⟨hbad, h0, hSP, dtId, hVP, hscrS, fun _ => hc.2⟩⟩
        | _ => rw [hsy, hscrS] at h1; cases h1
    · simp only [har, hdtU, Bool.false_eq_true, ↓reduceIte] at h1
      exact nodeRecFullMeta_of_qf hop
        (by dsimp only [ExtNodeSpec]; rw [har]; intro hu; exact absurd hu hdtU) h1
private theorem validateProbTablesMode?_full_inv {p : Prob} {pSorts : Array SmtSort}
    {pSyms : Array (SymKind × FunSig)} {pNodes : Array ValidNodeInfo}
    (hvp : validateProbTablesMode? .fullDtQuant p = some (pSorts, pSyms, pNodes)) :
    p.WellFramed ∧ resolveSortTableMode? .fullDtQuant p.sorts.toList #[] = some pSorts ∧
    resolveSymTableMode? .fullDtQuant p.pool pSorts p.syms.toList #[] = some pSyms ∧
    dtDeclsWfWithTablesB pSorts pSyms p.dt = true ∧
    validateNodeTableMode? .fullDtQuant p.pool p.lits pSorts pSyms p.syms p.nodes.toList #[] =
      some pNodes := by
  unfold validateProbTablesMode? at hvp
  rcases ite_none_eq hvp with ⟨hpWfN, hvp⟩; rcases bind_some_inv hvp with ⟨sArr, hs, hvp⟩
  rcases bind_some_inv hvp with ⟨syArr, hsy, hvp⟩; rcases ite_none_eq hvp with ⟨hdtN, hvp⟩
  rcases bind_some_inv hvp with ⟨nArr, hn, hvp⟩; rcases ite_some_eq hvp with ⟨_, heq⟩; cases heq
  exact ⟨show p.wellFramedB = true by simpa using hpWfN, hs, hsy, by simpa using hdtN, hn⟩
section FullTables
variable {d : DagView} {allSorts : Array SmtSort} {allSyms : Array (SymKind × FunSig)}
  {allNodes : Array ValidNodeInfo}
public theorem validateDagTablesMode?_full_decomp
    (hvt : validateDagTablesMode? .fullDtQuant d = some (allSorts, allSyms, allNodes)) :
    d.prob.WellFramed ∧ d.cert.WellFramed ∧ allSorts = d.resolvedSortsExt ∧
    allSorts.size = d.nSorts ∧ allSyms.size = d.nSyms ∧ allNodes.size = d.nNodes ∧
    ∃ pSorts pSyms pNodes, pSorts = d.prob.resolvedSortsExt ∧
      pSorts.size = d.prob.sorts.size ∧ pSyms.size = d.prob.syms.size ∧
      pNodes.size = d.prob.nodes.size ∧
      ArrayPrefix pSorts allSorts ∧ ArrayPrefix pSyms allSyms ∧ ArrayPrefix pNodes allNodes ∧
      validateProbTablesMode? .fullDtQuant d.prob = some (pSorts, pSyms, pNodes) ∧
      resolveSortTableMode? .fullDtQuant d.prob.sorts.toList #[] = some pSorts ∧
      resolveSymTableMode? .fullDtQuant d.prob.pool pSorts d.prob.syms.toList #[] = some pSyms ∧
      validateNodeTableMode? .fullDtQuant d.prob.pool d.prob.lits pSorts pSyms d.prob.syms
        d.prob.nodes.toList #[] = some pNodes ∧
      resolveSortTableMode? .fullDtQuant d.cert.sortsX.toList pSorts = some allSorts ∧
      resolveSymTableMode? .fullDtQuant d.cert.poolX allSorts d.cert.symsX.toList pSyms =
        some allSyms ∧
      validateNodeTableMode? .fullDtQuant d.cert.poolX d.cert.litsX allSorts allSyms
        (d.prob.syms ++ d.cert.symsX) d.cert.nodesX.toList pNodes = some allNodes := by
  unfold validateDagTablesMode? at hvt; rcases ite_none_eq hvt with ⟨hcWfN, hvt⟩
  rcases bind_some_inv hvt with ⟨⟨pSorts, pSyms, pNodes⟩, hvp, hvt⟩
  rcases bind_some_inv hvt with ⟨_, hsC, hvt⟩; rcases bind_some_inv hvt with ⟨_, hsyC, hvt⟩
  rcases bind_some_inv hvt with ⟨_, hnC, hvt⟩; cases Option.some.inj hvt
  rcases validateProbTablesMode?_full_inv hvp with ⟨hpWf, hsP, hsyP, _, hnP⟩
  rcases resolveSortTableMode?_full_inv _ _ _ hsP with ⟨hpSExt, _, hpSSz⟩
  rcases resolveSortTableMode?_full_inv _ _ _ hsC with ⟨haSExt, hpfxS, haSSz⟩
  have hpSySz := (resolveSymTableMode?_full_inv _ _ _ _ _ hsyP).2.1
  rcases resolveSymTableMode?_full_inv _ _ _ _ _ hsyC with ⟨hpfxSy, haSySz, _⟩
  have hpNSz := (validateNodeTableMode?_full_inv _ _ _ _ _ _ _ _ hnP).2.1
  rcases validateNodeTableMode?_full_inv _ _ _ _ _ _ _ _ hnC with ⟨hpfxN, haNSz, _⟩
  simp only [Array.size_empty, Nat.zero_add, Array.length_toList]
    at hpSSz hpSySz hpNSz haSSz haSySz haNSz
  exact ⟨hpWf, show d.cert.wellFramedB = true by simpa using hcWfN, by rw [haSExt, hpSExt]; rfl,
    by unfold DagView.nSorts; omega, by unfold DagView.nSyms; omega,
    by unfold DagView.nNodes; omega, pSorts, pSyms, pNodes, hpSExt, hpSSz, hpSySz, hpNSz,
    hpfxS, hpfxSy, hpfxN, hvp, hsP, hsyP, hnP, hsC, hsyC, hnC⟩
public theorem allSyms_full_spec
    (hvt : validateDagTablesMode? .fullDtQuant d = some (allSorts, allSyms, allNodes))
    {symId : Nat} (hsym : symId < d.nSyms) :
    ∃ sym : SymRec, d.symRec? symId = some sym ∧
      allSyms[symId]? = some (sym.kind, d.symFunSigExt symId) ∧
      (d.sigExt.funs.get ⟨symId, by rw [d.sigExt_funs_length]; exact hsym⟩) =
        d.symFunSigExt symId ∧ (sym.kind = .varSym → sym.arity = 0) ∧
      (d.symFunSigExt symId).args.length = sym.arity.toNat := by
  rcases validateDagTablesMode?_full_decomp hvt with ⟨_, _, haSExt, _, _, _,
    pSorts, pSyms, _, hpSExt, _, hpSySz, _, _, hpfxSy, _, _, _, hsyP, _, _, hsyC, _⟩
  suffices ∃ (sym : SymRec) (pool : Array UInt32) (sorts : Array SmtSort)
      (pref : Array (SymKind × FunSig)) (entry : SymKind × FunSig),
      d.symRec? symId = some sym ∧ allSyms[symId]? = some entry ∧
      resolveSymRecMode? .fullDtQuant pool sorts pref sym = some entry ∧
      d.symFunSigExt symId = FunSig.mk
        ((List.range sym.arity.toNat).map fun j =>
          (sorts[((pool[sym.argPoolOff.toNat + j]?).getD 0).toNat]?).getD .bool)
        ((sorts[sym.retSort.toNat]?).getD .bool) by
    rcases this with ⟨sym, pool, sorts, pref, ⟨ek, eargs, eret⟩, hsr, hget, hrec, hfs⟩
    rcases resolveSymRecMode?_full_inv hrec with ⟨hvar0, hret, hkEq, hlen, hargs, hretEq⟩
    dsimp only at hkEq hlen hargs hretEq
    have hfsEq : ({ args := eargs, ret := eret } : FunSig) = d.symFunSigExt symId := by
      rw [hfs, hargs, hretEq hret, Array.getElem?_eq_getElem hret, Option.getD_some]
    rw [hkEq, hfsEq] at hget
    exact ⟨sym, hsr, hget, sigExt_funs_get_eq_symFunSigExt d hsym, hvar0, by rwa [← hfsEq]⟩
  by_cases hp : symId < d.prob.syms.size
  · rcases (resolveSymTableMode?_full_inv _ _ _ _ _ hsyP).2.2 symId (by simpa using hp) with
      ⟨pref, entry, _, _, hgetP, hrec⟩
    simp only [Array.size_empty, Nat.zero_add, Array.getElem_toList] at hgetP hrec
    have hpLt : symId < pSyms.size := by omega
    rw [Array.getElem?_eq_getElem hpLt] at hgetP
    exact ⟨d.prob.syms[symId], d.prob.pool, pSorts, pref, entry, d.symRec?_prob hp,
      by rw [← Option.some.inj hgetP]; exact hpfxSy.2 symId hpLt, hrec,
      by simp only [DagView.symFunSigExt, hp, ↓reduceDIte]; unfold Prob.symFunSigExt
         dsimp only; rw [← hpSExt]⟩
  · have hltX : symId - d.prob.syms.size < d.cert.symsX.size := by
      unfold DagView.nSyms at hsym; omega
    rcases (resolveSymTableMode?_full_inv _ _ _ _ _ hsyC).2.2 (symId - d.prob.syms.size)
      (by simpa using hltX) with ⟨pref, entry, _, _, hgetAll, hrec⟩
    rw [hpSySz, show d.prob.syms.size + (symId - d.prob.syms.size) = symId by omega] at hgetAll
    rw [Array.getElem_toList] at hrec
    exact ⟨d.cert.symsX[symId - d.prob.syms.size], d.cert.poolX, allSorts, pref, entry,
      d.symRec?_cert (Nat.le_of_not_lt hp) hsym, hgetAll, hrec,
      by simp only [DagView.symFunSigExt, hp, hltX, ↓reduceDIte]
         unfold DagView.certSymFunSigExt; dsimp only; rw [← haSExt]⟩
public theorem allNodes_full_local_spec
    (hvt : validateDagTablesMode? .fullDtQuant d = some (allSorts, allSyms, allNodes))
    {nid : Nat} (hnid : nid < d.nNodes) :
    ∃ (r : NodeRec) (info : ValidNodeInfo) (locSorts : Array SmtSort)
      (locSyms : Array (SymKind × FunSig)) (locSymRecs : Array SymRec) (pref : Array ValidNodeInfo),
      d.nodeRec? nid = some r ∧ allNodes[nid]? = some info ∧
      info.sort = d.nodeSortExt nid ∧ info.natLit? = d.natLitAt? nid ∧
      pref.size = nid ∧ ArrayPrefix pref allNodes ∧ ArrayPrefix locSyms allSyms ∧
      (∀ (h : r.sortId.toNat < locSorts.size), locSorts[r.sortId.toNat] = d.nodeSortExt nid) ∧
      validateNodeRecMode? .fullDtQuant (d.poolForNode nid) (d.litsForNode nid)
        locSorts locSyms locSymRecs pref r = some info := by
  rcases validateDagTablesMode?_full_decomp hvt with ⟨_, _, haSExt, _, _, _,
    pSorts, pSyms, pNodes, _, _, _, hpNSz, hpfxS, hpfxSy, hpfxN, _, _, _, hnP, _, _, hnC⟩
  suffices ∃ (r : NodeRec) (info : ValidNodeInfo) (lS : Array SmtSort)
      (lSy : Array (SymKind × FunSig)) (lSr : Array SymRec) (pf : Array ValidNodeInfo),
      d.nodeRec? nid = some r ∧ allNodes[nid]? = some info ∧ pf.size = nid ∧
      ArrayPrefix pf allNodes ∧ ArrayPrefix lSy allSyms ∧ ArrayPrefix lS allSorts ∧
      validateNodeRecMode? .fullDtQuant (d.poolForNode nid) (d.litsForNode nid)
        lS lSy lSr pf r = some info by
    rcases this with ⟨r, info, lS, lSy, lSr, pf, hr, hget, hpsz, hppfx, hpfxLSy, hpfxLS, hrec⟩
    rcases validateNodeRecMode?_full_meta hrec with ⟨hs, _, _, hinfoS, hinfoNat, _, _⟩
    have hsidAll : r.sortId.toNat < allSorts.size := Nat.lt_of_lt_of_le hs hpfxLS.1
    have hlEq : lS[r.sortId.toNat]'hs = d.nodeSortExt nid := by
      have h1 := hpfxLS.2 r.sortId.toNat hs; rw [Array.getElem?_eq_getElem hsidAll] at h1
      unfold DagView.nodeSortExt DagView.sortOfExt; rw [hr]; dsimp only
      rw [← haSExt, Array.getElem?_eq_getElem hsidAll, Option.getD_some]
      exact (Option.some.inj h1).symm
    refine ⟨r, info, lS, lSy, lSr, pf, hr, hget, hinfoS.trans hlEq, ?_,
      hpsz, hppfx, hpfxLSy, fun _ => hlEq, hrec⟩
    rw [hinfoNat]; unfold DagView.natLitAt?; simp only [hr, Bind.bind, Option.bind]
    have h1 : lS[r.sortId.toNat]'hs = d.sortOfExt r.sortId.toNat := by
      unfold DagView.nodeSortExt at hlEq; rw [hr] at hlEq; exact hlEq
    rw [show (lS[r.sortId.toNat]'hs != .int) = (d.sortOf r.sortId.toNat != .int) by
      rw [h1]; simp [bne, sortOf_beq_int_eq_sortOfExt d r.sortId.toNat]]
    cases (r.ar != .literal || r.op != NodeOp.intPos.toUInt16) <;> try rfl
    cases (d.sortOf r.sortId.toNat != .int ||
      decide (r.a0.toNat + r.a1.toNat > (d.litsForNode nid).size)) <;> try rfl
    cases extractLitLimbs? (d.litsForNode nid) r.a0.toNat r.a1.toNat <;> rfl
  by_cases hp : nid < d.prob.nodes.size
  · rcases (validateNodeTableMode?_full_inv _ _ _ _ _ _ _ _ hnP).2.2 nid (by simpa using hp) with
      ⟨pref, info, hpsz, hppfx, hgetP, hrec⟩
    simp only [Array.size_empty, Nat.zero_add, Array.getElem_toList] at hpsz hgetP hrec
    rw [← d.poolForNode_prob hp, ← d.litsForNode_prob hp] at hrec
    have hpLt : nid < pNodes.size := by omega
    rw [Array.getElem?_eq_getElem hpLt] at hgetP
    exact ⟨d.prob.nodes[nid], info, pSorts, pSyms, d.prob.syms, pref, d.nodeRec?_prob hp,
      by rw [← Option.some.inj hgetP]; exact hpfxN.2 nid hpLt,
      hpsz, arrayPrefix_trans hppfx hpfxN, hpfxSy, hpfxS, hrec⟩
  · have hge := Nat.le_of_not_lt hp
    have hltX : nid - d.prob.nodes.size < d.cert.nodesX.size := by
      unfold DagView.nNodes at hnid; omega
    rcases (validateNodeTableMode?_full_inv _ _ _ _ _ _ _ _ hnC).2.2 (nid - d.prob.nodes.size)
      (by simpa using hltX) with ⟨pref, info, hpsz, hppfx, hgetAll, hrec⟩
    rw [hpNSz, show d.prob.nodes.size + (nid - d.prob.nodes.size) = nid by omega] at hpsz hgetAll
    rw [Array.getElem_toList, ← d.poolForNode_cert hge, ← d.litsForNode_cert hge] at hrec
    exact ⟨d.cert.nodesX[nid - d.prob.nodes.size], info, allSorts, allSyms,
      d.prob.syms ++ d.cert.symsX, pref, d.nodeRec?_cert hge hnid, hgetAll,
      hpsz, hppfx, arrayPrefix_refl allSyms, arrayPrefix_refl allSorts, hrec⟩
private theorem resolveBinderVarsExt?_of_strictBinders
    (hvt : validateDagTablesMode? .fullDtQuant d = some (allSorts, allSyms, allNodes))
    (hsb : d.StrictBinders) {pref : Array ValidNodeInfo} (hpfx : ArrayPrefix pref allNodes) :
    ∀ {vs : List Nat}, allVarSymNodesB pref vs = true →
      ∃ vars : List (Nat × SmtSort), d.resolveBinderVarsExt? vs = some vars
  | [], _ => ⟨[], rfl⟩
  | v :: vs, h => by
    unfold allVarSymNodesB at h
    by_cases hv : v < pref.size; rotate_left; · simp [hv] at h
    simp only [hv, ↓reduceDIte, Bool.and_eq_true] at h
    rcases validateDagTablesMode?_full_decomp hvt with ⟨_, _, _, _, haSySz, haNSz, _⟩
    have hvAll : v < allNodes.size := Nat.lt_of_lt_of_le hv hpfx.1
    have hvsAll : allNodes[v].varSymId?.isSome = true := by
      rw [Option.some.inj ((Array.getElem?_eq_getElem hvAll).symm.trans (hpfx.2 v hv))]; exact h.1
    rcases allNodes_full_local_spec hvt (by omega : v < d.nNodes) with
      ⟨r, _, _, locSyms, _, _, hr, hgetAll, _, _, _, _, hpfxSy, _, hrec⟩
    cases Option.some.inj (hgetAll.symm.trans (Array.getElem?_eq_getElem hvAll))
    rcases Option.isSome_iff_exists.mp hvsAll with ⟨vid, hvid⟩
    rcases validateNodeRecMode?_full_meta hrec with ⟨_, _, _, _, _, hvarMeta, _⟩
    rcases hvarMeta vid hvid with ⟨har, hrop, ha1, ha0, hvidLt, hsymProps⟩
    rcases allSyms_full_spec hvt (by have := hpfxSy.1; omega : vid < d.nSyms) with
      ⟨sym, hsymRec, hallSy, _, hvar0, _⟩
    have hlocEq := Option.some.inj ((hpfxSy.2 vid hvidLt).symm.trans hallSy)
    have hsymKind : sym.kind = .varSym := by
      simpa [hsymProps hvidLt] using (congrArg Prod.fst hlocEq).symm
    have hsymRec' : d.symRec? r.a0.toNat = some sym := by rwa [ha0]
    have hpair : d.varBinderAtExt? v = some (r.a0.toNat, d.sortOfExt r.sortId.toNat) := by
      simp [DagView.varBinderAtExt?, hr, show (r.ar != .symRef) = false by rw [har]; decide,
        hsymRec', show (sym.kind == .varSym) = true by rw [hsymKind]; decide, hrop, ha1,
        hvar0 hsymKind, d.strictBinders_node hsb hr har hsymRec' hsymKind, Bind.bind, Option.bind]
    rcases resolveBinderVarsExt?_of_strictBinders hvt hsb hpfx h.2 with ⟨rest, hrest⟩
    exact ⟨(r.a0.toNat, d.sortOfExt r.sortId.toNat) :: rest, by
      unfold DagView.resolveBinderVarsExt?; simp [hpair, hrest, Bind.bind, Option.bind]⟩
public theorem evalNodeExt?_some_of_validate
    (hvt : validateDagTablesMode? .fullDtQuant d = some (allSorts, allSyms, allNodes))
    (hsb : d.StrictBinders) (M : Model d.sigExt) :
    ∀ {i : Nat}, i < d.nNodes → ∀ (env : VarEnv M.R M.U M.D),
      (∃ v : M.Val (d.nodeSortExt i), d.evalNodeExt? M i env = some ⟨d.nodeSortExt i, v⟩) ∧
      d.evalNodeExt? M i env = some ⟨d.nodeSortExt i, d.evalValExt M i env⟩ := by
  suffices hmain : ∀ {i : Nat}, i < d.nNodes → ∀ (env : VarEnv M.R M.U M.D),
      ∃ v : M.Val (d.nodeSortExt i), d.evalNodeExt? M i env = some ⟨d.nodeSortExt i, v⟩ by
    intro i hi env; rcases hmain hi env with ⟨v, hv⟩
    exact ⟨⟨v, hv⟩, by
      dsimp only [DagView.evalValExt]; rw [hv]; dsimp only; rw [castDynVal?_self]; rfl⟩
  rcases validateDagTablesMode?_full_decomp hvt with ⟨_, _, _, _, haSySz, haNSz, _⟩
  intro i; induction i using Nat.strongRecOn with
  | ind i ih =>
    intro hi env
    have hihVal (y : Nat) (hy : y < i) (env' : VarEnv M.R M.U M.D) :
        d.evalNodeExt? M y env' = some ⟨d.nodeSortExt y, d.evalValExt M y env'⟩ := by
      rcases ih y hy (Nat.lt_trans hy hi) env' with ⟨vy, hvy⟩
      dsimp only [DagView.evalValExt]; rw [hvy]; dsimp only; rw [castDynVal?_self]; rfl
    rcases allNodes_full_local_spec hvt hi with
      ⟨r, info, locSorts, locSyms, _, pref, hr, _, _, _, hpsz, hppfx, hpfxSy, hlocS, hrec⟩
    have hprefMeta (c : Nat) (hc : c < pref.size) :
        pref[c].sort = d.nodeSortExt c ∧ pref[c].natLit? = d.natLitAt? c := by
      rcases allNodes_full_local_spec hvt (by omega : c < d.nNodes) with
        ⟨_, _, _, _, _, _, _, hgetC, hsortC, hnatC, _, _, _, _, _⟩
      have he := Option.some.inj ((hppfx.2 c hc).symm.trans hgetC)
      exact ⟨(congrArg ValidNodeInfo.sort he).trans hsortC,
        (congrArg ValidNodeInfo.natLit? he).trans hnatC⟩
    rcases validateNodeRecMode?_full_meta hrec with ⟨hs, op, hop, _, _, _, hfb, hext⟩
    have hds : locSorts[r.sortId.toNat] = d.nodeSortExt i := hlocS hs
    have useQf (hnoSR : r.ar ≠ .symRef) (hnoSA : r.ar ≠ .symApp)
        (hnoT : r.ar = .inline2 → (op == .dtTester) = false)
        (hnoU : r.ar = .pooled → (op == .dtUpdater) = false) :
        ∃ v : M.Val (d.nodeSortExt i), evalDagStepExt? d M i
          (fun y _ env' => d.evalNodeExt? M y env') env = some ⟨d.nodeSortExt i, v⟩ := by
      have hv0 := hfb
        (fun ⟨ha, hc⟩ => by
          cases (Option.some.inj (hop.symm.trans (by rw [hc]; rfl))) ▸ hnoT ha)
        (fun ⟨ha, hc⟩ => by
          cases (Option.some.inj (hop.symm.trans (by rw [hc]; rfl))) ▸ hnoU ha) hnoSR hnoSA
      have mkLit {σ : SmtSort} (hEq : locSorts[r.sortId.toNat] = σ) (v : M.Val σ) :
          ∃ v' : M.Val (d.nodeSortExt i),
            some (⟨σ, v⟩ : DynVal M.R M.U M.D) = some ⟨d.nodeSortExt i, v'⟩ :=
        ⟨(hEq.symm.trans hds) ▸ v, congrArg some (dynVal_eq_cast_loc (hEq.symm.trans hds) v)⟩
      unfold evalDagStepExt?; unfold validateNodeRec? at hv0
      simp only [hs, ↓reduceDIte, hop, Bind.bind, Option.bind] at hv0
      rw [hr]; dsimp only [Bind.bind, Option.bind]; rw [hop]; dsimp only [Bind.bind, Option.bind]
      cases har : r.ar with
      | symRef => exact (hnoSR har).elim
      | symApp => exact (hnoSA har).elim
      | literal =>
        simp only [har] at hv0 ⊢
        by_cases hgt : r.a0.toNat + r.a1.toNat > (d.litsForNode i).size; · simp [hgt] at hv0
        simp only [hgt, ↓reduceIte] at hv0
        cases hl : extractLitLimbs? (d.litsForNode i) r.a0.toNat r.a1.toNat with
        | none => simp [hl] at hv0
        | some limbs =>
          simp only [hl] at hv0 ⊢
          cases op with
          | intPos => exact mkLit (by have h := (ite_some_eq hv0).1; simp at h; exact h.1) _
          | intNeg => exact mkLit (by have h := (ite_some_eq hv0).1; simp at h; exact h.1.1) _
          | realLit =>
            have hok := (ite_some_eq hv0).1; simp only [Bool.and_eq_true, beq_iff_eq] at hok
            rcases Option.isSome_iff_exists.mp hok.2 with ⟨q, hq⟩
            letI : RealField M.R := M.realField
            simp only [hq]; exact mkLit hok.1 (RealField.ofRat (R := M.R) q)
          | bvLit =>
            cases hbv : locSorts[r.sortId.toNat] with
            | bv w => simp only [← hds, hbv]; exact mkLit hbv (BitVec.ofNat w (limbsToNat limbs))
            | _ => simp [hbv] at hv0
          | strLit =>
            have hok := (ite_some_eq hv0).1; simp only [Bool.and_eq_true, beq_iff_eq] at hok
            rcases Option.isSome_iff_exists.mp hok.2 with ⟨cs, hcs⟩
            simp only [hcs]; exact mkLit hok.1 cs
          | _ => simp at hv0
      | inline0 =>
        simp only [har] at hv0; rcases ite_none_eq hv0 with ⟨hbad, hv0⟩
        have hty := (ite_some_eq hv0).1; simp only [Bool.or_eq_false_iff] at hbad; rw [hds] at hty
        exact evalDagPureOp?_ext_sound M (vals := []) hbad.1.1.2 hty rfl fun _ hc => by cases hc
      | inline1 =>
        simp only [har] at hv0; rcases ite_none_eq hv0 with ⟨hbad, hv0⟩
        have hty := (ite_some_eq hv0).1; rw [hds] at hty
        simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at hbad
        have hc0P := Nat.lt_of_not_ge hbad.1.2; have hc0 : r.a0.toNat < i := by omega
        simp only [hc0, ↓reduceDIte, hihVal r.a0.toNat hc0 env]
        exact evalDagPureOp?_ext_sound M hbad.1.1.2 hty (by simp [hc0P, (hprefMeta _ hc0P).1])
          fun c hc => by simp at hc; subst hc; simp [hc0P, (hprefMeta _ hc0P).2]
      | inline2 =>
        simp only [har, hnoT har, Bool.false_eq_true, ↓reduceIte] at hv0 ⊢
        rcases ite_none_eq hv0 with ⟨hbad, hv0⟩; have hty := (ite_some_eq hv0).1; rw [hds] at hty
        simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at hbad
        have hc0P := Nat.lt_of_not_ge hbad.1.2; have hc1P := Nat.lt_of_not_ge hbad.2
        have hc0 : r.a0.toNat < i := (by omega); have hc1 : r.a1.toNat < i := by omega
        simp only [hc0, hc1, ↓reduceDIte, hihVal r.a0.toNat hc0 env, hihVal r.a1.toNat hc1 env]
        exact evalDagPureOp?_ext_sound M hbad.1.1.2 hty
          (by simp [hc0P, hc1P, (hprefMeta _ hc0P).1, (hprefMeta _ hc1P).1]) fun c hc => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
            rcases hc with rfl | rfl <;>
              simp [hc0P, hc1P, (hprefMeta _ hc0P).2, (hprefMeta _ hc1P).2]
      | pooled =>
        simp only [har] at hv0
        dsimp only
        rw [ite_eq_right (by rw [hnoU har]; decide)]
        have hpcOk : ∃ cs, extractPoolChildren? (d.poolForNode i) pref.size r.a0.toNat r.a1.toNat =
            some cs ∧ checkOpTypingB pref op cs locSorts[r.sortId.toNat] = true := by
          by_cases hbi : isBinderNodeOp op <;>
            simp only [hbi, Bool.false_eq_true, ↓reduceIte] at hv0
          all_goals
            rcases ite_none_eq hv0 with ⟨_, hv0⟩
            cases hpc : extractPoolChildren? (d.poolForNode i) pref.size r.a0.toNat r.a1.toNat with
            | none => simp [hpc] at hv0
            | some cs => simp only [hpc] at hv0; exact ⟨cs, rfl, (ite_some_eq hv0).1⟩
        rcases hpcOk with ⟨children, hpc, hty⟩; rw [hds] at hty
        rcases extractBoundedPoolChildren?_of_extractPoolChildren? (d.poolForNode i) i
          r.a0.toNat r.a1.toNat children (by simpa [hpsz] using hpc) with ⟨bChildren, hbCh, hbMap⟩
        rw [hbCh]; dsimp only [Bind.bind, Option.bind]
        by_cases hq : (op == .forallOp || op == .existsOp) = true
        · rw [ite_eq_left hq]
          have htyQ : (if children.length < 2 then false else match splitInitLast? children with
              | some (vNs, bN) => (!vNs.isEmpty && allVarSymNodesB pref vNs &&
                  if h : bN < pref.size then pref[bN].sort == .bool else false) &&
                d.nodeSortExt i == .bool | none => false) = true := by
            have hq' : op = .forallOp ∨ op = .existsOp := by
              simpa only [Bool.or_eq_true, beq_iff_eq] using hq
            rcases hq' with rfl | rfl <;> exact hty
          by_cases hlt2 : children.length < 2; · simp [hlt2] at htyQ
          simp only [hlt2, ↓reduceIte] at htyQ
          cases hsp : splitInitLast? children with
          | none => simp [hsp] at htyQ
          | some pair =>
            rcases pair with ⟨varNodes, bodyNode⟩
            simp only [hsp, Bool.and_eq_true, beq_iff_eq] at htyQ
            rcases htyQ with ⟨⟨⟨_, hallV⟩, hbodyB⟩, hdsB⟩; rw [← hbMap] at hsp
            rcases splitBoundedInitLast?_of_splitInitLast? bChildren varNodes bodyNode hsp
              with ⟨bVars, bBody, hbSp, hbVMap, hbodyEq⟩
            rcases resolveBinderVarsExt?_of_strictBinders hvt hsb hppfx hallV with ⟨vars, hvars⟩
            rw [← hbVMap] at hvars; rw [hbSp]; dsimp only [Bind.bind, Option.bind]
            rw [hvars]; dsimp only [Bind.bind, Option.bind]
            have hbLtP : bodyNode < pref.size := by have := bBody.2; omega
            have hbSort : d.nodeSortExt bBody.1 = .bool := by
              rw [hbodyEq, ← (hprefMeta bodyNode hbLtP).1]; simpa [hbLtP] using hbodyB
            have hall (env' : VarEnv M.R M.U M.D) :
                ∃ P : Prop, d.evalNodeExt? M bBody.1 env' = some ⟨.bool, P⟩ :=
              ⟨castSortVal hbSort (d.evalValExt M bBody.1 env'),
                by rw [hihVal bBody.1 bBody.2 env', dynVal_eq_cast_loc hbSort]; rfl⟩
            have hite : (@ite Bool (∀ env', ∃ P, d.evalNodeExt? M bBody.1 env' =
                some ⟨.bool, P⟩) (Classical.propDecidable _) true false) = true :=
              ite_eq_left hall
            rw [hite, ite_eq_left rfl]
            exact ⟨hdsB.symm ▸ _, congrArg some (dynVal_eq_cast_loc hdsB.symm _)⟩
        · rw [ite_eq_right hq]
          rw [evalBoundedList?_of_some (f := fun y _ => d.evalNodeExt? M y env)
            (g := fun y _ => ⟨d.nodeSortExt y, d.evalValExt M y env⟩)
            bChildren fun x _ => hihVal x.1 x.2 env]
          dsimp only [Bind.bind, Option.bind]
          have hnb : isBinderNodeOp op = false :=
            isBinderNodeOp_eq_false_of_ne (fun h => by subst h; exact hq rfl)
              (fun h => by subst h; exact hq rfl)
              (fun h => by subst h; dsimp only [checkOpTypingB] at hty; cases hty)
          rw [← hbMap] at hty; exact evalDagPureOp?_ext_sound M hnb hty
            (by rw [List.map_map, List.map_map]; apply List.map_congr_left
                rintro ⟨c, _⟩ _; have hcp : c < pref.size := by omega
                dsimp only [Function.comp]; simp [hcp, (hprefMeta c hcp).1]) fun c hc => by
              rcases List.mem_map.mp hc with ⟨⟨c', _⟩, _, rfl⟩
              have hcp : c' < pref.size := by omega
              simp [hcp, (hprefMeta c' hcp).2]
    rw [evalNodeExt?_eq d M i env]
    cases har : r.ar with
    | inline0 | inline1 | literal =>
      exact useQf (by rw [har]; decide) (by rw [har]; decide)
        (fun h => by cases h.symm.trans har) (fun h => by cases h.symm.trans har)
    | symRef =>
      dsimp only [ExtNodeSpec] at hext; rw [har] at hext
      rcases hext with ⟨hbad, hsymL, hargsL, hretL⟩
      have hsymN : r.a0.toNat < d.nSyms := by have := hpfxSy.1; omega
      rcases allSyms_full_spec hvt hsymN with ⟨sym, hsymRec, hallSy, hfGet, _, harLen⟩
      have h2 := congrArg Prod.snd (Option.some.inj ((hpfxSy.2 r.a0.toNat hsymL).symm.trans hallSy))
      have hargsEmpty : (d.symFunSigExt r.a0.toNat).args = [] :=
        (congrArg FunSig.args h2).symm.trans hargsL
      have hz : sym.arity = 0 := UInt32.toBitVec_inj.mp (BitVec.eq_of_toNat_eq
        (by change sym.arity.toNat = 0; rw [← harLen, hargsEmpty]; rfl))
      unfold evalDagStepExt?; rw [hr]; dsimp only [Bind.bind, Option.bind]
      rw [hop, har]; dsimp only [Bind.bind, Option.bind]
      simp only [hbad, hsymN, hsymRec, show (sym.arity != 0) = false by rw [hz]; rfl,
        Bool.false_eq_true, ↓reduceIte, ↓reduceDIte]
      by_cases hvk : sym.kind == .varSym
      · simp only [hvk, ↓reduceIte]; exact ⟨_, rfl⟩
      · simp only [hvk, Bool.false_eq_true, ↓reduceIte]
        have hFin : r.a0.toNat < d.sigExt.funs.length := by rw [d.sigExt_funs_length]; exact hsymN
        have hret' : (d.sigExt.funs.get ⟨r.a0.toNat, hFin⟩).ret = d.nodeSortExt i := by
          rw [hfGet, ← congrArg FunSig.ret h2, hretL hs, hds]
        rcases castDynArgs?_of_sorts (R := M.R) (U := M.U) (D := M.D) (dvs := [])
          (dom := (d.sigExt.funs.get ⟨r.a0.toNat, hFin⟩).args)
          (by rw [List.map_nil, hfGet, hargsEmpty]) with ⟨argsVal, hca⟩
        rw [hca]; exact ⟨hret' ▸ M.symApply ⟨r.a0.toNat, hFin⟩ argsVal,
          congrArg some (dynVal_eq_cast_loc hret' _)⟩
    | symApp =>
      dsimp only [ExtNodeSpec] at hext; rw [har] at hext
      rcases hext with ⟨hbad, hOff, hsymL, argIds, hretL, hpc, hm⟩
      let symId := (d.poolForNode i)[r.a0.toNat].toNat
      have hsymN : symId < d.nSyms := by have := hpfxSy.1; omega
      rcases allSyms_full_spec hvt hsymN with ⟨_, _, hallSy, hfGet, _, _⟩
      have hFin : symId < d.sigExt.funs.length := by rw [d.sigExt_funs_length]; exact hsymN
      have hfEq : d.sigExt.funs.get ⟨symId, hFin⟩ = locSyms[symId].2 := by
        rw [hfGet, Option.some.inj ((hpfxSy.2 _ hsymL).symm.trans hallSy)]
      rcases extractBoundedPoolChildren?_of_extractPoolChildren? (d.poolForNode i) i
        (r.a0.toNat + 1) (r.a1.toNat - 1) argIds (by simpa [hpsz] using hpc)
        with ⟨bArgs, hbArgs, hbMap⟩
      rcases castDynArgs?_of_sorts (R := M.R) (U := M.U) (D := M.D)
        (dvs := bArgs.map fun ⟨c, _⟩ => ⟨d.nodeSortExt c, d.evalValExt M c env⟩)
        (dom := (d.sigExt.funs.get ⟨symId, hFin⟩).args) (by
          rw [hfEq, ← (symAppArgsMatchB_spec hm).2, ← hbMap, List.map_map, List.map_map]
          apply List.map_congr_left; rintro ⟨c, _⟩ _; have hcp : c < pref.size := by omega
          dsimp only [Function.comp]; simp [hcp, (hprefMeta c hcp).1]) with ⟨argsVal, hca⟩
      have hret' : (d.sigExt.funs.get ⟨symId, hFin⟩).ret = d.nodeSortExt i := by
        rw [hfEq, hretL hs, hds]
      dsimp only [symId] at hsymN hca
      unfold evalDagStepExt?; rw [hr]; dsimp only [Bind.bind, Option.bind]
      rw [hop, har]; dsimp only [Bind.bind, Option.bind]
      simp only [hbad, hOff, hsymN, hbArgs, evalBoundedList?_of_some
        (f := fun y _ => d.evalNodeExt? M y env)
        (g := fun y _ => ⟨d.nodeSortExt y, d.evalValExt M y env⟩)
        bArgs (fun x _ => hihVal x.1 x.2 env), hca,
        Bool.false_eq_true, ↓reduceIte, ↓reduceDIte]
      exact ⟨hret' ▸ M.symApply ⟨symId, hFin⟩ argsVal, congrArg some (dynVal_eq_cast_loc hret' _)⟩
    | inline2 =>
      by_cases hdtT : op == .dtTester
      · dsimp only [ExtNodeSpec] at hext; rw [har] at hext
        rcases hext hdtT with ⟨_, hScrutP, dtId, hscrS, hboolS⟩
        have hScrut : r.a1.toNat < i := by omega
        have hdsB : SmtSort.bool = d.nodeSortExt i := (hboolS hs).trans hds
        have hscrEq : d.nodeSortExt r.a1.toNat = .dt dtId :=
          (hprefMeta r.a1.toNat hScrutP).1.symm.trans hscrS
        unfold evalDagStepExt?; rw [hr]; dsimp only [Bind.bind, Option.bind]
        rw [hop, har]; dsimp only [Bind.bind, Option.bind]
        simp only [hdtT, hScrut, hihVal r.a1.toNat hScrut env,
          dynVal_eq_cast_loc hscrEq, ↓reduceIte, ↓reduceDIte]
        exact ⟨hdsB ▸ _, congrArg some (dynVal_eq_cast_loc hdsB _)⟩
      · exact useQf (by rw [har]; decide) (by rw [har]; decide)
          (fun _ => Bool.eq_false_iff.mpr hdtT) fun h => by cases h.symm.trans har
    | pooled =>
      by_cases hdtU : op == .dtUpdater
      · dsimp only [ExtNodeSpec] at hext; rw [har] at hext
        rcases hext hdtU with ⟨hbad, h0, hSP, dtId, _, hscrS, hdtS⟩
        have hS : (d.poolForNode i)[r.a0.toNat + 1].toNat < i := by omega
        have hV : (d.poolForNode i)[r.a0.toNat + 2].toNat < i := by omega
        have hdsDt : d.nodeSortExt i = .dt dtId := hds.symm.trans (hdtS hs)
        have hscrEq : d.nodeSortExt (d.poolForNode i)[r.a0.toNat + 1].toNat = .dt dtId :=
          (hprefMeta _ hSP).1.symm.trans hscrS
        unfold evalDagStepExt?; rw [hr]; dsimp only [Bind.bind, Option.bind]
        rw [hop, har]; dsimp only [Bind.bind, Option.bind]
        rw [ite_eq_left hdtU]
        simp only [hbad, h0, hS, hV, hihVal _ hS env, hihVal _ hV env,
          dynVal_eq_cast_loc hscrEq, hdsDt, beq_self_eq_true, Bool.false_eq_true,
          ↓reduceIte, ↓reduceDIte]
        exact ⟨hdsDt.symm ▸ _, congrArg some (dynVal_eq_cast_loc hdsDt.symm _)⟩
      · exact useQf (by rw [har]; decide) (by rw [har]; decide)
          (fun h => by cases h.symm.trans har) fun _ => Bool.eq_false_iff.mpr hdtU
end FullTables

/-! ### `DtModelAxioms` Lifting & `Prob` Prefix Evaluation Agreement -/
private theorem checkSels_syms_lt {syms : Array (SymKind × FunSig)} {dtId : Nat} :
    ∀ (sels : List UInt32) (args : List SmtSort),
      validateDtCtorWire?.checkSels syms dtId sels args = true →
      ∀ selSym ∈ sels.map UInt32.toNat, selSym < syms.size
  | [], [], _, _, hm => by simp at hm
  | [], _ :: _, h, _, _ | _ :: _, [], h, _, _ => by cases h
  | selId :: srest, _ :: arest, h, selSym, hmem => by
    unfold validateDtCtorWire?.checkSels at h
    cases hget : syms[selId.toNat]? with
    | none => simp [hget] at h
    | some pair =>
      rcases pair with ⟨_, _⟩; simp only [hget, Bool.and_eq_true] at h
      rcases List.mem_cons.mp hmem with rfl | htail
      · exact getElem?_some_lt hget
      · exact checkSels_syms_lt srest arest h.2 selSym htail
private theorem mapM_validateDtCtorWire?_syms_lt {sorts : Array SmtSort}
    {syms : Array (SymKind × FunSig)} {dtSortId : SortId} {dtId : Nat} :
    ∀ {cws : List DtCtorWire} {out : List (List SmtSort)},
      cws.mapM (validateDtCtorWire? sorts syms dtSortId dtId) = some out →
      ∀ cw ∈ cws, cw.ctorSym.toNat < syms.size ∧
        ∀ selSym ∈ cw.selSyms.toList.map UInt32.toNat, selSym < syms.size
  | [], _, _, _, hm => by cases hm
  | cw :: _, _, h, x, hx => by
    simp only [List.mapM_cons] at h
    rcases bind_some_inv h with ⟨_, h1, h⟩; rcases bind_some_inv h with ⟨_, h2, _⟩
    rcases List.mem_cons.mp hx with rfl | htail
    · unfold validateDtCtorWire? at h1
      rcases bind_some_inv h1 with ⟨⟨_, csig⟩, hcs, h1⟩; rcases bind_some_inv h1 with ⟨_, _, h1⟩
      rcases ite_none_eq h1 with ⟨_, h1⟩; rcases ite_some_eq h1 with ⟨hchk, _⟩
      exact ⟨getElem?_some_lt hcs, checkSels_syms_lt x.selSyms.toList csig.args hchk⟩
    · exact mapM_validateDtCtorWire?_syms_lt h2 x htail
private theorem extractValidatedDtWires?_syms_lt {sorts : Array SmtSort}
    {syms : Array (SymKind × FunSig)} :
    ∀ {dws : List DtDeclWire} {specs : List (Nat × List (List SmtSort))},
      extractValidatedDtWires? sorts syms dws = some specs →
      ∀ dw ∈ dws, ∀ cw ∈ dw.ctors.toList, cw.ctorSym.toNat < syms.size ∧
        ∀ selSym ∈ cw.selSyms.toList.map UInt32.toNat, selSym < syms.size
  | [], _, _, _, hm => by cases hm
  | dw :: _, _, h, d, hd => by
    unfold extractValidatedDtWires? at h; rcases ite_none_eq h with ⟨_, h⟩
    cases hs : sorts[dw.sortId.toNat]? with
    | none => simp [hs] at h
    | some s =>
      cases s with
      | dt _ =>
        simp only [hs] at h
        rcases bind_some_inv h with ⟨_, hm, h⟩; rcases bind_some_inv h with ⟨_, ht, _⟩
        rcases List.mem_cons.mp hd with rfl | htail
        · exact mapM_validateDtCtorWire?_syms_lt hm
        · exact extractValidatedDtWires?_syms_lt ht d htail
      | _ => simp [hs] at h
private theorem probToDtDecls_syms_lt {p : Prob} (hdtWf : Wire.DtDeclsWf p) :
    ∀ dDecl ∈ Wire.probToDtDecls p, ∀ c ∈ dDecl.ctors,
      c.ctorSym < p.sigExt.funs.length ∧ ∀ selSym ∈ c.selSyms, selSym < p.sigExt.funs.length := by
  rcases hdtWf with ⟨sorts, syms, hsorts, hsyms, hdtB⟩
  have hsz := (resolveSymTableMode?_full_inv p.pool sorts p.syms.toList #[] syms hsyms).2.1
  have hsigLen : p.sigExt.funs.length = syms.size := by simp [Prob.sigExt] at hsz ⊢; omega
  unfold dtDeclsWfWithTablesB at hdtB
  cases hdec : decodeDtTable? p.dt with
  | none => simp [hdec] at hdtB
  | some dts =>
    simp only [hdec] at hdtB
    cases hext : extractValidatedDtWires? sorts syms dts.toList with
    | none => simp [hext] at hdtB
    | some _ =>
      intro dDecl hdMem c hcMem; unfold Wire.probToDtDecls at hdMem
      simp only [hsorts, hdec, List.mem_filterMap] at hdMem
      rcases hdMem with ⟨dw, hdwMem, hmap⟩
      cases hget : sorts[dw.sortId.toNat]? with
      | none => simp [hget] at hmap
      | some s =>
        cases s with
        | dt _ =>
          simp only [hget, Option.some.injEq] at hmap; subst hmap
          rcases List.mem_map.mp hcMem with ⟨cw, hcwMem, rfl⟩
          rw [hsigLen]; exact extractValidatedDtWires?_syms_lt hext dw hdwMem cw hcwMem
        | _ => simp [hget] at hmap
section Lift
variable {sig₀ sig₁ : Sig}
private theorem liftModel_sym_eq_of_lt (hPfx : sig₁.funs.take sig₀.funs.length = sig₀.funs)
    (M₀ : Model sig₀) {k : Nat} (hk₀ : k < sig₀.funs.length) (hk₁ : k < sig₁.funs.length) :
    (Wire.liftModel hPfx M₀).sym ⟨k, hk₁⟩ =
      (funs_get_eq_of_take hPfx hk₀).symm ▸ M₀.sym ⟨k, hk₀⟩ := by
  dsimp only [Wire.liftModel]; simp only [hk₀, ↓reduceDIte]
private theorem liftModel_sym_prop (hPfx : sig₁.funs.take sig₀.funs.length = sig₀.funs)
    (M₀ : Model sig₀) {k : Nat} (hk₀ : k < sig₀.funs.length) (hk₁ : k < sig₁.funs.length)
    (P : (f : FunSig) → FunVal M₀.R M₀.U M₀.D f.args f.ret → Prop) :
    P (sig₁.funs.get ⟨k, hk₁⟩) ((Wire.liftModel hPfx M₀).sym ⟨k, hk₁⟩) ↔
      P (sig₀.funs.get ⟨k, hk₀⟩) (M₀.sym ⟨k, hk₀⟩) := by
  rw [liftModel_sym_eq_of_lt hPfx M₀ hk₀ hk₁]
  generalize (funs_get_eq_of_take hPfx hk₀).symm = hf
  revert hf; generalize sig₁.funs.get ⟨k, hk₁⟩ = f₁; intro hf; subst hf; exact Iff.rfl
private theorem liftModel_exists_sym_prop (hPfx : sig₁.funs.take sig₀.funs.length = sig₀.funs)
    (M₀ : Model sig₀) {k : Nat} (hk₀ : k < sig₀.funs.length)
    (P : (f : FunSig) → FunVal M₀.R M₀.U M₀.D f.args f.ret → Prop) :
    (∃ hk₁ : k < sig₁.funs.length,
      P (sig₁.funs.get ⟨k, hk₁⟩) ((Wire.liftModel hPfx M₀).sym ⟨k, hk₁⟩)) ↔
    P (sig₀.funs.get ⟨k, hk₀⟩) (M₀.sym ⟨k, hk₀⟩) :=
  let hk₁ := Nat.lt_of_lt_of_le hk₀ (funs_len_le_of_take hPfx)
  ⟨fun ⟨h, hp⟩ => (liftModel_sym_prop hPfx M₀ hk₀ h P).mp hp,
   fun hp => ⟨hk₁, (liftModel_sym_prop hPfx M₀ hk₀ hk₁ P).mpr hp⟩⟩
private theorem isCtorVal_liftModel_iff (hPfx : sig₁.funs.take sig₀.funs.length = sig₀.funs)
    (M₀ : Model sig₀) {dtId ctorSym : Nat} (hc₀ : ctorSym < sig₀.funs.length) (x : M₀.D dtId) :
    isCtorVal (Wire.liftModel hPfx M₀) dtId ctorSym x ↔ isCtorVal M₀ dtId ctorSym x :=
  (liftModel_exists_sym_prop hPfx M₀ hc₀ fun f fn =>
    ∃ (hr : f.ret = .dt dtId) (a : M₀.Args f.args),
      castSortVal (M := M₀) hr (FunVal.apply fn a) = x).trans
    ⟨fun ⟨hr, a, he⟩ => ⟨hc₀, hr, a, he⟩, fun ⟨hc₀', hr, a, he⟩ =>
      Subsingleton.elim hc₀' hc₀ ▸ ⟨hr, a, he⟩⟩
private theorem evalDtUpdateVal_liftModel (hPfx : sig₁.funs.take sig₀.funs.length = sig₀.funs)
    (M₀ : Model sig₀) {dts : List DtDecl}
    (hBnd : ∀ dDecl ∈ dts, ∀ c ∈ dDecl.ctors, c.ctorSym < sig₀.funs.length)
    (dtId selSymId : Nat) (σ : SmtSort) (x : M₀.D dtId) (newVal : M₀.Val σ) :
    evalDtUpdateVal dts (Wire.liftModel hPfx M₀) dtId selSymId σ x newVal =
      evalDtUpdateVal dts M₀ dtId selSymId σ x newVal := by
  let Q (c : DtCtorDecl) (y : M₀.D dtId) (f : FunSig)
      (fn : FunVal M₀.R M₀.U M₀.D f.args f.ret) : Prop :=
    ∃ (hr : f.ret = .dt dtId) (a : M₀.Args f.args) (j : Fin f.args.length) (ha : f.args.get j = σ),
      c.selSyms[j.val]? = some selSymId ∧ castSortVal (M := M₀) hr (FunVal.apply fn a) = x ∧
      y = castSortVal (M := M₀) hr
        (FunVal.apply fn (argsValSet a j (castSortVal (M := M₀) ha.symm newVal)))
  have hrel (y : M₀.D dtId) : DtUpdateRel dts (Wire.liftModel hPfx M₀) dtId selSymId σ x newVal y ↔
      DtUpdateRel dts M₀ dtId selSymId σ x newVal y :=
    exists_congr fun dD => and_congr_right fun hdM => and_congr_right fun _ =>
      exists_congr fun c => and_congr_right fun hcM =>
        have hc₀ := hBnd dD hdM c hcM
        (liftModel_exists_sym_prop hPfx M₀ hc₀ (Q c y)).trans
          ⟨fun h => ⟨hc₀, h⟩, fun ⟨hc₀', h⟩ => Subsingleton.elim hc₀' hc₀ ▸ h⟩
  exact congrArg (fun P : M₀.D dtId → Prop => @dite (M₀.D dtId) (∃ y, P y)
    (Classical.propDecidable _) (fun h => Classical.choose h) (fun _ => x))
    (funext fun y => propext (hrel y))
private theorem liftModel_sym2_prop (hPfx : sig₁.funs.take sig₀.funs.length = sig₀.funs)
    (M₀ : Model sig₀) {i j : Nat} (hi₀ : i < sig₀.funs.length) (hi₁ : i < sig₁.funs.length)
    (hj₀ : j < sig₀.funs.length) (hj₁ : j < sig₁.funs.length)
    (P : (f₁ : FunSig) → FunVal M₀.R M₀.U M₀.D f₁.args f₁.ret →
         (f₂ : FunSig) → FunVal M₀.R M₀.U M₀.D f₂.args f₂.ret → Prop) :
    P (sig₁.funs.get ⟨i, hi₁⟩) ((Wire.liftModel hPfx M₀).sym ⟨i, hi₁⟩)
      (sig₁.funs.get ⟨j, hj₁⟩) ((Wire.liftModel hPfx M₀).sym ⟨j, hj₁⟩) ↔
    P (sig₀.funs.get ⟨i, hi₀⟩) (M₀.sym ⟨i, hi₀⟩)
      (sig₀.funs.get ⟨j, hj₀⟩) (M₀.sym ⟨j, hj₀⟩) :=
  (liftModel_sym_prop hPfx M₀ hi₀ hi₁ fun f₁ fn₁ => P f₁ fn₁ _ _).trans
    (liftModel_sym_prop hPfx M₀ hj₀ hj₁ (P _ _))
private theorem dtModelAxioms_liftModel (hPfx : sig₁.funs.take sig₀.funs.length = sig₀.funs)
    {dts : List DtDecl} (hBnd : ∀ dDecl ∈ dts, ∀ c ∈ dDecl.ctors,
      c.ctorSym < sig₀.funs.length ∧ ∀ selSym ∈ c.selSyms, selSym < sig₀.funs.length)
    {M₀ : Model sig₀} (hdt : DtModelAxioms sig₀ dts M₀) :
    DtModelAxioms sig₁ dts (Wire.liftModel hPfx M₀) where
  exhaustive dDecl hd x := by
    rcases hdt.exhaustive dDecl hd x with ⟨c, hcMem, his⟩
    exact ⟨c, hcMem, (isCtorVal_liftModel_iff hPfx M₀ (hBnd dDecl hd c hcMem).1 x).mpr his⟩
  injective dDecl hd c hcMem hc₁ :=
    (liftModel_sym_prop hPfx M₀ (hBnd dDecl hd c hcMem).1 hc₁ fun f fn =>
      ∀ (hr : f.ret = .dt dDecl.dtId) (a₁ a₂ : M₀.Args f.args),
        castSortVal (M := M₀) hr (FunVal.apply fn a₁) =
          castSortVal (M := M₀) hr (FunVal.apply fn a₂) → a₁ = a₂).mpr
      (hdt.injective dDecl hd c hcMem (hBnd dDecl hd c hcMem).1)
  disjoint dDecl hd c₁ h1 c₂ h2 hne hc₁ hr₁ a₁ hc₂ := by
    revert hr₁ a₁
    exact (liftModel_sym2_prop hPfx M₀ (hBnd dDecl hd c₁ h1).1 hc₁ (hBnd dDecl hd c₂ h2).1 hc₂
      fun f₁ fn₁ f₂ fn₂ => ∀ (hr₁ : f₁.ret = .dt dDecl.dtId) (a₁ : M₀.Args f₁.args)
        (hr₂ : f₂.ret = .dt dDecl.dtId) (a₂ : M₀.Args f₂.args),
        castSortVal (M := M₀) hr₁ (FunVal.apply fn₁ a₁) ≠
          castSortVal (M := M₀) hr₂ (FunVal.apply fn₂ a₂)).mpr fun hr₁ a₁ =>
      hdt.disjoint dDecl hd c₁ h1 c₂ h2 hne (hBnd dDecl hd c₁ h1).1 hr₁ a₁ (hBnd dDecl hd c₂ h2).1
  selector dDecl hd c hcMem hc₁ hr j selSym hselMem hsel₁ := by
    have hsel₀ := (hBnd dDecl hd c hcMem).2 selSym (List.mem_of_getElem? hselMem)
    revert hr j hselMem
    exact (liftModel_sym2_prop hPfx M₀ (hBnd dDecl hd c hcMem).1 hc₁ hsel₀ hsel₁
      fun fC fnC fS fnS => ∀ (hr : fC.ret = .dt dDecl.dtId) (j : Fin fC.args.length),
        c.selSyms[j.val]? = some selSym → ∀ (hdom : fS.args = [.dt dDecl.dtId])
          (hcod : fS.ret = fC.args.get j) (a : M₀.Args fC.args),
          castSortVal (M := M₀) hcod (FunVal.apply fnS
            (hdom ▸ ArgsVal.cons (castSortVal (M := M₀) hr (FunVal.apply fnC a)) ArgsVal.nil)) =
            argsValGet a j).mpr fun hr j hm =>
      hdt.selector dDecl hd c hcMem (hBnd dDecl hd c hcMem).1 hr j selSym hm hsel₀
  acyclic := by
    rcases hdt.acyclic with ⟨rank, hrank⟩
    refine ⟨rank, fun sub par ⟨dDecl, hd, hparEq, c, hcMem, hc₁, hr, a, j, ha, hp, hs⟩ => ?_⟩
    have hc₀ := (hBnd dDecl hd c hcMem).1
    rcases (liftModel_sym_prop hPfx M₀ hc₀ hc₁ fun f fn =>
      ∃ (hr : f.ret = .dt par.1) (a : M₀.Args f.args) (j : Fin f.args.length)
        (ha : f.args.get j = .dt sub.1), castSortVal (M := M₀) hr (FunVal.apply fn a) = par.2 ∧
        castSortVal (M := M₀) ha (argsValGet a j) = sub.2).mp ⟨hr, a, j, ha, hp, hs⟩ with
      ⟨hr₀, a₀, j₀, ha₀, hp₀, hs₀⟩
    exact hrank sub par ⟨dDecl, hd, hparEq, c, hcMem, hc₀, hr₀, a₀, j₀, ha₀, hp₀, hs₀⟩
end Lift
private theorem ite_none_congr {P : Prop} [Decidable P] {α : Type} {x₁ x₂ : Option α}
    (h : x₁ = x₂) : (if P then none else x₁) = (if P then none else x₂) := by rw [h]
private theorem ite_else_none_congr {P : Prop} [Decidable P] {α : Type} {x₁ x₂ : Option α}
    (h : x₁ = x₂) : (if P then x₁ else none) = (if P then x₂ else none) := by rw [h]
private theorem dite_none_congr {P : Prop} [Decidable P] {α : Type} {f₁ f₂ : P → Option α}
    (h : ∀ hp, f₁ hp = f₂ hp) :
    (if hp : P then f₁ hp else none) = (if hp : P then f₂ hp else none) := by
  by_cases hp : P
  · simp only [hp, ↓reduceDIte, h hp]
  · simp only [hp, ↓reduceDIte]
private theorem evalNodeExt?_lift_eq_of_same_prob {p : Prob} {pSorts : Array SmtSort}
    {pSyms : Array (SymKind × FunSig)} {pNodes : Array ValidNodeInfo}
    (hvp : validateProbTablesMode? .fullDtQuant p = some (pSorts, pSyms, pNodes))
    (hdtWf : Wire.DtDeclsWf p) (c₁ c₂ : Cert) (M₀ : Model p.sigExt) :
    ∀ {i : Nat}, i < p.nodes.size → ∀ (env : VarEnv M₀.R M₀.U M₀.D),
      ({ prob := p, cert := c₁ } : DagView).evalNodeExt?
          (({ prob := p, cert := c₁ } : DagView).liftModelExt M₀) i env =
        ({ prob := p, cert := c₂ } : DagView).evalNodeExt?
          (({ prob := p, cert := c₂ } : DagView).liftModelExt M₀) i env := by
  let d₁ : DagView := ⟨p, c₁⟩; let d₂ : DagView := ⟨p, c₂⟩
  change ∀ {i : Nat}, i < p.nodes.size → ∀ (env : VarEnv M₀.R M₀.U M₀.D),
    d₁.evalNodeExt? (d₁.liftModelExt M₀) i env = d₂.evalNodeExt? (d₂.liftModelExt M₀) i env
  rcases validateProbTablesMode?_full_inv hvp with ⟨_, hsP, hsyP, _, hnP⟩
  have hpSSz := (resolveSortTableMode?_full_inv _ _ _ hsP).2.2
  have hpSySz := (resolveSymTableMode?_full_inv _ _ _ _ _ hsyP).2.1
  have hpNItems := (validateNodeTableMode?_full_inv _ _ _ _ _ _ _ _ hnP).2.2
  simp only [Array.size_empty, Nat.zero_add, Array.length_toList] at hpSSz hpSySz
  have hdtBnd (dDecl : DtDecl) (hd : dDecl ∈ Wire.probToDtDecls p) (c : DtCtorDecl)
      (hc : c ∈ dDecl.ctors) : c.ctorSym < p.sigExt.funs.length :=
    (probToDtDecls_syms_lt hdtWf dDecl hd c hc).1
  have hnodeBounds (k : Nat) (hk : k < p.nodes.size) : p.nodes[k].sortId.toNat < p.sorts.size ∧
      (p.nodes[k].ar = .symRef → p.nodes[k].a0.toNat < p.syms.size) ∧
      (p.nodes[k].ar = .symApp → ∀ hOff : p.nodes[k].a0.toNat < p.pool.size,
        (p.pool[p.nodes[k].a0.toNat]'hOff).toNat < p.syms.size) ∧
      (p.nodes[k].ar = .inline2 → p.nodes[k].op = NodeOp.dtTester.toUInt16 →
        p.nodes[k].a0.toNat < p.syms.size) := by
    rcases hpNItems k (by simpa using hk) with ⟨_, _, _, _, _, hrec⟩
    simp only [Array.getElem_toList] at hrec
    rcases validateNodeRecMode?_full_meta hrec with ⟨hsid, op, hop, _, _, _, _, hext⟩
    refine ⟨by omega,
      fun har => by dsimp only [ExtNodeSpec] at hext; rw [har] at hext; have := hext.2.1; omega,
      fun har _ => by
        dsimp only [ExtNodeSpec] at hext; rw [har] at hext; rcases hext.2 with ⟨_, hSym, _⟩; omega,
      fun har htop => ?_⟩
    cases Option.some.inj (hop.symm.trans (by rw [htop]; rfl))
    dsimp only [ExtNodeSpec] at hext; rw [har] at hext; have := (hext rfl).1; omega
  have hPureEq (op : NodeOp) (declSort : SmtSort) (children : List Nat)
      (vals : List (DynVal M₀.R M₀.U M₀.D)) (hch : ∀ c ∈ children, c < p.nodes.size) :
      evalDagPureOp? d₁ (d₁.liftModelExt M₀) op declSort children vals =
        evalDagPureOp? d₂ (d₂.liftModelExt M₀) op declSort children vals := by
    have hnat (c : Nat) (hc : c ∈ children) : d₁.natLitAt? c = d₂.natLitAt? c := by
      have hcLt := hch c hc; have hsLt := (hnodeBounds c hcLt).1
      rw [d₁.natLitAt?_prob_of_sortId_lt hcLt hsLt, d₂.natLitAt?_prob_of_sortId_lt hcLt hsLt]
    cases op with
    | bvextract =>
      rcases children with _ | ⟨cHi, _ | ⟨cLo, _ | ⟨_, _ | _⟩⟩⟩ <;> try rfl
      rcases vals with _ | ⟨_, _ | ⟨_, _ | ⟨⟨σ, _⟩, _ | _⟩⟩⟩ <;> try rfl
      all_goals (cases σ <;> first | rfl |
        (dsimp only [evalDagPureOp?]; rw [hnat cHi (by simp), hnat cLo (by simp)]))
    | bvZeroExtend | bvSignExtend | bvRepeat | bvRotateLeft | bvRotateRight | intToBv =>
      rcases children with _ | ⟨cK, _ | ⟨_, _ | _⟩⟩ <;> try rfl
      rcases vals with _ | ⟨_, _ | ⟨⟨σ, _⟩, _ | _⟩⟩ <;> try rfl
      all_goals (cases σ <;> first | rfl | (dsimp only [evalDagPureOp?]; rw [hnat cK (by simp)]))
    | _ => rfl
  have hSymAppEq (k : Nat) (hk₀ : k < p.sigExt.funs.length)
      (f₁ : Fin d₁.sigExt.funs.length) (f₂ : Fin d₂.sigExt.funs.length)
      (h1 : f₁.1 = k) (h2 : f₂.1 = k) (vals : List (DynVal M₀.R M₀.U M₀.D)) :
      (castDynArgs? (d₁.sigExt.funs.get f₁).args vals >>= fun argsVal =>
        some (⟨(d₁.sigExt.funs.get f₁).ret, (d₁.liftModelExt M₀).symApply f₁ argsVal⟩ :
          DynVal M₀.R M₀.U M₀.D)) =
      (castDynArgs? (d₂.sigExt.funs.get f₂).args vals >>= fun argsVal =>
        some (⟨(d₂.sigExt.funs.get f₂).ret, (d₂.liftModelExt M₀).symApply f₂ argsVal⟩ :
          DynVal M₀.R M₀.U M₀.D)) := by
    cases f₁; subst h1; cases f₂; subst h2
    exact (symAppOpt_eq_of_funSig_eq (funs_get_eq_of_take d₁.sigExt_funs_take hk₀).symm
      (M₀.sym ⟨_, hk₀⟩) ((d₁.liftModelExt M₀).sym _)
      (liftModel_sym_eq_of_lt d₁.sigExt_funs_take M₀ hk₀ _).symm vals).symm.trans
      (symAppOpt_eq_of_funSig_eq (funs_get_eq_of_take d₂.sigExt_funs_take hk₀).symm
        (M₀.sym ⟨_, hk₀⟩) ((d₂.liftModelExt M₀).sym _)
        (liftModel_sym_eq_of_lt d₂.sigExt_funs_take M₀ hk₀ _).symm vals)
  have hBinderEq (cs : List Nat) (hcs : ∀ c ∈ cs, c < p.nodes.size) :
      d₁.resolveBinderVarsExt? cs = d₂.resolveBinderVarsExt? cs := by
    induction cs with
    | nil => rfl
    | cons c rest ih =>
      have hcLt := hcs c List.mem_cons_self; rcases hnodeBounds c hcLt with ⟨hsLt, hsrLt, _, _⟩
      have hvb : d₁.varBinderAtExt? c = d₂.varBinderAtExt? c := by
        unfold DagView.varBinderAtExt?; rw [d₁.nodeRec?_prob hcLt, d₂.nodeRec?_prob hcLt]
        dsimp only [d₁, d₂]; simp only [Bind.bind, Option.bind]
        by_cases hbad : (p.nodes[c].ar != .symRef ||
            p.nodes[c].op != NodeOp.symRef.toUInt16 || p.nodes[c].a1 != 0) = true
        · simp [hbad]
        · simp only [hbad, Bool.false_eq_true, ↓reduceIte]
          have har : p.nodes[c].ar = .symRef := by
            cases hAr : p.nodes[c].ar <;> first | rfl | (rw [hAr] at hbad; exact (hbad rfl).elim)
          rw [d₁.symRec?_prob (hsrLt har), d₂.symRec?_prob (hsrLt har),
            sortOfExt_prob d₁ hsLt, sortOfExt_prob d₂ hsLt]
      unfold DagView.resolveBinderVarsExt?
      simp [hvb, ih fun x hx => hcs x (List.mem_cons_of_mem _ hx), Bind.bind, Option.bind]
  have hd1p : d₁.prob = p := rfl; have hd2p : d₂.prob = p := rfl
  have nSy1 {k} (hk : k < p.syms.size) : k < d₁.nSyms := by unfold DagView.nSyms; rw [hd1p]; omega
  have nSy2 {k} (hk : k < p.syms.size) : k < d₂.nSyms := by unfold DagView.nSyms; rw [hd2p]; omega
  have hsb1 {α β : Type} (a : α) (f : α → Option β) : (some a >>= f) = f a := rfl
  intro i; induction i using Nat.strongRecOn with
  | ind i ih =>
    intro hi env
    have hblCongr (bcs : List { c : Nat // c < i }) :
        evalBoundedList? (fun y _ => d₁.evalNodeExt? (d₁.liftModelExt M₀) y env) bcs =
          evalBoundedList? (fun y _ => d₂.evalNodeExt? (d₂.liftModelExt M₀) y env) bcs := by
      induction bcs with
      | nil => rfl
      | cons c _ ihB => unfold evalBoundedList?; rw [ih c.1 c.2 (Nat.lt_trans c.2 hi) env, ihB]
    rcases hnodeBounds i hi with ⟨hsidLt, hsrBnd, hsaBnd, hdtTBnd⟩
    have hnsEq : d₁.nodeSortExt i = d₂.nodeSortExt i := by
      unfold DagView.nodeSortExt; rw [d₁.nodeRec?_prob hi, d₂.nodeRec?_prob hi]
      dsimp only; rw [sortOfExt_prob d₁ hsidLt, sortOfExt_prob d₂ hsidLt]
    rw [evalNodeExt?_eq d₁ (d₁.liftModelExt M₀) i env,
      evalNodeExt?_eq d₂ (d₂.liftModelExt M₀) i env]
    unfold evalDagStepExt?
    have hn1 : d₁.nodeRec? i = some p.nodes[i] := d₁.nodeRec?_prob hi
    have hn2 : d₂.nodeRec? i = some p.nodes[i] := d₂.nodeRec?_prob hi
    rw [hn1, hn2, hsb1, hsb1]
    cases hop : NodeOp.ofUInt16? p.nodes[i].op with
    | none => rfl
    | some op =>
      have hopCode := toUInt16_of_nodeOpOfUInt16? hop; rw [hsb1, hsb1]
      have hp1 : d₁.poolForNode i = p.pool := d₁.poolForNode_prob hi
      have hp2 : d₂.poolForNode i = p.pool := d₂.poolForNode_prob hi
      cases har : p.nodes[i].ar with
      | literal => dsimp only; rw [d₁.litsForNode_prob hi, d₂.litsForNode_prob hi, hnsEq]
      | inline0 => dsimp only; rw [hnsEq]; exact hPureEq op _ [] [] fun _ h => by cases h
      | inline1 =>
        dsimp only; refine dite_none_congr fun hc0 => ?_; rw [hnsEq]
        exact optBindCongr (ih _ hc0 (Nat.lt_trans hc0 hi) env) fun v0 =>
          hPureEq op _ [p.nodes[i].a0.toNat] [v0] fun c hc => by
            simp at hc; subst hc; exact Nat.lt_trans hc0 hi
      | inline2 =>
        dsimp only
        by_cases hdtT : op == .dtTester
        · simp only [hdtT, ↓reduceIte]
          have hopT : op = .dtTester := beq_iff_eq.mp hdtT
          have ha0P : p.nodes[i].a0.toNat < p.sigExt.funs.length := by
            simp only [Prob.sigExt, List.length_map, Array.length_toList]
            exact hdtTBnd har (by rw [← hopCode, hopT])
          refine dite_none_congr fun hScrut =>
            optBindCongr (ih _ hScrut (Nat.lt_trans hScrut hi) env) fun ⟨σS, xS⟩ => by
              cases σS <;> try rfl
              dsimp only
              rw [propext ((isCtorVal_liftModel_iff d₁.sigExt_funs_take M₀ ha0P xS).trans
                (isCtorVal_liftModel_iff d₂.sigExt_funs_take M₀ ha0P xS).symm)]
        · simp only [hdtT, Bool.false_eq_true, ↓reduceIte]
          refine dite_none_congr fun hc0 => dite_none_congr fun hc1 => ?_; rw [hnsEq]
          exact optBindCongr (ih _ hc0 (Nat.lt_trans hc0 hi) env) fun v0 =>
            optBindCongr (ih _ hc1 (Nat.lt_trans hc1 hi) env) fun v1 =>
              hPureEq op _ [p.nodes[i].a0.toNat, p.nodes[i].a1.toNat] [v0, v1] fun c hc => by
                simp at hc; rcases hc with rfl | rfl
                · exact Nat.lt_trans hc0 hi
                · exact Nat.lt_trans hc1 hi
      | symRef =>
        dsimp only; apply ite_none_congr
        have hsymP := hsrBnd har; have hsym1 := nSy1 hsymP; have hsym2 := nSy2 hsymP
        have hsr1 : d₁.symRec? p.nodes[i].a0.toNat = some p.syms[p.nodes[i].a0.toNat] :=
          d₁.symRec?_prob hsymP
        have hsr2 : d₂.symRec? p.nodes[i].a0.toNat = some p.syms[p.nodes[i].a0.toNat] :=
          d₂.symRec?_prob hsymP
        simp only [hsym1, hsym2, ↓reduceDIte, hsr1, hsr2, hsb1]; apply ite_none_congr
        by_cases hvk : p.syms[p.nodes[i].a0.toNat].kind == .varSym
        · simp only [hvk, ↓reduceIte]
          change some (⟨d₁.nodeSortExt i, (env p.nodes[i].a0.toNat (d₁.nodeSortExt i)).getD
              (M₀.defaultVal (d₁.nodeSortExt i))⟩ : DynVal M₀.R M₀.U M₀.D) =
            some (⟨d₂.nodeSortExt i, (env p.nodes[i].a0.toNat (d₂.nodeSortExt i)).getD
              (M₀.defaultVal (d₂.nodeSortExt i))⟩ : DynVal M₀.R M₀.U M₀.D)
          rw [hnsEq]
        · simp only [hvk, Bool.false_eq_true, ↓reduceIte]
          exact hSymAppEq p.nodes[i].a0.toNat (by simp [Prob.sigExt, hsymP]) _ _ rfl rfl []
      | symApp =>
        dsimp only; simp only [hp1, hp2]; apply ite_none_congr
        refine dite_none_congr fun hOff => ?_
        have hsymP := hsaBnd har hOff; let symId := p.pool[p.nodes[i].a0.toNat].toNat
        have hsym1 : symId < d₁.nSyms := nSy1 hsymP; have hsym2 : symId < d₂.nSyms := nSy2 hsymP
        dsimp only [symId] at hsym1 hsym2; simp only [hsym1, hsym2, ↓reduceDIte]
        refine optBindCongr rfl fun bArgs => optBindCongr (hblCongr bArgs) fun vals =>
          hSymAppEq symId (by simp [Prob.sigExt, symId, hsymP]) _ _
            (by simp [hp1, symId]) (by simp [hp2, symId]) vals
      | pooled =>
        dsimp only
        by_cases hdtU : op == .dtUpdater
        · rw [ite_eq_left hdtU, ite_eq_left hdtU]; simp only [hp1, hp2]; apply ite_none_congr
          refine dite_none_congr fun _ => dite_none_congr fun hS => dite_none_congr fun hV => ?_
          rw [hnsEq]
          refine optBindCongr (ih _ hS (Nat.lt_trans hS hi) env) fun ⟨σS, _⟩ =>
            optBindCongr (ih _ hV (Nat.lt_trans hV hi) env) fun _ => ?_
          cases σS <;> try rfl
          cases d₂.nodeSortExt i <;> try rfl
          dsimp only; apply ite_else_none_congr
          rw [evalDtUpdateVal_liftModel d₁.sigExt_funs_take M₀ hdtBnd,
            evalDtUpdateVal_liftModel d₂.sigExt_funs_take M₀ hdtBnd]
        · rw [ite_eq_right hdtU, ite_eq_right hdtU, hp1, hp2]
          refine optBindCongr rfl fun bCh => ?_
          by_cases hq : (op == .forallOp || op == .existsOp) = true
          · rw [ite_eq_left hq, ite_eq_left hq]; refine optBindCongr rfl fun ⟨bVars, bBody⟩ => ?_
            refine optBindCongr (hBinderEq _ fun c hc => by
              rcases List.mem_map.mp hc with ⟨x, _, rfl⟩; exact Nat.lt_trans x.2 hi) fun _ => ?_
            have hihB := ih bBody.1 bBody.2 (Nat.lt_trans bBody.2 hi)
            rw [show (∀ env', ∃ P, d₁.evalNodeExt? (d₁.liftModelExt M₀) bBody.1 env' =
                  some ⟨.bool, P⟩) = (∀ env', ∃ P, d₂.evalNodeExt? (d₂.liftModelExt M₀)
                    bBody.1 env' = some ⟨.bool, P⟩) from
              propext ⟨fun h env' => hihB env' ▸ h env', fun h env' => (hihB env').symm ▸ h env'⟩]
            apply ite_else_none_congr; by_cases hfo : (op == .forallOp) = true
            · rw [ite_eq_left hfo, ite_eq_left hfo]
              congr 2; apply congrFun; apply congrArg; funext env'; rw [hihB env']
              cases d₂.evalNodeExt? (d₂.liftModelExt M₀) bBody.1 env' <;> rfl
            · rw [ite_eq_right hfo, ite_eq_right hfo]
              congr 2; apply congrFun; apply congrArg; funext env'; rw [hihB env']
              cases d₂.evalNodeExt? (d₂.liftModelExt M₀) bBody.1 env' <;> rfl
          · rw [ite_eq_right hq, ite_eq_right hq]; rw [hnsEq]
            exact optBindCongr (hblCongr bCh) fun vals =>
              hPureEq op _ (bCh.map Subtype.val) vals fun c hc => by
                rcases List.mem_map.mp hc with ⟨⟨_, hlt⟩, _, rfl⟩; exact Nat.lt_trans hlt hi
/-- `.fullDtQuant` typing & `Prob`-agreement soundness (`evalNodeExt?_typed`, `<= std3`). -/
public theorem evalNodeExt?_typed {p : Prob} {c : Cert}
    {allSorts : Array SmtSort} {allSyms : Array (SymKind × FunSig)} {allNodes : Array ValidNodeInfo}
    (hvt : validateDagTablesMode? .fullDtQuant ⟨p, c⟩ = some (allSorts, allSyms, allNodes))
    (hsb : ({ prob := p, cert := c } : DagView).StrictBinders)
    (hdtWf : Wire.DtDeclsWf p) {M₀ : Model p.sigExt}
    (hdtAx : DtModelAxioms p.sigExt (Wire.probToDtDecls p) M₀) :
    let d : DagView := ⟨p, c⟩; let M : Model d.sigExt := d.liftModelExt M₀
    (∀ (i : Nat), i < d.nNodes → ∀ (env : VarEnv M.R M.U M.D),
      (∃ v : M.Val (d.nodeSortExt i), d.evalNodeExt? M i env = some ⟨d.nodeSortExt i, v⟩) ∧
      d.evalNodeExt? M i env = some ⟨d.nodeSortExt i, d.evalValExt M i env⟩) ∧
    (∀ (i : Nat), i < p.nodes.size → ∀ (env : VarEnv M₀.R M₀.U M₀.D),
      d.evalNodeExt? M i env = p.evalNodeExt? M₀ i env) ∧
    DtModelAxioms d.sigExt (Wire.probToDtDecls p) M := by
  dsimp only; let d : DagView := ⟨p, c⟩
  rcases validateDagTablesMode?_full_decomp hvt with
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hvp, _, _, _, _, _, _⟩
  exact ⟨fun i hi env => evalNodeExt?_some_of_validate hvt hsb (d.liftModelExt M₀) hi env,
    fun i hi env => evalNodeExt?_lift_eq_of_same_prob hvp hdtWf c emptyCert M₀ hi env,
    dtModelAxioms_liftModel d.sigExt_funs_take (probToDtDecls_syms_lt hdtWf) hdtAx⟩

/-! ## 3. Evaluator-Agnostic Homomorphism & Disjunct Clause Engine -/
@[expose] public def isIndexedPureOp : NodeOp → Bool
  | .bvextract | .bvZeroExtend | .bvSignExtend | .bvRepeat
  | .bvRotateLeft | .bvRotateRight | .intToBv => true
  | _ => false
private theorem evalDagPureOp?_of_not_indexed {sig : Sig} (d : DagView) (M : Model sig)
    {op : NodeOp} (h : isIndexedPureOp op = false) (declSort : SmtSort)
    (children : List Nat) (vals : List (DynVal M.R M.U M.D)) :
    evalDagPureOp? d M op declSort children vals =
      evalTheoryOp? (toTheoryModel M) op declSort vals := by cases op <;> first | rfl | cases h
private theorem castDynList?_one {R : Type} {U D : Nat → Type} (σ : SmtSort)
    (x : Value R U D σ) : castDynList? σ [(⟨σ, x⟩ : DynVal R U D)] = some [x] := by
  dsimp only [castDynList?, Bind.bind, Option.bind]; rw [castDynVal?_self]
private theorem castDynList?_two {R : Type} {U D : Nat → Type} (σ : SmtSort)
    (x y : Value R U D σ) : castDynList? σ [(⟨σ, x⟩ : DynVal R U D), ⟨σ, y⟩] = some [x, y] := by
  dsimp only [castDynList?, Bind.bind, Option.bind]; rw [castDynVal?_self, castDynVal?_self]
private theorem foldLeft1_two {α : Type} (op : α → α → α) (u x y : α) :
    foldLeft1 op u [x, y] = op x y := by unfold foldLeft1; unfold foldLeft1; rfl
public structure PureDagEvalCtx (d : DagView) (tm : TheoryModel)
    (ev : Nat → DynVal tm.R tm.U tm.D) (holds : Nat → Prop) : Prop where
  sortEq : ∀ i < d.nNodes, (ev i).1 = d.nodeSortExt i
  holdsEq : ∀ i < d.nNodes, holds i ↔ dynHolds (ev i)
  nodeValid : ∀ i < d.nNodes, ∀ nr, d.nodeRec? i = some nr →
    ¬ (nr.ar = .inline2 ∧ nr.op = NodeOp.dtTester.toUInt16) →
    ¬ (nr.ar = .pooled ∧ nr.op = NodeOp.dtUpdater.toUInt16) → nr.ar ≠ .symRef → nr.ar ≠ .symApp →
    ∃ info locSorts locSyms pref, pref.size = i ∧
      (∀ c (hc : c < pref.size), pref[c].sort = d.nodeSortExt c) ∧
      (∀ h : nr.sortId.toNat < locSorts.size, locSorts[nr.sortId.toNat] = d.nodeSortExt i) ∧
      validateNodeRec? (d.poolForNode i) (d.litsForNode i) locSorts locSyms pref nr = some info
  litEq : ∀ i < d.nNodes, ∀ nr limbs, d.nodeRec? i = some nr → nr.ar = .literal →
    extractLitLimbs? (d.litsForNode i) nr.a0.toNat nr.a1.toNat = some limbs →
    (nr.op = NodeOp.intPos.toUInt16 → ev i = ⟨.int, (limbsToNat limbs : Int)⟩) ∧
    (nr.op = NodeOp.intNeg.toUInt16 → ev i = ⟨.int, -(limbsToNat limbs : Int)⟩) ∧
    (∀ q, nr.op = NodeOp.realLit.toUInt16 → limbsToRat? limbs = some q →
      ev i = ⟨.real, @RealField.ofRat tm.R tm.realField q⟩) ∧
    ∀ w, nr.op = NodeOp.bvLit.toUInt16 → d.nodeSortExt i = .bv w →
      ev i = ⟨.bv w, BitVec.ofNat w (limbsToNat limbs)⟩
  in1Eq : ∀ i < d.nNodes, ∀ nr op dv, d.nodeRec? i = some nr → nr.ar = .inline1 →
    NodeOp.ofUInt16? nr.op = some op → isIndexedPureOp op = false → nr.a0.toNat < i →
    evalTheoryOp? tm op (d.nodeSortExt i) [ev nr.a0.toNat] = some dv → ev i = dv
  in2Eq : ∀ i < d.nNodes, ∀ nr op dv, d.nodeRec? i = some nr → nr.ar = .inline2 →
    NodeOp.ofUInt16? nr.op = some op → op ≠ .dtTester → isIndexedPureOp op = false →
    nr.a0.toNat < i → nr.a1.toNat < i →
    evalTheoryOp? tm op (d.nodeSortExt i) [ev nr.a0.toNat, ev nr.a1.toNat] = some dv → ev i = dv
  poolEq : ∀ i < d.nNodes, ∀ nr op bcs dv, d.nodeRec? i = some nr → nr.ar = .pooled →
    NodeOp.ofUInt16? nr.op = some op → op ≠ .dtUpdater → isBinderNodeOp op = false →
    isIndexedPureOp op = false →
    extractBoundedPoolChildren? (d.poolForNode i) i nr.a0.toNat nr.a1.toNat = some bcs →
    evalTheoryOp? tm op (d.nodeSortExt i) (bcs.map fun c => ev c.1) = some dv → ev i = dv
section PureDag
variable {d : DagView} {tm : TheoryModel} {ev : Nat → DynVal tm.R tm.U tm.D} {holds : Nat → Prop}
public theorem pureDag_ev_typed (hctx : PureDagEvalCtx d tm ev holds) {i : Nat} (hi : i < d.nNodes)
    {σ : SmtSort} (hs : d.nodeSortExt i = σ) (defV : Value tm.R tm.U tm.D σ) :
    ev i = ⟨σ, (castDynVal? σ (ev i)).getD defV⟩ := by
  rcases castDynVal?_of_fst ((hctx.sortEq i hi).trans hs) with ⟨_, _, hdv⟩
  rw [hdv, castDynVal?_self]; rfl
public theorem pureDag_ev_bool (hctx : PureDagEvalCtx d tm ev holds) {i : Nat} (hi : i < d.nNodes)
    (hs : d.nodeSortExt i = .bool) : ev i = ⟨.bool, holds i⟩ := by
  have h1 := (hctx.sortEq i hi).trans hs; have hiff := hctx.holdsEq i hi
  cases h : ev i with | mk σ _ =>
    rw [h] at h1 hiff; dsimp only at h1; subst h1
    exact congrArg (Sigma.mk SmtSort.bool) (propext hiff.symm)
public theorem pureDag_in1_spec (hctx : PureDagEvalCtx d tm ev holds) {i : Nat} (hi : i < d.nNodes)
    {nr : NodeRec} {op : NodeOp} (hr : d.nodeRec? i = some nr) (har : nr.ar = .inline1)
    (hop : NodeOp.ofUInt16? nr.op = some op) :
    nr.a0.toNat < i ∧ ∃ pref : Array ValidNodeInfo, pref.size = i ∧
      (∀ c (hc : c < pref.size), pref[c].sort = d.nodeSortExt c) ∧
      checkOpTypingB pref op [nr.a0.toNat] (d.nodeSortExt i) = true := by
  rcases hctx.nodeValid i hi nr hr (fun h => by cases h.1.symm.trans har)
    (fun h => by cases h.1.symm.trans har) (by rw [har]; decide) (by rw [har]; decide) with
    ⟨_, locSorts, _, pref, hpsz, hprefS, hlocS, hvn⟩
  unfold validateNodeRec? at hvn; rcases dite_none_inv hvn with ⟨hs, hvn⟩
  simp only [hop, har, Bind.bind, Option.bind] at hvn
  rcases ite_none_eq hvn with ⟨hbad, hvn⟩; rcases ite_some_eq hvn with ⟨hty, _⟩
  simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at hbad; rw [hlocS hs] at hty
  exact ⟨by have := hbad.1.2; omega, pref, hpsz, hprefS, hty⟩
public theorem pureDag_in2_spec (hctx : PureDagEvalCtx d tm ev holds) {i : Nat} (hi : i < d.nNodes)
    {nr : NodeRec} {op : NodeOp} (hr : d.nodeRec? i = some nr) (har : nr.ar = .inline2)
    (hop : NodeOp.ofUInt16? nr.op = some op) (hnotT : op ≠ .dtTester) :
    nr.a0.toNat < i ∧ nr.a1.toNat < i ∧ ∃ pref : Array ValidNodeInfo, pref.size = i ∧
      (∀ c (hc : c < pref.size), pref[c].sort = d.nodeSortExt c) ∧
      checkOpTypingB pref op [nr.a0.toNat, nr.a1.toNat] (d.nodeSortExt i) = true := by
  rcases hctx.nodeValid i hi nr hr
    (fun ⟨_, hc⟩ => hnotT (Option.some.inj (hop.symm.trans (by rw [hc]; rfl))))
    (fun h => by cases h.1.symm.trans har) (by rw [har]; decide) (by rw [har]; decide) with
    ⟨_, locSorts, _, pref, hpsz, hprefS, hlocS, hvn⟩
  unfold validateNodeRec? at hvn; rcases dite_none_inv hvn with ⟨hs, hvn⟩
  simp only [hop, har, Bind.bind, Option.bind] at hvn
  rcases ite_none_eq hvn with ⟨hbad, hvn⟩; rcases ite_some_eq hvn with ⟨hty, _⟩
  simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at hbad; rw [hlocS hs] at hty
  exact ⟨by have := hbad.1.2; omega, by have := hbad.2; omega, pref, hpsz, hprefS, hty⟩
public theorem pureDag_pooled_spec (hctx : PureDagEvalCtx d tm ev holds) {i : Nat}
    (hi : i < d.nNodes) {nr : NodeRec} {op : NodeOp} (hr : d.nodeRec? i = some nr)
    (har : nr.ar = .pooled) (hop : NodeOp.ofUInt16? nr.op = some op)
    (hnotU : op ≠ .dtUpdater) (hnb : isBinderNodeOp op = false) :
    3 ≤ nr.a1.toNat ∧ ∃ (pref : Array ValidNodeInfo) (cs : List Nat), pref.size = i ∧
      (∀ c (hc : c < pref.size), pref[c].sort = d.nodeSortExt c) ∧
      extractPoolChildren? (d.poolForNode i) i nr.a0.toNat nr.a1.toNat = some cs ∧
      checkOpTypingB pref op cs (d.nodeSortExt i) = true := by
  rcases hctx.nodeValid i hi nr hr (fun h => by cases h.1.symm.trans har)
    (fun ⟨_, hc⟩ => hnotU (Option.some.inj (hop.symm.trans (by rw [hc]; rfl))))
    (by rw [har]; decide) (by rw [har]; decide) with
    ⟨_, locSorts, _, pref, hpsz, hprefS, hlocS, hvn⟩
  unfold validateNodeRec? at hvn; rcases dite_none_inv hvn with ⟨hs, hvn⟩
  simp only [hop, har, hnb, Bool.false_eq_true, ↓reduceIte, Bind.bind, Option.bind] at hvn
  rcases ite_none_eq hvn with ⟨hbad, hvn⟩
  cases hex : extractPoolChildren? (d.poolForNode i) pref.size nr.a0.toNat nr.a1.toNat with
  | none => simp [hex] at hvn
  | some cs =>
    simp only [hex] at hvn; rcases ite_some_eq hvn with ⟨hty, _⟩
    simp only [Bool.or_eq_false_iff] at hbad; rw [hlocS hs] at hty; rw [hpsz] at hex
    exact ⟨by simpa using hbad.1.2, pref, cs, hpsz, hprefS, hex, hty⟩
public theorem extractPoolChildren?_map_range (pool : Array UInt32) (bound : Nat) :
    ∀ (cnt off : Nat) {cs : List Nat}, extractPoolChildren? pool bound off cnt = some cs →
      cs.length = cnt ∧ (∀ c ∈ cs, c < bound) ∧
      (∀ k < cnt, ∃ ck, pool[off + k]? = some ck ∧ cs[k]? = some ck.toNat) ∧
      cs = (List.range cnt).map fun k =>
        match pool[off + k]? with | some ck => ck.toNat | none => 0
  | 0, _, cs, h => by
    cases Option.some.inj h; exact ⟨rfl, (by simp), fun _ hk => absurd hk (Nat.not_lt_zero _), rfl⟩
  | cnt + 1, off, cs, h => by
    unfold extractPoolChildren? at h; rcases dite_none_inv h with ⟨hOff, h⟩
    by_cases hBnd : pool[off].toNat < bound; rotate_left; · simp [hBnd] at h
    simp only [hBnd, ↓reduceIte] at h
    cases hrec : extractPoolChildren? pool bound (off + 1) cnt with
    | none => simp [hrec] at h
    | some rest =>
      simp only [hrec, Option.some.injEq] at h; subst h
      rcases extractPoolChildren?_map_range pool bound cnt (off + 1) hrec with ⟨hl, hm, hg, hmp⟩
      refine ⟨by simp [hl], fun c hc => ?_, fun k hk => ?_, ?_⟩
      · rcases List.mem_cons.mp hc with rfl | htail
        · exact hBnd
        · exact hm c htail
      · cases k with
        | zero => exact ⟨pool[off], by simp [Array.getElem?_eq_getElem hOff], rfl⟩
        | succ k' =>
          rcases hg k' (Nat.lt_of_succ_lt_succ hk) with ⟨ck, hp, hc⟩
          exact ⟨ck, by simpa [show off + (k' + 1) = off + 1 + k' by omega] using hp, hc⟩
      · rw [List.range_succ_eq_map, List.map_cons, List.map_map, hmp]; congr 1
        · simp [Array.getElem?_eq_getElem hOff]
        · exact List.map_congr_left fun k _ => by
            simp [Function.comp, show off + (k + 1) = off + 1 + k by omega]
public theorem castDynList?_map_uniform {R : Type} {U D : Nat → Type} (σ : SmtSort)
    (f : Nat → Value R U D σ) : ∀ cs : List Nat,
      castDynList? σ (cs.map fun c => (⟨σ, f c⟩ : DynVal R U D)) = some (cs.map f)
  | [] => rfl
  | _ :: cs => by
    dsimp only [List.map, castDynList?, Bind.bind, Option.bind]
    rw [castDynVal?_self, castDynList?_map_uniform σ f cs]
public theorem allEqSort_mem {s0 : SmtSort} :
    ∀ {ss : List SmtSort}, allEqSort s0 ss = true → ∀ s ∈ ss, s = s0
  | [], _, _, hm => by cases hm
  | _ :: rest, h, x, hx => by
    simp only [allEqSort, Bool.and_eq_true, beq_iff_eq] at h
    rcases List.mem_cons.mp hx with rfl | htail
    · exact h.1
    · exact allEqSort_mem h.2 x htail
private theorem foldLeft1_intAdd_aux (a : Int) (ns : List Int) :
    foldLeft1 Ops.Ints.intAdd 0 (a :: ns) = a + ns.sum := by
  induction ns generalizing a with
  | nil => rw [foldLeft1.eq_def]; dsimp only; change a = a + 0; omega
  | cons b rest ih =>
    rw [foldLeft1.eq_def]; dsimp only
    change foldLeft1 Ops.Ints.intAdd 0 ((a + b) :: rest) = a + (b + rest.sum)
    rw [ih (a + b)]; omega
private theorem foldLeft1_realAdd_aux {R : Type} [RealField R] (a : R) (xs : List R) :
    foldLeft1 Ops.Reals.realAdd (0 : R) (a :: xs) = xs.foldl (· + ·) a := by
  induction xs generalizing a with
  | nil => rw [foldLeft1.eq_def]; rfl
  | cons b _ ih => rw [foldLeft1.eq_def]; dsimp only; exact ih (a + b)
private theorem foldLeft1_smtOr_aux (acc : Prop) (ps : List Prop) :
    (acc ∨ ∃ p ∈ ps, p) → foldLeft1 Ops.Core.smtOr False (acc :: ps) := by
  induction ps generalizing acc with
  | nil =>
    rw [foldLeft1.eq_def]; dsimp only; rintro (ha | ⟨_, hm, _⟩) <;> first | exact ha | cases hm
  | cons b _ ih =>
    intro h; rw [foldLeft1.eq_def]; dsimp only; apply ih (acc ∨ b); rcases h with ha | ⟨p, hpM, hp⟩
    · exact Or.inl (Or.inl ha)
    · rcases List.mem_cons.mp hpM with rfl | htail
      · exact Or.inl (Or.inr hp)
      · exact Or.inr ⟨p, htail, hp⟩
private theorem pureDag_in1_val (hctx : PureDagEvalCtx d tm ev holds) {i : Nat} (hi : i < d.nNodes)
    {nr : NodeRec} (hr : d.nodeRec? i = some nr) (har : nr.ar = .inline1) {op : NodeOp}
    (hop : nr.op = op.toUInt16) (hni : isIndexedPureOp op = false) (σ₀ σ₁ : SmtSort)
    (d₀ : Value tm.R tm.U tm.D σ₀) (d₁ : Value tm.R tm.U tm.D σ₁)
    (f : Value tm.R tm.U tm.D σ₀ → Value tm.R tm.U tm.D σ₁)
    (htyS : ∀ (pref : Array ValidNodeInfo) (hc0 : nr.a0.toNat < pref.size),
      checkOpTypingB pref op [nr.a0.toNat] (d.nodeSortExt i) = true →
      pref[nr.a0.toNat].sort = σ₀ := by
        intro _ hc0 h; dsimp only [checkOpTypingB] at h
        simp only [List.map_cons, List.map_nil, hc0, ↓reduceDIte, Bool.and_eq_true, beq_iff_eq,
          List.cons.injEq, and_true] at h
        exact h.1)
    (hevOp : ∀ x : Value tm.R tm.U tm.D σ₀,
      evalTheoryOp? tm op (d.nodeSortExt i) [⟨σ₀, x⟩] = some ⟨σ₁, f x⟩ := by
        intro _; dsimp only [evalTheoryOp?, Bind.bind, Option.bind]
        rw [castDynList?_one]; dsimp only; try rfl) :
    (castDynVal? σ₁ (ev i)).getD d₁ = f ((castDynVal? σ₀ (ev nr.a0.toNat)).getD d₀) := by
  have hopS : NodeOp.ofUInt16? nr.op = some op := by rw [hop]; exact NodeOp.ofUInt16?_toUInt16 op
  rcases pureDag_in1_spec hctx hi hr har hopS with ⟨hc0, pref, _, hprefS, hty⟩
  have hc0P : nr.a0.toNat < pref.size := by omega
  have hs0 : d.nodeSortExt nr.a0.toNat = σ₀ := (hprefS _ hc0P).symm.trans (htyS pref hc0P hty)
  rw [hctx.in1Eq i hi nr op _ hr har hopS hni hc0
    (by rw [pureDag_ev_typed hctx (Nat.lt_trans hc0 hi) hs0 d₀]; exact hevOp _), castDynVal?_self]
  rfl
private theorem pureDag_in2_val (hctx : PureDagEvalCtx d tm ev holds) {i : Nat} (hi : i < d.nNodes)
    {nr : NodeRec} (hr : d.nodeRec? i = some nr) (har : nr.ar = .inline2) {op : NodeOp}
    (hop : nr.op = op.toUInt16) (hnT : op ≠ .dtTester) (hni : isIndexedPureOp op = false)
    (σ : SmtSort) (d₀ : Value tm.R tm.U tm.D σ)
    (f : Value tm.R tm.U tm.D σ → Value tm.R tm.U tm.D σ → Value tm.R tm.U tm.D σ)
    (htyS : ∀ (pref : Array ValidNodeInfo) (hc0 : nr.a0.toNat < pref.size)
      (hc1 : nr.a1.toNat < pref.size),
      checkOpTypingB pref op [nr.a0.toNat, nr.a1.toNat] (d.nodeSortExt i) = true →
      pref[nr.a0.toNat].sort = σ ∧ pref[nr.a1.toNat].sort = σ := by
        intro _ hc0 hc1 h; dsimp only [checkOpTypingB] at h
        simp only [List.map_cons, List.map_nil, hc0, hc1, ↓reduceDIte, allEqSort,
          Bool.and_eq_true, beq_iff_eq, List.cons.injEq, and_true] at h
        first | exact ⟨h.1.2.1, h.1.2.2⟩ | exact ⟨h.1.1, h.1.2⟩ | exact h.1)
    (hevOp : ∀ x y : Value tm.R tm.U tm.D σ,
      evalTheoryOp? tm op (d.nodeSortExt i) [⟨σ, x⟩, ⟨σ, y⟩] = some ⟨σ, f x y⟩ := by
        intro _ _; dsimp only [evalTheoryOp?, Bind.bind, Option.bind]
        rw [castDynList?_two]; dsimp only; (try rw [foldLeft1_two]); try rfl) :
    (castDynVal? σ (ev i)).getD d₀ = f ((castDynVal? σ (ev nr.a0.toNat)).getD d₀)
        ((castDynVal? σ (ev nr.a1.toNat)).getD d₀) := by
  have hopS : NodeOp.ofUInt16? nr.op = some op := by rw [hop]; exact NodeOp.ofUInt16?_toUInt16 op
  rcases pureDag_in2_spec hctx hi hr har hopS hnT with ⟨hc0, hc1, pref, _, hprefS, hty⟩
  have hc0P : nr.a0.toNat < pref.size := by omega
  have hc1P : nr.a1.toNat < pref.size := by omega
  rcases htyS pref hc0P hc1P hty with ⟨hs0P, hs1P⟩
  rw [hctx.in2Eq i hi nr op _ hr har hopS hnT hni hc0 hc1
    (by rw [pureDag_ev_typed hctx (Nat.lt_trans hc0 hi) ((hprefS _ hc0P).symm.trans hs0P) d₀,
            pureDag_ev_typed hctx (Nat.lt_trans hc1 hi) ((hprefS _ hc1P).symm.trans hs1P) d₀]
        exact hevOp _ _), castDynVal?_self]; rfl
public theorem pureDag_pooled_uniform (hctx : PureDagEvalCtx d tm ev holds) {i : Nat}
    (hi : i < d.nNodes) {nr : NodeRec} (hr : d.nodeRec? i = some nr) (har : nr.ar = .pooled)
    {op : NodeOp} (hopS : NodeOp.ofUInt16? nr.op = some op) (hnU : op ≠ .dtUpdater)
    (hnb : isBinderNodeOp op = false) (hni : isIndexedPureOp op = false) (σ : SmtSort)
    (val : Nat → Value tm.R tm.U tm.D σ)
    (hvalEq : ∀ k < d.nNodes, d.nodeSortExt k = σ → ev k = ⟨σ, val k⟩)
    (htyAll : ∀ (pref : Array ValidNodeInfo) (cs : List Nat),
      checkOpTypingB pref op cs (d.nodeSortExt i) = true →
      allEqSort σ (cs.map fun c => if h : c < pref.size then pref[c].sort else .bool) = true := by
        intro _ _ h; dsimp only [checkOpTypingB] at h; simp only [Bool.and_eq_true] at h
        exact h.1.2) :
    ∃ cs : List Nat, 3 ≤ cs.length ∧ (∀ c ∈ cs, d.nodeSortExt c = σ) ∧
      (∀ k < nr.a1.toNat, ∃ ck, (d.poolForNode i)[nr.a0.toNat + k]? = some ck ∧
        cs[k]? = some ck.toNat) ∧
      cs = ((List.range nr.a1.toNat).map fun k =>
        match (d.poolForNode i)[nr.a0.toNat + k]? with | some ck => ck.toNat | none => 0) ∧
      ∀ dv, evalTheoryOp? tm op (d.nodeSortExt i) (cs.map fun c => ⟨σ, val c⟩) = some dv →
        ev i = dv := by
  rcases pureDag_pooled_spec hctx hi hr har hopS hnU hnb with ⟨_, pref, cs, _, hprefS, hex, hty⟩
  rcases extractBoundedPoolChildren?_of_extractPoolChildren?
    (d.poolForNode i) i nr.a0.toNat nr.a1.toNat cs hex with ⟨bcs, hbcs, hbMap⟩
  rcases extractPoolChildren?_map_range (d.poolForNode i) i nr.a1.toNat nr.a0.toNat hex
    with ⟨hlen, hmemBnd, hpoolGet, hcsRange⟩
  have hall (c : Nat) (hc : c ∈ cs) : d.nodeSortExt c = σ := by
    have hcLt : c < pref.size := by have := hmemBnd c hc; omega
    have hm := allEqSort_mem (htyAll pref cs hty) (pref[c]'hcLt).sort
      (List.mem_map.mpr ⟨c, hc, by simp [hcLt]⟩)
    rwa [hprefS c hcLt] at hm
  have hvalsEq : (bcs.map fun c => ev c.1) =
      cs.map fun c => (⟨σ, val c⟩ : DynVal tm.R tm.U tm.D) := by
    rw [← hbMap, List.map_map]; apply List.map_congr_left; rintro ⟨c, hc⟩ hmem
    exact hvalEq c (Nat.lt_trans hc hi)
      (hall c (by rw [← hbMap]; exact List.mem_map.mpr ⟨⟨c, hc⟩, hmem, rfl⟩))
  exact ⟨cs, by omega, hall, hpoolGet, hcsRange, fun dv hdv =>
    hctx.poolEq i hi nr op bcs dv hr har hopS hnU hnb hni hbcs (by rwa [hvalsEq])⟩
public theorem pureDag_pooled_ne_two (hctx : PureDagEvalCtx d tm ev holds) {i : Nat}
    (hi : i < d.nNodes) {nr : NodeRec} (hr : d.nodeRec? i = some nr) (har : nr.ar = .pooled)
    {op : NodeOp} (hop : nr.op = op.toUInt16) (hnU : op ≠ .dtUpdater)
    (hnb : isBinderNodeOp op = false) (ha1 : nr.a1 = 2) : False := by
  have h1 := (pureDag_pooled_spec hctx hi hr har
    (by rw [hop]; exact NodeOp.ofUInt16?_toUInt16 op) hnU hnb).1
  have h2 : nr.a1.toNat = 2 := by rw [ha1]; rfl
  omega
private theorem pureDag_isIntHom (hctx : PureDagEvalCtx d tm ev holds) :
    IsIntHom d (fun i => (castDynVal? .int (ev i)).getD 0) := by
  let ival : Nat → Int := fun i => (castDynVal? .int (ev i)).getD 0
  refine ⟨fun i hi nr limbs hr har hl => ?_, fun i hi nr hr =>
    ⟨fun har hop => pureDag_in1_val hctx hi hr har hop rfl .int .int 0 0 (- ·),
     fun har hop => pureDag_in2_val hctx hi hr har hop (by decide) rfl .int 0 (· + ·),
     fun har hop => pureDag_in2_val hctx hi hr har hop (by decide) rfl .int 0 (· - ·),
     fun har hop => pureDag_in2_val hctx hi hr har hop (by decide) rfl .int 0 (· * ·),
     fun har hop _ => ?_, fun har hop ha1 =>
       (pureDag_pooled_ne_two hctx hi hr har hop (by decide) rfl ha1).elim⟩⟩
  · rcases hctx.litEq i hi nr limbs hr har hl with ⟨hPos, hNeg, _, _⟩
    exact ⟨fun hop => by dsimp only [ival]; rw [hPos hop, castDynVal?_self]; rfl,
      fun hop => by dsimp only [ival]; rw [hNeg hop, castDynVal?_self]; rfl⟩
  · rcases pureDag_pooled_uniform hctx hi hr har (by rw [hop]; rfl : _ = some .intAdd)
      (by decide) rfl rfl .int ival (fun _ hk hsk => pureDag_ev_typed hctx hk hsk 0)
      with ⟨cs, hlen3, _, hpoolGet, hcsRange, hevPool⟩
    have hfoldSum : foldLeft1 Ops.Ints.intAdd 0 (cs.map ival) = (cs.map ival).sum := by
      cases hcs : cs with
      | nil => rw [hcs] at hlen3; simp at hlen3
      | cons c0 crest => exact foldLeft1_intAdd_aux (ival c0) (crest.map ival)
    dsimp only [ival]
    rw [hevPool ⟨.int, (cs.map ival).sum⟩ (by
          dsimp only [evalTheoryOp?, Bind.bind, Option.bind]
          rw [castDynList?_map_uniform .int ival cs]; dsimp only; rw [hfoldSum]),
        castDynVal?_self, Option.getD_some, hcsRange, List.map_map]
    apply congrArg List.sum; apply List.map_congr_left; intro k hk
    rcases hpoolGet k (List.mem_range.mp hk) with ⟨ck, hck, _⟩; simp [Function.comp, hck, ival]
private theorem pureDag_isRealHom (hctx : PureDagEvalCtx d tm ev holds) :
    letI : RealField tm.R := tm.realField
    IsRealHom d (fun i => (castDynVal? .int (ev i)).getD 0)
      (fun i => (castDynVal? .real (ev i)).getD 0) := by
  letI : RealField tm.R := tm.realField
  let rval : Nat → tm.R := fun i => (castDynVal? .real (ev i)).getD 0
  refine ⟨pureDag_isIntHom hctx, fun i hi nr limbs q hr har hop hl hq => ?_, fun i hi nr hr =>
    ⟨fun har hop => pureDag_in1_val hctx hi hr har hop rfl .int .real 0 0 RealField.ofInt,
     fun har hop => pureDag_in1_val hctx hi hr har hop rfl .real .real 0 0 (- ·),
     fun har hop => pureDag_in2_val hctx hi hr har hop (by decide) rfl .real 0 (· + ·),
     fun har hop => pureDag_in2_val hctx hi hr har hop (by decide) rfl .real 0 (· - ·),
     fun har hop => pureDag_in2_val hctx hi hr har hop (by decide) rfl .real 0 (· * ·),
     fun har hop _ => ?_, fun har hop ha1 =>
       (pureDag_pooled_ne_two hctx hi hr har hop (by decide) rfl ha1).elim⟩⟩
  · dsimp only [rval]
    rw [(hctx.litEq i hi nr limbs hr har hl).2.2.1 q hop hq, castDynVal?_self]; rfl
  · rcases pureDag_pooled_uniform hctx hi hr har (by rw [hop]; rfl : _ = some .realAdd)
      (by decide) rfl rfl .real rval (fun _ hk hsk => pureDag_ev_typed hctx hk hsk 0)
      with ⟨cs, hlen3, _, hpoolGet, hcsRange, hevPool⟩
    have hfoldEq : foldLeft1 Ops.Reals.realAdd (0 : tm.R) (cs.map rval) =
        (cs.map rval).foldl (· + ·) 0 := by
      cases hcs : cs with
      | nil => rw [hcs] at hlen3; simp at hlen3
      | cons c0 crest =>
        simpa [Lean.Grind.AddCommMonoid.zero_add] using
          foldLeft1_realAdd_aux (rval c0) (crest.map rval)
    dsimp only [rval]
    rw [hevPool ⟨.real, (cs.map rval).foldl (· + ·) 0⟩ (by
          dsimp only [evalTheoryOp?, Bind.bind, Option.bind]
          rw [castDynList?_map_uniform .real rval cs]; dsimp only; rw [hfoldEq]),
        castDynVal?_self, Option.getD_some, hcsRange, List.map_map, List.foldl_map]
    suffices ∀ (ks : List Nat) (init : tm.R), (∀ k ∈ ks, k < nr.a1.toNat) →
        ks.foldl (fun acc k => acc + rval (match (d.poolForNode i)[nr.a0.toNat + k]? with
          | some ck => ck.toNat | none => 0)) init =
        ks.foldl (fun acc k => match (d.poolForNode i)[nr.a0.toNat + k]? with
          | some ck => acc + rval ck.toNat | none => acc) init from
      this (List.range nr.a1.toNat) 0 fun _ hk => List.mem_range.mp hk
    intro ks; induction ks with
    | nil => intro _ _; rfl
    | cons k _ ihK =>
      intro init hks; rcases hpoolGet k (hks k List.mem_cons_self) with ⟨ck, hck, _⟩
      simp only [List.foldl_cons, hck]; exact ihK _ fun x hx => hks x (List.mem_cons_of_mem _ hx)
private theorem pureDag_bvBin (hctx : PureDagEvalCtx d tm ev holds) (w : Nat) {op : NodeOp}
    {bop : BitVec w → BitVec w → BitVec w}
    (hdom : (op = .bvand ∧ bop = (· &&& ·)) ∨ (op = .bvor ∧ bop = (· ||| ·)) ∨
      (op = .bvxor ∧ bop = (· ^^^ ·)) ∨ (op = .bvadd ∧ bop = (· + ·)) ∨
      (op = .bvmul ∧ bop = (· * ·)))
    {i : Nat} (hi : i < d.nNodes) {nr : NodeRec} (hr : d.nodeRec? i = some nr)
    (har : nr.ar = .inline2) (hop : nr.op = op.toUInt16) :
    let bvVal : Nat → BitVec w := fun k => (castDynVal? (.bv w) (ev k)).getD 0#w
    bvVal i = bop (bvVal nr.a0.toNat) (bvVal nr.a1.toNat) := by
  intro bvVal
  have hopS : NodeOp.ofUInt16? nr.op = some op := by rw [hop]; exact NodeOp.ofUInt16?_toUInt16 op
  have hnT : op ≠ .dtTester := by
    rcases hdom with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide
  have hni : isIndexedPureOp op = false := by
    rcases hdom with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> rfl
  rcases pureDag_in2_spec hctx hi hr har hopS hnT with ⟨hc0, hc1, pref, _, hprefS, hty⟩
  have hc0P : nr.a0.toNat < pref.size := by omega
  have hc1P : nr.a1.toNat < pref.size := by omega
  have hbvS : ∃ w0, d.nodeSortExt i = .bv w0 ∧
      d.nodeSortExt nr.a0.toNat = .bv w0 ∧ d.nodeSortExt nr.a1.toNat = .bv w0 := by
    rcases hdom with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> {
      dsimp only [checkOpTypingB] at hty
      simp only [List.map_cons, List.map_nil, hc0P, hc1P, ↓reduceDIte] at hty
      cases hs0P : pref[nr.a0.toNat].sort with
      | bv w0 =>
        rw [hs0P] at hty; simp only [allEqSort, Bool.and_eq_true, beq_iff_eq] at hty
        exact ⟨w0, hty.2, by rw [← hprefS _ hc0P, hs0P], by rw [← hprefS _ hc1P, hty.1.1]⟩
      | _ => rw [hs0P] at hty; cases hty }
  rcases hbvS with ⟨w0, hsI, hs0, hs1⟩
  by_cases hw : w0 = w
  · subst w0
    have hevOp : evalTheoryOp? tm op (d.nodeSortExt i)
        [⟨.bv w, bvVal nr.a0.toNat⟩, ⟨.bv w, bvVal nr.a1.toNat⟩] =
        some ⟨.bv w, bop (bvVal nr.a0.toNat) (bvVal nr.a1.toNat)⟩ := by
      rcases hdom with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        (dsimp only [evalTheoryOp?, Bind.bind, Option.bind]
         rw [castDynList?_two]; dsimp only; rw [foldLeft1_two]; rfl)
    have hevI := hctx.in2Eq i hi nr op _ hr har hopS hnT hni hc0 hc1
      (by rw [pureDag_ev_typed hctx (Nat.lt_trans hc0 hi) hs0 0#w,
              pureDag_ev_typed hctx (Nat.lt_trans hc1 hi) hs1 0#w]; exact hevOp)
    dsimp only [bvVal]; rw [hevI, castDynVal?_self]; rfl
  · have hnone (k : Nat) (hk : k < d.nNodes) (hsk : d.nodeSortExt k = .bv w0) : bvVal k = 0#w := by
      have h1 := (hctx.sortEq k hk).trans hsk; dsimp only [bvVal]
      cases h : ev k with | mk σ _ =>
        rw [h] at h1; dsimp only at h1; subst h1
        simp [castDynVal?, show SmtSort.bv w0 ≠ .bv w from fun he => hw (SmtSort.bv.inj he)]
    rw [hnone i hi hsI, hnone _ (Nat.lt_trans hc0 hi) hs0, hnone _ (Nat.lt_trans hc1 hi) hs1]
    rcases hdom with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp
private theorem pureDag_isBvHom (hctx : PureDagEvalCtx d tm ev holds) (w : Nat) :
    IsBvHom d w (fun i => (castDynVal? (.bv w) (ev i)).getD 0#w) := by
  refine ⟨fun i hi nr limbs hr hs har hop hl => ?_, fun i hi nr hr hs =>
    ⟨fun har hop => ?_,
     pureDag_bvBin hctx w (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))) hi hr,
     fun har hop => ?_,
     pureDag_bvBin hctx w (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))) hi hr,
     fun har ha1 _ _ _ _ =>
       ⟨fun hop => (pureDag_pooled_ne_two hctx hi hr har hop (by decide) rfl ha1).elim,
        fun hop => (pureDag_pooled_ne_two hctx hi hr har hop (by decide) rfl ha1).elim⟩⟩⟩
  · dsimp only; rw [(hctx.litEq i hi nr limbs hr har hl).2.2.2 w hop hs, castDynVal?_self]; rfl
  · exact pureDag_in1_val hctx hi hr har hop rfl (.bv w) (.bv w) 0#w 0#w (- ·)
      (fun pref hc0 hty => by
        dsimp only [checkOpTypingB] at hty
        simp only [List.map_cons, List.map_nil, hc0, ↓reduceDIte] at hty
        cases hs0P : pref[nr.a0.toNat].sort <;> rw [hs0P, hs] at hty <;>
          first | cases hty | (simp only [beq_iff_eq] at hty; exact hty.symm)) fun _ => rfl
  · exact pureDag_in2_val hctx hi hr har hop (by decide) rfl (.bv w) 0#w (· - ·)
      (fun pref hc0 hc1 hty => by
        dsimp only [checkOpTypingB] at hty
        simp only [List.map_cons, List.map_nil, hc0, hc1, ↓reduceDIte] at hty
        cases hs0P : pref[nr.a0.toNat].sort with
        | bv w0 =>
          cases hs1P : pref[nr.a1.toNat].sort with
          | bv w1 =>
            rw [hs0P, hs1P, hs] at hty
            simp only [Bool.and_eq_true, beq_iff_eq, SmtSort.bv.injEq] at hty
            exact ⟨congrArg SmtSort.bv hty.2.symm,
              congrArg SmtSort.bv (hty.1.symm.trans hty.2.symm)⟩
          | _ => simp [hs0P, hs1P] at hty
        | _ => simp [hs0P] at hty)
      fun _ _ => by dsimp only [evalTheoryOp?, Bind.bind, Option.bind]; rw [castDynVal?_self]; rfl
public theorem subBinChildren?_inv (hctx : PureDagEvalCtx d tm ev holds) {i : Nat}
    (hi : i < d.nNodes) {op : NodeOp} {c0 c1 : UInt32} (hnotT : op ≠ .dtTester)
    (hnotU : op ≠ .dtUpdater) (hnb : isBinderNodeOp op = false)
    (hsub : subBinChildren? d i op.toUInt16 = some (c0, c1)) :
    ∃ (nr : NodeRec) (pref : Array ValidNodeInfo), d.nodeRec? i = some nr ∧ nr.ar = .inline2 ∧
      NodeOp.ofUInt16? nr.op = some op ∧ nr.a0 = c0 ∧ nr.a1 = c1 ∧ c0.toNat < i ∧ c1.toNat < i ∧
      pref.size = i ∧ (∀ c (hc : c < pref.size), pref[c].sort = d.nodeSortExt c) ∧
      checkOpTypingB pref op [c0.toNat, c1.toNat] (d.nodeSortExt i) = true := by
  unfold subBinChildren? at hsub
  cases hr : d.nodeRec? i with
  | none => simp [hr] at hsub
  | some nr =>
    simp only [hr] at hsub; rcases ite_none_eq hsub with ⟨hne, hsub⟩
    have hopEq : nr.op = op.toUInt16 := Classical.byContradiction fun h =>
      Bool.false_ne_true (hne.symm.trans (bne_iff_ne.mpr h))
    have hopS : NodeOp.ofUInt16? nr.op = some op := by
      rw [hopEq]; exact NodeOp.ofUInt16?_toUInt16 op
    by_cases har2 : nr.ar == .inline2
    · simp only [har2, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hsub
      rcases hsub with ⟨ha0, ha1⟩; have har : nr.ar = .inline2 := (arityCode_beq_iff _ _).mp har2
      rcases pureDag_in2_spec hctx hi hr har hopS hnotT with ⟨hc0, hc1, pref, hpsz, hprefS, hty⟩
      exact ⟨nr, pref, rfl, har, hopS, ha0, ha1, ha0 ▸ hc0, ha1 ▸ hc1, hpsz, hprefS,
        by rwa [← ha0, ← ha1]⟩
    · simp only [har2, Bool.false_eq_true, ↓reduceIte] at hsub
      by_cases harP : (nr.ar == .pooled && nr.a1 == 2) = true
      · simp only [Bool.and_eq_true, beq_iff_eq] at harP
        exact (pureDag_pooled_ne_two hctx hi hr ((arityCode_beq_iff _ _).mp harP.1)
          hopEq hnotU hnb harP.2).elim
      · simp [harP] at hsub
private theorem pureDag_isAcBinHom (hctx : PureDagEvalCtx d tm ev holds) :
    letI : RealField tm.R := tm.realField
    let b := fun i => @decide (holds i) (Classical.propDecidable _)
    let z := fun i => (castDynVal? .int (ev i)).getD 0
    let r := fun i => (castDynVal? .real (ev i)).getD 0
    IsAcBinHom d NodeOp.and.toUInt16 Bool.and b ∧ IsAcBinHom d NodeOp.or.toUInt16 Bool.or b ∧
    IsAcBinHom d NodeOp.xor.toUInt16 bne b ∧ IsAcBinHom d NodeOp.intAdd.toUInt16 (· + ·) z ∧
    IsAcBinHom d NodeOp.intMul.toUInt16 (· * ·) z ∧ IsAcBinHom d NodeOp.realAdd.toUInt16 (· + ·) r ∧
    IsAcBinHom d NodeOp.realMul.toUInt16 (· * ·) r ∧
    ∀ w : Nat, let bv := fun i => (castDynVal? (.bv w) (ev i)).getD 0#w
      IsAcBinHom d NodeOp.bvand.toUInt16 (· &&& ·) bv ∧
      IsAcBinHom d NodeOp.bvor.toUInt16 (· ||| ·) bv ∧
      IsAcBinHom d NodeOp.bvxor.toUInt16 (· ^^^ ·) bv ∧
      IsAcBinHom d NodeOp.bvadd.toUInt16 (· + ·) bv ∧
      IsAcBinHom d NodeOp.bvmul.toUInt16 (· * ·) bv := by
  letI : RealField tm.R := tm.realField
  let bval : Nat → Bool := fun i => @decide (holds i) (Classical.propDecidable _)
  have hInt := (pureDag_isIntHom hctx).2; have hReal := (pureDag_isRealHom hctx).2.2
  have mkBool {op : NodeOp} {bop : Bool → Bool → Bool}
      (hdom : (op = .and ∧ bop = Bool.and) ∨ (op = .or ∧ bop = Bool.or) ∨
        (op = .xor ∧ bop = bne)) : IsAcBinHom d op.toUInt16 bop bval := by
    intro i hi c0 c1 hsub
    have hnT : op ≠ .dtTester := by rcases hdom with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide
    have hnU : op ≠ .dtUpdater := by rcases hdom with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide
    have hnb : isBinderNodeOp op = false := by
      rcases hdom with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> rfl
    rcases subBinChildren?_inv hctx hi hnT hnU hnb hsub with
      ⟨nr, pref, hr, har, hopS, ha0, ha1, hc0, hc1, _, hprefS, hty⟩
    have hc0P : c0.toNat < pref.size := by omega
    have hc1P : c1.toNat < pref.size := by omega
    have hiffI := hctx.holdsEq i hi; dsimp only [bval]
    rcases hdom with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> {
      dsimp only [checkOpTypingB] at hty
      simp only [List.map_cons, List.map_nil, hc0P, hc1P, ↓reduceDIte,
        Bool.and_eq_true, allEqSort, beq_iff_eq] at hty
      have hs0 : d.nodeSortExt c0.toNat = .bool := (hprefS _ hc0P).symm.trans hty.1.2.1
      have hs1 : d.nodeSortExt c1.toNat = .bool := (hprefS _ hc1P).symm.trans hty.1.2.2.1
      have hev := hctx.in2Eq i hi nr _ _ hr har hopS hnT rfl (ha0 ▸ hc0) (ha1 ▸ hc1) (by
        rw [ha0, ha1, pureDag_ev_bool hctx (Nat.lt_trans hc0 hi) hs0,
            pureDag_ev_bool hctx (Nat.lt_trans hc1 hi) hs1]
        dsimp only [evalTheoryOp?, Bind.bind, Option.bind]
        rw [castDynList?_two])
      rw [hev, foldLeft1_two] at hiffI
      dsimp only [dynHolds, Ops.Core.smtAnd, Ops.Core.smtOr, Ops.Core.smtXor] at hiffI
      rw [propext hiffI]
      by_cases hp : holds c0.toNat <;> by_cases hq : holds c1.toNat <;> simp [hp, hq] }
  have mkArith {α : Type} {op : NodeOp} {f : α → α → α} {v : Nat → α}
      (hnT : op ≠ .dtTester) (hnU : op ≠ .dtUpdater) (hnb : isBinderNodeOp op = false)
      (hfn : ∀ i < d.nNodes, ∀ nr, d.nodeRec? i = some nr → nr.ar = .inline2 →
        nr.op = op.toUInt16 → v i = f (v nr.a0.toNat) (v nr.a1.toNat)) :
      IsAcBinHom d op.toUInt16 f v := fun i hi c0 c1 hsub => by
    rcases subBinChildren?_inv hctx hi hnT hnU hnb hsub with
      ⟨nr, _, hr, har, hopS, ha0, ha1, _, _, _, _, _⟩
    rw [← ha0, ← ha1]; exact hfn i hi nr hr har (toUInt16_of_nodeOpOfUInt16? hopS).symm
  have mkBvA (w : Nat) {op : NodeOp} {bop : BitVec w → BitVec w → BitVec w}
      (hdom : (op = .bvand ∧ bop = (· &&& ·)) ∨ (op = .bvor ∧ bop = (· ||| ·)) ∨
        (op = .bvxor ∧ bop = (· ^^^ ·)) ∨ (op = .bvadd ∧ bop = (· + ·)) ∨
        (op = .bvmul ∧ bop = (· * ·))) :
      IsAcBinHom d op.toUInt16 bop fun i => (castDynVal? (.bv w) (ev i)).getD 0#w :=
    mkArith (by rcases hdom with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide)
      (by rcases hdom with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide)
      (by rcases hdom with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> rfl)
      fun _ hi _ hr => pureDag_bvBin hctx w hdom hi hr
  exact ⟨mkBool (Or.inl ⟨rfl, rfl⟩), mkBool (Or.inr (Or.inl ⟨rfl, rfl⟩)),
    mkBool (Or.inr (Or.inr ⟨rfl, rfl⟩)),
    mkArith (by decide) (by decide) rfl fun i hi nr hr => (hInt i hi nr hr).2.1,
    mkArith (by decide) (by decide) rfl fun i hi nr hr => (hInt i hi nr hr).2.2.2.1,
    mkArith (by decide) (by decide) rfl fun i hi nr hr => (hReal i hi nr hr).2.2.1,
    mkArith (by decide) (by decide) rfl fun i hi nr hr => (hReal i hi nr hr).2.2.2.2.1,
    fun w => ⟨mkBvA w (Or.inl ⟨rfl, rfl⟩), mkBvA w (Or.inr (Or.inl ⟨rfl, rfl⟩)),
      mkBvA w (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))),
      mkBvA w (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))),
      mkBvA w (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))))⟩⟩
private theorem pureDag_orHasDisjunct (hctx : PureDagEvalCtx d tm ev holds) {P : Nat → Prop}
    {tid : Nat} (hOr : DagOrHasDisjunct d P tid) :
    ∃ lit < d.nNodes, P lit ∧ (d.nodeSortExt tid = .bool → d.nodeSortExt lit = .bool) ∧
      (holds lit → holds tid) := by
  have hIn2 {t} (hLt : t < d.nNodes) {nr} (hRec : d.nodeRec? t = some nr)
      (hOp : nr.op = NodeOp.or.toUInt16) (hAr : nr.ar = .inline2) :
      d.nodeSortExt nr.a0.toNat = .bool ∧ d.nodeSortExt nr.a1.toNat = .bool ∧
      (holds nr.a0.toNat ∨ holds nr.a1.toNat → holds t) := by
    have hopS : NodeOp.ofUInt16? nr.op = some .or := by rw [hOp]; rfl
    rcases pureDag_in2_spec hctx hLt hRec hAr hopS (by decide) with ⟨hc0, hc1, pref, _, hprefS, hty⟩
    have hc0P : nr.a0.toNat < pref.size := by omega
    have hc1P : nr.a1.toNat < pref.size := by omega
    dsimp only [checkOpTypingB] at hty
    simp only [List.map_cons, List.map_nil, hc0P, hc1P, ↓reduceDIte,
      allEqSort, Bool.and_eq_true, beq_iff_eq] at hty
    have hs0 : d.nodeSortExt nr.a0.toNat = .bool := (hprefS _ hc0P).symm.trans hty.1.2.1
    have hs1 : d.nodeSortExt nr.a1.toNat = .bool := (hprefS _ hc1P).symm.trans hty.1.2.2.1
    have hevI := hctx.in2Eq t hLt nr .or ⟨.bool, holds nr.a0.toNat ∨ holds nr.a1.toNat⟩
      hRec hAr hopS (by decide) rfl hc0 hc1
      (by rw [pureDag_ev_bool hctx (Nat.lt_trans hc0 hLt) hs0,
              pureDag_ev_bool hctx (Nat.lt_trans hc1 hLt) hs1]
          dsimp only [evalTheoryOp?, Bind.bind, Option.bind]
          rw [castDynList?_two]; dsimp only; rw [foldLeft1_two]; rfl)
    exact ⟨hs0, hs1, fun h => (hctx.holdsEq t hLt).mpr (by rw [hevI]; exact h)⟩
  induction hOr with
  | @here tid hLt hP => exact ⟨tid, hLt, hP, id, id⟩
  | @inline2Left tid nr hLt hRec hOp hAr hA0Lt hP =>
    rcases hIn2 hLt hRec hOp hAr with ⟨hs0, _, hImp⟩
    exact ⟨nr.a0.toNat, hA0Lt, hP, fun _ => hs0, fun h => hImp (Or.inl h)⟩
  | @inline2Right tid nr hLt hRec hOp hAr _ ih =>
    rcases ih with ⟨lit, hLitLt, hP, hSortImp, hHoldImp⟩
    rcases hIn2 hLt hRec hOp hAr with ⟨_, hs1, hImp⟩
    exact ⟨lit, hLitLt, hP, fun _ => hSortImp hs1, fun h => hImp (Or.inr (hHoldImp h))⟩
  | @pooled tid nr k lk hLt hRec hOp hAr hk hPool hLkLt hP =>
    rcases pureDag_pooled_uniform hctx hLt hRec hAr (by rw [hOp]; rfl : _ = some .or)
      (by decide) rfl rfl .bool holds (fun _ hk' hsk => pureDag_ev_bool hctx hk' hsk)
      with ⟨cs, _, hallBool, hpoolGet, _, hevPool⟩
    rcases hpoolGet k hk with ⟨ck, hck, hcsk⟩; rw [hPool, Option.some.injEq] at hck; subst hck
    have hlkMem : lk.toNat ∈ cs := List.mem_of_getElem? hcsk
    have hevI := hevPool ⟨.bool, foldLeft1 Ops.Core.smtOr False (cs.map holds)⟩
      (by dsimp only [evalTheoryOp?, Bind.bind, Option.bind]
          rw [castDynList?_map_uniform .bool holds cs])
    refine ⟨lk.toNat, hLkLt, hP, fun _ => hallBool _ hlkMem, fun h => ?_⟩
    apply (hctx.holdsEq tid hLt).mpr; rw [hevI]; dsimp only [dynHolds]
    have hm : holds lk.toNat ∈ cs.map holds := List.mem_map.mpr ⟨lk.toNat, hlkMem, rfl⟩
    cases hps : cs.map holds with
    | nil => rw [hps] at hm; cases hm
    | cons p0 prest =>
      apply foldLeft1_smtOr_aux p0 prest; rw [hps] at hm
      rcases List.mem_cons.mp hm with heq | htail
      · exact Or.inl (heq ▸ h)
      · exact Or.inr ⟨holds lk.toNat, htail, h⟩
end PureDag
/-! ### 3.1 `.qfBasic` (`DagTablesWf`) Instantiations -/
section QfBasic
variable {p : Prob} {c : Cert} {allSorts : Array SmtSort} {allSyms : Array (SymKind × FunSig)}
  {allNodes : Array ValidNodeInfo}
public theorem validateTables?_of_dagTablesWf (hdag : DagTablesWf p c allSorts allSyms allNodes) :
    ({ prob := p, cert := c } : DagView).validateTables? = some (allSorts, allSyms, allNodes) ∧
    ∀ nid, ({ prob := p, cert := c } : DagView).nodeSortExt nid =
      ({ prob := p, cert := c } : DagView).nodeSort nid := by
  rcases hdag with ⟨_, hcWf, pSorts, pSyms, pNodes, hvp, hsC, hsyC, hnC⟩
  have hcWfB : c.wellFramedB = true := hcWf
  have hvt : ({ prob := p, cert := c } : DagView).validateTables? =
      some (allSorts, allSyms, allNodes) := by
    unfold DagView.validateTables?; dsimp only
    simp only [hcWfB, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bind.bind, Option.bind,
      hvp, hsC, hsyC, hnC]
  rcases validateProbTables?_inv hvp with ⟨_, _, _, _, _, _, hsP, _, _, _, _⟩
  have hExt (rs : List SortRec) : ∀ (acc out : Array SmtSort),
      resolveSortTable? rs acc = some out → out = resolveSortsTotalMode .fullDtQuant rs acc := by
    induction rs with
    | nil => intro _ _ h; exact (Option.some.inj h).symm
    | cons r _ ih =>
      intro acc out h; unfold resolveSortTable? at h
      cases hr : resolveSortRec? acc r with
      | none => simp [hr] at h
      | some s =>
        simp only [hr] at h
        have hsExt : resolveSortRecMode? .fullDtQuant acc r = some s := by
          have hself : (r.self.toNat != acc.size) = false := (ite_none_eq hr).1
          unfold resolveSortRecMode?; simp only [hself, Bool.false_eq_true, ↓reduceIte]
          cases hk : r.kind <;> first | exact hr |
            (unfold resolveSortRec? at hr; simp [hself, hk] at hr)
        unfold resolveSortsTotalMode; rw [hsExt]; exact ih (acc.push s) out h
  have hp1 := (resolveSortTable?_inv _ _ _ hsP).1; have hc1 := (resolveSortTable?_inv _ _ _ hsC).1
  have hp2 := hExt _ _ _ hsP; have hc2 := hExt _ _ _ hsC
  refine ⟨hvt, fun nid => ?_⟩
  unfold DagView.nodeSortExt DagView.nodeSort DagView.sortOfExt DagView.sortOf
  cases ({ prob := p, cert := c } : DagView).nodeRec? nid with
  | none => rfl
  | some _ =>
    dsimp only; rw [← show allSorts = ({ prob := p, cert := c } : DagView).resolvedSortsExt by
      rw [hc2, hp2]; rfl, ← show allSorts = ({ prob := p, cert := c } : DagView).resolvedSorts by
      rw [hc1, hp1]; rfl]
public theorem pureDagEvalCtx_qfBasic (hdag : DagTablesWf p c allSorts allSyms allNodes)
    (M : Model (⟨p, c⟩ : DagView).sig) (env : VarEnv M.R M.U M.D) :
    PureDagEvalCtx ⟨p, c⟩ (toTheoryModel M) (fun i => (⟨p, c⟩ : DagView).evalDagNode M i env)
      (fun i => (⟨p, c⟩ : DagView).holdsNode M i env) := by
  let d : DagView := ⟨p, c⟩; rcases validateTables?_of_dagTablesWf hdag with ⟨hvt, hnsEq⟩
  have hszN := dagTablesWf_allNodes_size hdag
  refine
    { sortEq := fun i hi => ?_, holdsEq := fun _ _ => Iff.rfl,
      nodeValid := fun i hi nr hr _ _ _ _ => ?_, litEq := fun i _ nr limbs hr har hl => ?_,
      in1Eq := fun i _ nr op dv hr har hop hni hc0 hev => ?_,
      in2Eq := fun i _ nr op dv hr har hop _ hni hc0 hc1 hev => ?_,
      poolEq := fun i _ nr op bcs dv hr har hop _ hnb hni hbcs hev => ?_ }
  · have hiA : i < allNodes.size := by rw [hszN]; exact hi
    rcases d.allNodes_node_spec hvt hi with ⟨_, _, _, hget, hsInfo, _, _⟩
    rw [dagEvalNode_sort hdag M i hiA env,
      Option.some.inj ((Array.getElem?_eq_getElem hiA).symm.trans hget), hsInfo, hnsEq]
  · rcases d.allNodes_node_local_spec hvt hi with
      ⟨r', info, locSorts, locSyms, pref, hr', _, _, _, hpsz, hppfx, _, hls, hvn⟩
    cases Option.some.inj (hr'.symm.trans hr)
    refine ⟨info, locSorts, locSyms, pref, hpsz, fun c0 hc0 => ?_,
      fun h => (hls h).trans (hnsEq i).symm, hvn⟩
    rcases d.allNodes_node_spec hvt (Nat.lt_trans (hpsz ▸ hc0) hi) with ⟨_, _, _, hgetC, hsC, _, _⟩
    rw [Option.some.inj ((hppfx.2 c0 hc0).symm.trans hgetC), hsC, hnsEq]
  · refine ⟨fun hop => d.evalDagNode_intPos M hr hop har hl env,
      fun hop => d.evalDagNode_intNeg M hr hop har hl env, fun q hop hq => ?_,
      fun w hop hbw => d.evalDagNode_bvLit M hr hop har ((hnsEq i).symm.trans hbw) hl env⟩
    rw [d.evalDagNode_eq M i env]; unfold evalDagStep evalDagStep?; dsimp only [d]
    simp only [hr, hop, NodeOp.ofUInt16?_toUInt16, har, hl, hq, bind, Option.bind]; rfl
  · rw [d.evalDagNode_eq M i env]; unfold evalDagStep evalDagStep?; dsimp only [d]
    simp only [hr, hop, har, hc0, ↓reduceDIte, bind, Option.bind]
    rw [(evalDagPureOp?_of_not_indexed d M hni _ _ _).trans (hnsEq i ▸ hev)]; rfl
  · rw [d.evalDagNode_eq M i env]; unfold evalDagStep evalDagStep?; dsimp only [d]
    simp only [hr, hop, har, hc0, hc1, ↓reduceDIte, bind, Option.bind]
    rw [(evalDagPureOp?_of_not_indexed d M hni _ _ _).trans (hnsEq i ▸ hev)]; rfl
  · rw [d.evalDagNode_eq M i env]; unfold evalDagStep evalDagStep?; dsimp only [d]
    have hnotFa : (op == .forallOp) = false := beq_false_of_ne fun h => by subst h; cases hnb
    have hnotEx : (op == .existsOp) = false := beq_false_of_ne fun h => by subst h; cases hnb
    simp only [hr, hop, har, hbcs, hnotFa, hnotEx, Bool.false_eq_true, ↓reduceIte,
      bind, Option.bind]
    rw [(evalDagPureOp?_of_not_indexed d M hni _ _ _).trans (hnsEq i ▸ hev)]; rfl
public theorem isIntHom_evalDagTermVal (hdag : DagTablesWf p c allSorts allSyms allNodes)
    (M : Model (⟨p, c⟩ : DagView).sig) (env : VarEnv M.R M.U M.D := VarEnv.empty) :
    IsIntHom ⟨p, c⟩ ((⟨p, c⟩ : DagView).evalIntVal M env) :=
  pureDag_isIntHom (pureDagEvalCtx_qfBasic hdag M env)
public theorem isRealHom_evalDagTermVal (hdag : DagTablesWf p c allSorts allSyms allNodes)
    (M : Model (⟨p, c⟩ : DagView).sig) (env : VarEnv M.R M.U M.D := VarEnv.empty) :
    letI : RealField M.R := M.realField
    IsRealHom ⟨p, c⟩ ((⟨p, c⟩ : DagView).evalIntVal M env) ((⟨p, c⟩ : DagView).evalRealVal M env) :=
  pureDag_isRealHom (pureDagEvalCtx_qfBasic hdag M env)
public theorem isBvHom_evalDagTermVal (hdag : DagTablesWf p c allSorts allSyms allNodes)
    (M : Model (⟨p, c⟩ : DagView).sig) (w : Nat) (env : VarEnv M.R M.U M.D := VarEnv.empty) :
    IsBvHom ⟨p, c⟩ w ((⟨p, c⟩ : DagView).evalBvVal M w env) :=
  pureDag_isBvHom (pureDagEvalCtx_qfBasic hdag M env) w
public theorem isAcBinHom_evalDagTermVal (hdag : DagTablesWf p c allSorts allSyms allNodes)
    (M : Model (⟨p, c⟩ : DagView).sig) (env : VarEnv M.R M.U M.D := VarEnv.empty) :
    let d : DagView := ⟨p, c⟩; letI : RealField M.R := M.realField
    let b := d.evalBoolVal M env; let z := d.evalIntVal M env; let r := d.evalRealVal M env
    IsAcBinHom d NodeOp.and.toUInt16 Bool.and b ∧ IsAcBinHom d NodeOp.or.toUInt16 Bool.or b ∧
    IsAcBinHom d NodeOp.xor.toUInt16 bne b ∧ IsAcBinHom d NodeOp.intAdd.toUInt16 (· + ·) z ∧
    IsAcBinHom d NodeOp.intMul.toUInt16 (· * ·) z ∧ IsAcBinHom d NodeOp.realAdd.toUInt16 (· + ·) r ∧
    IsAcBinHom d NodeOp.realMul.toUInt16 (· * ·) r ∧
    ∀ w : Nat, let bv := d.evalBvVal M w env
      IsAcBinHom d NodeOp.bvand.toUInt16 (· &&& ·) bv ∧
      IsAcBinHom d NodeOp.bvor.toUInt16 (· ||| ·) bv ∧
      IsAcBinHom d NodeOp.bvxor.toUInt16 (· ^^^ ·) bv ∧
      IsAcBinHom d NodeOp.bvadd.toUInt16 (· + ·) bv ∧
      IsAcBinHom d NodeOp.bvmul.toUInt16 (· * ·) bv :=
  pureDag_isAcBinHom (pureDagEvalCtx_qfBasic hdag M env)
public theorem dagOrHasDisjunct_holdsNode (hdag : DagTablesWf p c allSorts allSyms allNodes)
    (M : Model (⟨p, c⟩ : DagView).sig) {P : Nat → Prop} {tid : Nat}
    (hOr : DagOrHasDisjunct ⟨p, c⟩ P tid) (env : VarEnv M.R M.U M.D := VarEnv.empty) :
    ∃ lit < (⟨p, c⟩ : DagView).nNodes, P lit ∧
      ((⟨p, c⟩ : DagView).nodeSort tid = .bool → (⟨p, c⟩ : DagView).nodeSort lit = .bool) ∧
      ((⟨p, c⟩ : DagView).holdsNode M lit env → (⟨p, c⟩ : DagView).holdsNode M tid env) := by
  have hnsEq := (validateTables?_of_dagTablesWf hdag).2
  rcases pureDag_orHasDisjunct (pureDagEvalCtx_qfBasic hdag M env) hOr with ⟨lit, hlt, hP, hs, hH⟩
  rw [hnsEq tid, hnsEq lit] at hs; exact ⟨lit, hlt, hP, hs, hH⟩
public theorem dagClauseJustifies_holdsTerm (hdag : DagTablesWf p c allSorts allSyms allNodes)
    (M : Model (⟨p, c⟩ : DagView).sig) {premTerms : List TermId} {concl : TermId}
    {matchPrem matchConcl : Nat → Prop}
    (hJust : DagClauseJustifies ⟨p, c⟩ premTerms concl matchPrem matchConcl)
    (hPrems : ∀ t ∈ premTerms, (⟨p, c⟩ : DagView).holdsTerm M t)
    (hNotConcl : ¬ (⟨p, c⟩ : DagView).holdsTerm M concl) : let d : DagView := ⟨p, c⟩
    (∃ ft < d.nNodes, matchPrem ft ∧ d.holdsNode M ft VarEnv.empty) ∨
    (∃ ct < d.nNodes, matchConcl ct ∧ (d.nodeSort concl.toNat = .bool → d.nodeSort ct = .bool) ∧
      ¬ d.holdsNode M ct VarEnv.empty) := by
  rcases hJust with ⟨t, htMem, htLt, hmP⟩ | hOr
  · exact Or.inl ⟨t.toNat, htLt, hmP, hPrems t htMem⟩
  · rcases dagOrHasDisjunct_holdsNode hdag M hOr VarEnv.empty with ⟨ct, hctLt, hmC, hsImp, hImp⟩
    exact Or.inr ⟨ct, hctLt, hmC, hsImp, fun hCt => hNotConcl (hImp hCt)⟩
end QfBasic
/-! ### 3.2 `.fullDtQuant` (`evalValExt` / `holdsNodeExt`) Instantiations -/
section FullHoms
variable {d : DagView} {allSorts : Array SmtSort} {allSyms : Array (SymKind × FunSig)}
  {allNodes : Array ValidNodeInfo}
public theorem holdsNodeExt_iff_dynHolds
    (hvt : validateDagTablesMode? .fullDtQuant d = some (allSorts, allSyms, allNodes))
    (hsb : d.StrictBinders) (M : Model d.sigExt) {i : Nat} (hi : i < d.nNodes)
    (env : VarEnv M.R M.U M.D) :
    d.holdsNodeExt M i env ↔ dynHolds ⟨d.nodeSortExt i, d.evalValExt M i env⟩ := by
  unfold DagView.holdsNodeExt; rw [(evalNodeExt?_some_of_validate hvt hsb M hi env).2]
public theorem pureDagEvalCtx_fullDtQuant
    (hvt : validateDagTablesMode? .fullDtQuant d = some (allSorts, allSyms, allNodes))
    (hsb : d.StrictBinders) (M : Model d.sigExt) (env : VarEnv M.R M.U M.D) :
    PureDagEvalCtx d (toTheoryModel M) (fun i => ⟨d.nodeSortExt i, d.evalValExt M i env⟩)
      (fun i => d.holdsNodeExt M i env) := by
  have hevSome (k : Nat) (hk : k < d.nNodes) :
      d.evalNodeExt? M k env = some ⟨d.nodeSortExt k, d.evalValExt M k env⟩ :=
    (evalNodeExt?_some_of_validate hvt hsb M hk env).2
  have stepOf (i : Nat) (hi : i < d.nNodes) :
      some ⟨d.nodeSortExt i, d.evalValExt M i env⟩ =
        evalDagStepExt? d M i (fun y _ env' => d.evalNodeExt? M y env') env := by
    have h := (hevSome i hi).symm; rw [evalNodeExt?_eq d M i env] at h; exact h
  have fin {i : Nat} {op : NodeOp} {cs : List Nat} {vs : List (DynVal M.R M.U M.D)}
      {dv : DynVal M.R M.U M.D} (hni : isIndexedPureOp op = false)
      (hs : some ⟨d.nodeSortExt i, d.evalValExt M i env⟩ =
        evalDagPureOp? d M op (d.nodeSortExt i) cs vs)
      (hev : evalTheoryOp? (toTheoryModel M) op (d.nodeSortExt i) vs = some dv) :
      (⟨d.nodeSortExt i, d.evalValExt M i env⟩ : DynVal M.R M.U M.D) = dv :=
    Option.some.inj (hs.trans ((evalDagPureOp?_of_not_indexed d M hni _ _ _).trans hev))
  refine
    { sortEq := fun _ _ => rfl, holdsEq := fun _ hi => holdsNodeExt_iff_dynHolds hvt hsb M hi env,
      nodeValid := fun i hi nr hr hnoT hnoU hnoSR hnoSA => ?_,
      litEq := fun i hi nr limbs hr har hl => ?_,
      in1Eq := fun i hi nr op dv hr har hop hni hc0 hev => ?_,
      in2Eq := fun i hi nr op dv hr har hop hnoT hni hc0 hc1 hev => ?_,
      poolEq := fun i hi nr op bcs dv hr har hop hnoU hnb hni hbcs hev => ?_ }
  · rcases allNodes_full_local_spec hvt hi with
      ⟨r', info, locSorts, locSyms, _, pref, hr', _, _, _, hpsz, hppfx, _, hls, hrec⟩
    cases Option.some.inj (hr'.symm.trans hr)
    rcases validateNodeRecMode?_full_meta hrec with ⟨_, _, _, _, _, _, hfb, _⟩
    refine ⟨info, locSorts, locSyms, pref, hpsz, fun c0 hc0 => ?_, hls, hfb hnoT hnoU hnoSR hnoSA⟩
    rcases allNodes_full_local_spec hvt (Nat.lt_trans (hpsz ▸ hc0) hi) with
      ⟨_, _, _, _, _, _, _, hgetC, hsC, _, _, _, _, _, _⟩
    rw [Option.some.inj ((hppfx.2 c0 hc0).symm.trans hgetC), hsC]
  · have hstep := (stepOf i hi).symm
    unfold evalDagStepExt? at hstep; rw [hr] at hstep; dsimp only [Bind.bind, Option.bind] at hstep
    exact ⟨fun hop => by
        rw [hop, NodeOp.ofUInt16?_toUInt16, har] at hstep
        dsimp only [Bind.bind, Option.bind] at hstep
        rw [hl] at hstep; exact (Option.some.inj hstep).symm,
      fun hop => by
        rw [hop, NodeOp.ofUInt16?_toUInt16, har] at hstep
        dsimp only [Bind.bind, Option.bind] at hstep
        rw [hl] at hstep; exact (Option.some.inj hstep).symm,
      fun _ hop hq => by
        rw [hop, NodeOp.ofUInt16?_toUInt16, har] at hstep
        dsimp only [Bind.bind, Option.bind] at hstep
        rw [hl] at hstep; dsimp only [Bind.bind, Option.bind] at hstep
        rw [hq] at hstep; exact (Option.some.inj hstep).symm,
      fun _ hop hbw => by
        rw [hop, NodeOp.ofUInt16?_toUInt16, har] at hstep
        dsimp only [Bind.bind, Option.bind] at hstep
        rw [hl] at hstep; dsimp only [Bind.bind, Option.bind] at hstep
        simp only [hbw, Option.some.injEq] at hstep; exact hstep.symm⟩
  · have hstep := stepOf i hi
    unfold evalDagStepExt? at hstep; rw [hr] at hstep; dsimp only [Bind.bind, Option.bind] at hstep
    rw [hop, har] at hstep; dsimp only [Bind.bind, Option.bind] at hstep
    simp only [hc0, ↓reduceDIte, hevSome nr.a0.toNat (Nat.lt_trans hc0 hi)] at hstep
    exact fin hni hstep hev
  · have hstep := stepOf i hi
    unfold evalDagStepExt? at hstep; rw [hr] at hstep; dsimp only [Bind.bind, Option.bind] at hstep
    rw [hop, har] at hstep; dsimp only [Bind.bind, Option.bind] at hstep
    have hnoTB : (op == .dtTester) = false := beq_false_of_ne hnoT
    simp only [hnoTB, Bool.false_eq_true, ↓reduceIte, hc0, hc1, ↓reduceDIte,
      hevSome nr.a0.toNat (Nat.lt_trans hc0 hi),
      hevSome nr.a1.toNat (Nat.lt_trans hc1 hi)] at hstep
    exact fin hni hstep hev
  · have hstep := stepOf i hi
    unfold evalDagStepExt? at hstep; rw [hr] at hstep; dsimp only [Bind.bind, Option.bind] at hstep
    rw [hop, har] at hstep; dsimp only [Bind.bind, Option.bind] at hstep
    have hnoUB : (op == .dtUpdater) = false := beq_false_of_ne hnoU
    have hnotFa : (op == .forallOp) = false := beq_false_of_ne fun h => by subst h; cases hnb
    have hnotEx : (op == .existsOp) = false := beq_false_of_ne fun h => by subst h; cases hnb
    have hnotQ : (op == .forallOp || op == .existsOp) = false := by rw [hnotFa, hnotEx]; rfl
    have hel := evalBoundedList?_of_some (f := fun y _ => d.evalNodeExt? M y env)
      (g := fun y _ => ⟨d.nodeSortExt y, d.evalValExt M y env⟩)
      bcs fun x _ => hevSome x.1 (Nat.lt_trans x.2 hi)
    rw [ite_eq_right (by rw [hnoUB]; decide), hbcs] at hstep
    dsimp only [Bind.bind, Option.bind] at hstep
    rw [ite_eq_right (by rw [hnotQ]; decide), hel] at hstep
    dsimp only [Bind.bind, Option.bind] at hstep
    exact fin hni hstep hev
public theorem isIntHom_evalValExt
    (hvt : validateDagTablesMode? .fullDtQuant d = some (allSorts, allSyms, allNodes))
    (hsb : d.StrictBinders) (M : Model d.sigExt) (env : VarEnv M.R M.U M.D := VarEnv.empty) :
    IsIntHom d (d.evalIntValExt M env) :=
  pureDag_isIntHom (pureDagEvalCtx_fullDtQuant hvt hsb M env)
public theorem isRealHom_evalValExt
    (hvt : validateDagTablesMode? .fullDtQuant d = some (allSorts, allSyms, allNodes))
    (hsb : d.StrictBinders) (M : Model d.sigExt) (env : VarEnv M.R M.U M.D := VarEnv.empty) :
    letI : RealField M.R := M.realField
    IsRealHom d (d.evalIntValExt M env) (d.evalRealValExt M env) :=
  pureDag_isRealHom (pureDagEvalCtx_fullDtQuant hvt hsb M env)
public theorem isBvHom_evalValExt
    (hvt : validateDagTablesMode? .fullDtQuant d = some (allSorts, allSyms, allNodes))
    (hsb : d.StrictBinders) (M : Model d.sigExt) (w : Nat)
    (env : VarEnv M.R M.U M.D := VarEnv.empty) : IsBvHom d w (d.evalBvValExt M w env) :=
  pureDag_isBvHom (pureDagEvalCtx_fullDtQuant hvt hsb M env) w
public theorem isAcBinHom_evalValExt
    (hvt : validateDagTablesMode? .fullDtQuant d = some (allSorts, allSyms, allNodes))
    (hsb : d.StrictBinders) (M : Model d.sigExt) (env : VarEnv M.R M.U M.D := VarEnv.empty) :
    letI : RealField M.R := M.realField
    let b := d.evalBoolValExt M env; let z := d.evalIntValExt M env; let r := d.evalRealValExt M env
    IsAcBinHom d NodeOp.and.toUInt16 Bool.and b ∧ IsAcBinHom d NodeOp.or.toUInt16 Bool.or b ∧
    IsAcBinHom d NodeOp.xor.toUInt16 bne b ∧ IsAcBinHom d NodeOp.intAdd.toUInt16 (· + ·) z ∧
    IsAcBinHom d NodeOp.intMul.toUInt16 (· * ·) z ∧ IsAcBinHom d NodeOp.realAdd.toUInt16 (· + ·) r ∧
    IsAcBinHom d NodeOp.realMul.toUInt16 (· * ·) r ∧
    ∀ w : Nat, let bv := d.evalBvValExt M w env
      IsAcBinHom d NodeOp.bvand.toUInt16 (· &&& ·) bv ∧
      IsAcBinHom d NodeOp.bvor.toUInt16 (· ||| ·) bv ∧
      IsAcBinHom d NodeOp.bvxor.toUInt16 (· ^^^ ·) bv ∧
      IsAcBinHom d NodeOp.bvadd.toUInt16 (· + ·) bv ∧
      IsAcBinHom d NodeOp.bvmul.toUInt16 (· * ·) bv :=
  pureDag_isAcBinHom (pureDagEvalCtx_fullDtQuant hvt hsb M env)
public theorem dagOrHasDisjunct_holdsNodeExt
    (hvt : validateDagTablesMode? .fullDtQuant d = some (allSorts, allSyms, allNodes))
    (hsb : d.StrictBinders) (M : Model d.sigExt) {P : Nat → Prop} {tid : Nat}
    (hOr : DagOrHasDisjunct d P tid) (env : VarEnv M.R M.U M.D := VarEnv.empty) :
    ∃ lit < d.nNodes, P lit ∧ (d.nodeSortExt tid = .bool → d.nodeSortExt lit = .bool) ∧
      (d.holdsNodeExt M lit env → d.holdsNodeExt M tid env) :=
  pureDag_orHasDisjunct (pureDagEvalCtx_fullDtQuant hvt hsb M env) hOr
public theorem dagClauseJustifies_holdsExt
    (hvt : validateDagTablesMode? .fullDtQuant d = some (allSorts, allSyms, allNodes))
    (hsb : d.StrictBinders) (M : Model d.sigExt)
    {premTerms : List TermId} {concl : TermId} {matchPrem matchConcl : Nat → Prop}
    (hJust : DagClauseJustifies d premTerms concl matchPrem matchConcl)
    (hPrems : ∀ t ∈ premTerms, d.holdsTermExt M t) (hNotConcl : ¬ d.holdsTermExt M concl) :
    (∃ ft < d.nNodes, matchPrem ft ∧ d.holdsNodeExt M ft VarEnv.empty) ∨
    (∃ ct < d.nNodes, matchConcl ct ∧ (d.nodeSortExt concl.toNat = .bool →
      d.nodeSortExt ct = .bool) ∧ ¬ d.holdsNodeExt M ct VarEnv.empty) := by
  rcases hJust with ⟨t, htMem, htLt, hmP⟩ | hOr
  · exact Or.inl ⟨t.toNat, htLt, hmP, hPrems t htMem⟩
  · rcases dagOrHasDisjunct_holdsNodeExt hvt hsb M hOr VarEnv.empty with
      ⟨ct, hctLt, hmC, hsImp, hImp⟩
    exact Or.inr ⟨ct, hctLt, hmC, hsImp, fun hCt => hNotConcl (hImp hCt)⟩
public theorem allNodes_full_sort_spec
    (hvt : validateDagTablesMode? .fullDtQuant d = some (allSorts, allSyms, allNodes)) :
    allNodes.size = d.nNodes ∧
    ∀ nid (hn : nid < allNodes.size), allNodes[nid].sort = d.nodeSortExt nid := by
  rcases validateDagTablesMode?_full_decomp hvt with ⟨_, _, _, _, _, haNSz, _⟩
  refine ⟨haNSz, fun nid hn => ?_⟩
  rcases allNodes_full_local_spec hvt (Nat.lt_of_lt_of_eq hn haNSz) with
    ⟨_, _, _, _, _, _, _, hget, hsEq, _, _, _, _, _, _⟩
  rw [Option.some.inj ((Array.getElem?_eq_getElem hn).symm.trans hget), hsEq]
public theorem holdsTermExt_implies_of
    (hvt : validateDagTablesMode? .fullDtQuant d = some (allSorts, allSyms, allNodes))
    (hsb : d.StrictBinders) (M : Model d.sigExt) {concl lhs rhs : TermId}
    (hConcl : concl.toNat < d.nNodes) (hImp : isImpliesNodeB d.prob d.cert concl lhs rhs = true)
    (hFn : d.holdsTermExt M lhs → d.holdsTermExt M rhs) : d.holdsTermExt M concl := by
  have hrecInfo : ∃ r : NodeRec, d.nodeRec? concl.toNat = some r ∧
      r.op = NodeOp.implies.toUInt16 ∧ r.ar = .inline2 ∧ r.a0 = lhs ∧ r.a1 = rhs := by
    unfold isImpliesNodeB at hImp; by_cases hp : concl.toNat < d.prob.nodes.size
    · simp only [hp, ↓reduceDIte, Bool.and_eq_true, beq_iff_eq] at hImp
      exact ⟨d.prob.nodes[concl.toNat], d.nodeRec?_prob hp, hImp.1.1.1,
        (arityCode_beq_iff _ _).mp hImp.1.1.2, hImp.1.2, hImp.2⟩
    · have hge := Nat.le_of_not_lt hp
      have hc : concl.toNat - d.prob.nodes.size < d.cert.nodesX.size := by
        unfold DagView.nNodes at hConcl; omega
      simp only [hp, hc, ↓reduceDIte, Bool.and_eq_true, beq_iff_eq] at hImp
      exact ⟨d.cert.nodesX[concl.toNat - d.prob.nodes.size], d.nodeRec?_cert hge hConcl,
        hImp.1.1.1, (arityCode_beq_iff _ _).mp hImp.1.1.2, hImp.1.2, hImp.2⟩
  rcases hrecInfo with ⟨r, hr, hop, har, ha0, ha1⟩
  have hctx := pureDagEvalCtx_fullDtQuant hvt hsb M VarEnv.empty
  have hopS : NodeOp.ofUInt16? r.op = some .implies := by rw [hop]; rfl
  rcases pureDag_in2_spec hctx hConcl hr har hopS (by decide) with ⟨hc0, hc1, pref, _, hprefS, hty⟩
  have hc0P : r.a0.toNat < pref.size := (by omega); have hc1P : r.a1.toNat < pref.size := by omega
  dsimp only [checkOpTypingB] at hty
  simp only [List.map_cons, List.map_nil, hc0P, hc1P, ↓reduceDIte,
    Bool.and_eq_true, beq_iff_eq, List.cons.injEq, and_true] at hty
  have hs0 : d.nodeSortExt lhs.toNat = .bool := by rw [← ha0, ← hprefS _ hc0P]; exact hty.1.1
  have hs1 : d.nodeSortExt rhs.toNat = .bool := by rw [← ha1, ← hprefS _ hc1P]; exact hty.1.2
  have hevC := hctx.in2Eq concl.toNat hConcl r .implies
    ⟨.bool, d.holdsTermExt M lhs → d.holdsTermExt M rhs⟩ hr har hopS (by decide) rfl hc0 hc1
    (by rw [ha0, ha1, pureDag_ev_bool hctx (by rw [← ha0]; omega) hs0,
            pureDag_ev_bool hctx (by rw [← ha1]; omega) hs1]
        dsimp only [evalTheoryOp?, Bind.bind, Option.bind]; rw [castDynList?_two]; rfl)
  exact (holdsNodeExt_iff_dynHolds hvt hsb M hConcl VarEnv.empty).mpr
    ((congrArg dynHolds hevC).symm ▸ hFn)
public theorem holdsTermExt_false_elim {M : Model d.sigExt} {tid : TermId}
    (hf : d.isFalseNodeB tid = true) : ¬ d.holdsTermExt M tid := by
  unfold DagView.isFalseNodeB at hf
  cases hr : d.nodeRec? tid.toNat with
  | none => rw [hr] at hf; cases hf
  | some r =>
    rw [hr] at hf; simp only [Bool.and_eq_true, beq_iff_eq, arityCode_beq_iff] at hf
    unfold DagView.holdsTermExt DagView.holdsNodeExt
    rw [evalNodeExt?_eq d M tid.toNat VarEnv.empty]; unfold evalDagStepExt?
    rw [hr]; dsimp only [Bind.bind, Option.bind]
    rw [hf.1.1.1, NodeOp.ofUInt16?_toUInt16, hf.1.1.2]; dsimp only [Bind.bind, Option.bind]
    exact False.elim
end FullHoms
/-! ## 4. Compile-Time `#assert_std3` Kernel Axiom Audits -/
#assert_std3 isIntHom_evalDagTermVal
#assert_std3 isRealHom_evalDagTermVal
#assert_std3 isBvHom_evalDagTermVal
#assert_std3 isAcBinHom_evalDagTermVal
#assert_std3 dagOrHasDisjunct_holdsNode
#assert_std3 dagClauseJustifies_holdsTerm
#assert_std3 evalNodeExt?_typed
#assert_std3 isIntHom_evalValExt
#assert_std3 isRealHom_evalValExt
#assert_std3 isBvHom_evalValExt
#assert_std3 isAcBinHom_evalValExt
#assert_std3 dagOrHasDisjunct_holdsNodeExt
#assert_std3 dagClauseJustifies_holdsExt
#assert_std3 allNodes_full_sort_spec
#assert_std3 holdsTermExt_implies_of
#assert_std3 holdsTermExt_false_elim
end LeanQbe.T.Examples.Cpc.CheckCore.Proofs
