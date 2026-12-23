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
    isBinderNodeOp op = false :=
  Bool.eq_false_iff.mpr fun h =>
    ((Wire.isBinderNodeOp_eq_true_iff op).mp h).elim hF fun h' => h'.elim hE hL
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
      evalDagPureOp? d M op declSort children vals := rfl
  exact ⟨v, heq ▸ hv⟩
public theorem evalNodeExt?_eq (d : DagView) (M : Model d.sigExt) (i : Nat)
    (env : VarEnv M.R M.U M.D) : d.evalNodeExt? M i env =
      evalDagStepExt? d M i (fun y _ env' => d.evalNodeExt? M y env') env :=
  congrFun (WellFounded.fix_eq Nat.lt_wfRel.wf (evalDagStepExt? d M) i) env
private theorem dynVal_eq_cast_loc {R : Type} {U D : Nat → Type} {σ₁ σ₂ : SmtSort}
    (h : σ₁ = σ₂) (v : Value R U D σ₁) : (⟨σ₁, v⟩ : DynVal R U D) = ⟨σ₂, h ▸ v⟩ := by subst h; rfl
private theorem add_succ_eq (a b : Nat) : a + 1 + b = a + (b + 1) := by
  rw [Nat.add_assoc, Nat.add_comm 1 b]
private theorem eq_of_bne_false {α : Type} [BEq α] [LawfulBEq α] {a b : α}
    (h : (a != b) = false) : a = b := by
  unfold bne at h; cases hab : (a == b) <;> simp [hab] at h; exact beq_iff_eq.mp hab
private theorem resolveSortsTotalMode_step (mode : WfMode) (rs : List SortRec)
    (acc : Array SmtSort) : ArrayPrefix acc (resolveSortsTotalMode mode rs acc) ∧
      (resolveSortsTotalMode mode rs acc).size = acc.size + rs.length := by
  induction rs generalizing acc with
  | nil => exact ⟨arrayPrefix_refl acc, by dsimp only [resolveSortsTotalMode]; simp⟩
  | cons r rs ih =>
    rcases ih (acc.push ((resolveSortRecMode? mode acc r).getD .bool)) with ⟨hpfx, hsz⟩
    exact ⟨arrayPrefix_trans (arrayPrefix_push acc _) hpfx, by
      dsimp only [resolveSortsTotalMode]; rw [hsz, Array.size_push, List.length_cons, add_succ_eq]⟩
private theorem prob_resolvedSortsExt_size (p : Prob) : p.resolvedSortsExt.size = p.sorts.size := by
  simpa [Prob.resolvedSortsExt] using (resolveSortsTotalMode_step .fullDtQuant p.sorts.toList #[]).2
private theorem dag_resolvedSortsExt_size (d : DagView) : d.resolvedSortsExt.size = d.nSorts := by
  unfold DagView.resolvedSortsExt DagView.nSorts
  have h1 := (resolveSortsTotalMode_step .fullDtQuant d.cert.sortsX.toList
    (resolveSortsTotalMode .fullDtQuant d.prob.sorts.toList #[])).2
  have h2 := (resolveSortsTotalMode_step .fullDtQuant d.prob.sorts.toList #[]).2
  simp only [Array.size_empty, Nat.zero_add, Array.length_toList] at h1 h2; rw [h1, h2]
private theorem sortOfExt_prob (d : DagView) {sid : Nat} (h : sid < d.prob.sorts.size) :
    d.sortOfExt sid = d.prob.sortOfExt sid := by
  unfold DagView.sortOfExt Prob.sortOfExt DagView.resolvedSortsExt Prob.resolvedSortsExt
  have hlt := (prob_resolvedSortsExt_size d.prob).symm ▸ h; unfold Prob.resolvedSortsExt at hlt
  rw [(resolveSortsTotalMode_step .fullDtQuant d.cert.sortsX.toList _).1.2 sid hlt,
    Array.getElem?_eq_getElem hlt]
private theorem sigExt_funs_get_eq_symFunSigExt (d : DagView) {k : Nat} (hk : k < d.nSyms) :
    d.sigExt.funs.get ⟨k, by rw [d.sigExt_funs_length]; exact hk⟩ = d.symFunSigExt k := by
  by_cases hp : k < d.prob.syms.size
  · simpa [DagView.symFunSigExt, hp, Prob.sigExt] using
      funs_get_eq_of_take (k := k) d.sigExt_funs_take (by simp [Prob.sigExt]; exact hp)
  · have hge := Nat.le_of_not_lt hp
    have h2 : k - d.prob.syms.size < d.cert.symsX.size :=
      Nat.sub_lt_left_of_lt_add hge (by unfold DagView.nSyms at hk; exact hk)
    simp only [DagView.symFunSigExt, hp, h2, ↓reduceDIte]
    change (d.prob.syms.toList.map d.prob.symFunSigExt ++ d.cert.symsX.toList.map
      d.certSymFunSigExt)[k]'(by simp [DagView.nSyms] at hk ⊢; exact hk) = _
    rw [List.getElem_append_right (by simp [hge])]; simp
private theorem bool_beq_int_false : (SmtSort.bool == .int) = false := beq_false_of_ne (by simp)
private theorem ite_some_getD_beq_int {P : Prop} [Decidable P] {s : SmtSort} (hs : s ≠ .int) :
    ((if P then some s else none).getD .bool == .int) = false := by
  by_cases h : P <;> simp [h, beq_false_of_ne hs, bool_beq_int_false]
private theorem dite_getD_beq_int {P : Prop} [Decidable P] {f : P → Option SmtSort}
    (hf : ∀ h, ((f h).getD .bool == .int) = false) :
    ((if h : P then f h else none).getD .bool == .int) = false := by
  by_cases h : P
  · simp only [h, ↓reduceDIte]; exact hf h
  · simp only [h, ↓reduceDIte, Option.getD_none]; exact bool_beq_int_false
private theorem resolveSortRec?_beq_int (acc : Array SmtSort) (r : SortRec) :
    ((resolveSortRec? acc r).getD .bool == .int) = (r.self.toNat == acc.size &&
      match r.kind with | .int => r.a == 0 && r.b == 0 | _ => false) := by
  unfold resolveSortRec?; by_cases hs : r.self.toNat == acc.size
  · simp only [hs, show (r.self.toNat != acc.size) = false by simp [bne, beq_iff_eq.mp hs],
      Bool.false_eq_true, ↓reduceIte, Bool.true_and]
    cases r.kind with
    | int => cases h : (r.a == 0 && r.b == 0) <;> simp [bool_beq_int_false]
    | bool | real | bv | usort | char => exact ite_some_getD_beq_int (by simp)
    | array => exact dite_getD_beq_int fun _ => dite_getD_beq_int fun _ => beq_false_of_ne (by simp)
    | seq => exact dite_getD_beq_int fun _ => ite_some_getD_beq_int (by simp)
    | reglan | dt => exact bool_beq_int_false
  · simp [hs, show (r.self.toNat != acc.size) = true by simp [bne, hs], bool_beq_int_false]
private theorem resolveSortRecMode_full_beq_int (acc : Array SmtSort) (r : SortRec) :
    ((resolveSortRecMode? .fullDtQuant acc r).getD .bool == .int) =
      ((resolveSortRec? acc r).getD .bool == .int) := by
  unfold resolveSortRecMode?; by_cases hne : (r.self.toNat != acc.size) = true
  · unfold resolveSortRec?; simp [hne]
  · simp only [hne, Bool.false_eq_true, ↓reduceIte]; cases hk : r.kind <;> try rfl
    dsimp only; unfold resolveSortRec?; simp only [hne, Bool.false_eq_true, ↓reduceIte, hk]
    exact (ite_some_getD_beq_int (by simp)).trans bool_beq_int_false.symm
private theorem resolveSortsTotal_int_eq_ext (rs : List SortRec) :
    ∀ (a1 a2 : Array SmtSort), a1.size = a2.size →
      (∀ i (h1 : i < a1.size) (h2 : i < a2.size), (a1[i]'h1 == .int) = (a2[i]'h2 == .int)) →
      ∀ i (h1 : i < (resolveSortsTotal rs a1).size)
          (h2 : i < (resolveSortsTotalMode .fullDtQuant rs a2).size),
        ((resolveSortsTotal rs a1)[i]'h1 == .int) =
          ((resolveSortsTotalMode .fullDtQuant rs a2)[i]'h2 == .int) := by
  induction rs with
  | nil => exact fun _ _ _ hprev i h1 h2 => hprev i h1 h2
  | cons r rest ih =>
    intro a1 a2 hsz hprev i h1 h2
    apply ih (a1.push (resolveSortRecTotal a1 r))
      (a2.push ((resolveSortRecMode? .fullDtQuant a2 r).getD .bool)) (by simp [hsz]) _ i h1 h2
    intro j hj1 hj2; rw [Array.size_push] at hj1 hj2; by_cases hlt : j < a1.size
    · rw [Array.getElem_push_lt hlt, Array.getElem_push_lt (hsz ▸ hlt)]; exact hprev j hlt _
    · cases Nat.le_antisymm (Nat.le_of_lt_succ hj1) (Nat.le_of_not_lt hlt)
      rw [Array.getElem_push_eq, show (a2.push ((resolveSortRecMode? .fullDtQuant
          a2 r).getD .bool))[a1.size] = (resolveSortRecMode? .fullDtQuant a2 r).getD .bool by
        simp [hsz], resolveSortRecMode_full_beq_int, resolveSortRecTotal,
        resolveSortRec?_beq_int, resolveSortRec?_beq_int, hsz]
private theorem sortOf_beq_int_eq_sortOfExt (d : DagView) (sid : Nat) :
    (d.sortOf sid == .int) = (d.sortOfExt sid == .int) := by
  unfold DagView.sortOf DagView.sortOfExt; by_cases hlt : sid < d.nSorts
  · have h1 := d.resolvedSorts_size.symm ▸ hlt; have h2 := (dag_resolvedSortsExt_size d).symm ▸ hlt
    simp only [Array.getElem?_eq_getElem h1, Array.getElem?_eq_getElem h2, Option.getD_some]
    exact resolveSortsTotal_int_eq_ext d.cert.sortsX.toList d.prob.resolvedSorts
      d.prob.resolvedSortsExt (by rw [DagView.prob_resolvedSorts_size, prob_resolvedSortsExt_size])
      (resolveSortsTotal_int_eq_ext d.prob.sorts.toList #[] #[] rfl
        fun _ h => absurd h (Nat.not_lt_zero _)) sid h1 h2
  · have hge := Nat.le_of_not_lt hlt
    rw [Array.getElem?_eq_none (d.resolvedSorts_size ▸ hge),
      Array.getElem?_eq_none (dag_resolvedSortsExt_size d ▸ hge)]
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
private def FoldPushSpec {α β : Type} (step : Array β → α → Option β)
    (rs : List α) (acc out : Array β) : Prop :=
  ArrayPrefix acc out ∧ out.size = acc.size + rs.length ∧
  ∀ k (hk : k < rs.length), ∃ pref v, pref.size = acc.size + k ∧
    ArrayPrefix pref out ∧ out[acc.size + k]? = some v ∧ step pref (rs[k]'hk) = some v
private theorem foldPush_inv {α β : Type} (step : Array β → α → Option β)
    (loop : List α → Array β → Option (Array β)) (hnil : ∀ a, loop [] a = some a)
    (hcons : ∀ r rs a, loop (r :: rs) a =
      match step a r with | none => none | some v => loop rs (a.push v)) :
    ∀ (rs : List α) (acc out : Array β), loop rs acc = some out → FoldPushSpec step rs acc out := by
  intro rs; induction rs with
  | nil =>
    intro acc out h; rw [hnil] at h; cases Option.some.inj h
    exact ⟨arrayPrefix_refl acc, by simp, fun _ hk => absurd hk (Nat.not_lt_zero _)⟩
  | cons r rs ih =>
    intro acc out h; rw [hcons] at h
    cases hr : step acc r with | none => simp [hr] at h | some v =>
      simp only [hr] at h; rcases ih (acc.push v) out h with ⟨hp1, hsz, hitems⟩
      have hpfx := arrayPrefix_trans (arrayPrefix_push acc v) hp1
      refine ⟨hpfx, by rw [hsz, Array.size_push, List.length_cons, add_succ_eq], fun k hk => ?_⟩
      cases k with
      | zero =>
        have hget := hp1.2 acc.size (by rw [Array.size_push]; exact Nat.lt_succ_self acc.size)
        rw [Array.getElem_push_eq] at hget
        exact ⟨acc, v, (Nat.add_zero acc.size).symm, hpfx, by simpa using hget, hr⟩
      | succ k' =>
        rcases hitems k' (Nat.lt_of_succ_lt_succ hk) with ⟨pref, v', hpsz, hppfx, hget', hr'⟩
        rw [Array.size_push, add_succ_eq] at hpsz hget'; exact ⟨pref, v', hpsz, hppfx, hget', hr'⟩
private theorem resolveSortTableMode?_full_inv :
    ∀ (rs : List SortRec) (acc out : Array SmtSort),
      resolveSortTableMode? .fullDtQuant rs acc = some out →
      out = resolveSortsTotalMode .fullDtQuant rs acc ∧
      ArrayPrefix acc out ∧ out.size = acc.size + rs.length := by
  intro rs; induction rs with
  | nil => intro acc out h; cases Option.some.inj h; exact ⟨rfl, arrayPrefix_refl acc, by simp⟩
  | cons r rs ih =>
    intro acc out h; unfold resolveSortTableMode? at h
    cases hr : resolveSortRecMode? .fullDtQuant acc r with | none => simp [hr] at h | some s =>
      simp only [hr] at h; rcases ih (acc.push s) out h with ⟨heq, hp1, hsz⟩
      exact ⟨by unfold resolveSortsTotalMode; rw [hr]; exact heq,
        arrayPrefix_trans (arrayPrefix_push acc s) hp1,
        by rw [hsz, Array.size_push, List.length_cons, add_succ_eq]⟩
private theorem resolveSymTableMode?_full_inv (pool : Array UInt32) (sorts : Array SmtSort) :
    ∀ rs acc out, resolveSymTableMode? .fullDtQuant pool sorts rs acc = some out →
      FoldPushSpec (resolveSymRecMode? .fullDtQuant pool sorts) rs acc out :=
  foldPush_inv (resolveSymRecMode? .fullDtQuant pool sorts)
    (fun rs a => resolveSymTableMode? .fullDtQuant pool sorts rs a) (fun _ => rfl) fun r _ a => by
      (conv => lhs; unfold resolveSymTableMode?); dsimp only
      cases resolveSymRecMode? .fullDtQuant pool sorts a r <;> rfl
private theorem validateNodeTableMode?_full_inv (pool : Array UInt32) (lits : Array UInt64)
    (sorts : Array SmtSort) (syms : Array (SymKind × FunSig)) (symRecs : Array SymRec) :
    ∀ rs acc out, validateNodeTableMode? .fullDtQuant pool lits sorts syms symRecs rs acc =
      some out → FoldPushSpec (validateNodeRecMode? .fullDtQuant pool lits sorts syms symRecs)
        rs acc out :=
  foldPush_inv (validateNodeRecMode? .fullDtQuant pool lits sorts syms symRecs)
    (fun rs a => validateNodeTableMode? .fullDtQuant pool lits sorts syms symRecs rs a)
    (fun _ => rfl) fun r _ a => by
      (conv => lhs; unfold validateNodeTableMode?); dsimp only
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
  rcases cpc_bool_ite_none_inv h with ⟨_, h⟩; rcases cpc_bool_ite_none_inv h with ⟨hbad2, h⟩
  rcases Wire.dite_none_elim h with ⟨hret, h⟩
  by_cases hpool : r.argPoolOff.toNat + r.arity.toNat ≤ localPool.size; rotate_left
  · simp [hpool] at h
  simp only [hpool, ↓reduceIte] at h
  cases hps : resolvePoolSorts? localPool sorts r.argPoolOff.toNat r.arity.toNat with
  | none => simp [hps] at h
  | some argSorts =>
    simp only [hps, Option.some.injEq] at h; subst h
    rcases resolvePoolSorts?_spec localPool sorts r.arity.toNat r.argPoolOff.toNat argSorts hps
      with ⟨hlen, _, hmap⟩
    refine ⟨fun hvk => ?_, hret, rfl, hlen, hmap, fun _ => rfl⟩; rw [hvk] at hbad2
    by_cases ha0 : (r.arity == 0) = true; · exact beq_iff_eq.mp ha0
    simp [bne, ha0, show (SymKind.varSym == SymKind.varSym) = true from rfl] at hbad2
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
private theorem dtTester_match_inv {α : Type} {sy : Option (SymKind × FunSig)} {s : SmtSort}
    {f : FunSig → Nat → Option α} {res : α}
    (h : (match sy, s with | some (.ctorSym, sig), .dt dtId => f sig dtId | _, _ => none) =
      some res) : ∃ sig dtId, sy = some (.ctorSym, sig) ∧ s = .dt dtId ∧ f sig dtId = some res := by
  cases sy with | none => cases h | some p =>
    rcases p with ⟨sk, sig⟩
    cases sk <;> first | cases h | (cases s <;> first | cases h | exact ⟨sig, _, rfl, rfl, h⟩)
private theorem dtUpdater_match_inv {α : Type} {sy : Option (SymKind × FunSig)} {s : SmtSort}
    {f : FunSig → Nat → Option α} {res : α}
    (h : (match sy, s with | some (.selSym, sig), .dt dtId => f sig dtId | _, _ => none) =
      some res) : ∃ sig dtId, sy = some (.selSym, sig) ∧ s = .dt dtId ∧ f sig dtId = some res := by
  cases sy with | none => cases h | some p =>
    rcases p with ⟨sk, sig⟩
    cases sk <;> first | cases h | (cases s <;> first | cases h | exact ⟨sig, _, rfl, rfl, h⟩)
public theorem validateNodeRecMode?_full_meta {localPool : Array UInt32}
    {localLits : Array UInt64}
    {sorts : Array SmtSort} {syms : Array (SymKind × FunSig)} {symRecs : Array SymRec}
    {acc : Array ValidNodeInfo} {r : NodeRec} {info : ValidNodeInfo}
    (h : validateNodeRecMode? .fullDtQuant localPool localLits sorts syms symRecs acc r =
      some info) : NodeRecFullMeta localPool localLits sorts syms acc r info := by
  have h1 := h; unfold validateNodeRecMode? at h1
  rcases Wire.dite_none_elim h1 with ⟨hs, h1⟩; rcases bind_some_inv h1 with ⟨op, hop, h1⟩
  have hopCode := toUInt16_of_nodeOpOfUInt16? hop
  cases har : r.ar with
  | inline0 | inline1 | literal =>
    simp only [har] at h1
    exact nodeRecFullMeta_of_qf hop (by dsimp only [ExtNodeSpec]; rw [har]; trivial) h1
  | symRef =>
    simp only [har] at h1; rcases cpc_bool_ite_none_inv h1 with ⟨hbad, h1⟩
    rcases Bool.or_eq_false_iff.mp hbad with ⟨hopN, ha1N⟩
    rcases Wire.dite_none_elim h1 with ⟨hSym, h1⟩; rcases cpc_bool_ite_some_inv h1 with ⟨hc, rfl⟩
    simp only [Bool.and_eq_true, List.isEmpty_iff, beq_iff_eq] at hc
    refine ⟨hs, op, hop, rfl, (nonLit_natLit_cond (by rw [har]; decide) _ _).symm,
      fun vid hvid => ?_, fun _ _ hnoSR _ => (hnoSR har).elim,
      by dsimp only [ExtNodeSpec]; rw [har]; exact ⟨hbad, hSym, hc.1.2, fun _ => hc.2⟩⟩
    dsimp only at hvid; rcases cpc_bool_ite_some_inv hvid with ⟨hvk, rfl⟩
    exact ⟨har, by rw [← hopCode, eq_of_bne_false hopN], eq_of_bne_false ha1N, rfl, hSym,
      fun _ => (symKind_beq_iff _ _).mp hvk⟩
  | symApp =>
    simp only [har] at h1; rcases cpc_bool_ite_none_inv h1 with ⟨hbad, h1⟩
    rcases Wire.dite_none_elim h1 with ⟨hOff, h1⟩; rcases Wire.dite_none_elim h1 with ⟨hSym, h1⟩
    rcases cpc_bool_ite_none_inv h1 with ⟨hchk, h1⟩; rcases bind_some_inv h1 with ⟨argIds, hpc, h1⟩
    rcases cpc_bool_ite_some_inv h1 with ⟨hm, rfl⟩
    exact ⟨hs, op, hop, rfl, (nonLit_natLit_cond (by rw [har]; decide) _ _).symm,
      (by intro _ hv; cases hv), fun _ _ _ hnoSA => (hnoSA har).elim,
      by dsimp only [ExtNodeSpec]; rw [har]; exact ⟨hbad, hOff, hSym, argIds,
           fun _ => eq_of_bne_false (Bool.or_eq_false_iff.mp hchk).2, hpc, hm⟩⟩
  | inline2 =>
    by_cases hdtT : op == .dtTester
    · simp only [har, hdtT, ↓reduceIte] at h1; rcases Wire.dite_none_elim h1 with ⟨hScrut, h1⟩
      rcases dtTester_match_inv h1 with ⟨_, dtId, hsy, hscrS, h1⟩
      rcases cpc_bool_ite_some_inv h1 with ⟨hc, rfl⟩; simp only [Bool.and_eq_true, beq_iff_eq] at hc
      exact ⟨hs, op, hop, hc.2.symm, (nonLit_natLit_cond (by rw [har]; decide) _ _).symm,
        (by intro _ hv; cases hv),
        fun hnoT _ _ _ => (hnoT ⟨har, by rw [← hopCode, beq_iff_eq.mp hdtT]⟩).elim,
        by dsimp only [ExtNodeSpec]; rw [har]
           exact fun _ => ⟨getElem?_some_lt hsy, hScrut, dtId, hscrS, fun _ => hc.2.symm⟩⟩
    · simp only [har, hdtT, Bool.false_eq_true, ↓reduceIte] at h1
      exact nodeRecFullMeta_of_qf hop
        (by dsimp only [ExtNodeSpec]; rw [har]; exact fun ht => absurd ht hdtT) h1
  | pooled =>
    by_cases hdtU : op == .dtUpdater
    · simp only [har, hdtU, ↓reduceIte] at h1; rcases cpc_bool_ite_none_inv h1 with ⟨hbad, h1⟩
      rcases Wire.dite_none_elim h1 with ⟨h0, h1⟩; rcases Wire.dite_none_elim h1 with ⟨hSP, h1⟩
      rcases Wire.dite_none_elim h1 with ⟨hVP, h1⟩
      rcases dtUpdater_match_inv h1 with ⟨_, dtId, _, hscrS, h1⟩
      rcases cpc_bool_ite_some_inv h1 with ⟨hc, rfl⟩; simp only [Bool.and_eq_true, beq_iff_eq] at hc
      exact ⟨hs, op, hop, rfl, (nonLit_natLit_cond (by rw [har]; decide) _ _).symm,
        (by intro _ hv; cases hv),
        fun _ hnoU _ _ => (hnoU ⟨har, by rw [← hopCode, beq_iff_eq.mp hdtU]⟩).elim,
        by dsimp only [ExtNodeSpec]; rw [har]
           exact fun _ => ⟨hbad, h0, hSP, dtId, hVP, hscrS, fun _ => hc.2⟩⟩
    · simp only [har, hdtU, Bool.false_eq_true, ↓reduceIte] at h1
      exact nodeRecFullMeta_of_qf hop
        (by dsimp only [ExtNodeSpec]; rw [har]; exact fun hu => absurd hu hdtU) h1
private theorem bv_lit_sort_inv {s : SmtSort} {limbs : List UInt64} {info : ValidNodeInfo}
    (h : (match s with
      | .bv w => if bvLitCanonicalB w limbs then some { sort := .bv w } else none
      | _ => none) = some info) : ∃ w, s = .bv w := by
  cases s with | bv w => exact ⟨w, rfl⟩ | _ => cases h
section ValRecInv
variable {localPool : Array UInt32} {localLits : Array UInt64} {sorts : Array SmtSort}
  {syms : Array (SymKind × FunSig)} {acc : Array ValidNodeInfo}
  {r : NodeRec} {op : NodeOp} {info : ValidNodeInfo} (hs : r.sortId.toNat < sorts.size)
  (hop : NodeOp.ofUInt16? r.op = some op)
include hop
private theorem validateNodeRec?_literal_inv (har : r.ar = .literal)
    (hvn : validateNodeRec? localPool localLits sorts syms acc r = some info) :
    ∃ limbs, extractLitLimbs? localLits r.a0.toNat r.a1.toNat = some limbs ∧
      ((op = .intPos ∧ sorts[r.sortId.toNat]'hs = .int) ∨
       (op = .intNeg ∧ sorts[r.sortId.toNat]'hs = .int) ∨
       (op = .bvLit ∧ ∃ w, sorts[r.sortId.toNat]'hs = .bv w) ∨
       (op = .strLit ∧ sorts[r.sortId.toNat]'hs = .seq .char ∧ (limbsToSmtString? limbs).isSome) ∨
       (op = .realLit ∧ sorts[r.sortId.toNat]'hs = .real ∧ (limbsToRat? limbs).isSome)) := by
  unfold validateNodeRec? at hvn
  simp only [hs, ↓reduceDIte, hop, har, Bind.bind, Option.bind] at hvn
  by_cases hgt : r.a0.toNat + r.a1.toNat > localLits.size; · simp [hgt] at hvn
  simp only [hgt, ↓reduceIte] at hvn; rcases bind_some_inv hvn with ⟨limbs, hl, hvn⟩
  change (op.casesLit _ _ _ _ _ (fun _ : Unit => none)) () = some info at hvn
  refine ⟨limbs, hl, ?_⟩
  rcases NodeOp.lit_cases op with rfl | rfl | rfl | rfl | rfl | hother
  · exact Or.inl ⟨rfl, by have h := (cpc_bool_ite_some_inv hvn).1; simp at h; exact h.1⟩
  · exact Or.inr (Or.inl ⟨rfl, by have h := (cpc_bool_ite_some_inv hvn).1; simp at h; exact h.1.1⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨rfl, bv_lit_sort_inv hvn⟩))
  · have h := (cpc_bool_ite_some_inv hvn).1; simp only [Bool.and_eq_true, beq_iff_eq] at h
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, h.1, h.2⟩)))
  · have h := (cpc_bool_ite_some_inv hvn).1; simp only [Bool.and_eq_true, beq_iff_eq] at h
    exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, h.1, h.2⟩)))
  · rw [hother] at hvn; cases hvn
private theorem validateNodeRec?_inline0_inv (har : r.ar = .inline0)
    (hvn : validateNodeRec? localPool localLits sorts syms acc r = some info) :
    isBinderNodeOp op = false ∧ checkOpTypingB acc op [] (sorts[r.sortId.toNat]'hs) = true := by
  unfold validateNodeRec? at hvn
  simp only [hs, ↓reduceDIte, hop, har, Bind.bind, Option.bind] at hvn
  rcases cpc_bool_ite_none_inv hvn with ⟨hbad, hvn⟩; simp only [Bool.or_eq_false_iff] at hbad
  exact ⟨hbad.1.1.2, (cpc_bool_ite_some_inv hvn).1⟩
private theorem validateNodeRec?_inline1_inv (har : r.ar = .inline1)
    (hvn : validateNodeRec? localPool localLits sorts syms acc r = some info) :
    isBinderNodeOp op = false ∧ r.a0.toNat < acc.size ∧
      checkOpTypingB acc op [r.a0.toNat] (sorts[r.sortId.toNat]'hs) = true := by
  unfold validateNodeRec? at hvn
  simp only [hs, ↓reduceDIte, hop, har, Bind.bind, Option.bind] at hvn
  rcases cpc_bool_ite_none_inv hvn with ⟨hbad, hvn⟩
  simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at hbad
  exact ⟨hbad.1.1.2, Nat.lt_of_not_le hbad.1.2, (cpc_bool_ite_some_inv hvn).1⟩
private theorem validateNodeRec?_inline2_inv (har : r.ar = .inline2)
    (hvn : validateNodeRec? localPool localLits sorts syms acc r = some info) :
    isBinderNodeOp op = false ∧ r.a0.toNat < acc.size ∧ r.a1.toNat < acc.size ∧
      checkOpTypingB acc op [r.a0.toNat, r.a1.toNat] (sorts[r.sortId.toNat]'hs) = true := by
  unfold validateNodeRec? at hvn
  simp only [hs, ↓reduceDIte, hop, har, Bind.bind, Option.bind] at hvn
  rcases cpc_bool_ite_none_inv hvn with ⟨hbad, hvn⟩
  simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at hbad
  exact ⟨hbad.1.1.2, Nat.lt_of_not_le hbad.1.2, Nat.lt_of_not_le hbad.2,
    (cpc_bool_ite_some_inv hvn).1⟩
private theorem validateNodeRec?_pooled_inv (har : r.ar = .pooled)
    (hvn : validateNodeRec? localPool localLits sorts syms acc r = some info) :
    (isBinderNodeOp op = false → 3 ≤ r.a1.toNat) ∧
    ∃ cs, extractPoolChildren? localPool acc.size r.a0.toNat r.a1.toNat = some cs ∧
      checkOpTypingB acc op cs (sorts[r.sortId.toNat]'hs) = true := by
  unfold validateNodeRec? at hvn
  simp only [hs, ↓reduceDIte, hop, har, Bind.bind, Option.bind] at hvn
  rcases cpc_bool_ite_none_inv hvn with ⟨hbad, hvn⟩; rcases bind_some_inv hvn with ⟨cs, hpc, hvn⟩
  refine ⟨fun hnb => ?_, cs, hpc, (cpc_bool_ite_some_inv hvn).1⟩
  simp only [hnb, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_false_iff, Bool.not_eq_false',
    decide_eq_true_eq] at hbad; exact hbad.1.2
end ValRecInv
section EvalStepHelpers
variable (d : DagView) (M : Model d.sigExt) (i : Nat)
  (ih : (y : Nat) → y < i → VarEnv M.R M.U M.D → Option (DynVal M.R M.U M.D))
  (env : VarEnv M.R M.U M.D) {r : NodeRec} (hr : d.nodeRec? i = some r)
include hr
private theorem evalDagStepExt?_lit_eq (har : r.ar = .literal) {limbs : List UInt64}
    (hl : extractLitLimbs? (d.litsForNode i) r.a0.toNat r.a1.toNat = some limbs) :
    (NodeOp.ofUInt16? r.op = some .intPos →
      evalDagStepExt? d M i ih env = some ⟨.int, (limbsToNat limbs : Int)⟩) ∧
    (NodeOp.ofUInt16? r.op = some .intNeg →
      evalDagStepExt? d M i ih env = some ⟨.int, -(limbsToNat limbs : Int)⟩) ∧
    (∀ w, NodeOp.ofUInt16? r.op = some .bvLit → d.nodeSortExt i = .bv w →
      evalDagStepExt? d M i ih env = some ⟨.bv w, BitVec.ofNat w (limbsToNat limbs)⟩) ∧
    (∀ cs, NodeOp.ofUInt16? r.op = some .strLit → limbsToSmtString? limbs = some cs →
      evalDagStepExt? d M i ih env = some ⟨.seq .char, cs⟩) ∧
    (∀ q, NodeOp.ofUInt16? r.op = some .realLit → limbsToRat? limbs = some q →
      evalDagStepExt? d M i ih env = some ⟨.real, @RealField.ofRat M.R M.realField q⟩) := by
  unfold evalDagStepExt?; rw [hr]; dsimp only [Bind.bind, Option.bind]
  refine ⟨fun h => by rw [h, har]; simp only [hl], fun h => by rw [h, har]; simp only [hl],
    fun _ h hw => by rw [h, har]; simp only [hl, hw],
    fun _ h hcs => by rw [h, har]; simp only [hl, hcs],
    fun _ h hq => by rw [h, har]; simp only [hl, hq]⟩
section OpSteps
variable {op : NodeOp} (hop : NodeOp.ofUInt16? r.op = some op)
include hop
private theorem evalDagStepExt?_inline0 (har : r.ar = .inline0) :
    evalDagStepExt? d M i ih env = evalDagPureOp? d M op (d.nodeSortExt i) [] [] := by
  unfold evalDagStepExt?; rw [hr]; dsimp only [Bind.bind, Option.bind]; rw [hop, har]
private theorem evalDagStepExt?_inline1 (har : r.ar = .inline1) :
    evalDagStepExt? d M i ih env = (if hc0 : r.a0.toNat < i then ih r.a0.toNat hc0 env >>=
      fun v0 => evalDagPureOp? d M op (d.nodeSortExt i) [r.a0.toNat] [v0] else none) := by
  unfold evalDagStepExt?; rw [hr]; dsimp only [Bind.bind, Option.bind]; rw [hop, har]
private theorem evalDagStepExt?_inline2_pure (har : r.ar = .inline2)
    (hdt : (op == .dtTester) = false) : evalDagStepExt? d M i ih env = (if hc0 : r.a0.toNat < i then
      if hc1 : r.a1.toNat < i then ih r.a0.toNat hc0 env >>= fun v0 => ih r.a1.toNat hc1 env >>=
        fun v1 => evalDagPureOp? d M op (d.nodeSortExt i) [r.a0.toNat, r.a1.toNat] [v0, v1]
      else none else none) := by
  unfold evalDagStepExt?; rw [hr]; dsimp only [Bind.bind, Option.bind]
  rw [hop, har]; dsimp only; simp only [hdt, Bool.false_eq_true, ↓reduceIte]
private theorem evalDagStepExt?_pooled_pure (har : r.ar = .pooled)
    (hdt : (op == .dtUpdater) = false) (hq : (op == .forallOp || op == .existsOp) = false)
    {bcs : List { c : Nat // c < i }}
    (hbcs : extractBoundedPoolChildren? (d.poolForNode i) i r.a0.toNat r.a1.toNat = some bcs) :
    evalDagStepExt? d M i ih env = (evalBoundedList? (fun y hy => ih y hy env) bcs >>= fun vals =>
      evalDagPureOp? d M op (d.nodeSortExt i) (bcs.map Subtype.val) vals) := by
  unfold evalDagStepExt?; rw [hr]; dsimp only [Bind.bind, Option.bind]
  rw [hop, har]; dsimp only; simp only [hdt, Bool.false_eq_true, ↓reduceIte, hbcs, hq]
end OpSteps
end EvalStepHelpers
private theorem validateProbTablesMode?_full_inv {p : Prob} {pSorts : Array SmtSort}
    {pSyms : Array (SymKind × FunSig)} {pNodes : Array ValidNodeInfo}
    (hvp : validateProbTablesMode? .fullDtQuant p = some (pSorts, pSyms, pNodes)) :
    p.WellFramed ∧ resolveSortTableMode? .fullDtQuant p.sorts.toList #[] = some pSorts ∧
    resolveSymTableMode? .fullDtQuant p.pool pSorts p.syms.toList #[] = some pSyms ∧
    dtDeclsWfWithTablesB pSorts pSyms p.dt = true ∧
    validateNodeTableMode? .fullDtQuant p.pool p.lits pSorts pSyms p.syms p.nodes.toList #[] =
      some pNodes := by
  unfold validateProbTablesMode? at hvp
  rcases cpc_bool_ite_none_inv hvp with ⟨hpWfN, hvp⟩; rcases bind_some_inv hvp with ⟨_, hs, hvp⟩
  rcases bind_some_inv hvp with ⟨_, hsy, hvp⟩; rcases cpc_bool_ite_none_inv hvp with ⟨hdtN, hvp⟩
  rcases bind_some_inv hvp with ⟨_, hn, hvp⟩; rcases cpc_bool_ite_some_inv hvp with ⟨_, heq⟩
  cases heq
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
  unfold validateDagTablesMode? at hvt; rcases cpc_bool_ite_none_inv hvt with ⟨hcWfN, hvt⟩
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
    by rw [DagView.nSorts, haSSz, hpSSz], by rw [DagView.nSyms, haSySz, hpSySz],
    by rw [DagView.nNodes, haNSz, hpNSz], pSorts, pSyms, pNodes, hpSExt, hpSSz, hpSySz, hpNSz,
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
      d.symFunSigExt symId = FunSig.mk ((List.range sym.arity.toNat).map fun j =>
        (sorts[((pool[sym.argPoolOff.toNat + j]?).getD 0).toNat]?).getD .bool)
        ((sorts[sym.retSort.toNat]?).getD .bool) by
    rcases this with ⟨sym, _, _, _, ⟨_, eargs, eret⟩, hsr, hget, hrec, hfs⟩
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
    have hpLt := hpSySz.symm ▸ hp; rw [Array.getElem?_eq_getElem hpLt] at hgetP
    exact ⟨d.prob.syms[symId], d.prob.pool, pSorts, pref, entry, d.symRec?_prob hp,
      by rw [← Option.some.inj hgetP]; exact hpfxSy.2 symId hpLt, hrec, by
        simp only [DagView.symFunSigExt, hp, ↓reduceDIte]; unfold Prob.symFunSigExt; rw [← hpSExt]⟩
  · have hge := Nat.le_of_not_lt hp
    have hltX := Nat.sub_lt_left_of_lt_add hge (by unfold DagView.nSyms at hsym; exact hsym)
    rcases (resolveSymTableMode?_full_inv _ _ _ _ _ hsyC).2.2 (symId - d.prob.syms.size)
      (by simpa using hltX) with ⟨pref, entry, _, _, hgetAll, hrec⟩
    rw [hpSySz, Nat.add_sub_of_le hge] at hgetAll; rw [Array.getElem_toList] at hrec
    exact ⟨d.cert.symsX[symId - d.prob.syms.size], d.cert.poolX, allSorts, pref, entry,
      d.symRec?_cert hge hsym, hgetAll, hrec, by
        simp only [DagView.symFunSigExt, hp, hltX, ↓reduceDIte]
        unfold DagView.certSymFunSigExt; rw [← haSExt]⟩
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
    have hsidAll := Nat.lt_of_lt_of_le hs hpfxLS.1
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
    have hpLt := hpNSz.symm ▸ hp; rw [Array.getElem?_eq_getElem hpLt] at hgetP
    exact ⟨d.prob.nodes[nid], info, pSorts, pSyms, d.prob.syms, pref, d.nodeRec?_prob hp,
      by rw [← Option.some.inj hgetP]; exact hpfxN.2 nid hpLt,
      hpsz, arrayPrefix_trans hppfx hpfxN, hpfxSy, hpfxS, hrec⟩
  · have hge := Nat.le_of_not_lt hp
    have hltX := Nat.sub_lt_left_of_lt_add hge (by unfold DagView.nNodes at hnid; exact hnid)
    rcases (validateNodeTableMode?_full_inv _ _ _ _ _ _ _ _ hnC).2.2 (nid - d.prob.nodes.size)
      (by simpa using hltX) with ⟨pref, info, hpsz, hppfx, hgetAll, hrec⟩
    rw [hpNSz, Nat.add_sub_of_le hge] at hpsz hgetAll
    rw [Array.getElem_toList, ← d.poolForNode_cert hge, ← d.litsForNode_cert hge] at hrec
    exact ⟨d.cert.nodesX[nid - d.prob.nodes.size], info, allSorts, allSyms,
      d.prob.syms ++ d.cert.symsX, pref, d.nodeRec?_cert hge hnid, hgetAll,
      hpsz, hppfx, arrayPrefix_refl allSyms, arrayPrefix_refl allSorts, hrec⟩
private theorem resolveBinderVarsExt?_of_strictBinders
    (hvt : validateDagTablesMode? .fullDtQuant d = some (allSorts, allSyms, allNodes))
    (hsb : d.StrictBinders) {pref : Array ValidNodeInfo} (hpfx : ArrayPrefix pref allNodes) :
    ∀ {vs : List Nat}, allVarSymNodesB pref vs = true →
      ∃ vars : List (Nat × SmtSort), d.resolveBinderVarsExt? vs = some vars := by
  rcases validateDagTablesMode?_full_decomp hvt with ⟨_, _, _, _, haSySz, haNSz, _⟩
  intro vs; induction vs with | nil => exact fun _ => ⟨[], rfl⟩ | cons v vs ih =>
    intro h; unfold allVarSymNodesB at h
    by_cases hv : v < pref.size; rotate_left; · simp [hv] at h
    simp only [hv, ↓reduceDIte, Bool.and_eq_true] at h; have hvAll := Nat.lt_of_lt_of_le hv hpfx.1
    have hvsAll : allNodes[v].varSymId?.isSome = true := by
      rw [Option.some.inj ((Array.getElem?_eq_getElem hvAll).symm.trans (hpfx.2 v hv))]; exact h.1
    rcases allNodes_full_local_spec hvt (haNSz ▸ hvAll) with
      ⟨r, _, _, locSyms, _, _, hr, hgetAll, _, _, _, _, hpfxSy, _, hrec⟩
    cases Option.some.inj (hgetAll.symm.trans (Array.getElem?_eq_getElem hvAll))
    rcases Option.isSome_iff_exists.mp hvsAll with ⟨vid, hvid⟩
    rcases validateNodeRecMode?_full_meta hrec with ⟨_, _, _, _, _, hvarMeta, _⟩
    rcases hvarMeta vid hvid with ⟨har, hrop, ha1, ha0, hvidLt, hsymProps⟩
    rcases allSyms_full_spec hvt (haSySz ▸ Nat.lt_of_lt_of_le hvidLt hpfxSy.1) with
      ⟨sym, hsymRec, hallSy, _, hvar0, _⟩
    have hsymKind : sym.kind = .varSym := by
      simpa [hsymProps hvidLt] using
        (congrArg Prod.fst (Option.some.inj ((hpfxSy.2 vid hvidLt).symm.trans hallSy))).symm
    have hsymRec' : d.symRec? r.a0.toNat = some sym := by rwa [ha0]
    have hpair : d.varBinderAtExt? v = some (r.a0.toNat, d.sortOfExt r.sortId.toNat) := by
      unfold DagView.varBinderAtExt?; rw [hr]; dsimp only [Bind.bind, Option.bind]
      simp only [show (r.ar != .symRef) = false by rw [har]; decide, hrop, ha1,
        bne_self_eq_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte, hsymRec',
        show (sym.kind == .varSym) = true by rw [hsymKind]; decide, hvar0 hsymKind,
        d.strictBinders_node hsb hr har hsymRec' hsymKind, beq_self_eq_true, Bool.and_self,
        ↓reduceIte]
    rcases ih h.2 with ⟨_, hrest⟩
    exact ⟨_, by unfold DagView.resolveBinderVarsExt?; rw [hpair]; dsimp only [Bind.bind,
      Option.bind]; rw [hrest]⟩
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
  rcases validateDagTablesMode?_full_decomp hvt with ⟨_, _, _, _, haSySz, _, _⟩
  intro i; induction i using Nat.strongRecOn with
  | ind i ih =>
    intro hi env
    have hihVal (y : Nat) (hy : y < i) (env' : VarEnv M.R M.U M.D) :
        d.evalNodeExt? M y env' = some ⟨d.nodeSortExt y, d.evalValExt M y env'⟩ := by
      rcases ih y hy (Nat.lt_trans hy hi) env' with ⟨_, hvy⟩
      dsimp only [DagView.evalValExt]; rw [hvy]; dsimp only; rw [castDynVal?_self]; rfl
    rcases allNodes_full_local_spec hvt hi with
      ⟨r, info, locSorts, locSyms, _, pref, hr, _, _, _, hpsz, hppfx, hpfxSy, hlocS, hrec⟩
    have hprefMeta (c : Nat) (hc : c < pref.size) :
        pref[c].sort = d.nodeSortExt c ∧ pref[c].natLit? = d.natLitAt? c := by
      rcases allNodes_full_local_spec hvt (Nat.lt_trans (hpsz ▸ hc) hi) with
        ⟨_, _, _, _, _, _, _, hgetC, hsortC, hnatC, _, _, _, _, _⟩
      have he := Option.some.inj ((hppfx.2 c hc).symm.trans hgetC)
      exact ⟨(congrArg ValidNodeInfo.sort he).trans hsortC,
        (congrArg ValidNodeInfo.natLit? he).trans hnatC⟩
    rcases validateNodeRecMode?_full_meta hrec with ⟨hs, op, hop, _, _, _, hfb, hext⟩
    have hds := hlocS hs
    have mkCast {σ : SmtSort} (hEq : σ = d.nodeSortExt i) (v : M.Val σ) :
        ∃ v' : M.Val (d.nodeSortExt i),
          some (⟨σ, v⟩ : DynVal M.R M.U M.D) = some ⟨d.nodeSortExt i, v'⟩ :=
      ⟨hEq ▸ v, congrArg some (dynVal_eq_cast_loc hEq v)⟩
    have qf {ar' : ArityCode} (h : r.ar = ar') (hT : ar' = .inline2 → (op == .dtTester) = false)
        (hU : ar' = .pooled → (op == .dtUpdater) = false) (hSR : ar' ≠ .symRef)
        (hSA : ar' ≠ .symApp) :=
      hfb (fun h1 => by have ho := Option.some.inj (hop.symm.trans (by rw [h1.2]; rfl))
                        rw [ho] at hT; cases hT (h.symm.trans h1.1))
          (fun h1 => by have ho := Option.some.inj (hop.symm.trans (by rw [h1.2]; rfl))
                        rw [ho] at hU; cases hU (h.symm.trans h1.1)) (h ▸ hSR) (h ▸ hSA)
    rw [evalNodeExt?_eq d M i env]
    cases har : r.ar with
    | literal =>
      rcases validateNodeRec?_literal_inv hs hop har
        (qf har (fun h => by cases h) (fun h => by cases h) (by decide) (by decide)) with
        ⟨limbs, hl, hcases⟩
      have hlit := evalDagStepExt?_lit_eq d M i (fun y _ env' => d.evalNodeExt? M y env')
        env hr har hl
      rcases hcases with ⟨rfl, hsE⟩ | ⟨rfl, hsE⟩ | ⟨rfl, w, hsE⟩ | ⟨rfl, hsE, hok⟩ | ⟨rfl, hsE, hok⟩
      · rw [hlit.1 hop]; exact mkCast (hsE.symm.trans hds) _
      · rw [hlit.2.1 hop]; exact mkCast (hsE.symm.trans hds) _
      · have hbv := hds.symm.trans hsE; rw [hlit.2.2.1 w hop hbv]; exact mkCast hbv.symm _
      · rcases Option.isSome_iff_exists.mp hok with ⟨cs, hcs⟩
        rw [hlit.2.2.2.1 cs hop hcs]; exact mkCast (hsE.symm.trans hds) cs
      · rcases Option.isSome_iff_exists.mp hok with ⟨q, hq⟩
        rw [hlit.2.2.2.2 q hop hq]
        exact mkCast (hsE.symm.trans hds) (@RealField.ofRat M.R M.realField q)
    | inline0 =>
      rw [evalDagStepExt?_inline0 d M i _ env hr hop har]
      rcases validateNodeRec?_inline0_inv hs hop har
        (qf har (fun h => by cases h) (fun h => by cases h) (by decide) (by decide)) with ⟨hnb, hty⟩
      exact evalDagPureOp?_ext_sound M (vals := []) hnb (hds ▸ hty) rfl fun _ hc => by cases hc
    | inline1 =>
      rw [evalDagStepExt?_inline1 d M i _ env hr hop har]
      rcases validateNodeRec?_inline1_inv hs hop har
        (qf har (fun h => by cases h) (fun h => by cases h) (by decide) (by decide)) with
        ⟨hnb, hc0P, hty⟩
      have hc0 := hpsz ▸ hc0P
      simp only [hc0, ↓reduceDIte, hihVal _ hc0 env, Bind.bind, Option.bind]
      exact evalDagPureOp?_ext_sound M hnb (hds ▸ hty) (by simp [hc0P, (hprefMeta _ hc0P).1])
        fun c hc => by simp at hc; subst hc; simp [hc0P, (hprefMeta _ hc0P).2]
    | symRef =>
      dsimp only [ExtNodeSpec] at hext; rw [har] at hext
      rcases hext with ⟨hbad, hsymL, hargsL, hretL⟩
      have hsymN := haSySz ▸ Nat.lt_of_lt_of_le hsymL hpfxSy.1
      rcases allSyms_full_spec hvt hsymN with ⟨sym, hsymRec, hallSy, hfGet, _, harLen⟩
      have h2 := congrArg Prod.snd (Option.some.inj ((hpfxSy.2 _ hsymL).symm.trans hallSy))
      have hargsE := (congrArg FunSig.args h2).symm.trans hargsL
      have hz : sym.arity = 0 := UInt32.toBitVec_inj.mp (BitVec.eq_of_toNat_eq
        (by change sym.arity.toNat = 0; rw [← harLen, hargsE]; rfl))
      unfold evalDagStepExt?; rw [hr]; dsimp only [Bind.bind, Option.bind]
      rw [hop, har]; dsimp only [Bind.bind, Option.bind]
      simp only [hbad, hsymN, hsymRec, show (sym.arity != 0) = false by rw [hz]; rfl,
        Bool.false_eq_true, ↓reduceIte, ↓reduceDIte]
      by_cases hvk : sym.kind == .varSym; · simp only [hvk, ↓reduceIte]; exact ⟨_, rfl⟩
      simp only [hvk, Bool.false_eq_true, ↓reduceIte]
      have hFin := d.sigExt_funs_length.symm ▸ hsymN
      rcases castDynArgs?_of_sorts (R := M.R) (U := M.U) (D := M.D) (dvs := [])
        (dom := (d.sigExt.funs.get ⟨r.a0.toNat, hFin⟩).args)
        (by rw [List.map_nil, hfGet, hargsE]) with ⟨argsVal, hca⟩
      rw [hca]; exact mkCast (by rw [hfGet, ← congrArg FunSig.ret h2, hretL hs, hds])
        (M.symApply ⟨r.a0.toNat, hFin⟩ argsVal)
    | symApp =>
      dsimp only [ExtNodeSpec] at hext; rw [har] at hext
      rcases hext with ⟨hbad, hOff, hsymL, argIds, hretL, hpc, hm⟩
      let symId := (d.poolForNode i)[r.a0.toNat].toNat
      have hsymN : symId < d.nSyms := haSySz ▸ Nat.lt_of_lt_of_le hsymL hpfxSy.1
      rcases allSyms_full_spec hvt hsymN with ⟨_, _, hallSy, hfGet, _, _⟩
      have hFin := d.sigExt_funs_length.symm ▸ hsymN
      have hfEq : d.sigExt.funs.get ⟨symId, hFin⟩ = locSyms[symId].2 := by
        rw [hfGet, Option.some.inj ((hpfxSy.2 _ hsymL).symm.trans hallSy)]
      rcases extractBoundedPoolChildren?_of_extractPoolChildren? (d.poolForNode i) i
        (r.a0.toNat + 1) (r.a1.toNat - 1) argIds (by simpa [hpsz] using hpc)
        with ⟨bArgs, hbArgs, hbMap⟩
      rcases castDynArgs?_of_sorts (R := M.R) (U := M.U) (D := M.D)
        (dvs := bArgs.map fun ⟨c, _⟩ => ⟨d.nodeSortExt c, d.evalValExt M c env⟩)
        (dom := (d.sigExt.funs.get ⟨symId, hFin⟩).args) (by
          rw [hfEq, ← (symAppArgsMatchB_spec hm).2, ← hbMap, List.map_map, List.map_map]
          apply List.map_congr_left; rintro ⟨c, hci⟩ _; have hcp := hpsz.symm ▸ hci
          dsimp only [Function.comp]; simp [hcp, (hprefMeta c hcp).1]) with ⟨argsVal, hca⟩
      dsimp only [symId] at hsymN hca
      unfold evalDagStepExt?; rw [hr]; dsimp only [Bind.bind, Option.bind]
      rw [hop, har]; dsimp only [Bind.bind, Option.bind]
      simp only [hbad, hOff, hsymN, hbArgs, evalBoundedList?_of_some
        (f := fun y _ => d.evalNodeExt? M y env)
        (g := fun y _ => ⟨d.nodeSortExt y, d.evalValExt M y env⟩)
        bArgs (fun x _ => hihVal x.1 x.2 env), hca, Bool.false_eq_true, ↓reduceIte, ↓reduceDIte]
      exact mkCast (by rw [hfEq, hretL hs, hds]) (M.symApply ⟨symId, hFin⟩ argsVal)
    | inline2 =>
      by_cases hdtT : op == .dtTester
      · dsimp only [ExtNodeSpec] at hext; rw [har] at hext
        rcases hext hdtT with ⟨_, hScrutP, _, hscrS, hboolS⟩; have hScrut := hpsz ▸ hScrutP
        unfold evalDagStepExt?; rw [hr]; dsimp only [Bind.bind, Option.bind]
        rw [hop, har]; dsimp only [Bind.bind, Option.bind]
        simp only [hdtT, hScrut, hihVal _ hScrut env,
          dynVal_eq_cast_loc ((hprefMeta _ hScrutP).1.symm.trans hscrS), ↓reduceIte, ↓reduceDIte]
        exact mkCast ((hboolS hs).trans hds) _
      · have hnoT := Bool.eq_false_iff.mpr hdtT
        rw [evalDagStepExt?_inline2_pure d M i _ env hr hop har hnoT]
        rcases validateNodeRec?_inline2_inv hs hop har
          (qf har (fun _ => hnoT) (fun h => by cases h) (by decide) (by decide)) with
          ⟨hnb, hc0P, hc1P, hty⟩
        have hc0 := hpsz ▸ hc0P; have hc1 := hpsz ▸ hc1P
        simp only [hc0, hc1, ↓reduceDIte, hihVal _ hc0 env, hihVal _ hc1 env,
          Bind.bind, Option.bind]
        exact evalDagPureOp?_ext_sound M hnb (hds ▸ hty)
          (by simp [hc0P, hc1P, (hprefMeta _ hc0P).1, (hprefMeta _ hc1P).1]) fun c hc => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
            rcases hc with rfl | rfl <;>
              simp [hc0P, hc1P, (hprefMeta _ hc0P).2, (hprefMeta _ hc1P).2]
    | pooled =>
      by_cases hdtU : op == .dtUpdater
      · dsimp only [ExtNodeSpec] at hext; rw [har] at hext
        rcases hext hdtU with ⟨hbad, h0, hSP, _, hVP, hscrS, hdtS⟩
        have hS := hpsz ▸ hSP; have hV := hpsz ▸ hVP; have hdsDt := hds.symm.trans (hdtS hs)
        unfold evalDagStepExt?; rw [hr]; dsimp only [Bind.bind, Option.bind]
        rw [hop, har]; dsimp only [Bind.bind, Option.bind]; rw [ite_eq_left hdtU]
        simp only [hbad, h0, hS, hV, hihVal _ hS env, hihVal _ hV env,
          dynVal_eq_cast_loc ((hprefMeta _ hSP).1.symm.trans hscrS), hdsDt, beq_self_eq_true,
          Bool.false_eq_true, ↓reduceIte, ↓reduceDIte]
        exact mkCast hdsDt.symm _
      · have hnoU := Bool.eq_false_iff.mpr hdtU
        rcases (validateNodeRec?_pooled_inv hs hop har
          (qf har (fun h => by cases h) (fun _ => hnoU) (by decide) (by decide))).2 with
          ⟨children, hpc, hty⟩
        rw [hds] at hty
        rcases extractBoundedPoolChildren?_of_extractPoolChildren? (d.poolForNode i) i
          r.a0.toNat r.a1.toNat children (by simpa [hpsz] using hpc) with ⟨bChildren, hbCh, hbMap⟩
        by_cases hq : (op == .forallOp || op == .existsOp) = true
        · unfold evalDagStepExt?; rw [hr]; dsimp only [Bind.bind, Option.bind]
          rw [hop, har]; dsimp only; rw [ite_eq_right (by rw [hnoU]; decide), hbCh]
          dsimp only [Bind.bind, Option.bind]; rw [ite_eq_left hq]
          have htyQ : (if children.length < 2 then false else match splitInitLast? children with
              | some (vNs, bN) => (!vNs.isEmpty && allVarSymNodesB pref vNs &&
                  if h : bN < pref.size then pref[bN].sort == .bool else false) &&
                d.nodeSortExt i == .bool | none => false) = true := by
            rcases (by simpa only [Bool.or_eq_true, beq_iff_eq] using hq :
              op = .forallOp ∨ op = .existsOp) with rfl | rfl <;> exact hty
          by_cases hlt2 : children.length < 2; · simp [hlt2] at htyQ
          simp only [hlt2, ↓reduceIte] at htyQ
          cases hsp : splitInitLast? children with | none => simp [hsp] at htyQ | some pair =>
            rcases pair with ⟨varNodes, bodyNode⟩
            simp only [hsp, Bool.and_eq_true, beq_iff_eq] at htyQ
            rcases htyQ with ⟨⟨⟨_, hallV⟩, hbodyB⟩, hdsB⟩; rw [← hbMap] at hsp
            rcases splitBoundedInitLast?_of_splitInitLast? bChildren varNodes bodyNode hsp
              with ⟨bVars, bBody, hbSp, hbVMap, hbodyEq⟩
            rcases resolveBinderVarsExt?_of_strictBinders hvt hsb hppfx hallV with ⟨vars, hvars⟩
            rw [← hbVMap] at hvars; rw [hbSp]; dsimp only [Bind.bind, Option.bind]
            rw [hvars]; dsimp only [Bind.bind, Option.bind]
            have hbLtP := hpsz.symm ▸ hbodyEq ▸ bBody.2
            have hbSort : d.nodeSortExt bBody.1 = .bool := by
              rw [hbodyEq, ← (hprefMeta bodyNode hbLtP).1]; simpa [hbLtP] using hbodyB
            have hall (env' : VarEnv M.R M.U M.D) :
                ∃ P : Prop, d.evalNodeExt? M bBody.1 env' = some ⟨.bool, P⟩ :=
              ⟨castSortVal hbSort (d.evalValExt M bBody.1 env'),
                by rw [hihVal bBody.1 bBody.2 env', dynVal_eq_cast_loc hbSort]; rfl⟩
            rw [ite_eq_left hall, ite_eq_left rfl]; exact mkCast hdsB.symm _
        · rw [evalDagStepExt?_pooled_pure d M i _ env hr hop har hnoU
            (Bool.eq_false_iff.mpr hq) hbCh]
          rw [evalBoundedList?_of_some (f := fun y _ => d.evalNodeExt? M y env)
            (g := fun y _ => ⟨d.nodeSortExt y, d.evalValExt M y env⟩)
            bChildren fun x _ => hihVal x.1 x.2 env]
          dsimp only [Bind.bind, Option.bind]
          have hnb := isBinderNodeOp_eq_false_of_ne (op := op)
            (fun h => by rw [h] at hq; exact hq rfl)
            (fun h => by rw [h] at hq; exact hq rfl) (fun h => by rw [h] at hty; cases hty)
          rw [← hbMap] at hty; exact evalDagPureOp?_ext_sound M hnb hty
            (by rw [List.map_map, List.map_map]; apply List.map_congr_left
                rintro ⟨c, hci⟩ _; have hcp := hpsz.symm ▸ hci
                dsimp only [Function.comp]; simp [hcp, (hprefMeta c hcp).1]) fun c hc => by
              rcases List.mem_map.mp hc with ⟨⟨c', hci⟩, _, rfl⟩
              have hcp := hpsz.symm ▸ hci; simp [hcp, (hprefMeta c' hcp).2]
end FullTables
/-! ### `DtModelAxioms` Lifting & `Prob` Prefix Evaluation Agreement -/
private theorem checkSels_syms_lt {syms : Array (SymKind × FunSig)} {dtId : Nat} :
    ∀ (sels : List UInt32) (args : List SmtSort),
      validateDtCtorWire?.checkSels syms dtId sels args = true →
      ∀ selSym ∈ sels.map UInt32.toNat, selSym < syms.size := by
  intro sels; induction sels with
  | nil => exact fun _ _ _ hm => by cases hm
  | cons selId _ ih =>
    intro args h selSym hmem; cases args with | nil => cases h | cons _ arest =>
      unfold validateDtCtorWire?.checkSels at h
      cases hget : syms[selId.toNat]? with | none => simp [hget] at h | some pair =>
        rcases pair with ⟨_, _⟩; simp only [hget, Bool.and_eq_true] at h
        exact (List.mem_cons.mp hmem).elim (fun h' => h' ▸ getElem?_some_lt hget) (ih arest h.2 _)
private theorem mapM_validateDtCtorWire?_syms_lt {sorts : Array SmtSort}
    {syms : Array (SymKind × FunSig)} {dtSortId : SortId} {dtId : Nat} :
    ∀ {cws : List DtCtorWire} {out : List (List SmtSort)},
      cws.mapM (validateDtCtorWire? sorts syms dtSortId dtId) = some out →
      ∀ cw ∈ cws, cw.ctorSym.toNat < syms.size ∧
        ∀ selSym ∈ cw.selSyms.toList.map UInt32.toNat, selSym < syms.size := by
  intro cws; induction cws with | nil => exact fun _ _ hm => by cases hm | cons _ _ ih =>
    intro _ h x hx; simp only [List.mapM_cons] at h
    rcases bind_some_inv h with ⟨_, h1, h⟩; rcases bind_some_inv h with ⟨_, h2, _⟩
    rcases List.mem_cons.mp hx with rfl | htail
    · unfold validateDtCtorWire? at h1
      rcases bind_some_inv h1 with ⟨⟨_, csig⟩, hcs, h1⟩; rcases bind_some_inv h1 with ⟨_, _, h1⟩
      rcases cpc_bool_ite_none_inv h1 with ⟨_, h1⟩; rcases cpc_bool_ite_some_inv h1 with ⟨hchk, _⟩
      exact ⟨getElem?_some_lt hcs, checkSels_syms_lt x.selSyms.toList csig.args hchk⟩
    · exact ih h2 x htail
private theorem extractValidatedDtWires?_syms_lt {sorts : Array SmtSort}
    {syms : Array (SymKind × FunSig)} :
    ∀ {dws : List DtDeclWire} {specs : List (Nat × List (List SmtSort))},
      extractValidatedDtWires? sorts syms dws = some specs →
      ∀ dw ∈ dws, ∀ cw ∈ dw.ctors.toList, cw.ctorSym.toNat < syms.size ∧
        ∀ selSym ∈ cw.selSyms.toList.map UInt32.toNat, selSym < syms.size := by
  intro dws; induction dws with | nil => exact fun _ _ hm => by cases hm | cons dw _ ih =>
    intro _ h d hd; unfold extractValidatedDtWires? at h
    rcases cpc_bool_ite_none_inv h with ⟨_, h⟩
    cases hs : sorts[dw.sortId.toNat]? with | none => simp [hs] at h | some s =>
      cases s with
      | dt _ =>
        simp only [hs] at h; rcases bind_some_inv h with ⟨_, hm, h⟩
        rcases bind_some_inv h with ⟨_, ht, _⟩
        rcases List.mem_cons.mp hd with rfl | htail
        · exact mapM_validateDtCtorWire?_syms_lt hm
        · exact ih ht d htail
      | _ => simp [hs] at h
private theorem probToDtDecls_syms_lt {p : Prob} (hdtWf : Wire.DtDeclsWf p) :
    ∀ dDecl ∈ Wire.probToDtDecls p, ∀ c ∈ dDecl.ctors,
      c.ctorSym < p.sigExt.funs.length ∧ ∀ selSym ∈ c.selSyms, selSym < p.sigExt.funs.length := by
  rcases hdtWf with ⟨sorts, syms, hsorts, hsyms, hdtB⟩
  have hsz := (resolveSymTableMode?_full_inv p.pool sorts p.syms.toList #[] syms hsyms).2.1
  have hsigLen : p.sigExt.funs.length = syms.size := by
    simp only [Prob.sigExt, List.length_map, Array.length_toList]
    rw [hsz, Array.size_empty, Nat.zero_add, Array.length_toList]
  unfold dtDeclsWfWithTablesB at hdtB
  cases hdec : decodeDtTable? p.dt with | none => simp [hdec] at hdtB | some dts =>
    simp only [hdec] at hdtB
    cases hext : extractValidatedDtWires? sorts syms dts.toList with
    | none => simp [hext] at hdtB
    | some _ =>
      intro dDecl hdMem c hcMem; unfold Wire.probToDtDecls at hdMem
      simp only [hsorts, hdec, List.mem_filterMap] at hdMem
      rcases hdMem with ⟨dw, hdwMem, hmap⟩
      cases hget : sorts[dw.sortId.toNat]? with | none => simp [hget] at hmap | some s =>
        cases s with
        | dt _ =>
          simp only [hget, Option.some.injEq] at hmap; subst hmap
          rcases List.mem_map.mp hcMem with ⟨cw, hcwMem, rfl⟩
          rw [hsigLen]; exact extractValidatedDtWires?_syms_lt hext dw hdwMem cw hcwMem
        | _ => simp [hget] at hmap
section Lift
variable {sig₀ sig₁ : Sig} (hPfx : sig₁.funs.take sig₀.funs.length = sig₀.funs)
private theorem liftModel_sym_eq_of_lt (M₀ : Model sig₀) {k : Nat} (hk₀ : k < sig₀.funs.length)
    (hk₁ : k < sig₁.funs.length) :
    (Wire.liftModel hPfx M₀).sym ⟨k, hk₁⟩ =
      (funs_get_eq_of_take hPfx hk₀).symm ▸ M₀.sym ⟨k, hk₀⟩ := by
  dsimp only [Wire.liftModel]; simp only [hk₀, ↓reduceDIte]
private theorem liftModel_sym_prop (M₀ : Model sig₀) {k : Nat} (hk₀ : k < sig₀.funs.length)
    (hk₁ : k < sig₁.funs.length) (P : (f : FunSig) → FunVal M₀.R M₀.U M₀.D f.args f.ret → Prop) :
    P (sig₁.funs.get ⟨k, hk₁⟩) ((Wire.liftModel hPfx M₀).sym ⟨k, hk₁⟩) ↔
      P (sig₀.funs.get ⟨k, hk₀⟩) (M₀.sym ⟨k, hk₀⟩) := by
  rw [liftModel_sym_eq_of_lt hPfx M₀ hk₀ hk₁]; generalize (funs_get_eq_of_take hPfx hk₀).symm = hf
  revert hf; generalize sig₁.funs.get ⟨k, hk₁⟩ = f₁; intro hf; subst hf; exact Iff.rfl
private theorem liftModel_exists_sym_prop (M₀ : Model sig₀) {k : Nat} (hk₀ : k < sig₀.funs.length)
    (P : (f : FunSig) → FunVal M₀.R M₀.U M₀.D f.args f.ret → Prop) :
    (∃ hk₁ : k < sig₁.funs.length,
      P (sig₁.funs.get ⟨k, hk₁⟩) ((Wire.liftModel hPfx M₀).sym ⟨k, hk₁⟩)) ↔
    P (sig₀.funs.get ⟨k, hk₀⟩) (M₀.sym ⟨k, hk₀⟩) :=
  ⟨fun ⟨h, hp⟩ => (liftModel_sym_prop hPfx M₀ hk₀ h P).mp hp, fun hp =>
    ⟨Nat.lt_of_lt_of_le hk₀ (funs_len_le_of_take hPfx),
     (liftModel_sym_prop hPfx M₀ hk₀ _ P).mpr hp⟩⟩
private theorem isCtorVal_liftModel_iff (M₀ : Model sig₀) {dtId ctorSym : Nat}
    (hc₀ : ctorSym < sig₀.funs.length) (x : M₀.D dtId) :
    isCtorVal (Wire.liftModel hPfx M₀) dtId ctorSym x ↔ isCtorVal M₀ dtId ctorSym x :=
  (liftModel_exists_sym_prop hPfx M₀ hc₀ fun f fn => ∃ (hr : f.ret = .dt dtId) (a : M₀.Args f.args),
    castSortVal (M := M₀) hr (FunVal.apply fn a) = x).trans
    ⟨fun ⟨hr, a, he⟩ => ⟨hc₀, hr, a, he⟩,
     fun ⟨h', hr, a, he⟩ => Subsingleton.elim h' hc₀ ▸ ⟨hr, a, he⟩⟩
private theorem evalDtUpdateVal_liftModel (M₀ : Model sig₀) {dts : List DtDecl}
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
        (liftModel_exists_sym_prop hPfx M₀ (hBnd dD hdM c hcM) (Q c y)).trans
          ⟨fun h => ⟨_, h⟩, fun ⟨_, h⟩ => h⟩
  exact congrArg (fun P : M₀.D dtId → Prop => @dite (M₀.D dtId) (∃ y, P y)
    (Classical.propDecidable _) (fun h => Classical.choose h) (fun _ => x))
    (funext fun y => propext (hrel y))
private theorem liftModel_sym2_prop (M₀ : Model sig₀) {i j : Nat}
    (hi₀ : i < sig₀.funs.length) (hi₁ : i < sig₁.funs.length) (hj₀ : j < sig₀.funs.length)
    (hj₁ : j < sig₁.funs.length)
    (P : (f₁ : FunSig) → FunVal M₀.R M₀.U M₀.D f₁.args f₁.ret →
         (f₂ : FunSig) → FunVal M₀.R M₀.U M₀.D f₂.args f₂.ret → Prop) :
    P (sig₁.funs.get ⟨i, hi₁⟩) ((Wire.liftModel hPfx M₀).sym ⟨i, hi₁⟩)
      (sig₁.funs.get ⟨j, hj₁⟩) ((Wire.liftModel hPfx M₀).sym ⟨j, hj₁⟩) ↔
    P (sig₀.funs.get ⟨i, hi₀⟩) (M₀.sym ⟨i, hi₀⟩) (sig₀.funs.get ⟨j, hj₀⟩) (M₀.sym ⟨j, hj₀⟩) :=
  (liftModel_sym_prop hPfx M₀ hi₀ hi₁ fun f₁ fn₁ => P f₁ fn₁ _ _).trans
    (liftModel_sym_prop hPfx M₀ hj₀ hj₁ (P _ _))
private theorem dtModelAxioms_liftModel {dts : List DtDecl}
    (hBnd : ∀ dDecl ∈ dts, ∀ c ∈ dDecl.ctors,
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
      (hdt.injective dDecl hd c hcMem _)
  disjoint dDecl hd c₁ h1 c₂ h2 hne hc₁ hr₁ a₁ hc₂ := by
    revert hr₁ a₁
    exact (liftModel_sym2_prop hPfx M₀ (hBnd dDecl hd c₁ h1).1 hc₁ (hBnd dDecl hd c₂ h2).1 hc₂
      fun f₁ fn₁ f₂ fn₂ => ∀ (hr₁ : f₁.ret = .dt dDecl.dtId) (a₁ : M₀.Args f₁.args)
        (hr₂ : f₂.ret = .dt dDecl.dtId) (a₂ : M₀.Args f₂.args),
        castSortVal (M := M₀) hr₁ (FunVal.apply fn₁ a₁) ≠
          castSortVal (M := M₀) hr₂ (FunVal.apply fn₂ a₂)).mpr fun hr₁ a₁ =>
      hdt.disjoint dDecl hd c₁ h1 c₂ h2 hne _ hr₁ a₁ _
  selector dDecl hd c hcMem hc₁ hr j selSym hselMem hsel₁ := by
    have hsel₀ := (hBnd dDecl hd c hcMem).2 selSym (List.mem_of_getElem? hselMem)
    revert hr j hselMem
    exact (liftModel_sym2_prop hPfx M₀ (hBnd dDecl hd c hcMem).1 hc₁ hsel₀ hsel₁
      fun fC fnC fS fnS => ∀ (hr : fC.ret = .dt dDecl.dtId) (j : Fin fC.args.length),
        c.selSyms[j.val]? = some selSym → ∀ (hdom : fS.args = [.dt dDecl.dtId])
          (hcod : fS.ret = fC.args.get j) (a : M₀.Args fC.args),
          castSortVal (M := M₀) hcod (FunVal.apply fnS
            (hdom ▸ ArgsVal.cons (castSortVal (M := M₀) hr (FunVal.apply fnC a)) ArgsVal.nil)) =
            argsValGet a j).mpr fun hr j hm => hdt.selector dDecl hd c hcMem _ hr j selSym hm hsel₀
  acyclic := by
    rcases hdt.acyclic with ⟨rank, hrank⟩; refine ⟨rank, fun sub par h => ?_⟩
    rcases h with ⟨dDecl, hd, hparEq, c, hcMem, hc₁, hr, a, j, ha, hp, hs⟩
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
  by_cases hp : P <;> simp only [hp, ↓reduceDIte]; exact h hp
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
  have hdtBnd dD hd c hc := (probToDtDecls_syms_lt hdtWf dD hd c hc).1
  have hnodeBounds (k : Nat) (hk : k < p.nodes.size) : p.nodes[k].sortId.toNat < p.sorts.size ∧
      (p.nodes[k].ar = .symRef → p.nodes[k].a0.toNat < p.syms.size) ∧
      (p.nodes[k].ar = .symApp → ∀ hOff : p.nodes[k].a0.toNat < p.pool.size,
        (p.pool[p.nodes[k].a0.toNat]'hOff).toNat < p.syms.size) ∧
      (p.nodes[k].ar = .inline2 → p.nodes[k].op = NodeOp.dtTester.toUInt16 →
        p.nodes[k].a0.toNat < p.syms.size) := by
    rcases hpNItems k (by simpa using hk) with ⟨_, _, _, _, _, hrec⟩
    simp only [Array.getElem_toList] at hrec
    rcases validateNodeRecMode?_full_meta hrec with ⟨hsid, op, hop, _, _, _, _, hext⟩
    refine ⟨hpSSz ▸ hsid,
      fun har => by dsimp only [ExtNodeSpec] at hext; rw [har] at hext; exact hpSySz ▸ hext.2.1,
      fun har _ => by
        dsimp only [ExtNodeSpec] at hext; rw [har] at hext
        rcases hext.2 with ⟨_, hSym, _⟩; exact hpSySz ▸ hSym,
      fun har htop => by
        cases Option.some.inj (hop.symm.trans (by rw [htop]; rfl))
        dsimp only [ExtNodeSpec] at hext; rw [har] at hext; exact hpSySz ▸ (hext rfl).1⟩
  have hPureEq op declSort children vals (hch : ∀ c ∈ children, c < p.nodes.size) :
      evalDagPureOp? d₁ (d₁.liftModelExt M₀) op declSort children vals =
        evalDagPureOp? d₂ (d₂.liftModelExt M₀) op declSort children vals :=
    Cpc.Wire.evalPureOpWith?_congr (toTheoryModel (d₁.liftModelExt M₀))
      d₁.natLitAt? d₂.natLitAt? op declSort children vals fun c hc => by
        rw [d₁.natLitAt?_prob_of_sortId_lt (hch c hc) (hnodeBounds c (hch c hc)).1,
          d₂.natLitAt?_prob_of_sortId_lt (hch c hc) (hnodeBounds c (hch c hc)).1]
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
    induction cs with | nil => rfl | cons c rest ih =>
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
    unfold evalDagStepExt?; rw [d₁.nodeRec?_prob hi, d₂.nodeRec?_prob hi]
    dsimp only [Bind.bind, Option.bind]
    cases hop : NodeOp.ofUInt16? p.nodes[i].op with | none => rfl | some op =>
      have hopCode := toUInt16_of_nodeOpOfUInt16? hop; dsimp only [Bind.bind, Option.bind]
      have hp1 := d₁.poolForNode_prob hi; have hp2 := d₂.poolForNode_prob hi
      cases har : p.nodes[i].ar with
      | literal => dsimp only; rw [d₁.litsForNode_prob hi, d₂.litsForNode_prob hi, hnsEq]
      | inline0 => dsimp only; rw [hnsEq]; exact hPureEq op _ [] [] fun _ h => by cases h
      | inline1 =>
        dsimp only; refine dite_none_congr fun hc0 => ?_; rw [hnsEq]
        exact optBindCongr (ih _ hc0 (Nat.lt_trans hc0 hi) env) fun v0 =>
          hPureEq op _ [p.nodes[i].a0.toNat] [v0] fun c hc => by
            simp at hc; subst hc; exact Nat.lt_trans hc0 hi
      | inline2 =>
        dsimp only; by_cases hdtT : op == .dtTester
        · simp only [hdtT, ↓reduceIte]
          have ha0P : p.nodes[i].a0.toNat < p.sigExt.funs.length := by
            simp only [Prob.sigExt, List.length_map, Array.length_toList]
            exact hdtTBnd har (by rw [← hopCode, beq_iff_eq.mp hdtT])
          refine dite_none_congr fun hScrut =>
            optBindCongr (ih _ hScrut (Nat.lt_trans hScrut hi) env) fun ⟨σS, xS⟩ => by
              cases σS <;> try rfl
              exact congrArg (fun P => some (⟨.bool, P⟩ : DynVal M₀.R M₀.U M₀.D)) (propext
                ((isCtorVal_liftModel_iff d₁.sigExt_funs_take M₀ ha0P xS).trans
                  (isCtorVal_liftModel_iff d₂.sigExt_funs_take M₀ ha0P xS).symm))
        · simp only [hdtT, Bool.false_eq_true, ↓reduceIte]
          refine dite_none_congr fun hc0 => dite_none_congr fun hc1 => ?_; rw [hnsEq]
          exact optBindCongr (ih _ hc0 (Nat.lt_trans hc0 hi) env) fun v0 =>
            optBindCongr (ih _ hc1 (Nat.lt_trans hc1 hi) env) fun v1 =>
              hPureEq op _ [p.nodes[i].a0.toNat, p.nodes[i].a1.toNat] [v0, v1] fun c hc => by
                simp at hc; rcases hc with rfl | rfl <;> exact Nat.lt_trans ‹_› hi
      | symRef =>
        dsimp only; apply ite_none_congr; have hsymP := hsrBnd har
        have h1 : p.nodes[i].a0.toNat < d₁.nSyms := Nat.lt_of_lt_of_le hsymP (Nat.le_add_right _ _)
        have h2 : p.nodes[i].a0.toNat < d₂.nSyms := Nat.lt_of_lt_of_le hsymP (Nat.le_add_right _ _)
        rw [dite_eq_left h1, dite_eq_left h2, d₁.symRec?_prob hsymP, d₂.symRec?_prob hsymP]
        dsimp only [Bind.bind, Option.bind]
        apply ite_none_congr; by_cases hvk : p.syms[p.nodes[i].a0.toNat].kind == .varSym
        · rw [ite_eq_left hvk, ite_eq_left hvk]
          change some (⟨d₁.nodeSortExt i, (env p.nodes[i].a0.toNat (d₁.nodeSortExt i)).getD
              (M₀.defaultVal (d₁.nodeSortExt i))⟩ : DynVal M₀.R M₀.U M₀.D) =
            some (⟨d₂.nodeSortExt i, (env p.nodes[i].a0.toNat (d₂.nodeSortExt i)).getD
              (M₀.defaultVal (d₂.nodeSortExt i))⟩ : DynVal M₀.R M₀.U M₀.D)
          rw [hnsEq]
        · rw [ite_eq_right hvk, ite_eq_right hvk]
          exact hSymAppEq p.nodes[i].a0.toNat (by simp [Prob.sigExt, hsymP]) _ _ rfl rfl []
      | symApp =>
        dsimp only; simp only [hp1, hp2]; apply ite_none_congr
        refine dite_none_congr fun hOff => ?_
        have hsymP := hsaBnd har hOff; let symId := p.pool[p.nodes[i].a0.toNat].toNat
        have hsym1 : symId < d₁.nSyms := Nat.lt_of_lt_of_le hsymP (Nat.le_add_right _ _)
        have hsym2 : symId < d₂.nSyms := Nat.lt_of_lt_of_le hsymP (Nat.le_add_right _ _)
        dsimp only [symId] at hsym1 hsym2; rw [dite_eq_left hsym1, dite_eq_left hsym2]
        refine optBindCongr rfl fun bArgs => optBindCongr (hblCongr bArgs) fun vals =>
          hSymAppEq symId (by simp [Prob.sigExt, symId, hsymP]) _ _
            (by simp only [hp1]; rfl) (by simp only [hp2]; rfl) vals
      | pooled =>
        dsimp only; by_cases hdtU : op == .dtUpdater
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
            apply ite_else_none_congr; by_cases hfo : (op == .forallOp) = true <;>
              (simp only [hfo, Bool.false_eq_true, ↓reduceIte]; congr 2; apply congrFun
               apply congrArg; funext env'; rw [hihB env']
               cases d₂.evalNodeExt? (d₂.liftModelExt M₀) bBody.1 env' <;> rfl)
          · rw [ite_eq_right hq, ite_eq_right hq, hnsEq]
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
section PureOpHelpers
variable {R : Type} {U D : Nat → Type} {p : Array ValidNodeInfo}
private theorem castDynList?_two (σ : SmtSort) (x y : Value R U D σ) :
    castDynList? σ [(⟨σ, x⟩ : DynVal R U D), ⟨σ, y⟩] = some [x, y] := by
  dsimp only [castDynList?, Bind.bind, Option.bind]; rw [castDynVal?_self, castDynVal?_self]
private theorem foldLeft1_two {α : Type} (op : α → α → α) (u x y : α) :
    foldLeft1 op u [x, y] = op x y := by unfold foldLeft1; unfold foldLeft1; rfl
private theorem map_cs1 (p : Array ValidNodeInfo) {a0 : Nat} (h0 : a0 < p.size) :
    ([a0].map fun c => if h : c < p.size then p[c].sort else .bool) = [p[a0].sort] := by
  simp only [List.map_cons, List.map_nil, h0, ↓reduceDIte]
private theorem map_cs2 (p : Array ValidNodeInfo) {a0 a1 : Nat} (h0 : a0 < p.size)
    (h1 : a1 < p.size) : ([a0, a1].map fun c => if h : c < p.size then p[c].sort else .bool) =
      [p[a0].sort, p[a1].sort] := by simp only [List.map_cons, List.map_nil, h0, h1, ↓reduceDIte]
private theorem ty1_eq {a0 : Nat} {s0 s1 decl : SmtSort} (h0 : a0 < p.size)
    (h : (([a0].map fun c => if h : c < p.size then p[c].sort else .bool) == [s0] &&
      decl == s1) = true) : p[a0].sort = s0 := by
  rw [map_cs1 p h0] at h; simp only [Bool.and_eq_true, beq_iff_eq, List.cons.injEq, and_true] at h
  exact h.1
private theorem ty2_eq {a0 a1 : Nat} {s decl : SmtSort} (h0 : a0 < p.size) (h1 : a1 < p.size)
    (h : (([a0, a1].map fun c => if h : c < p.size then p[c].sort else .bool) == [s, s] &&
      decl == s) = true) : p[a0].sort = s ∧ p[a1].sort = s := by
  rw [map_cs2 p h0 h1] at h
  simp only [Bool.and_eq_true, beq_iff_eq, List.cons.injEq, and_true] at h; exact h.1
private theorem tyNary2_eq {a0 a1 : Nat} {s decl : SmtSort} (h0 : a0 < p.size) (h1 : a1 < p.size)
    (h : (decide ([a0, a1].length ≥ 2) && allEqSort s ([a0, a1].map fun c =>
      if h : c < p.size then p[c].sort else .bool) && decl == s) = true) :
    p[a0].sort = s ∧ p[a1].sort = s := by
  rw [map_cs2 p h0 h1] at h; simp only [allEqSort, Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨h.1.2.1, h.1.2.2.1⟩
private theorem tyNary_all {cs : List Nat} {s decl : SmtSort}
    (h : (decide (cs.length ≥ 2) && allEqSort s (cs.map fun c =>
      if h : c < p.size then p[c].sort else .bool) && decl == s) = true) :
    allEqSort s (cs.map fun c => if h : c < p.size then p[c].sort else .bool) = true :=
  ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp h).1).2
private theorem tyBvUnary1 {a0 w : Nat} (h0 : a0 < p.size)
    (h : (match ([a0].map fun c => if h : c < p.size then p[c].sort else .bool) with
      | [.bv w0] => SmtSort.bv w == .bv w0 | _ => false) = true) : p[a0].sort = .bv w := by
  rw [map_cs1 p h0] at h; cases hs0 : p[a0].sort with
  | bv w0 =>
    rw [hs0] at h; simp only [beq_iff_eq, SmtSort.bv.injEq] at h; exact congrArg SmtSort.bv h.symm
  | _ => rw [hs0] at h; cases h
private theorem tyBvBin2 {a0 a1 w : Nat} (h0 : a0 < p.size) (h1 : a1 < p.size)
    (h : (match ([a0, a1].map fun c => if h : c < p.size then p[c].sort else .bool) with
      | [.bv w1, .bv w2] => w1 == w2 && SmtSort.bv w == .bv w1 | _ => false) = true) :
    p[a0].sort = .bv w ∧ p[a1].sort = .bv w := by
  rw [map_cs2 p h0 h1] at h; cases hs0 : p[a0].sort with
  | bv w1 =>
    cases hs1 : p[a1].sort with
    | bv w2 =>
      rw [hs0, hs1] at h; simp only [Bool.and_eq_true, beq_iff_eq, SmtSort.bv.injEq] at h
      exact ⟨congrArg SmtSort.bv h.2.symm, congrArg SmtSort.bv (h.1.symm.trans h.2.symm)⟩
    | _ => rw [hs0, hs1] at h; cases h
  | _ => rw [hs0] at h; cases h
private theorem tyBvNary2 {a0 a1 : Nat} {decl : SmtSort} (h0 : a0 < p.size) (h1 : a1 < p.size)
    (h : (match ([a0, a1].map fun c => if h : c < p.size then p[c].sort else .bool) with
      | .bv w0 :: s1 :: rest => allEqSort (.bv w0) (s1 :: rest) && decl == .bv w0 | _ => false) =
      true) : ∃ w0, decl = .bv w0 ∧ p[a0].sort = .bv w0 ∧ p[a1].sort = .bv w0 := by
  rw [map_cs2 p h0 h1] at h; cases hs0 : p[a0].sort with
  | bv w0 =>
    rw [hs0] at h; simp only [allEqSort, Bool.and_eq_true, beq_iff_eq] at h
    exact ⟨w0, h.2, rfl, h.1.1⟩
  | _ => rw [hs0] at h; cases h
private theorem evUnOp (sA sR : SmtSort) (f : Value R U D sA → Value R U D sR)
    (x : Value R U D sA) : Option.casesOn (castDynList? sA [(⟨sA, x⟩ : DynVal R U D)]) none
      (fun xs => List.casesOn xs none fun a tl => List.casesOn tl (some ⟨sR, f a⟩) fun _ _ => none)
      = some (⟨sR, f x⟩ : DynVal R U D) := by
  dsimp only [castDynList?, Bind.bind, Option.bind]; rw [castDynVal?_self]
private theorem evBinOp (sA sR : SmtSort) (f : Value R U D sA → Value R U D sA → Value R U D sR)
    (x y : Value R U D sA) : Option.casesOn (castDynList? sA [(⟨sA, x⟩ : DynVal R U D), ⟨sA, y⟩])
      none (fun xs => List.casesOn xs none fun a t1 =>
        List.casesOn t1 none fun b t2 => List.casesOn t2 (some ⟨sR, f a b⟩) fun _ _ => none) =
    some (⟨sR, f x y⟩ : DynVal R U D) := by rw [castDynList?_two]
private theorem evNary2 (σ : SmtSort) (f : Value R U D σ → Value R U D σ → Value R U D σ)
    (u x y : Value R U D σ) : (castDynList? σ [(⟨σ, x⟩ : DynVal R U D), ⟨σ, y⟩] >>= fun xs =>
      some (⟨σ, foldLeft1 f u xs⟩ : DynVal R U D)) = some ⟨σ, f x y⟩ := by
  rw [castDynList?_two]
  exact congrArg (fun v => some (⟨σ, v⟩ : DynVal R U D)) (foldLeft1_two f u x y)
private theorem evBinBv2 {w : Nat} (f : BitVec w → BitVec w → BitVec w) (x y : BitVec w) :
    (castDynVal? (.bv w) (⟨.bv w, y⟩ : DynVal R U D) >>= fun y' =>
      some (⟨.bv w, f x y'⟩ : DynVal R U D)) = some ⟨.bv w, f x y⟩ := by rw [castDynVal?_self]; rfl
end PureOpHelpers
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
  have hs := (validateNodeRec?_inv hvn).1
  rcases validateNodeRec?_inline1_inv hs hop har hvn with ⟨_, hc0P, hty⟩
  exact ⟨hpsz ▸ hc0P, pref, hpsz, hprefS, hlocS hs ▸ hty⟩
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
  have hs := (validateNodeRec?_inv hvn).1
  rcases validateNodeRec?_inline2_inv hs hop har hvn with ⟨_, hc0P, hc1P, hty⟩
  exact ⟨hpsz ▸ hc0P, hpsz ▸ hc1P, pref, hpsz, hprefS, hlocS hs ▸ hty⟩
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
  have hs := (validateNodeRec?_inv hvn).1
  rcases validateNodeRec?_pooled_inv hs hop har hvn with ⟨h3, cs, hex, hty⟩
  exact ⟨h3 hnb, pref, cs, hpsz, hprefS, hpsz ▸ hex, hlocS hs ▸ hty⟩
public theorem extractPoolChildren?_map_range (pool : Array UInt32) (bound : Nat) :
    ∀ (cnt off : Nat) {cs : List Nat}, extractPoolChildren? pool bound off cnt = some cs →
      cs.length = cnt ∧ (∀ c ∈ cs, c < bound) ∧
      (∀ k < cnt, ∃ ck, pool[off + k]? = some ck ∧ cs[k]? = some ck.toNat) ∧
      cs = (List.range cnt).map fun k =>
        match pool[off + k]? with | some ck => ck.toNat | none => 0 := by
  intro cnt; induction cnt with
  | zero =>
    intro _ _ h; cases Option.some.inj h
    exact ⟨rfl, (by simp), fun _ hk => absurd hk (Nat.not_lt_zero _), rfl⟩
  | succ cnt ih =>
    intro off _ h; unfold extractPoolChildren? at h; rcases Wire.dite_none_elim h with ⟨hOff, h⟩
    by_cases hBnd : pool[off].toNat < bound; rotate_left; · simp [hBnd] at h
    simp only [hBnd, ↓reduceIte] at h
    cases hrec : extractPoolChildren? pool bound (off + 1) cnt with
    | none => simp [hrec] at h
    | some rest =>
      simp only [hrec, Option.some.injEq] at h; subst h
      rcases ih (off + 1) hrec with ⟨hl, hm, hg, hmp⟩
      refine ⟨by simp [hl], fun c hc => (List.mem_cons.mp hc).elim (· ▸ hBnd) (hm c), fun k hk =>
        match k with
        | 0 => ⟨pool[off], by simp [Array.getElem?_eq_getElem hOff], rfl⟩
        | k' + 1 => by
          rcases hg k' (Nat.lt_of_succ_lt_succ hk) with ⟨ck, hp, hc⟩
          exact ⟨ck, by simpa [(add_succ_eq off k').symm] using hp, hc⟩, ?_⟩
      rw [List.range_succ_eq_map, List.map_cons, List.map_map, hmp]; congr 1
      · simp [Array.getElem?_eq_getElem hOff]
      · exact List.map_congr_left fun k _ => by simp [Function.comp, (add_succ_eq off k).symm]
public theorem castDynList?_map_uniform {R : Type} {U D : Nat → Type} (σ : SmtSort)
    (f : Nat → Value R U D σ) : ∀ cs : List Nat,
      castDynList? σ (cs.map fun c => (⟨σ, f c⟩ : DynVal R U D)) = some (cs.map f)
  | [] => rfl
  | _ :: cs => by
    dsimp only [List.map, castDynList?, Bind.bind, Option.bind]
    rw [castDynVal?_self, castDynList?_map_uniform σ f cs]
private theorem evNaryMap {R : Type} {U D : Nat → Type} (σ : SmtSort)
    (f : Value R U D σ → Value R U D σ → Value R U D σ) (u : Value R U D σ)
    (val : Nat → Value R U D σ) (cs : List Nat) :
    (castDynList? σ (cs.map fun c => (⟨σ, val c⟩ : DynVal R U D)) >>= fun xs =>
      some (⟨σ, foldLeft1 f u xs⟩ : DynVal R U D)) = some ⟨σ, foldLeft1 f u (cs.map val)⟩ := by
  rw [castDynList?_map_uniform σ val cs]; rfl
public theorem allEqSort_mem {s0 : SmtSort} :
    ∀ {ss : List SmtSort}, allEqSort s0 ss = true → ∀ s ∈ ss, s = s0
  | [], _, _, hm => by cases hm
  | _ :: rest, h, x, hx => by
    simp only [allEqSort, Bool.and_eq_true, beq_iff_eq] at h
    exact (List.mem_cons.mp hx).elim (· ▸ h.1) (allEqSort_mem h.2 x)
private theorem foldLeft1_intAdd_aux (a : Int) (ns : List Int) :
    foldLeft1 Ops.Ints.intAdd 0 (a :: ns) = a + ns.sum := by
  induction ns generalizing a with
  | nil => rw [foldLeft1.eq_def]; exact (Int.add_zero a).symm
  | cons b _ ih =>
    rw [foldLeft1.eq_def]; dsimp only [Ops.Ints.intAdd]; rw [ih (a + b), Int.add_assoc]; rfl
private theorem foldLeft1_realAdd_aux {R : Type} [RealField R] (a : R) (xs : List R) :
    foldLeft1 Ops.Reals.realAdd (0 : R) (a :: xs) = xs.foldl (· + ·) a := by
  induction xs generalizing a with
  | nil => rw [foldLeft1.eq_def]; rfl
  | cons b _ ih => rw [foldLeft1.eq_def]; exact ih (a + b)
private theorem foldLeft1_smtOr_aux (acc : Prop) (ps : List Prop) :
    (acc ∨ ∃ p ∈ ps, p) → foldLeft1 Ops.Core.smtOr False (acc :: ps) := by
  induction ps generalizing acc with
  | nil => rw [foldLeft1.eq_def]; rintro (ha | ⟨_, hm, _⟩) <;> first | exact ha | cases hm
  | cons b _ ih =>
    intro h; rw [foldLeft1.eq_def]; apply ih (acc ∨ b)
    rcases h with ha | ⟨p, hpM, hp⟩; · exact Or.inl (Or.inl ha)
    · exact (List.mem_cons.mp hpM).elim (fun e => Or.inl (Or.inr (e ▸ hp)))
        fun ht => Or.inr ⟨p, ht, hp⟩
private theorem pureDag_in1_val (hctx : PureDagEvalCtx d tm ev holds) {i : Nat} (hi : i < d.nNodes)
    {nr : NodeRec} (hr : d.nodeRec? i = some nr) (har : nr.ar = .inline1) {op : NodeOp}
    (hop : nr.op = op.toUInt16) (hni : isIndexedPureOp op = false) (σ₀ σ₁ : SmtSort)
    (d₀ : Value tm.R tm.U tm.D σ₀) (d₁ : Value tm.R tm.U tm.D σ₁)
    (f : Value tm.R tm.U tm.D σ₀ → Value tm.R tm.U tm.D σ₁)
    (htyS : ∀ (pref : Array ValidNodeInfo) (hc0 : nr.a0.toNat < pref.size),
      checkOpTypingB pref op [nr.a0.toNat] (d.nodeSortExt i) = true → pref[nr.a0.toNat].sort = σ₀)
    (hevOp : ∀ x : Value tm.R tm.U tm.D σ₀,
      evalTheoryOp? tm op (d.nodeSortExt i) [⟨σ₀, x⟩] = some ⟨σ₁, f x⟩) :
    (castDynVal? σ₁ (ev i)).getD d₁ = f ((castDynVal? σ₀ (ev nr.a0.toNat)).getD d₀) := by
  have hopS : NodeOp.ofUInt16? nr.op = some op := by rw [hop]; exact NodeOp.ofUInt16?_toUInt16 op
  rcases pureDag_in1_spec hctx hi hr har hopS with ⟨hc0, pref, hpsz, hprefS, hty⟩
  have h0P := hpsz.symm ▸ hc0; rw [hctx.in1Eq i hi nr op _ hr har hopS hni hc0 (by
    rw [pureDag_ev_typed hctx (Nat.lt_trans hc0 hi) ((hprefS _ h0P).symm.trans (htyS _ h0P hty)) d₀]
    exact hevOp _), castDynVal?_self]; rfl
private theorem pureDag_in2_val (hctx : PureDagEvalCtx d tm ev holds) {i : Nat} (hi : i < d.nNodes)
    {nr : NodeRec} (hr : d.nodeRec? i = some nr) (har : nr.ar = .inline2) {op : NodeOp}
    (hop : nr.op = op.toUInt16) (hnT : op ≠ .dtTester) (hni : isIndexedPureOp op = false)
    (σ : SmtSort) (d₀ : Value tm.R tm.U tm.D σ)
    (f : Value tm.R tm.U tm.D σ → Value tm.R tm.U tm.D σ → Value tm.R tm.U tm.D σ)
    (htyS : ∀ (pref : Array ValidNodeInfo) (hc0 : nr.a0.toNat < pref.size)
      (hc1 : nr.a1.toNat < pref.size),
      checkOpTypingB pref op [nr.a0.toNat, nr.a1.toNat] (d.nodeSortExt i) = true →
      pref[nr.a0.toNat].sort = σ ∧ pref[nr.a1.toNat].sort = σ)
    (hevOp : ∀ x y : Value tm.R tm.U tm.D σ,
      evalTheoryOp? tm op (d.nodeSortExt i) [⟨σ, x⟩, ⟨σ, y⟩] = some ⟨σ, f x y⟩) :
    (castDynVal? σ (ev i)).getD d₀ = f ((castDynVal? σ (ev nr.a0.toNat)).getD d₀)
        ((castDynVal? σ (ev nr.a1.toNat)).getD d₀) := by
  have hopS : NodeOp.ofUInt16? nr.op = some op := by rw [hop]; exact NodeOp.ofUInt16?_toUInt16 op
  rcases pureDag_in2_spec hctx hi hr har hopS hnT with ⟨hc0, hc1, pref, hpsz, hprefS, hty⟩
  have h0P := hpsz.symm ▸ hc0; have h1P := hpsz.symm ▸ hc1
  rcases htyS pref h0P h1P hty with ⟨hs0P, hs1P⟩
  rw [hctx.in2Eq i hi nr op _ hr har hopS hnT hni hc0 hc1
    (by rw [pureDag_ev_typed hctx (Nat.lt_trans hc0 hi) ((hprefS _ h0P).symm.trans hs0P) d₀,
            pureDag_ev_typed hctx (Nat.lt_trans hc1 hi) ((hprefS _ h1P).symm.trans hs1P) d₀]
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
  rcases pureDag_pooled_spec hctx hi hr har hopS hnU hnb with ⟨h3, pref, cs, hpsz, hprefS, hex, hty⟩
  rcases extractBoundedPoolChildren?_of_extractPoolChildren?
    (d.poolForNode i) i nr.a0.toNat nr.a1.toNat cs hex with ⟨bcs, hbcs, hbMap⟩
  rcases extractPoolChildren?_map_range (d.poolForNode i) i nr.a1.toNat nr.a0.toNat hex
    with ⟨hlen, hmemBnd, hpoolGet, hcsRange⟩
  have hall (c : Nat) (hc : c ∈ cs) : d.nodeSortExt c = σ := by
    have hcLt : c < pref.size := hpsz.symm ▸ hmemBnd c hc
    have hm := allEqSort_mem (htyAll pref cs hty) (pref[c]'hcLt).sort
      (List.mem_map.mpr ⟨c, hc, by simp [hcLt]⟩)
    rwa [hprefS c hcLt] at hm
  have hvalsEq : (bcs.map fun c => ev c.1) =
      cs.map fun c => (⟨σ, val c⟩ : DynVal tm.R tm.U tm.D) := by
    rw [← hbMap, List.map_map]; apply List.map_congr_left; rintro ⟨c, hc⟩ hmem
    exact hvalEq c (Nat.lt_trans hc hi)
      (hall c (by rw [← hbMap]; exact List.mem_map.mpr ⟨⟨c, hc⟩, hmem, rfl⟩))
  exact ⟨cs, hlen.symm ▸ h3, hall, hpoolGet, hcsRange, fun dv hdv =>
    hctx.poolEq i hi nr op bcs dv hr har hopS hnU hnb hni hbcs (by rwa [hvalsEq])⟩
public theorem pureDag_pooled_ne_two (hctx : PureDagEvalCtx d tm ev holds) {i : Nat}
    (hi : i < d.nNodes) {nr : NodeRec} (hr : d.nodeRec? i = some nr) (har : nr.ar = .pooled)
    {op : NodeOp} (hop : nr.op = op.toUInt16) (hnU : op ≠ .dtUpdater)
    (hnb : isBinderNodeOp op = false) (ha1 : nr.a1 = 2) : False := by
  have h1 := (pureDag_pooled_spec hctx hi hr har
    (by rw [hop]; exact NodeOp.ofUInt16?_toUInt16 op) hnU hnb).1
  have h2 : nr.a1.toNat = 2 := by rw [ha1]; rfl
  exact Nat.not_le.mpr (by decide : 2 < 3) (h2 ▸ h1)
private theorem pureDag_isIntHom (hctx : PureDagEvalCtx d tm ev holds) :
    IsIntHom d (fun i => (castDynVal? .int (ev i)).getD 0) := by
  let ival : Nat → Int := fun i => (castDynVal? .int (ev i)).getD 0
  refine ⟨fun i hi nr limbs hr har hl => ?_, fun i hi nr hr =>
    ⟨fun har hop => pureDag_in1_val hctx hi hr har hop rfl .int .int 0 0 (- ·)
        (fun _ h0 => ty1_eq h0) (evUnOp .int .int Ops.Ints.intNeg),
     fun har hop => pureDag_in2_val hctx hi hr har hop (by decide) rfl .int 0 (· + ·)
        (fun _ h0 h1 => tyNary2_eq h0 h1) (evNary2 .int Ops.Ints.intAdd 0),
     fun har hop => pureDag_in2_val hctx hi hr har hop (by decide) rfl .int 0 (· - ·)
        (fun _ h0 h1 => ty2_eq h0 h1) (evBinOp .int .int Ops.Ints.intSub),
     fun har hop => pureDag_in2_val hctx hi hr har hop (by decide) rfl .int 0 (· * ·)
        (fun _ h0 h1 => tyNary2_eq h0 h1) (evNary2 .int Ops.Ints.intMul 1),
     fun har hop _ => ?_, fun har hop ha1 =>
       (pureDag_pooled_ne_two hctx hi hr har hop (by decide) rfl ha1).elim⟩⟩
  · rcases hctx.litEq i hi nr limbs hr har hl with ⟨hPos, hNeg, _, _⟩
    exact ⟨fun hop => by dsimp only [ival]; rw [hPos hop, castDynVal?_self]; rfl,
      fun hop => by dsimp only [ival]; rw [hNeg hop, castDynVal?_self]; rfl⟩
  · rcases pureDag_pooled_uniform hctx hi hr har (op := .intAdd) (by rw [hop]; rfl)
      (by decide) rfl rfl .int ival (fun _ hk hsk => pureDag_ev_typed hctx hk hsk 0)
      (fun _ _ h => tyNary_all h) with ⟨cs, hlen3, _, hpoolGet, hcsRange, hevPool⟩
    have hfoldSum : foldLeft1 Ops.Ints.intAdd 0 (cs.map ival) = (cs.map ival).sum := by
      cases cs with | nil => cases hlen3 | cons c0 crest => exact foldLeft1_intAdd_aux _ _
    dsimp only [ival]
    rw [hevPool ⟨.int, (cs.map ival).sum⟩ ((evNaryMap .int Ops.Ints.intAdd 0 ival cs).trans
      (congrArg (fun v => some (⟨.int, v⟩ : DynVal tm.R tm.U tm.D)) hfoldSum)),
      castDynVal?_self, Option.getD_some, hcsRange, List.map_map]
    exact congrArg List.sum (List.map_congr_left fun k hk => by
      rcases hpoolGet k (List.mem_range.mp hk) with ⟨ck, hck, _⟩; simp [Function.comp, hck, ival])
private theorem pureDag_isRealHom (hctx : PureDagEvalCtx d tm ev holds) :
    letI : RealField tm.R := tm.realField
    IsRealHom d (fun i => (castDynVal? .int (ev i)).getD 0)
      (fun i => (castDynVal? .real (ev i)).getD 0) := by
  letI : RealField tm.R := tm.realField
  let rval : Nat → tm.R := fun i => (castDynVal? .real (ev i)).getD 0
  refine ⟨pureDag_isIntHom hctx, fun i hi nr limbs q hr har hop hl hq => ?_, fun i hi nr hr =>
    ⟨fun har hop => pureDag_in1_val hctx hi hr har hop rfl .int .real 0 0 RealField.ofInt
        (fun _ h0 => ty1_eq h0) (evUnOp .int .real (Ops.Reals.toReal (R := tm.R))),
     fun har hop => pureDag_in1_val hctx hi hr har hop rfl .real .real 0 0 (- ·)
        (fun _ h0 => ty1_eq h0) (evUnOp .real .real Ops.Reals.realNeg),
     fun har hop => pureDag_in2_val hctx hi hr har hop (by decide) rfl .real 0 (· + ·)
        (fun _ h0 h1 => tyNary2_eq h0 h1) (evNary2 .real Ops.Reals.realAdd 0),
     fun har hop => pureDag_in2_val hctx hi hr har hop (by decide) rfl .real 0 (· - ·)
        (fun _ h0 h1 => ty2_eq h0 h1) (evBinOp .real .real Ops.Reals.realSub),
     fun har hop => pureDag_in2_val hctx hi hr har hop (by decide) rfl .real 0 (· * ·)
        (fun _ h0 h1 => tyNary2_eq h0 h1) (evNary2 .real Ops.Reals.realMul 1),
     fun har hop _ => ?_, fun har hop ha1 =>
       (pureDag_pooled_ne_two hctx hi hr har hop (by decide) rfl ha1).elim⟩⟩
  · dsimp only [rval]
    rw [(hctx.litEq i hi nr limbs hr har hl).2.2.1 q hop hq, castDynVal?_self]; rfl
  · rcases pureDag_pooled_uniform hctx hi hr har (op := .realAdd) (by rw [hop]; rfl)
      (by decide) rfl rfl .real rval (fun _ hk hsk => pureDag_ev_typed hctx hk hsk 0)
      (fun _ _ h => tyNary_all h) with ⟨cs, hlen3, _, hpoolGet, hcsRange, hevPool⟩
    have hfoldEq : foldLeft1 Ops.Reals.realAdd (0 : tm.R) (cs.map rval) =
        (cs.map rval).foldl (· + ·) 0 := by
      cases cs with | nil => cases hlen3 | cons c0 crest =>
        simpa [Lean.Grind.AddCommMonoid.zero_add] using foldLeft1_realAdd_aux (rval c0) _
    dsimp only [rval]
    rw [hevPool ⟨.real, (cs.map rval).foldl (· + ·) 0⟩
      ((evNaryMap .real Ops.Reals.realAdd 0 rval cs).trans
        (congrArg (fun v => some (⟨.real, v⟩ : DynVal tm.R tm.U tm.D)) hfoldEq)),
      castDynVal?_self, Option.getD_some, hcsRange, List.map_map, List.foldl_map]
    suffices ∀ (ks : List Nat) (init : tm.R), (∀ k ∈ ks, k < nr.a1.toNat) →
        ks.foldl (fun acc k => acc + rval (match (d.poolForNode i)[nr.a0.toNat + k]? with
          | some ck => ck.toNat | none => 0)) init =
        ks.foldl (fun acc k => match (d.poolForNode i)[nr.a0.toNat + k]? with
          | some ck => acc + rval ck.toNat | none => acc) init from
      this (List.range nr.a1.toNat) 0 fun _ hk => List.mem_range.mp hk
    intro ks; induction ks with | nil => exact fun _ _ => rfl | cons k _ ihK =>
      intro init hks; rcases hpoolGet k (hks k List.mem_cons_self) with ⟨ck, hck, _⟩
      simp only [List.foldl_cons, hck]; exact ihK _ fun x hx => hks x (List.mem_cons_of_mem _ hx)
private theorem pureDag_bvBin (hctx : PureDagEvalCtx d tm ev holds) (w : Nat) {op : NodeOp}
    {bop : BitVec w → BitVec w → BitVec w} (hnT : op ≠ .dtTester) (hni : isIndexedPureOp op = false)
    (htyOp : ∀ (p : Array ValidNodeInfo) (a0 a1 : Nat) (decl : SmtSort)
      (h0 : a0 < p.size) (h1 : a1 < p.size), checkOpTypingB p op [a0, a1] decl = true →
      ∃ w0, decl = .bv w0 ∧ p[a0].sort = .bv w0 ∧ p[a1].sort = .bv w0)
    (hevOp : ∀ (decl : SmtSort) (x y : BitVec w),
      evalTheoryOp? tm op decl [⟨.bv w, x⟩, ⟨.bv w, y⟩] = some ⟨.bv w, bop x y⟩)
    (hzero : bop 0#w 0#w = 0#w)
    {i : Nat} (hi : i < d.nNodes) {nr : NodeRec} (hr : d.nodeRec? i = some nr)
    (har : nr.ar = .inline2) (hop : nr.op = op.toUInt16) :
    let bvVal : Nat → BitVec w := fun k => (castDynVal? (.bv w) (ev k)).getD 0#w
    bvVal i = bop (bvVal nr.a0.toNat) (bvVal nr.a1.toNat) := by
  intro bvVal
  have hopS : NodeOp.ofUInt16? nr.op = some op := by rw [hop]; exact NodeOp.ofUInt16?_toUInt16 op
  rcases pureDag_in2_spec hctx hi hr har hopS hnT with ⟨hc0, hc1, pref, hpsz, hprefS, hty⟩
  have h0P := hpsz.symm ▸ hc0; have h1P := hpsz.symm ▸ hc1
  rcases htyOp pref _ _ _ h0P h1P hty with ⟨w0, hsI, hs0P, hs1P⟩
  have hs0 := (hprefS _ h0P).symm.trans hs0P; have hs1 := (hprefS _ h1P).symm.trans hs1P
  by_cases hw : w0 = w
  · subst w0; dsimp only [bvVal]; rw [hctx.in2Eq i hi nr op _ hr har hopS hnT hni hc0 hc1
      (by rw [pureDag_ev_typed hctx (Nat.lt_trans hc0 hi) hs0 0#w,
              pureDag_ev_typed hctx (Nat.lt_trans hc1 hi) hs1 0#w]; exact hevOp _ _ _),
      castDynVal?_self]; rfl
  · have hnone (k : Nat) (hk : k < d.nNodes) (hsk : d.nodeSortExt k = .bv w0) : bvVal k = 0#w := by
      have h1 := (hctx.sortEq k hk).trans hsk; dsimp only [bvVal]
      cases h : ev k with | mk _ _ =>
        rw [h] at h1; dsimp only at h1; subst h1
        simp [castDynVal?, show SmtSort.bv w0 ≠ .bv w from fun he => hw (SmtSort.bv.inj he)]
    rw [hnone i hi hsI, hnone _ (Nat.lt_trans hc0 hi) hs0, hnone _ (Nat.lt_trans hc1 hi) hs1, hzero]
private theorem pureDag_isBvHom (hctx : PureDagEvalCtx d tm ev holds) (w : Nat) :
    IsBvHom d w (fun i => (castDynVal? (.bv w) (ev i)).getD 0#w) := by
  refine ⟨fun i hi nr limbs hr hs har hop hl => ?_, fun i hi nr hr hs =>
    ⟨fun har hop => pureDag_in1_val hctx hi hr har hop rfl (.bv w) (.bv w) 0#w 0#w (- ·)
        (fun _ h0 h => tyBvUnary1 h0 (hs ▸ h)) (fun _ => rfl),
     pureDag_bvBin hctx w (op := .bvadd) (by decide) rfl (fun _ _ _ _ h0 h1 => tyBvNary2 h0 h1)
        (fun _ => evNary2 (.bv w) Ops.Bv.bvadd 0#w) (BitVec.add_zero 0#w) hi hr,
     fun har hop => pureDag_in2_val hctx hi hr har hop (by decide) rfl (.bv w) 0#w (· - ·)
        (fun _ h0 h1 h => tyBvBin2 h0 h1 (hs ▸ h)) (evBinBv2 Ops.Bv.bvsub),
     pureDag_bvBin hctx w (op := .bvmul) (by decide) rfl (fun _ _ _ _ h0 h1 => tyBvNary2 h0 h1)
        (fun _ => evNary2 (.bv w) Ops.Bv.bvmul (BitVec.ofNat w 1)) BitVec.mul_zero hi hr,
     fun har ha1 _ _ _ _ =>
       ⟨fun hop => (pureDag_pooled_ne_two hctx hi hr har hop (by decide) rfl ha1).elim,
        fun hop => (pureDag_pooled_ne_two hctx hi hr har hop (by decide) rfl ha1).elim⟩⟩⟩
  dsimp only; rw [(hctx.litEq i hi nr limbs hr har hl).2.2.2 w hop hs, castDynVal?_self]; rfl
public theorem subBinChildren?_inv (hctx : PureDagEvalCtx d tm ev holds) {i : Nat}
    (hi : i < d.nNodes) {op : NodeOp} {c0 c1 : UInt32} (hnotT : op ≠ .dtTester)
    (hnotU : op ≠ .dtUpdater) (hnb : isBinderNodeOp op = false)
    (hsub : subBinChildren? d i op.toUInt16 = some (c0, c1)) :
    ∃ (nr : NodeRec) (pref : Array ValidNodeInfo), d.nodeRec? i = some nr ∧ nr.ar = .inline2 ∧
      NodeOp.ofUInt16? nr.op = some op ∧ nr.a0 = c0 ∧ nr.a1 = c1 ∧ c0.toNat < i ∧ c1.toNat < i ∧
      pref.size = i ∧ (∀ c (hc : c < pref.size), pref[c].sort = d.nodeSortExt c) ∧
      checkOpTypingB pref op [c0.toNat, c1.toNat] (d.nodeSortExt i) = true := by
  unfold subBinChildren? at hsub
  cases hr : d.nodeRec? i with | none => simp [hr] at hsub | some nr =>
    simp only [hr] at hsub; rcases cpc_bool_ite_none_inv hsub with ⟨hne, hsub⟩
    have hopS : NodeOp.ofUInt16? nr.op = some op := by
      rw [eq_of_bne_false hne]; exact NodeOp.ofUInt16?_toUInt16 op
    by_cases har2 : nr.ar == .inline2
    · simp only [har2, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hsub
      rcases hsub with ⟨ha0, ha1⟩; have har := (arityCode_beq_iff _ _).mp har2
      rcases pureDag_in2_spec hctx hi hr har hopS hnotT with ⟨hc0, hc1, pref, hpsz, hprefS, hty⟩
      exact ⟨nr, pref, rfl, har, hopS, ha0, ha1, ha0 ▸ hc0, ha1 ▸ hc1, hpsz, hprefS,
        by rwa [← ha0, ← ha1]⟩
    · simp only [har2, Bool.false_eq_true, ↓reduceIte] at hsub
      by_cases harP : (nr.ar == .pooled && nr.a1 == 2) = true; rotate_left; · simp [harP] at hsub
      simp only [Bool.and_eq_true, beq_iff_eq] at harP
      exact (pureDag_pooled_ne_two hctx hi hr ((arityCode_beq_iff _ _).mp harP.1)
        (eq_of_bne_false hne) hnotU hnb harP.2).elim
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
  have mkBool {op : NodeOp} {pop : Prop → Prop → Prop} {bop : Bool → Bool → Bool}
      (hnT : op ≠ .dtTester) (hnU : op ≠ .dtUpdater) (hnb : isBinderNodeOp op = false)
      (hni : isIndexedPureOp op = false)
      (htyOp : ∀ (p : Array ValidNodeInfo) a0 a1 decl (h0 : a0 < p.size) (h1 : a1 < p.size),
        checkOpTypingB p op [a0, a1] decl = true → p[a0].sort = .bool ∧ p[a1].sort = .bool)
      (hevOp : ∀ decl P Q, evalTheoryOp? tm op decl [⟨.bool, P⟩, ⟨.bool, Q⟩] =
        some ⟨.bool, pop P Q⟩) (hdec : ∀ P Q, @decide (pop P Q) (Classical.propDecidable _) =
        bop (@decide P (Classical.propDecidable _)) (@decide Q (Classical.propDecidable _))) :
      IsAcBinHom d op.toUInt16 bop bval := fun i hi c0 c1 hsub => by
    rcases subBinChildren?_inv hctx hi hnT hnU hnb hsub with
      ⟨nr, pref, hr, har, hopS, ha0, ha1, hc0, hc1, hpsz, hprefS, hty⟩
    have h0P := hpsz.symm ▸ hc0; have h1P := hpsz.symm ▸ hc1
    rcases htyOp pref _ _ _ h0P h1P hty with ⟨hs0P, hs1P⟩
    have hev := hctx.in2Eq i hi nr op _ hr har hopS hnT hni (ha0 ▸ hc0) (ha1 ▸ hc1) (by
      rw [ha0, ha1, pureDag_ev_bool hctx (Nat.lt_trans hc0 hi) ((hprefS _ h0P).symm.trans hs0P),
          pureDag_ev_bool hctx (Nat.lt_trans hc1 hi) ((hprefS _ h1P).symm.trans hs1P)]
      exact hevOp _ _ _)
    have hiff := hctx.holdsEq i hi; rw [hev] at hiff; dsimp only [bval]; rw [propext hiff]
    exact hdec _ _
  have mkArith {α : Type} {op : NodeOp} {f : α → α → α} {v : Nat → α}
      (hnT : op ≠ .dtTester) (hnU : op ≠ .dtUpdater) (hnb : isBinderNodeOp op = false)
      (hfn : ∀ i < d.nNodes, ∀ nr, d.nodeRec? i = some nr → nr.ar = .inline2 →
        nr.op = op.toUInt16 → v i = f (v nr.a0.toNat) (v nr.a1.toNat)) :
      IsAcBinHom d op.toUInt16 f v := fun i hi _ _ hsub => by
    rcases subBinChildren?_inv hctx hi hnT hnU hnb hsub with
      ⟨nr, _, hr, har, hopS, ha0, ha1, _, _, _, _, _⟩
    rw [← ha0, ← ha1]; exact hfn i hi nr hr har (toUInt16_of_nodeOpOfUInt16? hopS).symm
  have mkBvA w {op} {bop : BitVec w → BitVec w → BitVec w} (hnT : op ≠ .dtTester)
      (hnU : op ≠ .dtUpdater) (hnb : isBinderNodeOp op = false) (hni : isIndexedPureOp op = false)
      (htyOp : ∀ (p : Array ValidNodeInfo) a0 a1 decl (h0 : a0 < p.size) (h1 : a1 < p.size),
        checkOpTypingB p op [a0, a1] decl = true →
        ∃ w0, decl = .bv w0 ∧ p[a0].sort = .bv w0 ∧ p[a1].sort = .bv w0)
      (hevOp : ∀ decl x y, evalTheoryOp? tm op decl [⟨.bv w, x⟩, ⟨.bv w, y⟩] =
        some ⟨.bv w, bop x y⟩) (hzero : bop 0#w 0#w = 0#w) :
      IsAcBinHom d op.toUInt16 bop fun i => (castDynVal? (.bv w) (ev i)).getD 0#w :=
    mkArith hnT hnU hnb fun _ hi _ hr => pureDag_bvBin hctx w hnT hni htyOp hevOp hzero hi hr
  exact ⟨mkBool (op := .and) (by decide) (by decide) rfl rfl (fun _ _ _ _ h0 h1 => tyNary2_eq h0 h1)
      (fun _ => evNary2 .bool Ops.Core.smtAnd True)
      (fun P Q => by by_cases hp : P <;> by_cases hq : Q <;> simp [Ops.Core.smtAnd, hp, hq]),
    mkBool (op := .or) (by decide) (by decide) rfl rfl (fun _ _ _ _ h0 h1 => tyNary2_eq h0 h1)
      (fun _ => evNary2 .bool Ops.Core.smtOr False)
      (fun P Q => by by_cases hp : P <;> by_cases hq : Q <;> simp [Ops.Core.smtOr, hp, hq]),
    mkBool (op := .xor) (by decide) (by decide) rfl rfl (fun _ _ _ _ h0 h1 => tyNary2_eq h0 h1)
      (fun _ => evNary2 .bool Ops.Core.smtXor False)
      (fun P Q => by by_cases hp : P <;> by_cases hq : Q <;> simp [Ops.Core.smtXor, hp, hq]),
    mkArith (by decide) (by decide) rfl fun i hi nr hr => (hInt i hi nr hr).2.1,
    mkArith (by decide) (by decide) rfl fun i hi nr hr => (hInt i hi nr hr).2.2.2.1,
    mkArith (by decide) (by decide) rfl fun i hi nr hr => (hReal i hi nr hr).2.2.1,
    mkArith (by decide) (by decide) rfl fun i hi nr hr => (hReal i hi nr hr).2.2.2.2.1, fun w =>
      have tyB := fun (p : Array ValidNodeInfo) a0 a1 (decl : SmtSort) h0 h1 =>
        tyBvNary2 (p := p) (a0 := a0) (a1 := a1) (decl := decl) h0 h1
      ⟨mkBvA w (op := .bvand) (by decide) (by decide) rfl rfl tyB (fun _ => evNary2 (.bv w)
         Ops.Bv.bvand (BitVec.allOnes w)) BitVec.and_zero,
       mkBvA w (op := .bvor) (by decide) (by decide) rfl rfl tyB (fun _ => evNary2 (.bv w)
         Ops.Bv.bvor 0#w) BitVec.or_zero,
       mkBvA w (op := .bvxor) (by decide) (by decide) rfl rfl tyB (fun _ => evNary2 (.bv w)
         Ops.Bv.bvxor 0#w) BitVec.xor_zero,
       mkBvA w (op := .bvadd) (by decide) (by decide) rfl rfl tyB (fun _ => evNary2 (.bv w)
         Ops.Bv.bvadd 0#w) (BitVec.add_zero 0#w),
       mkBvA w (op := .bvmul) (by decide) (by decide) rfl rfl tyB (fun _ => evNary2 (.bv w)
         Ops.Bv.bvmul (BitVec.ofNat w 1)) BitVec.mul_zero⟩⟩
private theorem pureDag_orHasDisjunct (hctx : PureDagEvalCtx d tm ev holds) {P : Nat → Prop}
    {tid : Nat} (hOr : DagOrHasDisjunct d P tid) :
    ∃ lit < d.nNodes, P lit ∧ (d.nodeSortExt tid = .bool → d.nodeSortExt lit = .bool) ∧
      (holds lit → holds tid) := by
  have hIn2 {t} (hLt : t < d.nNodes) {nr} (hRec : d.nodeRec? t = some nr)
      (hOp : nr.op = NodeOp.or.toUInt16) (hAr : nr.ar = .inline2) :
      d.nodeSortExt nr.a0.toNat = .bool ∧ d.nodeSortExt nr.a1.toNat = .bool ∧
      (holds nr.a0.toNat ∨ holds nr.a1.toNat → holds t) := by
    have hopS : NodeOp.ofUInt16? nr.op = some .or := by rw [hOp]; rfl
    rcases pureDag_in2_spec hctx hLt hRec hAr hopS (by decide) with
      ⟨hc0, hc1, pref, hpsz, hprefS, hty⟩
    have h0P := hpsz.symm ▸ hc0; have h1P := hpsz.symm ▸ hc1
    rcases tyNary2_eq h0P h1P hty with ⟨hs0P, hs1P⟩
    have hs0 := (hprefS _ h0P).symm.trans hs0P; have hs1 := (hprefS _ h1P).symm.trans hs1P
    have hevI := hctx.in2Eq t hLt nr .or ⟨.bool, holds nr.a0.toNat ∨ holds nr.a1.toNat⟩
      hRec hAr hopS (by decide) rfl hc0 hc1
      (by rw [pureDag_ev_bool hctx (Nat.lt_trans hc0 hLt) hs0,
              pureDag_ev_bool hctx (Nat.lt_trans hc1 hLt) hs1]
          exact evNary2 .bool Ops.Core.smtOr False _ _)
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
    rcases pureDag_pooled_uniform hctx hLt hRec hAr (op := .or) (by rw [hOp]; rfl)
      (by decide) rfl rfl .bool holds (fun _ hk' hsk => pureDag_ev_bool hctx hk' hsk)
      (fun _ _ h => tyNary_all h) with ⟨cs, _, hallBool, hpoolGet, _, hevPool⟩
    rcases hpoolGet k hk with ⟨ck, hck, hcsk⟩; rw [hPool, Option.some.injEq] at hck; subst hck
    have hlkMem := List.mem_of_getElem? hcsk
    have hevI := hevPool ⟨.bool, foldLeft1 Ops.Core.smtOr False (cs.map holds)⟩
      (evNaryMap .bool Ops.Core.smtOr False holds cs)
    refine ⟨lk.toNat, hLkLt, hP, fun _ => hallBool _ hlkMem, fun h => ?_⟩
    apply (hctx.holdsEq tid hLt).mpr; rw [hevI]; dsimp only [dynHolds]
    have hm : holds lk.toNat ∈ cs.map holds := List.mem_map.mpr ⟨lk.toNat, hlkMem, rfl⟩
    cases hps : cs.map holds with | nil => rw [hps] at hm; cases hm | cons p0 prest =>
      apply foldLeft1_smtOr_aux p0 prest; rw [hps] at hm
      exact (List.mem_cons.mp hm).elim (fun e => Or.inl (e ▸ h)) fun ht => Or.inr ⟨_, ht, h⟩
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
    induction rs with | nil => exact fun _ _ h => (Option.some.inj h).symm | cons r _ ih =>
      intro acc out h; unfold resolveSortTable? at h
      cases hr : resolveSortRec? acc r with | none => simp [hr] at h | some s =>
        simp only [hr] at h; have hself := (cpc_bool_ite_none_inv hr).1
        have hsExt : resolveSortRecMode? .fullDtQuant acc r = some s := by
          unfold resolveSortRecMode?; simp only [hself, Bool.false_eq_true, ↓reduceIte]
          cases hk : r.kind <;> first | exact hr |
            (unfold resolveSortRec? at hr; simp [hself, hk] at hr)
        unfold resolveSortsTotalMode; rw [hsExt]; exact ih (acc.push s) out h
  have hp1 := (resolveSortTable?_inv _ _ _ hsP).1; have hc1 := (resolveSortTable?_inv _ _ _ hsC).1
  have hp2 := hExt _ _ _ hsP; have hc2 := hExt _ _ _ hsC
  refine ⟨hvt, fun nid => ?_⟩
  unfold DagView.nodeSortExt DagView.nodeSort DagView.sortOfExt DagView.sortOf
  cases ({ prob := p, cert := c } : DagView).nodeRec? nid with | none => rfl | some _ =>
    dsimp only; rw [← show allSorts = ({ prob := p, cert := c } : DagView).resolvedSortsExt by
      rw [hc2, hp2]; rfl, ← show allSorts = ({ prob := p, cert := c } : DagView).resolvedSorts by
      rw [hc1, hp1]; rfl]
section QfStepHelpers
variable (d : DagView) (M : Model d.sig) (i : Nat)
  (ih : (y : Nat) → y < i → VarEnv M.R M.U M.D → DynVal M.R M.U M.D)
  (env : VarEnv M.R M.U M.D) {nr : NodeRec} (hr : d.nodeRec? i = some nr)
include hr
private theorem evalDagStep_realLit {limbs : List UInt64} {q : Rat}
    (hop : nr.op = NodeOp.realLit.toUInt16) (har : nr.ar = .literal)
    (hl : extractLitLimbs? (d.litsForNode i) nr.a0.toNat nr.a1.toNat = some limbs)
    (hq : limbsToRat? limbs = some q) :
    evalDagStep d M i ih env = ⟨.real, @RealField.ofRat M.R M.realField q⟩ := by
  unfold evalDagStep evalDagStep?; rw [hr]; dsimp only [Bind.bind, Option.bind]
  rw [hop, NodeOp.ofUInt16?_toUInt16, har]; dsimp only [Bind.bind, Option.bind]
  rw [hl]; dsimp only [Bind.bind, Option.bind, evalLitOp?, NodeOp.casesLit]; rw [hq]; rfl
section OpQf
variable {op : NodeOp} {dv : DynVal M.R M.U M.D} (hop : NodeOp.ofUInt16? nr.op = some op)
  (hni : isIndexedPureOp op = false)
include hop hni
private theorem evalDagStep_in1 (har : nr.ar = .inline1) (hc0 : nr.a0.toNat < i)
    (hev : evalTheoryOp? (toTheoryModel M) op (d.nodeSort i) [ih nr.a0.toNat hc0 env] = some dv) :
    evalDagStep d M i ih env = dv := by
  unfold evalDagStep evalDagStep?; rw [hr]; dsimp only [Bind.bind, Option.bind]; rw [hop, har]
  dsimp only; rw [dite_eq_left hc0]
  exact congrArg (Option.getD · _) ((evalDagPureOp?_of_not_indexed d M hni _ _ _).trans hev)
private theorem evalDagStep_in2 (har : nr.ar = .inline2) (hc0 : nr.a0.toNat < i)
    (hc1 : nr.a1.toNat < i) (hev : evalTheoryOp? (toTheoryModel M) op (d.nodeSort i)
      [ih nr.a0.toNat hc0 env, ih nr.a1.toNat hc1 env] = some dv) :
    evalDagStep d M i ih env = dv := by
  unfold evalDagStep evalDagStep?; rw [hr]; dsimp only [Bind.bind, Option.bind]; rw [hop, har]
  dsimp only; rw [dite_eq_left hc0, dite_eq_left hc1]
  exact congrArg (Option.getD · _) ((evalDagPureOp?_of_not_indexed d M hni _ _ _).trans hev)
private theorem evalDagStep_pool {bcs : List { c : Nat // c < i }} (har : nr.ar = .pooled)
    (hnb : isBinderNodeOp op = false)
    (hbcs : extractBoundedPoolChildren? (d.poolForNode i) i nr.a0.toNat nr.a1.toNat = some bcs)
    (hev : evalTheoryOp? (toTheoryModel M) op (d.nodeSort i)
      (bcs.map fun c => ih c.1 c.2 env) = some dv) : evalDagStep d M i ih env = dv := by
  unfold evalDagStep evalDagStep?; rw [hr]; dsimp only [Bind.bind, Option.bind]
  rw [hop, har]; dsimp only [Bind.bind, Option.bind]; rw [hbcs]; dsimp only [Bind.bind, Option.bind]
  simp only [beq_false_of_ne (a := op) (b := .forallOp) (fun h => by rw [h] at hnb; cases hnb),
    beq_false_of_ne (a := op) (b := .existsOp) (fun h => by rw [h] at hnb; cases hnb),
    Bool.false_eq_true, ↓reduceIte]
  exact congrArg (Option.getD · _) (((evalDagPureOp?_of_not_indexed d M hni _ _ _).trans
    (congrArg _ (List.map_congr_left fun ⟨_, _⟩ _ => rfl))).trans hev)
end OpQf
end QfStepHelpers
public theorem pureDagEvalCtx_qfBasic (hdag : DagTablesWf p c allSorts allSyms allNodes)
    (M : Model (⟨p, c⟩ : DagView).sig) (env : VarEnv M.R M.U M.D) :
    PureDagEvalCtx ⟨p, c⟩ (toTheoryModel M) (fun i => (⟨p, c⟩ : DagView).evalDagNode M i env)
      (fun i => (⟨p, c⟩ : DagView).holdsNode M i env) := by
  let d : DagView := ⟨p, c⟩; rcases validateTables?_of_dagTablesWf hdag with ⟨hvt, hnsEq⟩
  have hszN := dagTablesWf_allNodes_size hdag
  refine {
    sortEq := fun i hi => ?_, holdsEq := fun _ _ => Iff.rfl,
    nodeValid := fun i hi nr hr _ _ _ _ => ?_, litEq := fun i _ nr limbs hr har hl =>
      ⟨fun hop => d.evalDagNode_intPos M hr hop har hl env,
       fun hop => d.evalDagNode_intNeg M hr hop har hl env,
       fun _ hop hq => (d.evalDagNode_eq M i env).trans
         (evalDagStep_realLit d M i _ env hr hop har hl hq),
       fun w hop hbw => d.evalDagNode_bvLit M hr hop har ((hnsEq i).symm.trans hbw) hl env⟩,
    in1Eq := fun i _ nr op _ hr har hop hni hc0 hev => (d.evalDagNode_eq M i env).trans
      (evalDagStep_in1 d M i _ env hr hop hni har hc0 (hnsEq i ▸ hev)),
    in2Eq := fun i _ nr op _ hr har hop _ hni hc0 hc1 hev => (d.evalDagNode_eq M i env).trans
      (evalDagStep_in2 d M i _ env hr hop hni har hc0 hc1 (hnsEq i ▸ hev)),
    poolEq := fun i _ nr op _ _ hr har hop _ hnb hni hbcs hev => (d.evalDagNode_eq M i env).trans
      (evalDagStep_pool d M i _ env hr hop hni har hnb hbcs (hnsEq i ▸ hev)) }
  · have hiA : i < allNodes.size := by rw [hszN]; exact hi
    rcases d.allNodes_node_spec hvt hi with ⟨_, _, _, hget, hsI, _, _⟩
    rw [dagEvalNode_sort hdag M i hiA env,
      Option.some.inj ((Array.getElem?_eq_getElem hiA).symm.trans hget), hsI, hnsEq]
  · rcases d.allNodes_node_local_spec hvt hi with
      ⟨_, info, locSorts, locSyms, pref, hr', _, _, _, hpsz, hppfx, _, hls, hvn⟩
    cases Option.some.inj (hr'.symm.trans hr)
    refine ⟨info, locSorts, locSyms, pref, hpsz, fun c0 hc0 => ?_,
      fun h => (hls h).trans (hnsEq i).symm, hvn⟩
    rcases d.allNodes_node_spec hvt (Nat.lt_trans (hpsz ▸ hc0) hi) with ⟨_, _, _, hgetC, hsC, _, _⟩
    rw [Option.some.inj ((hppfx.2 c0 hc0).symm.trans hgetC), hsC, hnsEq]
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
      ¬ d.holdsNode M ct VarEnv.empty) :=
  hJust.elim (fun ⟨t, hm, hl, hp⟩ => Or.inl ⟨t.toNat, hl, hp, hPrems t hm⟩) fun hOr =>
    let ⟨ct, hl, hm, hs, hI⟩ := dagOrHasDisjunct_holdsNode hdag M hOr VarEnv.empty
    Or.inr ⟨ct, hl, hm, hs, fun h => hNotConcl (hI h)⟩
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
  have hevSome k (hk : k < d.nNodes) := (evalNodeExt?_some_of_validate hvt hsb M hk env).2
  have stepOf i (hi : i < d.nNodes) := (hevSome i hi).symm.trans (evalNodeExt?_eq d M i env)
  have fin {i op cs vs dv} (hni : isIndexedPureOp op = false)
      (hs : some (⟨d.nodeSortExt i, d.evalValExt M i env⟩ : DynVal M.R M.U M.D) =
        evalDagPureOp? d M op (d.nodeSortExt i) cs vs)
      (hev : evalTheoryOp? (toTheoryModel M) op (d.nodeSortExt i) vs = some dv) :=
    Option.some.inj (hs.trans ((evalDagPureOp?_of_not_indexed d M hni _ _ _).trans hev))
  refine {
    sortEq := fun _ _ => rfl,
    holdsEq := fun _ hi => holdsNodeExt_iff_dynHolds hvt hsb M hi env,
    nodeValid := fun i hi nr hr hnoT hnoU hnoSR hnoSA => ?_,
    litEq := fun i hi nr limbs hr har hl =>
      let hlit := evalDagStepExt?_lit_eq d M i _ env hr har hl
      ⟨fun hop => Option.some.inj ((stepOf i hi).trans (hlit.1 (by rw [hop]; rfl))),
       fun hop => Option.some.inj ((stepOf i hi).trans (hlit.2.1 (by rw [hop]; rfl))),
       fun q hop hq => Option.some.inj ((stepOf i hi).trans (hlit.2.2.2.2 q (by rw [hop]; rfl) hq)),
       fun w hop hbw =>
         Option.some.inj ((stepOf i hi).trans (hlit.2.2.1 w (by rw [hop]; rfl) hbw))⟩,
    in1Eq := fun i hi nr op _ hr har hop hni hc0 hev => by
      have hs := (stepOf i hi).trans (evalDagStepExt?_inline1 d M i _ env hr hop har)
      rw [dite_eq_left hc0, hevSome _ (Nat.lt_trans hc0 hi)] at hs
      dsimp only [Bind.bind, Option.bind] at hs; exact fin hni hs hev,
    in2Eq := fun i hi nr op _ hr har hop hnoT hni hc0 hc1 hev => by
      have hs := (stepOf i hi).trans
        (evalDagStepExt?_inline2_pure d M i _ env hr hop har (beq_false_of_ne hnoT))
      rw [dite_eq_left hc0, dite_eq_left hc1, hevSome _ (Nat.lt_trans hc0 hi),
        hevSome _ (Nat.lt_trans hc1 hi)] at hs
      dsimp only [Bind.bind, Option.bind] at hs; exact fin hni hs hev,
    poolEq := fun i hi nr op bcs _ hr har hop hnoU hnb hni hbcs hev => by
      have hnotQ : (op == .forallOp || op == .existsOp) = false := by
        rw [beq_false_of_ne (a := op) (b := .forallOp) (fun h => by rw [h] at hnb; cases hnb),
          beq_false_of_ne (a := op) (b := .existsOp) (fun h => by rw [h] at hnb; cases hnb)]; rfl
      have hs := (stepOf i hi).trans
        (evalDagStepExt?_pooled_pure d M i _ env hr hop har (beq_false_of_ne hnoU) hnotQ hbcs)
      rw [evalBoundedList?_of_some (f := fun y _ => d.evalNodeExt? M y env)
        (g := fun y _ => ⟨d.nodeSortExt y, d.evalValExt M y env⟩)
        bcs fun x _ => hevSome x.1 (Nat.lt_trans x.2 hi)] at hs
      dsimp only [Bind.bind, Option.bind] at hs; exact fin hni hs hev }
  rcases allNodes_full_local_spec hvt hi with
    ⟨_, info, locSorts, locSyms, _, pref, hr', _, _, _, hpsz, hppfx, _, hls, hrec⟩
  cases Option.some.inj (hr'.symm.trans hr)
  rcases validateNodeRecMode?_full_meta hrec with ⟨_, _, _, _, _, _, hfb, _⟩
  refine ⟨info, locSorts, locSyms, pref, hpsz, fun c0 hc0 => ?_, hls, hfb hnoT hnoU hnoSR hnoSA⟩
  rcases allNodes_full_local_spec hvt (Nat.lt_trans (hpsz ▸ hc0) hi) with
    ⟨_, _, _, _, _, _, _, hgetC, hsC, _, _, _, _, _, _⟩
  rw [Option.some.inj ((hppfx.2 c0 hc0).symm.trans hgetC), hsC]
public theorem isIntHom_evalValExt (hvt : validateDagTablesMode? .fullDtQuant d =
    some (allSorts, allSyms, allNodes)) (hsb : d.StrictBinders) (M : Model d.sigExt)
    (env : VarEnv M.R M.U M.D := VarEnv.empty) : IsIntHom d (d.evalIntValExt M env) :=
  pureDag_isIntHom (pureDagEvalCtx_fullDtQuant hvt hsb M env)
public theorem isRealHom_evalValExt (hvt : validateDagTablesMode? .fullDtQuant d =
    some (allSorts, allSyms, allNodes)) (hsb : d.StrictBinders) (M : Model d.sigExt)
    (env : VarEnv M.R M.U M.D := VarEnv.empty) :
    letI : RealField M.R := M.realField
    IsRealHom d (d.evalIntValExt M env) (d.evalRealValExt M env) :=
  pureDag_isRealHom (pureDagEvalCtx_fullDtQuant hvt hsb M env)
public theorem isBvHom_evalValExt (hvt : validateDagTablesMode? .fullDtQuant d =
    some (allSorts, allSyms, allNodes)) (hsb : d.StrictBinders) (M : Model d.sigExt) (w : Nat)
    (env : VarEnv M.R M.U M.D := VarEnv.empty) : IsBvHom d w (d.evalBvValExt M w env) :=
  pureDag_isBvHom (pureDagEvalCtx_fullDtQuant hvt hsb M env) w
public theorem isAcBinHom_evalValExt (hvt : validateDagTablesMode? .fullDtQuant d =
    some (allSorts, allSyms, allNodes)) (hsb : d.StrictBinders) (M : Model d.sigExt)
    (env : VarEnv M.R M.U M.D := VarEnv.empty) :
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
public theorem dagOrHasDisjunct_holdsNodeExt (hvt : validateDagTablesMode? .fullDtQuant d =
    some (allSorts, allSyms, allNodes)) (hsb : d.StrictBinders) (M : Model d.sigExt)
    {P : Nat → Prop} {tid : Nat} (hOr : DagOrHasDisjunct d P tid)
    (env : VarEnv M.R M.U M.D := VarEnv.empty) :
    ∃ lit < d.nNodes, P lit ∧ (d.nodeSortExt tid = .bool → d.nodeSortExt lit = .bool) ∧
      (d.holdsNodeExt M lit env → d.holdsNodeExt M tid env) :=
  pureDag_orHasDisjunct (pureDagEvalCtx_fullDtQuant hvt hsb M env) hOr
public theorem dagClauseJustifies_holdsExt (hvt : validateDagTablesMode? .fullDtQuant d =
    some (allSorts, allSyms, allNodes)) (hsb : d.StrictBinders) (M : Model d.sigExt)
    {premTerms : List TermId} {concl : TermId} {matchPrem matchConcl : Nat → Prop}
    (hJust : DagClauseJustifies d premTerms concl matchPrem matchConcl)
    (hPrems : ∀ t ∈ premTerms, d.holdsTermExt M t) (hNotConcl : ¬ d.holdsTermExt M concl) :
    (∃ ft < d.nNodes, matchPrem ft ∧ d.holdsNodeExt M ft VarEnv.empty) ∨
    (∃ ct < d.nNodes, matchConcl ct ∧ (d.nodeSortExt concl.toNat = .bool →
      d.nodeSortExt ct = .bool) ∧ ¬ d.holdsNodeExt M ct VarEnv.empty) :=
  hJust.elim (fun ⟨t, hm, hl, hp⟩ => Or.inl ⟨t.toNat, hl, hp, hPrems t hm⟩) fun hOr =>
    let ⟨ct, hl, hm, hs, hI⟩ := dagOrHasDisjunct_holdsNodeExt hvt hsb M hOr VarEnv.empty
    Or.inr ⟨ct, hl, hm, hs, fun h => hNotConcl (hI h)⟩
public theorem allNodes_full_sort_spec (hvt : validateDagTablesMode? .fullDtQuant d =
    some (allSorts, allSyms, allNodes)) : allNodes.size = d.nNodes ∧
    ∀ nid (hn : nid < allNodes.size), allNodes[nid].sort = d.nodeSortExt nid := by
  rcases validateDagTablesMode?_full_decomp hvt with ⟨_, _, _, _, _, haNSz, _⟩
  refine ⟨haNSz, fun nid hn => ?_⟩
  rcases allNodes_full_local_spec hvt (Nat.lt_of_lt_of_eq hn haNSz) with
    ⟨_, _, _, _, _, _, _, hget, hsEq, _, _, _, _, _, _⟩
  rw [Option.some.inj ((Array.getElem?_eq_getElem hn).symm.trans hget), hsEq]
public theorem holdsTermExt_implies_of (hvt : validateDagTablesMode? .fullDtQuant d =
    some (allSorts, allSyms, allNodes)) (hsb : d.StrictBinders) (M : Model d.sigExt)
    {concl lhs rhs : TermId} (hConcl : concl.toNat < d.nNodes)
    (hImp : isImpliesNodeB d.prob d.cert concl lhs rhs = true)
    (hFn : d.holdsTermExt M lhs → d.holdsTermExt M rhs) : d.holdsTermExt M concl := by
  have hrecInfo : ∃ r : NodeRec, d.nodeRec? concl.toNat = some r ∧
      r.op = NodeOp.implies.toUInt16 ∧ r.ar = .inline2 ∧ r.a0 = lhs ∧ r.a1 = rhs := by
    unfold isImpliesNodeB at hImp; by_cases hp : concl.toNat < d.prob.nodes.size
    · simp only [hp, ↓reduceDIte, Bool.and_eq_true, beq_iff_eq] at hImp
      exact ⟨d.prob.nodes[concl.toNat], d.nodeRec?_prob hp, hImp.1.1.1,
        (arityCode_beq_iff _ _).mp hImp.1.1.2, hImp.1.2, hImp.2⟩
    · have hge := Nat.le_of_not_lt hp
      have hc : concl.toNat - d.prob.nodes.size < d.cert.nodesX.size :=
        Nat.sub_lt_left_of_lt_add hge (by unfold DagView.nNodes at hConcl; exact hConcl)
      simp only [hp, hc, ↓reduceDIte, Bool.and_eq_true, beq_iff_eq] at hImp
      exact ⟨d.cert.nodesX[concl.toNat - d.prob.nodes.size], d.nodeRec?_cert hge hConcl,
        hImp.1.1.1, (arityCode_beq_iff _ _).mp hImp.1.1.2, hImp.1.2, hImp.2⟩
  rcases hrecInfo with ⟨r, hr, hop, har, ha0, ha1⟩
  have hctx := pureDagEvalCtx_fullDtQuant hvt hsb M VarEnv.empty
  have hopS : NodeOp.ofUInt16? r.op = some .implies := by rw [hop]; rfl
  rcases pureDag_in2_spec hctx hConcl hr har hopS (by decide) with
    ⟨hc0, hc1, pref, hpsz, hprefS, hty⟩
  have h0P := hpsz.symm ▸ hc0; have h1P := hpsz.symm ▸ hc1
  rcases ty2_eq h0P h1P hty with ⟨hs0P, hs1P⟩
  have hevC := hctx.in2Eq concl.toNat hConcl r .implies
    ⟨.bool, d.holdsTermExt M lhs → d.holdsTermExt M rhs⟩ hr har hopS (by decide) rfl hc0 hc1
    (by rw [ha0, ha1, pureDag_ev_bool hctx (ha0 ▸ Nat.lt_trans hc0 hConcl)
              (ha0 ▸ (hprefS _ h0P).symm.trans hs0P),
            pureDag_ev_bool hctx (ha1 ▸ Nat.lt_trans hc1 hConcl)
              (ha1 ▸ (hprefS _ h1P).symm.trans hs1P)]
        exact evBinOp .bool .bool Ops.Core.smtImp _ _)
  exact (holdsNodeExt_iff_dynHolds hvt hsb M hConcl VarEnv.empty).mpr
    ((congrArg dynHolds hevC).symm ▸ hFn)
public theorem holdsTermExt_false_elim {M : Model d.sigExt} {tid : TermId}
    (hf : d.isFalseNodeB tid = true) : ¬ d.holdsTermExt M tid := by
  unfold DagView.isFalseNodeB at hf
  cases hr : d.nodeRec? tid.toNat with | none => rw [hr] at hf; cases hf | some r =>
    rw [hr] at hf; simp only [Bool.and_eq_true, beq_iff_eq, arityCode_beq_iff] at hf
    unfold DagView.holdsTermExt DagView.holdsNodeExt
    rw [evalNodeExt?_eq d M tid.toNat VarEnv.empty, evalDagStepExt?_inline0 d M _ _ _ hr
      (by rw [hf.1.1.1]; exact NodeOp.ofUInt16?_toUInt16 _) hf.1.1.2]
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
