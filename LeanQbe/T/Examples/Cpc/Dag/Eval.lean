/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cpc.Dag.View
public import LeanQbe.T.Examples.Cpc.Dag.Typing
import Init.Omega

/-!
# Total Combined `PROB ‖ CERT` DAG Evaluation Semantics (`Cpc.Dag.Eval`)

Well-founded denotational semantics over the combined `PROB ‖ CERT` `CPC1` DAG (`DagView`),
per Ruling 2 and Phase 0 PR 0.4 of `final_cpc_phased_plan_fable.md`:

1. `evalDagPureOp?` — evaluates all non-binder first-order operators (including indexed
   BitVec operators reading numeral-literal children across `PROB ‖ CERT`).
2. `evalDagStep?` / `evalDagStep` / `DagView.evalDagNode` — total well-founded evaluator
   over `PROB.NODE ‖ CERT.NODEX` (`child < i`), plus typed accessors `evalDagVal`,
   `evalDagTerm`, `evalDagTermVal`, `holdsNode`, `holdsTerm`, and `DagView.Holds`.
3. `DagView.evalDagNode?` — strict zero-fallback recursive evaluator returning `none` if
   node `i` or any transitive child fails typing/bounds.
4. Core `<= std3` semantic theorems:
   - one-step unfolding (`evalDagNode_eq`, `evalDagNode?_eq`),
   - zero-fallback agreement (`evalDagNode_of_evalDagNode?`),
   - environment agreement (`evalDagNode_env_agree`),
   - exact agreement with `Wire.Prob.evalNode` on every `PROB` node
     (`evalDagNode_eq_prob_restrict`, `evalDagNode_lift_eq_prob`, `holdsAsserts_iff_prob`,
     `holdsLemmas_iff_prob`, `unsat_iff_prob_unsat`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cpc.Dag

open LeanQbe.T.Examples.Cpc.SmtLib2
open LeanQbe.T.Examples.Cpc.Wire

@[expose] public section

/-! ## 1. Combined `PROB ‖ CERT` Operator & Node Evaluators -/

/-- Evaluate a non-binder operator `op` at declared sort `declSort` given static child ids
`children` (for indexed BitVec numeral children in `PROB ‖ CERT`) and evaluated child `DynVal`s. -/
noncomputable def evalDagPureOp? {sig : Sig} (d : DagView) (M : Model sig)
    (op : NodeOp) (declSort : SmtSort) (children : List Nat)
    (vals : List (DynVal M.R M.U M.D)) : Option (DynVal M.R M.U M.D) :=
  match op with
  | .bvextract =>
    match children, vals with
    | [cHi, cLo, _], [_, _, ⟨.bv _, x⟩] => do
      let hi ← d.natLitAt? cHi
      let lo ← d.natLitAt? cLo
      some ⟨.bv (hi - lo + 1), Ops.Bv.bvextract hi lo x⟩
    | _, _ => none
  | .bvZeroExtend =>
    match children, vals with
    | [cK, _], [_, ⟨.bv w, x⟩] => do
      let k ← d.natLitAt? cK
      some ⟨.bv (w + k), Ops.Bv.bvzeroExtend k x⟩
    | _, _ => none
  | .bvSignExtend =>
    match children, vals with
    | [cK, _], [_, ⟨.bv w, x⟩] => do
      let k ← d.natLitAt? cK
      some ⟨.bv (w + k), Ops.Bv.bvsignExtend k x⟩
    | _, _ => none
  | .bvRepeat =>
    match children, vals with
    | [cK, _], [_, ⟨.bv w, x⟩] => do
      let k ← d.natLitAt? cK
      some ⟨.bv (w * k), Ops.Bv.bvrepeat k x⟩
    | _, _ => none
  | .bvRotateLeft =>
    match children, vals with
    | [cK, _], [_, ⟨.bv w, x⟩] => do
      let k ← d.natLitAt? cK
      some ⟨.bv w, Ops.Bv.bvrotateLeft k x⟩
    | _, _ => none
  | .bvRotateRight =>
    match children, vals with
    | [cK, _], [_, ⟨.bv w, x⟩] => do
      let k ← d.natLitAt? cK
      some ⟨.bv w, Ops.Bv.bvrotateRight k x⟩
    | _, _ => none
  | .intToBv =>
    match children, vals with
    | [cW, _], [_, ⟨.int, n⟩] => do
      let w ← d.natLitAt? cW
      some ⟨.bv w, Ops.Bv.intToBv w n⟩
    | _, _ => none
  | _ => evalTheoryOp? (toTheoryModel M) op declSort vals

/-- Strict (no-fallback) single well-founded evaluation step for combined `PROB ‖ CERT` node `i`. -/
noncomputable def evalDagStep? (d : DagView) (M : Model d.sig) (i : Nat)
    (ih : (y : Nat) → y < i → VarEnv M.R M.U M.D → DynVal M.R M.U M.D)
    (env : VarEnv M.R M.U M.D) : Option (DynVal M.R M.U M.D) := do
  let r ← d.nodeRec? i
  let op ← NodeOp.ofUInt16? r.op
  let declSort := d.nodeSort i
  let localPool := d.poolForNode i
  let localLits := d.litsForNode i
  match r.ar with
  | .symRef =>
    if op != .symRef || r.a1 != 0 then none
    else if hSym : r.a0.toNat < d.nSyms then
      let sym ← d.symRec? r.a0.toNat
      if sym.arity != 0 then none
      else if sym.kind == .varSym then
        some ⟨declSort, (env r.a0.toNat declSort).getD (M.defaultVal declSort)⟩
      else if sym.kind == .funSym then
        have hFin : r.a0.toNat < d.sig.funs.length := by rw [d.sig_funs_length]; exact hSym
        let fIdx : Fin d.sig.funs.length := ⟨r.a0.toNat, hFin⟩
        let dom := (d.sig.funs.get fIdx).args
        let argsVal ← castDynArgs? dom []
        some ⟨(d.sig.funs.get fIdx).ret, M.symApply fIdx argsVal⟩
      else none
    else none
  | .symApp =>
    if op != .symApp || r.a1.toNat < 2 || r.a0.toNat + r.a1.toNat > localPool.size then none
    else if hOff : r.a0.toNat < localPool.size then
      let symId := localPool[r.a0.toNat].toNat
      if hSym : symId < d.nSyms then
        let argCnt := r.a1.toNat - 1
        let bArgs ← extractBoundedPoolChildren? localPool i (r.a0.toNat + 1) argCnt
        let vals := bArgs.map fun ⟨c, hc⟩ => ih c hc env
        have hFin : symId < d.sig.funs.length := by rw [d.sig_funs_length]; exact hSym
        let fIdx : Fin d.sig.funs.length := ⟨symId, hFin⟩
        let dom := (d.sig.funs.get fIdx).args
        let argsVal ← castDynArgs? dom vals
        some ⟨(d.sig.funs.get fIdx).ret, M.symApply fIdx argsVal⟩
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
    evalDagPureOp? d M op declSort [] []
  | .inline1 =>
    if hc0 : r.a0.toNat < i then
      let v0 := ih r.a0.toNat hc0 env
      evalDagPureOp? d M op declSort [r.a0.toNat] [v0]
    else none
  | .inline2 =>
    if hc0 : r.a0.toNat < i then
      if hc1 : r.a1.toNat < i then
        let v0 := ih r.a0.toNat hc0 env
        let v1 := ih r.a1.toNat hc1 env
        evalDagPureOp? d M op declSort [r.a0.toNat, r.a1.toNat] [v0, v1]
      else none
    else none
  | .pooled => do
    let bChildren ← extractBoundedPoolChildren? localPool i r.a0.toNat r.a1.toNat
    if op == .forallOp then do
      let (bVars, bBody) ← splitBoundedInitLast? bChildren
      let vars ← d.resolveBinderVars? (bVars.map Subtype.val)
      some ⟨.bool, evalForallVars vars (fun env' => dynHolds (ih bBody.1 bBody.2 env')) env⟩
    else if op == .existsOp then do
      let (bVars, bBody) ← splitBoundedInitLast? bChildren
      let vars ← d.resolveBinderVars? (bVars.map Subtype.val)
      some ⟨.bool, evalExistsVars vars (fun env' => dynHolds (ih bBody.1 bBody.2 env')) env⟩
    else
      let rawIds := bChildren.map Subtype.val
      let vals := bChildren.map fun ⟨c, hc⟩ => ih c hc env
      evalDagPureOp? d M op declSort rawIds vals

/-- Total single well-founded evaluation step for combined `PROB ‖ CERT` node `i`. -/
noncomputable def evalDagStep (d : DagView) (M : Model d.sig) (i : Nat)
    (ih : (y : Nat) → y < i → VarEnv M.R M.U M.D → DynVal M.R M.U M.D)
    (env : VarEnv M.R M.U M.D) : DynVal M.R M.U M.D :=
  let declSort := d.nodeSort i
  (evalDagStep? d M i ih env).getD ⟨declSort, M.defaultVal declSort⟩

/-- Total well-founded denotation of node `i` across `PROB.NODE ‖ CERT.NODEX` under `M` and
`env`. -/
noncomputable def DagView.evalDagNode (d : DagView) (M : Model d.sig) (i : Nat)
    (env : VarEnv M.R M.U M.D) : DynVal M.R M.U M.D :=
  WellFounded.fix Nat.lt_wfRel.wf (evalDagStep d M) i env

/-- Strict monadic map over bounded child indices `{ c : Nat // c < i }`. -/
def evalBoundedList? {R : Type} {U D : Nat → Type} {i : Nat}
    (f : (y : Nat) → y < i → Option (DynVal R U D)) :
    List { c : Nat // c < i } → Option (List (DynVal R U D))
  | [] => some []
  | ⟨c, hc⟩ :: rest => do
    let v ← f c hc
    let vs ← evalBoundedList? f rest
    some (v :: vs)

/-- Strict zero-fallback recursive evaluation step (propagates `none` from any child). -/
noncomputable def evalDagStepStrict? (d : DagView) (M : Model d.sig) (i : Nat)
    (ih : (y : Nat) → y < i → VarEnv M.R M.U M.D → Option (DynVal M.R M.U M.D))
    (env : VarEnv M.R M.U M.D) : Option (DynVal M.R M.U M.D) := do
  let r ← d.nodeRec? i
  let op ← NodeOp.ofUInt16? r.op
  let declSort := d.nodeSort i
  let localPool := d.poolForNode i
  let localLits := d.litsForNode i
  match r.ar with
  | .symRef =>
    if op != .symRef || r.a1 != 0 then none
    else if hSym : r.a0.toNat < d.nSyms then
      let sym ← d.symRec? r.a0.toNat
      if sym.arity != 0 then none
      else if sym.kind == .varSym then
        some ⟨declSort, (env r.a0.toNat declSort).getD (M.defaultVal declSort)⟩
      else if sym.kind == .funSym then
        have hFin : r.a0.toNat < d.sig.funs.length := by rw [d.sig_funs_length]; exact hSym
        let fIdx : Fin d.sig.funs.length := ⟨r.a0.toNat, hFin⟩
        let dom := (d.sig.funs.get fIdx).args
        let argsVal ← castDynArgs? dom []
        some ⟨(d.sig.funs.get fIdx).ret, M.symApply fIdx argsVal⟩
      else none
    else none
  | .symApp =>
    if op != .symApp || r.a1.toNat < 2 || r.a0.toNat + r.a1.toNat > localPool.size then none
    else if hOff : r.a0.toNat < localPool.size then
      let symId := localPool[r.a0.toNat].toNat
      if hSym : symId < d.nSyms then
        let argCnt := r.a1.toNat - 1
        let bArgs ← extractBoundedPoolChildren? localPool i (r.a0.toNat + 1) argCnt
        let vals ← evalBoundedList? (fun y hy => ih y hy env) bArgs
        have hFin : symId < d.sig.funs.length := by rw [d.sig_funs_length]; exact hSym
        let fIdx : Fin d.sig.funs.length := ⟨symId, hFin⟩
        let dom := (d.sig.funs.get fIdx).args
        let argsVal ← castDynArgs? dom vals
        some ⟨(d.sig.funs.get fIdx).ret, M.symApply fIdx argsVal⟩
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
    evalDagPureOp? d M op declSort [] []
  | .inline1 =>
    if hc0 : r.a0.toNat < i then do
      let v0 ← ih r.a0.toNat hc0 env
      evalDagPureOp? d M op declSort [r.a0.toNat] [v0]
    else none
  | .inline2 =>
    if hc0 : r.a0.toNat < i then
      if hc1 : r.a1.toNat < i then do
        let v0 ← ih r.a0.toNat hc0 env
        let v1 ← ih r.a1.toNat hc1 env
        evalDagPureOp? d M op declSort [r.a0.toNat, r.a1.toNat] [v0, v1]
      else none
    else none
  | .pooled => do
    let bChildren ← extractBoundedPoolChildren? localPool i r.a0.toNat r.a1.toNat
    if op == .forallOp then do
      let (bVars, bBody) ← splitBoundedInitLast? bChildren
      let vars ← d.resolveBinderVars? (bVars.map Subtype.val)
      if @ite Bool (∀ env', ∃ P : Prop, ih bBody.1 bBody.2 env' = some ⟨.bool, P⟩)
          (Classical.propDecidable _) true false then
        some ⟨.bool, evalForallVars vars
          (fun env' => match ih bBody.1 bBody.2 env' with | some dv => dynHolds dv | none => False)
          env⟩
      else none
    else if op == .existsOp then do
      let (bVars, bBody) ← splitBoundedInitLast? bChildren
      let vars ← d.resolveBinderVars? (bVars.map Subtype.val)
      if @ite Bool (∀ env', ∃ P : Prop, ih bBody.1 bBody.2 env' = some ⟨.bool, P⟩)
          (Classical.propDecidable _) true false then
        some ⟨.bool, evalExistsVars vars
          (fun env' => match ih bBody.1 bBody.2 env' with | some dv => dynHolds dv | none => False)
          env⟩
      else none
    else do
      let rawIds := bChildren.map Subtype.val
      let vals ← evalBoundedList? (fun y hy => ih y hy env) bChildren
      evalDagPureOp? d M op declSort rawIds vals

/-- Strict zero-fallback well-founded evaluator over `PROB ‖ CERT`: returns `some dv` iff node `i`
and every transitive dependency evaluates cleanly with zero fallbacks. -/
noncomputable def DagView.evalDagNode? (d : DagView) (M : Model d.sig) (i : Nat)
    (env : VarEnv M.R M.U M.D) : Option (DynVal M.R M.U M.D) :=
  WellFounded.fix Nat.lt_wfRel.wf (evalDagStepStrict? d M) i env

/-- Strict zero-fallback evaluation step extended for `WfMode.fullDtQuant` (accepting
`.ctorSym`/`.selSym` in `.symRef` and `NodeOp.dtTester` `.inline2 [ctorSymId, scrut]`). -/
noncomputable def evalDagStepDt? (d : DagView) (M : Model d.sig) (i : Nat)
    (ih : (y : Nat) → y < i → VarEnv M.R M.U M.D → Option (DynVal M.R M.U M.D))
    (env : VarEnv M.R M.U M.D) : Option (DynVal M.R M.U M.D) := do
  let r ← d.nodeRec? i
  let op ← NodeOp.ofUInt16? r.op
  let declSort := d.nodeSort i
  match r.ar with
  | .symRef =>
    if op != .symRef || r.a1 != 0 then none
    else if hSym : r.a0.toNat < d.nSyms then
      let sym ← d.symRec? r.a0.toNat
      if sym.arity != 0 then none
      else if sym.kind == .varSym then
        some ⟨declSort, (env r.a0.toNat declSort).getD (M.defaultVal declSort)⟩
      else
        have hFin : r.a0.toNat < d.sig.funs.length := by rw [d.sig_funs_length]; exact hSym
        let fIdx : Fin d.sig.funs.length := ⟨r.a0.toNat, hFin⟩
        let dom := (d.sig.funs.get fIdx).args
        let argsVal ← castDynArgs? dom []
        some ⟨(d.sig.funs.get fIdx).ret, M.symApply fIdx argsVal⟩
    else none
  | .inline2 =>
    if op == .dtTester then
      if hScrut : r.a1.toNat < i then do
        let vScrut ← ih r.a1.toNat hScrut env
        match vScrut with
        | ⟨.dt dtId, x⟩ => some ⟨.bool, isCtorVal M dtId r.a0.toNat x⟩
        | _ => none
      else none
    else
      evalDagStepStrict? d M i ih env
  | _ => evalDagStepStrict? d M i ih env

/-- Strict zero-fallback evaluator over `PROB ‖ CERT` extended for `WfMode.fullDtQuant`
(`.ctorSym`/`.selSym` `symRef` + canonical `.inline2 [ctorSymId, scrut]` `dtTester`). -/
noncomputable def DagView.evalDagNodeDt? (d : DagView) (M : Model d.sig) (i : Nat)
    (env : VarEnv M.R M.U M.D) : Option (DynVal M.R M.U M.D) :=
  WellFounded.fix Nat.lt_wfRel.wf (evalDagStepDt? d M) i env

/-! ## 2. Typed Value & Satisfaction Accessors -/

/-- Typed semantic value of DAG node `i` directly in `M.Val (d.nodeSort i)`. -/
noncomputable def DagView.evalDagVal (d : DagView) (M : Model d.sig) (i : Nat)
    (env : VarEnv M.R M.U M.D) : M.Val (d.nodeSort i) :=
  (castDynVal? (d.nodeSort i) (d.evalDagNode M i env)).getD (M.defaultVal (d.nodeSort i))

/-- Closed top-level denotation of `TermId` `tid` in `PROB ‖ CERT`. -/
noncomputable def DagView.evalDagTerm (d : DagView) (M : Model d.sig) (tid : TermId) :
    DynVal M.R M.U M.D :=
  d.evalDagNode M tid.toNat VarEnv.empty

/-- Closed top-level typed semantic value of `TermId` `tid` in `M.Val (d.nodeSort tid.toNat)`. -/
noncomputable def DagView.evalDagTermVal (d : DagView) (M : Model d.sig) (tid : TermId) :
    M.Val (d.nodeSort tid.toNat) :=
  d.evalDagVal M tid.toNat VarEnv.empty

/-- Truth proposition of DAG node `i` under `M` and `env` (`False` if non-Boolean). -/
def DagView.holdsNode (d : DagView) (M : Model d.sig) (i : Nat)
    (env : VarEnv M.R M.U M.D) : Prop :=
  dynHolds (d.evalDagNode M i env)

/-- Closed top-level truth proposition of `TermId` `tid` under `M`. -/
def DagView.holdsTerm (d : DagView) (M : Model d.sig) (tid : TermId) : Prop :=
  dynHolds (d.evalDagTerm M tid)

/-- Combined DAG satisfaction of an array of formula `TermId`s under `M`. -/
def DagView.Holds (d : DagView) (M : Model d.sig) (ids : Array TermId) : Prop :=
  ∀ tid ∈ ids.toList, tid.toNat < d.nNodes ∧ d.holdsTerm M tid

/-- Every `.symRef` node `< nodeLim` in `d` references a symbol index `< symLim`. -/
def DagNoVarGe (d : DagView) (nodeLim symLim : Nat) : Prop :=
  ∀ j < nodeLim, ∀ r : NodeRec, d.nodeRec? j = some r → r.ar = .symRef → r.a0.toNat < symLim

end

/-! ## 3. Unfolding, Zero-Fallback, Env-Agreement, and `Prob.evalNode` Agreement (`<= std3`) -/

public section

/-- One-step unfolding equation for `DagView.evalDagNode`. -/
theorem DagView.evalDagNode_eq (d : DagView) (M : Model d.sig) (i : Nat)
    (env : VarEnv M.R M.U M.D) :
    d.evalDagNode M i env =
      evalDagStep d M i (fun y _ env' => d.evalDagNode M y env') env := by
  unfold DagView.evalDagNode
  exact congrFun (WellFounded.fix_eq Nat.lt_wfRel.wf (evalDagStep d M) i) env

/-- One-step unfolding equation for strict `DagView.evalDagNode?`. -/
theorem DagView.evalDagNode?_eq (d : DagView) (M : Model d.sig) (i : Nat)
    (env : VarEnv M.R M.U M.D) :
    d.evalDagNode? M i env =
      evalDagStepStrict? d M i (fun y _ env' => d.evalDagNode? M y env') env := by
  unfold DagView.evalDagNode?
  exact congrFun (WellFounded.fix_eq Nat.lt_wfRel.wf (evalDagStepStrict? d M) i) env

/-- Whenever a node's dynamic sort tag matches `d.nodeSort i`, `evalDagNode` equals
`⟨d.nodeSort i, d.evalDagVal M i env⟩`. -/
theorem DagView.evalDagNode_eq_sigma_evalDagVal (d : DagView) (M : Model d.sig)
    (i : Nat) (env : VarEnv M.R M.U M.D)
    (hsort : (d.evalDagNode M i env).1 = d.nodeSort i) :
    d.evalDagNode M i env = ⟨d.nodeSort i, d.evalDagVal M i env⟩ := by
  unfold evalDagVal
  cases h : d.evalDagNode M i env with
  | mk σ v =>
    rw [h] at hsort
    dsimp only at hsort
    subst hsort
    simp [castDynVal?]

theorem evalBoundedList?_eq_map {R : Type} {U D : Nat → Type} {i : Nat}
    {f : (y : Nat) → y < i → Option (DynVal R U D)}
    {g : (y : Nat) → y < i → DynVal R U D}
    (hfg : ∀ y (hy : y < i) dv, f y hy = some dv → g y hy = dv) :
    ∀ (cs : List { c : Nat // c < i }) (vals : List (DynVal R U D)),
      evalBoundedList? f cs = some vals →
      vals = cs.map fun ⟨c, hc⟩ => g c hc
  | [], vals, h => by
    simp only [evalBoundedList?, Option.some.injEq] at h
    subst h; rfl
  | ⟨c, hc⟩ :: rest, vals, h => by
    simp only [evalBoundedList?, bind, Option.bind] at h
    cases hf : f c hc with
    | none => simp [hf] at h
    | some v =>
      simp only [hf] at h
      cases hr : evalBoundedList? f rest with
      | none => simp [hr] at h
      | some vs =>
        simp only [hr, Option.some.injEq] at h
        subst h
        simp only [List.map_cons, hfg c hc v hf, evalBoundedList?_eq_map hfg rest vs hr]

/-- Strict zero-fallback evaluation agrees identically with total `DagView.evalDagNode`. -/
theorem DagView.evalDagNode_of_evalDagNode? (d : DagView) (M : Model d.sig) :
    ∀ {i : Nat} {env : VarEnv M.R M.U M.D} {dv : DynVal M.R M.U M.D},
      d.evalDagNode? M i env = some dv →
      d.evalDagNode M i env = dv := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro env dv hstrict
    rw [d.evalDagNode?_eq M i env] at hstrict
    rw [d.evalDagNode_eq M i env]
    unfold evalDagStep
    have hstep : evalDagStep? d M i (fun y _ env' => d.evalDagNode M y env') env = some dv := by
      unfold evalDagStepStrict? at hstrict
      unfold evalDagStep?
      cases hr : d.nodeRec? i with
      | none => simp [hr] at hstrict
      | some r =>
        simp only [hr, bind, Option.bind] at hstrict ⊢
        cases hop : NodeOp.ofUInt16? r.op with
        | none => simp [hop] at hstrict
        | some op =>
          simp only [hop] at hstrict ⊢
          cases har : r.ar with
          | symRef | literal | inline0 =>
            simpa [har] using hstrict
          | symApp =>
            simp only [har] at hstrict ⊢
            by_cases hbad : op != .symApp || r.a1.toNat < 2 ||
                r.a0.toNat + r.a1.toNat > (d.poolForNode i).size
            · simp [hbad] at hstrict
            · simp only [hbad, Bool.false_eq_true, ↓reduceIte] at hstrict ⊢
              by_cases hOff : r.a0.toNat < (d.poolForNode i).size
              · simp only [hOff, ↓reduceDIte] at hstrict ⊢
                by_cases hSym : (d.poolForNode i)[r.a0.toNat].toNat < d.nSyms
                · simp only [hSym, ↓reduceDIte] at hstrict ⊢
                  cases hb : extractBoundedPoolChildren? (d.poolForNode i) i
                      (r.a0.toNat + 1) (r.a1.toNat - 1) with
                  | none => simp [hb] at hstrict
                  | some bArgs =>
                    simp only [hb] at hstrict ⊢
                    cases hbl : evalBoundedList? (fun y _ => d.evalDagNode? M y env) bArgs with
                    | none => simp [hbl] at hstrict
                    | some vals =>
                      simp only [hbl] at hstrict
                      have hvals : vals = bArgs.map (fun ⟨c, _⟩ => d.evalDagNode M c env) :=
                        evalBoundedList?_eq_map (fun y hy _ hyEq => ih y hy hyEq) bArgs vals hbl
                      rw [← hvals]
                      exact hstrict
                · simp [hSym] at hstrict
              · simp [hOff] at hstrict
          | inline1 =>
            simp only [har] at hstrict ⊢
            by_cases hc0 : r.a0.toNat < i
            · simp only [hc0, ↓reduceDIte] at hstrict ⊢
              cases hv0 : d.evalDagNode? M r.a0.toNat env with
              | none => simp [hv0] at hstrict
              | some v0 =>
                simp only [hv0] at hstrict
                rw [ih r.a0.toNat hc0 hv0]
                exact hstrict
            · simp [hc0] at hstrict
          | inline2 =>
            simp only [har] at hstrict ⊢
            by_cases hc0 : r.a0.toNat < i
            · simp only [hc0, ↓reduceDIte] at hstrict ⊢
              by_cases hc1 : r.a1.toNat < i
              · simp only [hc1, ↓reduceDIte] at hstrict ⊢
                cases hv0 : d.evalDagNode? M r.a0.toNat env with
                | none => simp [hv0] at hstrict
                | some v0 =>
                  simp only [hv0] at hstrict
                  cases hv1 : d.evalDagNode? M r.a1.toNat env with
                  | none => simp [hv1] at hstrict
                  | some v1 =>
                    simp only [hv1] at hstrict
                    rw [ih r.a0.toNat hc0 hv0, ih r.a1.toNat hc1 hv1]
                    exact hstrict
              · simp [hc1] at hstrict
            · simp [hc0] at hstrict
          | pooled =>
            simp only [har] at hstrict ⊢
            cases hb : extractBoundedPoolChildren? (d.poolForNode i) i r.a0.toNat r.a1.toNat with
            | none => simp [hb] at hstrict
            | some bChildren =>
              simp only [hb] at hstrict ⊢
              by_cases hfa : op == .forallOp
              · simp only [hfa, ↓reduceIte] at hstrict ⊢
                cases hsp : splitBoundedInitLast? bChildren with
                | none => rw [hsp] at hstrict; simp at hstrict
                | some sp =>
                  rcases sp with ⟨bVars, bBody⟩
                  rw [hsp] at hstrict
                  dsimp only at hstrict ⊢
                  cases hrv : d.resolveBinderVars? (bVars.map Subtype.val) with
                  | none => rw [hrv] at hstrict; simp at hstrict
                  | some vars =>
                    rw [hrv] at hstrict
                    dsimp only at hstrict ⊢
                    by_cases hall :
                        ∀ env', ∃ P : Prop, d.evalDagNode? M bBody.1 env' = some ⟨.bool, P⟩
                    · have hite : (@ite Bool
                          (∀ env', ∃ P : Prop, d.evalDagNode? M bBody.1 env' = some ⟨.bool, P⟩)
                          (Classical.propDecidable _) true false) = true := by simp [hall]
                      rw [hite] at hstrict
                      simp only [↓reduceIte, Option.some.injEq] at hstrict
                      rw [← hstrict]
                      congr 1; congr 1
                      have hbody : ∀ env',
                          (match d.evalDagNode? M bBody.1 env' with
                           | some dv => dynHolds dv | none => False) =
                          dynHolds (d.evalDagNode M bBody.1 env') := by
                        intro env'
                        rcases hall env' with ⟨P, hP⟩
                        rw [hP, ih bBody.1 bBody.2 hP]
                      have hfun : (fun env' => match d.evalDagNode? M bBody.1 env' with
                          | some dv => dynHolds dv | none => False) =
                          (fun env' => dynHolds (d.evalDagNode M bBody.1 env')) := funext hbody
                      rw [hfun]
                    · have hite : (@ite Bool
                          (∀ env', ∃ P : Prop, d.evalDagNode? M bBody.1 env' = some ⟨.bool, P⟩)
                          (Classical.propDecidable _) true false) = false := by simp [hall]
                      rw [hite] at hstrict; simp at hstrict
              · simp only [hfa, Bool.false_eq_true, ↓reduceIte] at hstrict ⊢
                by_cases hex : op == .existsOp
                · simp only [hex, ↓reduceIte] at hstrict ⊢
                  cases hsp : splitBoundedInitLast? bChildren with
                  | none => rw [hsp] at hstrict; simp at hstrict
                  | some sp =>
                    rcases sp with ⟨bVars, bBody⟩
                    rw [hsp] at hstrict
                    dsimp only at hstrict ⊢
                    cases hrv : d.resolveBinderVars? (bVars.map Subtype.val) with
                    | none => rw [hrv] at hstrict; simp at hstrict
                    | some vars =>
                      rw [hrv] at hstrict
                      dsimp only at hstrict ⊢
                      by_cases hall :
                          ∀ env', ∃ P : Prop, d.evalDagNode? M bBody.1 env' = some ⟨.bool, P⟩
                      · have hite : (@ite Bool
                            (∀ env', ∃ P : Prop, d.evalDagNode? M bBody.1 env' = some ⟨.bool, P⟩)
                            (Classical.propDecidable _) true false) = true := by simp [hall]
                        rw [hite] at hstrict
                        simp only [↓reduceIte, Option.some.injEq] at hstrict
                        rw [← hstrict]
                        congr 1; congr 1
                        have hbody : ∀ env',
                            (match d.evalDagNode? M bBody.1 env' with
                             | some dv => dynHolds dv | none => False) =
                            dynHolds (d.evalDagNode M bBody.1 env') := by
                          intro env'
                          rcases hall env' with ⟨P, hP⟩
                          rw [hP, ih bBody.1 bBody.2 hP]
                        have hfun : (fun env' => match d.evalDagNode? M bBody.1 env' with
                            | some dv => dynHolds dv | none => False) =
                            (fun env' => dynHolds (d.evalDagNode M bBody.1 env')) := funext hbody
                        rw [hfun]
                      · have hite : (@ite Bool
                            (∀ env', ∃ P : Prop, d.evalDagNode? M bBody.1 env' = some ⟨.bool, P⟩)
                            (Classical.propDecidable _) true false) = false := by simp [hall]
                        rw [hite] at hstrict; simp at hstrict
                · simp only [hex, Bool.false_eq_true, ↓reduceIte] at hstrict ⊢
                  cases hbl : evalBoundedList? (fun y _ => d.evalDagNode? M y env) bChildren with
                  | none => simp [hbl] at hstrict
                  | some vals =>
                    simp only [hbl] at hstrict
                    have hvals : vals = bChildren.map (fun ⟨c, _⟩ => d.evalDagNode M c env) :=
                      evalBoundedList?_eq_map (fun y hy _ hyEq => ih y hy hyEq) bChildren vals hbl
                    rw [← hvals]
                    exact hstrict
    rw [hstep]; rfl

/-- Nodes `< nodeLim` referencing only symbols `< symLim` evaluate identically under any two
`VarEnv`s agreeing below `symLim` across `PROB ‖ CERT`. -/
theorem DagView.evalDagNode_env_agree {d : DagView} {M : Model d.sig} {nodeLim symLim : Nat}
    (hno : DagNoVarGe d nodeLim symLim) :
    ∀ {i : Nat}, i < nodeLim → ∀ {env₁ env₂ : VarEnv M.R M.U M.D},
      EnvAgreeBelow symLim env₁ env₂ →
      d.evalDagNode M i env₁ = d.evalDagNode M i env₂ := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro hiLim env₁ env₂ hag
    rw [d.evalDagNode_eq M i env₁, d.evalDagNode_eq M i env₂]
    unfold evalDagStep
    congr 1
    unfold evalDagStep?
    cases hr : d.nodeRec? i with
    | none => rfl
    | some r =>
      simp only [bind, Option.bind]
      cases hop : NodeOp.ofUInt16? r.op with
      | none => rfl
      | some op =>
        dsimp only
        cases har : r.ar with
        | symRef =>
          by_cases h1 : op != .symRef || r.a1 != 0
          · simp [h1]
          · simp only [h1, Bool.false_eq_true, ↓reduceIte]
            by_cases hSym : r.a0.toNat < d.nSyms
            · simp only [hSym, ↓reduceDIte]
              cases hsr : d.symRec? r.a0.toNat with
              | none => rfl
              | some sym =>
                dsimp only
                by_cases har0 : sym.arity != 0
                · simp [har0]
                · simp only [har0, Bool.false_eq_true, ↓reduceIte]
                  by_cases hvk : sym.kind == .varSym
                  · have ha0Lt : r.a0.toNat < symLim := hno i hiLim r hr har
                    simp [hvk, hag r.a0.toNat ha0Lt]
                  · simp [hvk]
            · simp [hSym]
        | symApp =>
          by_cases h1 : op != .symApp || r.a1.toNat < 2 ||
              r.a0.toNat + r.a1.toNat > (d.poolForNode i).size
          · simp [h1]
          · simp only [h1, Bool.false_eq_true, ↓reduceIte]
            by_cases hOff : r.a0.toNat < (d.poolForNode i).size
            · simp only [hOff, ↓reduceDIte]
              by_cases hSym : (d.poolForNode i)[r.a0.toNat].toNat < d.nSyms
              · simp only [hSym, ↓reduceDIte]
                cases hb : extractBoundedPoolChildren? (d.poolForNode i) i (r.a0.toNat + 1)
                    (r.a1.toNat - 1) with
                | none => rfl
                | some bArgs =>
                  have hmap : (bArgs.map fun ⟨c, hc⟩ => d.evalDagNode M c env₁) =
                      (bArgs.map fun ⟨c, hc⟩ => d.evalDagNode M c env₂) := by
                    apply List.map_congr_left
                    rintro ⟨c, hc⟩ _
                    exact ih c hc (Nat.lt_trans hc hiLim) hag
                  dsimp only; rw [hmap]
              · simp [hSym]
            · simp [hOff]
        | literal | inline0 => rfl
        | inline1 =>
          by_cases hc0 : r.a0.toNat < i
          · simp only [hc0, ↓reduceDIte]
            rw [ih r.a0.toNat hc0 (Nat.lt_trans hc0 hiLim) hag]
          · simp [hc0]
        | inline2 =>
          by_cases hc0 : r.a0.toNat < i
          · by_cases hc1 : r.a1.toNat < i
            · simp only [hc0, hc1, ↓reduceDIte]
              rw [ih r.a0.toNat hc0 (Nat.lt_trans hc0 hiLim) hag,
                  ih r.a1.toNat hc1 (Nat.lt_trans hc1 hiLim) hag]
            · simp [hc0, hc1]
          · simp [hc0]
        | pooled =>
          cases hb : extractBoundedPoolChildren? (d.poolForNode i) i r.a0.toNat r.a1.toNat with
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
                cases hrv : d.resolveBinderVars? (bVars.map Subtype.val) with
                | none => rfl
                | some vars =>
                  dsimp only
                  have hbodyEq : evalForallVars vars
                      (fun env' => dynHolds (d.evalDagNode M bBody.1 env')) env₁ =
                      evalForallVars vars
                        (fun env' => dynHolds (d.evalDagNode M bBody.1 env')) env₂ := by
                    apply evalForallVars_congr vars hag
                    intro e₁ e₂ he
                    rw [ih bBody.1 bBody.2 (Nat.lt_trans bBody.2 hiLim) he]
                  rw [hbodyEq]
            · simp only [hfa, Bool.false_eq_true, ↓reduceIte]
              by_cases hex : op == .existsOp
              · simp only [hex, ↓reduceIte]
                cases hsp : splitBoundedInitLast? bChildren with
                | none => rfl
                | some sp =>
                  rcases sp with ⟨bVars, bBody⟩
                  dsimp only
                  cases hrv : d.resolveBinderVars? (bVars.map Subtype.val) with
                  | none => rfl
                  | some vars =>
                    dsimp only
                    have hbodyEq : evalExistsVars vars
                        (fun env' => dynHolds (d.evalDagNode M bBody.1 env')) env₁ =
                        evalExistsVars vars
                          (fun env' => dynHolds (d.evalDagNode M bBody.1 env')) env₂ := by
                      apply evalExistsVars_congr vars hag
                      intro e₁ e₂ he
                      rw [ih bBody.1 bBody.2 (Nat.lt_trans bBody.2 hiLim) he]
                    rw [hbodyEq]
              · simp only [hex, Bool.false_eq_true, ↓reduceIte]
                have hmap : (bChildren.map fun ⟨c, hc⟩ => d.evalDagNode M c env₁) =
                    (bChildren.map fun ⟨c, hc⟩ => d.evalDagNode M c env₂) := by
                  apply List.map_congr_left
                  rintro ⟨c, hc⟩ _
                  exact ih c hc (Nat.lt_trans hc hiLim) hag
                rw [hmap]

/-! ### Exact Agreement Between `DagView.evalDagNode` and `Wire.Prob.evalNode` on `PROB` Nodes -/

theorem symAppOpt_eq_of_funSig_eq {R : Type} {U D : Nat → Type}
    {f₁ f₂ : FunSig} (hf : f₁ = f₂)
    (fn₁ : FunVal R U D f₁.args f₁.ret) (fn₂ : FunVal R U D f₂.args f₂.ret)
    (hfn : hf ▸ fn₁ = fn₂)
    (vals : List (DynVal R U D)) :
    (castDynArgs? f₁.args vals >>= fun a =>
      some (⟨f₁.ret, FunVal.apply fn₁ a⟩ : DynVal R U D)) =
    (castDynArgs? f₂.args vals >>= fun a =>
      some (⟨f₂.ret, FunVal.apply fn₂ a⟩ : DynVal R U D)) := by
  subst hf; subst hfn; rfl

private theorem symAppOpt_eq_of_idx_eq {d : DagView} (M : Model d.sig)
    {k₁ k₂ : Nat} (hk : k₁ = k₂)
    (h1 : k₁ < d.sig.funs.length) (h2 : k₂ < d.prob.sig.funs.length)
    {vals₁ vals₂ : List (DynVal M.R M.U M.D)} (hv : vals₁ = vals₂) :
    (castDynArgs? (d.sig.funs.get ⟨k₁, h1⟩).args vals₁ >>= fun argsVal =>
      some (⟨(d.sig.funs.get ⟨k₁, h1⟩).ret, M.symApply ⟨k₁, h1⟩ argsVal⟩ :
        DynVal M.R M.U M.D)) =
    (castDynArgs? (d.prob.sig.funs.get ⟨k₂, h2⟩).args vals₂ >>= fun argsVal =>
      some (⟨(d.prob.sig.funs.get ⟨k₂, h2⟩).ret,
        (d.restrictModel M).symApply ⟨k₂, h2⟩ argsVal⟩ : DynVal M.R M.U M.D)) := by
  subst hk; subst hv
  exact symAppOpt_eq_of_funSig_eq (funs_get_eq_of_take d.sig_funs_take h2)
    (M.sym ⟨k₁, h1⟩) ((d.restrictModel M).sym ⟨k₁, h2⟩) rfl vals₁

theorem evalDagPureOp?_eq_evalPureOp? {d : DagView} (M : Model d.sig)
    (op : NodeOp) (declSort : SmtSort) (children : List Nat)
    (vals : List (DynVal M.R M.U M.D))
    (hnat : ∀ c ∈ children, d.natLitAt? c = d.prob.natLitAt? c) :
    evalDagPureOp? d M op declSort children vals =
      evalPureOp? d.prob (d.restrictModel M) op declSort children vals := by
  cases op with
  | bvextract =>
    unfold evalDagPureOp? evalPureOp?
    cases children with
    | nil => rfl
    | cons cHi cs1 =>
      cases cs1 with
      | nil => rfl
      | cons cLo cs2 =>
        cases cs2 with
        | nil => rfl
        | cons cX cs3 =>
          cases cs3 with
          | cons _ _ => rfl
          | nil =>
            cases vals with
            | nil => rfl
            | cons v0 vs1 =>
              cases vs1 with
              | nil => rfl
              | cons v1 vs2 =>
                cases vs2 with
                | nil => rfl
                | cons v2 vs3 =>
                  cases vs3 with
                  | cons _ _ => cases v2 with | mk σ _ => cases σ <;> rfl
                  | nil =>
                    cases v2 with
                    | mk σ x =>
                      cases σ with
                      | bv w =>
                        dsimp only
                        rw [hnat cHi (by simp), hnat cLo (by simp)]
                      | _ => rfl
  | bvZeroExtend | bvSignExtend | bvRepeat | bvRotateLeft | bvRotateRight =>
    unfold evalDagPureOp? evalPureOp?
    cases children with
    | nil => rfl
    | cons cK cs1 =>
      cases cs1 with
      | nil => rfl
      | cons cX cs2 =>
        cases cs2 with
        | cons _ _ => rfl
        | nil =>
          cases vals with
          | nil => rfl
          | cons v0 vs1 =>
            cases vs1 with
            | nil => rfl
            | cons v1 vs2 =>
              cases vs2 with
              | cons _ _ => cases v1 with | mk σ _ => cases σ <;> rfl
              | nil =>
                cases v1 with
                | mk σ x =>
                  cases σ with
                  | bv w =>
                    dsimp only
                    rw [hnat cK (by simp)]
                  | _ => rfl
  | intToBv =>
    unfold evalDagPureOp? evalPureOp?
    cases children with
    | nil => rfl
    | cons cW cs1 =>
      cases cs1 with
      | nil => rfl
      | cons cN cs2 =>
        cases cs2 with
        | cons _ _ => rfl
        | nil =>
          cases vals with
          | nil => rfl
          | cons v0 vs1 =>
            cases vs1 with
            | nil => rfl
            | cons v1 vs2 =>
              cases vs2 with
              | cons _ _ => cases v1 with | mk σ _ => cases σ <;> rfl
              | nil =>
                cases v1 with
                | mk σ n =>
                  cases σ with
                  | int =>
                    dsimp only
                    rw [hnat cW (by simp)]
                  | _ => rfl
  | _ => rfl

private theorem splitBoundedInitLast?_mem_vars {bound : Nat} :
    ∀ {xs vs : List { c : Nat // c < bound }} {b : { c : Nat // c < bound }},
      splitBoundedInitLast? xs = some (vs, b) →
      ∀ v ∈ vs, v.1 < bound
  | _, _, _, _, v, _ => v.2

/-- On every `PROB` node `i < d.prob.nodes.size`, `d.evalDagNode M i env` agrees identically
with `d.prob.evalNode (d.restrictModel M) i env` (requiring only `d.prob.Wf`). -/
theorem DagView.evalDagNode_eq_prob_restrict {d : DagView} (hpwf : d.prob.Wf)
    (M : Model d.sig) :
    ∀ {i : Nat}, i < d.prob.nodes.size → ∀ (env : VarEnv M.R M.U M.D),
      d.evalDagNode M i env = d.prob.evalNode (d.restrictModel M) i env := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro hi env
    rw [d.evalDagNode_eq M i env, Prob.evalNode_eq d.prob (d.restrictModel M) i env]
    rcases d.prob_closure_of_probWf hpwf hi with
      ⟨_, hsrP, hsaP, hsortEq, _, _⟩
    unfold evalDagStep evalNodeStep
    dsimp only
    have hdefEq : (⟨d.nodeSort i, M.defaultVal (d.nodeSort i)⟩ : DynVal M.R M.U M.D) =
        ⟨d.prob.nodeSort i, (d.restrictModel M).defaultVal (d.prob.nodeSort i)⟩ := by
      rw [hsortEq]; rfl
    rw [hdefEq]
    congr 1
    unfold evalDagStep?
    simp only [d.nodeRec?_prob hi, Array.getElem?_eq_getElem hi,
        d.poolForNode_prob hi, d.litsForNode_prob hi, hsortEq, bind, Option.bind]
    cases hop : NodeOp.ofUInt16? d.prob.nodes[i].op with
    | none => rfl
    | some op =>
      dsimp only
      cases har : d.prob.nodes[i].ar with
      | symRef =>
        by_cases hbad : op != .symRef || d.prob.nodes[i].a1 != 0
        · simp [hbad]
        · simp only [hbad, Bool.false_eq_true, ↓reduceIte]
          have hsymP : d.prob.nodes[i].a0.toNat < d.prob.syms.size := hsrP har
          have hsymD : d.prob.nodes[i].a0.toNat < d.nSyms := by unfold nSyms; omega
          simp only [hsymP, hsymD, ↓reduceDIte, d.symRec?_prob hsymP]
          by_cases har0 : d.prob.syms[d.prob.nodes[i].a0.toNat].arity != 0
          · simp [har0]
          · simp only [har0, Bool.false_eq_true, ↓reduceIte]
            by_cases hvk : d.prob.syms[d.prob.nodes[i].a0.toNat].kind == .varSym
            · simp only [hvk, ↓reduceIte]
              generalize d.nodeSort i = s at hsortEq ⊢
              subst hsortEq
              rfl
            · simp only [hvk, Bool.false_eq_true, ↓reduceIte]
              by_cases hfk : d.prob.syms[d.prob.nodes[i].a0.toNat].kind == .funSym
              · simp only [hfk, ↓reduceIte]
                have hFinP : d.prob.nodes[i].a0.toNat < d.prob.sig.funs.length := by
                  simp [Prob.sig, hsymP]
                exact symAppOpt_eq_of_funSig_eq
                  (funs_get_eq_of_take d.sig_funs_take hFinP)
                  (M.sym ⟨d.prob.nodes[i].a0.toNat, by rw [d.sig_funs_length]; exact hsymD⟩)
                  ((d.restrictModel M).sym ⟨d.prob.nodes[i].a0.toNat, hFinP⟩)
                  rfl []
              · simp [hfk]
      | symApp =>
        by_cases hbad : op != .symApp || d.prob.nodes[i].a1.toNat < 2 ||
            d.prob.nodes[i].a0.toNat + d.prob.nodes[i].a1.toNat > d.prob.pool.size
        · simp [hbad]
        · simp only [hbad, Bool.false_eq_true, ↓reduceIte]
          rcases hsaP har with ⟨hOff, hSymOfOff⟩
          have hsymP : d.prob.pool[d.prob.nodes[i].a0.toNat].toNat < d.prob.syms.size :=
            hSymOfOff hOff
          have hsymD : d.prob.pool[d.prob.nodes[i].a0.toNat].toNat < d.nSyms := by
            unfold nSyms; omega
          simp only [hOff, hsymP, hsymD, ↓reduceDIte]
          cases hb : extractBoundedPoolChildren? d.prob.pool i
              (d.prob.nodes[i].a0.toNat + 1) (d.prob.nodes[i].a1.toNat - 1) with
          | none => rfl
          | some bArgs =>
            dsimp only
            have hmap : (bArgs.map fun ⟨c, _⟩ => d.evalDagNode M c env) =
                (bArgs.map fun ⟨c, _⟩ => d.prob.evalNode (d.restrictModel M) c env) := by
              apply List.map_congr_left
              rintro ⟨c, hc⟩ _
              exact ih c hc (Nat.lt_trans hc hi) env
            rw [hmap]
            have hFinP : d.prob.pool[d.prob.nodes[i].a0.toNat].toNat < d.prob.sig.funs.length := by
              simp [Prob.sig, hsymP]
            have hidxEq : ((d.poolForNode i)[d.prob.nodes[i].a0.toNat]'(by
                rw [d.poolForNode_prob hi]; exact hOff)).toNat =
                d.prob.pool[d.prob.nodes[i].a0.toNat].toNat := by
              simp [d.poolForNode_prob hi]
            have hmap2 : (bArgs.map fun ⟨c, _⟩ => d.prob.evalNode (d.restrictModel M) c env) =
                (bArgs.map fun x => d.prob.evalNode (d.restrictModel M) x.1 env) := by
              apply List.map_congr_left; rintro ⟨c, hc⟩ _; rfl
            have hFinD : ((d.poolForNode i)[d.prob.nodes[i].a0.toNat]'(by
                rw [d.poolForNode_prob hi]; exact hOff)).toNat < d.sig.funs.length := by
              rw [hidxEq, d.sig_funs_length]; exact hsymD
            exact symAppOpt_eq_of_idx_eq M hidxEq hFinD hFinP hmap2
      | literal => rfl
      | inline0 =>
        exact evalDagPureOp?_eq_evalPureOp? M op (d.prob.nodeSort i) [] []
          (fun _ hc => by simp at hc)
      | inline1 =>
        by_cases hc0 : d.prob.nodes[i].a0.toNat < i
        · simp only [hc0, ↓reduceDIte]
          have hc0P : d.prob.nodes[i].a0.toNat < d.prob.nodes.size := Nat.lt_trans hc0 hi
          rw [ih _ hc0 hc0P env]
          apply evalDagPureOp?_eq_evalPureOp?
          intro c hc
          simp only [List.mem_singleton] at hc
          subst hc
          exact (d.prob_closure_of_probWf hpwf hc0P).2.2.2.2.1
        · simp [hc0]
      | inline2 =>
        by_cases hc0 : d.prob.nodes[i].a0.toNat < i
        · by_cases hc1 : d.prob.nodes[i].a1.toNat < i
          · simp only [hc0, hc1, ↓reduceDIte]
            have hc0P : d.prob.nodes[i].a0.toNat < d.prob.nodes.size := Nat.lt_trans hc0 hi
            have hc1P : d.prob.nodes[i].a1.toNat < d.prob.nodes.size := Nat.lt_trans hc1 hi
            rw [ih _ hc0 hc0P env, ih _ hc1 hc1P env]
            apply evalDagPureOp?_eq_evalPureOp?
            intro c hc
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
            rcases hc with rfl | rfl
            · exact (d.prob_closure_of_probWf hpwf hc0P).2.2.2.2.1
            · exact (d.prob_closure_of_probWf hpwf hc1P).2.2.2.2.1
          · simp [hc0, hc1]
        · simp [hc0]
      | pooled =>
        cases hb : extractBoundedPoolChildren? d.prob.pool i
            d.prob.nodes[i].a0.toNat d.prob.nodes[i].a1.toNat with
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
              have hvarsEq : d.resolveBinderVars? (bVars.map Subtype.val) =
                  d.prob.resolveBinderVars? (bVars.map Subtype.val) := by
                apply d.resolveBinderVars?_prob
                intro c hc
                rcases List.mem_map.mp hc with ⟨⟨v, hv⟩, _, rfl⟩
                have hvP : v < d.prob.nodes.size := Nat.lt_trans hv hi
                refine ⟨hvP, fun _ => ?_⟩
                rcases d.prob_closure_of_probWf hpwf hvP with ⟨hs, hsr, _, _, _, _⟩
                exact ⟨hs, hsr⟩
              rw [hvarsEq]
              cases hrv : d.prob.resolveBinderVars? (bVars.map Subtype.val) with
              | none => rfl
              | some vars =>
                dsimp only
                have hbody : (fun env' => dynHolds (d.evalDagNode M bBody.1 env')) =
                    (fun env' => dynHolds (d.prob.evalNode (d.restrictModel M) bBody.1 env')) := by
                  funext env'
                  rw [ih bBody.1 bBody.2 (Nat.lt_trans bBody.2 hi) env']
                rw [hbody]
          · simp only [hfa, Bool.false_eq_true, ↓reduceIte]
            by_cases hex : op == .existsOp
            · simp only [hex, ↓reduceIte]
              cases hsp : splitBoundedInitLast? bChildren with
              | none => rfl
              | some sp =>
                rcases sp with ⟨bVars, bBody⟩
                dsimp only
                have hvarsEq : d.resolveBinderVars? (bVars.map Subtype.val) =
                    d.prob.resolveBinderVars? (bVars.map Subtype.val) := by
                  apply d.resolveBinderVars?_prob
                  intro c hc
                  rcases List.mem_map.mp hc with ⟨⟨v, hv⟩, _, rfl⟩
                  have hvP : v < d.prob.nodes.size := Nat.lt_trans hv hi
                  refine ⟨hvP, fun _ => ?_⟩
                  rcases d.prob_closure_of_probWf hpwf hvP with ⟨hs, hsr, _, _, _, _⟩
                  exact ⟨hs, hsr⟩
                rw [hvarsEq]
                cases hrv : d.prob.resolveBinderVars? (bVars.map Subtype.val) with
                | none => rfl
                | some vars =>
                  dsimp only
                  have hbody : (fun env' => dynHolds (d.evalDagNode M bBody.1 env')) =
                      (fun env' =>
                        dynHolds (d.prob.evalNode (d.restrictModel M) bBody.1 env')) := by
                    funext env'
                    rw [ih bBody.1 bBody.2 (Nat.lt_trans bBody.2 hi) env']
                  rw [hbody]
            · simp only [hex, Bool.false_eq_true, ↓reduceIte]
              have hmap : (bChildren.map fun ⟨c, _⟩ => d.evalDagNode M c env) =
                  (bChildren.map fun ⟨c, _⟩ => d.prob.evalNode (d.restrictModel M) c env) := by
                apply List.map_congr_left
                rintro ⟨c, hc⟩ _
                exact ih c hc (Nat.lt_trans hc hi) env
              rw [hmap]
              apply evalDagPureOp?_eq_evalPureOp?
              intro c hc
              rcases List.mem_map.mp hc with ⟨⟨v, hv⟩, _, rfl⟩
              exact (d.prob_closure_of_probWf hpwf (Nat.lt_trans hv hi)).2.2.2.2.1

private theorem prob_evalNode_withSym {p : Prob} (Mp : Model p.sig)
    {s : (k : Fin p.sig.funs.length) →
      FunVal Mp.R Mp.U Mp.D (p.sig.funs.get k).args (p.sig.funs.get k).ret}
    (hs : s = Mp.sym) (i : Nat) (env : VarEnv Mp.R Mp.U Mp.D) :
    p.evalNode (Mp.withSym s) i env = p.evalNode Mp i env := by
  subst hs; rfl

/-- Lifted-model agreement on every `PROB` node `i < d.prob.nodes.size`. -/
theorem DagView.evalDagNode_lift_eq_prob {d : DagView} (hpwf : d.prob.Wf)
    (Mp : Model d.prob.sig) {i : Nat} (hi : i < d.prob.nodes.size)
    (env : VarEnv Mp.R Mp.U Mp.D) :
    d.evalDagNode (d.liftModel Mp) i env = d.prob.evalNode Mp i env := by
  rw [d.evalDagNode_eq_prob_restrict hpwf (d.liftModel Mp) hi env]
  have hsym : (d.restrictModel (d.liftModel Mp)).sym = Mp.sym := by
    funext ⟨k, hk⟩
    simp only [restrictModel, liftModel, Wire.restrictModel, Wire.liftModel, hk, ↓reduceDIte]
    exact (fun {a b : FunSig} (h : a = b) (x : FunVal Mp.R Mp.U Mp.D b.args b.ret) =>
      (by cases h; rfl : h ▸ (h.symm ▸ x) = x))
      (funs_get_eq_of_take d.sig_funs_take hk) (Mp.sym ⟨k, hk⟩)
  exact prob_evalNode_withSym Mp hsym i env

theorem DagView.evalDagTerm_eq_prob_restrict {d : DagView} (hpwf : d.prob.Wf)
    (M : Model d.sig) {tid : TermId} (htid : tid.toNat < d.prob.nodes.size) :
    d.evalDagTerm M tid = d.prob.evalTerm (d.restrictModel M) tid :=
  d.evalDagNode_eq_prob_restrict hpwf M htid VarEnv.empty

theorem DagView.evalDagTerm_lift_eq_prob {d : DagView} (hpwf : d.prob.Wf)
    (Mp : Model d.prob.sig) {tid : TermId} (htid : tid.toNat < d.prob.nodes.size) :
    d.evalDagTerm (d.liftModel Mp) tid = d.prob.evalTerm Mp tid :=
  d.evalDagNode_lift_eq_prob hpwf Mp htid VarEnv.empty

theorem DagView.holdsArray_iff_prob {d : DagView} (hpwf : d.prob.Wf)
    (M : Model d.sig) {ids : Array TermId}
    (hbounds : ∀ tid ∈ ids.toList, tid.toNat < d.prob.nodes.size) :
    d.Holds M ids ↔ d.prob.Holds (d.restrictModel M) ids := by
  constructor
  · intro h tid hmem
    have hlt := hbounds tid hmem
    rcases h tid hmem with ⟨_, hhold⟩
    exact ⟨hlt, by simpa [holdsTerm, d.evalDagTerm_eq_prob_restrict hpwf M hlt] using hhold⟩
  · intro h tid hmem
    rcases h tid hmem with ⟨hlt, hhold⟩
    refine ⟨by unfold nNodes; omega, ?_⟩
    simpa [holdsTerm, d.evalDagTerm_eq_prob_restrict hpwf M hlt] using hhold

theorem DagView.holdsAsserts_iff_prob {d : DagView} (hwf : d.Wf) (M : Model d.sig) :
    d.Holds M d.prob.asserts ↔ d.prob.Holds (d.restrictModel M) d.prob.asserts :=
  d.holdsArray_iff_prob (dagWf_imp_probWf hwf).1 M (fun _ h => (d.asserts_bool_of_wf hwf h).1)

theorem DagView.holdsLemmas_iff_prob {d : DagView} (hwf : d.Wf) (M : Model d.sig) :
    d.Holds M d.prob.lemmas ↔ d.prob.Holds (d.restrictModel M) d.prob.lemmas :=
  d.holdsArray_iff_prob (dagWf_imp_probWf hwf).1 M (fun _ h => (d.lemmas_bool_of_wf hwf h).1)

/-- Combined `PROB ‖ CERT` unsatisfiability is equivalent to `Wire.Prob.Unsat d.prob`
whenever `d.Wf` holds (bridge theorem for `PR 0.7` `ProofOk → Prob.Unsat`). -/
theorem DagView.unsat_iff_prob_unsat {d : DagView} (hwf : d.Wf) :
    (∀ M : Model d.sig, ¬ (d.Holds M d.prob.asserts ∧ d.Holds M d.prob.lemmas)) ↔
      d.prob.Unsat := by
  constructor
  · intro h Mp hsat
    have hM : d.Holds (d.liftModel Mp) d.prob.asserts ∧ d.Holds (d.liftModel Mp) d.prob.lemmas := by
      rw [d.holdsAsserts_iff_prob hwf, d.holdsLemmas_iff_prob hwf, d.restrictModel_liftModel]
      exact hsat
    exact h (d.liftModel Mp) hM
  · intro h M hsat
    rw [d.holdsAsserts_iff_prob hwf, d.holdsLemmas_iff_prob hwf] at hsat
    exact h (d.restrictModel M) hsat

end

end LeanQbe.T.Examples.Cpc.Dag
