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
public import LeanQbe.T.Examples.Cpc.Dag.View
public import LeanQbe.T.Examples.Cpc.Dag.Eval
public import LeanQbe.T.Examples.Sundance.Ref.Wire

/-!
# Sundance L0 Theory of Arrays Specification (`Sundance.Spec.StepSoundArray`)

100% theorem-free `[P-Spec]`-pure L0 specification of the SMT-LIB 2.6 `ArraysEx` proof rules
(`0x00B0..0x00B3`: `arraysReadOverWrite`, `arraysReadOverWriteContra`, `arraysReadOverWrite1`,
`arraysExt`), `constArray` read collapse, and `select`/`store`/`constArray` congruence over
arbitrary SMT-LIB 2.6 sort carriers and `SundanceProb` / `Cpc.Dag.DagView` DAG tables.

All `<= std3` L0 soundness theorems and typed `extendDag` `StepConclSound` bridges live in
`Sundance.Proofs.Lib.ArrayBridges`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Sundance.Spec

open LeanQbe.T.Examples.Cpc.SmtLib2
open LeanQbe.T.Examples.Cpc.SmtLib2.Ops
open LeanQbe.T.Examples.Cpc.Wire
open LeanQbe.T.Examples.Cpc.Dag
open LeanQbe.T.Examples.Sundance.Ref

@[expose] public section

/-! ## 1. Array `StepOp` Classification (`0x00B0..0x00B3`) & Rule Presentation Forms -/

/-- True iff `opc` is one of the four `CPC1` Theory-of-Arrays step opcodes (`0x00B0..0x00B3`). -/
def isArrayStepOp : StepOp → Bool
  | .arraysReadOverWrite       => true
  | .arraysReadOverWriteContra => true
  | .arraysReadOverWrite1      => true
  | .arraysExt                 => true
  | _                          => false

/-- Logical presentation form of an array inference step:
- `clausalOr`: 0-premise clausal tautology (`P ∨ Q`, directly consumable by `StepOp.subLrat`),
- `implication`: 0-premise implicational tautology (`¬ P → Q`),
- `premiseUnit`: premise-discharged unit conclusion (`¬ P ⊢ Q`). -/
inductive ArrayRuleForm where
  | clausalOr
  | implication
  | premiseUnit
  deriving DecidableEq, Repr, BEq, Inhabited

/-! ## 2. L0 Semantic Propositions for `0x00B0..0x00B3`, `constArray` & Array Congruence -/

/-- L0 semantic proposition for `StepOp.arraysReadOverWrite` (`0x00B0`, ROW2):
`i = j ∨ select (store a i v) j = select a j` (clausal, implicational, or premise-discharged). -/
noncomputable def ArrayRowProp {α β : Type} (a : α → β) (i j : α) (v : β) :
    ArrayRuleForm → Prop
  | .clausalOr =>
    Core.smtOr (Core.smtEq i j)
      (Core.smtEq (Arrays.select (Arrays.store a i v) j) (Arrays.select a j))
  | .implication =>
    Core.smtImp (Core.smtNot (Core.smtEq i j))
      (Core.smtEq (Arrays.select (Arrays.store a i v) j) (Arrays.select a j))
  | .premiseUnit =>
    i ≠ j → Core.smtEq (Arrays.select (Arrays.store a i v) j) (Arrays.select a j)

/-- L0 semantic proposition for `StepOp.arraysReadOverWriteContra` (`0x00B1`, ROW2 contrapositive):
`select (store a i v) j ≠ select a j → i = j` (clausal, implicational, or premise-discharged). -/
noncomputable def ArrayRowContraProp {α β : Type} (a : α → β) (i j : α) (v : β) :
    ArrayRuleForm → Prop
  | .clausalOr =>
    Core.smtOr
      (Core.smtEq (Arrays.select (Arrays.store a i v) j) (Arrays.select a j))
      (Core.smtEq i j)
  | .implication =>
    Core.smtImp
      (Core.smtNot (Core.smtEq (Arrays.select (Arrays.store a i v) j) (Arrays.select a j)))
      (Core.smtEq i j)
  | .premiseUnit =>
    Arrays.select (Arrays.store a i v) j ≠ Arrays.select a j → Core.smtEq i j

/-- L0 semantic proposition for `StepOp.arraysReadOverWrite1` (`0x00B2`, ROW1):
`i = j → select (store a i v) j = v` (unconditional `select (store a i v) i = v` when `i = j`). -/
noncomputable def ArrayRow1Prop {α β : Type} (a : α → β) (i j : α) (v : β) : Prop :=
  i = j → Core.smtEq (Arrays.select (Arrays.store a i v) j) v

/-- L0 semantic proposition for `constArray` read collapse (`0x00B2` on `NodeOp.arrayConst`):
`select ((as const (Array α β)) v) i = v`. -/
def ArrayConstReadProp {α β : Type} (v : β) (i : α) : Prop :=
  Core.smtEq (Arrays.select (Arrays.constArray (α := α) v) i) v

/-- L0 semantic proposition for `StepOp.arraysExt` (`0x00B3`, extensionality via `deqDiff`):
`a = b ∨ select a (deqDiff hα a b) ≠ select b (deqDiff hα a b)`. -/
noncomputable def ArrayExtProp {α β : Type} (hα : Nonempty α) (a b : α → β) :
    ArrayRuleForm → Prop
  | .clausalOr =>
    let k := Arrays.deqDiff hα a b
    Core.smtOr (Core.smtEq a b)
      (Core.smtNot (Core.smtEq (Arrays.select a k) (Arrays.select b k)))
  | .implication =>
    let k := Arrays.deqDiff hα a b
    Core.smtImp (Core.smtNot (Core.smtEq a b))
      (Core.smtNot (Core.smtEq (Arrays.select a k) (Arrays.select b k)))
  | .premiseUnit =>
    let k := Arrays.deqDiff hα a b
    a ≠ b → Core.smtNot (Core.smtEq (Arrays.select a k) (Arrays.select b k))

/-- L0 semantic proposition for `select` congruence (`a₁ = a₂ → i₁ = i₂ → select a₁ i₁ =
select a₂ i₂`), closing E-graph array congruence under `0x00B2`. -/
def ArraySelectCongProp {α β : Type} (a₁ a₂ : α → β) (i₁ i₂ : α) : Prop :=
  a₁ = a₂ → i₁ = i₂ → Core.smtEq (Arrays.select a₁ i₁) (Arrays.select a₂ i₂)

/-- L0 semantic proposition for `store` congruence (`a₁ = a₂ → i₁ = i₂ → v₁ = v₂ →
store a₁ i₁ v₁ = store a₂ i₂ v₂`). -/
noncomputable def ArrayStoreCongProp {α β : Type} (a₁ a₂ : α → β) (i₁ i₂ : α)
    (v₁ v₂ : β) : Prop :=
  a₁ = a₂ → i₁ = i₂ → v₁ = v₂ →
    Core.smtEq (Arrays.store a₁ i₁ v₁) (Arrays.store a₂ i₂ v₂)

/-- L0 semantic proposition for `constArray` congruence (`v₁ = v₂ → constArray v₁ =
constArray v₂`). -/
def ArrayConstCongProp {α β : Type} (v₁ v₂ : β) : Prop :=
  v₁ = v₂ →
    Core.smtEq (Arrays.constArray (α := α) v₁) (Arrays.constArray (α := α) v₂)

/-! ## 3. Syntactic `SundanceProb` DAG Structural Descriptors Matching `Check/RulesArray.lean` -/

/-- `selTid` is a canonical `NodeOp.arraySelect` (`ArityCode.inline2`) node `select(arrTid, idxTid)`
in `prob.nodes`. -/
def IsSelectNode (prob : SundanceProb) (selTid arrTid idxTid : TermId) : Prop :=
  ∃ n : NodeRec, prob.nodes[selTid.toNat]? = some n ∧
    n.op = NodeOp.arraySelect.toUInt16 ∧ n.ar = .inline2 ∧
    n.a0 = arrTid ∧ n.a1 = idxTid

/-- `storeTid` is a canonical `NodeOp.arrayStore` (`ArityCode.pooled`, `a1 = 3`) node
`store(baseTid, idxTid, valTid)` in `prob.nodes`. -/
def IsStoreNode (prob : SundanceProb) (storeTid baseTid idxTid valTid : TermId) : Prop :=
  ∃ n : NodeRec, prob.nodes[storeTid.toNat]? = some n ∧
    n.op = NodeOp.arrayStore.toUInt16 ∧ n.ar = .pooled ∧ n.a1.toNat = 3 ∧
    prob.pool[n.a0.toNat]? = some baseTid ∧
    prob.pool[n.a0.toNat + 1]? = some idxTid ∧
    prob.pool[n.a0.toNat + 2]? = some valTid

/-- `constTid` is a canonical `NodeOp.arrayConst` (`ArityCode.inline1`) node
`((as const ...) valTid)` in `prob.nodes`. -/
def IsConstArrayNode (prob : SundanceProb) (constTid valTid : TermId) : Prop :=
  ∃ n : NodeRec, prob.nodes[constTid.toNat]? = some n ∧
    n.op = NodeOp.arrayConst.toUInt16 ∧ n.ar = .inline1 ∧ n.a0 = valTid

/-- `diffTid` is a canonical `NodeOp.arrayDeqDiff` (`ArityCode.inline2`) Skolem witness node
`arrayDeqDiff(aTid, bTid)` in `prob.nodes`. -/
def IsArrayDeqDiffNode (prob : SundanceProb) (diffTid aTid bTid : TermId) : Prop :=
  ∃ n : NodeRec, prob.nodes[diffTid.toNat]? = some n ∧
    n.op = NodeOp.arrayDeqDiff.toUInt16 ∧ n.ar = .inline2 ∧
    n.a0 = aTid ∧ n.a1 = bTid

/-- Symmetric equality match `tid ≡ (t1 = t2)` or `tid ≡ (t2 = t1)` (`ArityCode.inline2`). -/
def IsSymEqNode (prob : SundanceProb) (tid t1 t2 : TermId) : Prop :=
  ∃ n : NodeRec, prob.nodes[tid.toNat]? = some n ∧
    n.op = NodeOp.eq.toUInt16 ∧ n.ar = .inline2 ∧
    ((n.a0 = t1 ∧ n.a1 = t2) ∨ (n.a0 = t2 ∧ n.a1 = t1))

/-- Symmetric disequality match `tid ≡ ¬(t1 = t2)` or `tid ≡ (distinct t1 t2)`. -/
def IsSymDiseqNode (prob : SundanceProb) (tid t1 t2 : TermId) : Prop :=
  (∃ n : NodeRec, prob.nodes[tid.toNat]? = some n ∧
    n.op = NodeOp.distinct.toUInt16 ∧ n.ar = .inline2 ∧
    ((n.a0 = t1 ∧ n.a1 = t2) ∨ (n.a0 = t2 ∧ n.a1 = t1))) ∨
  (∃ n : NodeRec, prob.nodes[tid.toNat]? = some n ∧
    n.op = NodeOp.not.toUInt16 ∧ n.ar = .inline1 ∧
    IsSymEqNode prob n.a0 t1 t2)

/-- Structural ROW2 pair `(selW, selR)` with `selW = select(store(a, i, v), j)` and
`selR = select(a, j)`. -/
def IsRow2SelectPair (prob : SundanceProb) (selW selR iTid jTid : TermId) : Prop :=
  ∃ storeTid baseTid valTid,
    IsSelectNode prob selW storeTid jTid ∧
    IsStoreNode prob storeTid baseTid iTid valTid ∧
    IsSelectNode prob selR baseTid jTid

/-- Structural extensionality select pair `(sa, sb)` with `sa = select(a, k)`,
`sb = select(b, k)`, and `k = arrayDeqDiff(a, b)`. -/
def IsExtSelectPair (prob : SundanceProb) (saTid sbTid aTid bTid : TermId) : Prop :=
  ∃ kTid,
    IsSelectNode prob saTid aTid kTid ∧
    IsSelectNode prob sbTid bTid kTid ∧
    IsArrayDeqDiffNode prob kTid aTid bTid

/-- L3 `Cpc.Dag.DagView` relational rule predicate for all four Theory-of-Arrays rules
(`0x00B0..0x00B3`), ready for direct `Cpc.Rules.StepRulePred` composition. -/
def arrayRulePred (p : Prob) (c : Cert) (step : StepRec) (premTerms : List TermId) : Prop :=
  ∃ opc : StepOp,
    StepOp.ofUInt16? step.header.opc = some opc ∧
    isArrayStepOp opc = true ∧
    ∀ (M : Model (DagView.mk p c).sig),
      (∀ t ∈ premTerms, (DagView.mk p c).holdsTerm M t) →
      (DagView.mk p c).holdsTerm M step.header.concl

end -- @[expose] public section

end LeanQbe.T.Examples.Sundance.Spec
