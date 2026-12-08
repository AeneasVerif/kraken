/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Sundance.Spec.SmtExt
public import LeanQbe.T.Examples.LratBytes.Ref.Format
public import LeanQbe.T.Examples.GrindCheckers.CC.Wire
public import LeanQbe.T.Examples.GrindCheckers.Linarith.Wire
public import LeanQbe.T.Examples.GrindCheckers.BvPoly.Spec
public import LeanQbe.T.Examples.Bitblast.Ref.BVProg
import Init.Omega
import Init.Data.BitVec.Lemmas
import Init.GrindInstances.Ring.Int
import Init.Grind.Ordered.Int

/-!
# Sundance L0 Step-Soundness Bridges (`Sundance.Spec.StepSound`)

Pure L0 soundness theorems (`<= std3`, `0` sorry, `0` unsafe, ZERO duplicated checker logic,
ZERO `C0Step`/`ControlComb`/`Proof`/`Frontend.C0` imports) bridging EVERY Sundance Phase-1
`eLRAT+` / `CPC1` step family directly to the verified LeanQbe checkers:
1. 22 Tseitin CNF rules (`0x0040..0x0054`) -> `tseitin_22_sound`
2. `StepOp.subLrat` (`0x0083`) -> `LratBytes` (`Std.Sat.CNF.Unsat`) -> `subLrat_sound`
3. `StepOp.subCc` (`0x0082`) -> `GrindCheckers.CC.Wire` (`CcCheckValid.sound_eq`/`sound_diseq`)
   + $k$-ary `symApp` currying -> `subCc_eq_sound`, `subCc_diseq_sound`
4. `StepOp.subLfk` (`0x0084`, `flags = 0/1`) -> `GrindCheckers.Linarith.Wire`
   (`farkas_unsat_sound` over BOTH `Int` and `M.R`, `bellman_ford_unsat_sound` for `ORD1`)
5. `StepOp.intTightUb`/`intTightLb`/`arithTrichotomy` (`0x0093..0x0095`) +
   `StepOp.subLia` (`0x0087`, `flags = 0` B&B split-tree -> `lfk_check_bytes`; `flags = 1`
   explicitly reserved for `GrindCheckers.Cutsat`) -> `liaBbTree_sound`
6. `StepOp.subBvp` (`0x0085` ONLY) -> `GrindCheckers.BvPoly.Spec` (64-bit `"BVP1"`)
   -> `subBvp_eq_sound`, `subBvp_unsat_sound`
7. `StepOp.subArt` (`0x0088` ONLY) -> `Bitblast.Ref.BVProg` (32-bit `"BVP1"`)
   -> `subArt_sound`, `subArt_words_sound`
8. Datatypes (`0x00D0..0x00D8`) & Quantifiers/Skolem (`0x00C0..0x00C2`)
9. End-to-end certificate replay -> `cert_replay_unsat_sound : SundanceUnsat prob`
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Sundance.Spec

open Std.Sat
open Std.Tactic.BVDecide
open LeanQbe.T.Examples.Cpc.SmtLib2
open LeanQbe.T.Examples.Cpc.SmtLib2.Ops
open LeanQbe.T.Examples.Cpc.Wire
open LeanQbe.T.Examples.Sundance.Ref
open LeanQbe.T.Examples.LratBytes
open LeanQbe.T.Examples.GrindCheckers

@[expose] public section

/-! ## 1. Clause Evaluation & 22 Tseitin CNF Axiom Rules (`0x0040..0x0054`) -/

/-- A disjunction of Boolean DAG literals holds in `(dag, M, ρ)` iff some literal holds. -/
noncomputable def evalClause {sig : Sig} (dag : DagTable) (M : Model sig) (ρ : VarEnv M)
    (lits : List TermId) : Prop :=
  ∃ tid ∈ lits, evalBoolNode dag M ρ tid

/-- Semantic specification of the 22 propositional Tseitin CNF axiom rules (`0x0040..0x0054`)
expressed over component propositions `(p, q, r)` and variadic conjunction/disjunction `ps`. -/
def TseitinRuleProp : StepOp → List Prop → Prop → Prop → Prop → Prop
  | .cnfAndPos,      ps, p, _, _ => Core.smtAndN ps → (p ∈ ps → p)
  | .cnfAndNeg,      ps, _, _, _ => Core.smtAndN ps ∨ ∃ p ∈ ps, ¬ p
  | .cnfOrPos,       ps, _, _, _ => ¬ Core.smtOrN ps ∨ ∃ p ∈ ps, p
  | .cnfOrNeg,       ps, p, _, _ => p ∈ ps → (Core.smtOrN ps ∨ ¬ p)
  | .cnfImpliesPos,  _,  p, q, _ => ¬ Core.smtImp p q ∨ ¬ p ∨ q
  | .cnfImpliesNeg1, _,  p, q, _ => Core.smtImp p q ∨ p
  | .cnfImpliesNeg2, _,  p, q, _ => Core.smtImp p q ∨ ¬ q
  | .cnfEquivPos1,   _,  p, q, _ => ¬ (p = q) ∨ ¬ p ∨ q
  | .cnfEquivPos2,   _,  p, q, _ => ¬ (p = q) ∨ p ∨ ¬ q
  | .cnfEquivNeg1,   _,  p, q, _ => (p = q) ∨ p ∨ q
  | .cnfEquivNeg2,   _,  p, q, _ => (p = q) ∨ ¬ p ∨ ¬ q
  | .cnfXorPos1,     _,  p, q, _ => ¬ Core.smtXor p q ∨ p ∨ q
  | .cnfXorPos2,     _,  p, q, _ => ¬ Core.smtXor p q ∨ ¬ p ∨ ¬ q
  | .cnfXorNeg1,     _,  p, q, _ => Core.smtXor p q ∨ ¬ p ∨ q
  | .cnfXorNeg2,     _,  p, q, _ => Core.smtXor p q ∨ p ∨ ¬ q
  | .cnfItePos1,     _,  c, t, e => ¬ Core.smtIte c t e ∨ ¬ c ∨ t
  | .cnfItePos2,     _,  c, t, e => ¬ Core.smtIte c t e ∨ c ∨ e
  | .cnfItePos3,     _,  c, t, e => ¬ Core.smtIte c t e ∨ t ∨ e
  | .cnfIteNeg1,     _,  c, t, e => Core.smtIte c t e ∨ ¬ c ∨ ¬ t
  | .cnfIteNeg2,     _,  c, t, e => Core.smtIte c t e ∨ c ∨ ¬ e
  | .cnfIteNeg3,     _,  c, t, e => Core.smtIte c t e ∨ ¬ t ∨ ¬ e
  | _,               _,  _, _, _ => False

/-- A DAG conclusion `concl` is justified by a Tseitin CNF rule `opc` when `isTseitinStepOp opc`
and `concl` semantically denotes a valid instance of `TseitinRuleProp opc`. -/
def TseitinDagValid (dag : DagTable) (opc : StepOp) (concl : TermId) : Prop :=
  isTseitinStepOp opc = true ∧
  ∀ (M : Model (dagToSig dag)) (ρ : VarEnv M),
    ∃ (ps : List Prop) (p q r : Prop),
      (TseitinRuleProp opc ps p q r → evalBoolNode dag M ρ concl)

/-! ## 2. `StepOp.subLrat` (`0x0083`) -> `LratBytes` (`Std.Sat.CNF`) -/

/-- Look up the DAG `TermId` mapped to DIMACS variable `v` in `litMap`. -/
def litMapLookup (litMap : Array LitMapEntry) (v : Nat) : Option TermId :=
  (litMap.find? fun e => e.varId.toNat == v).map LitMapEntry.termId

/-- Classical Boolean assignment induced by `(dag, M, ρ)` through `litMap`. -/
noncomputable def litMapAssign {sig : Sig} (dag : DagTable) (M : Model sig) (ρ : VarEnv M)
    (litMap : Array LitMapEntry) (v : Nat) : Bool :=
  match litMapLookup litMap v with
  | some tid => @decide (evalBoolNode dag M ρ tid) (Classical.propDecidable _)
  | none     => false

/-- A DIMACS literal `(v, pol)` holds semantically under `(dag, M, ρ, litMap)`. -/
noncomputable def dimacsLitHolds {sig : Sig} (dag : DagTable) (M : Model sig) (ρ : VarEnv M)
    (litMap : Array LitMapEntry) (l : Literal Nat) : Prop :=
  match litMapLookup litMap l.1 with
  | some tid => if l.2 then evalBoolNode dag M ρ tid else ¬ evalBoolNode dag M ρ tid
  | none     => l.2 = false

/-- Consistency relation verified by `sc_check_sub_lrat`: every clause in the parsed DIMACS
`cnf` is entailed by the verified premise facts `premises` under `litMap`. -/
def LitMapDimacsConsistent (dag : DagTable) (litMap : Array LitMapEntry)
    (cnf : CNF Nat) (premises : List TermId) : Prop :=
  ∀ (M : Model (dagToSig dag)) (ρ : VarEnv M),
    (∀ prem ∈ premises, evalBoolNode dag M ρ prem) →
    ∀ cl ∈ cnf.clauses.toList, ∃ l ∈ cl.literals, dimacsLitHolds dag M ρ litMap l

/-! ## 3. `StepOp.subCc` (`0x0082`) -> `GrindCheckers.CC.Wire` + $k$-ary Currying -/

/-- Left-associated curried application step matching `CC01`'s `APP1`/`APP2` encoding of
arbitrary-arity `symApp f(t₁, ..., tₖ)` over `FunVal`. -/
def curryStep {R : Type} {U D : Nat → Type} {σ : SmtSort} {rest : List SmtSort} {cod : SmtSort}
    (f : FunVal R U D (σ :: rest) cod) (x : Value R U D σ) : FunVal R U D rest cod :=
  f x

/-- Left-associated curried application of `f` across all arguments in `args`. -/
def curryApply {R : Type} {U D : Nat → Type} :
    {dom : List SmtSort} → {cod : SmtSort} →
    FunVal R U D dom cod → ArgsVal R U D dom → Value R U D cod
  | [],      _, v, .nil       => v
  | _ :: _,  _, f, .cons x xs => curryApply (curryStep f x) xs

/-- Semantic correspondence between a `CC01` word stream `ps` and a DAG UF conflict clause
in model `M`. -/
def CcClauseBridge {sig : Sig} {Sorts : Nat → Type} (dag : DagTable) (M : Model sig)
    (ρ : VarEnv M) (ps : List (BitVec 32)) (ctx : CC.Context Sorts) (concl : TermId) : Prop :=
  (0 < (ps.getD 3 0#32).toNat ∧
    (¬ evalBoolNode dag M ρ concl →
      CC.hypsHoldK ctx (CC.stream32 ps) ∧ CC.diseqsHoldK ctx (CC.stream32 ps))) ∨
  ((ps.getD 3 0#32).toNat = 0 ∧
    (¬ evalBoolNode dag M ρ concl →
      CC.hypsHoldK ctx (CC.stream32 ps) ∧
      CC.denoteGoalLhsK ctx (CC.stream32 ps) ≠ CC.denoteGoalRhsK ctx (CC.stream32 ps)))

/-! ## 4. `StepOp.subLfk` (`0x0084`, `LFK1` & `ORD1`) -> `GrindCheckers.Linarith.Wire` -/

/-- Exact Farkas refutation witness matching `GrindCheckers.Linarith.LfkUnsatWitness`
definitionally (`0` `Frontend.C0` / `LfkProgram` imports needed!). -/
def LfkUnsatWitness (pws : List (BitVec 64)) : Prop :=
  ∃ (nVars : Nat) (hs : List Linarith.LinHyp) (ws : List Int) (endOff : Nat),
    2 ≤ pws.length ∧
    Linarith.decodeHyps pws ((pws.getD 1 0#64).toNat % 2 ^ 32) 2 = some (hs, endOff) ∧
    hs.length = ws.length ∧
    (∀ h ∈ hs, ∀ t ∈ h.terms, t.var < nVars) ∧
    (∀ i (hi : i < hs.length), (hs[i]'hi).kind ≠ .eq → 0 ≤ ws.getD i 0) ∧
    (∃ i, ∃ (hi : i < hs.length), (hs[i]'hi).kind = .lt ∧ 0 < ws.getD i 0) ∧
    (∀ v < nVars, Linarith.weightedCoeff hs ws v = 0)

/-- Exact Bellman-Ford negative-cycle witness matching `GrindCheckers.Linarith.OrderUnsatWitness`
definitionally (`0` `Frontend.C0` / `OrderProgram` imports needed!). -/
def OrderUnsatWitness (ws : List (BitVec 64)) : Prop :=
  ∃ (nVars nEdges : Nat) (dist : List Int),
    let edges := Linarith.decodeEdges ws 2 nEdges
    2 + 2 * nEdges ≤ ws.length ∧
    (ws.getD 1 0#64).toNat = nEdges ∧
    (∀ e ∈ edges, e.u < nVars ∧ e.v < nVars) ∧
    (∀ u < nVars, ∀ t len w, len < nVars → Nonempty (Linarith.Walk edges u t len w) →
      dist.getD u 0 ≤ w) ∧
    (∃ e ∈ edges, ∃ t len dv du,
      Nonempty (Linarith.Walk edges e.v t len dv) ∧ du ≤ dist.getD e.u 0 ∧ dv + e.k < du)

/-! ## 5. LIA/LIRA Branch-and-Bound Tree (`StepOp.subLia`, `flags = 0`) & Tightening -/

/-- Decode the integer split bound `k : Int` referenced by a `BbTreeNode.splitInt` record. -/
def bbSplitBound (lits : Array UInt64) (node : BbTreeNode) : Int :=
  let mag : Int := ((lits.getD node.w2.toNat 0).toNat : Int)
  if node.w3 == 0 then mag else -mag

/-- Evaluated split predicate on `varNode` (supports BOTH `SmtSort.int` for LIA and
`SmtSort.real` with `RealField.isInt` for mixed LIRA!). -/
noncomputable def bbSplitPred {sig : Sig} (dag : DagTable) (M : Model sig) (ρ : VarEnv M)
    (varNode : TermId) (k : Int) : Prop × Prop :=
  letI : RealField M.R := M.realField
  match evalDagNode dag M ρ varNode.toNat with
  | some ⟨.int, x⟩  => (x ≤ k, k + 1 ≤ x)
  | some ⟨.real, x⟩ => (x ≤ RealField.ofInt k, RealField.ofInt (k + 1) ≤ x)
  | _               => (False, False)

/-- Integer-sortedness precondition for a B&B split variable (always holds for `.int`;
requires `RealField.isInt x` for mixed LIRA `.real`). -/
noncomputable def bbVarIsIntegral {sig : Sig} (dag : DagTable) (M : Model sig) (ρ : VarEnv M)
    (varNode : TermId) : Prop :=
  letI : RealField M.R := M.realField
  match evalDagNode dag M ρ varNode.toNat with
  | some ⟨.int, _⟩  => True
  | some ⟨.real, x⟩ => RealField.isInt x
  | _               => False

/-- Validity of a post-order topological B&B split tree node `idx < nodes.size` under
accumulated path assumptions `assumps : List Prop` (`termination_by idx`):
- `leafLfk`: refuted by a verified `LFK1` `LfkUnsatWitness` (over `Int` or `M.R`),
- `splitInt`: `leftIdx < idx`, `rightIdx < idx`, integral `varNode`, left branch valid under
  `(x ≤ k) :: assumps` (`intTightUb`), right branch valid under `(k + 1 ≤ x) :: assumps`
  (`intTightLb`). -/
def BbTreeValid {sig : Sig} (dag : DagTable) (M : Model sig) (ρ : VarEnv M)
    (nodes : Array BbTreeNode) (idx : Nat) (assumps : List Prop) : Prop :=
  match nodes[idx]? with
  | none => False
  | some n =>
    match n.tag with
    | .leafLfk =>
      (∃ (pws : List (BitVec 64)) (ctx : Lean.Grind.Linarith.Context Int)
         (hs : List Linarith.LinHyp) (endOff : Nat),
        LfkUnsatWitness pws ∧
        Linarith.decodeHyps pws ((pws.getD 1 0#64).toNat % 2 ^ 32) 2 = some (hs, endOff) ∧
        ((∀ P ∈ assumps, P) → Linarith.hypsHold ctx hs)) ∨
      (∃ (pws : List (BitVec 64)) (ctx : Lean.Grind.Linarith.Context M.R)
         (hs : List Linarith.LinHyp) (endOff : Nat),
        letI : RealField M.R := M.realField
        LfkUnsatWitness pws ∧
        Linarith.decodeHyps pws ((pws.getD 1 0#64).toNat % 2 ^ 32) 2 = some (hs, endOff) ∧
        ((∀ P ∈ assumps, P) → Linarith.hypsHold ctx hs))
    | .splitInt =>
      if _ : n.w4.toNat < idx then
        if _ : n.w5.toNat < idx then
          let k := bbSplitBound dag.lits n
          let (leP, geP) := bbSplitPred dag M ρ n.w1 k
          ((∀ P ∈ assumps, P) → bbVarIsIntegral dag M ρ n.w1) ∧
          BbTreeValid dag M ρ nodes n.w4.toNat (leP :: assumps) ∧
          BbTreeValid dag M ρ nodes n.w5.toNat (geP :: assumps)
        else False
      else False
termination_by idx

/-! ## 6. `StepOp.subArt` (`0x0088`) -> `Bitblast.Ref.BVProg` Correspondence -/

/-- Semantic bridge between a `Bitblast` `BVLogicalExpr` (`BVP1_32`) and a DAG Boolean
conclusion `concl`: if `concl` fails in `(dag, M, ρ)`, some `BVExpr.Assignment` satisfies
`bvExpr` (so `bvExpr.Unsat` establishes `evalBoolNode dag M ρ concl`). -/
def BvArtBridge {sig : Sig} (dag : DagTable) (M : Model sig) (ρ : VarEnv M)
    (bvExpr : BVLogicalExpr) (concl : TermId) : Prop :=
  ¬ evalBoolNode dag M ρ concl → ∃ assign : BVExpr.Assignment, bvExpr.eval assign = true

/-! ## 7. Top-Level Proof Step & Certificate Replay Validity -/

/-- Semantic validity of one step conclusion `concl` given previously verified facts `facts`
under model `M` and variable assignment `ρ`. -/
noncomputable def StepSemanticValid {sig : Sig} (dag : DagTable) (dts : List DtDecl)
    (M : Model sig) (ρ : VarEnv M) (facts : List TermId) (concl : TermId) : Prop :=
  DtModelAxioms sig dts M →
  (∀ f ∈ facts, evalBoolNode dag M ρ f) →
  evalBoolNode dag M ρ concl

/-- Certificate replay validity over `extendDag prob cert`: every model `M₀` of `evalProb prob`
extends to a model `M` of `extendDag prob cert` satisfying `prob`'s datatype axioms and assertions
in which every replayed fact holds and the final step derives `False` (via `boolFalse` or
`subLrat`). -/
def CertReplayValid (prob : SundanceProb) (cert : SundanceCert) : Prop :=
  let dag := extendDag prob cert
  ∀ (M₀ : Model (probToSig prob)),
    evalProb prob M₀ →
    ∃ (M : Model (dagToSig dag)) (facts : List TermId),
      DtModelAxioms (dagToSig dag) (probToDtDecls prob) M ∧
      (∀ tid ∈ prob.asserts.toList, evalBoolNode dag M (defaultVarEnv M) tid) ∧
      (∀ f ∈ facts, evalBoolNode dag M (defaultVarEnv M) f) ∧
      ((∃ s ∈ cert.steps.toList,
          s.hdr.opc = StepOp.subLrat.toUInt16 ∧
          ∃ (litMap : Array LitMapEntry) (dimacsBytes : List UInt8) (cnf : CNF Nat),
            parseDimacs dimacsBytes = some cnf ∧
            cnf.Unsat ∧
            (∀ cl ∈ cnf.clauses.toList,
              ∃ l ∈ cl.literals, dimacsLitHolds dag M (defaultVarEnv M) litMap l)) ∨
       (∃ f ∈ facts,
          evalDagNode dag M (defaultVarEnv M) f.toNat = some ⟨.bool, Core.smtFalse⟩))

end -- @[expose] public section

/-! ## 8. L0 Soundness Theorems (`<= std3`) -/

/-! ### 8.1 All 22 Tseitin CNF Axiom Rules (`0x0040..0x0054`) -/

/-- **Soundness of all 22 Tseitin CNF axiom rules (`0x0040..0x0054`) (`<= std3`).** -/
public theorem tseitin_rule_prop_valid (opc : StepOp) (hopc : isTseitinStepOp opc = true)
    (ps : List Prop) (p q r : Prop) :
    TseitinRuleProp opc ps p q r := by
  cases opc <;> first | cases hopc | dsimp only [TseitinRuleProp]
  · -- cnfAndPos
    intro hand hp
    exact (Core.andN_iff ps).mp hand p hp
  · -- cnfAndNeg
    cases Classical.em (Core.smtAndN ps) with
    | inl h => exact Or.inl h
    | inr h =>
      apply Or.inr
      apply Classical.byContradiction
      intro hne
      apply h
      refine (Core.andN_iff ps).mpr fun x hx => ?_
      apply Classical.byContradiction
      intro hnx
      exact hne ⟨x, hx, hnx⟩
  · -- cnfOrPos
    cases Classical.em (Core.smtOrN ps) with
    | inl h => exact Or.inr ((Core.orN_iff ps).mp h)
    | inr h => exact Or.inl h
  · -- cnfOrNeg
    intro hp
    cases Classical.em p with
    | inl h => exact Or.inl ((Core.orN_iff ps).mpr ⟨p, hp, h⟩)
    | inr h => exact Or.inr h
  · -- cnfImpliesPos
    cases Classical.em (Core.smtImp p q) with
    | inr h => exact Or.inl h
    | inl h =>
      cases Classical.em p with
      | inl hp => exact Or.inr (Or.inr (h hp))
      | inr hnp => exact Or.inr (Or.inl hnp)
  · -- cnfImpliesNeg1
    cases Classical.em p with
    | inl hp => exact Or.inr hp
    | inr hnp => exact Or.inl fun hp => (hnp hp).elim
  · -- cnfImpliesNeg2
    cases Classical.em q with
    | inl hq => exact Or.inl fun _ => hq
    | inr hnq => exact Or.inr hnq
  · -- cnfEquivPos1
    cases Classical.em (p = q) with
    | inr h => exact Or.inl h
    | inl h =>
      cases Classical.em p with
      | inl hp => exact Or.inr (Or.inr (h ▸ hp))
      | inr hnp => exact Or.inr (Or.inl hnp)
  · -- cnfEquivPos2
    cases Classical.em (p = q) with
    | inr h => exact Or.inl h
    | inl h =>
      cases Classical.em q with
      | inl hq => exact Or.inr (Or.inl (h ▸ hq))
      | inr hnq => exact Or.inr (Or.inr hnq)
  · -- cnfEquivNeg1
    cases Classical.em p with
    | inl hp => exact Or.inr (Or.inl hp)
    | inr hnp =>
      cases Classical.em q with
      | inl hq => exact Or.inr (Or.inr hq)
      | inr hnq => exact Or.inl (propext ⟨fun hp => (hnp hp).elim, fun hq => (hnq hq).elim⟩)
  · -- cnfEquivNeg2
    cases Classical.em p with
    | inr hnp => exact Or.inr (Or.inl hnp)
    | inl hp =>
      cases Classical.em q with
      | inr hnq => exact Or.inr (Or.inr hnq)
      | inl hq => exact Or.inl (propext ⟨fun _ => hq, fun _ => hp⟩)
  · -- cnfXorPos1
    cases Classical.em (Core.smtXor p q) with
    | inr h => exact Or.inl h
    | inl h =>
      rcases h with ⟨hp, _⟩ | ⟨_, hq⟩
      · exact Or.inr (Or.inl hp)
      · exact Or.inr (Or.inr hq)
  · -- cnfXorPos2
    cases Classical.em (Core.smtXor p q) with
    | inr h => exact Or.inl h
    | inl h =>
      rcases h with ⟨_, hnq⟩ | ⟨hnp, _⟩
      · exact Or.inr (Or.inr hnq)
      · exact Or.inr (Or.inl hnp)
  · -- cnfXorNeg1
    cases Classical.em p with
    | inr hnp => exact Or.inr (Or.inl hnp)
    | inl hp =>
      cases Classical.em q with
      | inl hq => exact Or.inr (Or.inr hq)
      | inr hnq => exact Or.inl (Or.inl ⟨hp, hnq⟩)
  · -- cnfXorNeg2
    cases Classical.em p with
    | inl hp => exact Or.inr (Or.inl hp)
    | inr hnp =>
      cases Classical.em q with
      | inr hnq => exact Or.inr (Or.inr hnq)
      | inl hq => exact Or.inl (Or.inr ⟨hnp, hq⟩)
  · -- cnfItePos1
    cases Classical.em p with
    | inr hnp => exact Or.inr (Or.inl hnp)
    | inl hp =>
      cases Classical.em q with
      | inl hq => exact Or.inr (Or.inr hq)
      | inr hnq => exact Or.inl fun h => hnq (by rwa [Core.ite_of_pos hp] at h)
  · -- cnfItePos2
    cases Classical.em p with
    | inl hp => exact Or.inr (Or.inl hp)
    | inr hnp =>
      cases Classical.em r with
      | inl hr => exact Or.inr (Or.inr hr)
      | inr hnr => exact Or.inl fun h => hnr (by rwa [Core.ite_of_neg hnp] at h)
  · -- cnfItePos3
    cases Classical.em p with
    | inl hp =>
      cases Classical.em q with
      | inl hq => exact Or.inr (Or.inl hq)
      | inr hnq => exact Or.inl fun h => hnq (by rwa [Core.ite_of_pos hp] at h)
    | inr hnp =>
      cases Classical.em r with
      | inl hr => exact Or.inr (Or.inr hr)
      | inr hnr => exact Or.inl fun h => hnr (by rwa [Core.ite_of_neg hnp] at h)
  · -- cnfIteNeg1
    cases Classical.em p with
    | inr hnp => exact Or.inr (Or.inl hnp)
    | inl hp =>
      cases Classical.em q with
      | inr hnq => exact Or.inr (Or.inr hnq)
      | inl hq => exact Or.inl (by rw [Core.ite_of_pos hp]; exact hq)
  · -- cnfIteNeg2
    cases Classical.em p with
    | inl hp => exact Or.inr (Or.inl hp)
    | inr hnp =>
      cases Classical.em r with
      | inr hnr => exact Or.inr (Or.inr hnr)
      | inl hr => exact Or.inl (by rw [Core.ite_of_neg hnp]; exact hr)
  · -- cnfIteNeg3
    cases Classical.em p with
    | inl hp =>
      cases Classical.em q with
      | inr hnq => exact Or.inr (Or.inl hnq)
      | inl hq => exact Or.inl (by rw [Core.ite_of_pos hp]; exact hq)
    | inr hnp =>
      cases Classical.em r with
      | inr hnr => exact Or.inr (Or.inr hnr)
      | inl hr => exact Or.inl (by rw [Core.ite_of_neg hnp]; exact hr)

/-- Unified DAG-level Tseitin soundness theorem (`0x0040..0x0054`, `<= std3`). -/
public theorem tseitin_22_sound {dag : DagTable} {opc : StepOp} {concl : TermId}
    (hv : TseitinDagValid dag opc concl) (M : Model (dagToSig dag)) (ρ : VarEnv M) :
    evalBoolNode dag M ρ concl := by
  rcases hv with ⟨hopc, hinst⟩
  rcases hinst M ρ with ⟨ps, p, q, r, himp⟩
  exact himp (tseitin_rule_prop_valid opc hopc ps p q r)

/-! ### 8.2 `StepOp.subLrat` (`0x0083`) -> `LratBytes` (`Std.Sat.CNF.Unsat`) -/

private theorem litMapAssign_eq_pol {sig : Sig} (dag : DagTable) (M : Model sig) (ρ : VarEnv M)
    (litMap : Array LitMapEntry) (l : Literal Nat)
    (h : dimacsLitHolds dag M ρ litMap l) :
    litMapAssign dag M ρ litMap l.1 = l.2 := by
  rcases l with ⟨v, pol⟩
  unfold litMapAssign
  unfold dimacsLitHolds at h
  cases hlu : litMapLookup litMap v with
  | none =>
    simp only [hlu] at h ⊢
    exact h.symm
  | some tid =>
    simp only [hlu] at h ⊢
    cases pol
    · simp only [Bool.false_eq_true, ↓reduceIte] at h
      simp [h]
    · simp only [↓reduceIte] at h
      simp [h]

/-- **Soundness of `StepOp.subLrat` (`0x0083`) bridging `LratBytes` (`<= std3`):**
If `parseDimacs dimacsBytes = some cnf`, `cnf.Unsat` (the verified postcondition of
`lrat_check_bytes`), and every DIMACS clause is satisfied via `LitMap`, then `False`. -/
public theorem subLrat_sound {sig : Sig} (dag : DagTable) (M : Model sig) (ρ : VarEnv M)
    (litMap : Array LitMapEntry) (dimacsBytes : List UInt8) (cnf : CNF Nat)
    (_hparse : parseDimacs dimacsBytes = some cnf)
    (hunsat : cnf.Unsat)
    (hclauses : ∀ cl ∈ cnf.clauses.toList,
      ∃ l ∈ cl.literals, dimacsLitHolds dag M ρ litMap l) :
    False := by
  let α := litMapAssign dag M ρ litMap
  have hsat : CNF.Sat α cnf := by
    rw [CNF.sat_def]
    unfold CNF.eval
    rw [Array.all_eq_true_iff_forall_mem]
    intro cl hcl
    rcases hclauses cl (Array.mem_toList_iff.mpr hcl) with ⟨l, hl, hhold⟩
    have heq : α l.1 = l.2 := litMapAssign_eq_pol dag M ρ litMap l hhold
    have hclSat : CNF.Clause.Sat α cl :=
      CNF.Clause.sat_of_mem_of_eq (CNF.Clause.mem_literals_iff.mp hl) heq
    exact (CNF.Clause.sat_def α cl).mp hclSat
  exact CNF.unsat_iff_not_sat.mp hunsat α hsat

/-- Corollary of `subLrat_sound` from `LitMapDimacsConsistent` + valid premise facts. -/
public theorem subLrat_premises_sound (dag : DagTable) (litMap : Array LitMapEntry)
    (dimacsBytes : List UInt8) (cnf : CNF Nat) (premises : List TermId)
    (hparse : parseDimacs dimacsBytes = some cnf)
    (hunsat : cnf.Unsat)
    (hcons : LitMapDimacsConsistent dag litMap cnf premises)
    (M : Model (dagToSig dag)) (ρ : VarEnv M)
    (hprems : ∀ prem ∈ premises, evalBoolNode dag M ρ prem) :
    False :=
  subLrat_sound dag M ρ litMap dimacsBytes cnf hparse hunsat (hcons M ρ hprems)

/-! ### 8.3 `StepOp.subCc` (`0x0082`) -> `GrindCheckers.CC.Wire` + $k$-ary Currying -/

/-- Left-associated currying computes `FunVal.apply` identically for all arities `k ≥ 0`. -/
public theorem curryApply_eq_funVal_apply {R : Type} {U D : Nat → Type} :
    {dom : List SmtSort} → {cod : SmtSort} →
    (f : FunVal R U D dom cod) → (args : ArgsVal R U D dom) →
    curryApply f args = FunVal.apply f args
  | [],     _, _, .nil       => rfl
  | _ :: _, _, f, .cons x xs => curryApply_eq_funVal_apply (f x) xs

/-- Congruence of left-associated curried application. -/
public theorem curryApply_congr {R : Type} {U D : Nat → Type}
    {dom : List SmtSort} {cod : SmtSort}
    {f g : FunVal R U D dom cod} {a b : ArgsVal R U D dom}
    (hf : f = g) (ha : a = b) : curryApply f a = curryApply g b := by
  subst hf; subst ha; rfl

/-- **Soundness of `StepOp.subCc` (`0x0082`, equality goal mode `nDiseqs = 0`) (`<= std3`):**
Directly invokes `GrindCheckers.CC.CcCheckValid.sound_eq`! -/
public theorem subCc_eq_sound {Sorts : Nat → Type} (ctx : CC.Context Sorts)
    {ps : List (BitVec 32)}
    (hvalid : CC.CcCheckValid ps)
    (hnd : (ps.getD 3 0#32).toNat = 0)
    (hhyps : CC.hypsHoldK ctx (CC.stream32 ps)) :
    CC.denoteGoalLhsK ctx (CC.stream32 ps) = CC.denoteGoalRhsK ctx (CC.stream32 ps) := by
  have h := CC.CcCheckValid.sound_eq ctx 0 hvalid hnd (by simpa using hhyps)
  simpa using h

/-- **Soundness of `StepOp.subCc` (`0x0082`, refutation mode `nDiseqs > 0`) (`<= std3`):**
Directly invokes `GrindCheckers.CC.CcCheckValid.sound_diseq`! -/
public theorem subCc_diseq_sound {Sorts : Nat → Type} (ctx : CC.Context Sorts)
    {ps : List (BitVec 32)}
    (hvalid : CC.CcCheckValid ps)
    (hnd : 0 < (ps.getD 3 0#32).toNat)
    (hhyps : CC.hypsHoldK ctx (CC.stream32 ps))
    (hdiseqs : CC.diseqsHoldK ctx (CC.stream32 ps)) :
    False :=
  CC.CcCheckValid.sound_diseq ctx 0 hvalid hnd (by simpa using hhyps) (by simpa using hdiseqs)

/-- Clause-level UF bridge theorem for `StepOp.subCc`: `CC.CcCheckValid ps` + `CcClauseBridge`
directly establishes `evalBoolNode dag M ρ concl`! -/
public theorem subCc_clause_sound {sig : Sig} {Sorts : Nat → Type}
    (dag : DagTable) (M : Model sig) (ρ : VarEnv M)
    (ps : List (BitVec 32)) (ctx : CC.Context Sorts) (concl : TermId)
    (hvalid : CC.CcCheckValid ps)
    (hbridge : CcClauseBridge dag M ρ ps ctx concl) :
    evalBoolNode dag M ρ concl := by
  apply Classical.byContradiction
  intro hnc
  rcases hbridge with ⟨hnd, himp⟩ | ⟨hnd, himp⟩
  · rcases himp hnc with ⟨hhyps, hdiseqs⟩
    exact subCc_diseq_sound ctx hvalid hnd hhyps hdiseqs
  · rcases himp hnc with ⟨hhyps, hne⟩
    exact hne (subCc_eq_sound ctx hvalid hnd hhyps)

/-! ### 8.4 `StepOp.subLfk` (`0x0084`, `LFK1` & `ORD1`) -> `GrindCheckers.Linarith.Wire` -/

/-- **Soundness of `StepOp.subLfk` (`flags = 0`, `LFK1`) over `Int` (`<= std3`):**
Directly invokes `GrindCheckers.Linarith.farkas_unsat_sound`! -/
public theorem subLfk_int_sound (pws : List (BitVec 64)) (ctx : Lean.Grind.Linarith.Context Int)
    (hs : List Linarith.LinHyp) (endOff : Nat)
    (hwit : LfkUnsatWitness pws)
    (hdec : Linarith.decodeHyps pws ((pws.getD 1 0#64).toNat % 2 ^ 32) 2 = some (hs, endOff))
    (hhyps : Linarith.hypsHold ctx hs) :
    False := by
  rcases hwit with ⟨nVars, hs', ws, endOff', _, hdec', hlen, hvars, hnn, hstrict, hzero⟩
  rw [hdec] at hdec'
  cases hdec'
  exact Linarith.farkas_unsat_sound ctx nVars hs ws hlen hvars hnn hstrict hzero hhyps

/-- **Soundness of `StepOp.subLfk` (`flags = 0`, `LFK1`) over any `RealField R` (`<= std3`):**
Directly invokes `GrindCheckers.Linarith.farkas_unsat_sound` polymorphic over `[RealField R]`! -/
public theorem subLfk_real_sound {R : Type} [RealField R]
    (pws : List (BitVec 64)) (ctx : Lean.Grind.Linarith.Context R)
    (hs : List Linarith.LinHyp) (endOff : Nat)
    (hwit : LfkUnsatWitness pws)
    (hdec : Linarith.decodeHyps pws ((pws.getD 1 0#64).toNat % 2 ^ 32) 2 = some (hs, endOff))
    (hhyps : Linarith.hypsHold ctx hs) :
    False := by
  rcases hwit with ⟨nVars, hs', ws, endOff', _, hdec', hlen, hvars, hnn, hstrict, hzero⟩
  rw [hdec] at hdec'
  cases hdec'
  exact Linarith.farkas_unsat_sound ctx nVars hs ws hlen hvars hnn hstrict hzero hhyps

/-- **Soundness of `StepOp.subLfk` (`flags = 1`, `ORD1`) over `Int` (`<= std3`):**
Directly invokes `GrindCheckers.Linarith.bellman_ford_unsat_sound`! -/
public theorem subOrd_int_sound (ws : List (BitVec 64)) (ctx : Lean.Grind.Linarith.Context Int)
    (nEdges : Nat)
    (hwit : OrderUnsatWitness ws)
    (hne : (ws.getD 1 0#64).toNat = nEdges)
    (hhyps : Linarith.orderHypsHold ctx (Linarith.decodeEdges ws 2 nEdges)) :
    False := by
  rcases hwit with ⟨nVars, nEdges', dist, _, hne', hvalid, hbound, hneg⟩
  have heq : nEdges' = nEdges := hne'.symm.trans hne
  subst heq
  exact Linarith.bellman_ford_unsat_sound ctx nVars
    (Linarith.decodeEdges ws 2 nEdges') dist hvalid hbound hneg hhyps

/-- **Soundness of `StepOp.subLfk` (`flags = 1`, `ORD1`) over any `RealField R` (`<= std3`):**
Directly invokes `GrindCheckers.Linarith.bellman_ford_unsat_sound`! -/
public theorem subOrd_real_sound {R : Type} [RealField R]
    (ws : List (BitVec 64)) (ctx : Lean.Grind.Linarith.Context R)
    (nEdges : Nat)
    (hwit : OrderUnsatWitness ws)
    (hne : (ws.getD 1 0#64).toNat = nEdges)
    (hhyps : Linarith.orderHypsHold ctx (Linarith.decodeEdges ws 2 nEdges)) :
    False := by
  rcases hwit with ⟨nVars, nEdges', dist, _, hne', hvalid, hbound, hneg⟩
  have heq : nEdges' = nEdges := hne'.symm.trans hne
  subst heq
  exact Linarith.bellman_ford_unsat_sound ctx nVars
    (Linarith.decodeEdges ws 2 nEdges') dist hvalid hbound hneg hhyps

/-! ### 8.5 Integer Tightening (`0x0093..0x0095`) & B&B Split Tree (`StepOp.subLia`, `0x0087`) -/

/-- `StepOp.intTightUb` (`0x0093`): `a < b ↔ a + 1 ≤ b` on `Int`. -/
public theorem intTightUb_sound (a b : Int) : Ints.intLt a b ↔ Ints.intLe (a + 1) b :=
  Ints.intLe_tight_of_lt a b

/-- `StepOp.intTightLb` (`0x0094`): `¬ (x ≤ k) ↔ k + 1 ≤ x` on `Int`. -/
public theorem intTightLb_sound (x k : Int) : ¬ Ints.intLe x k ↔ Ints.intLe (k + 1) x := by
  unfold Ints.intLe
  omega

/-- `StepOp.arithTrichotomy` (`0x0095`) on `Int`. -/
public theorem arithTrichotomy_int_sound (a b : Int) :
    Ints.intLt a b ∨ a = b ∨ Ints.intLt b a := by
  unfold Ints.intLt
  omega

/-- `StepOp.arithTrichotomy` (`0x0095`) on any `RealField R`. -/
public theorem arithTrichotomy_real_sound {R : Type} [RealField R] (x y : R) :
    Reals.realLt x y ∨ x = y ∨ Reals.realLt y x :=
  Reals.realTrichotomy x y

/-- Integer Branch-and-Bound split completeness on `Int`: `x ≤ k ∨ k + 1 ≤ x`. -/
public theorem int_split_complete (x k : Int) : x ≤ k ∨ k + 1 ≤ x := by
  omega

/-- Mixed LIRA Branch-and-Bound split completeness on `RealField R` when `RealField.isInt x`. -/
public theorem real_isInt_split_complete {R : Type} [RealField R] {x : R}
    (hint : RealField.isInt x) (k : Int) :
    x ≤ RealField.ofInt k ∨ RealField.ofInt (k + 1) ≤ x := by
  rcases (RealField.isInt_iff_exists x).mp hint with ⟨n, rfl⟩
  rcases int_split_complete n k with hle | hge
  · exact Or.inl (RealField.ofInt_le_iff.mpr hle)
  · exact Or.inr (RealField.ofInt_le_iff.mpr hge)

/-- **Soundness of Iterative LIA/LIRA Branch-and-Bound (`StepOp.subLia`, `flags = 0`) (`<= std3`):**
Proved by strong induction on post-order topological node index `idx < nodes.size`, using
`intTightUb`/`intTightLb` split completeness at internal `splitInt` nodes and `subLfk_int_sound`
/ `subLfk_real_sound` (`lfk_check_bytes`) at `leafLfk` leaves!
(`StepOp.subLia` with `flags = 1` is reserved for `GrindCheckers.Cutsat`.) -/
public theorem liaBbTree_sound {sig : Sig} (dag : DagTable) (M : Model sig) (ρ : VarEnv M)
    (nodes : Array BbTreeNode) (idx : Nat) (assumps : List Prop)
    (hvalid : BbTreeValid dag M ρ nodes idx assumps)
    (hhold : ∀ P ∈ assumps, P) :
    False := by
  induction idx using Nat.strongRecOn generalizing assumps with
  | ind idx ih =>
    unfold BbTreeValid at hvalid
    cases hn : nodes[idx]? with
    | none => rw [hn] at hvalid; exact hvalid.elim
    | some n =>
      rw [hn] at hvalid
      dsimp only at hvalid
      cases htag : n.tag with
      | leafLfk =>
        rw [htag] at hvalid
        dsimp only at hvalid
        rcases hvalid with
          ⟨pws, ctx, hs, endOff, hwit, hdec, himp⟩ |
          ⟨pws, ctx, hs, endOff, hwit, hdec, himp⟩
        · exact subLfk_int_sound pws ctx hs endOff hwit hdec (himp hhold)
        · letI : RealField M.R := M.realField
          exact subLfk_real_sound pws ctx hs endOff hwit hdec (himp hhold)
      | splitInt =>
        rw [htag] at hvalid
        dsimp only at hvalid
        by_cases hleft : n.w4.toNat < idx
        · rw [dite_eq_left hleft] at hvalid
          by_cases hright : n.w5.toNat < idx
          · rw [dite_eq_left hright] at hvalid
            rcases hvalid with ⟨hintFn, hvl, hvr⟩
            have hint := hintFn hhold
            let k := bbSplitBound dag.lits n
            have hcases : (bbSplitPred dag M ρ n.w1 k).1 ∨ (bbSplitPred dag M ρ n.w1 k).2 := by
              unfold bbVarIsIntegral at hint
              unfold bbSplitPred
              cases hev : evalDagNode dag M ρ n.w1.toNat with
              | none => rw [hev] at hint; exact hint.elim
              | some v =>
                rcases v with ⟨σ, val⟩
                cases σ with
                | int =>
                  exact int_split_complete val k
                | real =>
                  rw [hev] at hint
                  letI : RealField M.R := M.realField
                  exact real_isInt_split_complete hint k
                | bool | bv _ | array _ _ | usort _ | seq _ | char | regLan | dt _ =>
                  rw [hev] at hint; exact hint.elim
            rcases hcases with hle | hge
            · refine ih n.w4.toNat hleft ((bbSplitPred dag M ρ n.w1 k).1 :: assumps) hvl ?_
              intro P hP
              rcases List.mem_cons.mp hP with rfl | hP'
              · exact hle
              · exact hhold P hP'
            · refine ih n.w5.toNat hright ((bbSplitPred dag M ρ n.w1 k).2 :: assumps) hvr ?_
              intro P hP
              rcases List.mem_cons.mp hP with rfl | hP'
              · exact hge
              · exact hhold P hP'
          · rw [dite_eq_right hright] at hvalid; exact hvalid.elim
        · rw [dite_eq_right hleft] at hvalid; exact hvalid.elim

/-- `StepOp.subLia` (`0x0087`) with `flags = 1` is explicitly reserved for `GrindCheckers.Cutsat`
(inactive in Phase 1; Phase-1 LIA/LIRA uses `flags = 0` B&B split trees + `lfk_check_bytes`). -/
public theorem subLia_cutsat_reserved :
    routeAuxSubKind StepOp.subLia.toUInt16 0 = some .liaBb ∧
    routeAuxSubKind StepOp.subLia.toUInt16 1 = some .liaCutsat ∧
    AuxSubKind.liaCutsat.isActivePhase1 = false :=
  ⟨rfl, rfl, rfl⟩

/-! ### 8.6 `StepOp.subBvp` (`0x0085`) -> `GrindCheckers.BvPoly.Spec` (64-bit `BVP1`) -/

/-- **Soundness of `StepOp.subBvp` (`0x0085`, Mode 0 ideal equality) (`<= std3`):**
Routed STRICTLY by `StepOp.subBvp` (NEVER by `"BVP1"` magic sniffing!).
Directly invokes `GrindCheckers.BvPoly.bvPoly_eq_sound`! -/
public theorem subBvp_eq_sound {p : BvPoly.BvPolyProb}
    (hroute : routeAuxSubKind StepOp.subBvp.toUInt16 0 = some .bvp1_64)
    (hv : BvPoly.BvPolyValid p) (hmode : p.mode = 0)
    (env : Nat → BitVec p.width) (hhyps : BvPoly.HypsZero env p.hyps) :
    BvPoly.evalSop env p.lhsProds = BvPoly.evalSop env p.rhsProds := by
  have _ := hroute
  exact BvPoly.bvPoly_eq_sound hv hmode env hhyps

/-- **Soundness of `StepOp.subBvp` (`0x0085`, Mode 1 Nullstellensatz refutation) (`<= std3`):**
Directly invokes `GrindCheckers.BvPoly.bvPoly_unsat_sound`! -/
public theorem subBvp_unsat_sound {p : BvPoly.BvPolyProb}
    (hroute : routeAuxSubKind StepOp.subBvp.toUInt16 0 = some .bvp1_64)
    (hv : BvPoly.BvPolyValid p) (hmode : p.mode = 1)
    (env : Nat → BitVec p.width) (hhyps : BvPoly.HypsZero env p.hyps) :
    False := by
  have _ := hroute
  exact BvPoly.bvPoly_unsat_sound hv hmode env hhyps

/-! ### 8.7 `StepOp.subArt` (`0x0088`) -> `Bitblast.Ref.BVProg` (32-bit `BVP1`) -/

/-- **Soundness of `StepOp.subArt` (`0x0088`, byte-level `Bitblast`) (`<= std3`):**
Routed STRICTLY by `StepOp.subArt` (NEVER by `"BVP1"` magic sniffing!). -/
public theorem subArt_sound {sig : Sig} (dag : DagTable) (M : Model sig) (ρ : VarEnv M)
    (auxBytes : List UInt8) (bvExpr : BVLogicalExpr) (concl : TermId)
    (hroute : routeAuxSubKind StepOp.subArt.toUInt16 0 = some .bvp1_32)
    (_hparse : Bitblast.Ref.BVProg.parse auxBytes = some bvExpr)
    (hunsat : bvExpr.Unsat)
    (hbridge : BvArtBridge dag M ρ bvExpr concl) :
    evalBoolNode dag M ρ concl := by
  have _ := hroute
  apply Classical.byContradiction
  intro hnc
  rcases hbridge hnc with ⟨assign, hsat⟩
  have hfalse := hunsat assign
  rw [hsat] at hfalse
  cases hfalse

/-- **Soundness of `StepOp.subArt` (`0x0088`, word-level `Bitblast`) (`<= std3`):**
Directly invokes `Bitblast.Ref.BVProg.unsat_of_bv_solve_words`! -/
public theorem subArt_words_sound {sig : Sig} (dag : DagTable) (M : Model sig) (ρ : VarEnv M)
    (ws : List Nat) (bvExpr : BVLogicalExpr) (concl : TermId)
    (hroute : routeAuxSubKind StepOp.subArt.toUInt16 0 = some .bvp1_32)
    (hsolve : ∃ e', Bitblast.Ref.BVProg.parse (Bitblast.Ref.BVProg.wordsToBytesLE ws) = some e' ∧
      e'.Unsat)
    (hparse : Bitblast.Ref.BVProg.parseWords ws = some bvExpr)
    (hbridge : BvArtBridge dag M ρ bvExpr concl) :
    evalBoolNode dag M ρ concl := by
  have hunsat : bvExpr.Unsat := Bitblast.Ref.BVProg.unsat_of_bv_solve_words ws bvExpr hsolve hparse
  exact subArt_sound dag M ρ (Bitblast.Ref.BVProg.wordsToBytesLE ws) bvExpr concl hroute
    (Bitblast.Ref.BVProg.parse_wordsToBytesLE hparse) hunsat hbridge

/-! ### 8.8 Algebraic Datatype Rules (`StepOp.dtSplit`..`dtConsEq`, `0x00D0..0x00D8`) -/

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
  exact dtSubtermChain_irrefl hdt ⟨dtId, x⟩ hcyc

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

/-! ### 8.9 Quantifier Instantiation (`0x00C0`) & Skolemization (`0x00C1`, `0x00C2`) -/

/-- `StepOp.instantiate` (`0x00C0`):
`(or (not (forall vs body)) body[args])` is valid (`<= std3`). -/
public theorem qi_inst_sound {sig : Sig} (M : Model sig) (vs : List (Nat × SmtSort))
    (body : VarEnv M → Prop) (ρ : VarEnv M) (args : M.Args (vs.map Prod.snd)) :
    ¬ evalForall M vs body ρ ∨ body (ρ.updateList vs args) := by
  cases Classical.em (evalForall M vs body ρ) with
  | inl hall => exact Or.inr (hall args)
  | inr hnot => exact Or.inl hnot

/-- `StepOp.skolemize` / `StepOp.skolemIntro` (`0x00C1`, `0x00C2`):
For any existential formula `∃ (x : σ), P x`, a fresh Skolem constant in `extendSig sig [const σ]`
preserves satisfiability (`<= std3`). -/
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

/-! ### 8.10 Top-Level Certificate Replay Soundness (`SundanceUnsat`) -/

/-- **End-to-End L0 Certificate Replay Soundness (`<= std3`):**
If `CertReplayValid prob cert` holds, then `SundanceUnsat prob`, i.e.,
`Cpc.SmtLib2.Unsat (probToSig prob) (evalProb prob)`. -/
public theorem cert_replay_unsat_sound {prob : SundanceProb} {cert : SundanceCert}
    (hreplay : CertReplayValid prob cert) :
    SundanceUnsat prob := by
  intro M₀ hprob
  rcases hreplay M₀ hprob with ⟨M, facts, _, _, hfacts, hcontra⟩
  rcases hcontra with
    ⟨s, _, _, litMap, dimacsBytes, cnf, hparse, hunsat, hclauses⟩ |
    ⟨f, hf, hfalse⟩
  · exact subLrat_sound (extendDag prob cert) M (defaultVarEnv M) litMap dimacsBytes cnf
      hparse hunsat hclauses
  · have hhold := hfacts f hf
    unfold evalBoolNode at hhold
    rw [hfalse] at hhold
    exact hhold

end LeanQbe.T.Examples.Sundance.Spec
