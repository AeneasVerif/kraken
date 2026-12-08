/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Sundance.Proofs.Lib.WireCert
import Init.Omega

/-!
# Typed DAG Evaluation, Operator Inversion & Clause/Tseitin Bridges (`Sundance.Proofs.Lib.DagEval`)

Pure `<= std3` semantic library connecting `sc_check_prob_typed` / `sc_check_node_typed_one`
directly to `Sundance.Spec.SmtExt.evalDagNode` and `Sundance.Spec.StepSound`:
1. `ProbNodeTyped` / `ProbTypedUpTo` / `ProbTyped` matching `sc_check_node_typed_one` 1-to-1.
2. `evalDagNode_of_probTyped`: every typed node evaluates to `some ⟨σ, v⟩` with resolved sort `σ`.
3. Operator inversion lemmas for Bool, Eq/Distinct, ITE, Int, Real, BV, DT tester, SymRef/SymApp,
   and Quantifiers (`forallOp`/`existsOp`).
4. Generic `OR`/`AND` clause-chain lemmas shared across `sc_justify_eq`, `sc_justify_lfk_hyp`,
   `sc_bv_justify_hyp`, `sc_bv_justify_goal`, and `sc_lrat_formula_entails_cl`.
5. Tseitin CNF soundness bridges (`tseitin_2lit_sound`, `tseitin_3lit_sound`, `tseitin_nary_sound`,
   `tseitin_andPos_proj_sound`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Sundance.Proofs.Lib

open LeanQbe.T
open LeanQbe.T.Examples.Cpc.SmtLib2
open LeanQbe.T.Examples.Cpc.SmtLib2.Ops
open LeanQbe.T.Examples.Cpc.Wire
open LeanQbe.T.Examples.Sundance.Ref
open LeanQbe.T.Examples.Sundance.Spec
open LeanQbe.T.Examples.Sundance.Spec.Check

@[expose] public section

/-! ## 1. `ProbNodeTyped` Matching `sc_check_node_typed_one` 1-to-1 -/

/-- Convenience: `SortKind` of `prob.sorts[sid]?` (defaults to `.bool` only if OOB). -/
def probSortKind (prob : SundanceProb) (sid : Nat) : Option SortKind :=
  (prob.sorts[sid]?).map SortRec.kind

/-- Convenience: `sortId` of `prob.nodes[tid]?`. -/
def probNodeSortId (prob : SundanceProb) (tid : Nat) : Option Nat :=
  (prob.nodes[tid]?).map (fun n => n.sortId.toNat)

/-- Exact typing condition verified by `sc_check_node_typed_one(prob_ptr, i, ...)`. -/
def ProbNodeTyped (prob : SundanceProb) (i : Nat) : Prop :=
  ∃ n : NodeRec, prob.nodes[i]? = some n ∧
    ∃ sr : SortRec, prob.sorts[n.sortId.toNat]? = some sr ∧
      match n.ar with
      | .inline0 =>
        (n.op = NodeOp.boolTrue.toUInt16 ∨ n.op = NodeOp.boolFalse.toUInt16) ∧
          sr.kind = .bool ∧ n.a0 = 0 ∧ n.a1 = 0
      | .symRef =>
        n.op = NodeOp.symRef.toUInt16 ∧ n.a1 = 0 ∧
        ∃ sym : SymRec, prob.syms[n.a0.toNat]? = some sym ∧
          sym.arity = 0 ∧ sym.retSort = n.sortId
      | .literal =>
        n.a0.toNat + n.a1.toNat ≤ prob.lits.size ∧
        ((n.op = NodeOp.intPos.toUInt16 ∧ sr.kind = .int) ∨
         (n.op = NodeOp.intNeg.toUInt16 ∧ sr.kind = .int ∧
            0 < decodeLimbsNat prob.lits n.a0.toNat n.a1.toNat) ∨
         (n.op = NodeOp.bvLit.toUInt16 ∧ sr.kind = .bv) ∨
         (n.op = NodeOp.realLit.toUInt16 ∧ sr.kind = .real ∧
            (limbsToRat?
              (prob.lits.extract n.a0.toNat (n.a0.toNat + n.a1.toNat)).toList).isSome = true))
      | .inline1 =>
        ∃ c0 : NodeRec, prob.nodes[n.a0.toNat]? = some c0 ∧
        ∃ sk0 : SortRec, prob.sorts[c0.sortId.toNat]? = some sk0 ∧
          ((n.op = NodeOp.not.toUInt16 ∧ sk0.kind = .bool ∧ sr.kind = .bool) ∨
           (n.op = NodeOp.intNegOp.toUInt16 ∧ sk0.kind = .int ∧ sr.kind = .int) ∨
           (n.op = NodeOp.realNegOp.toUInt16 ∧ sk0.kind = .real ∧ sr.kind = .real) ∨
           (n.op = NodeOp.bvneg.toUInt16 ∧ sk0.kind = .bv ∧ c0.sortId = n.sortId) ∨
           (n.op = NodeOp.dtTester.toUInt16 ∧ sk0.kind = .dt ∧ sr.kind = .bool ∧
             ∃ dsym : SymRec, prob.syms[n.a1.toNat]? = some dsym ∧
               dsym.retSort.toNat < prob.sorts.size ∧
               dsym.argPoolOff.toNat + dsym.arity.toNat ≤ prob.pool.size ∧
               ∀ k < dsym.arity.toNat, ∃ asid, prob.pool[dsym.argPoolOff.toNat + k]? = some asid ∧
                 asid.toNat < prob.sorts.size))
      | .inline2 =>
        ∃ c0 c1 : NodeRec, prob.nodes[n.a0.toNat]? = some c0 ∧ prob.nodes[n.a1.toNat]? = some c1 ∧
        ∃ sk0 sk1 : SortRec, prob.sorts[c0.sortId.toNat]? = some sk0 ∧
          prob.sorts[c1.sortId.toNat]? = some sk1 ∧
          (((n.op = NodeOp.and.toUInt16 ∨ n.op = NodeOp.or.toUInt16 ∨
             n.op = NodeOp.xor.toUInt16 ∨ n.op = NodeOp.implies.toUInt16) ∧
            sk0.kind = .bool ∧ sk1.kind = .bool ∧ sr.kind = .bool) ∨
           ((n.op = NodeOp.eq.toUInt16 ∨ n.op = NodeOp.distinct.toUInt16) ∧
            c0.sortId = c1.sortId ∧ sr.kind = .bool) ∨
           ((n.op = NodeOp.intAdd.toUInt16 ∨ n.op = NodeOp.intSub.toUInt16 ∨
             n.op = NodeOp.intMul.toUInt16) ∧
            sk0.kind = .int ∧ sk1.kind = .int ∧ sr.kind = .int) ∨
           ((n.op = NodeOp.intLe.toUInt16 ∨ n.op = NodeOp.intLt.toUInt16 ∨
             n.op = NodeOp.intGe.toUInt16 ∨ n.op = NodeOp.intGt.toUInt16) ∧
            sk0.kind = .int ∧ sk1.kind = .int ∧ sr.kind = .bool) ∨
           ((n.op = NodeOp.realAdd.toUInt16 ∨ n.op = NodeOp.realSub.toUInt16 ∨
             n.op = NodeOp.realMul.toUInt16) ∧
            sk0.kind = .real ∧ sk1.kind = .real ∧ sr.kind = .real) ∨
           ((n.op = NodeOp.realLe.toUInt16 ∨ n.op = NodeOp.realLt.toUInt16 ∨
             n.op = NodeOp.realGe.toUInt16 ∨ n.op = NodeOp.realGt.toUInt16) ∧
            sk0.kind = .real ∧ sk1.kind = .real ∧ sr.kind = .bool) ∨
           ((n.op = NodeOp.bvadd.toUInt16 ∨ n.op = NodeOp.bvsub.toUInt16 ∨
             n.op = NodeOp.bvmul.toUInt16) ∧
            sk0.kind = .bv ∧ c0.sortId = c1.sortId ∧ c0.sortId = n.sortId))
      | .pooled =>
        n.a0.toNat + n.a1.toNat ≤ prob.pool.size ∧
        (((n.op = NodeOp.forallOp.toUInt16 ∨ n.op = NodeOp.existsOp.toUInt16) ∧
            2 ≤ n.a1.toNat ∧ sr.kind = .bool ∧
            ∀ k < n.a1.toNat - 1, ∃ vtid, prob.pool[n.a0.toNat + k]? = some vtid ∧
              ∃ vn, prob.nodes[vtid.toNat]? = some vn ∧
                vn.ar = .symRef ∧ vn.op = NodeOp.symRef.toUInt16 ∧ vn.a1 = 0 ∧
                ∃ srec, prob.syms[vn.a0.toNat]? = some srec ∧
                  srec.kind = .varSym ∧ srec.arity = 0 ∧ srec.retSort = vn.sortId) ∨
         (n.op = NodeOp.ite.toUInt16 ∧ n.a1.toNat = 3 ∧
            ∃ p0 p1 p2, prob.pool[n.a0.toNat]? = some p0 ∧
              prob.pool[n.a0.toNat + 1]? = some p1 ∧ prob.pool[n.a0.toNat + 2]? = some p2 ∧
            ∃ c0 c1 c2, prob.nodes[p0.toNat]? = some c0 ∧
              prob.nodes[p1.toNat]? = some c1 ∧ prob.nodes[p2.toNat]? = some c2 ∧
            ∃ sk0, prob.sorts[c0.sortId.toNat]? = some sk0 ∧
              sk0.kind = .bool ∧ c1.sortId = n.sortId ∧ c2.sortId = n.sortId) ∨
         ((n.op = NodeOp.and.toUInt16 ∨ n.op = NodeOp.or.toUInt16 ∨ n.op = NodeOp.xor.toUInt16) ∧
            sr.kind = .bool ∧
            ∀ k < n.a1.toNat, ∃ pk, prob.pool[n.a0.toNat + k]? = some pk ∧
              ∃ ck, prob.nodes[pk.toNat]? = some ck ∧
              ∃ sk, prob.sorts[ck.sortId.toNat]? = some sk ∧ sk.kind = .bool) ∨
         (n.op = NodeOp.intAdd.toUInt16 ∧ sr.kind = .int ∧
            ∀ k < n.a1.toNat, ∃ pk, prob.pool[n.a0.toNat + k]? = some pk ∧
              ∃ ck, prob.nodes[pk.toNat]? = some ck ∧
              ∃ sk, prob.sorts[ck.sortId.toNat]? = some sk ∧ sk.kind = .int) ∨
         (n.op = NodeOp.realAdd.toUInt16 ∧ sr.kind = .real ∧
            ∀ k < n.a1.toNat, ∃ pk, prob.pool[n.a0.toNat + k]? = some pk ∧
              ∃ ck, prob.nodes[pk.toNat]? = some ck ∧
              ∃ sk, prob.sorts[ck.sortId.toNat]? = some sk ∧ sk.kind = .real))
      | .symApp =>
        1 ≤ n.a1.toNat ∧ n.a0.toNat + n.a1.toNat ≤ prob.pool.size ∧
        ∃ symId, prob.pool[n.a0.toNat]? = some symId ∧
        ∃ sym, prob.syms[symId.toNat]? = some sym ∧
          sym.arity.toNat = n.a1.toNat - 1 ∧ sym.retSort = n.sortId ∧
          sym.argPoolOff.toNat + sym.arity.toNat ≤ prob.pool.size ∧
          ∀ k < sym.arity.toNat,
            ∃ cid, prob.pool[n.a0.toNat + 1 + k]? = some cid ∧
            ∃ cn, prob.nodes[cid.toNat]? = some cn ∧
            prob.pool[sym.argPoolOff.toNat + k]? = some cn.sortId

/-- All nodes `0 ..< upto` in `prob` satisfy `ProbNodeTyped`. -/
def ProbTypedUpTo (prob : SundanceProb) (upto : Nat) : Prop :=
  upto ≤ prob.nodes.size ∧ ∀ i < upto, ProbNodeTyped prob i

/-- All nodes in `prob` satisfy `ProbNodeTyped` (postcondition of `sc_check_prob_typed`). -/
def ProbTyped (prob : SundanceProb) : Prop :=
  ProbTypedUpTo prob prob.nodes.size

end -- @[expose] public section

public section

/-! ## 2. Sort Resolution & Fundamental `evalDagNode_of_probTyped` Theorem -/

theorem resolveSort_kind_bool {sorts : Array SortRec} {id : Nat} {r : SortRec}
    (hr : sorts[id]? = some r) (hk : r.kind = .bool) :
    resolveSort sorts id = some .bool := by
  conv => lhs; unfold resolveSort
  simp [hr, hk]

theorem resolveSort_kind_int {sorts : Array SortRec} {id : Nat} {r : SortRec}
    (hr : sorts[id]? = some r) (hk : r.kind = .int) :
    resolveSort sorts id = some .int := by
  conv => lhs; unfold resolveSort
  simp [hr, hk]

theorem resolveSort_kind_real {sorts : Array SortRec} {id : Nat} {r : SortRec}
    (hr : sorts[id]? = some r) (hk : r.kind = .real) :
    resolveSort sorts id = some .real := by
  conv => lhs; unfold resolveSort
  simp [hr, hk]

theorem resolveSort_kind_bv {sorts : Array SortRec} {id : Nat} {r : SortRec}
    (hr : sorts[id]? = some r) (hk : r.kind = .bv) (hw : 0 < r.a.toNat) :
    resolveSort sorts id = some (.bv r.a.toNat) := by
  conv => lhs; unfold resolveSort
  simp [hr, hk, hw]

theorem resolveSort_kind_dt {sorts : Array SortRec} {id : Nat} {r : SortRec}
    (hr : sorts[id]? = some r) (hk : r.kind = .dt) :
    resolveSort sorts id = some (.dt r.a.toNat) := by
  conv => lhs; unfold resolveSort
  simp [hr, hk]

theorem resolveSort_of_dagWf {dag : DagTable} (hwf : DagWf dag) {sid : Nat}
    (hs : sid < dag.sorts.size) : ∃ σ, resolveSort dag.sorts sid = some σ ∧ σ.wf :=
  (hwf.1 sid hs).2

theorem resolveSort_bv_of_dagWf {prob : SundanceProb} (hwf : ProbDagWf prob) {sid : Nat}
    {r : SortRec} (hr : prob.sorts[sid]? = some r) (hk : r.kind = .bv) :
    0 < r.a.toNat ∧ resolveSort prob.sorts sid = some (.bv r.a.toNat) := by
  have hs : sid < prob.sorts.size := by
    cases Nat.lt_or_ge sid prob.sorts.size with
    | inl h => exact h
    | inr h => rw [Array.getElem?_eq_none h] at hr; cases hr
  obtain ⟨σ, hσ, _⟩ := (hwf.1.1 sid hs).2
  dsimp only [probToDag] at hσ
  unfold resolveSort at hσ
  simp only [hr, hk] at hσ
  by_cases hp : 0 < r.a.toNat
  · simp only [hp, ↓reduceIte, Option.some.injEq] at hσ
    exact ⟨hp, resolveSort_kind_bv hr hk hp⟩
  · simp only [hp, ↓reduceIte] at hσ; cases hσ

theorem evalDagNode_pooled_other {sig : Sig} (dag : DagTable) (M : Model sig) (ρ : VarEnv M)
    {i : Nat} {n : NodeRec} {op : NodeOp} {resSort : SmtSort}
    (hn : dag.nodes[i]? = some n) (hop : NodeOp.ofUInt16? n.op = some op)
    (hs : resolveSort dag.sorts n.sortId.toNat = some resSort) (har : n.ar = .pooled)
    (hpb : n.a0.toNat + n.a1.toNat ≤ dag.pool.size)
    (h1 : op ≠ .forallOp) (h2 : op ≠ .existsOp) :
    evalDagNode dag M ρ i =
      evalPooledOp dag M op resSort
        ((dag.pool.extract n.a0.toNat (n.a0.toNat + n.a1.toNat)).toList.map UInt32.toNat)
        ((dag.pool.extract n.a0.toNat (n.a0.toNat + n.a1.toNat)).toList.map fun cid =>
          if _ : cid.toNat < i then evalDagNode dag M ρ cid.toNat else none) := by
  conv => lhs; unfold evalDagNode
  simp only [hn, hop, hs, har, hpb, ↓reduceIte]

theorem evalDagNode_forall {sig : Sig} (dag : DagTable) (M : Model sig) (ρ : VarEnv M)
    {i : Nat} {n : NodeRec} {vs : List (Nat × SmtSort)}
    (hn : dag.nodes[i]? = some n) (hop : NodeOp.ofUInt16? n.op = some .forallOp)
    (hs : resolveSort dag.sorts n.sortId.toNat = some .bool) (har : n.ar = .pooled)
    (hpb : n.a0.toNat + n.a1.toNat ≤ dag.pool.size)
    (hge2 : 2 ≤ n.a1.toNat)
    (hbody : (dag.pool[n.a0.toNat + (n.a1.toNat - 1)]?.getD 0).toNat < i)
    (hvs : decodeBinderVars dag n.a0.toNat (n.a1.toNat - 1) = some vs) :
    evalDagNode dag M ρ i =
      some ⟨.bool, evalForall M vs (fun ρ' =>
        match evalDagNode dag M ρ' (dag.pool[n.a0.toNat + (n.a1.toNat - 1)]?.getD 0).toNat with
        | some ⟨.bool, p⟩ => p
        | _ => False) ρ⟩ := by
  conv => lhs; unfold evalDagNode
  simp only [hn, hop, hs, har, hpb, hge2, ↓reduceIte]
  split
  · simp [hvs]; exact Iff.rfl
  · rename_i hnot; exact (hnot hbody).elim

theorem evalDagNode_exists {sig : Sig} (dag : DagTable) (M : Model sig) (ρ : VarEnv M)
    {i : Nat} {n : NodeRec} {vs : List (Nat × SmtSort)}
    (hn : dag.nodes[i]? = some n) (hop : NodeOp.ofUInt16? n.op = some .existsOp)
    (hs : resolveSort dag.sorts n.sortId.toNat = some .bool) (har : n.ar = .pooled)
    (hpb : n.a0.toNat + n.a1.toNat ≤ dag.pool.size)
    (hge2 : 2 ≤ n.a1.toNat)
    (hbody : (dag.pool[n.a0.toNat + (n.a1.toNat - 1)]?.getD 0).toNat < i)
    (hvs : decodeBinderVars dag n.a0.toNat (n.a1.toNat - 1) = some vs) :
    evalDagNode dag M ρ i =
      some ⟨.bool, evalExists M vs (fun ρ' =>
        match evalDagNode dag M ρ' (dag.pool[n.a0.toNat + (n.a1.toNat - 1)]?.getD 0).toNat with
        | some ⟨.bool, p⟩ => p
        | _ => False) ρ⟩ := by
  conv => lhs; unfold evalDagNode
  simp only [hn, hop, hs, har, hpb, hge2, ↓reduceIte]
  split
  · simp [hvs]; exact Iff.rfl
  · rename_i hnot; exact (hnot hbody).elim

theorem evalDagNode_symApp {sig : Sig} (dag : DagTable) (M : Model sig) (ρ : VarEnv M)
    {i : Nat} {n : NodeRec} {op : NodeOp} {resSort : SmtSort}
    (hn : dag.nodes[i]? = some n) (hop : NodeOp.ofUInt16? n.op = some op)
    (hs : resolveSort dag.sorts n.sortId.toNat = some resSort) (har : n.ar = .symApp)
    (hge : 1 ≤ n.a1.toNat) (hpb : n.a0.toNat + n.a1.toNat ≤ dag.pool.size) :
    evalDagNode dag M ρ i =
      evalSymApply M (dag.pool.getD n.a0.toNat 0).toNat
        ((dag.pool.extract (n.a0.toNat + 1) (n.a0.toNat + n.a1.toNat)).toList.map fun cid =>
          if _ : cid.toNat < i then evalDagNode dag M ρ cid.toNat else none) := by
  conv => lhs; unfold evalDagNode
  simp only [hn, hop, hs, har, hge, hpb, decide_true, Bool.and_self, ↓reduceIte]

theorem decodeBinderVars_of_valid {dag : DagTable} (hwf : DagWf dag)
    (off : Nat) :
    ∀ k, off + k ≤ dag.pool.size →
      (∀ j < k, ∃ vtid, dag.pool[off + j]? = some vtid ∧
        ∃ vn, dag.nodes[vtid.toNat]? = some vn ∧
          vn.ar = .symRef ∧ vn.op = NodeOp.symRef.toUInt16 ∧ vn.a1 = 0 ∧
          ∃ srec, dag.syms[vn.a0.toNat]? = some srec ∧
            srec.kind = .varSym ∧ srec.arity = 0 ∧ srec.retSort = vn.sortId) →
      ∃ vs : List (Nat × SmtSort), decodeBinderVars dag off k = some vs ∧
        ∃ (_ : vs.length = k),
        ∀ j (hj : j < k),
          ∃ vtid vn srec σ, dag.pool[off + j]? = some vtid ∧
            dag.nodes[vtid.toNat]? = some vn ∧
            dag.syms[vn.a0.toNat]? = some srec ∧
            resolveSort dag.sorts srec.retSort.toNat = some σ ∧
            vs[j]'(by omega) = (vn.a0.toNat, σ)
  | 0, _, _ => ⟨[], rfl, rfl, fun _ hj => by omega⟩
  | k + 1, hle, hall => by
    obtain ⟨v0, hv0, vn0, hvn0, har0, hop0, ha10, sr0, hsr0, hkind0, hsar0, hret0⟩ :=
      hall 0 (by omega)
    simp only [Nat.add_zero] at hv0
    have hvn0Lt : v0.toNat < dag.nodes.size := by
      cases Nat.lt_or_ge v0.toNat dag.nodes.size with
      | inl h => exact h
      | inr h => rw [Array.getElem?_eq_none h] at hvn0; cases hvn0
    have hrt0 : sr0.retSort.toNat < dag.sorts.size := by
      rw [hret0]; exact (hwf.2 v0.toNat hvn0Lt vn0 hvn0).2.1
    obtain ⟨σ0, hσ0, _⟩ := resolveSort_of_dagWf hwf hrt0
    obtain ⟨rest, hrest, hrlen, hrget⟩ := decodeBinderVars_of_valid hwf (off + 1) k (by omega)
      (fun j hj => by
        have := hall (j + 1) (by omega)
        rwa [show off + (j + 1) = off + 1 + j by omega] at this)
    refine ⟨(vn0.a0.toNat, σ0) :: rest, ?_, by simp [hrlen], ?_⟩
    · unfold decodeBinderVars
      rw [hret0] at hσ0
      simp only [Option.bind_eq_bind, hv0, hvn0, har0, hop0, NodeOp.ofUInt16?_toUInt16, ha10,
        hsr0, hkind0, hsar0, hret0, hσ0, hrest, Option.bind_some]
      simp; decide
    · intro j hj
      cases j with
      | zero => exact ⟨v0, vn0, sr0, σ0, by simpa using hv0, hvn0, hsr0, hσ0, rfl⟩
      | succ j' =>
        obtain ⟨vj, vnj, srj, σj, hvj, hvnj, hsrj, hσj, hgetj⟩ := hrget j' (by omega)
        exact ⟨vj, vnj, srj, σj, by rwa [show off + 1 + j' = off + (j' + 1) by omega] at hvj,
          hvnj, hsrj, hσj, hgetj⟩

theorem resolveSortList_of_valid {dag : DagTable} (hwf : DagWf dag)
    (off : Nat) :
    ∀ k, off + k ≤ dag.pool.size →
      (∀ j < k, ∃ sid, dag.pool[off + j]? = some sid ∧ sid.toNat < dag.sorts.size) →
      ∃ ss : List SmtSort, resolveSortList dag.sorts dag.pool off k = some ss ∧
        ∃ (_ : ss.length = k),
        ∀ j (hj : j < k), ∃ sid, dag.pool[off + j]? = some sid ∧
          resolveSort dag.sorts sid.toNat = some (ss[j]'(by omega))
  | 0, _, _ => ⟨[], rfl, rfl, fun _ hj => by omega⟩
  | k + 1, hle, hall => by
    obtain ⟨s0, hs0, hlt0⟩ := hall 0 (by omega)
    simp only [Nat.add_zero] at hs0
    obtain ⟨σ0, hσ0, _⟩ := resolveSort_of_dagWf hwf hlt0
    obtain ⟨rest, hrest, hrlen, hrget⟩ := resolveSortList_of_valid hwf (off + 1) k (by omega)
      (fun j hj => by
        have := hall (j + 1) (by omega)
        rwa [show off + (j + 1) = off + 1 + j by omega] at this)
    refine ⟨σ0 :: rest, ?_, by simp [hrlen], ?_⟩
    · unfold resolveSortList
      simp only [Option.bind_eq_bind, hs0, hσ0, hrest, Option.bind_some]
    · intro j hj
      cases j with
      | zero => exact ⟨s0, by simpa using hs0, hσ0⟩
      | succ j' =>
        obtain ⟨sj, hsj, hσj⟩ := hrget j' (by omega)
        exact ⟨sj, by rwa [show off + 1 + j' = off + (j' + 1) by omega] at hsj, hσj⟩

theorem mapM_castVal?_of_all {sig : Sig} {M : Model sig} (τ : SmtSort)
    (vals : List (Option (Σ σ : SmtSort, M.Val σ)))
    (h : ∀ v ∈ vals, ∃ x : M.Val τ, v = some ⟨τ, x⟩) :
    ∃ xs : List (M.Val τ), vals.mapM (castVal? τ) = some xs ∧
      ∃ (_ : xs.length = vals.length),
      ∀ k (hk : k < vals.length), vals[k] = some ⟨τ, xs[k]'(by omega)⟩ := by
  induction vals with
  | nil => exact ⟨[], rfl, rfl, fun _ hk => by simp at hk⟩
  | cons v vs ih =>
    obtain ⟨x, rfl⟩ := h v List.mem_cons_self
    obtain ⟨xs, hxs, hlen, hget⟩ := ih (fun w hw => h w (List.mem_cons_of_mem _ hw))
    refine ⟨x :: xs, ?_, by simp [hlen], ?_⟩
    · simp only [List.mapM_cons, castVal?, ↓reduceDIte, Option.bind_eq_bind, Option.bind_some, hxs]
      rfl
    · intro k hk
      cases k with
      | zero => rfl
      | succ j =>
        simpa [argsValGet] using hget j (by simpa using hk)

theorem buildArgsVal?_of_all {sig : Sig} {M : Model sig} :
    ∀ (dom : List SmtSort) (vals : List (Option (Σ σ : SmtSort, M.Val σ)))
      (hlen : dom.length = vals.length),
      (∀ k (hk : k < dom.length), ∃ x : M.Val (dom[k]), vals[k]'(by omega) = some ⟨dom[k], x⟩) →
      ∃ args : M.Args dom, buildArgsVal? dom vals = some args ∧
        ∀ k (hk : k < dom.length),
          vals[k]'(by omega) = some ⟨dom[k], argsValGet args ⟨k, hk⟩⟩
  | [], [], _, _ => ⟨.nil, rfl, fun _ hk => by simp at hk⟩
  | _ :: _, [], hlen, _ => by simp at hlen
  | [], _ :: _, hlen, _ => by simp at hlen
  | σ :: σs, v :: vs, hlen, hall => by
    obtain ⟨x, hx⟩ := hall 0 (by simp)
    simp only [List.getElem_cons_zero] at hx
    subst hx
    obtain ⟨xs, hxs, hget⟩ := buildArgsVal?_of_all σs vs (by simp at hlen; omega)
      (fun j hj => hall (j + 1) (by simpa using hj))
    refine ⟨.cons x xs, ?_, ?_⟩
    · simp only [buildArgsVal?, castVal?, ↓reduceDIte, Option.bind_eq_bind, Option.bind_some, hxs]
    · intro k hk
      cases k with
      | zero => rfl
      | succ j =>
        simpa [argsValGet] using hget j (by simpa using hk)

private theorem evalDagNode_of_probTyped_pooled {prob : SundanceProb} (hwf : ProbDagWf prob)
    {upto : Nat} (M : Model (probToSig prob)) (ρ : VarEnv M)
    {i : Nat} {n : NodeRec} {sr : SortRec} {σ : SmtSort}
    (hi : i < upto) (hn : prob.nodes[i]? = some n) (hsr : prob.sorts[n.sortId.toNat]? = some sr)
    (hσ : resolveSort prob.sorts n.sortId.toNat = some σ) (har : n.ar = .pooled)
    (hchLt : ∀ c ∈ dagNodeChildIds (probToDag prob) n, c < i)
    (ih : ∀ m < i, m < upto → ∃ n' σ' v', prob.nodes[m]? = some n' ∧
      resolveSort prob.sorts n'.sortId.toNat = some σ' ∧
      evalDagNode (probToDag prob) M ρ m = some ⟨σ', v'⟩)
    (hbody : n.a0.toNat + n.a1.toNat ≤ prob.pool.size ∧
      (((n.op = NodeOp.forallOp.toUInt16 ∨ n.op = NodeOp.existsOp.toUInt16) ∧
          2 ≤ n.a1.toNat ∧ sr.kind = .bool ∧
          ∀ k < n.a1.toNat - 1, ∃ vtid, prob.pool[n.a0.toNat + k]? = some vtid ∧
            ∃ vn, prob.nodes[vtid.toNat]? = some vn ∧
              vn.ar = .symRef ∧ vn.op = NodeOp.symRef.toUInt16 ∧ vn.a1 = 0 ∧
              ∃ srec, prob.syms[vn.a0.toNat]? = some srec ∧
                srec.kind = .varSym ∧ srec.arity = 0 ∧ srec.retSort = vn.sortId) ∨
       (n.op = NodeOp.ite.toUInt16 ∧ n.a1.toNat = 3 ∧
          ∃ p0 p1 p2, prob.pool[n.a0.toNat]? = some p0 ∧
            prob.pool[n.a0.toNat + 1]? = some p1 ∧ prob.pool[n.a0.toNat + 2]? = some p2 ∧
          ∃ c0 c1 c2, prob.nodes[p0.toNat]? = some c0 ∧
            prob.nodes[p1.toNat]? = some c1 ∧ prob.nodes[p2.toNat]? = some c2 ∧
          ∃ sk0, prob.sorts[c0.sortId.toNat]? = some sk0 ∧
            sk0.kind = .bool ∧ c1.sortId = n.sortId ∧ c2.sortId = n.sortId) ∨
       ((n.op = NodeOp.and.toUInt16 ∨ n.op = NodeOp.or.toUInt16 ∨ n.op = NodeOp.xor.toUInt16) ∧
          sr.kind = .bool ∧
          ∀ k < n.a1.toNat, ∃ pk, prob.pool[n.a0.toNat + k]? = some pk ∧
            ∃ ck, prob.nodes[pk.toNat]? = some ck ∧
            ∃ sk, prob.sorts[ck.sortId.toNat]? = some sk ∧ sk.kind = .bool) ∨
       (n.op = NodeOp.intAdd.toUInt16 ∧ sr.kind = .int ∧
          ∀ k < n.a1.toNat, ∃ pk, prob.pool[n.a0.toNat + k]? = some pk ∧
            ∃ ck, prob.nodes[pk.toNat]? = some ck ∧
            ∃ sk, prob.sorts[ck.sortId.toNat]? = some sk ∧ sk.kind = .int) ∨
       (n.op = NodeOp.realAdd.toUInt16 ∧ sr.kind = .real ∧
          ∀ k < n.a1.toNat, ∃ pk, prob.pool[n.a0.toNat + k]? = some pk ∧
            ∃ ck, prob.nodes[pk.toNat]? = some ck ∧
            ∃ sk, prob.sorts[ck.sortId.toNat]? = some sk ∧ sk.kind = .real))) :
    ∃ n' σ' v', prob.nodes[i]? = some n' ∧
      resolveSort prob.sorts n'.sortId.toNat = some σ' ∧
      evalDagNode (probToDag prob) M ρ i = some ⟨σ', v'⟩ := by
  obtain ⟨hpLe, hcases⟩ := hbody
  rcases hcases with ⟨hq, hge2, hbool, hvars⟩ |
    ⟨hite, ha3, p0, p1, p2, hp0, hp1, hp2, c0, c1, c2, hc0, hc1, hc2, sk0, hsk0, hb0, hs1, hs2⟩ |
    ⟨hbop, hbool, hall⟩ | ⟨hiop, hint, hall⟩ | ⟨hrop, hreal, hall⟩
  · have hσb : σ = .bool := by
      have := resolveSort_kind_bool hsr hbool; rw [hσ, Option.some.injEq] at this; exact this
    subst hσb
    obtain ⟨vs, hvs, _, _⟩ := decodeBinderVars_of_valid hwf.1 n.a0.toNat (n.a1.toNat - 1)
      (by dsimp only [probToDag]; omega) hvars
    have hbodyLt : ((probToDag prob).pool[n.a0.toNat + (n.a1.toNat - 1)]?.getD 0).toNat < i := by
      have hidxP : n.a0.toNat + (n.a1.toNat - 1) < prob.pool.size := by omega
      have hmem : (prob.pool[n.a0.toNat + (n.a1.toNat - 1)]).toNat ∈
          dagNodeChildIds (probToDag prob) n := by
        unfold dagNodeChildIds; rw [har]; simp only [probToDag, List.mem_map]
        refine ⟨prob.pool[n.a0.toNat + (n.a1.toNat - 1)], Array.mem_toList_iff.mpr ?_, rfl⟩
        rw [Array.mem_iff_getElem]
        exact ⟨n.a1.toNat - 1, by simp; omega, by simp [Array.getElem_extract]⟩
      have hlt := hchLt _ hmem
      simpa [probToDag, hidxP] using hlt
    rcases hq with h1 | h1
    · exact ⟨n, .bool, _, hn, hσ,
        evalDagNode_forall (probToDag prob) M ρ hn
          (by rw [h1]; exact NodeOp.ofUInt16?_toUInt16 _) hσ har hpLe hge2 hbodyLt hvs⟩
    · exact ⟨n, .bool, _, hn, hσ,
        evalDagNode_exists (probToDag prob) M ρ hn
          (by rw [h1]; exact NodeOp.ofUInt16?_toUInt16 _) hσ har hpLe hge2 hbodyLt hvs⟩
  · have hex : (prob.pool.extract n.a0.toNat (n.a0.toNat + n.a1.toNat)).toList =
        [p0, p1, p2] := by
      rw [ha3]
      have h0 : n.a0.toNat < prob.pool.size := by omega
      have h1 : n.a0.toNat + 1 < prob.pool.size := by omega
      have h2 : n.a0.toNat + 2 < prob.pool.size := by omega
      rw [Array.getElem?_eq_getElem h0, Option.some.injEq] at hp0
      rw [Array.getElem?_eq_getElem h1, Option.some.injEq] at hp1
      rw [Array.getElem?_eq_getElem h2, Option.some.injEq] at hp2
      apply List.ext_getElem (by simp; omega)
      intro k hk1 hk2
      have hk3 : k < 3 := by simpa using hk2
      simp only [Array.getElem_toList, Array.getElem_extract]
      match k with
      | 0 => simpa using hp0
      | 1 => simpa using hp1
      | 2 => simpa using hp2
    have hlt3 : p0.toNat < i ∧ p1.toNat < i ∧ p2.toNat < i := by
      have hch : ∀ cid ∈ [p0, p1, p2], cid.toNat < i := by
        intro cid hcid
        apply hchLt cid.toNat
        unfold dagNodeChildIds; rw [har]
        simp only [probToDag, hex, List.mem_map]; exact ⟨cid, hcid, rfl⟩
      exact ⟨hch p0 (by simp), hch p1 (by simp), hch p2 (by simp)⟩
    obtain ⟨c0', σ0, v0, hc0', hσ0, hev0⟩ := ih p0.toNat hlt3.1 (by omega)
    obtain ⟨c1', σ1, v1, hc1', hσ1, hev1⟩ := ih p1.toNat hlt3.2.1 (by omega)
    obtain ⟨c2', σ2, v2, hc2', hσ2, hev2⟩ := ih p2.toNat hlt3.2.2 (by omega)
    rw [hc0, Option.some.injEq] at hc0'; subst hc0'
    rw [hc1, Option.some.injEq] at hc1'; subst hc1'
    rw [hc2, Option.some.injEq] at hc2'; subst hc2'
    have hσ0Eq : σ0 = .bool := by
      have := resolveSort_kind_bool hsk0 hb0; rw [hσ0, Option.some.injEq] at this; exact this
    have hσ1Eq : σ1 = σ := by rw [hs1, hσ, Option.some.injEq] at hσ1; exact hσ1.symm
    have hσ2Eq : σ2 = σ := by rw [hs2, hσ, Option.some.injEq] at hσ2; exact hσ2.symm
    subst σ0; subst σ1; subst σ2
    refine ⟨n, σ, Core.smtIte v0 v1 v2, hn, hσ, ?_⟩
    rw [evalDagNode_pooled_other (probToDag prob) M ρ hn
      (by rw [hite]; exact NodeOp.ofUInt16?_toUInt16 _) hσ har hpLe (by decide) (by decide)]
    change evalPooledOp (probToDag prob) M .ite σ
      ((prob.pool.extract n.a0.toNat (n.a0.toNat + n.a1.toNat)).toList.map UInt32.toNat)
      ((prob.pool.extract n.a0.toNat (n.a0.toNat + n.a1.toNat)).toList.map _) = _
    rw [hex]
    simp only [List.map_cons, List.map_nil, hlt3.1, hlt3.2.1, hlt3.2.2, ↓reduceDIte,
      hev0, hev1, hev2, evalPooledOp]
  · have hσb : σ = .bool := by
      have := resolveSort_kind_bool hsr hbool; rw [hσ, Option.some.injEq] at this; exact this
    subst hσb
    let vals := (prob.pool.extract n.a0.toNat (n.a0.toNat + n.a1.toNat)).toList.map fun cid =>
      if _ : cid.toNat < i then evalDagNode (probToDag prob) M ρ cid.toNat else none
    have hids : ∀ cid ∈ (prob.pool.extract n.a0.toNat (n.a0.toNat + n.a1.toNat)).toList,
        ∃ x : M.Val .bool,
          (if _ : cid.toNat < i then evalDagNode (probToDag prob) M ρ cid.toNat else none) =
          some ⟨.bool, x⟩ := by
      intro cid hcid
      rw [Array.mem_toList_iff] at hcid
      obtain ⟨k, hk, rfl⟩ := Array.mem_iff_getElem.mp hcid
      have hkLt : k < n.a1.toNat := by simp only [Array.size_extract] at hk; omega
      obtain ⟨pk, hpk, ck, hck, sk, hsk, hkb⟩ := hall k hkLt
      have hpkEq : (prob.pool.extract n.a0.toNat (n.a0.toNat + n.a1.toNat))[k] = pk := by
        rw [Array.getElem_extract]
        have hltP : n.a0.toNat + k < prob.pool.size := by omega
        rw [Array.getElem?_eq_getElem hltP, Option.some.injEq] at hpk; exact hpk
      rw [hpkEq]
      have hltI : pk.toNat < i := by
        apply hchLt pk.toNat
        unfold dagNodeChildIds; rw [har]; simp only [probToDag, List.mem_map]
        exact ⟨pk, hpkEq ▸ Array.mem_toList_iff.mpr (Array.getElem_mem hk), rfl⟩
      obtain ⟨ck', σk, vk, hck', hσk, hevk⟩ := ih pk.toNat hltI (by omega)
      rw [hck, Option.some.injEq] at hck'; subst hck'
      have : σk = .bool := by
        have := resolveSort_kind_bool hsk hkb; rw [hσk, Option.some.injEq] at this; exact this
      subst this
      exact ⟨vk, by simp [hltI, hevk]⟩
    obtain ⟨xs, hxs, _, _⟩ := mapM_castVal?_of_all .bool vals (fun v hv => by
      simp only [vals, List.mem_map] at hv
      obtain ⟨cid, hcid, rfl⟩ := hv; exact hids cid hcid)
    rcases hbop with h1 | h1 | h1
    · refine ⟨n, .bool, Core.smtAndN xs, hn, hσ, ?_⟩
      rw [evalDagNode_pooled_other (probToDag prob) M ρ hn
        (by rw [h1]; exact NodeOp.ofUInt16?_toUInt16 _) hσ har hpLe (by decide) (by decide)]
      change evalPooledOp (probToDag prob) M .and .bool _ vals = _
      simp only [evalPooledOp, hxs, Option.map_some]
    · refine ⟨n, .bool, Core.smtOrN xs, hn, hσ, ?_⟩
      rw [evalDagNode_pooled_other (probToDag prob) M ρ hn
        (by rw [h1]; exact NodeOp.ofUInt16?_toUInt16 _) hσ har hpLe (by decide) (by decide)]
      change evalPooledOp (probToDag prob) M .or .bool _ vals = _
      simp only [evalPooledOp, hxs, Option.map_some]
    · refine ⟨n, .bool, Core.smtXorN xs, hn, hσ, ?_⟩
      rw [evalDagNode_pooled_other (probToDag prob) M ρ hn
        (by rw [h1]; exact NodeOp.ofUInt16?_toUInt16 _) hσ har hpLe (by decide) (by decide)]
      change evalPooledOp (probToDag prob) M .xor .bool _ vals = _
      simp only [evalPooledOp, hxs, Option.map_some]
  · have hσi : σ = .int := by
      have := resolveSort_kind_int hsr hint; rw [hσ, Option.some.injEq] at this; exact this
    subst hσi
    let vals := (prob.pool.extract n.a0.toNat (n.a0.toNat + n.a1.toNat)).toList.map fun cid =>
      if _ : cid.toNat < i then evalDagNode (probToDag prob) M ρ cid.toNat else none
    have hids : ∀ cid ∈ (prob.pool.extract n.a0.toNat (n.a0.toNat + n.a1.toNat)).toList,
        ∃ x : M.Val .int,
          (if _ : cid.toNat < i then evalDagNode (probToDag prob) M ρ cid.toNat else none) =
          some ⟨.int, x⟩ := by
      intro cid hcid
      rw [Array.mem_toList_iff] at hcid
      obtain ⟨k, hk, rfl⟩ := Array.mem_iff_getElem.mp hcid
      have hkLt : k < n.a1.toNat := by simp only [Array.size_extract] at hk; omega
      obtain ⟨pk, hpk, ck, hck, sk, hsk, hki⟩ := hall k hkLt
      have hpkEq : (prob.pool.extract n.a0.toNat (n.a0.toNat + n.a1.toNat))[k] = pk := by
        rw [Array.getElem_extract]
        have hltP : n.a0.toNat + k < prob.pool.size := by omega
        rw [Array.getElem?_eq_getElem hltP, Option.some.injEq] at hpk; exact hpk
      rw [hpkEq]
      have hltI : pk.toNat < i := by
        apply hchLt pk.toNat
        unfold dagNodeChildIds; rw [har]; simp only [probToDag, List.mem_map]
        exact ⟨pk, hpkEq ▸ Array.mem_toList_iff.mpr (Array.getElem_mem hk), rfl⟩
      obtain ⟨ck', σk, vk, hck', hσk, hevk⟩ := ih pk.toNat hltI (by omega)
      rw [hck, Option.some.injEq] at hck'; subst hck'
      have : σk = .int := by
        have := resolveSort_kind_int hsk hki; rw [hσk, Option.some.injEq] at this; exact this
      subst this
      exact ⟨vk, by simp [hltI, hevk]⟩
    obtain ⟨xs, hxs, _, _⟩ := mapM_castVal?_of_all .int vals (fun v hv => by
      simp only [vals, List.mem_map] at hv
      obtain ⟨cid, hcid, rfl⟩ := hv; exact hids cid hcid)
    refine ⟨n, .int, Ints.intAddN xs, hn, hσ, ?_⟩
    rw [evalDagNode_pooled_other (probToDag prob) M ρ hn
      (by rw [hiop]; exact NodeOp.ofUInt16?_toUInt16 _) hσ har hpLe (by decide) (by decide)]
    change evalPooledOp (probToDag prob) M .intAdd .int _ vals = _
    simp only [evalPooledOp, hxs, Option.map_some]
  · have hσr : σ = .real := by
      have := resolveSort_kind_real hsr hreal; rw [hσ, Option.some.injEq] at this; exact this
    subst hσr
    let vals := (prob.pool.extract n.a0.toNat (n.a0.toNat + n.a1.toNat)).toList.map fun cid =>
      if _ : cid.toNat < i then evalDagNode (probToDag prob) M ρ cid.toNat else none
    have hids : ∀ cid ∈ (prob.pool.extract n.a0.toNat (n.a0.toNat + n.a1.toNat)).toList,
        ∃ x : M.Val .real,
          (if _ : cid.toNat < i then evalDagNode (probToDag prob) M ρ cid.toNat else none) =
          some ⟨.real, x⟩ := by
      intro cid hcid
      rw [Array.mem_toList_iff] at hcid
      obtain ⟨k, hk, rfl⟩ := Array.mem_iff_getElem.mp hcid
      have hkLt : k < n.a1.toNat := by simp only [Array.size_extract] at hk; omega
      obtain ⟨pk, hpk, ck, hck, sk, hsk, hkr⟩ := hall k hkLt
      have hpkEq : (prob.pool.extract n.a0.toNat (n.a0.toNat + n.a1.toNat))[k] = pk := by
        rw [Array.getElem_extract]
        have hltP : n.a0.toNat + k < prob.pool.size := by omega
        rw [Array.getElem?_eq_getElem hltP, Option.some.injEq] at hpk; exact hpk
      rw [hpkEq]
      have hltI : pk.toNat < i := by
        apply hchLt pk.toNat
        unfold dagNodeChildIds; rw [har]; simp only [probToDag, List.mem_map]
        exact ⟨pk, hpkEq ▸ Array.mem_toList_iff.mpr (Array.getElem_mem hk), rfl⟩
      obtain ⟨ck', σk, vk, hck', hσk, hevk⟩ := ih pk.toNat hltI (by omega)
      rw [hck, Option.some.injEq] at hck'; subst hck'
      have : σk = .real := by
        have := resolveSort_kind_real hsk hkr; rw [hσk, Option.some.injEq] at this; exact this
      subst this
      exact ⟨vk, by simp [hltI, hevk]⟩
    obtain ⟨xs, hxs, _, _⟩ := mapM_castVal?_of_all .real vals (fun v hv => by
      simp only [vals, List.mem_map] at hv
      obtain ⟨cid, hcid, rfl⟩ := hv; exact hids cid hcid)
    refine ⟨n, .real, @Reals.realAddN M.R M.realField xs, hn, hσ, ?_⟩
    rw [evalDagNode_pooled_other (probToDag prob) M ρ hn
      (by rw [hrop]; exact NodeOp.ofUInt16?_toUInt16 _) hσ har hpLe (by decide) (by decide)]
    change evalPooledOp (probToDag prob) M .realAdd .real _ vals = _
    simp only [evalPooledOp, hxs, Option.map_some]

private theorem evalDagNode_of_probTyped_symApp {prob : SundanceProb} (hwf : ProbDagWf prob)
    {upto : Nat} (M : Model (probToSig prob)) (ρ : VarEnv M)
    {i : Nat} {n : NodeRec} {σ : SmtSort} {op : NodeOp}
    (hi : i < upto) (hn : prob.nodes[i]? = some n)
    (hσ : resolveSort prob.sorts n.sortId.toNat = some σ)
    (hop : NodeOp.ofUInt16? n.op = some op) (har : n.ar = .symApp)
    (hchLt : ∀ c ∈ dagNodeChildIds (probToDag prob) n, c < i)
    (ih : ∀ m < i, m < upto → ∃ n' σ' v', prob.nodes[m]? = some n' ∧
      resolveSort prob.sorts n'.sortId.toNat = some σ' ∧
      evalDagNode (probToDag prob) M ρ m = some ⟨σ', v'⟩)
    (hbody : 1 ≤ n.a1.toNat ∧ n.a0.toNat + n.a1.toNat ≤ prob.pool.size ∧
      ∃ symId, prob.pool[n.a0.toNat]? = some symId ∧
      ∃ sym, prob.syms[symId.toNat]? = some sym ∧
        sym.arity.toNat = n.a1.toNat - 1 ∧ sym.retSort = n.sortId ∧
        sym.argPoolOff.toNat + sym.arity.toNat ≤ prob.pool.size ∧
        ∀ k < sym.arity.toNat,
          ∃ cid, prob.pool[n.a0.toNat + 1 + k]? = some cid ∧
          ∃ cn, prob.nodes[cid.toNat]? = some cn ∧
          prob.pool[sym.argPoolOff.toNat + k]? = some cn.sortId) :
    ∃ n' σ' v', prob.nodes[i]? = some n' ∧
      resolveSort prob.sorts n'.sortId.toNat = some σ' ∧
      evalDagNode (probToDag prob) M ρ i = some ⟨σ', v'⟩ := by
  obtain ⟨hge1, hpLe, symId, hsymIdP, sym, hsym, harEq, hretEq, hoffLe, hargCheck⟩ := hbody
  have hsymLt : symId.toNat < (probToSig prob).funs.length := by
    simp only [probToSig, dagToSig, probToDag, List.length_map, Array.length_toList]
    cases Nat.lt_or_ge symId.toNat prob.syms.size with
    | inl h => exact h
    | inr h => rw [Array.getElem?_eq_none h] at hsym; cases hsym
  have hfs : (probToSig prob).funs.get ⟨symId.toNat, hsymLt⟩ =
      decodeSymFunSig prob.sorts prob.pool sym := by
    simp only [probToSig, dagToSig, probToDag, List.get_eq_getElem, List.getElem_map]
    have hltS : symId.toNat < prob.syms.size := by
      simpa [probToSig, dagToSig, probToDag] using hsymLt
    rw [Array.getElem?_eq_getElem hltS, Option.some.injEq] at hsym
    simp [hsym]
  obtain ⟨ss, hss, hssLen, hssGet⟩ := resolveSortList_of_valid hwf.1 sym.argPoolOff.toNat
    sym.arity.toNat (by dsimp only [probToDag]; exact hoffLe) (fun k hk => by
      obtain ⟨cid, hcid, cn, hcn, hexp⟩ := hargCheck k hk
      have hcidLt : cid.toNat < prob.nodes.size := by
        cases Nat.lt_or_ge cid.toNat prob.nodes.size with
        | inl h => exact h
        | inr h => rw [Array.getElem?_eq_none h] at hcn; cases hcn
      exact ⟨cn.sortId, hexp, (hwf.1.2 cid.toNat hcidLt cn hcn).2.1⟩)
  dsimp only [probToDag] at hss hssGet
  have hfsArgs : ((probToSig prob).funs.get ⟨symId.toNat, hsymLt⟩).args = ss := by
    rw [hfs]; simp [decodeSymFunSig, hss]
  have hfsRet : ((probToSig prob).funs.get ⟨symId.toNat, hsymLt⟩).ret = σ := by
    rw [hfs]; simp [decodeSymFunSig, hretEq, hσ]
  let argIds := (prob.pool.extract (n.a0.toNat + 1) (n.a0.toNat + n.a1.toNat)).toList
  let argVals := argIds.map fun cid =>
    if _ : cid.toNat < i then evalDagNode (probToDag prob) M ρ cid.toNat else none
  have hlenEq : ((probToSig prob).funs.get ⟨symId.toNat, hsymLt⟩).args.length =
      argVals.length := by
    rw [hfsArgs, hssLen]; simp [argVals, argIds]; omega
  obtain ⟨args, hargs, _⟩ := buildArgsVal?_of_all _ argVals hlenEq (fun k hk => by
    have hk' : k < sym.arity.toNat := by rw [hfsArgs, hssLen] at hk; exact hk
    obtain ⟨cid, hcid, cn, hcn, hexp⟩ := hargCheck k hk'
    obtain ⟨esid, hesid, hresE⟩ := hssGet k hk'
    rw [hexp, Option.some.injEq] at hesid; subst hesid
    have hgetId : argIds[k]'(by simp [argIds]; omega) = cid := by
      simp only [argIds, Array.getElem_toList, Array.getElem_extract]
      have hltP : n.a0.toNat + 1 + k < prob.pool.size := by omega
      rw [Array.getElem?_eq_getElem hltP, Option.some.injEq] at hcid; exact hcid
    have hcidLtI : cid.toNat < i := by
      apply hchLt cid.toNat
      unfold dagNodeChildIds; rw [har]; simp only [hge1, ↓reduceIte, probToDag, List.mem_map]
      exact ⟨cid, hgetId ▸ List.getElem_mem _, rfl⟩
    obtain ⟨cn', σk, vk, hcn', hσk, hevk⟩ := ih cid.toNat hcidLtI (by omega)
    rw [hcn, Option.some.injEq] at hcn'; subst hcn'
    have hσEq : σk = ((probToSig prob).funs.get ⟨symId.toNat, hsymLt⟩).args[k] := by
      have hgetEq : ss[k]'(by omega) =
          ((probToSig prob).funs.get ⟨symId.toNat, hsymLt⟩).args[k] := by
        revert hk; rw [hfsArgs]; intro _; rfl
      rw [← hgetEq]; rw [hσk, Option.some.injEq] at hresE; exact hresE
    subst hσEq
    refine ⟨vk, ?_⟩
    simp only [argVals, List.getElem_map, hgetId, hcidLtI, ↓reduceDIte, hevk])
  have hsymGetD : (prob.pool.getD n.a0.toNat 0).toNat = symId.toNat := by
    simp [Array.getD_eq_getD_getElem?, hsymIdP]
  refine ⟨n, σ, castSortVal hfsRet (M.symApply ⟨symId.toNat, hsymLt⟩ args), hn, hσ, ?_⟩
  rw [evalDagNode_symApp (probToDag prob) M ρ hn hop hσ har hge1 hpLe]
  change evalSymApply M (prob.pool.getD n.a0.toNat 0).toNat argVals = _
  rw [hsymGetD]
  simp only [evalSymApply, hsymLt, ↓reduceDIte, hargs]
  cases hfsRet; rfl

/-- **Fundamental typing theorem:** under `ProbDagWf prob` and `ProbTypedUpTo prob upto`,
every node `i < upto` evaluates in ANY model `M` and environment `ρ` to `some ⟨σ, v⟩` where
`σ` is its exact resolved sort! -/
theorem evalDagNode_of_probTyped {prob : SundanceProb} (hwf : ProbDagWf prob)
    {upto : Nat} (htyp : ProbTypedUpTo prob upto)
    (M : Model (probToSig prob)) (ρ : VarEnv M) :
    ∀ i < upto,
      ∃ n σ v, prob.nodes[i]? = some n ∧
        resolveSort prob.sorts n.sortId.toNat = some σ ∧
        evalDagNode (probToDag prob) M ρ i = some ⟨σ, v⟩ := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro hi
    have hup := htyp.1
    have hiSz : i < prob.nodes.size := by omega
    obtain ⟨n, hn, sr, hsr, hbody⟩ := htyp.2 i hi
    have ⟨hopSome, hsidLt, hchLt⟩ := hwf.1.2 i hiSz n hn
    obtain ⟨σ, hσ, _⟩ := resolveSort_of_dagWf hwf.1 hsidLt
    dsimp only [probToDag] at hσ
    cases hop : NodeOp.ofUInt16? n.op with
    | none => rw [hop] at hopSome; cases hopSome
    | some op =>
      have hsymRefCase : (∃ sym : SymRec, prob.syms[n.a0.toNat]? = some sym ∧
          sym.arity = 0 ∧ sym.retSort = n.sortId) →
          ∃ v : M.Val σ,
            (match prob.syms[n.a0.toNat]? with
             | some sr =>
               if sr.arity != 0 || sr.retSort != n.sortId then none
               else if sr.kind == .varSym then some ⟨σ, ρ n.a0.toNat σ⟩
               else evalSymApply M n.a0.toNat []
             | none => none) = some ⟨σ, v⟩ := by
        rintro ⟨sym, hsym, har0, hret⟩
        simp only [hsym, har0, hret, bne_self_eq_false, Bool.or_self,
          Bool.false_eq_true, ↓reduceIte]
        by_cases hvar : sym.kind = .varSym
        · refine ⟨ρ n.a0.toNat σ, ?_⟩
          rw [hvar]; rfl
        · have hsymLt : n.a0.toNat < (probToSig prob).funs.length := by
            simp only [probToSig, dagToSig, probToDag, List.length_map, Array.length_toList]
            cases Nat.lt_or_ge n.a0.toNat prob.syms.size with
            | inl h => exact h
            | inr h => rw [Array.getElem?_eq_none h] at hsym; cases hsym
          have hfs : (probToSig prob).funs.get ⟨n.a0.toNat, hsymLt⟩ =
              decodeSymFunSig prob.sorts prob.pool sym := by
            simp only [probToSig, dagToSig, probToDag, List.get_eq_getElem, List.getElem_map]
            have hltS : n.a0.toNat < prob.syms.size := by
              simpa [probToSig, dagToSig, probToDag] using hsymLt
            rw [Array.getElem?_eq_getElem hltS, Option.some.injEq] at hsym
            simp [hsym]
          have hargs : ((probToSig prob).funs.get ⟨n.a0.toNat, hsymLt⟩).args = [] := by
            rw [hfs]; simp [decodeSymFunSig, har0, resolveSortList]
          have hretEq : ((probToSig prob).funs.get ⟨n.a0.toNat, hsymLt⟩).ret = σ := by
            rw [hfs]; simp [decodeSymFunSig, hret, hσ]
          have hbeAux : ∀ (dom : List SmtSort) (hd : dom = []),
              @buildArgsVal? _ M dom [] = some (hd ▸ ArgsVal.nil) := by
            rintro _ rfl; rfl
          have hbe := hbeAux _ hargs
          have hvarF : (sym.kind == .varSym) = false := by
            cases hsk : sym.kind <;> first | exact (hvar hsk).elim | decide
          refine ⟨castSortVal hretEq (M.symApply ⟨n.a0.toNat, hsymLt⟩ (hargs ▸ ArgsVal.nil)), ?_⟩
          simp only [hvarF, Bool.false_eq_true, ↓reduceIte, evalSymApply, hsymLt, ↓reduceDIte, hbe]
          cases hretEq; rfl
      cases har : n.ar with
      | inline0 =>
        rw [har] at hbody
        rcases hbody with ⟨hbf, hbool, ha0, ha1⟩
        have hσb : σ = .bool := by
          have := resolveSort_kind_bool hsr hbool; rw [hσ, Option.some.injEq] at this; exact this
        subst hσb
        rcases hbf with h1 | h1
        · rw [h1, NodeOp.ofUInt16?_toUInt16, Option.some.injEq] at hop; subst hop
          refine ⟨n, .bool, Core.smtTrue, hn, hσ, ?_⟩
          exact evalDagNode_boolTrue (probToDag prob) M ρ hn
            (by rw [h1]; exact NodeOp.ofUInt16?_toUInt16 _) har hσ ha0 ha1
        · rw [h1, NodeOp.ofUInt16?_toUInt16, Option.some.injEq] at hop; subst hop
          refine ⟨n, .bool, Core.smtFalse, hn, hσ, ?_⟩
          exact evalDagNode_boolFalse (probToDag prob) M ρ hn
            (by rw [h1]; exact NodeOp.ofUInt16?_toUInt16 _) har hσ ha0 ha1
      | symRef =>
        rw [har] at hbody
        obtain ⟨hsrOp, ha1, hsym⟩ := hbody
        rw [hsrOp, NodeOp.ofUInt16?_toUInt16, Option.some.injEq] at hop; subst hop
        obtain ⟨v, hv⟩ := hsymRefCase hsym
        refine ⟨n, σ, v, hn, hσ, ?_⟩
        conv => lhs; unfold evalDagNode
        have hneOp : (NodeOp.symRef != NodeOp.symRef) = false := by decide
        simp only [probToDag, hn, hsrOp, NodeOp.ofUInt16?_toUInt16, hσ, har, ha1,
          hneOp, bne_self_eq_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
        exact hv
      | literal =>
        rw [har] at hbody
        obtain ⟨hlitLe, hcases⟩ := hbody
        rcases hcases with ⟨h1, hk⟩ | ⟨h1, hk, hpos⟩ | ⟨hbv, hk⟩ | ⟨hre, hk, hrat⟩
        · have hσi : σ = .int := by
            have := resolveSort_kind_int hsr hk; rw [hσ, Option.some.injEq] at this; exact this
          subst hσi
          rw [h1, NodeOp.ofUInt16?_toUInt16, Option.some.injEq] at hop; subst hop
          refine ⟨n, .int, (decodeLimbsNat prob.lits n.a0.toNat n.a1.toNat : Int), hn, hσ, ?_⟩
          conv => lhs; unfold evalDagNode
          simp [probToDag, hn, h1, NodeOp.ofUInt16?_toUInt16, hσ, har, hlitLe]
        · have hσi : σ = .int := by
            have := resolveSort_kind_int hsr hk; rw [hσ, Option.some.injEq] at this; exact this
          subst hσi
          rw [h1, NodeOp.ofUInt16?_toUInt16, Option.some.injEq] at hop; subst hop
          refine ⟨n, .int, -(decodeLimbsNat prob.lits n.a0.toNat n.a1.toNat : Int), hn, hσ, ?_⟩
          conv => lhs; unfold evalDagNode
          simp [probToDag, hn, h1, NodeOp.ofUInt16?_toUInt16, hσ, har, hlitLe, hpos]
        · rw [hbv, NodeOp.ofUInt16?_toUInt16, Option.some.injEq] at hop; subst hop
          obtain ⟨_, hσbv⟩ := resolveSort_bv_of_dagWf hwf hsr hk
          have hσEq : σ = .bv sr.a.toNat := by rw [hσ, Option.some.injEq] at hσbv; exact hσbv
          subst hσEq
          refine ⟨n, .bv sr.a.toNat,
            BitVec.ofNat sr.a.toNat (decodeLimbsNat prob.lits n.a0.toNat n.a1.toNat), hn, hσ, ?_⟩
          conv => lhs; unfold evalDagNode
          simp [probToDag, hn, hbv, NodeOp.ofUInt16?_toUInt16, hσ, har, hlitLe]
        · rw [hre, NodeOp.ofUInt16?_toUInt16, Option.some.injEq] at hop; subst hop
          have hσr : σ = .real := by
            have := resolveSort_kind_real hsr hk; rw [hσ, Option.some.injEq] at this; exact this
          subst hσr
          cases hq : limbsToRat?
              (prob.lits.extract n.a0.toNat (n.a0.toNat + n.a1.toNat)).toList with
          | none => rw [hq] at hrat; cases hrat
          | some q =>
            refine ⟨n, .real, @RealField.ofRat M.R M.realField q, hn, hσ, ?_⟩
            conv => lhs; unfold evalDagNode
            simp only [probToDag, hn, hre, NodeOp.ofUInt16?_toUInt16, hσ, har, hlitLe, ↓reduceIte,
              decodeRealLit?, hq, Option.map_some]
      | inline1 =>
        rw [har] at hbody
        obtain ⟨c0, hc0, sk0, hsk0, hcases⟩ := hbody
        have ha0Lt : n.a0.toNat < i := hchLt n.a0.toNat (by simp [dagNodeChildIds, har])
        obtain ⟨c0', σ0, v0, hc0', hσ0, hev0⟩ := ih n.a0.toNat ha0Lt (by omega)
        rw [hc0, Option.some.injEq] at hc0'; subst hc0'
        have hstep : evalDagNode (probToDag prob) M ρ i = evalUnaryOp M op σ n.a1 ⟨σ0, v0⟩ := by
          rw [evalDagNode_inline1 (probToDag prob) M ρ hn hop hσ har ha0Lt, hev0]
        rcases hcases with ⟨ho, h0, h1⟩ | ⟨ho, h0, h1⟩ | ⟨ho, h0, h1⟩ | ⟨ho, h0, h1⟩ |
          ⟨ho, h0, h1, _⟩
        · rw [ho, NodeOp.ofUInt16?_toUInt16, Option.some.injEq] at hop; subst hop
          have : σ0 = .bool := by
            have := resolveSort_kind_bool hsk0 h0; rw [hσ0, Option.some.injEq] at this; exact this
          have : σ = .bool := by
            have := resolveSort_kind_bool hsr h1; rw [hσ, Option.some.injEq] at this; exact this
          subst_vars; exact ⟨n, .bool, _, hn, hσ, by rw [hstep]; rfl⟩
        · rw [ho, NodeOp.ofUInt16?_toUInt16, Option.some.injEq] at hop; subst hop
          have : σ0 = .int := by
            have := resolveSort_kind_int hsk0 h0; rw [hσ0, Option.some.injEq] at this; exact this
          have : σ = .int := by
            have := resolveSort_kind_int hsr h1; rw [hσ, Option.some.injEq] at this; exact this
          subst_vars; exact ⟨n, .int, _, hn, hσ, by rw [hstep]; rfl⟩
        · rw [ho, NodeOp.ofUInt16?_toUInt16, Option.some.injEq] at hop; subst hop
          have : σ0 = .real := by
            have := resolveSort_kind_real hsk0 h0; rw [hσ0, Option.some.injEq] at this; exact this
          have : σ = .real := by
            have := resolveSort_kind_real hsr h1; rw [hσ, Option.some.injEq] at this; exact this
          subst_vars; exact ⟨n, .real, _, hn, hσ, by rw [hstep]; rfl⟩
        · rw [ho, NodeOp.ofUInt16?_toUInt16, Option.some.injEq] at hop; subst hop
          obtain ⟨_, hσbv⟩ := resolveSort_bv_of_dagWf hwf hsk0 h0
          have : σ0 = .bv sk0.a.toNat := by rw [hσ0, Option.some.injEq] at hσbv; exact hσbv
          have : σ = σ0 := by rw [h1, hσ, Option.some.injEq] at hσ0; exact hσ0
          subst_vars; exact ⟨n, .bv sk0.a.toNat, _, hn, hσ, by rw [hstep]; rfl⟩
        · rw [ho, NodeOp.ofUInt16?_toUInt16, Option.some.injEq] at hop; subst hop
          have : σ0 = .dt sk0.a.toNat := by
            have := resolveSort_kind_dt hsk0 h0; rw [hσ0, Option.some.injEq] at this; exact this
          have : σ = .bool := by
            have := resolveSort_kind_bool hsr h1; rw [hσ, Option.some.injEq] at this; exact this
          subst_vars; exact ⟨n, .bool, _, hn, hσ, by rw [hstep]; rfl⟩
      | inline2 =>
        rw [har] at hbody
        obtain ⟨c0, c1, hc0, hc1, sk0, sk1, hsk0, hsk1, hcases⟩ := hbody
        have ha0Lt : n.a0.toNat < i := hchLt n.a0.toNat (by simp [dagNodeChildIds, har])
        have ha1Lt : n.a1.toNat < i := hchLt n.a1.toNat (by simp [dagNodeChildIds, har])
        obtain ⟨c0', σ0, v0, hc0', hσ0, hev0⟩ := ih n.a0.toNat ha0Lt (by omega)
        obtain ⟨c1', σ1, v1, hc1', hσ1, hev1⟩ := ih n.a1.toNat ha1Lt (by omega)
        rw [hc0, Option.some.injEq] at hc0'; subst hc0'
        rw [hc1, Option.some.injEq] at hc1'; subst hc1'
        have hstep : isIndexedInline2Op op = false →
            evalDagNode (probToDag prob) M ρ i =
              evalBinaryOp M op ⟨σ0, v0⟩ ⟨σ1, v1⟩ := fun hnidx => by
          rw [evalDagNode_inline2 (probToDag prob) M ρ hn hop hσ har ha0Lt ha1Lt hnidx, hev0, hev1]
        rcases hcases with ⟨ho, h0, h1, h2⟩ | ⟨ho, h0, h1⟩ | ⟨ho, h0, h1, h2⟩ |
          ⟨ho, h0, h1, h2⟩ | ⟨ho, h0, h1, h2⟩ | ⟨ho, h0, h1, h2⟩ | ⟨ho, h0, h1, h2⟩
        · have : σ0 = .bool := by
            have := resolveSort_kind_bool hsk0 h0; rw [hσ0, Option.some.injEq] at this; exact this
          have : σ1 = .bool := by
            have := resolveSort_kind_bool hsk1 h1; rw [hσ1, Option.some.injEq] at this; exact this
          have : σ = .bool := by
            have := resolveSort_kind_bool hsr h2; rw [hσ, Option.some.injEq] at this; exact this
          subst_vars
          rcases ho with h | h | h | h <;>
            (rw [h, NodeOp.ofUInt16?_toUInt16, Option.some.injEq] at hop; subst hop;
             exact ⟨n, .bool, _, hn, hσ, by rw [hstep rfl]; rfl⟩)
        · have : σ0 = σ1 := by rw [h0, hσ1, Option.some.injEq] at hσ0; exact hσ0.symm
          have : σ = .bool := by
            have := resolveSort_kind_bool hsr h1; rw [hσ, Option.some.injEq] at this; exact this
          subst_vars
          rcases ho with h | h <;>
            (rw [h, NodeOp.ofUInt16?_toUInt16, Option.some.injEq] at hop; subst hop;
             exact ⟨n, .bool, _, hn, hσ,
               by rw [hstep rfl]; unfold evalBinaryOp; dsimp only; simp only [↓reduceDIte]; rfl⟩)
        · have : σ0 = .int := by
            have := resolveSort_kind_int hsk0 h0; rw [hσ0, Option.some.injEq] at this; exact this
          have : σ1 = .int := by
            have := resolveSort_kind_int hsk1 h1; rw [hσ1, Option.some.injEq] at this; exact this
          have : σ = .int := by
            have := resolveSort_kind_int hsr h2; rw [hσ, Option.some.injEq] at this; exact this
          subst_vars
          rcases ho with h | h | h <;>
            (rw [h, NodeOp.ofUInt16?_toUInt16, Option.some.injEq] at hop; subst hop;
             exact ⟨n, .int, _, hn, hσ, by rw [hstep rfl]; rfl⟩)
        · have : σ0 = .int := by
            have := resolveSort_kind_int hsk0 h0; rw [hσ0, Option.some.injEq] at this; exact this
          have : σ1 = .int := by
            have := resolveSort_kind_int hsk1 h1; rw [hσ1, Option.some.injEq] at this; exact this
          have : σ = .bool := by
            have := resolveSort_kind_bool hsr h2; rw [hσ, Option.some.injEq] at this; exact this
          subst_vars
          rcases ho with h | h | h | h <;>
            (rw [h, NodeOp.ofUInt16?_toUInt16, Option.some.injEq] at hop; subst hop;
             exact ⟨n, .bool, _, hn, hσ, by rw [hstep rfl]; rfl⟩)
        · have : σ0 = .real := by
            have := resolveSort_kind_real hsk0 h0; rw [hσ0, Option.some.injEq] at this; exact this
          have : σ1 = .real := by
            have := resolveSort_kind_real hsk1 h1; rw [hσ1, Option.some.injEq] at this; exact this
          have : σ = .real := by
            have := resolveSort_kind_real hsr h2; rw [hσ, Option.some.injEq] at this; exact this
          subst_vars
          rcases ho with h | h | h <;>
            (rw [h, NodeOp.ofUInt16?_toUInt16, Option.some.injEq] at hop; subst hop;
             exact ⟨n, .real, _, hn, hσ, by rw [hstep rfl]; rfl⟩)
        · have : σ0 = .real := by
            have := resolveSort_kind_real hsk0 h0; rw [hσ0, Option.some.injEq] at this; exact this
          have : σ1 = .real := by
            have := resolveSort_kind_real hsk1 h1; rw [hσ1, Option.some.injEq] at this; exact this
          have : σ = .bool := by
            have := resolveSort_kind_bool hsr h2; rw [hσ, Option.some.injEq] at this; exact this
          subst_vars
          rcases ho with h | h | h | h <;>
            (rw [h, NodeOp.ofUInt16?_toUInt16, Option.some.injEq] at hop; subst hop;
             exact ⟨n, .bool, _, hn, hσ, by rw [hstep rfl]; rfl⟩)
        · obtain ⟨_, hσbv⟩ := resolveSort_bv_of_dagWf hwf hsk0 h0
          have : σ0 = .bv sk0.a.toNat := by rw [hσ0, Option.some.injEq] at hσbv; exact hσbv
          have : σ1 = σ0 := by rw [h1, hσ1, Option.some.injEq] at hσ0; exact hσ0
          have : σ = σ0 := by rw [h2, hσ, Option.some.injEq] at hσ0; exact hσ0
          subst_vars
          rcases ho with h | h | h <;>
            (rw [h, NodeOp.ofUInt16?_toUInt16, Option.some.injEq] at hop; subst hop;
             exact ⟨n, .bv sk0.a.toNat, _, hn, hσ,
               by rw [hstep rfl]; unfold evalBinaryOp; dsimp only; simp only [↓reduceDIte]; rfl⟩)
      | pooled =>
        rw [har] at hbody
        exact evalDagNode_of_probTyped_pooled hwf M ρ hi hn hsr hσ har hchLt ih hbody
      | symApp =>
        rw [har] at hbody
        exact evalDagNode_of_probTyped_symApp hwf M ρ hi hn hσ hop har hchLt ih hbody

/-! ## 3. Clean Operator Evaluation & Inversion Lemmas -/

theorem evalBoolNode_boolFalse_iff {prob : SundanceProb}
    (M : Model (probToSig prob)) (ρ : VarEnv M) {tid : TermId} {n : NodeRec} {sr : SortRec}
    (hn : prob.nodes[tid.toNat]? = some n)
    (hop : n.op = NodeOp.boolFalse.toUInt16) (har : n.ar = .inline0)
    (ha0 : n.a0 = 0) (ha1 : n.a1 = 0)
    (hsr : prob.sorts[n.sortId.toNat]? = some sr) (hbool : sr.kind = .bool) :
    evalBoolNode (probToDag prob) M ρ tid ↔ False := by
  have hσ := resolveSort_kind_bool hsr hbool
  unfold evalBoolNode
  have hev : evalDagNode (probToDag prob) M ρ tid.toNat = some ⟨.bool, Core.smtFalse⟩ :=
    evalDagNode_boolFalse (probToDag prob) M ρ hn
      (by rw [hop]; exact NodeOp.ofUInt16?_toUInt16 _) har hσ ha0 ha1
  rw [hev]; rfl

theorem evalBoolNode_boolFalse_extendDag_iff {prob : SundanceProb} {cert : SundanceCert}
    (M : Model (dagToSig (extendDag prob cert))) (ρ : VarEnv M)
    {tid : TermId} {n : NodeRec} {sr : SortRec}
    (hn : prob.nodes[tid.toNat]? = some n)
    (hop : n.op = NodeOp.boolFalse.toUInt16) (har : n.ar = .inline0)
    (ha0 : n.a0 = 0) (ha1 : n.a1 = 0)
    (hsr : prob.sorts[n.sortId.toNat]? = some sr) (hbool : sr.kind = .bool) :
    evalBoolNode (extendDag prob cert) M ρ tid ↔ False := by
  have htid : tid.toNat < prob.nodes.size := by
    cases Nat.lt_or_ge tid.toNat prob.nodes.size with
    | inl h => exact h
    | inr h => rw [Array.getElem?_eq_none h] at hn; cases hn
  have hsid : n.sortId.toNat < prob.sorts.size := by
    cases Nat.lt_or_ge n.sortId.toNat prob.sorts.size with
    | inl h => exact h
    | inr h => rw [Array.getElem?_eq_none h] at hsr; cases hsr
  have hn' : (extendDag prob cert).nodes[tid.toNat]? = some n := by
    simp [extendDag, Array.getElem?_append_left htid, hn]
  have hσ : resolveSort (extendDag prob cert).sorts n.sortId.toNat = some .bool := by
    rw [extendDag]; dsimp only
    rw [resolveSort_append_left prob.sorts cert.sortsX n.sortId.toNat hsid]
    exact resolveSort_kind_bool hsr hbool
  unfold evalBoolNode
  have hev : evalDagNode (extendDag prob cert) M ρ tid.toNat = some ⟨.bool, Core.smtFalse⟩ :=
    evalDagNode_boolFalse (extendDag prob cert) M ρ hn'
      (by rw [hop]; exact NodeOp.ofUInt16?_toUInt16 _) har hσ ha0 ha1
  rw [hev]; rfl

theorem evalBoolNode_not_iff {prob : SundanceProb} (hwf : ProbDagWf prob) (htyp : ProbTyped prob)
    (M : Model (probToSig prob)) (ρ : VarEnv M) {tid : TermId} {n : NodeRec}
    (hn : prob.nodes[tid.toNat]? = some n)
    (hop : n.op = NodeOp.not.toUInt16) (har : n.ar = .inline1) :
    evalBoolNode (probToDag prob) M ρ tid ↔ ¬ evalBoolNode (probToDag prob) M ρ n.a0 := by
  have hiSz : tid.toNat < prob.nodes.size := by
    cases Nat.lt_or_ge tid.toNat prob.nodes.size with
    | inl h => exact h
    | inr h => rw [Array.getElem?_eq_none h] at hn; cases hn
  have ha0Lt : n.a0.toNat < tid.toNat := (hwf.1.2 tid.toNat hiSz n hn).2.2 n.a0.toNat
    (by simp [dagNodeChildIds, har])
  obtain ⟨n', hn', sr, hsr, hbody⟩ := htyp.2 tid.toNat hiSz
  rw [hn, Option.some.injEq] at hn'; subst hn'
  rw [har] at hbody
  obtain ⟨c0, hc0, sk0, hsk0, hcases⟩ := hbody
  have hbool : sk0.kind = .bool ∧ sr.kind = .bool := by
    rcases hcases with ⟨_, h0, h1⟩ | ⟨ho, _, _⟩ | ⟨ho, _, _⟩ | ⟨ho, _, _⟩ | ⟨ho, _, _, _⟩
    · exact ⟨h0, h1⟩
    all_goals (rw [hop] at ho; cases ho)
  obtain ⟨c0', σ0, v0, hc0', hσ0, hev0⟩ :=
    evalDagNode_of_probTyped hwf htyp M ρ n.a0.toNat (by omega)
  rw [hc0, Option.some.injEq] at hc0'; subst hc0'
  have hσ0b : σ0 = .bool := by
    have := resolveSort_kind_bool hsk0 hbool.1; rw [hσ0, Option.some.injEq] at this; exact this
  subst hσ0b
  have hσb := resolveSort_kind_bool hsr hbool.2
  unfold evalBoolNode
  have hev : evalDagNode (probToDag prob) M ρ tid.toNat = some ⟨.bool, Core.smtNot v0⟩ := by
    rw [evalDagNode_inline1 (probToDag prob) M ρ hn
      (by rw [hop]; exact NodeOp.ofUInt16?_toUInt16 _) hσb har ha0Lt, hev0]
    rfl
  rw [hev, hev0]; rfl

theorem evalBoolNode_or_inline2_iff {prob : SundanceProb} (hwf : ProbDagWf prob)
    (htyp : ProbTyped prob) (M : Model (probToSig prob)) (ρ : VarEnv M)
    {tid : TermId} {n : NodeRec} (hn : prob.nodes[tid.toNat]? = some n)
    (hop : n.op = NodeOp.or.toUInt16) (har : n.ar = .inline2) :
    evalBoolNode (probToDag prob) M ρ tid ↔
      (evalBoolNode (probToDag prob) M ρ n.a0 ∨ evalBoolNode (probToDag prob) M ρ n.a1) := by
  have hiSz : tid.toNat < prob.nodes.size := by
    cases Nat.lt_or_ge tid.toNat prob.nodes.size with
    | inl h => exact h
    | inr h => rw [Array.getElem?_eq_none h] at hn; cases hn
  have ha0Lt : n.a0.toNat < tid.toNat := (hwf.1.2 tid.toNat hiSz n hn).2.2 n.a0.toNat
    (by simp [dagNodeChildIds, har])
  have ha1Lt : n.a1.toNat < tid.toNat := (hwf.1.2 tid.toNat hiSz n hn).2.2 n.a1.toNat
    (by simp [dagNodeChildIds, har])
  obtain ⟨n', hn', sr, hsr, hbody⟩ := htyp.2 tid.toNat hiSz
  rw [hn, Option.some.injEq] at hn'; subst hn'
  rw [har] at hbody
  obtain ⟨c0, c1, hc0, hc1, sk0, sk1, hsk0, hsk1, hcases⟩ := hbody
  have hbool : sk0.kind = .bool ∧ sk1.kind = .bool ∧ sr.kind = .bool := by
    rcases hcases with ⟨_, h0, h1, h2⟩ | ⟨ho, _, _⟩ | ⟨ho, _, _, _⟩ | ⟨ho, _, _, _⟩ |
      ⟨ho, _, _, _⟩ | ⟨ho, _, _, _⟩ | ⟨ho, _, _, _⟩
    · exact ⟨h0, h1, h2⟩
    · rcases ho with ho | ho <;> (rw [hop] at ho; cases ho)
    · rcases ho with ho | ho | ho <;> (rw [hop] at ho; cases ho)
    · rcases ho with ho | ho | ho | ho <;> (rw [hop] at ho; cases ho)
    · rcases ho with ho | ho | ho <;> (rw [hop] at ho; cases ho)
    · rcases ho with ho | ho | ho | ho <;> (rw [hop] at ho; cases ho)
    · rcases ho with ho | ho | ho <;> (rw [hop] at ho; cases ho)
  obtain ⟨c0', σ0, v0, hc0', hσ0, hev0⟩ :=
    evalDagNode_of_probTyped hwf htyp M ρ n.a0.toNat (by omega)
  obtain ⟨c1', σ1, v1, hc1', hσ1, hev1⟩ :=
    evalDagNode_of_probTyped hwf htyp M ρ n.a1.toNat (by omega)
  rw [hc0, Option.some.injEq] at hc0'; subst hc0'
  rw [hc1, Option.some.injEq] at hc1'; subst hc1'
  have : σ0 = .bool := by
    have := resolveSort_kind_bool hsk0 hbool.1; rw [hσ0, Option.some.injEq] at this; exact this
  have : σ1 = .bool := by
    have := resolveSort_kind_bool hsk1 hbool.2.1; rw [hσ1, Option.some.injEq] at this; exact this
  subst_vars
  have hσb := resolveSort_kind_bool hsr hbool.2.2
  unfold evalBoolNode
  have hev : evalDagNode (probToDag prob) M ρ tid.toNat = some ⟨.bool, Core.smtOr v0 v1⟩ := by
    rw [evalDagNode_inline2 (probToDag prob) M ρ hn
      (by rw [hop]; exact NodeOp.ofUInt16?_toUInt16 _) hσb har ha0Lt ha1Lt, hev0, hev1]
    rfl
  rw [hev, hev0, hev1]; rfl

theorem evalBoolNode_and_inline2_iff {prob : SundanceProb} (hwf : ProbDagWf prob)
    (htyp : ProbTyped prob) (M : Model (probToSig prob)) (ρ : VarEnv M)
    {tid : TermId} {n : NodeRec} (hn : prob.nodes[tid.toNat]? = some n)
    (hop : n.op = NodeOp.and.toUInt16) (har : n.ar = .inline2) :
    evalBoolNode (probToDag prob) M ρ tid ↔
      (evalBoolNode (probToDag prob) M ρ n.a0 ∧ evalBoolNode (probToDag prob) M ρ n.a1) := by
  have hiSz : tid.toNat < prob.nodes.size := by
    cases Nat.lt_or_ge tid.toNat prob.nodes.size with
    | inl h => exact h
    | inr h => rw [Array.getElem?_eq_none h] at hn; cases hn
  have ha0Lt : n.a0.toNat < tid.toNat := (hwf.1.2 tid.toNat hiSz n hn).2.2 n.a0.toNat
    (by simp [dagNodeChildIds, har])
  have ha1Lt : n.a1.toNat < tid.toNat := (hwf.1.2 tid.toNat hiSz n hn).2.2 n.a1.toNat
    (by simp [dagNodeChildIds, har])
  obtain ⟨n', hn', sr, hsr, hbody⟩ := htyp.2 tid.toNat hiSz
  rw [hn, Option.some.injEq] at hn'; subst hn'
  rw [har] at hbody
  obtain ⟨c0, c1, hc0, hc1, sk0, sk1, hsk0, hsk1, hcases⟩ := hbody
  have hbool : sk0.kind = .bool ∧ sk1.kind = .bool ∧ sr.kind = .bool := by
    rcases hcases with ⟨_, h0, h1, h2⟩ | ⟨ho, _, _⟩ | ⟨ho, _, _, _⟩ | ⟨ho, _, _, _⟩ |
      ⟨ho, _, _, _⟩ | ⟨ho, _, _, _⟩ | ⟨ho, _, _, _⟩
    · exact ⟨h0, h1, h2⟩
    · rcases ho with ho | ho <;> (rw [hop] at ho; cases ho)
    · rcases ho with ho | ho | ho <;> (rw [hop] at ho; cases ho)
    · rcases ho with ho | ho | ho | ho <;> (rw [hop] at ho; cases ho)
    · rcases ho with ho | ho | ho <;> (rw [hop] at ho; cases ho)
    · rcases ho with ho | ho | ho | ho <;> (rw [hop] at ho; cases ho)
    · rcases ho with ho | ho | ho <;> (rw [hop] at ho; cases ho)
  obtain ⟨c0', σ0, v0, hc0', hσ0, hev0⟩ :=
    evalDagNode_of_probTyped hwf htyp M ρ n.a0.toNat (by omega)
  obtain ⟨c1', σ1, v1, hc1', hσ1, hev1⟩ :=
    evalDagNode_of_probTyped hwf htyp M ρ n.a1.toNat (by omega)
  rw [hc0, Option.some.injEq] at hc0'; subst hc0'
  rw [hc1, Option.some.injEq] at hc1'; subst hc1'
  have : σ0 = .bool := by
    have := resolveSort_kind_bool hsk0 hbool.1; rw [hσ0, Option.some.injEq] at this; exact this
  have : σ1 = .bool := by
    have := resolveSort_kind_bool hsk1 hbool.2.1; rw [hσ1, Option.some.injEq] at this; exact this
  subst_vars
  have hσb := resolveSort_kind_bool hsr hbool.2.2
  unfold evalBoolNode
  have hev : evalDagNode (probToDag prob) M ρ tid.toNat = some ⟨.bool, Core.smtAnd v0 v1⟩ := by
    rw [evalDagNode_inline2 (probToDag prob) M ρ hn
      (by rw [hop]; exact NodeOp.ofUInt16?_toUInt16 _) hσb har ha0Lt ha1Lt, hev0, hev1]
    rfl
  rw [hev, hev0, hev1]; rfl

theorem evalBoolNode_or_pooled_iff {prob : SundanceProb} (hwf : ProbDagWf prob)
    (htyp : ProbTyped prob) (M : Model (probToSig prob)) (ρ : VarEnv M)
    {tid : TermId} {n : NodeRec} (hn : prob.nodes[tid.toNat]? = some n)
    (hop : n.op = NodeOp.or.toUInt16) (har : n.ar = .pooled) :
    evalBoolNode (probToDag prob) M ρ tid ↔
      ∃ k < n.a1.toNat, ∃ cid, prob.pool[n.a0.toNat + k]? = some cid ∧
        evalBoolNode (probToDag prob) M ρ cid := by
  have hiSz : tid.toNat < prob.nodes.size := by
    cases Nat.lt_or_ge tid.toNat prob.nodes.size with
    | inl h => exact h
    | inr h => rw [Array.getElem?_eq_none h] at hn; cases hn
  obtain ⟨n', hn', sr, hsr, hbody⟩ := htyp.2 tid.toNat hiSz
  rw [hn, Option.some.injEq] at hn'; subst hn'
  rw [har] at hbody
  obtain ⟨hpLe, hcases⟩ := hbody
  have hpool : sr.kind = .bool ∧
      ∀ k < n.a1.toNat, ∃ pk, prob.pool[n.a0.toNat + k]? = some pk ∧
        ∃ ck, prob.nodes[pk.toNat]? = some ck ∧
        ∃ sk, prob.sorts[ck.sortId.toNat]? = some sk ∧ sk.kind = .bool := by
    rcases hcases with ⟨hq, _, _, _⟩ | ⟨ho, _, _⟩ | ⟨_, hb, ha⟩ | ⟨ho, _, _⟩ | ⟨ho, _, _⟩
    · rcases hq with ho | ho <;> (rw [hop] at ho; cases ho)
    · rw [hop] at ho; cases ho
    · exact ⟨hb, ha⟩
    · rw [hop] at ho; cases ho
    · rw [hop] at ho; cases ho
  have hchLt := (hwf.1.2 tid.toNat hiSz n hn).2.2
  let ids := (prob.pool.extract n.a0.toNat (n.a0.toNat + n.a1.toNat)).toList
  let vals := ids.map fun cid =>
    if _ : cid.toNat < tid.toNat then evalDagNode (probToDag prob) M ρ cid.toNat else none
  have hvals : ∀ v ∈ vals, ∃ p : Prop, v = some ⟨.bool, p⟩ := by
    intro v hv
    simp only [vals, List.mem_map] at hv
    obtain ⟨cid, hcid, rfl⟩ := hv
    rw [Array.mem_toList_iff] at hcid
    obtain ⟨k, hk, rfl⟩ := Array.mem_iff_getElem.mp hcid
    have hkLt : k < n.a1.toNat := by simp only [Array.size_extract] at hk; omega
    obtain ⟨pk, hpk, ck, hck, sk, hsk, hkb⟩ := hpool.2 k hkLt
    have hpkEq : (prob.pool.extract n.a0.toNat (n.a0.toNat + n.a1.toNat))[k] = pk := by
      rw [Array.getElem_extract]
      have hltP : n.a0.toNat + k < prob.pool.size := by omega
      rw [Array.getElem?_eq_getElem hltP, Option.some.injEq] at hpk; exact hpk
    rw [hpkEq]
    have hltI : pk.toNat < tid.toNat := by
      apply hchLt pk.toNat
      unfold dagNodeChildIds; rw [har]
      simp only [probToDag, List.mem_map]
      exact ⟨pk, hpkEq ▸ Array.mem_toList_iff.mpr (Array.getElem_mem hk), rfl⟩
    obtain ⟨ck', σk, vk, hck', hσk, hevk⟩ :=
      evalDagNode_of_probTyped hwf htyp M ρ pk.toNat (by omega)
    rw [hck, Option.some.injEq] at hck'; subst hck'
    have : σk = .bool := by
      have := resolveSort_kind_bool hsk hkb; rw [hσk, Option.some.injEq] at this; exact this
    subst this
    exact ⟨vk, by simp [hltI, hevk]⟩
  obtain ⟨ps, hps, hpsLen, hpsGet⟩ := mapM_castVal?_of_all .bool vals hvals
  have hσb := resolveSort_kind_bool hsr hpool.1
  have hev : evalDagNode (probToDag prob) M ρ tid.toNat = some ⟨.bool, Core.smtOrN ps⟩ := by
    rw [evalDagNode_pooled_other (probToDag prob) M ρ hn
      (by rw [hop]; exact NodeOp.ofUInt16?_toUInt16 _) hσb har hpLe (by decide) (by decide)]
    change evalPooledOp (probToDag prob) M .or .bool _ vals = _
    simp only [evalPooledOp, hps, Option.map_some]
  have hlenIds : ids.length = n.a1.toNat := by simp [ids]; omega
  unfold evalBoolNode; rw [hev]; dsimp only
  rw [Core.orN_iff]
  constructor
  · rintro ⟨p, hpMem, hp⟩
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hpMem
    have hkLt : k < n.a1.toNat := by simp only [vals, List.length_map] at hpsLen; omega
    obtain ⟨pk, hpk, _, _, _, _, _⟩ := hpool.2 k hkLt
    have hvg := hpsGet k (by omega)
    have hidk : ids[k]'(by omega) = pk := by
      simp only [ids, Array.getElem_toList, Array.getElem_extract]
      have hltP : n.a0.toNat + k < prob.pool.size := by omega
      rw [Array.getElem?_eq_getElem hltP, Option.some.injEq] at hpk
      exact hpk
    simp only [vals, List.getElem_map, hidk] at hvg
    split at hvg
    · exact ⟨k, hkLt, pk, hpk, by rw [hvg]; exact hp⟩
    · cases hvg
  · rintro ⟨k, hkLt, cid, hcid, hhold⟩
    have hkPs : k < ps.length := by simp only [vals, List.length_map] at hpsLen; omega
    have hvg := hpsGet k (by omega)
    have hidk : ids[k]'(by omega) = cid := by
      simp only [ids, Array.getElem_toList, Array.getElem_extract]
      have hltP : n.a0.toNat + k < prob.pool.size := by omega
      rw [Array.getElem?_eq_getElem hltP, Option.some.injEq] at hcid
      exact hcid
    simp only [vals, List.getElem_map, hidk] at hvg
    split at hvg
    · rw [hvg] at hhold
      exact ⟨ps[k], List.getElem_mem hkPs, hhold⟩
    · cases hvg

theorem evalBoolNode_and_pooled_iff {prob : SundanceProb} (hwf : ProbDagWf prob)
    (htyp : ProbTyped prob) (M : Model (probToSig prob)) (ρ : VarEnv M)
    {tid : TermId} {n : NodeRec} (hn : prob.nodes[tid.toNat]? = some n)
    (hop : n.op = NodeOp.and.toUInt16) (har : n.ar = .pooled) :
    evalBoolNode (probToDag prob) M ρ tid ↔
      ∀ k < n.a1.toNat, ∀ cid, prob.pool[n.a0.toNat + k]? = some cid →
        evalBoolNode (probToDag prob) M ρ cid := by
  have hiSz : tid.toNat < prob.nodes.size := by
    cases Nat.lt_or_ge tid.toNat prob.nodes.size with
    | inl h => exact h
    | inr h => rw [Array.getElem?_eq_none h] at hn; cases hn
  obtain ⟨n', hn', sr, hsr, hbody⟩ := htyp.2 tid.toNat hiSz
  rw [hn, Option.some.injEq] at hn'; subst hn'
  rw [har] at hbody
  obtain ⟨hpLe, hcases⟩ := hbody
  have hpool : sr.kind = .bool ∧
      ∀ k < n.a1.toNat, ∃ pk, prob.pool[n.a0.toNat + k]? = some pk ∧
        ∃ ck, prob.nodes[pk.toNat]? = some ck ∧
        ∃ sk, prob.sorts[ck.sortId.toNat]? = some sk ∧ sk.kind = .bool := by
    rcases hcases with ⟨hq, _, _, _⟩ | ⟨ho, _, _⟩ | ⟨_, hb, ha⟩ | ⟨ho, _, _⟩ | ⟨ho, _, _⟩
    · rcases hq with ho | ho <;> (rw [hop] at ho; cases ho)
    · rw [hop] at ho; cases ho
    · exact ⟨hb, ha⟩
    · rw [hop] at ho; cases ho
    · rw [hop] at ho; cases ho
  have hchLt := (hwf.1.2 tid.toNat hiSz n hn).2.2
  let ids := (prob.pool.extract n.a0.toNat (n.a0.toNat + n.a1.toNat)).toList
  let vals := ids.map fun cid =>
    if _ : cid.toNat < tid.toNat then evalDagNode (probToDag prob) M ρ cid.toNat else none
  have hvals : ∀ v ∈ vals, ∃ p : Prop, v = some ⟨.bool, p⟩ := by
    intro v hv
    simp only [vals, List.mem_map] at hv
    obtain ⟨cid, hcid, rfl⟩ := hv
    rw [Array.mem_toList_iff] at hcid
    obtain ⟨k, hk, rfl⟩ := Array.mem_iff_getElem.mp hcid
    have hkLt : k < n.a1.toNat := by simp only [Array.size_extract] at hk; omega
    obtain ⟨pk, hpk, ck, hck, sk, hsk, hkb⟩ := hpool.2 k hkLt
    have hpkEq : (prob.pool.extract n.a0.toNat (n.a0.toNat + n.a1.toNat))[k] = pk := by
      rw [Array.getElem_extract]
      have hltP : n.a0.toNat + k < prob.pool.size := by omega
      rw [Array.getElem?_eq_getElem hltP, Option.some.injEq] at hpk; exact hpk
    rw [hpkEq]
    have hltI : pk.toNat < tid.toNat := by
      apply hchLt pk.toNat
      unfold dagNodeChildIds; rw [har]
      simp only [probToDag, List.mem_map]
      exact ⟨pk, hpkEq ▸ Array.mem_toList_iff.mpr (Array.getElem_mem hk), rfl⟩
    obtain ⟨ck', σk, vk, hck', hσk, hevk⟩ :=
      evalDagNode_of_probTyped hwf htyp M ρ pk.toNat (by omega)
    rw [hck, Option.some.injEq] at hck'; subst hck'
    have : σk = .bool := by
      have := resolveSort_kind_bool hsk hkb; rw [hσk, Option.some.injEq] at this; exact this
    subst this
    exact ⟨vk, by simp [hltI, hevk]⟩
  obtain ⟨ps, hps, hpsLen, hpsGet⟩ := mapM_castVal?_of_all .bool vals hvals
  have hσb := resolveSort_kind_bool hsr hpool.1
  have hev : evalDagNode (probToDag prob) M ρ tid.toNat = some ⟨.bool, Core.smtAndN ps⟩ := by
    rw [evalDagNode_pooled_other (probToDag prob) M ρ hn
      (by rw [hop]; exact NodeOp.ofUInt16?_toUInt16 _) hσb har hpLe (by decide) (by decide)]
    change evalPooledOp (probToDag prob) M .and .bool _ vals = _
    simp only [evalPooledOp, hps, Option.map_some]
  have hlenIds : ids.length = n.a1.toNat := by simp [ids]; omega
  unfold evalBoolNode; rw [hev]; dsimp only
  rw [Core.andN_iff]
  constructor
  · intro hall k hkLt cid hcid
    have hkPs : k < ps.length := by simp only [vals, List.length_map] at hpsLen; omega
    have hvg := hpsGet k (by omega)
    have hidk : ids[k]'(by omega) = cid := by
      simp only [ids, Array.getElem_toList, Array.getElem_extract]
      have hltP : n.a0.toNat + k < prob.pool.size := by omega
      rw [Array.getElem?_eq_getElem hltP, Option.some.injEq] at hcid
      exact hcid
    simp only [vals, List.getElem_map, hidk] at hvg
    split at hvg
    · rw [hvg]; exact hall ps[k] (List.getElem_mem hkPs)
    · cases hvg
  · intro hall p hpMem
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hpMem
    have hkLt : k < n.a1.toNat := by simp only [vals, List.length_map] at hpsLen; omega
    obtain ⟨pk, hpk, _, _, _, _, _⟩ := hpool.2 k hkLt
    have hvg := hpsGet k (by omega)
    have hidk : ids[k]'(by omega) = pk := by
      simp only [ids, Array.getElem_toList, Array.getElem_extract]
      have hltP : n.a0.toNat + k < prob.pool.size := by omega
      rw [Array.getElem?_eq_getElem hltP, Option.some.injEq] at hpk
      exact hpk
    simp only [vals, List.getElem_map, hidk] at hvg
    split at hvg
    · have := hall k hkLt pk hpk; rwa [hvg] at this
    · cases hvg

theorem evalBoolNode_implies_iff {prob : SundanceProb} (hwf : ProbDagWf prob)
    (htyp : ProbTyped prob) (M : Model (probToSig prob)) (ρ : VarEnv M)
    {tid : TermId} {n : NodeRec} (hn : prob.nodes[tid.toNat]? = some n)
    (hop : n.op = NodeOp.implies.toUInt16) (har : n.ar = .inline2) :
    evalBoolNode (probToDag prob) M ρ tid ↔
      Core.smtImp (evalBoolNode (probToDag prob) M ρ n.a0)
                  (evalBoolNode (probToDag prob) M ρ n.a1) := by
  have hiSz : tid.toNat < prob.nodes.size := by
    cases Nat.lt_or_ge tid.toNat prob.nodes.size with
    | inl h => exact h
    | inr h => rw [Array.getElem?_eq_none h] at hn; cases hn
  have ha0Lt : n.a0.toNat < tid.toNat := (hwf.1.2 tid.toNat hiSz n hn).2.2 n.a0.toNat
    (by simp [dagNodeChildIds, har])
  have ha1Lt : n.a1.toNat < tid.toNat := (hwf.1.2 tid.toNat hiSz n hn).2.2 n.a1.toNat
    (by simp [dagNodeChildIds, har])
  obtain ⟨n', hn', sr, hsr, hbody⟩ := htyp.2 tid.toNat hiSz
  rw [hn, Option.some.injEq] at hn'; subst hn'
  rw [har] at hbody
  obtain ⟨c0, c1, hc0, hc1, sk0, sk1, hsk0, hsk1, hcases⟩ := hbody
  have hbool : sk0.kind = .bool ∧ sk1.kind = .bool ∧ sr.kind = .bool := by
    rcases hcases with ⟨_, h0, h1, h2⟩ | ⟨ho, _, _⟩ | ⟨ho, _, _, _⟩ | ⟨ho, _, _, _⟩ |
      ⟨ho, _, _, _⟩ | ⟨ho, _, _, _⟩ | ⟨ho, _, _, _⟩
    · exact ⟨h0, h1, h2⟩
    · rcases ho with ho | ho <;> (rw [hop] at ho; cases ho)
    · rcases ho with ho | ho | ho <;> (rw [hop] at ho; cases ho)
    · rcases ho with ho | ho | ho | ho <;> (rw [hop] at ho; cases ho)
    · rcases ho with ho | ho | ho <;> (rw [hop] at ho; cases ho)
    · rcases ho with ho | ho | ho | ho <;> (rw [hop] at ho; cases ho)
    · rcases ho with ho | ho | ho <;> (rw [hop] at ho; cases ho)
  obtain ⟨c0', σ0, v0, hc0', hσ0, hev0⟩ :=
    evalDagNode_of_probTyped hwf htyp M ρ n.a0.toNat (by omega)
  obtain ⟨c1', σ1, v1, hc1', hσ1, hev1⟩ :=
    evalDagNode_of_probTyped hwf htyp M ρ n.a1.toNat (by omega)
  rw [hc0, Option.some.injEq] at hc0'; subst hc0'
  rw [hc1, Option.some.injEq] at hc1'; subst hc1'
  have : σ0 = .bool := by
    have := resolveSort_kind_bool hsk0 hbool.1; rw [hσ0, Option.some.injEq] at this; exact this
  have : σ1 = .bool := by
    have := resolveSort_kind_bool hsk1 hbool.2.1; rw [hσ1, Option.some.injEq] at this; exact this
  subst_vars
  have hσb := resolveSort_kind_bool hsr hbool.2.2
  unfold evalBoolNode
  have hev : evalDagNode (probToDag prob) M ρ tid.toNat = some ⟨.bool, Core.smtImp v0 v1⟩ := by
    rw [evalDagNode_inline2 (probToDag prob) M ρ hn
      (by rw [hop]; exact NodeOp.ofUInt16?_toUInt16 _) hσb har ha0Lt ha1Lt, hev0, hev1]
    rfl
  rw [hev, hev0, hev1]

theorem evalBoolNode_xor_inline2_iff {prob : SundanceProb} (hwf : ProbDagWf prob)
    (htyp : ProbTyped prob) (M : Model (probToSig prob)) (ρ : VarEnv M)
    {tid : TermId} {n : NodeRec} (hn : prob.nodes[tid.toNat]? = some n)
    (hop : n.op = NodeOp.xor.toUInt16) (har : n.ar = .inline2) :
    evalBoolNode (probToDag prob) M ρ tid ↔
      Core.smtXor (evalBoolNode (probToDag prob) M ρ n.a0)
                  (evalBoolNode (probToDag prob) M ρ n.a1) := by
  have hiSz : tid.toNat < prob.nodes.size := by
    cases Nat.lt_or_ge tid.toNat prob.nodes.size with
    | inl h => exact h
    | inr h => rw [Array.getElem?_eq_none h] at hn; cases hn
  have ha0Lt : n.a0.toNat < tid.toNat := (hwf.1.2 tid.toNat hiSz n hn).2.2 n.a0.toNat
    (by simp [dagNodeChildIds, har])
  have ha1Lt : n.a1.toNat < tid.toNat := (hwf.1.2 tid.toNat hiSz n hn).2.2 n.a1.toNat
    (by simp [dagNodeChildIds, har])
  obtain ⟨n', hn', sr, hsr, hbody⟩ := htyp.2 tid.toNat hiSz
  rw [hn, Option.some.injEq] at hn'; subst hn'
  rw [har] at hbody
  obtain ⟨c0, c1, hc0, hc1, sk0, sk1, hsk0, hsk1, hcases⟩ := hbody
  have hbool : sk0.kind = .bool ∧ sk1.kind = .bool ∧ sr.kind = .bool := by
    rcases hcases with ⟨_, h0, h1, h2⟩ | ⟨ho, _, _⟩ | ⟨ho, _, _, _⟩ | ⟨ho, _, _, _⟩ |
      ⟨ho, _, _, _⟩ | ⟨ho, _, _, _⟩ | ⟨ho, _, _, _⟩
    · exact ⟨h0, h1, h2⟩
    · rcases ho with ho | ho <;> (rw [hop] at ho; cases ho)
    · rcases ho with ho | ho | ho <;> (rw [hop] at ho; cases ho)
    · rcases ho with ho | ho | ho | ho <;> (rw [hop] at ho; cases ho)
    · rcases ho with ho | ho | ho <;> (rw [hop] at ho; cases ho)
    · rcases ho with ho | ho | ho | ho <;> (rw [hop] at ho; cases ho)
    · rcases ho with ho | ho | ho <;> (rw [hop] at ho; cases ho)
  obtain ⟨c0', σ0, v0, hc0', hσ0, hev0⟩ :=
    evalDagNode_of_probTyped hwf htyp M ρ n.a0.toNat (by omega)
  obtain ⟨c1', σ1, v1, hc1', hσ1, hev1⟩ :=
    evalDagNode_of_probTyped hwf htyp M ρ n.a1.toNat (by omega)
  rw [hc0, Option.some.injEq] at hc0'; subst hc0'
  rw [hc1, Option.some.injEq] at hc1'; subst hc1'
  have : σ0 = .bool := by
    have := resolveSort_kind_bool hsk0 hbool.1; rw [hσ0, Option.some.injEq] at this; exact this
  have : σ1 = .bool := by
    have := resolveSort_kind_bool hsk1 hbool.2.1; rw [hσ1, Option.some.injEq] at this; exact this
  subst_vars
  have hσb := resolveSort_kind_bool hsr hbool.2.2
  unfold evalBoolNode
  have hev : evalDagNode (probToDag prob) M ρ tid.toNat = some ⟨.bool, Core.smtXor v0 v1⟩ := by
    rw [evalDagNode_inline2 (probToDag prob) M ρ hn
      (by rw [hop]; exact NodeOp.ofUInt16?_toUInt16 _) hσb har ha0Lt ha1Lt, hev0, hev1]
    rfl
  rw [hev, hev0, hev1]

theorem evalBoolNode_eq_iff {prob : SundanceProb} (hwf : ProbDagWf prob)
    (htyp : ProbTyped prob) (M : Model (probToSig prob)) (ρ : VarEnv M)
    {tid : TermId} {n : NodeRec} (hn : prob.nodes[tid.toNat]? = some n)
    (hop : n.op = NodeOp.eq.toUInt16) (har : n.ar = .inline2) :
    evalBoolNode (probToDag prob) M ρ tid ↔
      evalDagNode (probToDag prob) M ρ n.a0.toNat =
      evalDagNode (probToDag prob) M ρ n.a1.toNat := by
  have hiSz : tid.toNat < prob.nodes.size := by
    cases Nat.lt_or_ge tid.toNat prob.nodes.size with
    | inl h => exact h
    | inr h => rw [Array.getElem?_eq_none h] at hn; cases hn
  have ha0Lt : n.a0.toNat < tid.toNat := (hwf.1.2 tid.toNat hiSz n hn).2.2 n.a0.toNat
    (by simp [dagNodeChildIds, har])
  have ha1Lt : n.a1.toNat < tid.toNat := (hwf.1.2 tid.toNat hiSz n hn).2.2 n.a1.toNat
    (by simp [dagNodeChildIds, har])
  obtain ⟨n', hn', sr, hsr, hbody⟩ := htyp.2 tid.toNat hiSz
  rw [hn, Option.some.injEq] at hn'; subst hn'
  rw [har] at hbody
  obtain ⟨c0, c1, hc0, hc1, sk0, sk1, hsk0, hsk1, hcases⟩ := hbody
  have heq : c0.sortId = c1.sortId ∧ sr.kind = .bool := by
    rcases hcases with ⟨ho, _, _, _⟩ | ⟨_, h0, h1⟩ | ⟨ho, _, _, _⟩ | ⟨ho, _, _, _⟩ |
      ⟨ho, _, _, _⟩ | ⟨ho, _, _, _⟩ | ⟨ho, _, _, _⟩
    · rcases ho with ho | ho | ho | ho <;> (rw [hop] at ho; cases ho)
    · exact ⟨h0, h1⟩
    · rcases ho with ho | ho | ho <;> (rw [hop] at ho; cases ho)
    · rcases ho with ho | ho | ho | ho <;> (rw [hop] at ho; cases ho)
    · rcases ho with ho | ho | ho <;> (rw [hop] at ho; cases ho)
    · rcases ho with ho | ho | ho | ho <;> (rw [hop] at ho; cases ho)
    · rcases ho with ho | ho | ho <;> (rw [hop] at ho; cases ho)
  obtain ⟨c0', σ0, v0, hc0', hσ0, hev0⟩ :=
    evalDagNode_of_probTyped hwf htyp M ρ n.a0.toNat (by omega)
  obtain ⟨c1', σ1, v1, hc1', hσ1, hev1⟩ :=
    evalDagNode_of_probTyped hwf htyp M ρ n.a1.toNat (by omega)
  rw [hc0, Option.some.injEq] at hc0'; subst hc0'
  rw [hc1, Option.some.injEq] at hc1'; subst hc1'
  have : σ0 = σ1 := by rw [heq.1, hσ1, Option.some.injEq] at hσ0; exact hσ0.symm
  subst this
  have hσb := resolveSort_kind_bool hsr heq.2
  unfold evalBoolNode
  have hev : evalDagNode (probToDag prob) M ρ tid.toNat = some ⟨.bool, Core.smtEq v0 v1⟩ := by
    rw [evalDagNode_inline2 (probToDag prob) M ρ hn
      (by rw [hop]; exact NodeOp.ofUInt16?_toUInt16 _) hσb har ha0Lt ha1Lt, hev0, hev1]
    unfold evalBinaryOp; dsimp only; simp only [↓reduceDIte]
  rw [hev, hev0, hev1]
  constructor
  · intro h; rw [h]
  · intro h; exact eq_of_heq (Sigma.mk.inj (Option.some.inj h)).2

theorem evalBoolNode_distinct_iff {prob : SundanceProb} (hwf : ProbDagWf prob)
    (htyp : ProbTyped prob) (M : Model (probToSig prob)) (ρ : VarEnv M)
    {tid : TermId} {n : NodeRec} (hn : prob.nodes[tid.toNat]? = some n)
    (hop : n.op = NodeOp.distinct.toUInt16) (har : n.ar = .inline2) :
    evalBoolNode (probToDag prob) M ρ tid ↔
      evalDagNode (probToDag prob) M ρ n.a0.toNat ≠
      evalDagNode (probToDag prob) M ρ n.a1.toNat := by
  have hiSz : tid.toNat < prob.nodes.size := by
    cases Nat.lt_or_ge tid.toNat prob.nodes.size with
    | inl h => exact h
    | inr h => rw [Array.getElem?_eq_none h] at hn; cases hn
  have ha0Lt : n.a0.toNat < tid.toNat := (hwf.1.2 tid.toNat hiSz n hn).2.2 n.a0.toNat
    (by simp [dagNodeChildIds, har])
  have ha1Lt : n.a1.toNat < tid.toNat := (hwf.1.2 tid.toNat hiSz n hn).2.2 n.a1.toNat
    (by simp [dagNodeChildIds, har])
  obtain ⟨n', hn', sr, hsr, hbody⟩ := htyp.2 tid.toNat hiSz
  rw [hn, Option.some.injEq] at hn'; subst hn'
  rw [har] at hbody
  obtain ⟨c0, c1, hc0, hc1, sk0, sk1, hsk0, hsk1, hcases⟩ := hbody
  have heq : c0.sortId = c1.sortId ∧ sr.kind = .bool := by
    rcases hcases with ⟨ho, _, _, _⟩ | ⟨_, h0, h1⟩ | ⟨ho, _, _, _⟩ | ⟨ho, _, _, _⟩ |
      ⟨ho, _, _, _⟩ | ⟨ho, _, _, _⟩ | ⟨ho, _, _, _⟩
    · rcases ho with ho | ho | ho | ho <;> (rw [hop] at ho; cases ho)
    · exact ⟨h0, h1⟩
    · rcases ho with ho | ho | ho <;> (rw [hop] at ho; cases ho)
    · rcases ho with ho | ho | ho | ho <;> (rw [hop] at ho; cases ho)
    · rcases ho with ho | ho | ho <;> (rw [hop] at ho; cases ho)
    · rcases ho with ho | ho | ho | ho <;> (rw [hop] at ho; cases ho)
    · rcases ho with ho | ho | ho <;> (rw [hop] at ho; cases ho)
  obtain ⟨c0', σ0, v0, hc0', hσ0, hev0⟩ :=
    evalDagNode_of_probTyped hwf htyp M ρ n.a0.toNat (by omega)
  obtain ⟨c1', σ1, v1, hc1', hσ1, hev1⟩ :=
    evalDagNode_of_probTyped hwf htyp M ρ n.a1.toNat (by omega)
  rw [hc0, Option.some.injEq] at hc0'; subst hc0'
  rw [hc1, Option.some.injEq] at hc1'; subst hc1'
  have : σ0 = σ1 := by rw [heq.1, hσ1, Option.some.injEq] at hσ0; exact hσ0.symm
  subst this
  have hσb := resolveSort_kind_bool hsr heq.2
  unfold evalBoolNode
  have hev : evalDagNode (probToDag prob) M ρ tid.toNat = some ⟨.bool, v0 ≠ v1⟩ := by
    rw [evalDagNode_inline2 (probToDag prob) M ρ hn
      (by rw [hop]; exact NodeOp.ofUInt16?_toUInt16 _) hσb har ha0Lt ha1Lt, hev0, hev1]
    unfold evalBinaryOp; dsimp only; simp only [↓reduceDIte]
  rw [hev, hev0, hev1]
  constructor
  · intro hne he; exact hne (eq_of_heq (Sigma.mk.inj (Option.some.inj he)).2)
  · intro hne he; exact hne (by rw [he])

theorem evalBoolNode_eq_bool_iff {prob : SundanceProb} (hwf : ProbDagWf prob)
    (htyp : ProbTyped prob) (M : Model (probToSig prob)) (ρ : VarEnv M)
    {tid : TermId} {n c0 : NodeRec} {sk0 : SortRec}
    (hn : prob.nodes[tid.toNat]? = some n)
    (hop : n.op = NodeOp.eq.toUInt16) (har : n.ar = .inline2)
    (hc0 : prob.nodes[n.a0.toNat]? = some c0)
    (hsk0 : prob.sorts[c0.sortId.toNat]? = some sk0) (hbool : sk0.kind = .bool) :
    evalBoolNode (probToDag prob) M ρ tid ↔
      (evalBoolNode (probToDag prob) M ρ n.a0 = evalBoolNode (probToDag prob) M ρ n.a1) := by
  have hiSz : tid.toNat < prob.nodes.size := by
    cases Nat.lt_or_ge tid.toNat prob.nodes.size with
    | inl h => exact h
    | inr h => rw [Array.getElem?_eq_none h] at hn; cases hn
  have ha0Lt : n.a0.toNat < tid.toNat := (hwf.1.2 tid.toNat hiSz n hn).2.2 n.a0.toNat
    (by simp [dagNodeChildIds, har])
  have ha1Lt : n.a1.toNat < tid.toNat := (hwf.1.2 tid.toNat hiSz n hn).2.2 n.a1.toNat
    (by simp [dagNodeChildIds, har])
  obtain ⟨n', hn', sr, hsr, hbody⟩ := htyp.2 tid.toNat hiSz
  rw [hn, Option.some.injEq] at hn'; subst hn'
  rw [har] at hbody
  obtain ⟨c0', c1, hc0', hc1, sk0', sk1, hsk0', hsk1, hcases⟩ := hbody
  rw [hc0, Option.some.injEq] at hc0'; subst hc0'
  have hcs : c0.sortId = c1.sortId := by
    rcases hcases with ⟨ho, _, _, _⟩ | ⟨_, h0, _⟩ | ⟨ho, _, _, _⟩ | ⟨ho, _, _, _⟩ |
      ⟨ho, _, _, _⟩ | ⟨ho, _, _, _⟩ | ⟨ho, _, _, _⟩
    · rcases ho with ho | ho | ho | ho <;> (rw [hop] at ho; cases ho)
    · exact h0
    · rcases ho with ho | ho | ho <;> (rw [hop] at ho; cases ho)
    · rcases ho with ho | ho | ho | ho <;> (rw [hop] at ho; cases ho)
    · rcases ho with ho | ho | ho <;> (rw [hop] at ho; cases ho)
    · rcases ho with ho | ho | ho | ho <;> (rw [hop] at ho; cases ho)
    · rcases ho with ho | ho | ho <;> (rw [hop] at ho; cases ho)
  obtain ⟨c0'', σ0, v0, hc0'', hσ0, hev0⟩ :=
    evalDagNode_of_probTyped hwf htyp M ρ n.a0.toNat (by omega)
  obtain ⟨c1'', σ1, v1, hc1'', hσ1, hev1⟩ :=
    evalDagNode_of_probTyped hwf htyp M ρ n.a1.toNat (by omega)
  rw [hc0, Option.some.injEq] at hc0''; subst hc0''
  rw [hc1, Option.some.injEq] at hc1''; subst hc1''
  have hσ0b : σ0 = .bool := by
    have := resolveSort_kind_bool hsk0 hbool; rw [hσ0, Option.some.injEq] at this; exact this
  have hσ1b : σ1 = .bool := by
    rw [← hcs, hσ0, Option.some.injEq] at hσ1; rw [← hσ1, hσ0b]
  subst hσ0b; subst hσ1b
  rw [evalBoolNode_eq_iff hwf htyp M ρ hn hop har]
  unfold evalBoolNode
  rw [hev0, hev1]; dsimp only
  constructor
  · intro h; exact eq_of_heq (Sigma.mk.inj (Option.some.inj h)).2
  · intro h; rw [h]

theorem evalBoolNode_ite_bool_iff {prob : SundanceProb} (hwf : ProbDagWf prob)
    (htyp : ProbTyped prob) (M : Model (probToSig prob)) (ρ : VarEnv M)
    {tid : TermId} {n : NodeRec} {sr : SortRec} {p0 p1 p2 : UInt32}
    (hn : prob.nodes[tid.toNat]? = some n)
    (hop : n.op = NodeOp.ite.toUInt16) (har : n.ar = .pooled) (ha3 : n.a1.toNat = 3)
    (hsr : prob.sorts[n.sortId.toNat]? = some sr) (hbool : sr.kind = .bool)
    (hp0 : prob.pool[n.a0.toNat]? = some p0)
    (hp1 : prob.pool[n.a0.toNat + 1]? = some p1)
    (hp2 : prob.pool[n.a0.toNat + 2]? = some p2) :
    evalBoolNode (probToDag prob) M ρ tid ↔
      Core.smtIte (evalBoolNode (probToDag prob) M ρ p0)
                  (evalBoolNode (probToDag prob) M ρ p1)
                  (evalBoolNode (probToDag prob) M ρ p2) := by
  have hiSz : tid.toNat < prob.nodes.size := by
    cases Nat.lt_or_ge tid.toNat prob.nodes.size with
    | inl h => exact h
    | inr h => rw [Array.getElem?_eq_none h] at hn; cases hn
  obtain ⟨n', hn', sr', hsr', hbody⟩ := htyp.2 tid.toNat hiSz
  rw [hn, Option.some.injEq] at hn'; subst hn'
  rw [hsr, Option.some.injEq] at hsr'; subst hsr'
  rw [har] at hbody
  obtain ⟨hpLe, hcases⟩ := hbody
  have hite : ∃ c0 c1 c2, prob.nodes[p0.toNat]? = some c0 ∧ prob.nodes[p1.toNat]? = some c1 ∧
      prob.nodes[p2.toNat]? = some c2 ∧ ∃ sk0, prob.sorts[c0.sortId.toNat]? = some sk0 ∧
      sk0.kind = .bool ∧ c1.sortId = n.sortId ∧ c2.sortId = n.sortId := by
    rcases hcases with ⟨hq, _, _, _⟩ | ⟨_, _, p0', p1', p2', hp0', hp1', hp2', c0, c1, c2, hrest⟩ |
      ⟨ho, _, _⟩ | ⟨ho, _, _⟩ | ⟨ho, _, _⟩
    · rcases hq with ho | ho <;> (rw [hop] at ho; cases ho)
    · rw [hp0, Option.some.injEq] at hp0'; subst hp0'
      rw [hp1, Option.some.injEq] at hp1'; subst hp1'
      rw [hp2, Option.some.injEq] at hp2'; subst hp2'
      exact ⟨c0, c1, c2, hrest⟩
    · rcases ho with ho | ho | ho <;> (rw [hop] at ho; cases ho)
    · rw [hop] at ho; cases ho
    · rw [hop] at ho; cases ho
  obtain ⟨c0, c1, c2, hc0, hc1, hc2, sk0, hsk0, hb0, hs1, hs2⟩ := hite
  have hex : (prob.pool.extract n.a0.toNat (n.a0.toNat + n.a1.toNat)).toList = [p0, p1, p2] := by
    rw [ha3]
    have h0 : n.a0.toNat < prob.pool.size := by omega
    have h1 : n.a0.toNat + 1 < prob.pool.size := by omega
    have h2 : n.a0.toNat + 2 < prob.pool.size := by omega
    rw [Array.getElem?_eq_getElem h0, Option.some.injEq] at hp0
    rw [Array.getElem?_eq_getElem h1, Option.some.injEq] at hp1
    rw [Array.getElem?_eq_getElem h2, Option.some.injEq] at hp2
    apply List.ext_getElem (by simp; omega)
    intro k hk1 hk2
    have hk3 : k < 3 := by simpa using hk2
    simp only [Array.getElem_toList, Array.getElem_extract]
    match k with
    | 0 => simpa using hp0
    | 1 => simpa using hp1
    | 2 => simpa using hp2
  have hchLt := (hwf.1.2 tid.toNat hiSz n hn).2.2
  have hlt3 : p0.toNat < tid.toNat ∧ p1.toNat < tid.toNat ∧ p2.toNat < tid.toNat := by
    have hch : ∀ cid ∈ [p0, p1, p2], cid.toNat < tid.toNat := by
      intro cid hcid
      apply hchLt cid.toNat
      unfold dagNodeChildIds; rw [har]
      simp only [probToDag, hex, List.mem_map]; exact ⟨cid, hcid, rfl⟩
    exact ⟨hch p0 (by simp), hch p1 (by simp), hch p2 (by simp)⟩
  obtain ⟨c0', σ0, v0, hc0', hσ0, hev0⟩ := evalDagNode_of_probTyped hwf htyp M ρ p0.toNat (by omega)
  obtain ⟨c1', σ1, v1, hc1', hσ1, hev1⟩ := evalDagNode_of_probTyped hwf htyp M ρ p1.toNat (by omega)
  obtain ⟨c2', σ2, v2, hc2', hσ2, hev2⟩ := evalDagNode_of_probTyped hwf htyp M ρ p2.toNat (by omega)
  rw [hc0, Option.some.injEq] at hc0'; subst hc0'
  rw [hc1, Option.some.injEq] at hc1'; subst hc1'
  rw [hc2, Option.some.injEq] at hc2'; subst hc2'
  have hσb := resolveSort_kind_bool hsr hbool
  have hσ0Eq : σ0 = .bool := by
    have := resolveSort_kind_bool hsk0 hb0; rw [hσ0, Option.some.injEq] at this; exact this
  have hσ1Eq : σ1 = .bool := by rw [hs1, hσb, Option.some.injEq] at hσ1; exact hσ1.symm
  have hσ2Eq : σ2 = .bool := by rw [hs2, hσb, Option.some.injEq] at hσ2; exact hσ2.symm
  subst hσ0Eq; subst hσ1Eq; subst hσ2Eq
  unfold evalBoolNode
  have hev : evalDagNode (probToDag prob) M ρ tid.toNat = some ⟨.bool, Core.smtIte v0 v1 v2⟩ := by
    rw [evalDagNode_pooled_other (probToDag prob) M ρ hn
      (by rw [hop]; exact NodeOp.ofUInt16?_toUInt16 _) hσb har hpLe (by decide) (by decide)]
    change evalPooledOp (probToDag prob) M .ite .bool
      ((prob.pool.extract n.a0.toNat (n.a0.toNat + n.a1.toNat)).toList.map UInt32.toNat)
      ((prob.pool.extract n.a0.toNat (n.a0.toNat + n.a1.toNat)).toList.map _) = _
    rw [hex]
    simp only [List.map_cons, List.map_nil, hlt3.1, hlt3.2.1, hlt3.2.2, ↓reduceDIte,
      hev0, hev1, hev2, evalPooledOp]
  rw [hev, hev0, hev1, hev2]

/-! ## 4. Generic `OR`-Clause Chain & Tseitin Soundness Bridges -/

/-- If `¬ evalBoolNode cur` and `cur` is `or(l0, l1)` (`inline2`), then both `¬ l0` and `¬ l1`. -/
theorem not_evalBoolNode_or_inline2 {prob : SundanceProb} (hwf : ProbDagWf prob)
    (htyp : ProbTyped prob) (M : Model (probToSig prob)) (ρ : VarEnv M)
    {tid : TermId} {n : NodeRec} (hn : prob.nodes[tid.toNat]? = some n)
    (hop : n.op = NodeOp.or.toUInt16) (har : n.ar = .inline2)
    (hnot : ¬ evalBoolNode (probToDag prob) M ρ tid) :
    ¬ evalBoolNode (probToDag prob) M ρ n.a0 ∧ ¬ evalBoolNode (probToDag prob) M ρ n.a1 := by
  rw [evalBoolNode_or_inline2_iff hwf htyp M ρ hn hop har] at hnot
  exact ⟨fun h => hnot (Or.inl h), fun h => hnot (Or.inr h)⟩

/-- If `¬ evalBoolNode cur` and `cur` is `or` (`pooled`), then every disjunct is false. -/
theorem not_evalBoolNode_or_pooled {prob : SundanceProb} (hwf : ProbDagWf prob)
    (htyp : ProbTyped prob) (M : Model (probToSig prob)) (ρ : VarEnv M)
    {tid : TermId} {n : NodeRec} (hn : prob.nodes[tid.toNat]? = some n)
    (hop : n.op = NodeOp.or.toUInt16) (har : n.ar = .pooled)
    (hnot : ¬ evalBoolNode (probToDag prob) M ρ tid) :
    ∀ k < n.a1.toNat, ∀ cid, prob.pool[n.a0.toNat + k]? = some cid →
      ¬ evalBoolNode (probToDag prob) M ρ cid := by
  rw [evalBoolNode_or_pooled_iff hwf htyp M ρ hn hop har] at hnot
  intro k hk cid hcid hhold
  exact hnot ⟨k, hk, cid, hcid, hhold⟩

/-- Direct `cnfAndPos` projection soundness (`sc_check_tseitin` fast path). -/
theorem tseitin_andPos_proj_sound {prob : SundanceProb} (hwf : ProbDagWf prob)
    (htyp : ProbTyped prob) (M : Model (probToSig prob)) (ρ : VarEnv M)
    {aTid concl : TermId} {an : NodeRec}
    (han : prob.nodes[aTid.toNat]? = some an) (hop : an.op = NodeOp.and.toUInt16)
    (hproven : evalBoolNode (probToDag prob) M ρ aTid)
    (hchild : (an.ar = .inline2 ∧ (an.a0 = concl ∨ an.a1 = concl)) ∨
              (an.ar = .pooled ∧ ∃ k < an.a1.toNat, prob.pool[an.a0.toNat + k]? = some concl)) :
    evalBoolNode (probToDag prob) M ρ concl := by
  rcases hchild with ⟨har, rfl | rfl⟩ | ⟨har, k, hk, hpk⟩
  · exact ((evalBoolNode_and_inline2_iff hwf htyp M ρ han hop har).mp hproven).1
  · exact ((evalBoolNode_and_inline2_iff hwf htyp M ρ han hop har).mp hproven).2
  · exact (evalBoolNode_and_pooled_iff hwf htyp M ρ han hop har).mp hproven k hk concl hpk

/-- Soundness of 2-literal Tseitin clause `(l0 ∨ l1)` (`cnfAndPos`, `cnfOrNeg`,
`cnfImpliesNeg1`, `cnfImpliesNeg2`). -/
theorem tseitin_2lit_sound {prob : SundanceProb} (hwf : ProbDagWf prob) (htyp : ProbTyped prob)
    (M : Model (probToSig prob)) (ρ : VarEnv M) {l0 l1 : TermId}
    (h :
      (∃ a n0 an, prob.nodes[l0.toNat]? = some n0 ∧ n0.op = NodeOp.not.toUInt16 ∧
        n0.ar = .inline1 ∧ n0.a0 = a ∧ prob.nodes[a.toNat]? = some an ∧
        an.op = NodeOp.and.toUInt16 ∧
        ((an.ar = .inline2 ∧ (an.a0 = l1 ∨ an.a1 = l1)) ∨
         (an.ar = .pooled ∧ ∃ k < an.a1.toNat, prob.pool[an.a0.toNat + k]? = some l1))) ∨
      (∃ p n1 on_, prob.nodes[l1.toNat]? = some n1 ∧ n1.op = NodeOp.not.toUInt16 ∧
        n1.ar = .inline1 ∧ n1.a0 = p ∧ prob.nodes[l0.toNat]? = some on_ ∧
        on_.op = NodeOp.or.toUInt16 ∧
        ((on_.ar = .inline2 ∧ (on_.a0 = p ∨ on_.a1 = p)) ∨
         (on_.ar = .pooled ∧ ∃ k < on_.a1.toNat, prob.pool[on_.a0.toNat + k]? = some p))) ∨
      (∃ n0, prob.nodes[l0.toNat]? = some n0 ∧ n0.op = NodeOp.implies.toUInt16 ∧
        n0.ar = .inline2 ∧ n0.a0 = l1) ∨
      (∃ n0 n1, prob.nodes[l0.toNat]? = some n0 ∧ n0.op = NodeOp.implies.toUInt16 ∧
        n0.ar = .inline2 ∧ prob.nodes[l1.toNat]? = some n1 ∧ n1.op = NodeOp.not.toUInt16 ∧
        n1.ar = .inline1 ∧ n1.a0 = n0.a1)) :
    evalBoolNode (probToDag prob) M ρ l0 ∨ evalBoolNode (probToDag prob) M ρ l1 := by
  rcases h with ⟨a, n0, an, hn0, ho0, ha0, rfl, han, hoA, hch⟩ |
    ⟨p, n1, on_, hn1, ho1, ha1, rfl, hon, hoO, hch⟩ |
    ⟨n0, hn0, ho0, ha0, rfl⟩ |
    ⟨n0, n1, hn0, ho0, ha0, hn1, ho1, ha1, heq⟩
  · rw [evalBoolNode_not_iff hwf htyp M ρ hn0 ho0 ha0]
    cases Classical.em (evalBoolNode (probToDag prob) M ρ n0.a0) with
    | inr hna => exact Or.inl hna
    | inl ha => exact Or.inr (tseitin_andPos_proj_sound hwf htyp M ρ han hoA ha hch)
  · rw [evalBoolNode_not_iff hwf htyp M ρ hn1 ho1 ha1]
    cases Classical.em (evalBoolNode (probToDag prob) M ρ n1.a0) with
    | inr hnp => exact Or.inr hnp
    | inl hp =>
      apply Or.inl
      rcases hch with ⟨har, he0 | he1⟩ | ⟨har, k, hk, hpk⟩
      · rw [evalBoolNode_or_inline2_iff hwf htyp M ρ hon hoO har, he0]; exact Or.inl hp
      · rw [evalBoolNode_or_inline2_iff hwf htyp M ρ hon hoO har, he1]; exact Or.inr hp
      · rw [evalBoolNode_or_pooled_iff hwf htyp M ρ hon hoO har]; exact ⟨k, hk, n1.a0, hpk, hp⟩
  · rw [evalBoolNode_implies_iff hwf htyp M ρ hn0 ho0 ha0]
    exact tseitin_rule_prop_valid .cnfImpliesNeg1 rfl [] _ _ True
  · rw [evalBoolNode_implies_iff hwf htyp M ρ hn0 ho0 ha0,
        evalBoolNode_not_iff hwf htyp M ρ hn1 ho1 ha1, heq]
    exact tseitin_rule_prop_valid .cnfImpliesNeg2 rfl [] _ _ True

/-- Soundness of n-ary pooled Tseitin clauses (`cnfAndNeg`, `cnfOrPos`). -/
theorem tseitin_nary_sound {prob : SundanceProb} (hwf : ProbDagWf prob) (htyp : ProbTyped prob)
    (M : Model (probToSig prob)) (ρ : VarEnv M) {concl : TermId} {cn : NodeRec}
    (hcn : prob.nodes[concl.toNat]? = some cn)
    (hop : cn.op = NodeOp.or.toUInt16) (har : cn.ar = .pooled)
    (h :
      (∃ l0 an, prob.pool[cn.a0.toNat]? = some l0 ∧ prob.nodes[l0.toNat]? = some an ∧
        an.op = NodeOp.and.toUInt16 ∧ an.ar = .pooled ∧ cn.a1.toNat = an.a1.toNat + 1 ∧
        ∀ k < an.a1.toNat, ∃ pk lk ln,
          prob.pool[an.a0.toNat + k]? = some pk ∧
          prob.pool[cn.a0.toNat + 1 + k]? = some lk ∧
          prob.nodes[lk.toNat]? = some ln ∧ ln.op = NodeOp.not.toUInt16 ∧
          ln.ar = .inline1 ∧ ln.a0 = pk) ∨
      (∃ l0 ln0 o on_, prob.pool[cn.a0.toNat]? = some l0 ∧ prob.nodes[l0.toNat]? = some ln0 ∧
        ln0.op = NodeOp.not.toUInt16 ∧ ln0.ar = .inline1 ∧ ln0.a0 = o ∧
        prob.nodes[o.toNat]? = some on_ ∧ on_.op = NodeOp.or.toUInt16 ∧ on_.ar = .pooled ∧
        cn.a1.toNat = on_.a1.toNat + 1 ∧
        ∀ k < on_.a1.toNat, ∃ pk,
          prob.pool[on_.a0.toNat + k]? = some pk ∧
          prob.pool[cn.a0.toNat + 1 + k]? = some pk)) :
    evalBoolNode (probToDag prob) M ρ concl := by
  rw [evalBoolNode_or_pooled_iff hwf htyp M ρ hcn hop har]
  rcases h with ⟨l0, an, hl0, han, hoA, haA, hlen, hall⟩ |
    ⟨l0, ln0, o, on_, hl0, hln0, hoN, haN, rfl, hon, hoO, haO, hlen, hall⟩
  · cases Classical.em (evalBoolNode (probToDag prob) M ρ l0) with
    | inl ha => exact ⟨0, by omega, l0, by simpa using hl0, ha⟩
    | inr hna =>
      rw [evalBoolNode_and_pooled_iff hwf htyp M ρ han hoA haA] at hna
      apply Classical.byContradiction
      intro hnone
      apply hna
      intro k hk pk hpk
      obtain ⟨pk', lk, ln, hpk', hlk, hln, hoN, haN, rfl⟩ := hall k hk
      rw [hpk, Option.some.injEq] at hpk'; subst hpk'
      apply Classical.byContradiction
      intro hnpk
      apply hnone
      refine ⟨1 + k, by omega, lk, by rwa [← Nat.add_assoc], ?_⟩
      rw [evalBoolNode_not_iff hwf htyp M ρ hln hoN haN]
      exact hnpk
  · cases Classical.em (evalBoolNode (probToDag prob) M ρ ln0.a0) with
    | inr hno =>
      refine ⟨0, by omega, l0, by simpa using hl0, ?_⟩
      rw [evalBoolNode_not_iff hwf htyp M ρ hln0 hoN haN]
      exact hno
    | inl ho =>
      obtain ⟨k, hk, pk, hpk, hp⟩ := (evalBoolNode_or_pooled_iff hwf htyp M ρ hon hoO haO).mp ho
      obtain ⟨pk', hpk', hlk⟩ := hall k hk
      rw [hpk, Option.some.injEq] at hpk'; subst hpk'
      exact ⟨1 + k, by omega, pk, by rwa [← Nat.add_assoc], hp⟩

/-! ## 5. Transport from `extendDag prob cert` to `probToDag prob` via `restrictCertModel` -/

private theorem updateList_restrictCertModel {prob : SundanceProb} {cert : SundanceCert}
    (M : Model (dagToSig (extendDag prob cert)))
    (vs : List (Nat × SmtSort)) (args : ArgsVal M.R M.U M.D (vs.map Prod.snd)) (ρ : VarEnv M) :
    (VarEnv.updateList (M := restrictCertModel prob cert M) ρ vs args : VarEnv M) =
      VarEnv.updateList (M := M) ρ vs args := by
  induction vs generalizing ρ with
  | nil => cases args; rfl
  | cons v rest ih =>
    rcases v with ⟨vid, σ⟩
    cases args with
    | cons a restArgs => exact ih restArgs _

private theorem decodeLimbsNat_append_left' {a b : Array UInt64} (off : Nat) :
    ∀ k, off + k ≤ a.size → decodeLimbsNat (a ++ b) off k = decodeLimbsNat a off k
  | 0, _ => rfl
  | k + 1, hle => by
    unfold decodeLimbsNat
    have hget : (a ++ b).getD off 0 = a.getD off 0 := by
      simp [Array.getD_eq_getD_getElem?, Array.getElem?_append_left (by omega : off < a.size)]
    rw [hget, decodeLimbsNat_append_left' (off + 1) k (by omega)]

private theorem decodeRealLit?_append_left' {R : Type} [RealField R]
    {a b : Array UInt64} (off cnt : Nat) (hle : off + cnt ≤ a.size) :
    decodeRealLit? (R := R) (a ++ b) off cnt = decodeRealLit? (R := R) a off cnt := by
  unfold decodeRealLit?
  have hle' : off + cnt ≤ (a ++ b).size := by simp; omega
  rw [array_extract_append_left a b off (off + cnt) hle,
      ite_eq_left_iff.mpr (fun h => (h hle').elim),
      ite_eq_left_iff.mpr (fun h => (h hle).elim)]

private theorem castVal?_restrictCertModel {prob : SundanceProb} {cert : SundanceCert}
    (M : Model (dagToSig (extendDag prob cert))) (σ : SmtSort) :
    @castVal? _ M σ = @castVal? _ (restrictCertModel prob cert M) σ := by
  funext v
  cases v with
  | none => rfl
  | some sv => rcases sv with ⟨τ, x⟩; unfold castVal?; split <;> rfl

private theorem evalBinaryOp_restrictCertModel {prob : SundanceProb} {cert : SundanceCert}
    (M : Model (dagToSig (extendDag prob cert))) (op : NodeOp)
    (v0 v1 : Σ σ : SmtSort, M.Val σ) :
    evalBinaryOp M op v0 v1 = evalBinaryOp (restrictCertModel prob cert M) op v0 v1 := by
  rcases v0 with ⟨σ0, x0⟩
  rcases v1 with ⟨σ1, x1⟩
  unfold evalBinaryOp
  cases op <;> first
    | rfl
    | (cases σ0 <;> first | rfl | (cases σ1 <;> first | rfl | (dsimp only; split <;> rfl)))

private theorem sig_funs_get_extendDag_eq_arity0 {prob : SundanceProb} {cert : SundanceCert}
    {symId : Nat} (hlt : symId < prob.syms.size) {sr : SymRec}
    (hsr : prob.syms[symId]? = some sr) (har0 : sr.arity = 0)
    (hret : sr.retSort.toNat < prob.sorts.size) :
    have h1 : symId < (probToSig prob).funs.length := by
      simp [probToSig, dagToSig, probToDag]; exact hlt
    have h2 : symId < (dagToSig (extendDag prob cert)).funs.length := by
      simp [dagToSig, extendDag]; omega
    (probToSig prob).funs.get ⟨symId, h1⟩ =
      (dagToSig (extendDag prob cert)).funs.get ⟨symId, h2⟩ := by
  intro h1 h2
  simp only [probToSig, dagToSig, probToDag, extendDag, List.get_eq_getElem, List.getElem_map]
  have hget1 : prob.syms.toList[symId]'(by simpa using hlt) = sr := by
    rw [Array.getElem?_eq_getElem hlt, Option.some.injEq] at hsr; simpa using hsr
  have hget2 : (prob.syms ++ cert.symsX.map (rebaseCertSym prob.pool.size)).toList[symId]'(by
      simp; omega) = sr := by
    rw [Array.getElem_toList, Array.getElem_append_left hlt]
    rw [Array.getElem?_eq_getElem hlt, Option.some.injEq] at hsr; exact hsr
  rw [hget1, hget2]
  unfold decodeSymFunSig
  have harN : sr.arity.toNat = 0 := by rw [har0]; rfl
  rw [harN, resolveSort_append_left prob.sorts cert.sortsX sr.retSort.toNat hret]
  rfl

private theorem decodeBinderVars_extendDag_of_typed {prob : SundanceProb} {cert : SundanceCert}
    (hwf : ProbDagWf prob) (off : Nat) :
    ∀ k, off + k ≤ prob.pool.size →
      (∀ j < k, ∃ vtid, prob.pool[off + j]? = some vtid ∧
        ∃ vn, prob.nodes[vtid.toNat]? = some vn ∧
          vn.ar = .symRef ∧ vn.op = NodeOp.symRef.toUInt16 ∧ vn.a1 = 0 ∧
          ∃ srec, prob.syms[vn.a0.toNat]? = some srec ∧
            srec.kind = .varSym ∧ srec.arity = 0 ∧ srec.retSort = vn.sortId) →
      decodeBinderVars (extendDag prob cert) off k =
        decodeBinderVars (probToDag prob) off k
  | 0, _, _ => rfl
  | k + 1, hle, hall => by
    obtain ⟨vtid, hvtid, vn, hvn, har, hop, ha1, srec, hsrec, hvk, _, hret⟩ := hall 0 (by omega)
    simp only [Nat.add_zero] at hvtid
    have hvLt : vtid.toNat < prob.nodes.size := by
      cases Nat.lt_or_ge vtid.toNat prob.nodes.size with
      | inl h => exact h
      | inr h => rw [Array.getElem?_eq_none h] at hvn; cases hvn
    have hsLt : vn.a0.toNat < prob.syms.size := by
      cases Nat.lt_or_ge vn.a0.toNat prob.syms.size with
      | inl h => exact h
      | inr h => rw [Array.getElem?_eq_none h] at hsrec; cases hsrec
    have hsidLt : vn.sortId.toNat < prob.sorts.size := (hwf.1.2 vtid.toNat hvLt vn hvn).2.1
    have hgetP : (extendDag prob cert).pool[off]? = some vtid := by
      simp [extendDag, Array.getElem?_append_left (by omega : off < prob.pool.size), hvtid]
    have hgetN : (extendDag prob cert).nodes[vtid.toNat]? = some vn := by
      simp [extendDag, Array.getElem?_append_left hvLt, hvn]
    have hgetS : (extendDag prob cert).syms[vn.a0.toNat]? = some srec := by
      simp [extendDag, Array.getElem?_append_left hsLt, hsrec]
    have hres : resolveSort (extendDag prob cert).sorts vn.sortId.toNat =
        resolveSort prob.sorts vn.sortId.toNat :=
      resolveSort_append_left prob.sorts cert.sortsX vn.sortId.toNat hsidLt
    have hrest := decodeBinderVars_extendDag_of_typed (cert := cert) hwf (off + 1) k
      (by omega) (fun j hj => by
        have := hall (j + 1) (by omega)
        rwa [show off + (j + 1) = off + 1 + j by omega] at this)
    unfold decodeBinderVars
    simp only [Option.bind_eq_bind, hgetP, probToDag, hvtid, Option.bind_some,
      hgetN, hvn, har, hop, ha1, hgetS, hsrec, hvk, hret, hres, hrest]

theorem evalDagNode_restrictCertModel_of_probTyped {prob : SundanceProb} {cert : SundanceCert}
    (hwf : ProbDagWf prob) (htyp : ProbTyped prob)
    (M : Model (dagToSig (extendDag prob cert))) :
    ∀ i < prob.nodes.size, ∀ ρ : VarEnv M,
      evalDagNode (extendDag prob cert) M ρ i =
        evalDagNode (probToDag prob) (restrictCertModel prob cert M) ρ i := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro hi ρ
    obtain ⟨n, hn, sr, hsr, hbody⟩ := htyp.2 i hi
    have ⟨hopSome, hsidLt, hchLt⟩ := hwf.1.2 i hi n hn
    simp only [probToDag] at hsidLt
    obtain ⟨op, hop⟩ := Option.isSome_iff_exists.mp hopSome
    obtain ⟨_, resSort, hresSort, _⟩ := hwf.1.1 n.sortId.toNat hsidLt
    have hnE : (extendDag prob cert).nodes[i]? = some n := by
      simp [extendDag, Array.getElem?_append_left hi, hn]
    have hnR : (probToDag prob).nodes[i]? = some n := hn
    have hresE : resolveSort (extendDag prob cert).sorts n.sortId.toNat = some resSort := by
      dsimp only [probToDag] at hresSort
      simpa [extendDag,
        resolveSort_append_left prob.sorts cert.sortsX n.sortId.toNat hsidLt] using hresSort
    have hresR : resolveSort (probToDag prob).sorts n.sortId.toNat = some resSort := hresSort
    have hL := evalDagNode.eq_def (dag := extendDag prob cert) (M := M) (ρ := ρ) (i := i)
    have hR := evalDagNode.eq_def (dag := probToDag prob)
      (M := restrictCertModel prob cert M) (ρ := ρ) (i := i)
    rw [hL, hR, hnE, hnR]
    dsimp only
    rw [hop, hresE, hresR]
    dsimp only
    cases har : n.ar with
    | inline0 =>
      rfl
    | symRef =>
      rw [har] at hbody
      obtain ⟨ho, ha1, sym, hsym, har0, hret⟩ := hbody
      rw [ho, NodeOp.ofUInt16?_toUInt16, Option.some.injEq] at hop; subst hop
      have hsLt : n.a0.toNat < prob.syms.size := by
        cases Nat.lt_or_ge n.a0.toNat prob.syms.size with
        | inl h => exact h
        | inr h => rw [Array.getElem?_eq_none h] at hsym; cases hsym
      have hsymE : (extendDag prob cert).syms[n.a0.toNat]? = some sym := by
        simp [extendDag, Array.getElem?_append_left hsLt, hsym]
      have hsymR : (probToDag prob).syms[n.a0.toNat]? = some sym := hsym
      have hbadF : ((NodeOp.symRef != NodeOp.symRef) || (n.a1 != 0)) = false := by
        simp [ha1]; decide
      have hsrF : ((sym.arity != 0) || (sym.retSort != n.sortId)) = false := by simp [har0, hret]
      dsimp only
      conv => lhs; rw [ite_eq_right_iff.mpr (fun h => by rw [hbadF] at h; cases h), hsymE]
      conv => rhs; rw [ite_eq_right_iff.mpr (fun h => by rw [hbadF] at h; cases h), hsymR]
      dsimp only
      conv => lhs; rw [ite_eq_right_iff.mpr (fun h => by rw [hsrF] at h; cases h)]
      conv => rhs; rw [ite_eq_right_iff.mpr (fun h => by rw [hsrF] at h; cases h)]
      cases hk : sym.kind with
      | varSym =>
        have hvt : (SymKind.varSym == SymKind.varSym) = true := rfl
        conv => lhs; rw [ite_eq_left_iff.mpr (fun h => (h hvt).elim)]
        conv => rhs; rw [ite_eq_left_iff.mpr (fun h => (h hvt).elim)]
        rfl
      | funSym | ctorSym | selSym =>
        have hvf : (sym.kind == SymKind.varSym) = false := by rw [hk]; rfl
        rw [hk] at hvf
        conv => lhs; rw [ite_eq_right_iff.mpr (fun h => by rw [hvf] at h; cases h)]
        conv => rhs; rw [ite_eq_right_iff.mpr (fun h => by rw [hvf] at h; cases h)]
        have h1 : n.a0.toNat < (probToSig prob).funs.length := by
          simp [probToSig, dagToSig, probToDag]; exact hsLt
        have h2 : n.a0.toNat < (dagToSig (extendDag prob cert)).funs.length := by
          simp [dagToSig, extendDag]; omega
        have heq := sig_funs_get_extendDag_eq_arity0 (cert := cert) hsLt hsym har0
          (by rw [hret]; exact hsidLt)
        exact (evalSymApply_restrictCertModel M h1 h2 heq.symm []).symm
    | literal =>
      rw [har] at hbody
      obtain ⟨hlLe, _⟩ := hbody
      have hlLeE : n.a0.toNat + n.a1.toNat ≤ (extendDag prob cert).lits.size := by
        simp [extendDag]; omega
      have hlLeR : n.a0.toNat + n.a1.toNat ≤ (probToDag prob).lits.size := hlLe
      have hdl : decodeLimbsNat (extendDag prob cert).lits n.a0.toNat n.a1.toNat =
          decodeLimbsNat (probToDag prob).lits n.a0.toNat n.a1.toNat :=
        decodeLimbsNat_append_left' n.a0.toNat n.a1.toNat hlLe
      have hrl : @decodeRealLit? M.R M.realField (extendDag prob cert).lits n.a0.toNat n.a1.toNat =
          @decodeRealLit? (restrictCertModel prob cert M).R
            (restrictCertModel prob cert M).realField
            (probToDag prob).lits n.a0.toNat n.a1.toNat :=
        @decodeRealLit?_append_left' M.R M.realField prob.lits cert.litX n.a0.toNat n.a1.toNat hlLe
      dsimp only
      rw [ite_eq_left_iff.mpr (fun h => (h hlLeE).elim),
          ite_eq_left_iff.mpr (fun h => (h hlLeR).elim), hdl, hrl]
      rfl
    | inline1 =>
      rw [har] at hbody
      obtain ⟨c0, hc0, sk0, hsk0, hcases⟩ := hbody
      have h0 : n.a0.toNat < i := hchLt n.a0.toNat (by simp [dagNodeChildIds, har])
      simp only [h0, ↓reduceDIte, ih n.a0.toNat h0 (by omega) ρ]
      cases hv0 : evalDagNode (probToDag prob) (restrictCertModel prob cert M) ρ n.a0.toNat with
      | none => rfl
      | some v0 =>
        rcases hcases with ⟨ho, _, _⟩ | ⟨ho, _, _⟩ | ⟨ho, _, _⟩ | ⟨ho, _, _⟩ |
          ⟨ho, _, _, dsym, hdsym, hret, hpl, hargs⟩
        · rw [ho, NodeOp.ofUInt16?_toUInt16, Option.some.injEq] at hop; subst hop
          rcases v0 with ⟨σ0, x0⟩; cases σ0 <;> rfl
        · rw [ho, NodeOp.ofUInt16?_toUInt16, Option.some.injEq] at hop; subst hop
          rcases v0 with ⟨σ0, x0⟩; cases σ0 <;> rfl
        · rw [ho, NodeOp.ofUInt16?_toUInt16, Option.some.injEq] at hop; subst hop
          rcases v0 with ⟨σ0, x0⟩; cases σ0 <;> rfl
        · rw [ho, NodeOp.ofUInt16?_toUInt16, Option.some.injEq] at hop; subst hop
          rcases v0 with ⟨σ0, x0⟩; cases σ0 <;> rfl
        · rw [ho, NodeOp.ofUInt16?_toUInt16, Option.some.injEq] at hop; subst hop
          rcases v0 with ⟨σ, v⟩
          cases σ <;> try rfl
          rename_i dtId_val
          have hsLt : n.a1.toNat < prob.syms.size := by
            cases Nat.lt_or_ge n.a1.toNat prob.syms.size with
            | inl h => exact h
            | inr h => rw [Array.getElem?_eq_none h] at hdsym; cases hdsym
          have h1 : n.a1.toNat < (probToSig prob).funs.length := by
            simp [probToSig, dagToSig, probToDag]; exact hsLt
          have h2 : n.a1.toNat < (dagToSig (extendDag prob cert)).funs.length := by
            simp [dagToSig, extendDag]; omega
          have heq := sig_funs_get_extendDag_eq (cert := cert) hsLt hdsym hret hpl hargs
          unfold evalUnaryOp; dsimp only
          have hiff : isCtorVal M dtId_val n.a1.toNat v ↔
              isCtorVal (restrictCertModel prob cert M) dtId_val n.a1.toNat v := by
            cases M with
            | mk R rf U uNe D dNe sym dz mz dr =>
              exact isCtorVal_iff_of_sameCarriers h2 h1 heq.symm
                (fun a => by
                  have h := restrictCertModel_symApply_eq
                    ⟨R, rf, U, uNe, D, dNe, sym, dz, mz, dr⟩ h1 h2 heq.symm a
                  simp only [Model.symApply, castSortVal] at h
                  exact h) v
          exact congrArg (fun p => some (⟨.bool, p⟩ : Σ σ, M.Val σ)) (propext hiff)
    | inline2 =>
      rw [har] at hbody
      obtain ⟨c0, c1, hc0, hc1, sk0, sk1, hsk0, hsk1, hcases⟩ := hbody
      have h0 : n.a0.toNat < i := hchLt n.a0.toNat (by simp [dagNodeChildIds, har])
      have h1 : n.a1.toNat < i := hchLt n.a1.toNat (by simp [dagNodeChildIds, har])
      simp only [h0, h1, ↓reduceDIte, ih n.a0.toNat h0 (by omega) ρ, ih n.a1.toNat h1 (by omega) ρ]
      have hnidx : isIndexedInline2Op op = false := by
        rcases hcases with ⟨ho, _, _, _⟩ | ⟨ho, _, _⟩ | ⟨ho, _, _, _⟩ | ⟨ho, _, _, _⟩ |
          ⟨ho, _, _, _⟩ | ⟨ho, _, _, _⟩ | ⟨ho, _, _, _⟩
        · rcases ho with ho | ho | ho | ho <;>
            (rw [ho, NodeOp.ofUInt16?_toUInt16, Option.some.injEq] at hop; subst hop; rfl)
        · rcases ho with ho | ho <;>
            (rw [ho, NodeOp.ofUInt16?_toUInt16, Option.some.injEq] at hop; subst hop; rfl)
        · rcases ho with ho | ho | ho <;>
            (rw [ho, NodeOp.ofUInt16?_toUInt16, Option.some.injEq] at hop; subst hop; rfl)
        · rcases ho with ho | ho | ho | ho <;>
            (rw [ho, NodeOp.ofUInt16?_toUInt16, Option.some.injEq] at hop; subst hop; rfl)
        · rcases ho with ho | ho | ho <;>
            (rw [ho, NodeOp.ofUInt16?_toUInt16, Option.some.injEq] at hop; subst hop; rfl)
        · rcases ho with ho | ho | ho | ho <;>
            (rw [ho, NodeOp.ofUInt16?_toUInt16, Option.some.injEq] at hop; subst hop; rfl)
        · rcases ho with ho | ho | ho <;>
            (rw [ho, NodeOp.ofUInt16?_toUInt16, Option.some.injEq] at hop; subst hop; rfl)
      simp only [hnidx, Bool.false_eq_true, ↓reduceIte]
      cases evalDagNode (probToDag prob) (restrictCertModel prob cert M) ρ n.a0.toNat with
      | none => rfl
      | some v0 =>
        cases evalDagNode (probToDag prob) (restrictCertModel prob cert M) ρ n.a1.toNat with
        | none => rfl
        | some v1 => exact evalBinaryOp_restrictCertModel M op v0 v1
    | pooled =>
      rw [har] at hbody
      obtain ⟨hpLe, hcases⟩ := hbody
      have hpLeE : n.a0.toNat + n.a1.toNat ≤ (extendDag prob cert).pool.size := by
        simp [extendDag]; omega
      have hpLeR : n.a0.toNat + n.a1.toNat ≤ (probToDag prob).pool.size := hpLe
      rw [ite_eq_left_iff.mpr (fun h => (h hpLeE).elim),
          ite_eq_left_iff.mpr (fun h => (h hpLeR).elim)]
      rcases hcases with ⟨hq, h2, _, hallB⟩ | ⟨ho, _, _⟩ | ⟨ho, _, _⟩ | ⟨ho, _, _⟩ | ⟨ho, _, _⟩
      · have hgetB : (extendDag prob cert).pool[n.a0.toNat + (n.a1.toNat - 1)]? =
            (probToDag prob).pool[n.a0.toNat + (n.a1.toNat - 1)]? := by
          simp [extendDag, probToDag, Array.getElem?_append_left
            (by omega : n.a0.toNat + (n.a1.toNat - 1) < prob.pool.size)]
        have hdb := decodeBinderVars_extendDag_of_typed (cert := cert) hwf n.a0.toNat
          (n.a1.toNat - 1) (by omega) hallB
        rcases hq with ho | ho
        · rw [ho, NodeOp.ofUInt16?_toUInt16, Option.some.injEq] at hop; subst hop
          dsimp only
          rw [ite_eq_left_iff.mpr (fun h => (h h2).elim), hgetB, hdb]
          split
          · rename_i hbodyLt
            cases decodeBinderVars (probToDag prob) n.a0.toNat (n.a1.toNat - 1) with
            | none => rfl
            | some vs =>
              dsimp only
              split
              · have hsub : ∀ p q : Prop, p = q →
                    some (⟨.bool, p⟩ : Σ σ, M.Val σ) =
                      some (⟨.bool, q⟩ : Σ σ, (restrictCertModel prob cert M).Val σ) := by
                  rintro _ _ rfl; rfl
                apply hsub; unfold evalForall; apply propext
                constructor <;> intro h a
                · have h' := h a; dsimp only at h' ⊢
                  have hih := (ih _ hbodyLt (by omega) (VarEnv.updateList (M := M) ρ vs a)).trans
                    (congrArg (fun ρ' =>
                      evalDagNode (probToDag prob) (restrictCertModel prob cert M) ρ'
                      (((probToDag prob).pool[n.a0.toNat + (n.a1.toNat - 1)]?).getD 0).toNat)
                      (updateList_restrictCertModel M vs a ρ).symm)
                  cases hev1 : evalDagNode (extendDag prob cert) M
                    (VarEnv.updateList (M := M) ρ vs a)
                      (((probToDag prob).pool[n.a0.toNat + (n.a1.toNat - 1)]?).getD 0).toNat with
                  | none => rw [hev1] at h' hih; rw [← hih]; exact h'
                  | some v1 =>
                    rw [hev1] at h' hih; rw [← hih]
                    rcases v1 with ⟨σ, val⟩; cases σ <;> exact h'
                · have h' := h a; dsimp only at h' ⊢
                  have hih := (ih _ hbodyLt (by omega) (VarEnv.updateList (M := M) ρ vs a)).trans
                    (congrArg (fun ρ' =>
                      evalDagNode (probToDag prob) (restrictCertModel prob cert M) ρ'
                      (((probToDag prob).pool[n.a0.toNat + (n.a1.toNat - 1)]?).getD 0).toNat)
                      (updateList_restrictCertModel M vs a ρ).symm)
                  cases hev1 : evalDagNode (extendDag prob cert) M
                    (VarEnv.updateList (M := M) ρ vs a)
                      (((probToDag prob).pool[n.a0.toNat + (n.a1.toNat - 1)]?).getD 0).toNat with
                  | none => rw [hev1] at hih; rw [← hih] at h'; exact h'
                  | some v1 =>
                    rw [hev1] at hih; rw [← hih] at h'
                    rcases v1 with ⟨σ, val⟩; cases σ <;> exact h'
              · rfl
          · rfl
        · rw [ho, NodeOp.ofUInt16?_toUInt16, Option.some.injEq] at hop; subst hop
          dsimp only
          rw [ite_eq_left_iff.mpr (fun h => (h h2).elim), hgetB, hdb]
          split
          · rename_i hbodyLt
            cases decodeBinderVars (probToDag prob) n.a0.toNat (n.a1.toNat - 1) with
            | none => rfl
            | some vs =>
              dsimp only
              split
              · have hsub : ∀ p q : Prop, p = q →
                    some (⟨.bool, p⟩ : Σ σ, M.Val σ) =
                      some (⟨.bool, q⟩ : Σ σ, (restrictCertModel prob cert M).Val σ) := by
                  rintro _ _ rfl; rfl
                apply hsub; unfold evalExists; apply propext
                constructor <;> rintro ⟨a, h'⟩
                · refine ⟨a, ?_⟩; dsimp only at h' ⊢
                  have hih := (ih _ hbodyLt (by omega) (VarEnv.updateList (M := M) ρ vs a)).trans
                    (congrArg (fun ρ' =>
                      evalDagNode (probToDag prob) (restrictCertModel prob cert M) ρ'
                      (((probToDag prob).pool[n.a0.toNat + (n.a1.toNat - 1)]?).getD 0).toNat)
                      (updateList_restrictCertModel M vs a ρ).symm)
                  cases hev1 : evalDagNode (extendDag prob cert) M
                    (VarEnv.updateList (M := M) ρ vs a)
                      (((probToDag prob).pool[n.a0.toNat + (n.a1.toNat - 1)]?).getD 0).toNat with
                  | none => rw [hev1] at h' hih; rw [← hih]; exact h'
                  | some v1 =>
                    rw [hev1] at h' hih; rw [← hih]
                    rcases v1 with ⟨σ, val⟩; cases σ <;> exact h'
                · refine ⟨a, ?_⟩; dsimp only at h' ⊢
                  have hih := (ih _ hbodyLt (by omega) (VarEnv.updateList (M := M) ρ vs a)).trans
                    (congrArg (fun ρ' =>
                      evalDagNode (probToDag prob) (restrictCertModel prob cert M) ρ'
                      (((probToDag prob).pool[n.a0.toNat + (n.a1.toNat - 1)]?).getD 0).toNat)
                      (updateList_restrictCertModel M vs a ρ).symm)
                  cases hev1 : evalDagNode (extendDag prob cert) M
                    (VarEnv.updateList (M := M) ρ vs a)
                      (((probToDag prob).pool[n.a0.toNat + (n.a1.toNat - 1)]?).getD 0).toNat with
                  | none => rw [hev1] at hih; rw [← hih] at h'; exact h'
                  | some v1 =>
                    rw [hev1] at hih; rw [← hih] at h'
                    rcases v1 with ⟨σ, val⟩; cases σ <;> exact h'
              · rfl
          · rfl
      · rw [ho, NodeOp.ofUInt16?_toUInt16, Option.some.injEq] at hop; subst hop
        dsimp only
        have hextr : (extendDag prob cert).pool.extract n.a0.toNat (n.a0.toNat + n.a1.toNat) =
            (probToDag prob).pool.extract n.a0.toNat (n.a0.toNat + n.a1.toNat) :=
          array_extract_append_left prob.pool cert.poolX _ _ hpLe
        have hvalsEq :
            (((probToDag prob).pool.extract n.a0.toNat
              (n.a0.toNat + n.a1.toNat)).toList.map fun cid =>
              if _ : cid.toNat < i then evalDagNode (extendDag prob cert) M ρ cid.toNat else none) =
            (((probToDag prob).pool.extract n.a0.toNat
              (n.a0.toNat + n.a1.toNat)).toList.map fun cid =>
              if _ : cid.toNat < i then
                evalDagNode (probToDag prob) (restrictCertModel prob cert M) ρ cid.toNat
              else none) := by
          apply List.map_congr_left; intro cid _; split
          · rename_i hlt; exact ih cid.toNat hlt (by omega) ρ
          · rfl
        rw [hextr, hvalsEq]
        unfold evalPooledOp
        generalize
          (((probToDag prob).pool.extract n.a0.toNat
              (n.a0.toNat + n.a1.toNat)).toList.map fun cid =>
            if _ : cid.toNat < i then
              evalDagNode (probToDag prob) (restrictCertModel prob cert M) ρ cid.toNat
            else none) = vs
        cases vs with
        | nil => rfl
        | cons a t1 =>
          cases a with
          | none => rfl
          | some sa =>
            rcases sa with ⟨σa, xa⟩
            cases σa <;> try rfl
            cases t1 with
            | nil => rfl
            | cons b t2 =>
              cases b with
              | none => rfl
              | some sb =>
                cases t2 with
                | nil => rfl
                | cons c t3 =>
                  cases c with
                  | none => rfl
                  | some sc =>
                    cases t3 with
                    | nil =>
                      rcases sb with ⟨σb, xb⟩; rcases sc with ⟨σc, xc⟩
                      dsimp only; split <;> rfl
                    | cons _ _ => rfl
      · have hextr : (extendDag prob cert).pool.extract n.a0.toNat (n.a0.toNat + n.a1.toNat) =
            (probToDag prob).pool.extract n.a0.toNat (n.a0.toNat + n.a1.toNat) :=
          array_extract_append_left prob.pool cert.poolX _ _ hpLe
        have hvalsEq :
            (((probToDag prob).pool.extract n.a0.toNat
              (n.a0.toNat + n.a1.toNat)).toList.map fun cid =>
              if _ : cid.toNat < i then evalDagNode (extendDag prob cert) M ρ cid.toNat else none) =
            (((probToDag prob).pool.extract n.a0.toNat
              (n.a0.toNat + n.a1.toNat)).toList.map fun cid =>
              if _ : cid.toNat < i then
                evalDagNode (probToDag prob) (restrictCertModel prob cert M) ρ cid.toNat
              else none) := by
          apply List.map_congr_left; intro cid _; split
          · rename_i hlt; exact ih cid.toNat hlt (by omega) ρ
          · rfl
        rcases ho with ho | ho | ho <;>
          (rw [ho, NodeOp.ofUInt16?_toUInt16, Option.some.injEq] at hop; subst hop;
           dsimp only; rw [hextr, hvalsEq]; unfold evalPooledOp;
           dsimp only; rw [castVal?_restrictCertModel M .bool]; rfl)
      · rw [ho, NodeOp.ofUInt16?_toUInt16, Option.some.injEq] at hop; subst hop
        dsimp only
        have hextr : (extendDag prob cert).pool.extract n.a0.toNat (n.a0.toNat + n.a1.toNat) =
            (probToDag prob).pool.extract n.a0.toNat (n.a0.toNat + n.a1.toNat) :=
          array_extract_append_left prob.pool cert.poolX _ _ hpLe
        have hvalsEq :
            (((probToDag prob).pool.extract n.a0.toNat
              (n.a0.toNat + n.a1.toNat)).toList.map fun cid =>
              if _ : cid.toNat < i then evalDagNode (extendDag prob cert) M ρ cid.toNat else none) =
            (((probToDag prob).pool.extract n.a0.toNat
              (n.a0.toNat + n.a1.toNat)).toList.map fun cid =>
              if _ : cid.toNat < i then
                evalDagNode (probToDag prob) (restrictCertModel prob cert M) ρ cid.toNat
              else none) := by
          apply List.map_congr_left; intro cid _; split
          · rename_i hlt; exact ih cid.toNat hlt (by omega) ρ
          · rfl
        rw [hextr, hvalsEq]; unfold evalPooledOp
        dsimp only; rw [castVal?_restrictCertModel M .int]; rfl
      · rw [ho, NodeOp.ofUInt16?_toUInt16, Option.some.injEq] at hop; subst hop
        dsimp only
        have hextr : (extendDag prob cert).pool.extract n.a0.toNat (n.a0.toNat + n.a1.toNat) =
            (probToDag prob).pool.extract n.a0.toNat (n.a0.toNat + n.a1.toNat) :=
          array_extract_append_left prob.pool cert.poolX _ _ hpLe
        have hvalsEq :
            (((probToDag prob).pool.extract n.a0.toNat
              (n.a0.toNat + n.a1.toNat)).toList.map fun cid =>
              if _ : cid.toNat < i then evalDagNode (extendDag prob cert) M ρ cid.toNat else none) =
            (((probToDag prob).pool.extract n.a0.toNat
              (n.a0.toNat + n.a1.toNat)).toList.map fun cid =>
              if _ : cid.toNat < i then
                evalDagNode (probToDag prob) (restrictCertModel prob cert M) ρ cid.toNat
              else none) := by
          apply List.map_congr_left; intro cid _; split
          · rename_i hlt; exact ih cid.toNat hlt (by omega) ρ
          · rfl
        rw [hextr, hvalsEq]; unfold evalPooledOp
        dsimp only; rw [castVal?_restrictCertModel M .real]; rfl
    | symApp =>
      rw [har] at hbody
      obtain ⟨hge1, hpLe, symId, hsymIdP, sym, hsym, harEq, hret, hsymPool, hargs⟩ := hbody
      have hpLeE : n.a0.toNat + n.a1.toNat ≤ (extendDag prob cert).pool.size := by
        simp [extendDag]; omega
      have hcond1 : (1 ≤ n.a1.toNat &&
          n.a0.toNat + n.a1.toNat ≤ (extendDag prob cert).pool.size) = true := by
        simp [hge1, hpLeE]
      have hcond2 : (1 ≤ n.a1.toNat &&
          n.a0.toNat + n.a1.toNat ≤ (probToDag prob).pool.size) = true := by
        simp [probToDag, hge1, hpLe]
      have hgetD1 : ((extendDag prob cert).pool.getD n.a0.toNat 0).toNat = symId.toNat := by
        simp [extendDag, Array.getD_eq_getD_getElem?,
          Array.getElem?_append_left (by omega : n.a0.toNat < prob.pool.size), hsymIdP]
      have hgetD2 : ((probToDag prob).pool.getD n.a0.toNat 0).toNat = symId.toNat := by
        simp [probToDag, Array.getD_eq_getD_getElem?, hsymIdP]
      have hextr : (extendDag prob cert).pool.extract (n.a0.toNat + 1) (n.a0.toNat + n.a1.toNat) =
          (probToDag prob).pool.extract (n.a0.toNat + 1) (n.a0.toNat + n.a1.toNat) :=
        array_extract_append_left prob.pool cert.poolX _ _ hpLe
      have hvalsEq :
          (((probToDag prob).pool.extract (n.a0.toNat + 1)
              (n.a0.toNat + n.a1.toNat)).toList.map fun cid =>
            if _ : cid.toNat < i then evalDagNode (extendDag prob cert) M ρ cid.toNat else none) =
          (((probToDag prob).pool.extract (n.a0.toNat + 1)
              (n.a0.toNat + n.a1.toNat)).toList.map fun cid =>
            if _ : cid.toNat < i then
              evalDagNode (probToDag prob) (restrictCertModel prob cert M) ρ cid.toNat
            else none) := by
        apply List.map_congr_left; intro cid _; split
        · rename_i hlt; exact ih cid.toNat hlt (by omega) ρ
        · rfl
      rw [ite_eq_left_iff.mpr (fun h => (h hcond1).elim),
          ite_eq_left_iff.mpr (fun h => (h hcond2).elim), hgetD1, hgetD2, hextr, hvalsEq]
      have hsLt : symId.toNat < prob.syms.size := by
        cases Nat.lt_or_ge symId.toNat prob.syms.size with
        | inl h => exact h
        | inr h => rw [Array.getElem?_eq_none h] at hsym; cases hsym
      have h1 : symId.toNat < (probToSig prob).funs.length := by
        simp [probToSig, dagToSig, probToDag]; exact hsLt
      have h2 : symId.toNat < (dagToSig (extendDag prob cert)).funs.length := by
        simp [dagToSig, extendDag]; omega
      have hargSorts : ∀ k < sym.arity.toNat, ∃ sid,
          prob.pool[sym.argPoolOff.toNat + k]? = some sid ∧ sid.toNat < prob.sorts.size := by
        intro k hk
        obtain ⟨pk, _, ck, hck, hcs⟩ := hargs k hk
        have hckLt : pk.toNat < prob.nodes.size := by
          cases Nat.lt_or_ge pk.toNat prob.nodes.size with
          | inl h => exact h
          | inr h => rw [Array.getElem?_eq_none h] at hck; cases hck
        exact ⟨ck.sortId, hcs, (hwf.1.2 pk.toNat hckLt ck hck).2.1⟩
      have heq := sig_funs_get_extendDag_eq (cert := cert) hsLt hsym
        (by rw [hret]; exact hsidLt) hsymPool hargSorts
      exact (evalSymApply_restrictCertModel M h1 h2 heq.symm _).symm

theorem evalBoolNode_restrictCertModel_of_probTyped {prob : SundanceProb} {cert : SundanceCert}
    (hwf : ProbDagWf prob) (htyp : ProbTyped prob)
    (M : Model (dagToSig (extendDag prob cert))) {tid : TermId}
    (hlt : tid.toNat < prob.nodes.size) :
    evalBoolNode (extendDag prob cert) M (defaultVarEnv M) tid ↔
      evalBoolNode (probToDag prob) (restrictCertModel prob cert M)
        (defaultVarEnv (restrictCertModel prob cert M)) tid := by
  unfold evalBoolNode
  rw [defaultVarEnv_restrictCertModel,
      evalDagNode_restrictCertModel_of_probTyped hwf htyp M tid.toNat hlt (defaultVarEnv M)]
  cases evalDagNode (probToDag prob) (restrictCertModel prob cert M)
      (defaultVarEnv M) tid.toNat with
  | none => rfl
  | some v => rcases v with ⟨σ, val⟩; cases σ <;> rfl

theorem evalProb_restrictCertModel_of_probTyped {prob : SundanceProb} {cert : SundanceCert}
    (hwf : ProbDagWf prob) (htyp : ProbTyped prob)
    (M : Model (dagToSig (extendDag prob cert)))
    (hext : EvalProbInExt prob cert M) :
    evalProb prob (restrictCertModel prob cert M) := by
  refine ⟨restrictCertModel_dtModelAxioms hwf.2.2.2 M hext.1, fun tid htid => ?_⟩
  exact (evalBoolNode_restrictCertModel_of_probTyped hwf htyp M
    (hwf.2.1 tid htid)).mp (hext.2 tid htid)

/-- Lift any `probToDag`-level single-step soundness proof (valid for all `probToSig` models)
to the full `extendDag prob cert` `StepConclSound` obligation. -/
theorem stepConclSound_of_probDag {prob : SundanceProb} {cert : SundanceCert}
    {factTerms : List (BitVec 32)} {stepIdx : Nat} {step : DecodedStep}
    (hwf : ProbDagWf prob) (htyp : ProbTyped prob)
    (hstep : cert.steps[stepIdx]? = some step)
    (hconclLt : step.hdr.concl.toNat < prob.nodes.size)
    (hsound : ∀ (M₀ : Model (probToSig prob)), evalProb prob M₀ →
      (∀ k < stepIdx,
        factTerms.getD k 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32 →
        (factTerms.getD k 0xFFFFFFFF#32).toNat < prob.nodes.size →
        evalBoolNode (probToDag prob) M₀ (defaultVarEnv M₀)
          (UInt32.ofBitVec (factTerms.getD k 0xFFFFFFFF#32))) →
      evalBoolNode (probToDag prob) M₀ (defaultVarEnv M₀) step.hdr.concl) :
    StepConclSound prob cert factTerms stepIdx := by
  refine ⟨step, hstep, fun M hExt hOpen hFacts => ?_⟩
  rw [evalBoolNode_restrictCertModel_of_probTyped hwf htyp M hconclLt]
  apply hsound (restrictCertModel prob cert M)
    (evalProb_restrictCertModel_of_probTyped hwf htyp M hExt)
  intro k hk hne hlt
  have hltU : (UInt32.ofBitVec (factTerms.getD k 0xFFFFFFFF#32)).toNat < prob.nodes.size := by
    simpa [UInt32.toNat_ofBitVec] using hlt
  exact (evalBoolNode_restrictCertModel_of_probTyped hwf htyp M hltU).mp
    (hFacts k hk hne (fun fr hfr _ => hOpen fr hfr))

end

end LeanQbe.T.Examples.Sundance.Proofs.Lib
