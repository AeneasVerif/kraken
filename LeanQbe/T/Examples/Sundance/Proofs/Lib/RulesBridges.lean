/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Sundance.Proofs.Lib.DagEval
import Init.Omega

/-!
# Tseitin 3-Lit, Algebraic Datatype & Quantifier Soundness Bridges (`RulesBridges`)

Pure `<= std3` semantic bridges connecting `sc_check_tseitin_3lit`, `sc_dt_*`,
`sc_check_dt_*`, and `sc_check_subst_iter` / `sc_check_dt_quant` directly to
`Sundance.Spec.StepSound`:
1. `tseitin_3lit_sound`: all 15 3-literal Tseitin CNF rules (`0x0041..0x0054`).
2. `decodeDtTableAux` / `decodeDtCtorsAux` step & membership lemmas linking the wire
   cursors in `sc_dt_find_ctor`, `sc_dt_find_pair`, and `sc_check_dt_split` to `probToDtDecls`.
3. Algebraic datatype soundness bridges (`dtSplit_of_check`, `dtClash_of_check`,
   `dtInjective_of_check`, `dtCollapseSel_of_check`, `dtCollapseTest_of_check`,
   `dtCycle_of_check`).
4. Quantifier & zero-recursion iterative substitution congruence bridges
   (`varEnv_updateList_*`, `buildBinderArgsVal`, `subst_step_*`, `quant_instantiate_of_subst`,
   `quant_exists_intro_of_subst`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Sundance.Proofs.Lib

open LeanQbe.T
open LeanQbe.T.Examples.Cpc.SmtLib2
open LeanQbe.T.Examples.Cpc.SmtLib2.Ops
open LeanQbe.T.Examples.Cpc.Wire
open LeanQbe.T.Examples.Sundance.Ref
open LeanQbe.T.Examples.Sundance.Spec

@[expose] public section

/-- Predicate checked by `sc_check_tseitin_3lit` for a 3-literal clause `(l0 ∨ l1 ∨ l2)`. -/
def Tseitin3LitMatch (prob : SundanceProb) (opc : Nat) (l0 l1 l2 : TermId) : Prop :=
  (opc = StepOp.cnfAndNeg.toUInt16.toNat ∧
    ∃ n0 n1 n2, prob.nodes[l0.toNat]? = some n0 ∧ n0.op = NodeOp.and.toUInt16 ∧
      n0.ar = .inline2 ∧ prob.nodes[l1.toNat]? = some n1 ∧ n1.op = NodeOp.not.toUInt16 ∧
      n1.ar = .inline1 ∧ n1.a0 = n0.a0 ∧ prob.nodes[l2.toNat]? = some n2 ∧
      n2.op = NodeOp.not.toUInt16 ∧ n2.ar = .inline1 ∧ n2.a0 = n0.a1) ∨
  (opc = StepOp.cnfOrPos.toUInt16.toNat ∧
    ∃ n0 on_, prob.nodes[l0.toNat]? = some n0 ∧ n0.op = NodeOp.not.toUInt16 ∧
      n0.ar = .inline1 ∧ prob.nodes[n0.a0.toNat]? = some on_ ∧ on_.op = NodeOp.or.toUInt16 ∧
      on_.ar = .inline2 ∧ on_.a0 = l1 ∧ on_.a1 = l2) ∨
  (opc = StepOp.cnfImpliesPos.toUInt16.toNat ∧
    ∃ n0 fn n1, prob.nodes[l0.toNat]? = some n0 ∧ n0.op = NodeOp.not.toUInt16 ∧
      n0.ar = .inline1 ∧ prob.nodes[n0.a0.toNat]? = some fn ∧ fn.op = NodeOp.implies.toUInt16 ∧
      fn.ar = .inline2 ∧ prob.nodes[l1.toNat]? = some n1 ∧ n1.op = NodeOp.not.toUInt16 ∧
      n1.ar = .inline1 ∧ n1.a0 = fn.a0 ∧ l2 = fn.a1) ∨
  (opc ≥ StepOp.cnfEquivPos1.toUInt16.toNat ∧ opc ≤ StepOp.cnfEquivNeg2.toUInt16.toNat ∧
    ∃ f fn pn sr,
      (if opc ≤ StepOp.cnfEquivPos2.toUInt16.toNat then
        ∃ n0, prob.nodes[l0.toNat]? = some n0 ∧ n0.op = NodeOp.not.toUInt16 ∧
          n0.ar = .inline1 ∧ n0.a0 = f
      else f = l0) ∧
      prob.nodes[f.toNat]? = some fn ∧ fn.op = NodeOp.eq.toUInt16 ∧ fn.ar = .inline2 ∧
      prob.nodes[fn.a0.toNat]? = some pn ∧ prob.sorts[pn.sortId.toNat]? = some sr ∧
      sr.kind = .bool ∧
      ((opc = StepOp.cnfEquivPos1.toUInt16.toNat ∧
          ∃ n1, prob.nodes[l1.toNat]? = some n1 ∧ n1.op = NodeOp.not.toUInt16 ∧
            n1.ar = .inline1 ∧ n1.a0 = fn.a0 ∧ l2 = fn.a1) ∨
       (opc = StepOp.cnfEquivPos2.toUInt16.toNat ∧ l1 = fn.a0 ∧
          ∃ n2, prob.nodes[l2.toNat]? = some n2 ∧ n2.op = NodeOp.not.toUInt16 ∧
            n2.ar = .inline1 ∧ n2.a0 = fn.a1) ∨
       (opc = StepOp.cnfEquivNeg1.toUInt16.toNat ∧ l1 = fn.a0 ∧ l2 = fn.a1) ∨
       (opc = StepOp.cnfEquivNeg2.toUInt16.toNat ∧
          ∃ n1 n2, prob.nodes[l1.toNat]? = some n1 ∧ n1.op = NodeOp.not.toUInt16 ∧
            n1.ar = .inline1 ∧ n1.a0 = fn.a0 ∧ prob.nodes[l2.toNat]? = some n2 ∧
            n2.op = NodeOp.not.toUInt16 ∧ n2.ar = .inline1 ∧ n2.a0 = fn.a1))) ∨
  (opc ≥ StepOp.cnfXorPos1.toUInt16.toNat ∧ opc ≤ StepOp.cnfXorNeg2.toUInt16.toNat ∧
    ∃ f fn,
      (if opc ≤ StepOp.cnfXorPos2.toUInt16.toNat then
        ∃ n0, prob.nodes[l0.toNat]? = some n0 ∧ n0.op = NodeOp.not.toUInt16 ∧
          n0.ar = .inline1 ∧ n0.a0 = f
      else f = l0) ∧
      prob.nodes[f.toNat]? = some fn ∧ fn.op = NodeOp.xor.toUInt16 ∧ fn.ar = .inline2 ∧
      ((opc = StepOp.cnfXorPos1.toUInt16.toNat ∧ l1 = fn.a0 ∧ l2 = fn.a1) ∨
       (opc = StepOp.cnfXorPos2.toUInt16.toNat ∧
          ∃ n1 n2, prob.nodes[l1.toNat]? = some n1 ∧ n1.op = NodeOp.not.toUInt16 ∧
            n1.ar = .inline1 ∧ n1.a0 = fn.a0 ∧ prob.nodes[l2.toNat]? = some n2 ∧
            n2.op = NodeOp.not.toUInt16 ∧ n2.ar = .inline1 ∧ n2.a0 = fn.a1) ∨
       (opc = StepOp.cnfXorNeg1.toUInt16.toNat ∧
          ∃ n1, prob.nodes[l1.toNat]? = some n1 ∧ n1.op = NodeOp.not.toUInt16 ∧
            n1.ar = .inline1 ∧ n1.a0 = fn.a0 ∧ l2 = fn.a1) ∨
       (opc = StepOp.cnfXorNeg2.toUInt16.toNat ∧ l1 = fn.a0 ∧
          ∃ n2, prob.nodes[l2.toNat]? = some n2 ∧ n2.op = NodeOp.not.toUInt16 ∧
            n2.ar = .inline1 ∧ n2.a0 = fn.a1))) ∨
  (opc ≥ StepOp.cnfItePos1.toUInt16.toNat ∧ opc ≤ StepOp.cnfIteNeg3.toUInt16.toNat ∧
    ∃ f fn sr c t e,
      (if opc ≤ StepOp.cnfItePos3.toUInt16.toNat then
        ∃ n0, prob.nodes[l0.toNat]? = some n0 ∧ n0.op = NodeOp.not.toUInt16 ∧
          n0.ar = .inline1 ∧ n0.a0 = f
      else f = l0) ∧
      prob.nodes[f.toNat]? = some fn ∧ fn.op = NodeOp.ite.toUInt16 ∧ fn.ar = .pooled ∧
      fn.a1.toNat = 3 ∧ prob.sorts[fn.sortId.toNat]? = some sr ∧ sr.kind = .bool ∧
      prob.pool[fn.a0.toNat]? = some c ∧ prob.pool[fn.a0.toNat + 1]? = some t ∧
      prob.pool[fn.a0.toNat + 2]? = some e ∧
      ((opc = StepOp.cnfItePos1.toUInt16.toNat ∧
          ∃ n1, prob.nodes[l1.toNat]? = some n1 ∧ n1.op = NodeOp.not.toUInt16 ∧
            n1.ar = .inline1 ∧ n1.a0 = c ∧ l2 = t) ∨
       (opc = StepOp.cnfItePos2.toUInt16.toNat ∧ l1 = c ∧ l2 = e) ∨
       (opc = StepOp.cnfItePos3.toUInt16.toNat ∧ l1 = t ∧ l2 = e) ∨
       (opc = StepOp.cnfIteNeg1.toUInt16.toNat ∧
          ∃ n1 n2, prob.nodes[l1.toNat]? = some n1 ∧ n1.op = NodeOp.not.toUInt16 ∧
            n1.ar = .inline1 ∧ n1.a0 = c ∧ prob.nodes[l2.toNat]? = some n2 ∧
            n2.op = NodeOp.not.toUInt16 ∧ n2.ar = .inline1 ∧ n2.a0 = t) ∨
       (opc = StepOp.cnfIteNeg2.toUInt16.toNat ∧ l1 = c ∧
          ∃ n2, prob.nodes[l2.toNat]? = some n2 ∧ n2.op = NodeOp.not.toUInt16 ∧
            n2.ar = .inline1 ∧ n2.a0 = e) ∨
       (opc = StepOp.cnfIteNeg3.toUInt16.toNat ∧
          ∃ n1 n2, prob.nodes[l1.toNat]? = some n1 ∧ n1.op = NodeOp.not.toUInt16 ∧
            n1.ar = .inline1 ∧ n1.a0 = t ∧ prob.nodes[l2.toNat]? = some n2 ∧
            n2.op = NodeOp.not.toUInt16 ∧ n2.ar = .inline1 ∧ n2.a0 = e)))

/-- Typed `k`-th argument extracted from `M.Args (vs.map Prod.snd)` at exact sort `vs[k].2`. -/
def argsValGetMap {sig : Sig} {M : Model sig} {vs : List (Nat × SmtSort)}
    (args : M.Args (vs.map Prod.snd)) (k : Nat) (hk : k < vs.length) : M.Val vs[k].2 :=
  castSortVal (by simp [List.get_eq_getElem]) (argsValGet args ⟨k, by simp [hk]⟩)

end -- @[expose] public section

public section

/-! ## 1. Tseitin 3-Literal Soundness (`sc_check_tseitin_3lit`) -/

/-- Helper: in a typed `Prob`, any child `l0` of an `or` (`inline2` or `pooled`) has `.bool`
sort, and if `l0 = not(f)` then `f` also has `.bool` sort. -/
theorem prob_child_bool_of_not {prob : SundanceProb} (htyp : ProbTyped prob)
    {l0 f : TermId} {n0 : NodeRec}
    (hn0 : prob.nodes[l0.toNat]? = some n0) (hop : n0.op = NodeOp.not.toUInt16)
    (har : n0.ar = .inline1) (ha0 : n0.a0 = f) :
    ∃ fn sr, prob.nodes[f.toNat]? = some fn ∧ prob.sorts[fn.sortId.toNat]? = some sr ∧
      sr.kind = .bool := by
  have hiSz : l0.toNat < prob.nodes.size := by
    cases Nat.lt_or_ge l0.toNat prob.nodes.size with
    | inl h => exact h
    | inr h => rw [Array.getElem?_eq_none h] at hn0; cases hn0
  obtain ⟨n', hn', _, _, hbody⟩ := htyp.2 l0.toNat hiSz
  rw [hn0, Option.some.injEq] at hn'; subst hn'
  rw [har] at hbody
  obtain ⟨c0, hc0, sk0, hsk0, hcases⟩ := hbody
  rw [ha0] at hc0
  rw [hop, NodeOp.ofUInt16?_toUInt16] at hcases
  exact ⟨c0, sk0, hc0, hsk0, hcases.1⟩

theorem prob_child_bool_of_or_inline2 {prob : SundanceProb} (htyp : ProbTyped prob)
    {tid : TermId} {n : NodeRec}
    (hn : prob.nodes[tid.toNat]? = some n) (hop : n.op = NodeOp.or.toUInt16)
    (har : n.ar = .inline2) :
    ∃ c0 sr, prob.nodes[n.a0.toNat]? = some c0 ∧ prob.sorts[c0.sortId.toNat]? = some sr ∧
      sr.kind = .bool := by
  have hiSz : tid.toNat < prob.nodes.size := by
    cases Nat.lt_or_ge tid.toNat prob.nodes.size with
    | inl h => exact h
    | inr h => rw [Array.getElem?_eq_none h] at hn; cases hn
  obtain ⟨n', hn', _, _, hbody⟩ := htyp.2 tid.toNat hiSz
  rw [hn, Option.some.injEq] at hn'; subst hn'
  rw [har] at hbody
  obtain ⟨c0, _, hc0, _, sk0, _, hsk0, _, hcases⟩ := hbody
  rw [hop, NodeOp.ofUInt16?_toUInt16] at hcases
  exact ⟨c0, sk0, hc0, hsk0, hcases.1⟩

theorem prob_child_bool_of_or_pooled {prob : SundanceProb} (htyp : ProbTyped prob)
    {tid : TermId} {n : NodeRec} {k : Nat} {pk : TermId}
    (hn : prob.nodes[tid.toNat]? = some n) (hop : n.op = NodeOp.or.toUInt16)
    (har : n.ar = .pooled) (hk : k < n.a1.toNat) (hpk : prob.pool[n.a0.toNat + k]? = some pk) :
    ∃ ck sr, prob.nodes[pk.toNat]? = some ck ∧ prob.sorts[ck.sortId.toNat]? = some sr ∧
      sr.kind = .bool := by
  have hiSz : tid.toNat < prob.nodes.size := by
    cases Nat.lt_or_ge tid.toNat prob.nodes.size with
    | inl h => exact h
    | inr h => rw [Array.getElem?_eq_none h] at hn; cases hn
  obtain ⟨n', hn', _, _, hbody⟩ := htyp.2 tid.toNat hiSz
  rw [hn, Option.some.injEq] at hn'; subst hn'
  rw [har] at hbody
  obtain ⟨_, hcases⟩ := hbody
  rw [hop, NodeOp.ofUInt16?_toUInt16] at hcases
  obtain ⟨pk', hpk', ck, hck, sk, hsk, hkb⟩ := hcases.2 k hk
  rw [hpk, Option.some.injEq] at hpk'; subst hpk'
  exact ⟨ck, sk, hck, hsk, hkb⟩

/-- Soundness of all 15 3-literal Tseitin CNF rules (`sc_check_tseitin_3lit`). -/
theorem tseitin_3lit_sound {prob : SundanceProb} (hwf : ProbDagWf prob) (htyp : ProbTyped prob)
    (M : Model (probToSig prob)) (ρ : VarEnv M) {opc : Nat} {l0 l1 l2 : TermId}
    (hm : Tseitin3LitMatch prob opc l0 l1 l2) :
    evalBoolNode (probToDag prob) M ρ l0 ∨
    evalBoolNode (probToDag prob) M ρ l1 ∨
    evalBoolNode (probToDag prob) M ρ l2 := by
  rcases hm with
    ⟨_, n0, n1, n2, hn0, ho0, ha0, hn1, ho1, ha1, he1, hn2, ho2, ha2, he2⟩ |
    ⟨_, n0, on_, hn0, ho0, ha0, hon, hoo, hao, he1, he2⟩ |
    ⟨_, n0, fn, n1, hn0, ho0, ha0, hfn, hof, haf, hn1, ho1, ha1, he1, he2⟩ |
    ⟨_, _, f, fn, pn, sr, hf, hfn, hof, haf, hpn, hsr, hbool, hsub⟩ |
    ⟨_, _, f, fn, hf, hfn, hof, haf, hsub⟩ |
    ⟨_, _, f, fn, sr, c, t, e, hf, hfn, hof, haf, ha3, hsr, hbool, hpc, hpt, hpe, hsub⟩
  · -- cnfAndNeg binary
    rw [evalBoolNode_and_inline2_iff hwf htyp M ρ hn0 ho0 ha0,
        evalBoolNode_not_iff hwf htyp M ρ hn1 ho1 ha1,
        evalBoolNode_not_iff hwf htyp M ρ hn2 ho2 ha2, he1, he2]
    cases Classical.em (evalBoolNode (probToDag prob) M ρ n0.a0) with
    | inr hna => exact Or.inr (Or.inl hna)
    | inl ha =>
      cases Classical.em (evalBoolNode (probToDag prob) M ρ n0.a1) with
      | inr hnb => exact Or.inr (Or.inr hnb)
      | inl hb => exact Or.inl ⟨ha, hb⟩
  · -- cnfOrPos binary
    rw [evalBoolNode_not_iff hwf htyp M ρ hn0 ho0 ha0,
        evalBoolNode_or_inline2_iff hwf htyp M ρ hon hoo hao, he1, he2]
    cases Classical.em (evalBoolNode (probToDag prob) M ρ l1) with
    | inl h1 => exact Or.inr (Or.inl h1)
    | inr hn1 =>
      cases Classical.em (evalBoolNode (probToDag prob) M ρ l2) with
      | inl h2 => exact Or.inr (Or.inr h2)
      | inr hn2 => exact Or.inl (fun h => h.elim hn1 hn2)
  · -- cnfImpliesPos
    rw [evalBoolNode_not_iff hwf htyp M ρ hn0 ho0 ha0,
        evalBoolNode_implies_iff hwf htyp M ρ hfn hof haf,
        evalBoolNode_not_iff hwf htyp M ρ hn1 ho1 ha1, he1, he2]
    exact tseitin_rule_prop_valid .cnfImpliesPos rfl [] _ _ True
  · -- cnfEquivPos1..Neg2
    rcases hsub with
      ⟨hopc, n1, hn1, ho1, ha1, he1, he2⟩ |
      ⟨hopc, he1, n2, hn2, ho2, ha2, he2⟩ |
      ⟨hopc, he1, he2⟩ |
      ⟨hopc, n1, n2, hn1, ho1, ha1, he1, hn2, ho2, ha2, he2⟩
    · simp [hopc, StepOp.toUInt16] at hf
      obtain ⟨n0, hn0, ho0, ha0, rfl⟩ := hf
      rw [evalBoolNode_not_iff hwf htyp M ρ hn0 ho0 ha0,
          evalBoolNode_eq_bool_iff hwf htyp M ρ hfn hof haf hpn hsr hbool,
          evalBoolNode_not_iff hwf htyp M ρ hn1 ho1 ha1, he1, he2]
      exact tseitin_rule_prop_valid .cnfEquivPos1 rfl [] _ _ True
    · simp [hopc, StepOp.toUInt16] at hf
      obtain ⟨n0, hn0, ho0, ha0, rfl⟩ := hf
      rw [evalBoolNode_not_iff hwf htyp M ρ hn0 ho0 ha0,
          evalBoolNode_eq_bool_iff hwf htyp M ρ hfn hof haf hpn hsr hbool,
          evalBoolNode_not_iff hwf htyp M ρ hn2 ho2 ha2, he1, he2]
      exact tseitin_rule_prop_valid .cnfEquivPos2 rfl [] _ _ True
    · simp [hopc, StepOp.toUInt16] at hf
      subst hf
      rw [evalBoolNode_eq_bool_iff hwf htyp M ρ hfn hof haf hpn hsr hbool, he1, he2]
      exact tseitin_rule_prop_valid .cnfEquivNeg1 rfl [] _ _ True
    · simp [hopc, StepOp.toUInt16] at hf
      subst hf
      rw [evalBoolNode_eq_bool_iff hwf htyp M ρ hfn hof haf hpn hsr hbool,
          evalBoolNode_not_iff hwf htyp M ρ hn1 ho1 ha1,
          evalBoolNode_not_iff hwf htyp M ρ hn2 ho2 ha2, he1, he2]
      exact tseitin_rule_prop_valid .cnfEquivNeg2 rfl [] _ _ True
  · -- cnfXorPos1..Neg2
    rcases hsub with
      ⟨hopc, he1, he2⟩ |
      ⟨hopc, n1, n2, hn1, ho1, ha1, he1, hn2, ho2, ha2, he2⟩ |
      ⟨hopc, n1, hn1, ho1, ha1, he1, he2⟩ |
      ⟨hopc, he1, n2, hn2, ho2, ha2, he2⟩
    · simp [hopc, StepOp.toUInt16] at hf
      obtain ⟨n0, hn0, ho0, ha0, rfl⟩ := hf
      rw [evalBoolNode_not_iff hwf htyp M ρ hn0 ho0 ha0,
          evalBoolNode_xor_inline2_iff hwf htyp M ρ hfn hof haf, he1, he2]
      exact tseitin_rule_prop_valid .cnfXorPos1 rfl [] _ _ True
    · simp [hopc, StepOp.toUInt16] at hf
      obtain ⟨n0, hn0, ho0, ha0, rfl⟩ := hf
      rw [evalBoolNode_not_iff hwf htyp M ρ hn0 ho0 ha0,
          evalBoolNode_xor_inline2_iff hwf htyp M ρ hfn hof haf,
          evalBoolNode_not_iff hwf htyp M ρ hn1 ho1 ha1,
          evalBoolNode_not_iff hwf htyp M ρ hn2 ho2 ha2, he1, he2]
      exact tseitin_rule_prop_valid .cnfXorPos2 rfl [] _ _ True
    · simp [hopc, StepOp.toUInt16] at hf
      subst hf
      rw [evalBoolNode_xor_inline2_iff hwf htyp M ρ hfn hof haf,
          evalBoolNode_not_iff hwf htyp M ρ hn1 ho1 ha1, he1, he2]
      exact tseitin_rule_prop_valid .cnfXorNeg1 rfl [] _ _ True
    · simp [hopc, StepOp.toUInt16] at hf
      subst hf
      rw [evalBoolNode_xor_inline2_iff hwf htyp M ρ hfn hof haf,
          evalBoolNode_not_iff hwf htyp M ρ hn2 ho2 ha2, he1, he2]
      exact tseitin_rule_prop_valid .cnfXorNeg2 rfl [] _ _ True
  · -- cnfItePos1..Neg3
    rcases hsub with
      ⟨hopc, n1, hn1, ho1, ha1, he1, he2⟩ |
      ⟨hopc, he1, he2⟩ | ⟨hopc, he1, he2⟩ |
      ⟨hopc, n1, n2, hn1, ho1, ha1, he1, hn2, ho2, ha2, he2⟩ |
      ⟨hopc, he1, n2, hn2, ho2, ha2, he2⟩ |
      ⟨hopc, n1, n2, hn1, ho1, ha1, he1, hn2, ho2, ha2, he2⟩
    · simp [hopc, StepOp.toUInt16] at hf
      obtain ⟨n0, hn0, ho0, ha0, rfl⟩ := hf
      rw [evalBoolNode_not_iff hwf htyp M ρ hn0 ho0 ha0,
          evalBoolNode_ite_bool_iff hwf htyp M ρ hfn hof haf ha3 hsr hbool hpc hpt hpe,
          evalBoolNode_not_iff hwf htyp M ρ hn1 ho1 ha1, he1, he2]
      exact tseitin_rule_prop_valid .cnfItePos1 rfl [] _ _ _
    · simp [hopc, StepOp.toUInt16] at hf
      obtain ⟨n0, hn0, ho0, ha0, rfl⟩ := hf
      rw [evalBoolNode_not_iff hwf htyp M ρ hn0 ho0 ha0,
          evalBoolNode_ite_bool_iff hwf htyp M ρ hfn hof haf ha3 hsr hbool hpc hpt hpe, he1, he2]
      exact tseitin_rule_prop_valid .cnfItePos2 rfl [] _ _ _
    · simp [hopc, StepOp.toUInt16] at hf
      obtain ⟨n0, hn0, ho0, ha0, rfl⟩ := hf
      rw [evalBoolNode_not_iff hwf htyp M ρ hn0 ho0 ha0,
          evalBoolNode_ite_bool_iff hwf htyp M ρ hfn hof haf ha3 hsr hbool hpc hpt hpe, he1, he2]
      exact tseitin_rule_prop_valid .cnfItePos3 rfl [] _ _ _
    · simp [hopc, StepOp.toUInt16] at hf
      subst hf
      rw [evalBoolNode_ite_bool_iff hwf htyp M ρ hfn hof haf ha3 hsr hbool hpc hpt hpe,
          evalBoolNode_not_iff hwf htyp M ρ hn1 ho1 ha1,
          evalBoolNode_not_iff hwf htyp M ρ hn2 ho2 ha2, he1, he2]
      exact tseitin_rule_prop_valid .cnfIteNeg1 rfl [] _ _ _
    · simp [hopc, StepOp.toUInt16] at hf
      subst hf
      rw [evalBoolNode_ite_bool_iff hwf htyp M ρ hfn hof haf ha3 hsr hbool hpc hpt hpe,
          evalBoolNode_not_iff hwf htyp M ρ hn2 ho2 ha2, he1, he2]
      exact tseitin_rule_prop_valid .cnfIteNeg2 rfl [] _ _ _
    · simp [hopc, StepOp.toUInt16] at hf
      subst hf
      rw [evalBoolNode_ite_bool_iff hwf htyp M ρ hfn hof haf ha3 hsr hbool hpc hpt hpe,
          evalBoolNode_not_iff hwf htyp M ρ hn1 ho1 ha1,
          evalBoolNode_not_iff hwf htyp M ρ hn2 ho2 ha2, he1, he2]
      exact tseitin_rule_prop_valid .cnfIteNeg3 rfl [] _ _ _

/-! ## 2. `PROB.DT` Wire-Cursor & Datatype Soundness Bridges -/

/-- Every element in `acc` appears in the output array of `decodeDtCtorsAux`. -/
theorem decodeDtCtorsAux_acc_mem {ws : Array UInt32} :
    ∀ {rem pos : Nat} {acc : List DtCtorWire} {ctors : Array DtCtorWire} {endPos : Nat},
      decodeDtCtorsAux ws rem pos acc = some (ctors, endPos) →
      ∀ c ∈ acc, c ∈ ctors.toList
  | 0, _, _, _, _, h => by
    simp only [decodeDtCtorsAux, Option.some.injEq, Prod.mk.injEq] at h
    intro c hc; rw [← h.1]; simp [hc]
  | _ + 1, _, _, _, _, h => by
    unfold decodeDtCtorsAux at h
    split at h
    · dsimp only at h
      split at h
      · intro c hc
        exact decodeDtCtorsAux_acc_mem h c (List.mem_cons_of_mem _ hc)
      · cases h
    · cases h

/-- One step of `decodeDtCtorsAux`: advances `pos` by `2 + ws[pos+1].toNat`. -/
theorem decodeDtCtorsAux_step {ws : Array UInt32} {rem pos : Nat} {acc : List DtCtorWire}
    {ctors : Array DtCtorWire} {endPos : Nat}
    (h : decodeDtCtorsAux ws (rem + 1) pos acc = some (ctors, endPos)) :
    ∃ (h1 : pos + 1 < ws.size),
      let csym := ws[pos]
      let ns := ws[pos + 1].toNat
      pos + 2 + ns ≤ ws.size ∧
      let cw : DtCtorWire := ⟨csym, ws.extract (pos + 2) (pos + 2 + ns)⟩
      cw ∈ ctors.toList ∧
      decodeDtCtorsAux ws rem (pos + 2 + ns) (cw :: acc) = some (ctors, endPos) := by
  unfold decodeDtCtorsAux at h
  split at h
  · rename_i h1
    dsimp only at h
    unfold decodeSymSlice? at h
    by_cases hle : pos + 2 + ws[pos + 1].toNat ≤ ws.size
    · simp only [hle, ↓reduceIte] at h
      exact ⟨h1, hle, decodeDtCtorsAux_acc_mem h _ List.mem_cons_self, h⟩
    · simp only [hle, ↓reduceIte] at h; cases h
  · cases h

/-- Every element in `acc` appears in the output array of `decodeDtTableAux`. -/
theorem decodeDtTableAux_acc_mem {ws : Array UInt32} :
    ∀ {fuel pos : Nat} {acc : List DtDeclWire} {dts : Array DtDeclWire},
      decodeDtTableAux ws fuel pos acc = some dts →
      ∀ d ∈ acc, d ∈ dts.toList
  | 0, _, _, _, h => by
    unfold decodeDtTableAux at h
    split at h
    · simp only [Option.some.injEq] at h
      intro d hd; rw [← h]; simp [hd]
    · cases h
  | _ + 1, _, _, _, h => by
    unfold decodeDtTableAux at h
    split at h
    · simp only [Option.some.injEq] at h
      intro d hd; rw [← h]; simp [hd]
    · split at h
      · dsimp only at h
        split at h
        · split at h
          · intro d hd
            exact decodeDtTableAux_acc_mem h d (List.mem_cons_of_mem _ hd)
          · cases h
        · cases h
      · cases h

/-- One step of `decodeDtTableAux` when `pos < ws.size`. -/
theorem decodeDtTableAux_step {ws : Array UInt32} {fuel pos : Nat} {acc : List DtDeclWire}
    {dts : Array DtDeclWire}
    (h : decodeDtTableAux ws fuel pos acc = some dts) (hlt : pos < ws.size) :
    ∃ (fuel' : Nat) (h1 : pos + 1 < ws.size) (ctors : Array DtCtorWire) (pos' : Nat),
      let dsid := ws[pos]
      let nc := ws[pos + 1].toNat
      let dw : DtDeclWire := ⟨dsid, ctors⟩
      decodeDtCtorsAux ws nc (pos + 2) [] = some (ctors, pos') ∧
      pos < pos' ∧ dw ∈ dts.toList ∧
      decodeDtTableAux ws fuel' pos' (dw :: acc) = some dts := by
  cases fuel with
  | zero =>
    unfold decodeDtTableAux at h
    have hne : (pos == ws.size) = false := beq_false_of_ne (Nat.ne_of_lt hlt)
    simp only [hne, Bool.false_eq_true, ↓reduceIte] at h; cases h
  | succ fuel' =>
    unfold decodeDtTableAux at h
    have hne : (pos == ws.size) = false := beq_false_of_ne (Nat.ne_of_lt hlt)
    simp only [hne, Bool.false_eq_true, ↓reduceIte] at h
    split at h
    · rename_i h1
      split at h
      · rename_i ctors pos' hct
        split at h
        · rename_i hlt'
          exact ⟨fuel', h1, ctors, pos', hct, hlt',
            decodeDtTableAux_acc_mem h _ List.mem_cons_self, h⟩
        · cases h
      · cases h
    · cases h

/-- When `dw ∈ prob.dts.toList` and `prob.sorts[dw.sortId.toNat]? = some sr` with `sr.kind = .dt`,
its semantic `DtDecl` belongs to `probToDtDecls prob`. -/
theorem mem_probToDtDecls_of_wire {prob : SundanceProb} (hdtWf : DtDeclsWf prob)
    {dw : DtDeclWire} {sr : SortRec}
    (hdw : dw ∈ prob.dts.toList)
    (hsr : prob.sorts[dw.sortId.toNat]? = some sr) (hk : sr.kind = .dt) :
    let d : DtDecl := {
      dtId := sr.a.toNat
      ctors := dw.ctors.toList.map fun cw =>
        { ctorSym := cw.ctorSym.toNat, selSyms := cw.selSyms.toList.map UInt32.toNat }
    }
    d ∈ probToDtDecls prob := by
  unfold probToDtDecls probToDtDeclsRaw
  unfold DtDeclsWf at hdtWf
  simp only [hdtWf, ↓reduceIte, List.mem_filterMap]
  refine ⟨dw, hdw, ?_⟩
  rw [resolveSort_kind_dt hsr hk]

/-- Evaluation of a `dtTester` node (`inline1`). -/
theorem evalBoolNode_dtTester_iff {prob : SundanceProb} (hwf : ProbDagWf prob)
    (htyp : ProbTyped prob) (M : Model (probToSig prob)) (ρ : VarEnv M)
    {tid : TermId} {n c0 : NodeRec} {sk0 : SortRec}
    (hn : prob.nodes[tid.toNat]? = some n)
    (hop : n.op = NodeOp.dtTester.toUInt16) (har : n.ar = .inline1)
    (hc0 : prob.nodes[n.a0.toNat]? = some c0)
    (hsk0 : prob.sorts[c0.sortId.toNat]? = some sk0) (hdt : sk0.kind = .dt) :
    ∃ x : M.D sk0.a.toNat,
      evalDagNode (probToDag prob) M ρ n.a0.toNat = some ⟨.dt sk0.a.toNat, x⟩ ∧
      (evalBoolNode (probToDag prob) M ρ tid ↔ isCtorVal M sk0.a.toNat n.a1.toNat x) := by
  have hiSz : tid.toNat < prob.nodes.size := by
    cases Nat.lt_or_ge tid.toNat prob.nodes.size with
    | inl h => exact h
    | inr h => rw [Array.getElem?_eq_none h] at hn; cases hn
  have ha0Lt : n.a0.toNat < tid.toNat :=
    (hwf.1.2 tid.toNat hiSz n hn).2.2 n.a0.toNat (by simp [dagNodeChildIds, har])
  obtain ⟨n', hn', sr, hsr, hbody⟩ := htyp.2 tid.toNat hiSz
  rw [hn, Option.some.injEq] at hn'; subst hn'
  rw [har] at hbody
  obtain ⟨c0', hc0', sk0', hsk0', hcases⟩ := hbody
  rw [hop, NodeOp.ofUInt16?_toUInt16] at hcases
  have hbool : sr.kind = .bool := hcases.2.1
  obtain ⟨c0'', σ0, v0, hc0'', hσ0, hev0⟩ :=
    evalDagNode_of_probTyped hwf htyp M ρ n.a0.toNat (by omega)
  rw [hc0, Option.some.injEq] at hc0''; subst hc0''
  have hσ0Eq : σ0 = .dt sk0.a.toNat := by
    have := resolveSort_kind_dt hsk0 hdt; rw [hσ0, Option.some.injEq] at this; exact this
  subst hσ0Eq
  have hσb := resolveSort_kind_bool hsr hbool
  refine ⟨v0, hev0, ?_⟩
  unfold evalBoolNode
  rw [evalDagNode_inline1 (probToDag prob) M ρ hn
    (by rw [hop]; exact NodeOp.ofUInt16?_toUInt16 _) hσb har ha0Lt, hev0]
  rfl

private theorem sigma_castSortVal_eq {sig : Sig} {M : Model sig} {σ₁ σ₂ : SmtSort}
    (h : σ₁ = σ₂) (x : M.Val σ₁) :
    (⟨σ₁, x⟩ : Σ σ : SmtSort, M.Val σ) = ⟨σ₂, castSortVal h x⟩ := by
  cases h; rfl

/-- Evaluation of a constructor application term (`sc_dt_term_ctor`): either a 0-ary
non-variable `symRef` or a `symApp`. -/
theorem evalDagNode_dt_ctor_term {prob : SundanceProb} (hwf : ProbDagWf prob)
    (htyp : ProbTyped prob) (M : Model (probToSig prob)) (ρ : VarEnv M)
    {tid : TermId} {n : NodeRec} {sr : SortRec} {csym : Nat}
    (hn : prob.nodes[tid.toNat]? = some n)
    (hsr : prob.sorts[n.sortId.toNat]? = some sr) (hdt : sr.kind = .dt)
    (hctor :
      (n.ar = .symRef ∧ n.op = NodeOp.symRef.toUInt16 ∧ n.a0.toNat = csym ∧
        ∃ sym, prob.syms[csym]? = some sym ∧ sym.kind ≠ .varSym) ∨
      (n.ar = .symApp ∧ n.op = NodeOp.symApp.toUInt16 ∧ 1 ≤ n.a1.toNat ∧
        ∃ cid, prob.pool[n.a0.toNat]? = some cid ∧ cid.toNat = csym)) :
    ∃ (hc : csym < (probToSig prob).funs.length)
      (hret : ((probToSig prob).funs.get ⟨csym, hc⟩).ret = .dt sr.a.toNat)
      (args : M.Args ((probToSig prob).funs.get ⟨csym, hc⟩).args),
      evalDagNode (probToDag prob) M ρ tid.toNat =
        some ⟨.dt sr.a.toNat, castSortVal hret (M.symApply ⟨csym, hc⟩ args)⟩ ∧
      (n.ar = .symApp →
        ∃ (_ : ((probToSig prob).funs.get ⟨csym, hc⟩).args.length = n.a1.toNat - 1),
        ∀ (k : Nat) (hk : k < n.a1.toNat - 1),
          ∃ aid, prob.pool[n.a0.toNat + 1 + k]? = some aid ∧
            evalDagNode (probToDag prob) M ρ aid.toNat =
              some ⟨((probToSig prob).funs.get ⟨csym, hc⟩).args[k]'(by omega),
                argsValGet args ⟨k, by omega⟩⟩) := by
  have hiSz : tid.toNat < prob.nodes.size := by
    cases Nat.lt_or_ge tid.toNat prob.nodes.size with
    | inl h => exact h
    | inr h => rw [Array.getElem?_eq_none h] at hn; cases hn
  have hσ := resolveSort_kind_dt hsr hdt
  obtain ⟨n', hn', sr', hsr', hbody⟩ := htyp.2 tid.toNat hiSz
  rw [hn, Option.some.injEq] at hn'; subst hn'
  rw [hsr, Option.some.injEq] at hsr'; subst hsr'
  rcases hctor with ⟨har, hop, ha0Eq, sym, hsym, hnv⟩ | ⟨har, hop, hge1, cid, hcid, hcidEq⟩
  · rw [har] at hbody
    obtain ⟨_, ha1, sym', hsym', har0, hret'⟩ := hbody
    rw [ha0Eq, hsym, Option.some.injEq] at hsym'; subst hsym'
    have hc : csym < (probToSig prob).funs.length := by
      simp only [probToSig, dagToSig, probToDag, List.length_map, Array.length_toList]
      cases Nat.lt_or_ge csym prob.syms.size with
      | inl h => exact h
      | inr h => rw [Array.getElem?_eq_none h] at hsym; cases hsym
    have hfs : (probToSig prob).funs.get ⟨csym, hc⟩ =
        decodeSymFunSig prob.sorts prob.pool sym := by
      simp only [probToSig, dagToSig, probToDag, List.get_eq_getElem, List.getElem_map]
      have hltS : csym < prob.syms.size := by simpa [probToSig, dagToSig, probToDag] using hc
      rw [Array.getElem?_eq_getElem hltS, Option.some.injEq] at hsym; simp [hsym]
    have hargs : ((probToSig prob).funs.get ⟨csym, hc⟩).args = [] := by
      rw [hfs]; simp [decodeSymFunSig, har0, resolveSortList]
    have hret : ((probToSig prob).funs.get ⟨csym, hc⟩).ret = .dt sr.a.toNat := by
      rw [hfs]; simp [decodeSymFunSig, hret', hσ]
    have hbeAux : ∀ (dom : List SmtSort) (hd : dom = []),
        @buildArgsVal? _ M dom [] = some (hd ▸ ArgsVal.nil) := by rintro _ rfl; rfl
    have hbe := hbeAux _ hargs
    have hvarF : (sym.kind == .varSym) = false := by
      cases hsk : sym.kind <;> first | exact (hnv hsk).elim | decide
    refine ⟨hc, hret, hargs ▸ ArgsVal.nil, ?_, fun h => by simp [har] at h⟩
    conv => lhs; unfold evalDagNode
    have hbadF : ((NodeOp.symRef != NodeOp.symRef) || (n.a1 != 0)) = false := by
      simp [ha1]; decide
    have hsrF : ((sym.arity != 0) || (sym.retSort != n.sortId)) = false := by simp [har0, hret']
    simp only [probToDag, hn, hop, NodeOp.ofUInt16?_toUInt16, hσ, har, hbadF,
      Bool.false_eq_true, ↓reduceIte, ha0Eq, hsym, hsrF, hvarF]
    simp only [evalSymApply, hc, ↓reduceDIte, hbe]
    rw [sigma_castSortVal_eq hret]
  · rw [har] at hbody
    obtain ⟨_, hpLe, symId, hsymIdP, sym, hsym, harEq, hretEq, hoffLe, hargCheck⟩ := hbody
    rw [hcid, Option.some.injEq] at hsymIdP; subst hsymIdP
    subst hcidEq
    have hc : cid.toNat < (probToSig prob).funs.length := by
      simp only [probToSig, dagToSig, probToDag, List.length_map, Array.length_toList]
      cases Nat.lt_or_ge cid.toNat prob.syms.size with
      | inl h => exact h
      | inr h => rw [Array.getElem?_eq_none h] at hsym; cases hsym
    have hfs : (probToSig prob).funs.get ⟨cid.toNat, hc⟩ =
        decodeSymFunSig prob.sorts prob.pool sym := by
      simp only [probToSig, dagToSig, probToDag, List.get_eq_getElem, List.getElem_map]
      have hltS : cid.toNat < prob.syms.size := by simpa [probToSig, dagToSig, probToDag] using hc
      rw [Array.getElem?_eq_getElem hltS, Option.some.injEq] at hsym; simp [hsym]
    obtain ⟨ss, hss, hssLen, hssGet⟩ := resolveSortList_of_valid hwf.1 sym.argPoolOff.toNat
      sym.arity.toNat (by dsimp only [probToDag]; exact hoffLe) (fun k hk => by
        obtain ⟨aid, _, cn, hcn, hexp⟩ := hargCheck k hk
        have hlt : aid.toNat < prob.nodes.size := by
          cases Nat.lt_or_ge aid.toNat prob.nodes.size with
          | inl h => exact h
          | inr h => rw [Array.getElem?_eq_none h] at hcn; cases hcn
        exact ⟨cn.sortId, hexp, (hwf.1.2 aid.toNat hlt cn hcn).2.1⟩)
    dsimp only [probToDag] at hss hssGet
    have hfsArgs : ((probToSig prob).funs.get ⟨cid.toNat, hc⟩).args = ss := by
      rw [hfs]; simp [decodeSymFunSig, hss]
    have hret : ((probToSig prob).funs.get ⟨cid.toNat, hc⟩).ret = .dt sr.a.toNat := by
      rw [hfs]; simp [decodeSymFunSig, hretEq, hσ]
    have hchLt := (hwf.1.2 tid.toNat hiSz n hn).2.2
    let argIds := (prob.pool.extract (n.a0.toNat + 1) (n.a0.toNat + n.a1.toNat)).toList
    let argVals := argIds.map fun aid =>
      if _ : aid.toNat < tid.toNat then evalDagNode (probToDag prob) M ρ aid.toNat else none
    have hlenEq : ((probToSig prob).funs.get ⟨cid.toNat, hc⟩).args.length = argVals.length := by
      rw [hfsArgs, hssLen]; simp [argVals, argIds]; omega
    obtain ⟨args, hargs, hargsGet⟩ := buildArgsVal?_of_all _ argVals hlenEq (fun k hk => by
      have hk' : k < sym.arity.toNat := by rw [hfsArgs, hssLen] at hk; exact hk
      obtain ⟨aid, haid, cn, hcn, hexp⟩ := hargCheck k hk'
      obtain ⟨esid, hesid, hresE⟩ := hssGet k hk'
      rw [hexp, Option.some.injEq] at hesid; subst hesid
      have hgetId : argIds[k]'(by simp [argIds]; omega) = aid := by
        simp only [argIds, Array.getElem_toList, Array.getElem_extract]
        have hltP : n.a0.toNat + 1 + k < prob.pool.size := by omega
        rw [Array.getElem?_eq_getElem hltP, Option.some.injEq] at haid; exact haid
      have haidLt : aid.toNat < tid.toNat := by
        apply hchLt aid.toNat
        unfold dagNodeChildIds; rw [har]; simp only [hge1, ↓reduceIte, probToDag, List.mem_map]
        exact ⟨aid, hgetId ▸ List.getElem_mem _, rfl⟩
      obtain ⟨cn', σk, vk, hcn', hσk, hevk⟩ :=
        evalDagNode_of_probTyped hwf htyp M ρ aid.toNat (by omega)
      rw [hcn, Option.some.injEq] at hcn'; subst hcn'
      have hσEq : σk = ((probToSig prob).funs.get ⟨cid.toNat, hc⟩).args[k] := by
        have hgetEq : ss[k]'(by omega) = ((probToSig prob).funs.get ⟨cid.toNat, hc⟩).args[k] := by
          revert hk; rw [hfsArgs]; intro _; rfl
        rw [← hgetEq]; rw [hσk, Option.some.injEq] at hresE; exact hresE
      subst hσEq
      refine ⟨vk, ?_⟩
      simp only [argVals, List.getElem_map, hgetId, haidLt, ↓reduceDIte, hevk])
    have hsymGetD : (prob.pool.getD n.a0.toNat 0).toNat = cid.toNat := by
      simp [Array.getD_eq_getD_getElem?, hcid]
    refine ⟨hc, hret, args, ?_, fun _ => ⟨by rw [hfsArgs, hssLen]; omega, fun k hk => ?_⟩⟩
    · rw [evalDagNode_symApp (probToDag prob) M ρ hn
        (by rw [hop]; exact NodeOp.ofUInt16?_toUInt16 _) hσ har hge1 hpLe]
      change evalSymApply M (prob.pool.getD n.a0.toNat 0).toNat argVals = _
      rw [hsymGetD]; simp only [evalSymApply, hc, ↓reduceDIte, hargs]
      rw [sigma_castSortVal_eq hret]
    · have hkDom : k < ((probToSig prob).funs.get ⟨cid.toNat, hc⟩).args.length := by
        rw [hfsArgs, hssLen]; omega
      obtain ⟨aid, haid, _, _, _⟩ := hargCheck k (by omega)
      have hgetId : argIds[k]'(by simp [argIds]; omega) = aid := by
        simp only [argIds, Array.getElem_toList, Array.getElem_extract]
        have hltP : n.a0.toNat + 1 + k < prob.pool.size := by omega
        rw [Array.getElem?_eq_getElem hltP, Option.some.injEq] at haid; exact haid
      have haidLt : aid.toNat < tid.toNat := by
        apply hchLt aid.toNat
        unfold dagNodeChildIds; rw [har]; simp only [hge1, ↓reduceIte, probToDag, List.mem_map]
        exact ⟨aid, hgetId ▸ List.getElem_mem _, rfl⟩
      have hvg := hargsGet k hkDom
      simp only [argVals, List.getElem_map, hgetId, haidLt, ↓reduceDIte] at hvg
      exact ⟨aid, haid, hvg⟩

/-- `sc_check_dt_split` soundness (`dtSplit` / `dtTesterSplit`, `0x00D0` / `0x00D7`). -/
theorem dtSplit_of_check {prob : SundanceProb} (hwf : ProbDagWf prob) (htyp : ProbTyped prob)
    (M : Model (probToSig prob)) (ρ : VarEnv M) (hdtAx : DtModelAxioms _ (probToDtDecls prob) M)
    {concl xTid : TermId} {cn xn : NodeRec} {dw : DtDeclWire} {sr : SortRec}
    (hcn : prob.nodes[concl.toNat]? = some cn) (hop : cn.op = NodeOp.or.toUInt16)
    (har : cn.ar = .pooled) (hxn : prob.nodes[xTid.toNat]? = some xn)
    (hdw : dw ∈ prob.dts.toList) (hdsid : dw.sortId = xn.sortId)
    (hsr : prob.sorts[xn.sortId.toNat]? = some sr) (hdt : sr.kind = .dt)
    (hlen : dw.ctors.size = cn.a1.toNat)
    (hmatch : ∀ (c : Nat) (hc : c < dw.ctors.size),
      ∃ lc ln, prob.pool[cn.a0.toNat + c]? = some lc ∧ prob.nodes[lc.toNat]? = some ln ∧
        ln.op = NodeOp.dtTester.toUInt16 ∧ ln.ar = .inline1 ∧ ln.a0 = xTid ∧
        ln.a1 = dw.ctors[c].ctorSym) :
    evalBoolNode (probToDag prob) M ρ concl := by
  have hiX : xTid.toNat < prob.nodes.size := by
    cases Nat.lt_or_ge xTid.toNat prob.nodes.size with
    | inl h => exact h
    | inr h => rw [Array.getElem?_eq_none h] at hxn; cases hxn
  obtain ⟨xn', σx, x, hxn', hσx, hevx⟩ := evalDagNode_of_probTyped hwf htyp M ρ xTid.toNat hiX
  rw [hxn, Option.some.injEq] at hxn'; subst hxn'
  have hσxEq : σx = .dt sr.a.toNat := by
    have := resolveSort_kind_dt hsr hdt; rw [hσx, Option.some.injEq] at this; exact this
  subst hσxEq
  have hdMem := mem_probToDtDecls_of_wire hwf.2.2.2 hdw (by rwa [hdsid]) hdt
  obtain ⟨cd, hcdMem, his⟩ := dtSplit_sound hdtAx hdMem x
  simp only [List.mem_map] at hcdMem
  obtain ⟨cw, hcwMem, rfl⟩ := hcdMem
  obtain ⟨c, hc, rfl⟩ := List.mem_iff_getElem.mp hcwMem
  have hcSz : c < dw.ctors.size := by simpa using hc
  obtain ⟨lc, ln, hlc, hln, hto, hta, ha0, ha1⟩ := hmatch c hcSz
  rw [evalBoolNode_or_pooled_iff hwf htyp M ρ hcn hop har]
  refine ⟨c, by omega, lc, hlc, ?_⟩
  obtain ⟨x', hevx', hiff⟩ :=
    evalBoolNode_dtTester_iff hwf htyp M ρ hln hto hta (by rwa [ha0]) hsr hdt
  rw [ha0, hevx, Option.some.injEq] at hevx'
  have hxEq : x = x' := eq_of_heq (Sigma.mk.inj hevx').2
  subst hxEq
  exact hiff.mpr (by simpa [ha1] using his)

/-- `sc_check_dt_core` (`dtClash`, `0x00D2`) soundness. -/
theorem dtClash_of_check {prob : SundanceProb} (hwf : ProbDagWf prob) (htyp : ProbTyped prob)
    (M : Model (probToSig prob)) (ρ : VarEnv M) (hdtAx : DtModelAxioms _ (probToDtDecls prob) M)
    {concl eqTid t1 t2 : TermId} {nc ne n1 n2 : NodeRec} {dw : DtDeclWire} {sr : SortRec}
    {c1 c2 : DtCtorWire}
    (hnc : prob.nodes[concl.toNat]? = some nc) (hoN : nc.op = NodeOp.not.toUInt16)
    (haN : nc.ar = .inline1) (ha0N : nc.a0 = eqTid)
    (hne : prob.nodes[eqTid.toNat]? = some ne) (hoE : ne.op = NodeOp.eq.toUInt16)
    (haE : ne.ar = .inline2) (ht1 : ne.a0 = t1) (ht2 : ne.a1 = t2)
    (hn1 : prob.nodes[t1.toNat]? = some n1) (hn2 : prob.nodes[t2.toNat]? = some n2)
    (hsr : prob.sorts[n1.sortId.toNat]? = some sr) (hdt : sr.kind = .dt)
    (hdw : dw ∈ prob.dts.toList) (hdsid : dw.sortId = n1.sortId)
    (hc1 : c1 ∈ dw.ctors.toList) (hc2 : c2 ∈ dw.ctors.toList) (hdiff : c1.ctorSym ≠ c2.ctorSym)
    (hterm1 :
      (n1.ar = .symRef ∧ n1.op = NodeOp.symRef.toUInt16 ∧
        n1.a0.toNat = c1.ctorSym.toNat ∧
        ∃ sym, prob.syms[c1.ctorSym.toNat]? = some sym ∧ sym.kind ≠ .varSym) ∨
      (n1.ar = .symApp ∧ n1.op = NodeOp.symApp.toUInt16 ∧ 1 ≤ n1.a1.toNat ∧
        ∃ cid, prob.pool[n1.a0.toNat]? = some cid ∧ cid.toNat = c1.ctorSym.toNat))
    (hterm2 :
      (n2.ar = .symRef ∧ n2.op = NodeOp.symRef.toUInt16 ∧
        n2.a0.toNat = c2.ctorSym.toNat ∧
        ∃ sym, prob.syms[c2.ctorSym.toNat]? = some sym ∧ sym.kind ≠ .varSym) ∨
      (n2.ar = .symApp ∧ n2.op = NodeOp.symApp.toUInt16 ∧ 1 ≤ n2.a1.toNat ∧
        ∃ cid, prob.pool[n2.a0.toNat]? = some cid ∧ cid.toNat = c2.ctorSym.toNat)) :
    evalBoolNode (probToDag prob) M ρ concl := by
  have hiEq : eqTid.toNat < prob.nodes.size := by
    cases Nat.lt_or_ge eqTid.toNat prob.nodes.size with
    | inl h => exact h
    | inr h => rw [Array.getElem?_eq_none h] at hne; cases hne
  have hsEq : n1.sortId = n2.sortId := by
    obtain ⟨ne', hne', _, _, hbody⟩ := htyp.2 eqTid.toNat hiEq
    rw [hne, Option.some.injEq] at hne'; subst hne'
    rw [haE] at hbody
    obtain ⟨c0, c1', hc0, hc1', _, _, _, _, hcases⟩ := hbody
    rw [ht1, hn1, Option.some.injEq] at hc0; subst hc0
    rw [ht2, hn2, Option.some.injEq] at hc1'; subst hc1'
    rw [hoE, NodeOp.ofUInt16?_toUInt16] at hcases; exact hcases.1
  obtain ⟨hc1Lt, hret1, a1, hev1, _⟩ :=
    evalDagNode_dt_ctor_term hwf htyp M ρ hn1 hsr hdt hterm1
  obtain ⟨hc2Lt, hret2, a2, hev2, _⟩ :=
    evalDagNode_dt_ctor_term hwf htyp M ρ hn2 (by rwa [← hsEq]) hdt hterm2
  rw [evalBoolNode_not_iff hwf htyp M ρ hnc hoN haN, ha0N,
      evalBoolNode_eq_iff hwf htyp M ρ hne hoE haE, ht1, ht2, hev1, hev2]
  intro heq
  have hvEq := eq_of_heq (Sigma.mk.inj (Option.some.inj heq)).2
  have hdMem := mem_probToDtDecls_of_wire hwf.2.2.2 hdw (by rwa [hdsid]) hdt
  have h1Mem : DtCtorDecl.mk c1.ctorSym.toNat (c1.selSyms.toList.map UInt32.toNat) ∈
      (dw.ctors.toList.map fun cw =>
        DtCtorDecl.mk cw.ctorSym.toNat (cw.selSyms.toList.map UInt32.toNat)) :=
    List.mem_map.mpr ⟨c1, hc1, rfl⟩
  have h2Mem : DtCtorDecl.mk c2.ctorSym.toNat (c2.selSyms.toList.map UInt32.toNat) ∈
      (dw.ctors.toList.map fun cw =>
        DtCtorDecl.mk cw.ctorSym.toNat (cw.selSyms.toList.map UInt32.toNat)) :=
    List.mem_map.mpr ⟨c2, hc2, rfl⟩
  have hneNat : c1.ctorSym.toNat ≠ c2.ctorSym.toNat := by
    intro h; apply hdiff
    rw [← @UInt32.ofNat_toNat c1.ctorSym, ← @UInt32.ofNat_toNat c2.ctorSym, h]
  exact dtClash_sound hdtAx hdMem h1Mem h2Mem hneNat hc1Lt hret1 a1 hc2Lt hret2 a2 hvEq

/-- `sc_check_dt_core` (`dtInjective`, `0x00D1`) soundness. -/
theorem dtInjective_of_check {prob : SundanceProb} (hwf : ProbDagWf prob) (htyp : ProbTyped prob)
    (M : Model (probToSig prob)) (ρ : VarEnv M) (hdtAx : DtModelAxioms _ (probToDtDecls prob) M)
    {concl eqTop eqArg t1 t2 a1 a2 : TermId} {nc nNot nt na n1 n2 : NodeRec}
    {dw : DtDeclWire} {sr : SortRec} {cw : DtCtorWire} {k : Nat}
    (hnc : prob.nodes[concl.toNat]? = some nc) (hoO : nc.op = NodeOp.or.toUInt16)
    (haO : nc.ar = .inline2) (ha1O : nc.a1 = eqArg)
    (hnNot : prob.nodes[nc.a0.toNat]? = some nNot) (hoN : nNot.op = NodeOp.not.toUInt16)
    (haN : nNot.ar = .inline1) (ha0N : nNot.a0 = eqTop)
    (hnt : prob.nodes[eqTop.toNat]? = some nt) (hoT : nt.op = NodeOp.eq.toUInt16)
    (haT : nt.ar = .inline2) (ht1 : nt.a0 = t1) (ht2 : nt.a1 = t2)
    (hna : prob.nodes[eqArg.toNat]? = some na) (hoA : na.op = NodeOp.eq.toUInt16)
    (haA : na.ar = .inline2) (ha1' : na.a0 = a1) (ha2' : na.a1 = a2)
    (hn1 : prob.nodes[t1.toNat]? = some n1) (ho1 : n1.op = NodeOp.symApp.toUInt16)
    (har1 : n1.ar = .symApp)
    (hn2 : prob.nodes[t2.toNat]? = some n2) (ho2 : n2.op = NodeOp.symApp.toUInt16)
    (har2 : n2.ar = .symApp)
    (hlenEq : n1.a1 = n2.a1) (hge2 : 2 ≤ n1.a1.toNat)
    (hsr : prob.sorts[n1.sortId.toNat]? = some sr) (hdt : sr.kind = .dt)
    (hdw : dw ∈ prob.dts.toList) (hdsid : dw.sortId = n1.sortId) (hcw : cw ∈ dw.ctors.toList)
    (hp1 : prob.pool[n1.a0.toNat]? = some cw.ctorSym)
    (hp2 : prob.pool[n2.a0.toNat]? = some cw.ctorSym)
    (hk : 1 ≤ k) (hkLt : k < n1.a1.toNat)
    (hka1 : prob.pool[n1.a0.toNat + k]? = some a1)
    (hka2 : prob.pool[n2.a0.toNat + k]? = some a2) :
    evalBoolNode (probToDag prob) M ρ concl := by
  have hiEq : eqTop.toNat < prob.nodes.size := by
    cases Nat.lt_or_ge eqTop.toNat prob.nodes.size with
    | inl h => exact h
    | inr h => rw [Array.getElem?_eq_none h] at hnt; cases hnt
  have hsEq : n1.sortId = n2.sortId := by
    obtain ⟨nt', hnt', _, _, hbody⟩ := htyp.2 eqTop.toNat hiEq
    rw [hnt, Option.some.injEq] at hnt'; subst hnt'
    rw [haT] at hbody
    obtain ⟨c0, c1', hc0, hc1', _, _, _, _, hcases⟩ := hbody
    rw [ht1, hn1, Option.some.injEq] at hc0; subst hc0
    rw [ht2, hn2, Option.some.injEq] at hc1'; subst hc1'
    rw [hoT, NodeOp.ofUInt16?_toUInt16] at hcases; exact hcases.1
  have hlenNat : n1.a1.toNat = n2.a1.toNat := congrArg UInt32.toNat hlenEq
  obtain ⟨hc1Lt, hret1, args1, hev1, hsub1⟩ := evalDagNode_dt_ctor_term hwf htyp M ρ hn1 hsr hdt
    (Or.inr ⟨har1, ho1, by omega, cw.ctorSym, hp1, rfl⟩)
  obtain ⟨hc2Lt, hret2, args2, hev2, hsub2⟩ :=
    evalDagNode_dt_ctor_term hwf htyp M ρ hn2 (by rwa [← hsEq]) hdt
      (Or.inr ⟨har2, ho2, by omega, cw.ctorSym, hp2, rfl⟩)
  rw [evalBoolNode_or_inline2_iff hwf htyp M ρ hnc hoO haO, ha1O,
      evalBoolNode_not_iff hwf htyp M ρ hnNot hoN haN, ha0N,
      evalBoolNode_eq_iff hwf htyp M ρ hnt hoT haT, ht1, ht2,
      evalBoolNode_eq_iff hwf htyp M ρ hna hoA haA, ha1', ha2']
  cases Classical.em (evalDagNode (probToDag prob) M ρ t1.toNat =
      evalDagNode (probToDag prob) M ρ t2.toNat) with
  | inr hne => exact Or.inl hne
  | inl heq =>
    apply Or.inr
    rw [hev1, hev2] at heq
    have hvEq := eq_of_heq (Sigma.mk.inj (Option.some.inj heq)).2
    have hdMem := mem_probToDtDecls_of_wire hwf.2.2.2 hdw (by rwa [hdsid]) hdt
    have hcMem : DtCtorDecl.mk cw.ctorSym.toNat (cw.selSyms.toList.map UInt32.toNat) ∈
        (dw.ctors.toList.map fun cw =>
          DtCtorDecl.mk cw.ctorSym.toNat (cw.selSyms.toList.map UInt32.toNat)) :=
      List.mem_map.mpr ⟨cw, hcw, rfl⟩
    have hargsEq : args1 = args2 := dtInjective_sound hdtAx hdMem hcMem hc1Lt hret1 hvEq
    obtain ⟨_, hget1⟩ := hsub1 har1
    obtain ⟨_, hget2⟩ := hsub2 har2
    obtain ⟨aid1, haid1, heva1⟩ := hget1 (k - 1) (by omega)
    obtain ⟨aid2, haid2, heva2⟩ := hget2 (k - 1) (by omega)
    have hpos1 : n1.a0.toNat + 1 + (k - 1) = n1.a0.toNat + k := by omega
    have hpos2 : n2.a0.toNat + 1 + (k - 1) = n2.a0.toNat + k := by omega
    rw [hpos1, hka1, Option.some.injEq] at haid1; subst haid1
    rw [hpos2, hka2, Option.some.injEq] at haid2; subst haid2
    rw [heva1, heva2, hargsEq]

/-- `sc_check_dt_core` (`dtCollapseSelector`, `0x00D3`) soundness. -/
theorem dtCollapseSel_of_check {prob : SundanceProb} (hwf : ProbDagWf prob) (htyp : ProbTyped prob)
    (M : Model (probToSig prob)) (ρ : VarEnv M) (hdtAx : DtModelAxioms _ (probToDtDecls prob) M)
    {concl lhs rhs appTid : TermId} {ne nl na : NodeRec} {dw : DtDeclWire} {sr : SortRec}
    {cw : DtCtorWire} {selSym : SymId} {j : Nat}
    (hne : prob.nodes[concl.toNat]? = some ne) (hoE : ne.op = NodeOp.eq.toUInt16)
    (haE : ne.ar = .inline2) (hlhs : ne.a0 = lhs) (hrhs : ne.a1 = rhs)
    (hnl : prob.nodes[lhs.toNat]? = some nl) (hoL : nl.op = NodeOp.symApp.toUInt16)
    (haL : nl.ar = .symApp) (hl2 : nl.a1.toNat = 2)
    (hselP : prob.pool[nl.a0.toNat]? = some selSym)
    (happP : prob.pool[nl.a0.toNat + 1]? = some appTid)
    (hna : prob.nodes[appTid.toNat]? = some na) (hoA : na.op = NodeOp.symApp.toUInt16)
    (haA : na.ar = .symApp) (haGe2 : 2 ≤ na.a1.toNat)
    (hctorP : prob.pool[na.a0.toNat]? = some cw.ctorSym)
    (hsr : prob.sorts[na.sortId.toNat]? = some sr) (hdt : sr.kind = .dt)
    (hdw : dw ∈ prob.dts.toList) (hdsid : dw.sortId = na.sortId) (hcw : cw ∈ dw.ctors.toList)
    (_hj : j < cw.selSyms.size) (hjA : j + 1 < na.a1.toNat)
    (hselJ : cw.selSyms[j]? = some selSym)
    (hrhsJ : prob.pool[na.a0.toNat + 1 + j]? = some rhs) :
    evalBoolNode (probToDag prob) M ρ concl := by
  obtain ⟨hcLt, hretC, cArgs, hevApp, hsubC⟩ :=
    evalDagNode_dt_ctor_term hwf htyp M ρ hna hsr hdt
      (Or.inr ⟨haA, hoA, by omega, cw.ctorSym, hctorP, rfl⟩)
  obtain ⟨hlenC, hgetC⟩ := hsubC haA
  obtain ⟨aid, haid, hevRhs⟩ := hgetC j (by omega)
  rw [hrhsJ, Option.some.injEq] at haid; subst haid
  -- Extract selector symbol typing from `ProbTyped` on `lhs`
  have hiL : lhs.toNat < prob.nodes.size := by
    cases Nat.lt_or_ge lhs.toNat prob.nodes.size with
    | inl h => exact h
    | inr h => rw [Array.getElem?_eq_none h] at hnl; cases hnl
  obtain ⟨nl', hnl', _, _, hbodyL⟩ := htyp.2 lhs.toNat hiL
  rw [hnl, Option.some.injEq] at hnl'; subst hnl'
  rw [haL] at hbodyL
  obtain ⟨_, hpLeL, symIdL, hsymIdL, symL, hsymL, harL, hretL, hoffL, hargL⟩ := hbodyL
  rw [hselP, Option.some.injEq] at hsymIdL; subst hsymIdL
  have hselLt : selSym.toNat < (probToSig prob).funs.length := by
    simp only [probToSig, dagToSig, probToDag, List.length_map, Array.length_toList]
    cases Nat.lt_or_ge selSym.toNat prob.syms.size with
    | inl h => exact h
    | inr h => rw [Array.getElem?_eq_none h] at hsymL; cases hsymL
  have hfsL : (probToSig prob).funs.get ⟨selSym.toNat, hselLt⟩ =
      decodeSymFunSig prob.sorts prob.pool symL := by
    simp only [probToSig, dagToSig, probToDag, List.get_eq_getElem, List.getElem_map]
    have hltS : selSym.toNat < prob.syms.size := by
      simpa [probToSig, dagToSig, probToDag] using hselLt
    rw [Array.getElem?_eq_getElem hltS, Option.some.injEq] at hsymL; simp [hsymL]
  obtain ⟨a0Id, ha0Id, a0n, ha0n, hexp0⟩ := hargL 0 (by omega)
  simp only [Nat.add_zero] at ha0Id hexp0
  rw [happP, Option.some.injEq] at ha0Id; subst ha0Id
  rw [hna, Option.some.injEq] at ha0n; subst ha0n
  have hdom : ((probToSig prob).funs.get ⟨selSym.toNat, hselLt⟩).args = [.dt sr.a.toNat] := by
    rw [hfsL]; unfold decodeSymFunSig
    have har1 : symL.arity.toNat = 1 := by omega
    rw [har1]
    simp only [resolveSortList, hexp0, resolveSort_kind_dt hsr hdt, Option.bind_eq_bind,
      Option.bind_some, Option.getD_some]
  -- Match `lhs.sortId = rhs.sortId` from `eq` typing and compute `hcod`
  have hiE : concl.toNat < prob.nodes.size := by
    cases Nat.lt_or_ge concl.toNat prob.nodes.size with
    | inl h => exact h
    | inr h => rw [Array.getElem?_eq_none h] at hne; cases hne
  have hsLR : ∃ nr, prob.nodes[rhs.toNat]? = some nr ∧ nl.sortId = nr.sortId := by
    obtain ⟨ne', hne', _, _, hbodyE⟩ := htyp.2 concl.toNat hiE
    rw [hne, Option.some.injEq] at hne'; subst hne'
    rw [haE] at hbodyE
    obtain ⟨c0, c1, hc0, hc1, _, _, _, _, hcases⟩ := hbodyE
    rw [hlhs, hnl, Option.some.injEq] at hc0; subst hc0
    rw [hrhs] at hc1
    rw [hoE, NodeOp.ofUInt16?_toUInt16] at hcases
    exact ⟨c1, hc1, hcases.1⟩
  obtain ⟨nr, hnr, hsEq⟩ := hsLR
  have hiR : rhs.toNat < prob.nodes.size := by
    cases Nat.lt_or_ge rhs.toNat prob.nodes.size with
    | inl h => exact h
    | inr h => rw [Array.getElem?_eq_none h] at hnr; cases hnr
  obtain ⟨nr', σr, vr, hnr', hσr, hevR⟩ := evalDagNode_of_probTyped hwf htyp M ρ rhs.toNat hiR
  rw [hnr, Option.some.injEq] at hnr'; subst hnr'
  rw [hevRhs, Option.some.injEq] at hevR
  have hσrEq : σr = ((probToSig prob).funs.get ⟨cw.ctorSym.toNat, hcLt⟩).args.get
      ⟨j, by omega⟩ := by
    have := (Sigma.mk.inj hevR).1
    simpa [List.get_eq_getElem] using this.symm
  have hcod : ((probToSig prob).funs.get ⟨selSym.toNat, hselLt⟩).ret =
      ((probToSig prob).funs.get ⟨cw.ctorSym.toNat, hcLt⟩).args.get ⟨j, by omega⟩ := by
    rw [hfsL]; unfold decodeSymFunSig
    rw [hretL, hsEq, hσr, Option.getD_some, hσrEq]
  -- Evaluate `lhs` as `symApply selSym [appVal]`
  have hAppLt : appTid.toNat < lhs.toNat := by
    apply (hwf.1.2 lhs.toNat hiL nl hnl).2.2 appTid.toNat
    unfold dagNodeChildIds; rw [haL]; simp only [hl2, show 1 ≤ 2 by decide, ↓reduceIte, probToDag,
      List.mem_map]
    refine ⟨appTid, ?_, rfl⟩
    rw [Array.mem_toList_iff, Array.mem_iff_getElem]
    refine ⟨0, by simp [Array.size_extract]; omega, ?_⟩
    simp only [Array.getElem_extract, Nat.add_zero]
    rw [Array.getElem?_eq_getElem (by omega : nl.a0.toNat + 1 < prob.pool.size),
      Option.some.injEq] at happP
    exact happP
  have hexL : (prob.pool.extract (nl.a0.toNat + 1) (nl.a0.toNat + nl.a1.toNat)).toList =
      [appTid] := by
    rw [hl2]
    apply List.ext_getElem (by simp; omega)
    intro k hk1 hk2
    have hk0 : k = 0 := by simp at hk2; omega
    subst hk0
    simp only [Array.getElem_toList, Array.getElem_extract, Nat.add_zero, List.getElem_cons_zero]
    rw [Array.getElem?_eq_getElem (by omega : nl.a0.toNat + 1 < prob.pool.size),
      Option.some.injEq] at happP
    exact happP
  have hσL : resolveSort prob.sorts nl.sortId.toNat =
      some (((probToSig prob).funs.get ⟨cw.ctorSym.toNat, hcLt⟩).args.get ⟨j, by omega⟩) := by
    rw [hsEq, hσr, hσrEq]
  have hevLhs : evalDagNode (probToDag prob) M ρ lhs.toNat =
      some ⟨((probToSig prob).funs.get ⟨cw.ctorSym.toNat, hcLt⟩).args.get ⟨j, by omega⟩,
        castSortVal hcod (M.symApply ⟨selSym.toNat, hselLt⟩
          (hdom ▸ ArgsVal.cons (castSortVal hretC (M.symApply ⟨cw.ctorSym.toNat, hcLt⟩ cArgs))
            ArgsVal.nil))⟩ := by
    rw [evalDagNode_symApp (probToDag prob) M ρ hnl
      (by rw [hoL]; exact NodeOp.ofUInt16?_toUInt16 _) hσL haL (by omega) hpLeL]
    have hgd : ((probToDag prob).pool.getD nl.a0.toNat 0).toNat = selSym.toNat := by
      simp [probToDag, Array.getD_eq_getD_getElem?, hselP]
    have hexL' : ((probToDag prob).pool.extract (nl.a0.toNat + 1)
        (nl.a0.toNat + nl.a1.toNat)).toList = [appTid] := hexL
    rw [hgd, hexL']
    simp only [List.map_cons, List.map_nil, hAppLt, ↓reduceDIte, hevApp, evalSymApply, hselLt]
    have hba : ∀ (dom : List SmtSort) (hd : dom = [.dt sr.a.toNat]) (x : M.D sr.a.toNat),
        @buildArgsVal? _ M dom [some ⟨.dt sr.a.toNat, x⟩] =
          some (hd ▸ ArgsVal.cons x ArgsVal.nil) := by
      rintro _ rfl x; simp [buildArgsVal?, castVal?]
    rw [hba _ hdom _]
    dsimp only
    rw [sigma_castSortVal_eq hcod]
  -- Apply `StepSound.dtCollapseSelector_sound`!
  rw [evalBoolNode_eq_iff hwf htyp M ρ hne hoE haE, hlhs, hrhs, hevLhs, hevRhs]
  have hdMem := mem_probToDtDecls_of_wire hwf.2.2.2 hdw (by rwa [hdsid]) hdt
  have hcMem : DtCtorDecl.mk cw.ctorSym.toNat (cw.selSyms.toList.map UInt32.toNat) ∈
      (dw.ctors.toList.map fun cw =>
        DtCtorDecl.mk cw.ctorSym.toNat (cw.selSyms.toList.map UInt32.toNat)) :=
    List.mem_map.mpr ⟨cw, hcw, rfl⟩
  have hselMem : (cw.selSyms.toList.map UInt32.toNat)[j]? = some selSym.toNat := by
    rw [List.getElem?_map, Array.getElem?_toList, hselJ]; rfl
  have hcol := dtCollapseSelector_sound hdtAx hdMem hcMem hcLt hretC ⟨j, by dsimp only; omega⟩
    hselMem hselLt hdom hcod cArgs
  rw [hcol]
  simp only [List.get_eq_getElem]

/-- `sc_check_dt_core` (`dtCollapseTester`, `0x00D4`, positive & negative cases) soundness. -/
theorem dtCollapseTest_of_check {prob : SundanceProb} (hwf : ProbDagWf prob) (htyp : ProbTyped prob)
    (M : Model (probToSig prob)) (ρ : VarEnv M) (hdtAx : DtModelAxioms _ (probToDtDecls prob) M)
    {concl testTid argTid : TermId} {nt na : NodeRec} {sr : SortRec} {gotC : Nat}
    (hnt : prob.nodes[testTid.toNat]? = some nt) (hoT : nt.op = NodeOp.dtTester.toUInt16)
    (haT : nt.ar = .inline1) (harg : nt.a0 = argTid)
    (hna : prob.nodes[argTid.toNat]? = some na)
    (hsr : prob.sorts[na.sortId.toNat]? = some sr) (hdt : sr.kind = .dt)
    (hterm :
      (na.ar = .symRef ∧ na.op = NodeOp.symRef.toUInt16 ∧
        na.a0.toNat = gotC ∧ ∃ sym, prob.syms[gotC]? = some sym ∧ sym.kind ≠ .varSym) ∨
      (na.ar = .symApp ∧ na.op = NodeOp.symApp.toUInt16 ∧ 1 ≤ na.a1.toNat ∧
        ∃ cid, prob.pool[na.a0.toNat]? = some cid ∧ cid.toNat = gotC))
    (hcase :
      (concl = testTid ∧ nt.a1.toNat = gotC) ∨
      (∃ nc dw c1 c2, prob.nodes[concl.toNat]? = some nc ∧ nc.op = NodeOp.not.toUInt16 ∧
        nc.ar = .inline1 ∧ nc.a0 = testTid ∧ dw ∈ prob.dts.toList ∧ dw.sortId = na.sortId ∧
        c1 ∈ dw.ctors.toList ∧ c2 ∈ dw.ctors.toList ∧ c1.ctorSym = nt.a1 ∧
        c2.ctorSym.toNat = gotC ∧ nt.a1.toNat ≠ gotC)) :
    evalBoolNode (probToDag prob) M ρ concl := by
  obtain ⟨hcLt, hret, args, hevA, _⟩ := evalDagNode_dt_ctor_term hwf htyp M ρ hna hsr hdt hterm
  obtain ⟨x, hevX, hiff⟩ := evalBoolNode_dtTester_iff hwf htyp M ρ hnt hoT haT
    (by rwa [harg]) hsr hdt
  rw [harg, hevA, Option.some.injEq] at hevX
  have hxEq := eq_of_heq (Sigma.mk.inj hevX).2
  subst hxEq
  rcases hcase with ⟨rfl, hwant⟩ | ⟨nc, dw, c1, c2, hnc, hoN, haN, ha0N, hdw, hdsid, hc1, hc2,
      hc1Eq, hc2Eq, hdiff⟩
  · rw [hiff, hwant]
    exact dtCollapseTester_pos_sound M hcLt hret args
  · subst hc2Eq
    rw [evalBoolNode_not_iff hwf htyp M ρ hnc hoN haN, ha0N, hiff]
    have hdMem := mem_probToDtDecls_of_wire hwf.2.2.2 hdw (by rwa [hdsid]) hdt
    have h1Mem : DtCtorDecl.mk c1.ctorSym.toNat (c1.selSyms.toList.map UInt32.toNat) ∈
        (dw.ctors.toList.map fun cw =>
          DtCtorDecl.mk cw.ctorSym.toNat (cw.selSyms.toList.map UInt32.toNat)) :=
      List.mem_map.mpr ⟨c1, hc1, rfl⟩
    have h2Mem : DtCtorDecl.mk c2.ctorSym.toNat (c2.selSyms.toList.map UInt32.toNat) ∈
        (dw.ctors.toList.map fun cw =>
          DtCtorDecl.mk cw.ctorSym.toNat (cw.selSyms.toList.map UInt32.toNat)) :=
      List.mem_map.mpr ⟨c2, hc2, rfl⟩
    have hneg := dtCollapseTester_neg_sound hdtAx hdMem h1Mem h2Mem
      (by simp [hc1Eq, hdiff]) hcLt hret args
    simpa [hc1Eq] using hneg

/-- One step of `sc_check_dt_cycle`: `subTid` is a direct constructor child of `parTid`. -/
theorem dtDirectSubterm_of_check {prob : SundanceProb} (hwf : ProbDagWf prob)
    (htyp : ProbTyped prob) (M : Model (probToSig prob)) (ρ : VarEnv M)
    {subTid parTid : TermId} {ns np : NodeRec} {srs srp : SortRec}
    {dw : DtDeclWire} {cw : DtCtorWire} {k : Nat}
    (hns : prob.nodes[subTid.toNat]? = some ns)
    (hnp : prob.nodes[parTid.toNat]? = some np)
    (hsrs : prob.sorts[ns.sortId.toNat]? = some srs) (hdtS : srs.kind = .dt)
    (hsrp : prob.sorts[np.sortId.toNat]? = some srp) (hdtP : srp.kind = .dt)
    (hoP : np.op = NodeOp.symApp.toUInt16) (haP : np.ar = .symApp) (hge2 : 2 ≤ np.a1.toNat)
    (hcp : prob.pool[np.a0.toNat]? = some cw.ctorSym)
    (hdw : dw ∈ prob.dts.toList) (hdsid : dw.sortId = np.sortId) (hcw : cw ∈ dw.ctors.toList)
    (hk : 1 ≤ k) (hkLt : k < np.a1.toNat)
    (hsub : prob.pool[np.a0.toNat + k]? = some subTid) :
    ∃ (xs : M.D srs.a.toNat) (xp : M.D srp.a.toNat),
      evalDagNode (probToDag prob) M ρ subTid.toNat = some ⟨.dt srs.a.toNat, xs⟩ ∧
      evalDagNode (probToDag prob) M ρ parTid.toNat = some ⟨.dt srp.a.toNat, xp⟩ ∧
      DtDirectSubterm M (probToDtDecls prob) ⟨srs.a.toNat, xs⟩ ⟨srp.a.toNat, xp⟩ := by
  obtain ⟨hcLt, hret, args, hevP, hsubP⟩ := evalDagNode_dt_ctor_term hwf htyp M ρ hnp hsrp hdtP
    (Or.inr ⟨haP, hoP, by omega, cw.ctorSym, hcp, rfl⟩)
  obtain ⟨hlen, hget⟩ := hsubP haP
  obtain ⟨aid, haid, hevA⟩ := hget (k - 1) (by omega)
  have hpos : np.a0.toNat + 1 + (k - 1) = np.a0.toNat + k := by omega
  rw [hpos, hsub, Option.some.injEq] at haid; subst haid
  have hiS : subTid.toNat < prob.nodes.size := by
    cases Nat.lt_or_ge subTid.toNat prob.nodes.size with
    | inl h => exact h
    | inr h => rw [Array.getElem?_eq_none h] at hns; cases hns
  obtain ⟨ns', σs, xs, hns', hσs, hevS⟩ := evalDagNode_of_probTyped hwf htyp M ρ subTid.toNat hiS
  rw [hns, Option.some.injEq] at hns'; subst hns'
  have hσsEq : σs = .dt srs.a.toNat := by
    have := resolveSort_kind_dt hsrs hdtS; rw [hσs, Option.some.injEq] at this; exact this
  subst hσsEq
  rw [hevS, Option.some.injEq] at hevA
  have harg : ((probToSig prob).funs.get ⟨cw.ctorSym.toNat, hcLt⟩).args.get ⟨k - 1, by omega⟩ =
      .dt srs.a.toNat := by
    simpa [List.get_eq_getElem] using (Sigma.mk.inj hevA).1.symm
  have hcastAux : ∀ {σ₁ σ₂ : SmtSort} {x : M.Val σ₁} {y : M.Val σ₂}
      (he : (⟨σ₁, x⟩ : Σ σ, M.Val σ) = ⟨σ₂, y⟩) (h : σ₁ = σ₂),
      castSortVal h x = y := by
    intro σ₁ σ₂ x y he h; cases he; rfl
  have hval : castSortVal harg (argsValGet args ⟨k - 1, by omega⟩) = xs :=
    hcastAux hevA.symm harg
  refine ⟨xs, castSortVal hret (M.symApply ⟨cw.ctorSym.toNat, hcLt⟩ args), hevS, hevP, ?_⟩
  have hdMem := mem_probToDtDecls_of_wire hwf.2.2.2 hdw (by rwa [hdsid]) hdtP
  have hcMem : DtCtorDecl.mk cw.ctorSym.toNat (cw.selSyms.toList.map UInt32.toNat) ∈
      (dw.ctors.toList.map fun cw =>
        DtCtorDecl.mk cw.ctorSym.toNat (cw.selSyms.toList.map UInt32.toNat)) :=
    List.mem_map.mpr ⟨cw, hcw, rfl⟩
  exact ⟨_, hdMem, rfl, _, hcMem, hcLt, hret, args, ⟨k - 1, by dsimp only; omega⟩, harg, rfl, hval⟩

/-- `sc_check_dt_cycle` (`0x00D6`) soundness from a verified `DtSubtermChain`. -/
theorem dtCycle_of_chain {prob : SundanceProb} (hwf : ProbDagWf prob) (htyp : ProbTyped prob)
    (M : Model (probToSig prob)) (ρ : VarEnv M) (hdtAx : DtModelAxioms _ (probToDtDecls prob) M)
    {concl eqTid xTid yTid : TermId} {nc ne : NodeRec} {dx dy : Nat}
    {vx : M.D dx} {vy : M.D dy}
    (hnc : prob.nodes[concl.toNat]? = some nc) (hoN : nc.op = NodeOp.not.toUInt16)
    (haN : nc.ar = .inline1) (ha0N : nc.a0 = eqTid)
    (hne : prob.nodes[eqTid.toNat]? = some ne) (hoE : ne.op = NodeOp.eq.toUInt16)
    (haE : ne.ar = .inline2) (hx : ne.a0 = xTid) (hy : ne.a1 = yTid)
    (hevX : evalDagNode (probToDag prob) M ρ xTid.toNat = some ⟨.dt dx, vx⟩)
    (hevY : evalDagNode (probToDag prob) M ρ yTid.toNat = some ⟨.dt dy, vy⟩)
    (hchain : DtSubtermChain M (probToDtDecls prob) ⟨dx, vx⟩ ⟨dy, vy⟩) :
    evalBoolNode (probToDag prob) M ρ concl := by
  rw [evalBoolNode_not_iff hwf htyp M ρ hnc hoN haN, ha0N,
      evalBoolNode_eq_iff hwf htyp M ρ hne hoE haE, hx, hy, hevX, hevY]
  intro heq
  have h1 := Sigma.mk.inj (Option.some.inj heq)
  have hdEq : dx = dy := by cases h1.1; rfl
  subst hdEq
  have hvEq : vx = vy := eq_of_heq h1.2
  exact dtCycle_sound hdtAx hchain hvEq

/-! ## 3. Quantifier & Zero-Recursion Iterative Substitution Bridges -/

/-- Updating `ρ` along `vs` preserves any variable `v` not in `vs.map Prod.fst`. -/
theorem varEnv_updateList_not_mem {sig : Sig} {M : Model sig} :
    ∀ (vs : List (Nat × SmtSort)) (args : M.Args (vs.map Prod.snd)) (ρ : VarEnv M)
      (v : Nat) (σ : SmtSort),
      (∀ p ∈ vs, p.1 ≠ v) →
      (ρ.updateList vs args) v σ = ρ v σ
  | [], .nil, _, _, _, _ => rfl
  | (v0, σ0) :: rest, .cons x xs, ρ, v, σ, hnot => by
    simp only [VarEnv.updateList]
    rw [varEnv_updateList_not_mem rest xs _ v σ (fun p hp => hnot p (List.mem_cons_of_mem _ hp))]
    exact varEnv_update_ne ρ x (Or.inl (Ne.symm (hnot (v0, σ0) List.mem_cons_self)))

private theorem argsValGetMap_zero {sig : Sig} {M : Model sig} {v0 : Nat} {σ0 : SmtSort}
    {rest : List (Nat × SmtSort)} (x : M.Val σ0) (xs : M.Args (rest.map Prod.snd)) :
    argsValGetMap (vs := (v0, σ0) :: rest) (.cons x xs) 0 (by simp) = x := rfl

private theorem argsValGetMap_succ {sig : Sig} {M : Model sig} {v0 : Nat} {σ0 : SmtSort}
    {rest : List (Nat × SmtSort)} (x : M.Val σ0) (xs : M.Args (rest.map Prod.snd))
    (j : Nat) (hj : j < rest.length) :
    argsValGetMap (vs := (v0, σ0) :: rest) (.cons x xs) (j + 1) (by simpa using hj) =
      argsValGetMap xs j hj := rfl

/-- Updating `ρ` along pairwise-distinct `vs` maps `vs[k]` to `argsValGetMap args k hk`. -/
theorem varEnv_updateList_get {sig : Sig} {M : Model sig} :
    ∀ (vs : List (Nat × SmtSort)) (args : M.Args (vs.map Prod.snd)) (ρ : VarEnv M),
      (∀ i j (hi : i < vs.length) (hj : j < vs.length), i ≠ j → vs[i].1 ≠ vs[j].1) →
      ∀ (k : Nat) (hk : k < vs.length),
      (ρ.updateList vs args) vs[k].1 vs[k].2 = argsValGetMap args k hk
  | [], .nil, _, _, k, hk => by simp at hk
  | (v0, σ0) :: rest, .cons x xs, ρ, hnd, 0, _ => by
    simp only [VarEnv.updateList, List.getElem_cons_zero, argsValGetMap_zero]
    rw [varEnv_updateList_not_mem rest xs (ρ.update v0 σ0 x) v0 σ0]
    · exact varEnv_update_same ρ v0 σ0 x
    · intro p hp
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hp
      exact Ne.symm (hnd 0 (j + 1) (by simp) (by simpa using hj) (by omega))
  | (v0, σ0) :: rest, .cons x xs, ρ, hnd, k + 1, hk => by
    simp only [VarEnv.updateList, List.getElem_cons_succ]
    exact varEnv_updateList_get rest xs (ρ.update v0 σ0 x)
      (fun i j hi hj hne => hnd (i + 1) (j + 1) (by simpa using hi) (by simpa using hj) (by omega))
      k (by simpa using hk)

/-- Construct `M.Args (vs.map Prod.snd)` from evaluated instantiation terms `targs`. -/
theorem buildBinderArgsVal {prob : SundanceProb} (hwf : ProbDagWf prob) (htyp : ProbTyped prob)
    (M : Model (probToSig prob)) (ρ : VarEnv M) :
    ∀ (vs : List (Nat × SmtSort)) (targs : List TermId) (hlen : vs.length = targs.length),
      (∀ k (hk : k < vs.length),
        ∃ tn, prob.nodes[(targs[k]'(by omega)).toNat]? = some tn ∧
          resolveSort prob.sorts tn.sortId.toNat = some vs[k].2) →
      ∃ args : M.Args (vs.map Prod.snd),
        ∀ k (hk : k < vs.length),
          evalDagNode (probToDag prob) M ρ (targs[k]'(by omega)).toNat =
            some ⟨vs[k].2, argsValGetMap args k hk⟩
  | [], [], _, _ => ⟨.nil, fun _ hk => by simp at hk⟩
  | _ :: _, [], hlen, _ => by simp at hlen
  | [], _ :: _, hlen, _ => by simp at hlen
  | (v0, σ0) :: rest, t0 :: ts, hlen, hall => by
    obtain ⟨tn0, htn0, hσ0⟩ := hall 0 (by simp)
    simp only [List.getElem_cons_zero] at htn0 hσ0
    have ht0Lt : t0.toNat < prob.nodes.size := by
      cases Nat.lt_or_ge t0.toNat prob.nodes.size with
      | inl h => exact h
      | inr h => rw [Array.getElem?_eq_none h] at htn0; cases htn0
    obtain ⟨tn0', σ0', x0, htn0', hσ0', hev0⟩ :=
      evalDagNode_of_probTyped hwf htyp M ρ t0.toNat ht0Lt
    rw [htn0, Option.some.injEq] at htn0'; subst htn0'
    rw [hσ0, Option.some.injEq] at hσ0'; subst hσ0'
    obtain ⟨xs, hxs⟩ := buildBinderArgsVal hwf htyp M ρ rest ts (by simp at hlen; omega)
      (fun j hj => hall (j + 1) (by simpa using hj))
    refine ⟨.cons x0 xs, fun k hk => ?_⟩
    cases k with
    | zero => simpa [argsValGetMap_zero] using hev0
    | succ j => exact hxs j (by simpa using hk)

/-- Single worklist pop/push congruence for `sc_check_subst_iter` (leaf `varSym`, bound case). -/
theorem subst_step_var_bound {prob : SundanceProb} (htyp : ProbTyped prob)
    (M : Model (probToSig prob)) (ρ : VarEnv M)
    {vs : List (Nat × SmtSort)} {args : M.Args (vs.map Prod.snd)}
    (hnd : ∀ i j (hi : i < vs.length) (hj : j < vs.length), i ≠ j → vs[i].1 ≠ vs[j].1)
    {u w : TermId} {nu : NodeRec} {sym : SymRec} {idx : Nat} (hidx : idx < vs.length)
    (hnu : prob.nodes[u.toNat]? = some nu) (hop : nu.op = NodeOp.symRef.toUInt16)
    (har : nu.ar = .symRef)
    (hsym : prob.syms[nu.a0.toNat]? = some sym) (hvar : sym.kind = .varSym)
    (hvm : nu.a0.toNat = vs[idx].1)
    (hvs : resolveSort prob.sorts sym.retSort.toNat = some vs[idx].2)
    (hwVal : evalDagNode (probToDag prob) M ρ w.toNat =
      some ⟨vs[idx].2, argsValGetMap args idx hidx⟩) :
    evalDagNode (probToDag prob) M (ρ.updateList vs args) u.toNat =
      evalDagNode (probToDag prob) M ρ w.toNat := by
  have hiU : u.toNat < prob.nodes.size := by
    cases Nat.lt_or_ge u.toNat prob.nodes.size with
    | inl h => exact h
    | inr h => rw [Array.getElem?_eq_none h] at hnu; cases hnu
  obtain ⟨nu', hnu', _, _, hbody⟩ := htyp.2 u.toNat hiU
  rw [hnu, Option.some.injEq] at hnu'; subst hnu'
  rw [har] at hbody
  obtain ⟨_, ha1, sym', hsym', har0, hret⟩ := hbody
  rw [hsym, Option.some.injEq] at hsym'; subst hsym'
  have hσ : resolveSort prob.sorts nu.sortId.toNat = some vs[idx].2 := by rwa [← hret]
  rw [hwVal]
  have hvarT : (sym.kind == .varSym) = true := by rw [hvar]; rfl
  have hbadF : ((NodeOp.symRef != NodeOp.symRef) || (nu.a1 != 0)) = false := by
    simp [ha1]; decide
  have hsrF : ((sym.arity != 0) || (sym.retSort != nu.sortId)) = false := by simp [har0, hret]
  conv => lhs; unfold evalDagNode
  simp only [probToDag, hnu, hop, NodeOp.ofUInt16?_toUInt16, hσ, har, hbadF,
    Bool.false_eq_true, ↓reduceIte, hsym, hsrF, hvarT]
  rw [hvm, varEnv_updateList_get vs args ρ hnd idx hidx]

private theorem nodeOp_ofUInt16?_eq_toUInt16 {w : UInt16} {op : NodeOp}
    (h : NodeOp.ofUInt16? w = some op) : w = op.toUInt16 := by
  unfold NodeOp.ofUInt16? at h
  split at h <;> cases h <;> rfl

/-- Single worklist pop congruence for identical leaves (non-bound `varSym`, constant `symRef`,
`inline0`, `literal`). -/
theorem subst_step_same_leaf {prob : SundanceProb} (M : Model (probToSig prob)) (ρ : VarEnv M)
    {vs : List (Nat × SmtSort)} {args : M.Args (vs.map Prod.snd)}
    {u : TermId} {nu : NodeRec} (hnu : prob.nodes[u.toNat]? = some nu)
    (hleaf :
      (nu.ar = .symRef ∧ nu.op = NodeOp.symRef.toUInt16 ∧
        (∀ p ∈ vs, p.1 ≠ nu.a0.toNat)) ∨
      (nu.ar = .symRef ∧ nu.op = NodeOp.symRef.toUInt16 ∧
        ∃ sym, prob.syms[nu.a0.toNat]? = some sym ∧ sym.kind ≠ .varSym) ∨
      nu.ar = .inline0 ∨
      nu.ar = .literal) :
    evalDagNode (probToDag prob) M (ρ.updateList vs args) u.toNat =
      evalDagNode (probToDag prob) M ρ u.toNat := by
  conv => lhs; unfold evalDagNode
  conv => rhs; unfold evalDagNode
  simp only [probToDag, hnu]
  cases hop : NodeOp.ofUInt16? nu.op with
  | none => rfl
  | some op =>
    cases hσ : resolveSort prob.sorts nu.sortId.toNat with
    | none => rfl
    | some resSort =>
      dsimp only
      rcases hleaf with ⟨har, _, hnb⟩ | ⟨har, _, sym, hsym, hnv⟩ | har | har
      · simp only [har]
        split
        · rfl
        · cases hsr : prob.syms[nu.a0.toNat]? with
          | none => rfl
          | some sr =>
            dsimp only
            split
            · rfl
            · split
              · rw [varEnv_updateList_not_mem vs args ρ nu.a0.toNat resSort hnb]
              · rfl
      · have hvarF : (sym.kind == .varSym) = false := by
          cases hsk : sym.kind <;> first | exact (hnv hsk).elim | decide
        simp only [har]
        split
        · rfl
        · simp only [hsym]
          split
          · rfl
          · simp only [hvarF, Bool.false_eq_true, ↓reduceIte]
      · simp only [har]
      · simp only [har]

private theorem decodeLimbsNat_eq_limbsToNat (lits : Array UInt64) (off : Nat) :
    ∀ cnt, off + cnt ≤ lits.size →
      decodeLimbsNat lits off cnt = limbsToNat (lits.extract off (off + cnt)).toList
  | 0, _ => by simp [decodeLimbsNat, limbsToNat]
  | c + 1, hle => by
    have hex1 : (lits.extract off (off + (c + 1))).toList =
        lits[off]'(by omega) :: (lits.extract (off + 1) (off + 1 + c)).toList := by
      apply List.ext_getElem (by simp; omega)
      intro j hj1 hj2
      cases j with
      | zero => simp
      | succ j' => simp [show off + (j' + 1) = off + 1 + j' by omega]
    unfold decodeLimbsNat
    rw [hex1, limbsToNat, decodeLimbsNat_eq_limbsToNat lits (off + 1) c (by omega)]
    simp [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by omega : off < lits.size)]
    omega

private theorem evalDagNode_of_dagNatLitAt? {prob : SundanceProb}
    (M : Model (probToSig prob)) (ρ : VarEnv M) {tid k : Nat}
    (hk : dagNatLitAt? (probToDag prob) tid = some k) :
    evalDagNode (probToDag prob) M ρ tid = some ⟨.int, (k : Int)⟩ := by
  unfold dagNatLitAt? at hk
  cases hr : prob.nodes[tid]? with
  | none => simp [probToDag, hr] at hk
  | some r =>
    simp only [probToDag, hr, Option.bind_eq_bind, Option.bind_some] at hk
    by_cases h1 : (r.ar != .literal || NodeOp.ofUInt16? r.op != some .intPos) = true
    · simp only [h1, ↓reduceIte] at hk; cases hk
    · simp only [h1] at hk
      have harL : r.ar = .literal := by
        cases h : r.ar <;> try rfl
        all_goals (exfalso; apply h1; rw [h]; exact Bool.true_or _)
      have hopL : NodeOp.ofUInt16? r.op = some .intPos := by
        cases h : NodeOp.ofUInt16? r.op with
        | none => exfalso; apply h1; rw [harL, h]; decide
        | some op' =>
          cases op' <;> try rfl
          all_goals (exfalso; apply h1; rw [harL, h]; decide)
      by_cases h2 : (resolveSort prob.sorts r.sortId.toNat != some .int) = true
      · simp only [h2, ↓reduceIte] at hk; cases hk
      · simp only [h2] at hk
        have hsL : resolveSort prob.sorts r.sortId.toNat = some .int :=
          Classical.byContradiction fun hne => h2 (bne_iff_ne.mpr hne)
        by_cases hle : r.a0.toNat + r.a1.toNat ≤ prob.lits.size
        · have hgt : ¬ r.a0.toNat + r.a1.toNat > prob.lits.size := by omega
          simp only [hgt, ↓reduceIte] at hk
          by_cases hnz : nonZeroTopLimbB (prob.lits.extract r.a0.toNat
              (r.a0.toNat + r.a1.toNat)).toList = true
          · simp only [hnz, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hk
            conv => lhs; unfold evalDagNode
            simp only [probToDag, hr, hopL, hsL, harL, hle, ↓reduceIte,
              decodeLimbsNat_eq_limbsToNat _ _ _ hle, hk]
          · simp only [hnz, Bool.false_eq_true, ↓reduceIte] at hk; cases hk
        · have hgt : r.a0.toNat + r.a1.toNat > prob.lits.size := by omega
          simp only [hgt, Bool.false_eq_true, ↓reduceIte] at hk; cases hk

private theorem evalPooledOp_rawIds_indep {sig : Sig} (dag : DagTable) (M : Model sig)
    (op : NodeOp) (hne : op ≠ .bvextract) (resSort : SmtSort) (ids1 ids2 : List Nat)
    (vals : List (Option (Σ σ : SmtSort, M.Val σ))) :
    evalPooledOp dag M op resSort ids1 vals = evalPooledOp dag M op resSort ids2 vals := by
  unfold evalPooledOp
  cases op <;> try exact (hne rfl).elim
  all_goals try rfl
  all_goals (
    cases vals with
    | nil => rfl
    | cons a t1 =>
      cases a with
      | none => rfl
      | some sa =>
        rcases sa with ⟨σa, xa⟩
        first | rfl | (
          cases σa <;> try rfl
          all_goals (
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
                  | some sc => cases t3 <;> rfl)))

/-- Single worklist pop/push congruence for `inline1`, `inline2`, `symApp`, and non-quantifier
`pooled` nodes in `sc_check_subst_iter`. -/
theorem subst_step_compound {prob : SundanceProb} (hwf : ProbDagWf prob) (htyp : ProbTyped prob)
    (M : Model (probToSig prob)) (ρ ρ' : VarEnv M)
    {u w : TermId} {nu nw : NodeRec}
    (hnu : prob.nodes[u.toNat]? = some nu) (hnw : prob.nodes[w.toNat]? = some nw)
    (hopEq : nu.op = nw.op) (harEq : nu.ar = nw.ar) (hsidEq : nu.sortId = nw.sortId)
    (hch :
      (nu.ar = .inline1 ∧ nu.a1 = nw.a1 ∧
        evalDagNode (probToDag prob) M ρ' nu.a0.toNat =
        evalDagNode (probToDag prob) M ρ nw.a0.toNat) ∨
      (nu.ar = .inline2 ∧
        evalDagNode (probToDag prob) M ρ' nu.a0.toNat =
          evalDagNode (probToDag prob) M ρ nw.a0.toNat ∧
        evalDagNode (probToDag prob) M ρ' nu.a1.toNat =
          evalDagNode (probToDag prob) M ρ nw.a1.toNat) ∨
      (nu.ar = .symApp ∧ nu.a1 = nw.a1 ∧ 1 ≤ nu.a1.toNat ∧
        nu.a0.toNat + nu.a1.toNat ≤ prob.pool.size ∧
        nw.a0.toNat + nw.a1.toNat ≤ prob.pool.size ∧
        prob.pool[nu.a0.toNat]? = prob.pool[nw.a0.toNat]? ∧
        ∀ k < nu.a1.toNat - 1, ∃ cu cw,
          prob.pool[nu.a0.toNat + 1 + k]? = some cu ∧
          prob.pool[nw.a0.toNat + 1 + k]? = some cw ∧
          evalDagNode (probToDag prob) M ρ' cu.toNat =
            evalDagNode (probToDag prob) M ρ cw.toNat) ∨
      (nu.ar = .pooled ∧ nu.op ≠ NodeOp.forallOp.toUInt16 ∧ nu.op ≠ NodeOp.existsOp.toUInt16 ∧
        nu.a1 = nw.a1 ∧
        nu.a0.toNat + nu.a1.toNat ≤ prob.pool.size ∧
        nw.a0.toNat + nw.a1.toNat ≤ prob.pool.size ∧
        ∀ k < nu.a1.toNat, ∃ cu cw,
          prob.pool[nu.a0.toNat + k]? = some cu ∧
          prob.pool[nw.a0.toNat + k]? = some cw ∧
          evalDagNode (probToDag prob) M ρ' cu.toNat =
            evalDagNode (probToDag prob) M ρ cw.toNat)) :
    evalDagNode (probToDag prob) M ρ' u.toNat = evalDagNode (probToDag prob) M ρ w.toNat := by
  have hiU : u.toNat < prob.nodes.size := by
    cases Nat.lt_or_ge u.toNat prob.nodes.size with
    | inl h => exact h
    | inr h => rw [Array.getElem?_eq_none h] at hnu; cases hnu
  have hiW : w.toNat < prob.nodes.size := by
    cases Nat.lt_or_ge w.toNat prob.nodes.size with
    | inl h => exact h
    | inr h => rw [Array.getElem?_eq_none h] at hnw; cases hnw
  have ⟨hopSome, hsidLt, hchU⟩ := hwf.1.2 u.toNat hiU nu hnu
  have ⟨_, _, hchW⟩ := hwf.1.2 w.toNat hiW nw hnw
  obtain ⟨σ, hσ, _⟩ := resolveSort_of_dagWf hwf.1 hsidLt
  dsimp only [probToDag] at hσ
  cases hop : NodeOp.ofUInt16? nu.op with
  | none => rw [hop] at hopSome; cases hopSome
  | some op =>
    have hopW : NodeOp.ofUInt16? nw.op = some op := by rwa [← hopEq]
    have hσW : resolveSort prob.sorts nw.sortId.toNat = some σ := by rwa [← hsidEq]
    rcases hch with ⟨har, ha1Eq, he0⟩ | ⟨har, he0, he1⟩ |
      ⟨har, ha1Eq, hge1, hpu, hpw, hsymEq, hall⟩ |
      ⟨har, hnf, hne, ha1Eq, hpu, hpw, hall⟩
    · have hu0 : nu.a0.toNat < u.toNat := hchU _ (by simp [dagNodeChildIds, har])
      have hw0 : nw.a0.toNat < w.toNat := hchW _ (by simp [dagNodeChildIds, ← harEq, har])
      rw [evalDagNode_inline1 (probToDag prob) M ρ' hnu hop hσ har hu0,
          evalDagNode_inline1 (probToDag prob) M ρ hnw hopW hσW (harEq ▸ har) hw0, he0, ha1Eq]
    · have hu0 : nu.a0.toNat < u.toNat := hchU _ (by simp [dagNodeChildIds, har])
      have hu1 : nu.a1.toNat < u.toNat := hchU _ (by simp [dagNodeChildIds, har])
      have hw0 : nw.a0.toNat < w.toNat := hchW _ (by simp [dagNodeChildIds, ← harEq, har])
      have hw1 : nw.a1.toNat < w.toNat := hchW _ (by simp [dagNodeChildIds, ← harEq, har])
      by_cases hidx : isIndexedInline2Op op = true
      · rw [evalDagNode_inline2_indexed (probToDag prob) M ρ' hnu hop hσ har hu0 hu1 hidx,
            evalDagNode_inline2_indexed
              (probToDag prob) M ρ hnw hopW hσW (harEq ▸ har) hw0 hw1 hidx,
            he1]
        have hnatU : ∃ ku, dagNatLitAt? (probToDag prob) nu.a0.toNat = some ku := by
          obtain ⟨nu', hnu', _, _, hbodyU⟩ := htyp.2 u.toNat hiU
          rw [hnu, Option.some.injEq] at hnu'; subst hnu'; rw [har] at hbodyU
          obtain ⟨_, _, _, _, _, _, _, _, hty⟩ := hbodyU; rw [hop] at hty
          cases op <;> simp [isIndexedInline2Op] at hidx
          all_goals (obtain ⟨k, hk, _⟩ := hty; exact ⟨k, hk⟩)
        have hnatW : ∃ kw, dagNatLitAt? (probToDag prob) nw.a0.toNat = some kw := by
          obtain ⟨nw', hnw', _, _, hbodyW⟩ := htyp.2 w.toNat hiW
          rw [hnw, Option.some.injEq] at hnw'; subst hnw'; rw [← harEq, har] at hbodyW
          obtain ⟨_, _, _, _, _, _, _, _, hty⟩ := hbodyW; rw [hopW] at hty
          cases op <;> simp [isIndexedInline2Op] at hidx
          all_goals (obtain ⟨k, hk, _⟩ := hty; exact ⟨k, hk⟩)
        obtain ⟨ku, hku⟩ := hnatU
        obtain ⟨kw, hkw⟩ := hnatW
        have hkuw : ku = kw := by
          rw [evalDagNode_of_dagNatLitAt? M ρ' hku, evalDagNode_of_dagNatLitAt? M ρ hkw] at he0
          have hI : (ku : Int) = (kw : Int) := eq_of_heq (Sigma.mk.inj (Option.some.inj he0)).2
          omega
        cases evalDagNode (probToDag prob) M ρ nw.a1.toNat with
        | none => rfl
        | some v1 =>
          unfold evalIndexedInline2Op
          rw [hku, hkw, hkuw]
      · have hnidx : isIndexedInline2Op op = false := by
          cases h : isIndexedInline2Op op <;> simp_all
        rw [evalDagNode_inline2 (probToDag prob) M ρ' hnu hop hσ har hu0 hu1 hnidx,
            evalDagNode_inline2 (probToDag prob) M ρ hnw hopW hσW (harEq ▸ har) hw0 hw1 hnidx,
            he0, he1]
    · have ha1Nat : nu.a1.toNat = nw.a1.toNat := congrArg UInt32.toNat ha1Eq
      rw [evalDagNode_symApp (probToDag prob) M ρ' hnu hop hσ har hge1 hpu,
          evalDagNode_symApp (probToDag prob) M ρ hnw hopW hσW (harEq ▸ har) (ha1Eq ▸ hge1) hpw]
      dsimp only [probToDag]
      have hsymD : (prob.pool.getD nu.a0.toNat 0).toNat = (prob.pool.getD nw.a0.toNat 0).toNat := by
        simp [Array.getD_eq_getD_getElem?, hsymEq]
      rw [hsymD]
      congr 1
      apply List.ext_getElem (by simp; omega)
      intro k hk1 hk2
      have hkLt : k < nu.a1.toNat - 1 := by simp at hk1; omega
      obtain ⟨cu, cw, hcu, hcw, hevEq⟩ := hall k hkLt
      have hgu : (prob.pool.extract (nu.a0.toNat + 1) (nu.a0.toNat + nu.a1.toNat)).toList[k]'(by
          simp; omega) = cu := by
        simp only [Array.getElem_toList, Array.getElem_extract]
        rw [Array.getElem?_eq_getElem (by omega : nu.a0.toNat + 1 + k < prob.pool.size),
          Option.some.injEq] at hcu; exact hcu
      have hgw : (prob.pool.extract (nw.a0.toNat + 1) (nw.a0.toNat + nw.a1.toNat)).toList[k]'(by
          simp; omega) = cw := by
        simp only [Array.getElem_toList, Array.getElem_extract]
        rw [Array.getElem?_eq_getElem (by omega : nw.a0.toNat + 1 + k < prob.pool.size),
          Option.some.injEq] at hcw; exact hcw
      have hcuLt : cu.toNat < u.toNat := by
        apply hchU cu.toNat
        unfold dagNodeChildIds; rw [har]; simp only [hge1, ↓reduceIte, probToDag, List.mem_map]
        exact ⟨cu, hgu ▸ List.getElem_mem _, rfl⟩
      have hcwLt : cw.toNat < w.toNat := by
        apply hchW cw.toNat
        unfold dagNodeChildIds; rw [← harEq, har]
        simp only [ha1Eq ▸ hge1, ↓reduceIte, probToDag, List.mem_map]
        exact ⟨cw, hgw ▸ List.getElem_mem _, rfl⟩
      simp only [List.getElem_map, hgu, hgw, hcuLt, hcwLt, ↓reduceDIte]
      exact hevEq
    · have ha1Nat : nu.a1.toNat = nw.a1.toNat := congrArg UInt32.toNat ha1Eq
      have hop1 : op ≠ .forallOp := by
        intro h; subst h; exact hnf (nodeOp_ofUInt16?_eq_toUInt16 hop)
      have hop2 : op ≠ .existsOp := by
        intro h; subst h; exact hne (nodeOp_ofUInt16?_eq_toUInt16 hop)
      rw [evalDagNode_pooled_other (probToDag prob) M ρ' hnu hop hσ har hpu hop1 hop2,
          evalDagNode_pooled_other (probToDag prob) M ρ hnw hopW hσW (harEq ▸ har) hpw hop1 hop2]
      have hvalsEq :
          (((probToDag prob).pool.extract nu.a0.toNat
              (nu.a0.toNat + nu.a1.toNat)).toList.map fun cid =>
            if _ : cid.toNat < u.toNat then evalDagNode (probToDag prob) M ρ' cid.toNat
            else none) =
          (((probToDag prob).pool.extract nw.a0.toNat
              (nw.a0.toNat + nw.a1.toNat)).toList.map fun cid =>
            if _ : cid.toNat < w.toNat then evalDagNode (probToDag prob) M ρ cid.toNat
            else none) := by
        dsimp only [probToDag]
        apply List.ext_getElem (by simp; omega)
        intro k hk1 hk2
        have hkLt : k < nu.a1.toNat := by simp at hk1; omega
        obtain ⟨cu, cw, hcu, hcw, hevEq⟩ := hall k hkLt
        have hgu : (prob.pool.extract nu.a0.toNat (nu.a0.toNat + nu.a1.toNat)).toList[k]'(by
            simp; omega) = cu := by
          simp only [Array.getElem_toList, Array.getElem_extract]
          rw [Array.getElem?_eq_getElem (by omega : nu.a0.toNat + k < prob.pool.size),
            Option.some.injEq] at hcu; exact hcu
        have hgw : (prob.pool.extract nw.a0.toNat (nw.a0.toNat + nw.a1.toNat)).toList[k]'(by
            simp; omega) = cw := by
          simp only [Array.getElem_toList, Array.getElem_extract]
          rw [Array.getElem?_eq_getElem (by omega : nw.a0.toNat + k < prob.pool.size),
            Option.some.injEq] at hcw; exact hcw
        have hcuLt : cu.toNat < u.toNat := by
          apply hchU cu.toNat
          unfold dagNodeChildIds; rw [har]; simp only [probToDag, List.mem_map]
          exact ⟨cu, hgu ▸ List.getElem_mem _, rfl⟩
        have hcwLt : cw.toNat < w.toNat := by
          apply hchW cw.toNat
          unfold dagNodeChildIds; rw [← harEq, har]; simp only [probToDag, List.mem_map]
          exact ⟨cw, hgw ▸ List.getElem_mem _, rfl⟩
        simp only [List.getElem_map, hgu, hgw, hcuLt, hcwLt, ↓reduceDIte]
        exact hevEq
      rw [hvalsEq]
      by_cases hbvex : op = .bvextract
      · subst hbvex
        obtain ⟨nu', hnu', _, _, hbodyU⟩ := htyp.2 u.toNat hiU
        rw [hnu, Option.some.injEq] at hnu'; subst hnu'; rw [har] at hbodyU
        obtain ⟨_, htyU⟩ := hbodyU; rw [hop] at htyU
        obtain ⟨ha3U, _, pu0, pu1, pu2, hpu0, hpu1, hpu2, hiu, lou, hhiu, hlou, _⟩ := htyU
        obtain ⟨nw', hnw', _, _, hbodyW⟩ := htyp.2 w.toNat hiW
        rw [hnw, Option.some.injEq] at hnw'; subst hnw'; rw [← harEq, har] at hbodyW
        obtain ⟨_, htyW⟩ := hbodyW; rw [hopW] at htyW
        obtain ⟨ha3W, _, pw0, pw1, pw2, hpw0, hpw1, hpw2, hiw, low, hhiw, hlow, _⟩ := htyW
        have hhiEq : hiu = hiw := by
          obtain ⟨cu0, cw0, hcu0, hcw0, hev0⟩ := hall 0 (by omega)
          simp only [Nat.add_zero] at hcu0 hcw0
          rw [hpu0, Option.some.injEq] at hcu0; subst hcu0
          rw [hpw0, Option.some.injEq] at hcw0; subst hcw0
          rw [evalDagNode_of_dagNatLitAt? M ρ' hhiu, evalDagNode_of_dagNatLitAt? M ρ hhiw] at hev0
          have hI : (hiu : Int) = (hiw : Int) := eq_of_heq (Sigma.mk.inj (Option.some.inj hev0)).2
          omega
        have hloEq : lou = low := by
          obtain ⟨cu1, cw1, hcu1, hcw1, hev1⟩ := hall 1 (by omega)
          rw [hpu1, Option.some.injEq] at hcu1; subst hcu1
          rw [hpw1, Option.some.injEq] at hcw1; subst hcw1
          rw [evalDagNode_of_dagNatLitAt? M ρ' hlou, evalDagNode_of_dagNatLitAt? M ρ hlow] at hev1
          have hI : (lou : Int) = (low : Int) := eq_of_heq (Sigma.mk.inj (Option.some.inj hev1)).2
          omega
        have hexU : (prob.pool.extract nu.a0.toNat (nu.a0.toNat + nu.a1.toNat)).toList =
            [pu0, pu1, pu2] := by
          rw [ha3U]
          apply List.ext_getElem (by simp; omega)
          intro k hk1 hk2
          have hk3 : k < 3 := by simpa using hk2
          simp only [Array.getElem_toList, Array.getElem_extract]
          match k with
          | 0 =>
            rw [Array.getElem?_eq_getElem (by omega : nu.a0.toNat < prob.pool.size),
              Option.some.injEq] at hpu0; simpa using hpu0
          | 1 =>
            rw [Array.getElem?_eq_getElem (by omega : nu.a0.toNat + 1 < prob.pool.size),
              Option.some.injEq] at hpu1; exact hpu1
          | 2 =>
            rw [Array.getElem?_eq_getElem (by omega : nu.a0.toNat + 2 < prob.pool.size),
              Option.some.injEq] at hpu2; exact hpu2
        have hexW : (prob.pool.extract nw.a0.toNat (nw.a0.toNat + nw.a1.toNat)).toList =
            [pw0, pw1, pw2] := by
          rw [ha3W]
          apply List.ext_getElem (by simp; omega)
          intro k hk1 hk2
          have hk3 : k < 3 := by simpa using hk2
          simp only [Array.getElem_toList, Array.getElem_extract]
          match k with
          | 0 =>
            rw [Array.getElem?_eq_getElem (by omega : nw.a0.toNat < prob.pool.size),
              Option.some.injEq] at hpw0; simpa using hpw0
          | 1 =>
            rw [Array.getElem?_eq_getElem (by omega : nw.a0.toNat + 1 < prob.pool.size),
              Option.some.injEq] at hpw1; exact hpw1
          | 2 =>
            rw [Array.getElem?_eq_getElem (by omega : nw.a0.toNat + 2 < prob.pool.size),
              Option.some.injEq] at hpw2; exact hpw2
        change evalPooledOp (probToDag prob) M .bvextract σ
            (((prob.pool.extract nu.a0.toNat
              (nu.a0.toNat + nu.a1.toNat)).toList).map UInt32.toNat) _ =
          evalPooledOp (probToDag prob) M .bvextract σ
            (((prob.pool.extract nw.a0.toNat
              (nw.a0.toNat + nw.a1.toNat)).toList).map UInt32.toNat) _
        rw [hexU, hexW]; simp only [List.map_cons, List.map_nil]
        generalize
          (((probToDag prob).pool.extract nw.a0.toNat
              (nw.a0.toNat + nw.a1.toNat)).toList.map fun cid =>
            if _ : cid.toNat < w.toNat then evalDagNode (probToDag prob) M ρ cid.toNat
            else none) = vs
        cases vs with
        | nil => rfl
        | cons a t1 =>
          cases a with
          | none => rfl
          | some _ =>
            cases t1 with
            | nil => rfl
            | cons b t2 =>
              cases b with
              | none => rfl
              | some _ =>
                cases t2 with
                | nil => rfl
                | cons c t3 =>
                  cases c with
                  | none => rfl
                  | some sc =>
                    rcases sc with ⟨σc, xc⟩; cases σc <;> try rfl
                    cases t3 with
                    | nil =>
                      unfold evalPooledOp
                      simp only [Option.bind_eq_bind, hhiu, hlou, hhiw, hlow, hhiEq, hloEq,
                        Option.bind_some]
                    | cons _ _ => rfl
      · exact evalPooledOp_rawIds_indep (probToDag prob) M op hbvex σ _ _ _

/-- `StepOp.instantiate` (`0x00C0`) soundness from substitution equality. -/
theorem quant_instantiate_of_subst {prob : SundanceProb} (hwf : ProbDagWf prob)
    (htyp : ProbTyped prob) (M : Model (probToSig prob)) (ρ : VarEnv M)
    {concl qTid instTid bodyTid : TermId} {nc nNot nq : NodeRec}
    {vs : List (Nat × SmtSort)} {args : M.Args (vs.map Prod.snd)}
    (hnc : prob.nodes[concl.toNat]? = some nc) (hoO : nc.op = NodeOp.or.toUInt16)
    (haO : nc.ar = .inline2) (hinst : nc.a1 = instTid)
    (hnNot : prob.nodes[nc.a0.toNat]? = some nNot) (hoN : nNot.op = NodeOp.not.toUInt16)
    (haN : nNot.ar = .inline1) (hqTid : nNot.a0 = qTid)
    (hnq : prob.nodes[qTid.toNat]? = some nq) (hoQ : nq.op = NodeOp.forallOp.toUInt16)
    (haQ : nq.ar = .pooled) (hge2 : 2 ≤ nq.a1.toNat)
    (hbodyP : prob.pool[nq.a0.toNat + (nq.a1.toNat - 1)]? = some bodyTid)
    (hvs : decodeBinderVars (probToDag prob) nq.a0.toNat (nq.a1.toNat - 1) = some vs)
    (hsubst : evalDagNode (probToDag prob) M (ρ.updateList vs args) bodyTid.toNat =
      evalDagNode (probToDag prob) M ρ instTid.toNat) :
    evalBoolNode (probToDag prob) M ρ concl := by
  have hiQ : qTid.toNat < prob.nodes.size := by
    cases Nat.lt_or_ge qTid.toNat prob.nodes.size with
    | inl h => exact h
    | inr h => rw [Array.getElem?_eq_none h] at hnq; cases hnq
  obtain ⟨nq', hnq', srQ, hsrQ, hbodyQ⟩ := htyp.2 qTid.toNat hiQ
  rw [hnq, Option.some.injEq] at hnq'; subst hnq'
  rw [haQ] at hbodyQ
  have hpLeQ : nq.a0.toNat + nq.a1.toNat ≤ prob.pool.size := hbodyQ.1
  have hbodyLt : ((probToDag prob).pool[nq.a0.toNat + (nq.a1.toNat - 1)]?.getD 0).toNat <
      qTid.toNat := by
    have hltP : nq.a0.toNat + (nq.a1.toNat - 1) < prob.pool.size := by omega
    have hmem : bodyTid.toNat ∈ dagNodeChildIds (probToDag prob) nq := by
      unfold dagNodeChildIds; rw [haQ]; simp only [probToDag, List.mem_map]
      refine ⟨bodyTid, Array.mem_toList_iff.mpr ?_, rfl⟩
      rw [Array.mem_iff_getElem]
      refine ⟨nq.a1.toNat - 1, by simp [Array.size_extract]; omega, ?_⟩
      simp only [Array.getElem_extract]
      rw [Array.getElem?_eq_getElem hltP, Option.some.injEq] at hbodyP; exact hbodyP
    have hlt := (hwf.1.2 qTid.toNat hiQ nq hnq).2.2 _ hmem
    simpa [probToDag, hbodyP] using hlt
  have hboolQ : srQ.kind = .bool := by
    have hty := hbodyQ.2; rw [hoQ, NodeOp.ofUInt16?_toUInt16] at hty; exact hty.2.1
  have hσQ := resolveSort_kind_bool hsrQ hboolQ
  rw [evalBoolNode_or_inline2_iff hwf htyp M ρ hnc hoO haO, hinst,
      evalBoolNode_not_iff hwf htyp M ρ hnNot hoN haN, hqTid]
  unfold evalBoolNode
  rw [evalDagNode_forall (probToDag prob) M ρ hnq
    (by rw [hoQ]; exact NodeOp.ofUInt16?_toUInt16 _) hσQ haQ hpLeQ hge2 hbodyLt hvs]
  have hbodyP' : (probToDag prob).pool[nq.a0.toNat + (nq.a1.toNat - 1)]? = some bodyTid := hbodyP
  rw [hbodyP']
  simp only [Option.getD_some]
  have hqi := qi_inst_sound M vs (fun ρ' =>
    evalBoolNode (probToDag prob) M ρ' bodyTid) ρ args
  rcases hqi with h1 | h2
  · apply Or.inl; intro hall; apply h1; intro a
    have ha := hall a
    dsimp only at ha
    unfold evalBoolNode
    cases hev : evalDagNode (probToDag prob) M (ρ.updateList vs a) bodyTid.toNat with
    | none => rw [hev] at ha; exact ha
    | some v => rcases v with ⟨σ, p⟩; rw [hev] at ha; cases σ <;> exact ha
  · apply Or.inr
    unfold evalBoolNode at h2
    rw [hsubst] at h2
    cases hev : evalDagNode (probToDag prob) M ρ instTid.toNat with
    | none => rw [hev] at h2; exact h2
    | some v => rcases v with ⟨σ, p⟩; rw [hev] at h2; cases σ <;> exact h2

/-- `StepOp.skolemize` / `StepOp.skolemIntro` (`0x00C1`/`0x00C2`) existential-introduction
soundness from substitution equality. -/
theorem quant_exists_intro_of_subst {prob : SundanceProb} (hwf : ProbDagWf prob)
    (htyp : ProbTyped prob) (M : Model (probToSig prob)) (ρ : VarEnv M)
    {concl qTid instTid bodyTid : TermId} {nc nNot nq : NodeRec}
    {vs : List (Nat × SmtSort)} {args : M.Args (vs.map Prod.snd)}
    (hnc : prob.nodes[concl.toNat]? = some nc) (hoO : nc.op = NodeOp.or.toUInt16)
    (haO : nc.ar = .inline2) (hqTid : nc.a1 = qTid)
    (hnNot : prob.nodes[nc.a0.toNat]? = some nNot) (hoN : nNot.op = NodeOp.not.toUInt16)
    (haN : nNot.ar = .inline1) (hinst : nNot.a0 = instTid)
    (hnq : prob.nodes[qTid.toNat]? = some nq) (hoQ : nq.op = NodeOp.existsOp.toUInt16)
    (haQ : nq.ar = .pooled) (hge2 : 2 ≤ nq.a1.toNat)
    (hbodyP : prob.pool[nq.a0.toNat + (nq.a1.toNat - 1)]? = some bodyTid)
    (hvs : decodeBinderVars (probToDag prob) nq.a0.toNat (nq.a1.toNat - 1) = some vs)
    (hsubst : evalDagNode (probToDag prob) M (ρ.updateList vs args) bodyTid.toNat =
      evalDagNode (probToDag prob) M ρ instTid.toNat) :
    evalBoolNode (probToDag prob) M ρ concl := by
  have hiQ : qTid.toNat < prob.nodes.size := by
    cases Nat.lt_or_ge qTid.toNat prob.nodes.size with
    | inl h => exact h
    | inr h => rw [Array.getElem?_eq_none h] at hnq; cases hnq
  obtain ⟨nq', hnq', srQ, hsrQ, hbodyQ⟩ := htyp.2 qTid.toNat hiQ
  rw [hnq, Option.some.injEq] at hnq'; subst hnq'
  rw [haQ] at hbodyQ
  have hpLeQ : nq.a0.toNat + nq.a1.toNat ≤ prob.pool.size := hbodyQ.1
  have hbodyLt : ((probToDag prob).pool[nq.a0.toNat + (nq.a1.toNat - 1)]?.getD 0).toNat <
      qTid.toNat := by
    have hltP : nq.a0.toNat + (nq.a1.toNat - 1) < prob.pool.size := by omega
    have hmem : bodyTid.toNat ∈ dagNodeChildIds (probToDag prob) nq := by
      unfold dagNodeChildIds; rw [haQ]; simp only [probToDag, List.mem_map]
      refine ⟨bodyTid, Array.mem_toList_iff.mpr ?_, rfl⟩
      rw [Array.mem_iff_getElem]
      refine ⟨nq.a1.toNat - 1, by simp [Array.size_extract]; omega, ?_⟩
      simp only [Array.getElem_extract]
      rw [Array.getElem?_eq_getElem hltP, Option.some.injEq] at hbodyP; exact hbodyP
    have hlt := (hwf.1.2 qTid.toNat hiQ nq hnq).2.2 _ hmem
    simpa [probToDag, hbodyP] using hlt
  have hboolQ : srQ.kind = .bool := by
    have hty := hbodyQ.2; rw [hoQ, NodeOp.ofUInt16?_toUInt16] at hty; exact hty.2.1
  have hσQ := resolveSort_kind_bool hsrQ hboolQ
  rw [evalBoolNode_or_inline2_iff hwf htyp M ρ hnc hoO haO, hqTid,
      evalBoolNode_not_iff hwf htyp M ρ hnNot hoN haN, hinst]
  unfold evalBoolNode
  rw [evalDagNode_exists (probToDag prob) M ρ hnq
    (by rw [hoQ]; exact NodeOp.ofUInt16?_toUInt16 _) hσQ haQ hpLeQ hge2 hbodyLt hvs]
  have hbodyP' : (probToDag prob).pool[nq.a0.toNat + (nq.a1.toNat - 1)]? = some bodyTid := hbodyP
  rw [hbodyP']
  simp only [Option.getD_some]
  cases Classical.em (evalBoolNode (probToDag prob) M ρ instTid) with
  | inr hnot =>
    apply Or.inl; intro h
    apply hnot; unfold evalBoolNode
    cases hev : evalDagNode (probToDag prob) M ρ instTid.toNat with
    | none => rw [hev] at h; exact h
    | some v => rcases v with ⟨σ, p⟩; rw [hev] at h; cases σ <;> exact h
  | inl hhold =>
    apply Or.inr
    refine evalExists_intro M vs _ ρ args ?_
    unfold evalBoolNode at hhold
    rw [hsubst]
    cases hev : evalDagNode (probToDag prob) M ρ instTid.toNat with
    | none => rw [hev] at hhold; exact hhold
    | some v => rcases v with ⟨σ, p⟩; rw [hev] at hhold; cases σ <;> exact hhold

end

end LeanQbe.T.Examples.Sundance.Proofs.Lib
