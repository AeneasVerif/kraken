/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Sundance.Proofs.Lib.DagEvalTyped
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

public section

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
  rw [hop, NodeOp.ofUInt16?_toUInt16] at hcases
  have hbool : sk0.kind = .bool ∧ sr.kind = .bool := hcases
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
  rw [hop, NodeOp.ofUInt16?_toUInt16] at hcases
  have hbool : sk0.kind = .bool ∧ sk1.kind = .bool ∧ sr.kind = .bool := hcases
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
  rw [hop, NodeOp.ofUInt16?_toUInt16] at hcases
  have hbool : sk0.kind = .bool ∧ sk1.kind = .bool ∧ sr.kind = .bool := hcases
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
  rw [hop, NodeOp.ofUInt16?_toUInt16] at hcases
  have hpool : sr.kind = .bool ∧
      ∀ k < n.a1.toNat, ∃ pk, prob.pool[n.a0.toNat + k]? = some pk ∧
        ∃ ck, prob.nodes[pk.toNat]? = some ck ∧
        ∃ sk, prob.sorts[ck.sortId.toNat]? = some sk ∧ sk.kind = .bool := hcases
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
  rw [hop, NodeOp.ofUInt16?_toUInt16] at hcases
  have hpool : sr.kind = .bool ∧
      ∀ k < n.a1.toNat, ∃ pk, prob.pool[n.a0.toNat + k]? = some pk ∧
        ∃ ck, prob.nodes[pk.toNat]? = some ck ∧
        ∃ sk, prob.sorts[ck.sortId.toNat]? = some sk ∧ sk.kind = .bool := hcases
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
  rw [hop, NodeOp.ofUInt16?_toUInt16] at hcases
  have hbool : sk0.kind = .bool ∧ sk1.kind = .bool ∧ sr.kind = .bool := hcases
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
  rw [hop, NodeOp.ofUInt16?_toUInt16] at hcases
  have hbool : sk0.kind = .bool ∧ sk1.kind = .bool ∧ sr.kind = .bool := hcases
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
  rw [hop, NodeOp.ofUInt16?_toUInt16] at hcases
  have heq : c0.sortId = c1.sortId ∧ sr.kind = .bool := hcases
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
  rw [hop, NodeOp.ofUInt16?_toUInt16] at hcases
  have heq : c0.sortId = c1.sortId ∧ sr.kind = .bool := hcases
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
  rw [hop, NodeOp.ofUInt16?_toUInt16] at hcases
  have hcs : c0.sortId = c1.sortId := hcases.1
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
  rw [hop, NodeOp.ofUInt16?_toUInt16] at hcases
  obtain ⟨_, p0', p1', p2', hp0', hp1', hp2', c0, c1, c2, hrest⟩ := hcases
  rw [hp0, Option.some.injEq] at hp0'; subst hp0'
  rw [hp1, Option.some.injEq] at hp1'; subst hp1'
  rw [hp2, Option.some.injEq] at hp2'; subst hp2'
  obtain ⟨hc0, hc1, hc2, sk0, hsk0, hb0, hs1, hs2⟩ := hrest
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

private theorem dagNatLitAt?_extendDag_eq {prob : SundanceProb} {cert : SundanceCert}
    (hwf : ProbDagWf prob) {tid k : Nat}
    (hk : dagNatLitAt? (probToDag prob) tid = some k) :
    dagNatLitAt? (extendDag prob cert) tid = some k := by
  unfold dagNatLitAt? at hk ⊢
  cases hr : prob.nodes[tid]? with
  | none => simp [probToDag, hr] at hk
  | some r =>
    have htidLt : tid < prob.nodes.size := by
      cases Nat.lt_or_ge tid prob.nodes.size with
      | inl h => exact h | inr h => rw [Array.getElem?_eq_none h] at hr; cases hr
    have hsidLt : r.sortId.toNat < prob.sorts.size := (hwf.1.2 tid htidLt r hr).2.1
    have hrE : (extendDag prob cert).nodes[tid]? = some r := by
      simp [extendDag, Array.getElem?_append_left htidLt, hr]
    have hresE : resolveSort (extendDag prob cert).sorts r.sortId.toNat =
        resolveSort prob.sorts r.sortId.toNat :=
      resolveSort_append_left prob.sorts cert.sortsX r.sortId.toNat hsidLt
    simp only [probToDag, hr, Option.bind_eq_bind, Option.bind_some] at hk
    simp only [hrE, Option.bind_eq_bind, Option.bind_some, hresE]
    by_cases h1 : (r.ar != .literal || NodeOp.ofUInt16? r.op != some .intPos) = true
    · simp [h1] at hk
    · by_cases h2 : (resolveSort prob.sorts r.sortId.toNat != some .int) = true
      · simp [h1, h2] at hk
      · by_cases h3 : r.a0.toNat + r.a1.toNat > prob.lits.size
        · simp [h1, h2, h3] at hk
        · have hle : r.a0.toNat + r.a1.toNat ≤ prob.lits.size := by omega
          have hleE : ¬ r.a0.toNat + r.a1.toNat > (extendDag prob cert).lits.size := by
            simp [extendDag]; omega
          have hex : (extendDag prob cert).lits.extract r.a0.toNat (r.a0.toNat + r.a1.toNat) =
              prob.lits.extract r.a0.toNat (r.a0.toNat + r.a1.toNat) :=
            array_extract_append_left prob.lits cert.litX _ _ hle
          simp only [h1, h2, h3, ↓reduceIte] at hk
          simp only [h1, h2, hleE, ↓reduceIte, hex]
          exact hk

private theorem evalUnaryOp_restrictCertModel {prob : SundanceProb} {cert : SundanceCert}
    (M : Model (dagToSig (extendDag prob cert))) (op : NodeOp) (hne : op ≠ .dtTester)
    (resSort : SmtSort) (a1 : UInt32) (v0 : Σ σ : SmtSort, M.Val σ) :
    evalUnaryOp M op resSort a1 v0 =
      evalUnaryOp (restrictCertModel prob cert M) op resSort a1 v0 := by
  rcases v0 with ⟨σ0, x0⟩
  unfold evalUnaryOp
  cases op <;> first
    | exact (hne rfl).elim
    | rfl
    | (cases σ0 <;> first | rfl | (cases resSort <;> first | rfl | (dsimp only; split <;> rfl)))

private theorem evalBvConcatList?_restrictCertModel {prob : SundanceProb} {cert : SundanceCert}
    (M : Model (dagToSig (extendDag prob cert)))
    (vals : List (Option (Σ σ : SmtSort, M.Val σ))) :
    @evalBvConcatList? (dagToSig (extendDag prob cert)) M vals =
      @evalBvConcatList? (probToSig prob) (restrictCertModel prob cert M) vals := by
  induction vals with
  | nil => rfl
  | cons v vs ih =>
    cases v with
    | none => rfl
    | some p =>
      rcases p with ⟨σ, x⟩
      cases σ <;> try rfl
      cases vs with
      | nil => rfl
      | cons v2 vs2 =>
        conv => lhs; unfold evalBvConcatList?
        conv => rhs; unfold evalBvConcatList?
        rw [ih]; rfl

private theorem evalPooledOp_restrictCertModel {prob : SundanceProb} {cert : SundanceCert}
    (_hwf : ProbDagWf prob) (M : Model (dagToSig (extendDag prob cert)))
    (op : NodeOp) (resSort : SmtSort) (rawIds : List Nat)
    (vals : List (Option (Σ σ : SmtSort, M.Val σ)))
    (hExtNat : op = .bvextract →
      match rawIds with
      | [cHi, cLo, _] =>
        dagNatLitAt? (extendDag prob cert) cHi = dagNatLitAt? (probToDag prob) cHi ∧
        dagNatLitAt? (extendDag prob cert) cLo = dagNatLitAt? (probToDag prob) cLo
      | _ => True) :
    evalPooledOp (extendDag prob cert) M op resSort rawIds vals =
      evalPooledOp (probToDag prob) (restrictCertModel prob cert M) op resSort rawIds vals := by
  cases M with | mk R rf U uNe D dNe sym dz mz dr =>
  let M' : Model (dagToSig (extendDag prob cert)) := ⟨R, rf, U, uNe, D, dNe, sym, dz, mz, dr⟩
  change evalPooledOp (extendDag prob cert) M' op resSort rawIds vals =
    evalPooledOp (probToDag prob) (restrictCertModel prob cert M') op resSort rawIds vals
  unfold evalPooledOp
  cases op <;> try rfl
  · rw [castVal?_restrictCertModel M' .bool]; rfl
  · rw [castVal?_restrictCertModel M' .bool]; rfl
  · rw [castVal?_restrictCertModel M' .bool]; rfl
  · dsimp only; split <;> split
    · rw [castVal?_restrictCertModel M' .bool]; rfl
    · contradiction
    · contradiction
    · rfl
  · cases vals with
    | nil => rfl
    | cons v rest =>
      cases v with
      | none => rfl
      | some p =>
        rcases p with ⟨σ, x⟩; dsimp only; split <;> split
        · rw [castVal?_restrictCertModel M' σ]; rfl
        · contradiction
        · contradiction
        · rfl
  · cases vals with
    | nil => rfl
    | cons v rest =>
      cases v with
      | none => rfl
      | some p =>
        rcases p with ⟨σ, x⟩; dsimp only; split <;> split
        · rw [castVal?_restrictCertModel M' σ]; rfl
        · contradiction
        · contradiction
        · rfl
  · cases vals with
    | nil => rfl
    | cons a t1 =>
      cases a with
      | none => rfl
      | some sa =>
        rcases sa with ⟨σa, xa⟩; cases σa <;> try rfl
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
                | nil => rcases sb with ⟨σb, xb⟩; rcases sc with ⟨σc, xc⟩; dsimp only; split <;> rfl
                | cons _ _ => rfl
  · rw [castVal?_restrictCertModel M' .int]; rfl
  · rw [castVal?_restrictCertModel M' .int]; rfl
  · rw [castVal?_restrictCertModel M' .real]; rfl
  · rw [castVal?_restrictCertModel M' .real]; rfl
  · cases vals with
    | nil => rfl
    | cons v rest =>
      cases v with
      | none => rfl
      | some p =>
        rcases p with ⟨σ, x⟩; cases σ <;> try rfl
        dsimp only; rw [castVal?_restrictCertModel M' (.bv _)]; rfl
  · cases vals with
    | nil => rfl
    | cons v rest =>
      cases v with
      | none => rfl
      | some p =>
        rcases p with ⟨σ, x⟩; cases σ <;> try rfl
        dsimp only; rw [castVal?_restrictCertModel M' (.bv _)]; rfl
  · cases vals with
    | nil => rfl
    | cons v rest =>
      cases v with
      | none => rfl
      | some p =>
        rcases p with ⟨σ, x⟩; cases σ <;> try rfl
        dsimp only; rw [castVal?_restrictCertModel M' (.bv _)]; rfl
  · cases vals with
    | nil => rfl
    | cons v rest =>
      cases v with
      | none => rfl
      | some p =>
        rcases p with ⟨σ, x⟩; cases σ <;> try rfl
        dsimp only; rw [castVal?_restrictCertModel M' (.bv _)]; rfl
  · cases vals with
    | nil => rfl
    | cons v rest =>
      cases v with
      | none => rfl
      | some p =>
        rcases p with ⟨σ, x⟩; cases σ <;> try rfl
        dsimp only; rw [castVal?_restrictCertModel M' (.bv _)]; rfl
  · dsimp only; split <;> split
    · rw [evalBvConcatList?_restrictCertModel M']; rfl
    · contradiction
    · contradiction
    · rfl
  · cases vals with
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
                  have hnat := hExtNat rfl
                  cases rawIds with
                  | nil => rfl
                  | cons cHi r1 =>
                    cases r1 with
                    | nil => rfl
                    | cons cLo r2 =>
                      cases r2 with
                      | nil => rfl
                      | cons cX r3 =>
                        cases r3 with
                        | nil =>
                          dsimp only at hnat ⊢
                          rw [hnat.1, hnat.2]
                          cases dagNatLitAt? (probToDag prob) cHi with
                          | none => rfl
                          | some hiN =>
                            cases dagNatLitAt? (probToDag prob) cLo with
                            | none => rfl
                            | some loN =>
                              simp only [Option.bind_eq_bind, Option.bind_some]
                              split <;> rfl
                        | cons _ _ => rfl
                | cons _ _ => rfl
  · cases vals with
    | nil => rfl
    | cons a t1 =>
      cases a with
      | none => rfl
      | some sa =>
        rcases sa with ⟨σa, xa⟩; cases σa <;> try rfl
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
                | nil => rcases sb with ⟨σb, xb⟩; rcases sc with ⟨σc, xc⟩; dsimp only; split <;> rfl
                | cons _ _ => rfl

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
      obtain ⟨c0, hc0, sk0, hsk0, hty⟩ := hbody
      rw [hop] at hty
      have h0 : n.a0.toNat < i := hchLt n.a0.toNat (by simp [dagNodeChildIds, har])
      simp only [h0, ↓reduceDIte, ih n.a0.toNat h0 (by omega) ρ]
      cases hv0 : evalDagNode (probToDag prob) (restrictCertModel prob cert M) ρ n.a0.toNat with
      | none => rfl
      | some v0 =>
        by_cases hdt : op = .dtTester
        · subst hdt
          obtain ⟨_, _, dsym, hdsym, hret, hpl, hargs⟩ := hty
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
        · exact evalUnaryOp_restrictCertModel M op hdt resSort n.a1 v0
    | inline2 =>
      rw [har] at hbody
      obtain ⟨c0, c1, hc0, hc1, sk0, sk1, hsk0, hsk1, hty⟩ := hbody
      rw [hop] at hty
      have h0 : n.a0.toNat < i := hchLt n.a0.toNat (by simp [dagNodeChildIds, har])
      have h1 : n.a1.toNat < i := hchLt n.a1.toNat (by simp [dagNodeChildIds, har])
      simp only [h0, h1, ↓reduceDIte, ih n.a0.toNat h0 (by omega) ρ, ih n.a1.toNat h1 (by omega) ρ]
      by_cases hidx : isIndexedInline2Op op = true
      · simp only [hidx, ↓reduceIte]
        cases evalDagNode (probToDag prob) (restrictCertModel prob cert M) ρ n.a1.toNat with
        | none => rfl
        | some v1 =>
          have hnat : ∃ k, dagNatLitAt? (probToDag prob) n.a0.toNat = some k := by
            cases op <;> simp [isIndexedInline2Op] at hidx
            all_goals (obtain ⟨k, hk, _⟩ := hty; exact ⟨k, hk⟩)
          obtain ⟨k, hk⟩ := hnat
          have hkE := dagNatLitAt?_extendDag_eq (cert := cert) hwf hk
          unfold evalIndexedInline2Op
          simp only [Option.bind_eq_bind, hk, hkE, Option.bind_some]
          rcases v1 with ⟨σ1, x1⟩
          cases op <;> cases σ1 <;> rfl
      · have hidxF : isIndexedInline2Op op = false := by
          cases h : isIndexedInline2Op op <;> simp_all
        simp only [hidxF, Bool.false_eq_true, ↓reduceIte]
        cases evalDagNode (probToDag prob) (restrictCertModel prob cert M) ρ n.a0.toNat with
        | none => rfl
        | some v0 =>
          cases evalDagNode (probToDag prob) (restrictCertModel prob cert M) ρ n.a1.toNat with
          | none => rfl
          | some v1 => exact evalBinaryOp_restrictCertModel M op v0 v1
    | pooled =>
      rw [har] at hbody
      obtain ⟨hpLe, hty⟩ := hbody
      rw [hop] at hty
      have hpLeE : n.a0.toNat + n.a1.toNat ≤ (extendDag prob cert).pool.size := by
        simp [extendDag]; omega
      have hpLeR : n.a0.toNat + n.a1.toNat ≤ (probToDag prob).pool.size := hpLe
      rw [ite_eq_left_iff.mpr (fun h => (h hpLeE).elim),
          ite_eq_left_iff.mpr (fun h => (h hpLeR).elim)]
      by_cases hf : op = .forallOp
      · subst hf
        obtain ⟨h2, _, hallB⟩ := hty
        have hgetB : (extendDag prob cert).pool[n.a0.toNat + (n.a1.toNat - 1)]? =
            (probToDag prob).pool[n.a0.toNat + (n.a1.toNat - 1)]? := by
          simp [extendDag, probToDag, Array.getElem?_append_left
            (by omega : n.a0.toNat + (n.a1.toNat - 1) < prob.pool.size)]
        have hdb := decodeBinderVars_extendDag_of_typed (cert := cert) hwf n.a0.toNat
          (n.a1.toNat - 1) (by omega) hallB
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
      · by_cases he : op = .existsOp
        · subst he
          obtain ⟨h2, _, hallB⟩ := hty
          have hgetB : (extendDag prob cert).pool[n.a0.toNat + (n.a1.toNat - 1)]? =
              (probToDag prob).pool[n.a0.toNat + (n.a1.toNat - 1)]? := by
            simp [extendDag, probToDag, Array.getElem?_append_left
              (by omega : n.a0.toNat + (n.a1.toNat - 1) < prob.pool.size)]
          have hdb := decodeBinderVars_extendDag_of_typed (cert := cert) hwf n.a0.toNat
            (n.a1.toNat - 1) (by omega) hallB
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
        · have hextr : (extendDag prob cert).pool.extract n.a0.toNat (n.a0.toNat + n.a1.toNat) =
              (probToDag prob).pool.extract n.a0.toNat (n.a0.toNat + n.a1.toNat) :=
            array_extract_append_left prob.pool cert.poolX _ _ hpLe
          have hvalsEq :
              (((probToDag prob).pool.extract n.a0.toNat
                (n.a0.toNat + n.a1.toNat)).toList.map fun cid =>
                if _ : cid.toNat < i then
                  evalDagNode (extendDag prob cert) M ρ cid.toNat else none) =
              (((probToDag prob).pool.extract n.a0.toNat
                (n.a0.toNat + n.a1.toNat)).toList.map fun cid =>
                if _ : cid.toNat < i then
                  evalDagNode (probToDag prob) (restrictCertModel prob cert M) ρ cid.toNat
                else none) := by
            apply List.map_congr_left; intro cid _; split
            · rename_i hlt; exact ih cid.toNat hlt (by omega) ρ
            · rfl
          have hL' := evalDagNode_pooled_other
            (extendDag prob cert) M ρ hnE hop hresE har hpLeE hf he
          have hR' := evalDagNode_pooled_other (probToDag prob) (restrictCertModel prob cert M) ρ
            hnR hop hresR har hpLeR hf he
          have hgoal : evalDagNode (extendDag prob cert) M ρ i =
              evalDagNode (probToDag prob) (restrictCertModel prob cert M) ρ i := by
            rw [hL', hR', hextr, hvalsEq]
            refine evalPooledOp_restrictCertModel hwf M op resSort _ _ (fun hbvex => ?_)
            subst hbvex
            obtain ⟨ha3, _, p0, p1, p2, hp0, hp1, hp2, hiN, loN, hhi, hlo, _⟩ := hty
            have hex : ((probToDag prob).pool.extract n.a0.toNat
                (n.a0.toNat + n.a1.toNat)).toList = [p0, p1, p2] := by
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
              | 0 => simpa [probToDag] using hp0
              | 1 => simpa [probToDag] using hp1
              | 2 => simpa [probToDag] using hp2
            rw [hex]; simp only [List.map_cons, List.map_nil]
            exact ⟨(dagNatLitAt?_extendDag_eq hwf hhi).trans hhi.symm,
                   (dagNatLitAt?_extendDag_eq hwf hlo).trans hlo.symm⟩
          rw [hL, hR, hnE, hnR] at hgoal
          dsimp only at hgoal
          rw [hop, hresE, hresR, har] at hgoal
          dsimp only at hgoal
          rw [ite_eq_left_iff.mpr (fun h => (h hpLeE).elim),
              ite_eq_left_iff.mpr (fun h => (h hpLeR).elim)] at hgoal
          exact hgoal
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
