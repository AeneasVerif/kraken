/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Examples.Cpc.Rules.Proof
public import LeanQbe.T.Examples.Sundance.Spec.StepSoundArray
public import LeanQbe.T.Examples.Sundance.Spec.Check.sc_check_array
public import LeanQbe.T.Examples.Sundance.Check.RulesArray
public import LeanQbe.T.Examples.Sundance.Proofs.Lib.DagEval
public import LeanQbe.T.Examples.Sundance.Proofs.Lib.HelperSpecs
import Init.Omega

/-!
# Theory of Arrays L0 Soundness, Typed DAG Evaluation & Helper Specs (`ArrayBridges`)

Pure `<= std3` semantic bridge library for `SUN-ROAD-11a` (`0` sorry, `0` unsafe):
1. **L0 `ArraysEx` Soundness Theorems (`0x00B0..0x00B3`, `constArray`, congruence)**:
   - `arraysReadOverWrite_sound` (`0x00B0`),
   - `arraysReadOverWriteContra_sound` (`0x00B1`),
   - `arraysReadOverWrite1_sound` (`0x00B2` ROW1),
   - `arraysConstRead_sound` (`0x00B2` `constArray` collapse),
   - `arraysExt_sound` (`0x00B3` extensionality via `deqDiff`),
   - `arraysSelectCong_sound`, `arraysStoreCong_sound`, `arraysConstCong_sound`,
   - `arrayRulePred_sound` (`Cpc.Rules.StepRuleSound arrayRulePred`) & `scCheckArraySpec_xfree`.
2. **Typed `probToDag` Operator Evaluation & Contradiction Bridges**:
   - `evalDagNode_arraySelect`, `evalDagNode_arrayStore`, `evalDagNode_arrayConst`,
     `evalDagNode_arrayDeqDiff`,
   - `array_row1_store_contra`, `array_row1_const_contra`, `array_select_cong_contra`,
     `array_const_cong_contra`, `array_store_cong_contra`, `array_row2_contra`, `array_ext_contra`,
   - `stepConclSound_of_probContra`.
3. **15-Row `rulesArraySpecs` Table & Helper `Spec` Contracts** matching `Check/RulesArray.lean`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Sundance.Proofs.Lib

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.Cpc.SmtLib2
open LeanQbe.T.Examples.Cpc.SmtLib2.Ops
open LeanQbe.T.Examples.Cpc.Wire
open LeanQbe.T.Examples.Cpc.Dag
open LeanQbe.T.Examples.Sundance.Ref
open LeanQbe.T.Examples.Sundance.Spec
open LeanQbe.T.Examples.Sundance.Spec.Check
open LeanQbe.T.Examples.Sundance.Check
open LeanQbe.T.Examples.Sundance.Check.RulesArray

/-! ## 1. L0 Theory-of-Arrays Soundness Theorems (`<= std3`) -/

/-- **L0 Soundness of `StepOp.arraysReadOverWrite` (`0x00B0`, ROW2) (`<= std3`):**
`i = j ∨ select (store a i v) j = select a j` holds in clausal, implicational, and
premise-discharged forms over arbitrary SMT-LIB 2.6 carriers `(α, β)`. -/
public theorem arraysReadOverWrite_sound {α β : Type} (a : α → β) (i j : α) (v : β)
    (form : ArrayRuleForm) : ArrayRowProp a i j v form := by
  cases form with
  | clausalOr =>
    cases Classical.em (i = j) with
    | inl hij => exact Or.inl hij
    | inr hij => exact Or.inr (Arrays.select_store_ne a hij v)
  | implication =>
    intro hij
    exact Arrays.select_store_ne a hij v
  | premiseUnit =>
    intro hij
    exact Arrays.select_store_ne a hij v

/-- **L0 Soundness of `StepOp.arraysReadOverWriteContra` (`0x00B1`, `<= std3`):**
ROW2 contrapositive `select (store a i v) j ≠ select a j → i = j` over arbitrary `(α, β)`. -/
public theorem arraysReadOverWriteContra_sound {α β : Type} (a : α → β) (i j : α) (v : β)
    (form : ArrayRuleForm) : ArrayRowContraProp a i j v form := by
  cases form with
  | clausalOr =>
    cases Classical.em (i = j) with
    | inl hij => exact Or.inr hij
    | inr hij => exact Or.inl (Arrays.select_store_ne a hij v)
  | implication =>
    intro hne
    apply Classical.byContradiction
    intro hij
    exact hne (Arrays.select_store_ne a hij v)
  | premiseUnit =>
    intro hne
    apply Classical.byContradiction
    intro hij
    exact hne (Arrays.select_store_ne a hij v)

/-- **L0 Soundness of `StepOp.arraysReadOverWrite1` (`0x00B2`, ROW1) (`<= std3`):**
`i = j → select (store a i v) j = v`. -/
public theorem arraysReadOverWrite1_sound {α β : Type} (a : α → β) (i j : α) (v : β) :
    ArrayRow1Prop a i j v := by
  intro hij
  subst hij
  exact Arrays.select_store a i v

/-- **L0 Soundness of `constArray` read collapse (`0x00B2` on `NodeOp.arrayConst`) (`<= std3`):**
`select ((as const (Array α β)) v) i = v`. -/
public theorem arraysConstRead_sound {α β : Type} (v : β) (i : α) :
    ArrayConstReadProp (α := α) v i :=
  Arrays.select_const v i

/-- **L0 Soundness of `StepOp.arraysExt` (`0x00B3`, extensionality via `deqDiff`) (`<= std3`):**
`a = b ∨ select a (deqDiff hα a b) ≠ select b (deqDiff hα a b)` holds in all three forms. -/
public theorem arraysExt_sound {α β : Type} (hα : Nonempty α) (a b : α → β)
    (form : ArrayRuleForm) : ArrayExtProp hα a b form := by
  cases form with
  | clausalOr =>
    cases Classical.em (a = b) with
    | inl hab => exact Or.inl hab
    | inr hab => exact Or.inr (Arrays.deqDiff_spec hα hab)
  | implication =>
    intro hab
    exact Arrays.deqDiff_spec hα hab
  | premiseUnit =>
    intro hab
    exact Arrays.deqDiff_spec hα hab

/-- **L0 Soundness of `select` equality congruence (`<= std3`).** -/
public theorem arraysSelectCong_sound {α β : Type} (a₁ a₂ : α → β) (i₁ i₂ : α) :
    ArraySelectCongProp a₁ a₂ i₁ i₂ := by
  rintro rfl rfl
  rfl

/-- **L0 Soundness of `store` equality congruence (`<= std3`).** -/
public theorem arraysStoreCong_sound {α β : Type} (a₁ a₂ : α → β) (i₁ i₂ : α) (v₁ v₂ : β) :
    ArrayStoreCongProp a₁ a₂ i₁ i₂ v₁ v₂ := by
  rintro rfl rfl rfl
  rfl

/-- **L0 Soundness of `constArray` equality congruence (`<= std3`).** -/
public theorem arraysConstCong_sound {α β : Type} (v₁ v₂ : β) :
    ArrayConstCongProp (α := α) v₁ v₂ := by
  rintro rfl
  rfl

/-- L3 `Cpc.Rules.StepRuleSound` compatibility for `arrayRulePred` (`<= std3`). -/
public theorem arrayRulePred_sound : Cpc.Rules.StepRuleSound arrayRulePred := by
  intro p c step premTerms _ hR M hprems
  rcases hR with ⟨_, _, _, hhold⟩
  exact hhold M hprems

/-- `scCheckArraySpec` is exception-free (`Spec.XFree`). -/
public theorem scCheckArraySpec_xfree : scCheckArraySpec.XFree :=
  fun _ _ _ _ _ h => h

/-- Equivalence between `isArrayStepOp` and the inline Boolean disjunction in `scCheckArraySpec`. -/
public theorem isArrayStepOp_eq_or (opc : StepOp) :
    isArrayStepOp opc =
      (opc == .arraysReadOverWrite || opc == .arraysReadOverWriteContra ||
       opc == .arraysReadOverWrite1 || opc == .arraysExt) := by
  cases opc <;> rfl

/-! ## 2. Typed `probToDag` Evaluation & Inversion Lemmas for `ARRAY_*` (`<= std3`) -/

private theorem sigma_val_eq_of_some_eq {α : Type} {β : α → Type} {x : α} {v1 v2 : β x}
    (h : (some ⟨x, v1⟩ : Option (Σ a, β a)) = some ⟨x, v2⟩) : v1 = v2 :=
  eq_of_heq (Sigma.mk.inj (Option.some.inj h)).2

/-- Typed evaluation of `NodeOp.arraySelect` (`IsSelectNode`) in `probToDag prob`. -/
public theorem evalDagNode_arraySelect {prob : SundanceProb}
    (hwf : ProbDagWf prob) (htyp : ProbTyped prob)
    (M : Model (probToSig prob)) (ρ : VarEnv M)
    {selTid arrTid idxTid : TermId} (hsel : IsSelectNode prob selTid arrTid idxTid) :
    ∃ (arrNode : NodeRec) (σi σe : SmtSort) (va : M.Val σi → M.Val σe) (vi : M.Val σi),
      arrTid.toNat < selTid.toNat ∧ idxTid.toNat < selTid.toNat ∧
      prob.nodes[arrTid.toNat]? = some arrNode ∧
      resolveSort prob.sorts arrNode.sortId.toNat = some (.array σi σe) ∧
      evalDagNode (probToDag prob) M ρ arrTid.toNat = some ⟨.array σi σe, va⟩ ∧
      evalDagNode (probToDag prob) M ρ idxTid.toNat = some ⟨σi, vi⟩ ∧
      evalDagNode (probToDag prob) M ρ selTid.toNat = some ⟨σe, Arrays.select va vi⟩ := by
  rcases hsel with ⟨n, hn, hop, har, rfl, rfl⟩
  have hiSz : selTid.toNat < prob.nodes.size := by
    cases Nat.lt_or_ge selTid.toNat prob.nodes.size with
    | inl h => exact h
    | inr h => rw [Array.getElem?_eq_none h] at hn; cases hn
  have ha0Lt : n.a0.toNat < selTid.toNat :=
    (hwf.1.2 selTid.toNat hiSz n hn).2.2 n.a0.toNat (by simp [dagNodeChildIds, har])
  have ha1Lt : n.a1.toNat < selTid.toNat :=
    (hwf.1.2 selTid.toNat hiSz n hn).2.2 n.a1.toNat (by simp [dagNodeChildIds, har])
  obtain ⟨n', hn', sr, hsr, hbody⟩ := htyp.2 selTid.toNat hiSz
  rw [hn, Option.some.injEq] at hn'; subst hn'
  rw [har] at hbody
  obtain ⟨c0, c1, hc0, hc1, sk0, sk1, hsk0, _, hcases⟩ := hbody
  rw [hop, NodeOp.ofUInt16?_toUInt16] at hcases
  obtain ⟨si, se, _, _, hsi, hse, hsar⟩ := resolveSort_array_of_dagWf hwf hsk0 hcases.1
  obtain ⟨c0', σ0, v0, hc0', hσ0, hev0⟩ :=
    evalDagNode_of_probTyped hwf htyp M ρ n.a0.toNat (by omega)
  obtain ⟨c1', σ1, v1, hc1', hσ1, hev1⟩ :=
    evalDagNode_of_probTyped hwf htyp M ρ n.a1.toNat (by omega)
  rw [hc0, Option.some.injEq] at hc0'; subst hc0'
  rw [hc1, Option.some.injEq] at hc1'; subst hc1'
  have hσ0Eq : σ0 = .array si se := by rw [hσ0, Option.some.injEq] at hsar; exact hsar
  have hσ1Eq : σ1 = si := by rw [hcases.2.1, hsi, Option.some.injEq] at hσ1; exact hσ1.symm
  have hσRes : resolveSort prob.sorts n.sortId.toNat = some se := by rw [hcases.2.2]; exact hse
  cases hσ0Eq; cases hσ1Eq
  refine ⟨c0, si, se, v0, v1, ha0Lt, ha1Lt, hc0, hsar, hev0, hev1, ?_⟩
  rw [evalDagNode_inline2 (probToDag prob) M ρ hn
    (by rw [hop]; exact NodeOp.ofUInt16?_toUInt16 _) hσRes har ha0Lt ha1Lt rfl, hev0, hev1]
  unfold evalBinaryOp; dsimp only; simp only [↓reduceDIte]

/-- Typed evaluation of `NodeOp.arrayStore` (`IsStoreNode`) in `probToDag prob`. -/
public theorem evalDagNode_arrayStore {prob : SundanceProb}
    (hwf : ProbDagWf prob) (htyp : ProbTyped prob)
    (M : Model (probToSig prob)) (ρ : VarEnv M)
    {storeTid baseTid idxTid valTid : TermId}
    (hst : IsStoreNode prob storeTid baseTid idxTid valTid) :
    ∃ (stNode : NodeRec) (σi σe : SmtSort)
      (va : M.Val σi → M.Val σe) (vi : M.Val σi) (vv : M.Val σe),
      baseTid.toNat < storeTid.toNat ∧ idxTid.toNat < storeTid.toNat ∧
      valTid.toNat < storeTid.toNat ∧
      prob.nodes[storeTid.toNat]? = some stNode ∧
      resolveSort prob.sorts stNode.sortId.toNat = some (.array σi σe) ∧
      evalDagNode (probToDag prob) M ρ baseTid.toNat = some ⟨.array σi σe, va⟩ ∧
      evalDagNode (probToDag prob) M ρ idxTid.toNat = some ⟨σi, vi⟩ ∧
      evalDagNode (probToDag prob) M ρ valTid.toNat = some ⟨σe, vv⟩ ∧
      evalDagNode (probToDag prob) M ρ storeTid.toNat =
        some ⟨.array σi σe, Arrays.store va vi vv⟩ := by
  rcases hst with ⟨n, hn, hop, har, ha3, hp0, hp1, hp2⟩
  have hiSz : storeTid.toNat < prob.nodes.size := by
    cases Nat.lt_or_ge storeTid.toNat prob.nodes.size with
    | inl h => exact h
    | inr h => rw [Array.getElem?_eq_none h] at hn; cases hn
  obtain ⟨n', hn', sr, hsr, hbody⟩ := htyp.2 storeTid.toNat hiSz
  rw [hn, Option.some.injEq] at hn'; subst hn'
  rw [har] at hbody
  obtain ⟨hpLe, hcases⟩ := hbody
  rw [hop, NodeOp.ofUInt16?_toUInt16] at hcases
  obtain ⟨_, harr, p0', p1', p2', hp0', hp1', hp2', c0, c1, c2, hc0, hc1, hc2, hs0, hs1, hs2⟩ :=
    hcases
  rw [hp0, Option.some.injEq] at hp0'; subst hp0'
  rw [hp1, Option.some.injEq] at hp1'; subst hp1'
  rw [hp2, Option.some.injEq] at hp2'; subst hp2'
  obtain ⟨si, se, _, _, hsi, hse, hsar⟩ := resolveSort_array_of_dagWf hwf hsr harr
  have hex : (prob.pool.extract n.a0.toNat (n.a0.toNat + n.a1.toNat)).toList =
      [baseTid, idxTid, valTid] := by
    rw [ha3]
    have h0 : n.a0.toNat < prob.pool.size := by omega
    have h1 : n.a0.toNat + 1 < prob.pool.size := by omega
    have h2 : n.a0.toNat + 2 < prob.pool.size := by omega
    rw [Array.getElem?_eq_getElem h0, Option.some.injEq] at hp0
    rw [Array.getElem?_eq_getElem h1, Option.some.injEq] at hp1
    rw [Array.getElem?_eq_getElem h2, Option.some.injEq] at hp2
    apply List.ext_getElem (by simp; omega)
    intro k _ hk2
    have hk3 : k < 3 := by simpa using hk2
    simp only [Array.getElem_toList, Array.getElem_extract]
    match k with
    | 0 => simpa using hp0
    | 1 => simpa using hp1
    | 2 => simpa using hp2
  have hchLt := (hwf.1.2 storeTid.toNat hiSz n hn).2.2
  have hltCh : ∀ cid ∈ [baseTid, idxTid, valTid], cid.toNat < storeTid.toNat := by
    intro cid hcid
    apply hchLt cid.toNat
    unfold dagNodeChildIds; rw [har]
    simp only [probToDag, hex, List.mem_map]; exact ⟨cid, hcid, rfl⟩
  have hbLt := hltCh baseTid (by simp)
  have hiLt := hltCh idxTid (by simp)
  have hvLt := hltCh valTid (by simp)
  obtain ⟨c0', σ0, v0, hc0', hσ0, hev0⟩ :=
    evalDagNode_of_probTyped hwf htyp M ρ baseTid.toNat (by omega)
  obtain ⟨c1', σ1, v1, hc1', hσ1, hev1⟩ :=
    evalDagNode_of_probTyped hwf htyp M ρ idxTid.toNat (by omega)
  obtain ⟨c2', σ2, v2, hc2', hσ2, hev2⟩ :=
    evalDagNode_of_probTyped hwf htyp M ρ valTid.toNat (by omega)
  rw [hc0, Option.some.injEq] at hc0'; subst hc0'
  rw [hc1, Option.some.injEq] at hc1'; subst hc1'
  rw [hc2, Option.some.injEq] at hc2'; subst hc2'
  have hσ0Eq : σ0 = .array si se := by rw [hs0, hsar, Option.some.injEq] at hσ0; exact hσ0.symm
  have hσ1Eq : σ1 = si := by rw [hs1, hsi, Option.some.injEq] at hσ1; exact hσ1.symm
  have hσ2Eq : σ2 = se := by rw [hs2, hse, Option.some.injEq] at hσ2; exact hσ2.symm
  cases hσ0Eq; cases hσ1Eq; cases hσ2Eq
  refine ⟨n, si, se, v0, v1, v2, hbLt, hiLt, hvLt, hn, hsar, hev0, hev1, hev2, ?_⟩
  rw [evalDagNode_pooled_other (probToDag prob) M ρ hn
    (by rw [hop]; exact NodeOp.ofUInt16?_toUInt16 _) hsar har hpLe (by decide) (by decide)]
  change evalPooledOp (probToDag prob) M .arrayStore (.array si se)
    ((prob.pool.extract n.a0.toNat (n.a0.toNat + n.a1.toNat)).toList.map UInt32.toNat)
    ((prob.pool.extract n.a0.toNat (n.a0.toNat + n.a1.toNat)).toList.map _) = _
  rw [hex]
  simp only [List.map_cons, List.map_nil, hbLt, hiLt, hvLt, ↓reduceDIte,
    hev0, hev1, hev2, evalPooledOp, and_self]

/-- Typed evaluation of `NodeOp.arrayConst` (`IsConstArrayNode`) in `probToDag prob`. -/
public theorem evalDagNode_arrayConst {prob : SundanceProb}
    (hwf : ProbDagWf prob) (htyp : ProbTyped prob)
    (M : Model (probToSig prob)) (ρ : VarEnv M)
    {constTid valTid : TermId} (hcst : IsConstArrayNode prob constTid valTid) :
    ∃ (cNode : NodeRec) (σi σe : SmtSort) (vv : M.Val σe),
      valTid.toNat < constTid.toNat ∧
      prob.nodes[constTid.toNat]? = some cNode ∧
      resolveSort prob.sorts cNode.sortId.toNat = some (.array σi σe) ∧
      evalDagNode (probToDag prob) M ρ valTid.toNat = some ⟨σe, vv⟩ ∧
      evalDagNode (probToDag prob) M ρ constTid.toNat =
        some ⟨.array σi σe, Arrays.constArray vv⟩ := by
  rcases hcst with ⟨n, hn, hop, har, rfl⟩
  have hiSz : constTid.toNat < prob.nodes.size := by
    cases Nat.lt_or_ge constTid.toNat prob.nodes.size with
    | inl h => exact h
    | inr h => rw [Array.getElem?_eq_none h] at hn; cases hn
  have ha0Lt : n.a0.toNat < constTid.toNat :=
    (hwf.1.2 constTid.toNat hiSz n hn).2.2 n.a0.toNat (by simp [dagNodeChildIds, har])
  obtain ⟨n', hn', sr, hsr, hbody⟩ := htyp.2 constTid.toNat hiSz
  rw [hn, Option.some.injEq] at hn'; subst hn'
  rw [har] at hbody
  obtain ⟨c0, hc0, _, _, hcases⟩ := hbody
  rw [hop, NodeOp.ofUInt16?_toUInt16] at hcases
  obtain ⟨si, se, _, _, _, hse, hsar⟩ := resolveSort_array_of_dagWf hwf hsr hcases.1
  obtain ⟨c0', σ0, v0, hc0', hσ0, hev0⟩ :=
    evalDagNode_of_probTyped hwf htyp M ρ n.a0.toNat (by omega)
  rw [hc0, Option.some.injEq] at hc0'; subst hc0'
  have hσ0Eq : σ0 = se := by rw [hcases.2, hse, Option.some.injEq] at hσ0; exact hσ0.symm
  cases hσ0Eq
  refine ⟨n, si, se, v0, ha0Lt, hn, hsar, hev0, ?_⟩
  rw [evalDagNode_inline1 (probToDag prob) M ρ hn
    (by rw [hop]; exact NodeOp.ofUInt16?_toUInt16 _) hsar har ha0Lt, hev0]
  unfold evalUnaryOp; dsimp only; simp only [↓reduceDIte]

/-- Typed evaluation of `NodeOp.arrayDeqDiff` (`IsArrayDeqDiffNode`) in `probToDag prob`. -/
public theorem evalDagNode_arrayDeqDiff {prob : SundanceProb}
    (hwf : ProbDagWf prob) (htyp : ProbTyped prob)
    (M : Model (probToSig prob)) (ρ : VarEnv M)
    {diffTid aTid bTid : TermId} (hdiff : IsArrayDeqDiffNode prob diffTid aTid bTid) :
    ∃ (σi σe : SmtSort) (va vb : M.Val σi → M.Val σe),
      aTid.toNat < diffTid.toNat ∧ bTid.toNat < diffTid.toNat ∧
      evalDagNode (probToDag prob) M ρ aTid.toNat = some ⟨.array σi σe, va⟩ ∧
      evalDagNode (probToDag prob) M ρ bTid.toNat = some ⟨.array σi σe, vb⟩ ∧
      evalDagNode (probToDag prob) M ρ diffTid.toNat =
        some ⟨σi, Arrays.deqDiff (M.valNonempty σi) va vb⟩ := by
  rcases hdiff with ⟨n, hn, hop, har, rfl, rfl⟩
  have hiSz : diffTid.toNat < prob.nodes.size := by
    cases Nat.lt_or_ge diffTid.toNat prob.nodes.size with
    | inl h => exact h
    | inr h => rw [Array.getElem?_eq_none h] at hn; cases hn
  have ha0Lt : n.a0.toNat < diffTid.toNat :=
    (hwf.1.2 diffTid.toNat hiSz n hn).2.2 n.a0.toNat (by simp [dagNodeChildIds, har])
  have ha1Lt : n.a1.toNat < diffTid.toNat :=
    (hwf.1.2 diffTid.toNat hiSz n hn).2.2 n.a1.toNat (by simp [dagNodeChildIds, har])
  obtain ⟨n', hn', _, _, hbody⟩ := htyp.2 diffTid.toNat hiSz
  rw [hn, Option.some.injEq] at hn'; subst hn'
  rw [har] at hbody
  obtain ⟨c0, c1, hc0, hc1, sk0, _, hsk0, _, hcases⟩ := hbody
  rw [hop, NodeOp.ofUInt16?_toUInt16] at hcases
  obtain ⟨si, se, _, _, hsi, _, hsar⟩ := resolveSort_array_of_dagWf hwf hsk0 hcases.1
  obtain ⟨c0', σ0, v0, hc0', hσ0, hev0⟩ :=
    evalDagNode_of_probTyped hwf htyp M ρ n.a0.toNat (by omega)
  obtain ⟨c1', σ1, v1, hc1', hσ1, hev1⟩ :=
    evalDagNode_of_probTyped hwf htyp M ρ n.a1.toNat (by omega)
  rw [hc0, Option.some.injEq] at hc0'; subst hc0'
  rw [hc1, Option.some.injEq] at hc1'; subst hc1'
  have hσ0Eq : σ0 = .array si se := by rw [hσ0, Option.some.injEq] at hsar; exact hsar
  have hσ1Eq : σ1 = .array si se := by
    rw [← hcases.2.1, hsar, Option.some.injEq] at hσ1; exact hσ1.symm
  have hσRes : resolveSort prob.sorts n.sortId.toNat = some si := by rw [hcases.2.2]; exact hsi
  cases hσ0Eq; cases hσ1Eq
  refine ⟨si, se, v0, v1, ha0Lt, ha1Lt, hev0, hev1, ?_⟩
  rw [evalDagNode_inline2 (probToDag prob) M ρ hn
    (by rw [hop]; exact NodeOp.ofUInt16?_toUInt16 _) hσRes har ha0Lt ha1Lt rfl, hev0, hev1]
  unfold evalBinaryOp; dsimp only; simp only [and_self, ↓reduceDIte]

/-! ## 3. DAG-Level Contradiction & `StepConclSound` Bridges for `RulesArray.lean` -/

/-- Store ROW1 contradiction: `select(store(a, i, v), j) ≠ v` with `eval(i) = eval(j)` is
`False`. -/
public theorem array_row1_store_contra {prob : SundanceProb}
    (hwf : ProbDagWf prob) (htyp : ProbTyped prob)
    (M : Model (probToSig prob)) (ρ : VarEnv M)
    {t1 arr1 idx1 base stIdx t2 : TermId}
    (hsel : IsSelectNode prob t1 arr1 idx1)
    (hst : IsStoreNode prob arr1 base stIdx t2)
    (hij : evalDagNode (probToDag prob) M ρ stIdx.toNat =
           evalDagNode (probToDag prob) M ρ idx1.toNat)
    (hne : evalDagNode (probToDag prob) M ρ t1.toNat ≠
           evalDagNode (probToDag prob) M ρ t2.toNat) :
    False := by
  obtain ⟨_, σi, σe, vArr, vIdx, _, _, _, _, hevArr, hevIdx, hevSel⟩ :=
    evalDagNode_arraySelect hwf htyp M ρ hsel
  obtain ⟨_, σi', σe', va, vi, vv, _, _, _, _, _, _, hevStIdx, hevVal, hevSt⟩ :=
    evalDagNode_arrayStore hwf htyp M ρ hst
  rw [hevSt] at hevArr
  rcases SmtSort.array.inj (Sigma.mk.inj (Option.some.inj hevArr)).1 with ⟨rfl, rfl⟩
  have hArrEq : vArr = Arrays.store va vi vv := sigma_val_eq_of_some_eq hevArr.symm
  rw [hevStIdx, hevIdx] at hij
  have hIdxEq : vi = vIdx := sigma_val_eq_of_some_eq hij
  apply hne
  rw [hevSel, hevVal, hArrEq, ← hIdxEq, arraysReadOverWrite1_sound va vi vi vv rfl]

/-- `constArray` read collapse contradiction: `select(constArray(v), j) ≠ v` is `False`. -/
public theorem array_row1_const_contra {prob : SundanceProb}
    (hwf : ProbDagWf prob) (htyp : ProbTyped prob)
    (M : Model (probToSig prob)) (ρ : VarEnv M)
    {t1 arr1 idx1 t2 : TermId}
    (hsel : IsSelectNode prob t1 arr1 idx1)
    (hcst : IsConstArrayNode prob arr1 t2)
    (hne : evalDagNode (probToDag prob) M ρ t1.toNat ≠
           evalDagNode (probToDag prob) M ρ t2.toNat) :
    False := by
  obtain ⟨_, σi, σe, vArr, vIdx, _, _, _, _, hevArr, _, hevSel⟩ :=
    evalDagNode_arraySelect hwf htyp M ρ hsel
  obtain ⟨_, σi', σe', vv, _, _, _, hevVal, hevCst⟩ :=
    evalDagNode_arrayConst hwf htyp M ρ hcst
  rw [hevCst] at hevArr
  rcases SmtSort.array.inj (Sigma.mk.inj (Option.some.inj hevArr)).1 with ⟨rfl, rfl⟩
  have hArrEq : vArr = Arrays.constArray vv := sigma_val_eq_of_some_eq hevArr.symm
  apply hne
  rw [hevSel, hevVal, hArrEq, arraysConstRead_sound vv vIdx]

/-- `select` congruence contradiction: `select(a1, i1) ≠ select(a2, i2)` with `eval(a1) = eval(a2)`
and `eval(i1) = eval(i2)` is `False`. -/
public theorem array_select_cong_contra {prob : SundanceProb}
    (hwf : ProbDagWf prob) (htyp : ProbTyped prob)
    (M : Model (probToSig prob)) (ρ : VarEnv M)
    {t1 arr1 idx1 t2 arr2 idx2 : TermId}
    (hsel1 : IsSelectNode prob t1 arr1 idx1)
    (hsel2 : IsSelectNode prob t2 arr2 idx2)
    (hsid : ∃ n1 n2 : NodeRec, prob.nodes[arr1.toNat]? = some n1 ∧
      prob.nodes[arr2.toNat]? = some n2 ∧ n1.sortId = n2.sortId)
    (haEq : evalDagNode (probToDag prob) M ρ arr1.toNat =
            evalDagNode (probToDag prob) M ρ arr2.toNat)
    (hiEq : evalDagNode (probToDag prob) M ρ idx1.toNat =
            evalDagNode (probToDag prob) M ρ idx2.toNat)
    (hne : evalDagNode (probToDag prob) M ρ t1.toNat ≠
           evalDagNode (probToDag prob) M ρ t2.toNat) :
    False := by
  obtain ⟨an1, σi1, σe1, va1, vi1, _, _, han1, hres1, hevA1, hevI1, hevS1⟩ :=
    evalDagNode_arraySelect hwf htyp M ρ hsel1
  obtain ⟨an2, σi2, σe2, va2, vi2, _, _, han2, hres2, hevA2, hevI2, hevS2⟩ :=
    evalDagNode_arraySelect hwf htyp M ρ hsel2
  rcases hsid with ⟨n1', n2', hn1', hn2', hsEq⟩
  rw [han1, Option.some.injEq] at hn1'; subst hn1'
  rw [han2, Option.some.injEq] at hn2'; subst hn2'
  rw [hsEq, hres2, Option.some.injEq] at hres1
  rcases SmtSort.array.inj hres1 with ⟨rfl, rfl⟩
  rw [hevA1, hevA2] at haEq
  rw [hevI1, hevI2] at hiEq
  have hva : va1 = va2 := sigma_val_eq_of_some_eq haEq
  have hvi : vi1 = vi2 := sigma_val_eq_of_some_eq hiEq
  apply hne
  rw [hevS1, hevS2, arraysSelectCong_sound va1 va2 vi1 vi2 hva hvi]

/-- `constArray` congruence contradiction: `constArray(v1) ≠ constArray(v2)` at equal array sort
with `eval(v1) = eval(v2)` is `False`. -/
public theorem array_const_cong_contra {prob : SundanceProb}
    (hwf : ProbDagWf prob) (htyp : ProbTyped prob)
    (M : Model (probToSig prob)) (ρ : VarEnv M)
    {t1 cv1 t2 cv2 : TermId}
    (hc1 : IsConstArrayNode prob t1 cv1)
    (hc2 : IsConstArrayNode prob t2 cv2)
    (hsid : ∃ n1 n2 : NodeRec, prob.nodes[t1.toNat]? = some n1 ∧
      prob.nodes[t2.toNat]? = some n2 ∧ n1.sortId = n2.sortId)
    (hvEq : evalDagNode (probToDag prob) M ρ cv1.toNat =
            evalDagNode (probToDag prob) M ρ cv2.toNat)
    (hne : evalDagNode (probToDag prob) M ρ t1.toNat ≠
           evalDagNode (probToDag prob) M ρ t2.toNat) :
    False := by
  obtain ⟨cn1, σi1, σe1, vv1, _, hcn1, hres1, hevV1, hevC1⟩ :=
    evalDagNode_arrayConst hwf htyp M ρ hc1
  obtain ⟨cn2, σi2, σe2, vv2, _, hcn2, hres2, hevV2, hevC2⟩ :=
    evalDagNode_arrayConst hwf htyp M ρ hc2
  rcases hsid with ⟨n1', n2', hn1', hn2', hsEq⟩
  rw [hcn1, Option.some.injEq] at hn1'; subst hn1'
  rw [hcn2, Option.some.injEq] at hn2'; subst hn2'
  rw [hsEq, hres2, Option.some.injEq] at hres1
  rcases SmtSort.array.inj hres1 with ⟨rfl, rfl⟩
  rw [hevV1, hevV2] at hvEq
  have hvv : vv1 = vv2 := sigma_val_eq_of_some_eq hvEq
  apply hne
  rw [hevC1, hevC2, arraysConstCong_sound vv1 vv2 hvv]

/-- `store` congruence contradiction: `store(b1, i1, v1) ≠ store(b2, i2, v2)` at equal array sort
with equal arguments is `False`. -/
public theorem array_store_cong_contra {prob : SundanceProb}
    (hwf : ProbDagWf prob) (htyp : ProbTyped prob)
    (M : Model (probToSig prob)) (ρ : VarEnv M)
    {t1 b1 i1 v1 t2 b2 i2 v2 : TermId}
    (hs1 : IsStoreNode prob t1 b1 i1 v1)
    (hs2 : IsStoreNode prob t2 b2 i2 v2)
    (hsid : ∃ n1 n2 : NodeRec, prob.nodes[t1.toNat]? = some n1 ∧
      prob.nodes[t2.toNat]? = some n2 ∧ n1.sortId = n2.sortId)
    (hbEq : evalDagNode (probToDag prob) M ρ b1.toNat =
            evalDagNode (probToDag prob) M ρ b2.toNat)
    (hiEq : evalDagNode (probToDag prob) M ρ i1.toNat =
            evalDagNode (probToDag prob) M ρ i2.toNat)
    (hvEq : evalDagNode (probToDag prob) M ρ v1.toNat =
            evalDagNode (probToDag prob) M ρ v2.toNat)
    (hne : evalDagNode (probToDag prob) M ρ t1.toNat ≠
           evalDagNode (probToDag prob) M ρ t2.toNat) :
    False := by
  obtain ⟨sn1, σi1, σe1, va1, vi1, vv1, _, _, _, hsn1, hres1, hevB1, hevI1, hevV1, hevS1⟩ :=
    evalDagNode_arrayStore hwf htyp M ρ hs1
  obtain ⟨sn2, σi2, σe2, va2, vi2, vv2, _, _, _, hsn2, hres2, hevB2, hevI2, hevV2, hevS2⟩ :=
    evalDagNode_arrayStore hwf htyp M ρ hs2
  rcases hsid with ⟨n1', n2', hn1', hn2', hsEq⟩
  rw [hsn1, Option.some.injEq] at hn1'; subst hn1'
  rw [hsn2, Option.some.injEq] at hn2'; subst hn2'
  rw [hsEq, hres2, Option.some.injEq] at hres1
  rcases SmtSort.array.inj hres1 with ⟨rfl, rfl⟩
  rw [hevB1, hevB2] at hbEq
  rw [hevI1, hevI2] at hiEq
  rw [hevV1, hevV2] at hvEq
  have hva : va1 = va2 := sigma_val_eq_of_some_eq hbEq
  have hvi : vi1 = vi2 := sigma_val_eq_of_some_eq hiEq
  have hvv : vv1 = vv2 := sigma_val_eq_of_some_eq hvEq
  apply hne
  rw [hevS1, hevS2, arraysStoreCong_sound va1 va2 vi1 vi2 vv1 vv2 hva hvi hvv]

/-- ROW2 / ROW-contra contradiction (`0x00B0`, `0x00B1`):
`IsRow2SelectPair prob selW selR iTid jTid` with `eval(iTid) ≠ eval(jTid)` and
`eval(selW) ≠ eval(selR)` is `False`. -/
public theorem array_row2_contra {prob : SundanceProb}
    (hwf : ProbDagWf prob) (htyp : ProbTyped prob)
    (M : Model (probToSig prob)) (ρ : VarEnv M)
    {selW selR iTid jTid : TermId}
    (hpair : IsRow2SelectPair prob selW selR iTid jTid)
    (hijNe : evalDagNode (probToDag prob) M ρ iTid.toNat ≠
             evalDagNode (probToDag prob) M ρ jTid.toNat)
    (hselNe : evalDagNode (probToDag prob) M ρ selW.toNat ≠
              evalDagNode (probToDag prob) M ρ selR.toNat) :
    False := by
  rcases hpair with ⟨storeTid, baseTid, valTid, hselW, hst, hselR⟩
  obtain ⟨_, σiW, σeW, vSt, vjW, _, _, _, _, hevStW, hevJW, hevSelW⟩ :=
    evalDagNode_arraySelect hwf htyp M ρ hselW
  obtain ⟨_, σiS, σeS, va, vi, vv, _, _, _, _, _, hevBase, hevI, _, hevSt⟩ :=
    evalDagNode_arrayStore hwf htyp M ρ hst
  obtain ⟨_, σiR, σeR, vaR, vjR, _, _, _, _, hevBaseR, hevJR, hevSelR⟩ :=
    evalDagNode_arraySelect hwf htyp M ρ hselR
  rw [hevSt] at hevStW
  rcases SmtSort.array.inj (Sigma.mk.inj (Option.some.inj hevStW)).1 with ⟨rfl, rfl⟩
  have hvSt : vSt = Arrays.store va vi vv := sigma_val_eq_of_some_eq hevStW.symm
  rw [hevBase] at hevBaseR
  rcases SmtSort.array.inj (Sigma.mk.inj (Option.some.inj hevBaseR)).1 with ⟨rfl, rfl⟩
  have hvaR : vaR = va := sigma_val_eq_of_some_eq hevBaseR.symm
  rw [hevJW] at hevJR
  have hvjR : vjR = vjW := sigma_val_eq_of_some_eq hevJR.symm
  have hij : vi ≠ vjW := fun hEq => hijNe (by rw [hevI, hevJW, hEq])
  apply hselNe
  rw [hevSelW, hevSelR, hvSt, hvaR, hvjR,
      arraysReadOverWrite_sound va vi vjW vv .premiseUnit hij]

/-- Extensionality contradiction (`0x00B3`):
`IsExtSelectPair prob saTid sbTid aTid bTid` with `eval(aTid) ≠ eval(bTid)` and
`eval(saTid) = eval(sbTid)` is `False`. -/
public theorem array_ext_contra {prob : SundanceProb}
    (hwf : ProbDagWf prob) (htyp : ProbTyped prob)
    (M : Model (probToSig prob)) (ρ : VarEnv M)
    {saTid sbTid aTid bTid : TermId}
    (hpair : IsExtSelectPair prob saTid sbTid aTid bTid)
    (habNe : evalDagNode (probToDag prob) M ρ aTid.toNat ≠
             evalDagNode (probToDag prob) M ρ bTid.toNat)
    (hsabEq : evalDagNode (probToDag prob) M ρ saTid.toNat =
              evalDagNode (probToDag prob) M ρ sbTid.toNat) :
    False := by
  rcases hpair with ⟨kTid, hsa, hsb, hdiff⟩
  obtain ⟨_, σiA, σeA, va, vkA, _, _, _, _, hevA, hevKA, hevSA⟩ :=
    evalDagNode_arraySelect hwf htyp M ρ hsa
  obtain ⟨_, σiB, σeB, vb, vkB, _, _, _, _, hevB, hevKB, hevSB⟩ :=
    evalDagNode_arraySelect hwf htyp M ρ hsb
  obtain ⟨σiD, σeD, vaD, vbD, _, _, hevAD, hevBD, hevKD⟩ :=
    evalDagNode_arrayDeqDiff hwf htyp M ρ hdiff
  rw [hevAD] at hevA
  rcases SmtSort.array.inj (Sigma.mk.inj (Option.some.inj hevA)).1 with ⟨rfl, rfl⟩
  have hva : va = vaD := sigma_val_eq_of_some_eq hevA.symm
  rw [hevBD] at hevB
  rcases SmtSort.array.inj (Sigma.mk.inj (Option.some.inj hevB)).1 with ⟨rfl, rfl⟩
  have hvb : vb = vbD := sigma_val_eq_of_some_eq hevB.symm
  rw [hevKD] at hevKA hevKB
  have hvkA : vkA = Arrays.deqDiff (M.valNonempty σiD) vaD vbD :=
    sigma_val_eq_of_some_eq hevKA.symm
  have hvkB : vkB = Arrays.deqDiff (M.valNonempty σiD) vaD vbD :=
    sigma_val_eq_of_some_eq hevKB.symm
  have hab : vaD ≠ vbD := fun hEq => habNe (by rw [hevAD, hevBD, hEq])
  rw [hevSA, hevSB, hva, hvb, hvkA, hvkB] at hsabEq
  have hselEq : Arrays.select vaD (Arrays.deqDiff (M.valNonempty σiD) vaD vbD) =
      Arrays.select vbD (Arrays.deqDiff (M.valNonempty σiD) vaD vbD) :=
    sigma_val_eq_of_some_eq hsabEq
  exact arraysExt_sound (M.valNonempty σiD) vaD vbD .premiseUnit hab hselEq

/-- Lift any `probToDag`-level proof-by-contradiction (`¬ evalBoolNode concl → False`) to full
`extendDag prob cert` `StepConclSound`. -/
public theorem stepConclSound_of_probContra {prob : SundanceProb} {cert : SundanceCert}
    {factTerms : List (BitVec 32)} {stepIdx : Nat} {step : DecodedStep}
    (hwf : ProbDagWf prob) (htyp : ProbTyped prob)
    (hstep : cert.steps[stepIdx]? = some step)
    (hconclLt : step.hdr.concl.toNat < prob.nodes.size)
    (hcontra : ∀ (M₀ : Model (probToSig prob)), evalProb prob M₀ →
      (∀ k < stepIdx,
        factTerms.getD k 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32 →
        (factTerms.getD k 0xFFFFFFFF#32).toNat < prob.nodes.size →
        evalBoolNode (probToDag prob) M₀ (defaultVarEnv M₀)
          (UInt32.ofBitVec (factTerms.getD k 0xFFFFFFFF#32))) →
      ¬ evalBoolNode (probToDag prob) M₀ (defaultVarEnv M₀) step.hdr.concl →
      False) :
    StepConclSound prob cert factTerms stepIdx := by
  apply stepConclSound_of_probDag hwf htyp hstep hconclLt
  intro M₀ hM₀ hF
  exact Classical.byContradiction (hcontra M₀ hM₀ hF)

/-! ## 4. Helper `Spec` Contracts & `rulesArraySpecs` Table for `Check/RulesArray.lean` -/

/-- `sc_arr_unwrap_not(prob_ptr, node_off, tid)`: returns `inner` if `tid = not(inner)`, else
`SC_NONE_ID`. -/
@[expose] public def scArrUnwrapNotSpec : Spec [i64, i64, i64] [i64] :=
  scUnwrapNotSpec

/-- `sc_arr_eq_matches(prob_ptr, node_off, tid, t1, t2, want_op)`: checks symmetric `want_op`
(`inline2`) match on `{t1, t2}`. -/
@[expose] public def scArrEqMatchesSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  scEqMatchesSpec

/-- `sc_arr_lit_justifies_eq(prob_ptr, node_off, tid, t1, t2, is_diseq)`: checks whether `tid`
denotes `t1 = t2` (`is_diseq = 0`) or `t1 ≠ t2` (`is_diseq ≠ 0`). -/
@[expose] public def scArrLitJustifiesEqSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  scLitJustifiesEqSpec

/-- `sc_arr_justify_eq(state_ptr, soff, t1, t2, is_diseq)`: justifies `t1 = t2` (`is_diseq = 0`)
or `t1 ≠ t2` (`is_diseq ≠ 0`) under `¬ evalBoolNode concl` + proven premises (supporting unit,
`IMPLIES`, and `INLINE2`/`POOLED` `OR` conclusions). -/
@[expose] public def scArrJustifyEqSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  scJustifyEqSpec

/-- `sc_arr_eq_or_just(state_ptr, soff, t1, t2)`: establishes `evalDagNode t1 = evalDagNode t2`
either syntactically (`t1 = t2`) or via `sc_arr_justify_eq(..., 0)`. -/
@[expose] public def scArrEqOrJustSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun ⟨statePtr, soff, t1, t2, ⟨⟩⟩ m Q _ =>
    ∃ (st : SundanceStateView) (prob : SundanceProb) (cert : SundanceCert)
      (probBytes certBytes : List UInt8)
      (factTerms scopeWs litMapWs : List (BitVec 32))
      (stepIdx : Nat) (step : DecodedStep) (R : Mem 64 → Prop),
      statePtr = st.workPtr ∧
      CheckStateInv st prob cert probBytes certBytes factTerms scopeWs litMapWs ∧
      ProbTyped prob ∧
      stepIdx = st.curStep.toNat ∧ cert.steps[stepIdx]? = some step ∧
      step.hdr.concl.toNat < prob.nodes.size ∧
      soff.toNat = cert.hdr.layout.stepOff +
        4 * stepWordOff certBytes cert.hdr.layout.stepOff stepIdx ∧
      (CheckMem st probBytes certBytes factTerms scopeWs litMapWs ⋆ R) m ∧
      ∀ (rc : BitVec 64), (rc = 0#64 ∨ rc = 1#64) →
        (rc = 1#64 →
          ∀ (M : Model (probToSig prob)), evalProb prob M →
            (∀ k < stepIdx,
              let raw := factTerms.getD k 0xFFFFFFFF#32
              raw ≠ 0xFFFFFFFF#32 → raw.toNat < prob.nodes.size →
              evalBoolNode (probToDag prob) M (defaultVarEnv M) (UInt32.ofBitVec raw)) →
            ¬ evalBoolNode (probToDag prob) M (defaultVarEnv M) step.hdr.concl →
            evalDagNode (probToDag prob) M (defaultVarEnv M) t1.toNat =
              evalDagNode (probToDag prob) M (defaultVarEnv M) t2.toNat) →
        Q (rc, ⟨⟩) m

/-- Read-only candidate-finder contract on `(prob_ptr, node_off, pool_off, concl)`
(`sc_arr_find_pos_eq`, `sc_arr_try_row2_lit`, `sc_arr_find_ext_cand`): preserves memory and
requires only `ProbDagWf` + `ProbTyped` + `concl < prob.nodes.size`. -/
@[expose] public def scArrProbScan4Spec : Spec [i64, i64, i64, i64] [i64] :=
  fun ⟨probPtr, nodeOff, poolOff, tid, ⟨⟩⟩ m Q _ =>
    ∃ (prob : SundanceProb) (probBytes : List UInt8) (R : Mem 64 → Prop),
      (bytes probPtr probBytes ⋆ R) m ∧
      decodeProbBytes? probBytes = some prob ∧ ProbDagWf prob ∧ ProbTyped prob ∧
      nodeOff.toNat = prob.hdr.layout.nodeOff ∧
      poolOff.toNat = prob.hdr.layout.poolOff ∧
      tid.toNat < prob.nodes.size ∧
      ∀ (r : BitVec 64), Q (r, ⟨⟩) m

/-- Read-only candidate-finder contract on `(prob_ptr, node_off, lit_tid)`
(`sc_arr_try_ext_lit`). -/
@[expose] public def scArrTryExtLitSpec : Spec [i64, i64, i64] [i64] :=
  fun ⟨probPtr, nodeOff, tid, ⟨⟩⟩ m Q _ =>
    ∃ (prob : SundanceProb) (probBytes : List UInt8) (R : Mem 64 → Prop),
      (bytes probPtr probBytes ⋆ R) m ∧
      decodeProbBytes? probBytes = some prob ∧ ProbDagWf prob ∧ ProbTyped prob ∧
      nodeOff.toNat = prob.hdr.layout.nodeOff ∧
      tid.toNat < prob.nodes.size ∧
      ∀ (r : BitVec 64), Q (r, ⟨⟩) m

/-- Read-only candidate-finder contract on `(state_ptr, soff, concl)` (`sc_arr_find_row2_cand`). -/
@[expose] public def scArrFindRow2CandSpec : Spec [i64, i64, i64] [i64] :=
  fun ⟨statePtr, soff, concl, ⟨⟩⟩ m Q _ =>
    ∃ (st : SundanceStateView) (prob : SundanceProb) (cert : SundanceCert)
      (probBytes certBytes : List UInt8)
      (factTerms scopeWs litMapWs : List (BitVec 32))
      (stepIdx : Nat) (step : DecodedStep) (R : Mem 64 → Prop),
      statePtr = st.workPtr ∧
      CheckStateInv st prob cert probBytes certBytes factTerms scopeWs litMapWs ∧
      ProbTyped prob ∧
      stepIdx = st.curStep.toNat ∧ cert.steps[stepIdx]? = some step ∧
      concl.toNat < prob.nodes.size ∧
      soff.toNat = cert.hdr.layout.stepOff +
        4 * stepWordOff certBytes cert.hdr.layout.stepOff stepIdx ∧
      (CheckMem st probBytes certBytes factTerms scopeWs litMapWs ⋆ R) m ∧
      ∀ (r : BitVec 64), Q (r, ⟨⟩) m

/-- `sc_arr_match_row2_dir(prob_ptr, node_off, pool_off, w_tid, r_tid)`: returns `1` iff
`w_tid = select(store(base_a, i_tid, val), j_tid)` and `r_tid = select(base_a, j_tid)`. -/
@[expose] public def scArrMatchRow2DirSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun ⟨probPtr, nodeOff, poolOff, wTid, rTid, ⟨⟩⟩ m Q _ =>
    ∃ (prob : SundanceProb) (probBytes : List UInt8) (R : Mem 64 → Prop),
      (bytes probPtr probBytes ⋆ R) m ∧
      decodeProbBytes? probBytes = some prob ∧ ProbDagWf prob ∧ ProbTyped prob ∧
      nodeOff.toNat = prob.hdr.layout.nodeOff ∧
      poolOff.toNat = prob.hdr.layout.poolOff ∧
      wTid.toNat < prob.nodes.size ∧ rTid.toNat < prob.nodes.size ∧
      ∀ (rc : BitVec 64), (rc = 0#64 ∨ rc = 1#64) →
        (rc = 1#64 →
          ∃ wn sn : NodeRec, ∃ baseTid iTid valTid : TermId,
            prob.nodes[wTid.toNat]? = some wn ∧
            wn.op = NodeOp.arraySelect.toUInt16 ∧ wn.ar = .inline2 ∧
            prob.nodes[wn.a0.toNat]? = some sn ∧
            sn.op = NodeOp.arrayStore.toUInt16 ∧ sn.ar = .pooled ∧ sn.a1.toNat = 3 ∧
            prob.pool[sn.a0.toNat]? = some baseTid ∧
            prob.pool[sn.a0.toNat + 1]? = some iTid ∧
            prob.pool[sn.a0.toNat + 2]? = some valTid ∧
            IsSelectNode prob (UInt32.ofNat rTid.toNat) baseTid wn.a1) →
        Q (rc, ⟨⟩) m

/-- Shared 4-arg step-verifier contract (`sc_arr_verify_row1_dir`, `sc_arr_verify_row2`,
`sc_arr_verify_ext`): when `rc = 1#64`, establishes `StepConclSound prob cert factTerms stepIdx`. -/
@[expose] public def scArrVerifyPairSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun ⟨statePtr, soff, _a, _b, ⟨⟩⟩ m Q _ =>
    ∃ (st : SundanceStateView) (prob : SundanceProb) (cert : SundanceCert)
      (probBytes certBytes : List UInt8)
      (factTerms scopeWs litMapWs : List (BitVec 32))
      (stepIdx : Nat) (step : DecodedStep) (R : Mem 64 → Prop),
      statePtr = st.workPtr ∧
      CheckStateInv st prob cert probBytes certBytes factTerms scopeWs litMapWs ∧
      ProbTyped prob ∧
      stepIdx = st.curStep.toNat ∧ cert.steps[stepIdx]? = some step ∧
      step.hdr.concl.toNat < prob.nodes.size ∧
      soff.toNat = cert.hdr.layout.stepOff +
        4 * stepWordOff certBytes cert.hdr.layout.stepOff stepIdx ∧
      (CheckMem st probBytes certBytes factTerms scopeWs litMapWs ⋆ R) m ∧
      ∀ (rc : BitVec 64), (rc = 0#64 ∨ rc = 1#64) →
        (rc = 1#64 → StepConclSound prob cert factTerms stepIdx) →
        Q (rc, ⟨⟩) m

/-- `sc_arr_check_row1(state_ptr, soff, concl)`: verifies `0x00B2` (`StepConclSound`). -/
@[expose] public def scArrCheckRow1Spec : Spec [i64, i64, i64] [i64] :=
  fun ⟨statePtr, soff, concl, ⟨⟩⟩ m Q _ =>
    ∃ (st : SundanceStateView) (prob : SundanceProb) (cert : SundanceCert)
      (probBytes certBytes : List UInt8)
      (factTerms scopeWs litMapWs : List (BitVec 32))
      (stepIdx : Nat) (step : DecodedStep) (R : Mem 64 → Prop),
      statePtr = st.workPtr ∧
      CheckStateInv st prob cert probBytes certBytes factTerms scopeWs litMapWs ∧
      ProbTyped prob ∧
      stepIdx = st.curStep.toNat ∧ cert.steps[stepIdx]? = some step ∧
      concl.toNat = step.hdr.concl.toNat ∧ concl.toNat < prob.nodes.size ∧
      soff.toNat = cert.hdr.layout.stepOff +
        4 * stepWordOff certBytes cert.hdr.layout.stepOff stepIdx ∧
      (CheckMem st probBytes certBytes factTerms scopeWs litMapWs ⋆ R) m ∧
      ∀ (rc : BitVec 64), (rc = 0#64 ∨ rc = 1#64) →
        (rc = 1#64 → StepConclSound prob cert factTerms stepIdx) →
        Q (rc, ⟨⟩) m

/-- `15`-row specification table aligned 1-to-1 with `RulesArray.fns`. -/
@[expose] public def rulesArraySpecs : List SpecEntry :=
  [ ⟨"sc_arr_unwrap_not",       [i64, i64, i64],                [i64],
      scArrUnwrapNotSpec, true⟩
  , ⟨"sc_arr_eq_matches",       [i64, i64, i64, i64, i64, i64], [i64],
      scArrEqMatchesSpec, true⟩
  , ⟨"sc_arr_lit_justifies_eq", [i64, i64, i64, i64, i64, i64], [i64],
      scArrLitJustifiesEqSpec, true⟩
  , ⟨"sc_arr_justify_eq",       [i64, i64, i64, i64, i64],      [i64],
      scArrJustifyEqSpec, true⟩
  , ⟨"sc_arr_eq_or_just",       [i64, i64, i64, i64],           [i64],
      scArrEqOrJustSpec, true⟩
  , ⟨"sc_arr_find_pos_eq",      [i64, i64, i64, i64],           [i64],
      scArrProbScan4Spec, true⟩
  , ⟨"sc_arr_verify_row1_dir",  [i64, i64, i64, i64],           [i64],
      scArrVerifyPairSpec, true⟩
  , ⟨"sc_arr_check_row1",       [i64, i64, i64],                [i64],
      scArrCheckRow1Spec, true⟩
  , ⟨"sc_arr_match_row2_dir",   [i64, i64, i64, i64, i64],      [i64],
      scArrMatchRow2DirSpec, true⟩
  , ⟨"sc_arr_try_row2_lit",     [i64, i64, i64, i64],           [i64],
      scArrProbScan4Spec, true⟩
  , ⟨"sc_arr_find_row2_cand",   [i64, i64, i64],                [i64],
      scArrFindRow2CandSpec, true⟩
  , ⟨"sc_arr_verify_row2",      [i64, i64, i64, i64],           [i64],
      scArrVerifyPairSpec, true⟩
  , ⟨"sc_arr_try_ext_lit",      [i64, i64, i64],                [i64],
      scArrTryExtLitSpec, true⟩
  , ⟨"sc_arr_find_ext_cand",    [i64, i64, i64, i64],           [i64],
      scArrProbScan4Spec, true⟩
  , ⟨"sc_arr_verify_ext",       [i64, i64, i64, i64],           [i64],
      scArrVerifyPairSpec, true⟩
  , ⟨"sc_check_array",          [i64, i64],                     [i64],
      scCheckArraySpec, true⟩ ]

public theorem scArrUnwrapNotSpec_xfree : scArrUnwrapNotSpec.XFree := fun _ _ _ _ _ h => h
public theorem scArrEqMatchesSpec_xfree : scArrEqMatchesSpec.XFree := fun _ _ _ _ _ h => h
public theorem scArrLitJustifiesEqSpec_xfree : scArrLitJustifiesEqSpec.XFree := fun _ _ _ _ _ h => h
public theorem scArrJustifyEqSpec_xfree : scArrJustifyEqSpec.XFree := fun _ _ _ _ _ h => h
public theorem scArrEqOrJustSpec_xfree : scArrEqOrJustSpec.XFree := fun _ _ _ _ _ h => h
public theorem scArrProbScan4Spec_xfree : scArrProbScan4Spec.XFree := fun _ _ _ _ _ h => h
public theorem scArrTryExtLitSpec_xfree : scArrTryExtLitSpec.XFree := fun _ _ _ _ _ h => h
public theorem scArrFindRow2CandSpec_xfree : scArrFindRow2CandSpec.XFree := fun _ _ _ _ _ h => h
public theorem scArrMatchRow2DirSpec_xfree : scArrMatchRow2DirSpec.XFree := fun _ _ _ _ _ h => h
public theorem scArrVerifyPairSpec_xfree : scArrVerifyPairSpec.XFree := fun _ _ _ _ _ h => h
public theorem scArrCheckRow1Spec_xfree : scArrCheckRow1Spec.XFree := fun _ _ _ _ _ h => h

public theorem rulesArraySpecs_sigs :
    rulesArraySpecs.map SpecEntry.sig = RulesArray.fns.map Fn.sig := rfl

public theorem rulesArraySpecs_names :
    rulesArraySpecs.map SpecEntry.name = RulesArray.fns.map Fn.name :=
  names_eq_of_sigs_eq rulesArraySpecs_sigs

public theorem rulesArraySpecs_nodup :
    (rulesArraySpecs.map SpecEntry.name).Nodup := by decide

public theorem rulesArraySpecs_noExit :
    rulesArraySpecs.all SpecEntry.noExit = true := rfl

public theorem has_sc_arr_unwrap_not {Γ : Env} (h : Γ.Sat rulesArraySpecs) :
    Γ.Has "sc_arr_unwrap_not" scArrUnwrapNotSpec :=
  sat_has_get h 0 rfl scArrUnwrapNotSpec_xfree

public theorem has_sc_arr_eq_matches {Γ : Env} (h : Γ.Sat rulesArraySpecs) :
    Γ.Has "sc_arr_eq_matches" scArrEqMatchesSpec :=
  sat_has_get h 1 rfl scArrEqMatchesSpec_xfree

public theorem has_sc_arr_lit_justifies_eq {Γ : Env} (h : Γ.Sat rulesArraySpecs) :
    Γ.Has "sc_arr_lit_justifies_eq" scArrLitJustifiesEqSpec :=
  sat_has_get h 2 rfl scArrLitJustifiesEqSpec_xfree

public theorem has_sc_arr_justify_eq {Γ : Env} (h : Γ.Sat rulesArraySpecs) :
    Γ.Has "sc_arr_justify_eq" scArrJustifyEqSpec :=
  sat_has_get h 3 rfl scArrJustifyEqSpec_xfree

public theorem has_sc_arr_eq_or_just {Γ : Env} (h : Γ.Sat rulesArraySpecs) :
    Γ.Has "sc_arr_eq_or_just" scArrEqOrJustSpec :=
  sat_has_get h 4 rfl scArrEqOrJustSpec_xfree

public theorem has_sc_arr_find_pos_eq {Γ : Env} (h : Γ.Sat rulesArraySpecs) :
    Γ.Has "sc_arr_find_pos_eq" scArrProbScan4Spec :=
  sat_has_get h 5 rfl scArrProbScan4Spec_xfree

public theorem has_sc_arr_verify_row1_dir {Γ : Env} (h : Γ.Sat rulesArraySpecs) :
    Γ.Has "sc_arr_verify_row1_dir" scArrVerifyPairSpec :=
  sat_has_get h 6 rfl scArrVerifyPairSpec_xfree

public theorem has_sc_arr_check_row1 {Γ : Env} (h : Γ.Sat rulesArraySpecs) :
    Γ.Has "sc_arr_check_row1" scArrCheckRow1Spec :=
  sat_has_get h 7 rfl scArrCheckRow1Spec_xfree

public theorem has_sc_arr_match_row2_dir {Γ : Env} (h : Γ.Sat rulesArraySpecs) :
    Γ.Has "sc_arr_match_row2_dir" scArrMatchRow2DirSpec :=
  sat_has_get h 8 rfl scArrMatchRow2DirSpec_xfree

public theorem has_sc_arr_try_row2_lit {Γ : Env} (h : Γ.Sat rulesArraySpecs) :
    Γ.Has "sc_arr_try_row2_lit" scArrProbScan4Spec :=
  sat_has_get h 9 rfl scArrProbScan4Spec_xfree

public theorem has_sc_arr_find_row2_cand {Γ : Env} (h : Γ.Sat rulesArraySpecs) :
    Γ.Has "sc_arr_find_row2_cand" scArrFindRow2CandSpec :=
  sat_has_get h 10 rfl scArrFindRow2CandSpec_xfree

public theorem has_sc_arr_verify_row2 {Γ : Env} (h : Γ.Sat rulesArraySpecs) :
    Γ.Has "sc_arr_verify_row2" scArrVerifyPairSpec :=
  sat_has_get h 11 rfl scArrVerifyPairSpec_xfree

public theorem has_sc_arr_try_ext_lit {Γ : Env} (h : Γ.Sat rulesArraySpecs) :
    Γ.Has "sc_arr_try_ext_lit" scArrTryExtLitSpec :=
  sat_has_get h 12 rfl scArrTryExtLitSpec_xfree

public theorem has_sc_arr_find_ext_cand {Γ : Env} (h : Γ.Sat rulesArraySpecs) :
    Γ.Has "sc_arr_find_ext_cand" scArrProbScan4Spec :=
  sat_has_get h 13 rfl scArrProbScan4Spec_xfree

public theorem has_sc_arr_verify_ext {Γ : Env} (h : Γ.Sat rulesArraySpecs) :
    Γ.Has "sc_arr_verify_ext" scArrVerifyPairSpec :=
  sat_has_get h 14 rfl scArrVerifyPairSpec_xfree

public theorem has_sc_check_array {Γ : Env} (h : Γ.Sat rulesArraySpecs) :
    Γ.Has "sc_check_array" scCheckArraySpec :=
  sat_has_get h 15 rfl scCheckArraySpec_xfree

end LeanQbe.T.Examples.Sundance.Proofs.Lib
