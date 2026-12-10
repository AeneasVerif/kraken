/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cpc.CheckCore.Spec.RulesArray
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.SubBridges1
import LeanQbe.T.Examples.Sundance.Proofs.Lib.ArrayBridges
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
import Init.Omega

/-!
# Evaluator-Agnostic Theory-of-Arrays Soundness Bridges (`RulesArrayBridges`)

Pure `<= std3` semantic soundness bridges over `SubEvalBundle` (`d : DagView`, `PROB ‖ CERT.NODEX`)
for all four `CPC1` Theory-of-Arrays rules (`0x00B0..0x00B3`: `RawArrayStepOk`), reusing the L0
`ArraysEx` theorems from `Sundance.Proofs.Lib.ArrayBridges` (`arraysReadOverWrite_sound`,
`arraysReadOverWrite1_sound`, `arraysConstRead_sound`, `arraysExt_sound`,
`arraysSelectCong_sound`, `arraysStoreCong_sound`, `arraysConstCong_sound`) and lifting cleanly to
both `.qfBasic` (`rawArrayStepOk_sound`) and `.fullDtQuant` (`rawArrayStepOk_soundDt`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cpc.CheckCore.Proofs

open LeanQbe.T.Native
open LeanQbe.T.Examples.Cpc.SmtLib2
open LeanQbe.T.Examples.Cpc.SmtLib2.Ops
open LeanQbe.T.Examples.Cpc.Wire
open LeanQbe.T.Examples.Cpc.Dag
open LeanQbe.T.Examples.Cpc.Rules
open LeanQbe.T.Examples.Cpc.CheckCore.Spec
open LeanQbe.T.Examples.Cpc.CheckCore.Spec.RulesArray
open LeanQbe.T.Examples.Cpc.CheckCore.Spec.SubDispatch
open LeanQbe.T.Examples.Sundance.Proofs.Lib

/-! ## 1. Clause/Implication Justification & Typed `PureDagEvalCtx` Array Evaluation -/

private theorem sigma_val_eq_loc {α : Type} {β : α → Type} {x : α} {v1 v2 : β x}
    (h : (⟨x, v1⟩ : Σ a, β a) = ⟨x, v2⟩) : v1 = v2 :=
  eq_of_heq (Sigma.mk.inj h).2

private theorem dynVal_exists_of_sortEq {d : DagView} {tm : TheoryModel}
    {ev : Nat → DynVal tm.R tm.U tm.D} {holds : Nat → Prop}
    (hctx : PureDagEvalCtx d tm ev holds) {i : Nat} (hi : i < d.nNodes)
    {σ : SmtSort} (hs : d.nodeSortExt i = σ) :
    ∃ v : Value tm.R tm.U tm.D σ, ev i = ⟨σ, v⟩ := by
  have h1 := (hctx.sortEq i hi).trans hs
  cases h : ev i with
  | mk σ' v' =>
    rw [h] at h1; dsimp only at h1; subst h1
    exact ⟨v', rfl⟩

private theorem arrJustifiesEq_lit_witness {d : DagView} {tm : TheoryModel}
    {ev : Nat → DynVal tm.R tm.U tm.D} {holds : Nat → Prop}
    (hB : SubEvalBundle d tm ev holds) {premTerms : List TermId} {concl t1 t2 : TermId}
    {isDiseq : Bool}
    (hJ : DagArrJustifiesEq d premTerms concl t1 t2 isDiseq)
    (hPrems : ∀ t ∈ premTerms, holds t.toNat)
    (hNotConcl : ¬ holds concl.toNat) :
    (∃ ft, subLitJustifiesEqB d ft t1 t2 isDiseq = true ∧ holds ft) ∨
    (∃ ct, subLitJustifiesEqB d ct t1 t2 (!isDiseq) = true ∧ ¬ holds ct) := by
  rcases hJ with hCl | ⟨cnr, hcnr, har, hop, hHypOrRhs⟩
  · rcases hB.clauseJust hCl hPrems hNotConcl with ⟨ft, _, hm, hH⟩ | ⟨ct, _, hm, hNH⟩
    · exact Or.inl ⟨ft, hm, hH⟩
    · exact Or.inr ⟨ct, hm, hNH⟩
  · have himp := (pureDag_holds_binBool hB.ctx (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
      hcnr har hop).2.2.2.2.2.2
    have hHyp : holds cnr.a0.toNat :=
      Classical.byContradiction fun hnh => hNotConcl (himp.mpr fun hh => absurd hh hnh)
    have hNotRhs : ¬ holds cnr.a1.toNat := fun hr => hNotConcl (himp.mpr fun _ => hr)
    rcases hHypOrRhs with hmHyp | hOrRhs
    · exact Or.inl ⟨cnr.a0.toNat, hmHyp, hHyp⟩
    · rcases hB.clauseJust (premTerms := []) (concl := cnr.a1) (Or.inr hOrRhs)
        (fun _ h => nomatch h) hNotRhs with ⟨_, _, _, _⟩ | ⟨ct, _, hm, hNH⟩
      · exact Or.inl ⟨_, ‹_›, ‹_›⟩
      · exact Or.inr ⟨ct, hm, hNH⟩

private theorem pureDag_arrJustifies_eq {d : DagView} {tm : TheoryModel}
    {ev : Nat → DynVal tm.R tm.U tm.D} {holds : Nat → Prop}
    (hB : SubEvalBundle d tm ev holds) {premTerms : List TermId} {concl t1 t2 : TermId}
    (hJ : DagArrJustifiesEq d premTerms concl t1 t2 false)
    (hPrems : ∀ t ∈ premTerms, holds t.toNat)
    (hNotConcl : ¬ holds concl.toNat) :
    ev t1.toNat = ev t2.toNat := by
  rcases arrJustifiesEq_lit_witness hB hJ hPrems hNotConcl with ⟨ft, hm, hH⟩ | ⟨ct, hm, hNH⟩
  · exact (pureDag_subLitJustifiesEq_holds hB.ctx hm).mp hH
  · exact Classical.not_not.mp fun hne =>
      hNH ((pureDag_subLitJustifiesEq_holds hB.ctx hm).mpr hne)

private theorem pureDag_arrJustifies_ne {d : DagView} {tm : TheoryModel}
    {ev : Nat → DynVal tm.R tm.U tm.D} {holds : Nat → Prop}
    (hB : SubEvalBundle d tm ev holds) {premTerms : List TermId} {concl t1 t2 : TermId}
    (hJ : DagArrJustifiesEq d premTerms concl t1 t2 true)
    (hPrems : ∀ t ∈ premTerms, holds t.toNat)
    (hNotConcl : ¬ holds concl.toNat) :
    ev t1.toNat ≠ ev t2.toNat := by
  rcases arrJustifiesEq_lit_witness hB hJ hPrems hNotConcl with ⟨ft, hm, hH⟩ | ⟨ct, hm, hNH⟩
  · exact (pureDag_subLitJustifiesEq_holds hB.ctx hm).mp hH
  · exact fun heq => hNH ((pureDag_subLitJustifiesEq_holds hB.ctx hm).mpr heq)

private theorem pureDag_arrEqOrJust {d : DagView} {tm : TheoryModel}
    {ev : Nat → DynVal tm.R tm.U tm.D} {holds : Nat → Prop}
    (hB : SubEvalBundle d tm ev holds) {premTerms : List TermId} {concl t1 t2 : TermId}
    (hJ : DagArrEqOrJust d premTerms concl t1 t2)
    (hPrems : ∀ t ∈ premTerms, holds t.toNat)
    (hNotConcl : ¬ holds concl.toNat) :
    ev t1.toNat = ev t2.toNat := by
  rcases hJ with rfl | hJust
  · rfl
  · exact pureDag_arrJustifies_eq hB hJust hPrems hNotConcl

private theorem nodeSortExt_eq_of_sortId_eq {d : DagView} {t1 t2 : Nat} {n1 n2 : NodeRec}
    (hn1 : d.nodeRec? t1 = some n1) (hn2 : d.nodeRec? t2 = some n2)
    (hsid : n1.sortId = n2.sortId) :
    d.nodeSortExt t1 = d.nodeSortExt t2 := by
  unfold DagView.nodeSortExt
  rw [hn1, hn2]; dsimp only; rw [hsid]

private theorem pureDag_eval_select {d : DagView} {tm : TheoryModel}
    {ev : Nat → DynVal tm.R tm.U tm.D} {holds : Nat → Prop}
    (hctx : PureDagEvalCtx d tm ev holds) {selTid arrTid idxTid : TermId}
    (hsel : DagIsSelectNode d selTid arrTid idxTid) :
    ∃ (σi σe : SmtSort)
      (va : Value tm.R tm.U tm.D σi → Value tm.R tm.U tm.D σe)
      (vi : Value tm.R tm.U tm.D σi),
      d.nodeSortExt arrTid.toNat = .array σi σe ∧
      d.nodeSortExt idxTid.toNat = σi ∧
      d.nodeSortExt selTid.toNat = σe ∧
      ev arrTid.toNat = ⟨.array σi σe, va⟩ ∧
      ev idxTid.toNat = ⟨σi, vi⟩ ∧
      ev selTid.toNat = ⟨σe, Arrays.select va vi⟩ := by
  rcases hsel with ⟨nr, hi, hr, har, hop, rfl, rfl⟩
  have hopS : NodeOp.ofUInt16? nr.op = some .arraySelect := by rw [hop]; rfl
  rcases pureDag_in2_spec hctx hi hr har hopS (by decide) with ⟨hc0, hc1, pref, _, hprefS, hty⟩
  have hc0P : nr.a0.toNat < pref.size := by omega
  have hc1P : nr.a1.toNat < pref.size := by omega
  unfold checkOpTypingB at hty
  simp only [List.map_cons, List.map_nil, hc0P, hc1P, ↓reduceDIte] at hty
  cases hs0 : pref[nr.a0.toNat].sort with
  | array σi σe =>
    rw [hs0] at hty
    simp only [Bool.and_eq_true, beq_iff_eq] at hty
    have hsArr : d.nodeSortExt nr.a0.toNat = .array σi σe := (hprefS _ hc0P).symm.trans hs0
    have hsIdx : d.nodeSortExt nr.a1.toNat = σi := (hprefS _ hc1P).symm.trans hty.1
    have hsSel : d.nodeSortExt selTid.toNat = σe := hty.2
    rcases dynVal_exists_of_sortEq hctx (Nat.lt_trans hc0 hi) hsArr with ⟨va, hevArr⟩
    rcases dynVal_exists_of_sortEq hctx (Nat.lt_trans hc1 hi) hsIdx with ⟨vi, hevIdx⟩
    have hevSel := hctx.in2Eq selTid.toNat hi nr .arraySelect ⟨σe, Arrays.select va vi⟩
      hr har hopS (by decide) rfl hc0 hc1
      (by rw [hevArr, hevIdx]; dsimp only [evalTheoryOp?]; simp [castDynVal?_self])
    exact ⟨σi, σe, va, vi, hsArr, hsIdx, hsSel, hevArr, hevIdx, hevSel⟩
  | _ => rw [hs0] at hty; cases hty

private theorem pureDag_eval_store {d : DagView} {tm : TheoryModel}
    {ev : Nat → DynVal tm.R tm.U tm.D} {holds : Nat → Prop}
    (hctx : PureDagEvalCtx d tm ev holds) {storeTid baseTid idxTid valTid : TermId}
    (hst : DagIsStoreNode d storeTid baseTid idxTid valTid) :
    ∃ (σi σe : SmtSort)
      (va : Value tm.R tm.U tm.D σi → Value tm.R tm.U tm.D σe)
      (vi : Value tm.R tm.U tm.D σi)
      (vv : Value tm.R tm.U tm.D σe),
      d.nodeSortExt storeTid.toNat = .array σi σe ∧
      d.nodeSortExt baseTid.toNat = .array σi σe ∧
      d.nodeSortExt idxTid.toNat = σi ∧
      d.nodeSortExt valTid.toNat = σe ∧
      ev baseTid.toNat = ⟨.array σi σe, va⟩ ∧
      ev idxTid.toNat = ⟨σi, vi⟩ ∧
      ev valTid.toNat = ⟨σe, vv⟩ ∧
      ev storeTid.toNat = ⟨.array σi σe, Arrays.store va vi vv⟩ := by
  rcases hst with ⟨nr, hi, hr, har, hop, ha3, hp0, hp1, hp2⟩
  have hopS : NodeOp.ofUInt16? nr.op = some .arrayStore := by rw [hop]; rfl
  rcases pureDag_pooled_spec hctx hi hr har hopS (by decide) rfl with
    ⟨_, pref, cs, _, hprefS, hex, hty⟩
  rcases extractBoundedPoolChildren?_of_extractPoolChildren?
    (d.poolForNode storeTid.toNat) storeTid.toNat nr.a0.toNat nr.a1.toNat cs hex with
    ⟨bcs, hbcs, hbMap⟩
  rcases extractPoolChildren?_map_range (d.poolForNode storeTid.toNat) storeTid.toNat
    nr.a1.toNat nr.a0.toNat hex with ⟨_, hmemBnd, _, hcsRange⟩
  have hcsEq : cs = [baseTid.toNat, idxTid.toNat, valTid.toNat] := by
    rw [hcsRange, ha3]
    change [match (d.poolForNode storeTid.toNat)[nr.a0.toNat + 0]? with
              | some ck => ck.toNat | none => 0,
            match (d.poolForNode storeTid.toNat)[nr.a0.toNat + 1]? with
              | some ck => ck.toNat | none => 0,
            match (d.poolForNode storeTid.toNat)[nr.a0.toNat + 2]? with
              | some ck => ck.toNat | none => 0] = _
    rw [Nat.add_zero, hp0, hp1, hp2]
  have hbLt : baseTid.toNat < storeTid.toNat := hmemBnd baseTid.toNat (by simp [hcsEq])
  have hiLt : idxTid.toNat < storeTid.toNat := hmemBnd idxTid.toNat (by simp [hcsEq])
  have hvLt : valTid.toNat < storeTid.toNat := hmemBnd valTid.toNat (by simp [hcsEq])
  have hbP : baseTid.toNat < pref.size := by omega
  have hiP : idxTid.toNat < pref.size := by omega
  have hvP : valTid.toNat < pref.size := by omega
  rw [hcsEq] at hty
  unfold checkOpTypingB at hty
  simp only [List.map_cons, List.map_nil, hbP, hiP, hvP, ↓reduceDIte] at hty
  cases hs0 : pref[baseTid.toNat].sort with
  | array σi σe =>
    rw [hs0] at hty
    simp only [Bool.and_eq_true, beq_iff_eq] at hty
    have hsBase : d.nodeSortExt baseTid.toNat = .array σi σe := (hprefS _ hbP).symm.trans hs0
    have hsIdx : d.nodeSortExt idxTid.toNat = σi := (hprefS _ hiP).symm.trans hty.1.1
    have hsVal : d.nodeSortExt valTid.toNat = σe := (hprefS _ hvP).symm.trans hty.1.2
    have hsSt : d.nodeSortExt storeTid.toNat = .array σi σe := hty.2
    rcases dynVal_exists_of_sortEq hctx (Nat.lt_trans hbLt hi) hsBase with ⟨va, hevBase⟩
    rcases dynVal_exists_of_sortEq hctx (Nat.lt_trans hiLt hi) hsIdx with ⟨vi, hevIdx⟩
    rcases dynVal_exists_of_sortEq hctx (Nat.lt_trans hvLt hi) hsVal with ⟨vv, hevVal⟩
    have hvals : (bcs.map fun x => ev x.1) = [⟨.array σi σe, va⟩, ⟨σi, vi⟩, ⟨σe, vv⟩] := by
      have h1 : (bcs.map fun x => ev x.1) = cs.map ev := by rw [← hbMap, List.map_map]; rfl
      rw [h1, hcsEq, List.map_cons, List.map_cons, List.map_cons, List.map_nil,
        hevBase, hevIdx, hevVal]
    have hevSt := hctx.poolEq storeTid.toNat hi nr .arrayStore bcs
      ⟨.array σi σe, Arrays.store va vi vv⟩ hr har hopS (by decide) rfl rfl hbcs
      (by rw [hvals]; dsimp only [evalTheoryOp?]; simp [castDynVal?_self])
    exact ⟨σi, σe, va, vi, vv, hsSt, hsBase, hsIdx, hsVal, hevBase, hevIdx, hevVal, hevSt⟩
  | _ => rw [hs0] at hty; cases hty

private theorem pureDag_eval_constArray {d : DagView} {tm : TheoryModel}
    {ev : Nat → DynVal tm.R tm.U tm.D} {holds : Nat → Prop}
    (hctx : PureDagEvalCtx d tm ev holds) {constTid valTid : TermId}
    (hcst : DagIsConstArrayNode d constTid valTid) :
    ∃ (σi σe : SmtSort) (vv : Value tm.R tm.U tm.D σe),
      d.nodeSortExt constTid.toNat = .array σi σe ∧
      d.nodeSortExt valTid.toNat = σe ∧
      ev valTid.toNat = ⟨σe, vv⟩ ∧
      ev constTid.toNat =
        ⟨.array σi σe, Arrays.constArray (α := Value tm.R tm.U tm.D σi) vv⟩ := by
  rcases hcst with ⟨nr, hi, hr, har, hop, rfl⟩
  have hopS : NodeOp.ofUInt16? nr.op = some .arrayConst := by rw [hop]; rfl
  rcases pureDag_in1_spec hctx hi hr har hopS with ⟨hc0, pref, _, hprefS, hty⟩
  have hc0P : nr.a0.toNat < pref.size := by omega
  unfold checkOpTypingB at hty
  simp only [List.map_cons, List.map_nil, hc0P, ↓reduceDIte] at hty
  cases hsC : d.nodeSortExt constTid.toNat with
  | array σi σe =>
    rw [hsC] at hty
    simp only [beq_iff_eq] at hty
    have hsVal : d.nodeSortExt nr.a0.toNat = σe := (hprefS _ hc0P).symm.trans hty
    rcases dynVal_exists_of_sortEq hctx (Nat.lt_trans hc0 hi) hsVal with ⟨vv, hevVal⟩
    have hevCst := hctx.in1Eq constTid.toNat hi nr .arrayConst
      ⟨.array σi σe, Arrays.constArray (α := Value tm.R tm.U tm.D σi) vv⟩
      hr har hopS rfl hc0
      (by rw [hevVal, hsC]; dsimp only [evalTheoryOp?]; simp [castDynVal?_self])
    exact ⟨σi, σe, vv, rfl, hsVal, hevVal, hevCst⟩
  | _ => rw [hsC] at hty; cases hty

private theorem pureDag_eval_deqDiff {d : DagView} {tm : TheoryModel}
    {ev : Nat → DynVal tm.R tm.U tm.D} {holds : Nat → Prop}
    (hctx : PureDagEvalCtx d tm ev holds) {diffTid aTid bTid : TermId}
    (hdiff : DagIsDeqDiffNode d diffTid aTid bTid) :
    ∃ (σi σe : SmtSort) (hα : Nonempty (Value tm.R tm.U tm.D σi))
      (va vb : Value tm.R tm.U tm.D σi → Value tm.R tm.U tm.D σe),
      ev aTid.toNat = ⟨.array σi σe, va⟩ ∧
      ev bTid.toNat = ⟨.array σi σe, vb⟩ ∧
      ev diffTid.toNat = ⟨σi, Arrays.deqDiff hα va vb⟩ := by
  rcases hdiff with ⟨nr, hi, hr, har, hop, rfl, rfl⟩
  have hopS : NodeOp.ofUInt16? nr.op = some .arrayDeqDiff := by rw [hop]; rfl
  rcases pureDag_in2_spec hctx hi hr har hopS (by decide) with ⟨hc0, hc1, pref, _, hprefS, hty⟩
  have hc0P : nr.a0.toNat < pref.size := by omega
  have hc1P : nr.a1.toNat < pref.size := by omega
  unfold checkOpTypingB at hty
  simp only [List.map_cons, List.map_nil, hc0P, hc1P, ↓reduceDIte] at hty
  cases hs0 : pref[nr.a0.toNat].sort with
  | array σi σe =>
    cases hs1 : pref[nr.a1.toNat].sort with
    | array σi2 σe2 =>
      rw [hs0, hs1] at hty
      simp only [Bool.and_eq_true, beq_iff_eq] at hty
      rcases hty with ⟨⟨rfl, rfl⟩, _⟩
      have hsA : d.nodeSortExt nr.a0.toNat = .array σi σe := (hprefS _ hc0P).symm.trans hs0
      have hsB : d.nodeSortExt nr.a1.toNat = .array σi σe := (hprefS _ hc1P).symm.trans hs1
      rcases dynVal_exists_of_sortEq hctx (Nat.lt_trans hc0 hi) hsA with ⟨va, hevA⟩
      rcases dynVal_exists_of_sortEq hctx (Nat.lt_trans hc1 hi) hsB with ⟨vb, hevB⟩
      let m0 : Model Sig.empty :=
        { R := tm.R, realField := tm.realField, U := tm.U, uNonempty := tm.uNonempty,
          D := tm.D, dNonempty := tm.dNonempty, sym := fun i => Fin.elim0 i,
          divZ := tm.divZ, modZ := tm.modZ, divR := tm.divR }
      have hevDiff := hctx.in2Eq diffTid.toNat hi nr .arrayDeqDiff
        ⟨σi, Arrays.deqDiff (m0.valNonempty σi) va vb⟩ hr har hopS (by decide) rfl hc0 hc1
        (by rw [hevA, hevB]; dsimp only [evalTheoryOp?]; simp [castDynVal?_self])
      exact ⟨σi, σe, m0.valNonempty σi, va, vb, hevA, hevB, hevDiff⟩
    | _ => rw [hs0, hs1] at hty; cases hty
  | _ => rw [hs0] at hty; cases hty

/-! ## 2. Per-Rule Contradiction Bridges & Unified `RawArrayStepOk` Soundness (`<= std3`) -/

private theorem subBundle_arrRow1Dir_contra {d : DagView} {tm : TheoryModel}
    {ev : Nat → DynVal tm.R tm.U tm.D} {holds : Nat → Prop}
    (hB : SubEvalBundle d tm ev holds) {premTerms : List TermId} {concl t1 t2 : TermId}
    (hOk : DagArrRow1DirOk d premTerms concl t1 t2)
    (hPrems : ∀ t ∈ premTerms, holds t.toNat)
    (hNotConcl : ¬ holds concl.toNat) : False := by
  rcases hOk with ⟨_, _, hNeJ, hCases⟩
  have hne : ev t1.toNat ≠ ev t2.toNat := pureDag_arrJustifies_ne hB hNeJ hPrems hNotConcl
  rcases hCases with
    ⟨arr1, idx1, base, stIdx, hsel, hst, hijJ⟩ |
    ⟨arr1, idx1, hsel, hcst⟩ |
    ⟨arr1, idx1, arr2, idx2, an1, an2, hsel1, hsel2, han1, han2, hsid, haJ, hiJ⟩ |
    ⟨cv1, cv2, n1, n2, hc1, hc2, hn1, hn2, hsid, hvJ⟩ |
    ⟨b1, i1, v1, b2, i2, v2, n1, n2, hs1, hs2, hn1, hn2, hsid, hbJ, hiJ, hvJ⟩
  · obtain ⟨σi, σe, vArr, vIdx, _, _, _, hevArr, hevIdx, hevSel⟩ := pureDag_eval_select hB.ctx hsel
    obtain ⟨σi', σe', va, vi, vv, _, _, _, _, _, hevStIdx, hevVal, hevSt⟩ :=
      pureDag_eval_store hB.ctx hst
    rw [hevSt] at hevArr
    rcases SmtSort.array.inj (Sigma.mk.inj hevArr).1 with ⟨rfl, rfl⟩
    have hArrEq : vArr = Arrays.store va vi vv := sigma_val_eq_loc hevArr.symm
    have hij := pureDag_arrEqOrJust hB hijJ hPrems hNotConcl
    rw [hevStIdx, hevIdx] at hij
    have hIdxEq : vi = vIdx := sigma_val_eq_loc hij
    exact hne (by rw [hevSel, hevVal, hArrEq, ← hIdxEq, arraysReadOverWrite1_sound va vi vi vv rfl])
  · obtain ⟨σi, σe, vArr, vIdx, _, _, _, hevArr, _, hevSel⟩ := pureDag_eval_select hB.ctx hsel
    obtain ⟨σi', σe', vv, _, _, hevVal, hevCst⟩ := pureDag_eval_constArray hB.ctx hcst
    rw [hevCst] at hevArr
    rcases SmtSort.array.inj (Sigma.mk.inj hevArr).1 with ⟨rfl, rfl⟩
    have hArrEq : vArr = Arrays.constArray vv := sigma_val_eq_loc hevArr.symm
    exact hne (by rw [hevSel, hevVal, hArrEq, arraysConstRead_sound vv vIdx])
  · obtain ⟨σi1, σe1, va1, vi1, hsA1, _, _, hevA1, hevI1, hevS1⟩ :=
      pureDag_eval_select hB.ctx hsel1
    obtain ⟨σi2, σe2, va2, vi2, hsA2, _, _, hevA2, hevI2, hevS2⟩ :=
      pureDag_eval_select hB.ctx hsel2
    have hsAEq := (hsA1.symm.trans (nodeSortExt_eq_of_sortId_eq han1 han2 hsid)).trans hsA2
    rcases SmtSort.array.inj hsAEq with ⟨rfl, rfl⟩
    have haEq := pureDag_arrEqOrJust hB haJ hPrems hNotConcl
    have hiEq := pureDag_arrEqOrJust hB hiJ hPrems hNotConcl
    rw [hevA1, hevA2] at haEq
    rw [hevI1, hevI2] at hiEq
    exact hne (by rw [hevS1, hevS2,
      arraysSelectCong_sound va1 va2 vi1 vi2 (sigma_val_eq_loc haEq) (sigma_val_eq_loc hiEq)])
  · obtain ⟨σi1, σe1, vv1, hsC1, _, hevV1, hevC1⟩ := pureDag_eval_constArray hB.ctx hc1
    obtain ⟨σi2, σe2, vv2, hsC2, _, hevV2, hevC2⟩ := pureDag_eval_constArray hB.ctx hc2
    have hsCEq := (hsC1.symm.trans (nodeSortExt_eq_of_sortId_eq hn1 hn2 hsid)).trans hsC2
    rcases SmtSort.array.inj hsCEq with ⟨rfl, rfl⟩
    have hvEq := pureDag_arrEqOrJust hB hvJ hPrems hNotConcl
    rw [hevV1, hevV2] at hvEq
    exact hne (by rw [hevC1, hevC2, arraysConstCong_sound vv1 vv2 (sigma_val_eq_loc hvEq)])
  · obtain ⟨σi1, σe1, va1, vi1, vv1, hsS1, _, _, _, hevB1, hevI1, hevV1, hevS1⟩ :=
      pureDag_eval_store hB.ctx hs1
    obtain ⟨σi2, σe2, va2, vi2, vv2, hsS2, _, _, _, hevB2, hevI2, hevV2, hevS2⟩ :=
      pureDag_eval_store hB.ctx hs2
    have hsSEq := (hsS1.symm.trans (nodeSortExt_eq_of_sortId_eq hn1 hn2 hsid)).trans hsS2
    rcases SmtSort.array.inj hsSEq with ⟨rfl, rfl⟩
    have hbEq := pureDag_arrEqOrJust hB hbJ hPrems hNotConcl
    have hiEq := pureDag_arrEqOrJust hB hiJ hPrems hNotConcl
    have hvEq := pureDag_arrEqOrJust hB hvJ hPrems hNotConcl
    rw [hevB1, hevB2] at hbEq
    rw [hevI1, hevI2] at hiEq
    rw [hevV1, hevV2] at hvEq
    exact hne (by rw [hevS1, hevS2,
      arraysStoreCong_sound va1 va2 vi1 vi2 vv1 vv2
        (sigma_val_eq_loc hbEq) (sigma_val_eq_loc hiEq) (sigma_val_eq_loc hvEq)])

private theorem subBundle_arrRow2_contra {d : DagView} {tm : TheoryModel}
    {ev : Nat → DynVal tm.R tm.U tm.D} {holds : Nat → Prop}
    (hB : SubEvalBundle d tm ev holds) {premTerms : List TermId} {concl selW selR : TermId}
    (hOk : DagArrRow2Ok d premTerms concl selW selR)
    (hPrems : ∀ t ∈ premTerms, holds t.toNat)
    (hNotConcl : ¬ holds concl.toNat) : False := by
  rcases hOk with ⟨storeTid, baseTid, iTid, jTid, valTid, hselW, hst, hselR, hijJ, hselJ⟩
  obtain ⟨σiW, σeW, vSt, vjW, _, _, _, hevStW, hevJW, hevSelW⟩ := pureDag_eval_select hB.ctx hselW
  obtain ⟨σiS, σeS, va, vi, vv, _, _, _, _, hevBase, hevI, _, hevSt⟩ :=
    pureDag_eval_store hB.ctx hst
  obtain ⟨σiR, σeR, vaR, vjR, _, _, _, hevBaseR, hevJR, hevSelR⟩ :=
    pureDag_eval_select hB.ctx hselR
  rw [hevSt] at hevStW
  rcases SmtSort.array.inj (Sigma.mk.inj hevStW).1 with ⟨rfl, rfl⟩
  have hvSt : vSt = Arrays.store va vi vv := sigma_val_eq_loc hevStW.symm
  rw [hevBase] at hevBaseR
  rcases SmtSort.array.inj (Sigma.mk.inj hevBaseR).1 with ⟨rfl, rfl⟩
  have hvaR : vaR = va := sigma_val_eq_loc hevBaseR.symm
  rw [hevJW] at hevJR
  have hvjR : vjR = vjW := sigma_val_eq_loc hevJR.symm
  have hijNe := pureDag_arrJustifies_ne hB hijJ hPrems hNotConcl
  have hselNe := pureDag_arrJustifies_ne hB hselJ hPrems hNotConcl
  have hij : vi ≠ vjW := fun hEq => hijNe (by rw [hevI, hevJW, hEq])
  exact hselNe (by rw [hevSelW, hevSelR, hvSt, hvaR, hvjR,
    arraysReadOverWrite_sound va vi vjW vv .premiseUnit hij])

private theorem subBundle_arrExt_contra {d : DagView} {tm : TheoryModel}
    {ev : Nat → DynVal tm.R tm.U tm.D} {holds : Nat → Prop}
    (hB : SubEvalBundle d tm ev holds) {premTerms : List TermId} {concl saTid sbTid : TermId}
    (hOk : DagArrExtOk d premTerms concl saTid sbTid)
    (hPrems : ∀ t ∈ premTerms, holds t.toNat)
    (hNotConcl : ¬ holds concl.toNat) : False := by
  rcases hOk with ⟨aTid, bTid, kTid, hsa, hsb, hdiff, habJ, hsabJ⟩
  obtain ⟨σiA, σeA, va, vkA, _, _, _, hevA, hevKA, hevSA⟩ := pureDag_eval_select hB.ctx hsa
  obtain ⟨σiB, σeB, vb, vkB, _, _, _, hevB, hevKB, hevSB⟩ := pureDag_eval_select hB.ctx hsb
  obtain ⟨σiD, σeD, hα, vaD, vbD, hevAD, hevBD, hevKD⟩ := pureDag_eval_deqDiff hB.ctx hdiff
  rw [hevAD] at hevA
  rcases SmtSort.array.inj (Sigma.mk.inj hevA).1 with ⟨rfl, rfl⟩
  have hva : va = vaD := sigma_val_eq_loc hevA.symm
  rw [hevBD] at hevB
  rcases SmtSort.array.inj (Sigma.mk.inj hevB).1 with ⟨rfl, rfl⟩
  have hvb : vb = vbD := sigma_val_eq_loc hevB.symm
  rw [hevKD] at hevKA hevKB
  have hvkA : vkA = Arrays.deqDiff hα vaD vbD := sigma_val_eq_loc hevKA.symm
  have hvkB : vkB = Arrays.deqDiff hα vaD vbD := sigma_val_eq_loc hevKB.symm
  have habNe := pureDag_arrJustifies_ne hB habJ hPrems hNotConcl
  have hsabEq := pureDag_arrJustifies_eq hB hsabJ hPrems hNotConcl
  have hab : vaD ≠ vbD := fun hEq => habNe (by rw [hevAD, hevBD, hEq])
  rw [hevSA, hevSB, hva, hvb, hvkA, hvkB] at hsabEq
  exact arraysExt_sound hα vaD vbD .premiseUnit hab (sigma_val_eq_loc hsabEq)

/-- **Evaluator-Agnostic Soundness of `RawArrayStepOk` (`0x00B0..0x00B3`) over `SubEvalBundle`
(`<= std3`).** -/
public theorem subBundle_rawArray_sound {d : DagView} {tm : TheoryModel}
    {ev : Nat → DynVal tm.R tm.U tm.D} {holds : Nat → Prop}
    (hB : SubEvalBundle d tm ev holds) {step : StepRec} {premTerms : List TermId}
    (hOk : RawArrayStepOk d.prob d.cert step premTerms)
    (hPrems : ∀ t ∈ premTerms, holds t.toNat) :
    holds step.header.concl.toNat := by
  apply Classical.byContradiction
  intro hNotConcl
  rcases hOk with ⟨_, _, ⟨_, t1, t2, hRow1⟩ | ⟨_, selW, selR, hRow2⟩ | ⟨_, sa, sb, hExt⟩⟩
  · exact subBundle_arrRow1Dir_contra hB hRow1 hPrems hNotConcl
  · exact subBundle_arrRow2_contra hB hRow2 hPrems hNotConcl
  · exact subBundle_arrExt_contra hB hExt hPrems hNotConcl

/-- **`.qfBasic` Soundness of `RawArrayStepOk` (`0x00B0..0x00B3`) (`<= std3`).** -/
public theorem rawArrayStepOk_sound :
    StepRuleSoundUnder anyModelPred RawArrayStepOk := by
  intro p c step premTerms ⟨allSorts, allSyms, allNodes, hdag⟩ hR M _ hprems
  exact subBundle_rawArray_sound (subEvalBundle_qfBasic hdag ((DagView.mk p c).liftModel M))
    hR hprems

/-- **`.fullDtQuant` Soundness of `RawArrayStepOk` (`0x00B0..0x00B3`) (`<= std3`).** -/
public theorem rawArrayStepOk_soundDt :
    StepRuleSoundDt RawArrayStepOk := by
  intro p c allSorts allSyms allNodes step premTerms
  dsimp only
  intro _ _ hvt hsb _ _ _ hR M₀ _ hprems
  exact subBundle_rawArray_sound
    (subEvalBundle_fullDtQuant hvt hsb ((DagView.mk p c).liftModelExt M₀))
    hR fun t ht => (hprems t ht).2

#assert_std3 subBundle_rawArray_sound
#assert_std3 rawArrayStepOk_sound
#assert_std3 rawArrayStepOk_soundDt

end LeanQbe.T.Examples.Cpc.CheckCore.Proofs
