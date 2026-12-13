/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cpc.Wire.FormatLemmas
public import LeanQbe.T.Examples.Cpc.Rules.Cnf
public import LeanQbe.T.Examples.Cpc.CheckCore.Spec.Rules
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.DagBridges
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
import Init.Omega

/-!
# Evaluator-Agnostic Tseitin CNF & QF/No-DT Bridges (`RulesCnfBridges`)

Pure `<= std3` semantic soundness bridges over `PureDagEvalCtx` (`d : DagView`, `PROB ‖ CERT.NODEX`)
for all 21 Tseitin CNF rules (`0x0040..0x0054`), yielding both `rawTseitinStepOk_sound` (`.qfBasic`)
and `rawTseitinStepOk_soundDt` (`.fullDtQuant`), plus `not_rawDtQuantStepOk_of_qf_noDt`.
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
open LeanQbe.T.Examples.Cpc.CheckCore.Spec.Rules
open LeanQbe.T.Examples.Cpc.CheckCore.Spec.SubDispatch

/-! ## 1. `DagView` Bounds & Evaluator-Agnostic Boolean Inversion (`PureDagEvalCtx`) -/

public theorem nodeRec?_some_lt {d : DagView} {i : Nat} {nr : NodeRec}
    (h : d.nodeRec? i = some nr) : i < d.nNodes := by
  unfold DagView.nodeRec? at h
  by_cases hp : i < d.prob.nodes.size
  · unfold DagView.nNodes; omega
  · simp only [hp, ↓reduceDIte] at h
    by_cases hc : i - d.prob.nodes.size < d.cert.nodesX.size
    · unfold DagView.nNodes; omega
    · simp [hc] at h

private theorem toUInt16_of_stepOpOfUInt16? {u : UInt16} {op : StepOp}
    (h : StepOp.ofUInt16? u = some op) : op.toUInt16 = u :=
  StepOp.toUInt16_of_ofUInt16? h

private theorem castDynList?_one_loc {R : Type} {U D : Nat → Type} (σ : SmtSort)
    (x : Value R U D σ) : castDynList? σ [(⟨σ, x⟩ : DynVal R U D)] = some [x] := by
  simp [castDynList?, castDynVal?_self]

private theorem castDynList?_two_loc {R : Type} {U D : Nat → Type} (σ : SmtSort)
    (x y : Value R U D σ) : castDynList? σ [(⟨σ, x⟩ : DynVal R U D), ⟨σ, y⟩] = some [x, y] := by
  simp [castDynList?, castDynVal?_self]

private theorem foldLeft1_two_loc {α : Type} (op : α → α → α) (u x y : α) :
    foldLeft1 op u [x, y] = op x y := by
  unfold foldLeft1; unfold foldLeft1; rfl

private theorem foldLeft1_smtAnd_iff :
    ∀ (a : Prop) (ps : List Prop),
      foldLeft1 Core.smtAnd True (a :: ps) ↔ (a ∧ ∀ p ∈ ps, p)
  | a, [] => by unfold foldLeft1; simp
  | a, b :: rest => by
    rw [foldLeft1, foldLeft1_smtAnd_iff (Core.smtAnd a b) rest]
    dsimp only [Core.smtAnd]
    constructor
    · rintro ⟨⟨ha, hb⟩, hrest⟩
      refine ⟨ha, fun p hp => ?_⟩
      rcases List.mem_cons.mp hp with rfl | htl
      · exact hb
      · exact hrest p htl
    · rintro ⟨ha, hall⟩
      exact ⟨⟨ha, hall b List.mem_cons_self⟩,
        fun p hp => hall p (List.mem_cons_of_mem _ hp)⟩

private theorem foldLeft1_smtOr_iff :
    ∀ (a : Prop) (ps : List Prop),
      foldLeft1 Core.smtOr False (a :: ps) ↔ (a ∨ ∃ p ∈ ps, p)
  | a, [] => by unfold foldLeft1; simp
  | a, b :: rest => by
    rw [foldLeft1, foldLeft1_smtOr_iff (Core.smtOr a b) rest]
    dsimp only [Core.smtOr]
    constructor
    · rintro ((ha | hb) | ⟨p, hp, h⟩)
      · exact Or.inl ha
      · exact Or.inr ⟨b, List.mem_cons_self, hb⟩
      · exact Or.inr ⟨p, List.mem_cons_of_mem _ hp, h⟩
    · rintro (ha | ⟨p, hp, h⟩)
      · exact Or.inl (Or.inl ha)
      · rcases List.mem_cons.mp hp with rfl | htl
        · exact Or.inl (Or.inr h)
        · exact Or.inr ⟨p, htl, h⟩

section PureBool
variable {d : DagView} {tm : TheoryModel} {ev : Nat → DynVal tm.R tm.U tm.D} {holds : Nat → Prop}

public theorem pureDag_holds_not (hctx : PureDagEvalCtx d tm ev holds) {i : Nat} {nr : NodeRec}
    (hr : d.nodeRec? i = some nr) (har : nr.ar = .inline1) (hop : nr.op = NodeOp.not.toUInt16) :
    i < d.nNodes ∧ nr.a0.toNat < d.nNodes ∧ d.nodeSortExt i = .bool ∧
      d.nodeSortExt nr.a0.toNat = .bool ∧ (holds i ↔ ¬ holds nr.a0.toNat) := by
  have hi := nodeRec?_some_lt hr
  have hopS : NodeOp.ofUInt16? nr.op = some .not := by rw [hop]; rfl
  rcases pureDag_in1_spec hctx hi hr har hopS with ⟨hc0, pref, _, hprefS, hty⟩
  have hc0P : nr.a0.toNat < pref.size := by omega
  dsimp only [checkOpTypingB] at hty
  simp only [List.map_cons, List.map_nil, hc0P, ↓reduceDIte,
    Bool.and_eq_true, beq_iff_eq, List.cons.injEq, and_true] at hty
  have hs0 : d.nodeSortExt nr.a0.toNat = .bool := (hprefS _ hc0P).symm.trans hty.1
  have ha0Lt : nr.a0.toNat < d.nNodes := Nat.lt_trans hc0 hi
  have hev := hctx.in1Eq i hi nr .not ⟨.bool, ¬ holds nr.a0.toNat⟩ hr har hopS rfl hc0
    (by rw [pureDag_ev_bool hctx ha0Lt hs0]
        dsimp only [evalTheoryOp?]
        simp [castDynList?_one_loc]; rfl)
  exact ⟨hi, ha0Lt, hty.2, hs0, (hctx.holdsEq i hi).trans (by rw [hev]; rfl)⟩

public theorem pureDag_unwrapNot_holds (hctx : PureDagEvalCtx d tm ev holds)
    {i : Nat} {a : UInt32} (hu : dagUnwrapNot? d i = some a) :
    i < d.nNodes ∧ a.toNat < d.nNodes ∧ d.nodeSortExt i = .bool ∧
      d.nodeSortExt a.toNat = .bool ∧ (holds i ↔ ¬ holds a.toNat) := by
  unfold dagUnwrapNot? at hu
  cases hr : d.nodeRec? i with
  | none => simp [hr] at hu
  | some nr =>
    simp only [hr] at hu
    by_cases hcond : (nr.ar == .inline1 && nr.op == NodeOp.not.toUInt16) = true
    · simp only [hcond, ↓reduceIte, Option.some.injEq] at hu
      simp only [Bool.and_eq_true, beq_iff_eq] at hcond
      subst hu
      exact pureDag_holds_not hctx hr ((arityCode_beq_iff _ _).mp hcond.1) hcond.2
    · simp [hcond] at hu

private theorem pureDag_matchNot_holds (hctx : PureDagEvalCtx d tm ev holds)
    {i : Nat} {a : UInt32} (hm : dagMatchNotB d i a = true) :
    holds i ↔ ¬ holds a.toNat := by
  unfold dagMatchNotB at hm
  cases hu : dagUnwrapNot? d i with
  | none => simp [hu] at hm
  | some inner =>
    rw [hu] at hm
    simp only [Bool.and_eq_true, beq_iff_eq] at hm
    rw [← hm.2]
    exact (pureDag_unwrapNot_holds hctx hu).2.2.2.2

public theorem pureDag_holds_binBool (hctx : PureDagEvalCtx d tm ev holds)
    {op : NodeOp} {f : Prop → Prop → Prop}
    (hdom : (op = .and ∧ f = Core.smtAnd) ∨ (op = .or ∧ f = Core.smtOr) ∨
      (op = .implies ∧ f = Core.smtImp) ∨ (op = .xor ∧ f = Core.smtXor))
    {i : Nat} {nr : NodeRec} (hr : d.nodeRec? i = some nr)
    (har : nr.ar = .inline2) (hop : nr.op = op.toUInt16) :
    i < d.nNodes ∧ nr.a0.toNat < d.nNodes ∧ nr.a1.toNat < d.nNodes ∧
      d.nodeSortExt i = .bool ∧ d.nodeSortExt nr.a0.toNat = .bool ∧
      d.nodeSortExt nr.a1.toNat = .bool ∧
      (holds i ↔ f (holds nr.a0.toNat) (holds nr.a1.toNat)) := by
  have hi := nodeRec?_some_lt hr
  have hopS : NodeOp.ofUInt16? nr.op = some op := by rw [hop]; exact NodeOp.ofUInt16?_toUInt16 op
  have hnT : op ≠ .dtTester := by
    rcases hdom with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide
  rcases pureDag_in2_spec hctx hi hr har hopS hnT with ⟨hc0, hc1, pref, _, hprefS, hty⟩
  have hc0P : nr.a0.toNat < pref.size := by omega
  have hc1P : nr.a1.toNat < pref.size := by omega
  have ha0Lt : nr.a0.toNat < d.nNodes := Nat.lt_trans hc0 hi
  have ha1Lt : nr.a1.toNat < d.nNodes := Nat.lt_trans hc1 hi
  rcases hdom with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · dsimp only [checkOpTypingB] at hty
    simp only [List.map_cons, List.map_nil, hc0P, hc1P, ↓reduceDIte,
      allEqSort, Bool.and_eq_true, beq_iff_eq, and_true] at hty
    have hs0 := (hprefS _ hc0P).symm.trans hty.1.2.1
    have hs1 := (hprefS _ hc1P).symm.trans hty.1.2.2
    have hev := hctx.in2Eq i hi nr .and ⟨.bool, Core.smtAnd (holds nr.a0.toNat)
      (holds nr.a1.toNat)⟩ hr har hopS hnT rfl hc0 hc1
      (by rw [pureDag_ev_bool hctx ha0Lt hs0, pureDag_ev_bool hctx ha1Lt hs1]
          dsimp only [evalTheoryOp?]
          simp [castDynList?_two_loc, foldLeft1_two_loc])
    exact ⟨hi, ha0Lt, ha1Lt, hty.2, hs0, hs1, (hctx.holdsEq i hi).trans (by rw [hev]; rfl)⟩
  · dsimp only [checkOpTypingB] at hty
    simp only [List.map_cons, List.map_nil, hc0P, hc1P, ↓reduceDIte,
      allEqSort, Bool.and_eq_true, beq_iff_eq, and_true] at hty
    have hs0 := (hprefS _ hc0P).symm.trans hty.1.2.1
    have hs1 := (hprefS _ hc1P).symm.trans hty.1.2.2
    have hev := hctx.in2Eq i hi nr .or ⟨.bool, Core.smtOr (holds nr.a0.toNat)
      (holds nr.a1.toNat)⟩ hr har hopS hnT rfl hc0 hc1
      (by rw [pureDag_ev_bool hctx ha0Lt hs0, pureDag_ev_bool hctx ha1Lt hs1]
          dsimp only [evalTheoryOp?]
          simp [castDynList?_two_loc, foldLeft1_two_loc])
    exact ⟨hi, ha0Lt, ha1Lt, hty.2, hs0, hs1, (hctx.holdsEq i hi).trans (by rw [hev]; rfl)⟩
  · dsimp only [checkOpTypingB] at hty
    simp only [List.map_cons, List.map_nil, hc0P, hc1P, ↓reduceDIte,
      Bool.and_eq_true, beq_iff_eq, List.cons.injEq, and_true] at hty
    have hs0 := (hprefS _ hc0P).symm.trans hty.1.1
    have hs1 := (hprefS _ hc1P).symm.trans hty.1.2
    have hev := hctx.in2Eq i hi nr .implies ⟨.bool, Core.smtImp (holds nr.a0.toNat)
      (holds nr.a1.toNat)⟩ hr har hopS hnT rfl hc0 hc1
      (by rw [pureDag_ev_bool hctx ha0Lt hs0, pureDag_ev_bool hctx ha1Lt hs1]
          dsimp only [evalTheoryOp?]
          simp [castDynList?_two_loc])
    exact ⟨hi, ha0Lt, ha1Lt, hty.2, hs0, hs1, (hctx.holdsEq i hi).trans (by rw [hev]; rfl)⟩
  · dsimp only [checkOpTypingB] at hty
    simp only [List.map_cons, List.map_nil, hc0P, hc1P, ↓reduceDIte,
      allEqSort, Bool.and_eq_true, beq_iff_eq, and_true] at hty
    have hs0 := (hprefS _ hc0P).symm.trans hty.1.2.1
    have hs1 := (hprefS _ hc1P).symm.trans hty.1.2.2
    have hev := hctx.in2Eq i hi nr .xor ⟨.bool, Core.smtXor (holds nr.a0.toNat)
      (holds nr.a1.toNat)⟩ hr har hopS hnT rfl hc0 hc1
      (by rw [pureDag_ev_bool hctx ha0Lt hs0, pureDag_ev_bool hctx ha1Lt hs1]
          dsimp only [evalTheoryOp?]
          simp [castDynList?_two_loc, foldLeft1_two_loc])
    exact ⟨hi, ha0Lt, ha1Lt, hty.2, hs0, hs1, (hctx.holdsEq i hi).trans (by rw [hev]; rfl)⟩

public theorem pureDag_binChildren_bool (hctx : PureDagEvalCtx d tm ev holds)
    {op : NodeOp} {f : Prop → Prop → Prop}
    (hdom : (op = .and ∧ f = Core.smtAnd) ∨ (op = .or ∧ f = Core.smtOr) ∨
      (op = .implies ∧ f = Core.smtImp) ∨ (op = .xor ∧ f = Core.smtXor))
    {i : Nat} {c0 c1 : UInt32} (hb : dagBinChildren? d i op.toUInt16 = some (c0, c1)) :
    i < d.nNodes ∧ c0.toNat < d.nNodes ∧ c1.toNat < d.nNodes ∧
      d.nodeSortExt i = .bool ∧ d.nodeSortExt c0.toNat = .bool ∧ d.nodeSortExt c1.toNat = .bool ∧
      (holds i ↔ f (holds c0.toNat) (holds c1.toNat)) := by
  have hi : i < d.nNodes := by
    unfold dagBinChildren? at hb
    cases hr : d.nodeRec? i with
    | none => simp [hr] at hb
    | some _ => exact nodeRec?_some_lt hr
  have hnT : op ≠ .dtTester := by
    rcases hdom with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide
  have hnU : op ≠ .dtUpdater := by
    rcases hdom with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide
  have hnb : isBinderNodeOp op = false := by
    rcases hdom with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> rfl
  have hsub : subBinChildren? d i op.toUInt16 = some (c0, c1) := hb
  rcases subBinChildren?_inv hctx hi hnT hnU hnb hsub with
    ⟨nr, _, hr, har, hopS, ha0, ha1, _, _, _, _, _⟩
  rw [← ha0, ← ha1]
  exact pureDag_holds_binBool hctx hdom hr har (toUInt16_of_nodeOpOfUInt16? hopS).symm

public theorem pureDag_holds_eq_bool (hctx : PureDagEvalCtx d tm ev holds)
    {i : Nat} {nr : NodeRec} (hr : d.nodeRec? i = some nr)
    (har : nr.ar = .inline2) (hop : nr.op = NodeOp.eq.toUInt16)
    (hs0 : d.nodeSortExt nr.a0.toNat = .bool) :
    holds i ↔ (holds nr.a0.toNat = holds nr.a1.toNat) := by
  have hi := nodeRec?_some_lt hr
  have hopS : NodeOp.ofUInt16? nr.op = some .eq := by rw [hop]; rfl
  rcases pureDag_in2_spec hctx hi hr har hopS (by decide) with ⟨hc0, hc1, pref, _, hprefS, hty⟩
  have hc0P : nr.a0.toNat < pref.size := by omega
  have hc1P : nr.a1.toNat < pref.size := by omega
  dsimp only [checkOpTypingB] at hty
  simp only [List.map_cons, List.map_nil, hc0P, hc1P, ↓reduceDIte,
    allEqSort, Bool.and_eq_true, beq_iff_eq] at hty
  have hs1 : d.nodeSortExt nr.a1.toNat = .bool :=
    (hprefS _ hc1P).symm.trans (hty.1.1.trans ((hprefS _ hc0P).trans hs0))
  have hev := hctx.in2Eq i hi nr .eq ⟨.bool, holds nr.a0.toNat = holds nr.a1.toNat⟩
    hr har hopS (by decide) rfl hc0 hc1
    (by rw [pureDag_ev_bool hctx (Nat.lt_trans hc0 hi) hs0,
            pureDag_ev_bool hctx (Nat.lt_trans hc1 hi) hs1]
        dsimp only [evalTheoryOp?]
        simp [castDynList?_two_loc])
  exact (hctx.holdsEq i hi).trans (by rw [hev]; rfl)

private theorem pureDag_holds_ite_bool (hctx : PureDagEvalCtx d tm ev holds)
    {i : Nat} {nr : NodeRec} {c t e : UInt32} (hr : d.nodeRec? i = some nr)
    (har : nr.ar = .pooled) (hop : nr.op = NodeOp.ite.toUInt16) (ha1 : nr.a1 = 3)
    (hcP : (d.poolForNode i)[nr.a0.toNat]? = some c)
    (htP : (d.poolForNode i)[nr.a0.toNat + 1]? = some t)
    (heP : (d.poolForNode i)[nr.a0.toNat + 2]? = some e)
    (hsI : d.nodeSortExt i = .bool) :
    holds i ↔ Core.smtIte (holds c.toNat) (holds t.toNat) (holds e.toNat) := by
  have hi := nodeRec?_some_lt hr
  have hopS : NodeOp.ofUInt16? nr.op = some .ite := by rw [hop]; rfl
  have ha1N : nr.a1.toNat = 3 := by rw [ha1]; rfl
  rcases pureDag_pooled_spec hctx hi hr har hopS (by decide) rfl with
    ⟨_, pref, cs, _, hprefS, hex, hty⟩
  rcases extractBoundedPoolChildren?_of_extractPoolChildren?
    (d.poolForNode i) i nr.a0.toNat nr.a1.toNat cs hex with ⟨bcs, hbcs, hbMap⟩
  rcases extractPoolChildren?_map_range (d.poolForNode i) i nr.a1.toNat nr.a0.toNat hex
    with ⟨_, hmemBnd, _, hcsRange⟩
  have hcsEq : cs = [c.toNat, t.toNat, e.toNat] := by
    rw [hcsRange, ha1N]
    change [match (d.poolForNode i)[nr.a0.toNat + 0]? with | some ck => ck.toNat | none => 0,
            match (d.poolForNode i)[nr.a0.toNat + 1]? with | some ck => ck.toNat | none => 0,
            match (d.poolForNode i)[nr.a0.toNat + 2]? with | some ck => ck.toNat | none => 0] = _
    rw [Nat.add_zero, hcP, htP, heP]
  have hcLt : c.toNat < i := hmemBnd c.toNat (by simp [hcsEq])
  have htLt : t.toNat < i := hmemBnd t.toNat (by simp [hcsEq])
  have heLt : e.toNat < i := hmemBnd e.toNat (by simp [hcsEq])
  have hcPS : c.toNat < pref.size := by omega
  have htPS : t.toNat < pref.size := by omega
  have hePS : e.toNat < pref.size := by omega
  rw [hcsEq] at hty
  dsimp only [checkOpTypingB] at hty
  simp only [List.map_cons, List.map_nil, hcPS, htPS, hePS, ↓reduceDIte, hsI] at hty
  cases hsc0 : pref[c.toNat].sort <;> try (rw [hsc0] at hty; cases hty)
  rw [hsc0] at hty
  simp only [Bool.and_eq_true, beq_iff_eq] at hty
  have hsC : d.nodeSortExt c.toNat = .bool := (hprefS _ hcPS).symm.trans hsc0
  have hsT : d.nodeSortExt t.toNat = .bool := (hprefS _ htPS).symm.trans hty.2.symm
  have hsE : d.nodeSortExt e.toNat = .bool :=
    (hprefS _ hePS).symm.trans (hty.1.symm.trans hty.2.symm)
  have hvals : (bcs.map fun x => ev x.1) =
      [⟨.bool, holds c.toNat⟩, ⟨.bool, holds t.toNat⟩, ⟨.bool, holds e.toNat⟩] := by
    have h1 : (bcs.map fun x => ev x.1) = cs.map ev := by rw [← hbMap, List.map_map]; rfl
    rw [h1, hcsEq, List.map_cons, List.map_cons, List.map_cons, List.map_nil,
      pureDag_ev_bool hctx (Nat.lt_trans hcLt hi) hsC,
      pureDag_ev_bool hctx (Nat.lt_trans htLt hi) hsT,
      pureDag_ev_bool hctx (Nat.lt_trans heLt hi) hsE]
  have hev := hctx.poolEq i hi nr .ite bcs
    ⟨.bool, Core.smtIte (holds c.toNat) (holds t.toNat) (holds e.toNat)⟩
    hr har hopS (by decide) rfl rfl hbcs
    (by rw [hvals]; dsimp only [evalTheoryOp?]; simp [castDynVal?_self])
  exact (hctx.holdsEq i hi).trans (by rw [hev]; rfl)

public theorem pureDag_holds_pooled_and (hctx : PureDagEvalCtx d tm ev holds)
    {i : Nat} {nr : NodeRec} (hr : d.nodeRec? i = some nr)
    (har : nr.ar = .pooled) (hop : nr.op = NodeOp.and.toUInt16) :
    i < d.nNodes ∧ d.nodeSortExt i = .bool ∧
      (∀ k < nr.a1.toNat, ∃ ck, (d.poolForNode i)[nr.a0.toNat + k]? = some ck ∧
        ck.toNat < i ∧ d.nodeSortExt ck.toNat = .bool) ∧
      (holds i ↔ ∀ k < nr.a1.toNat, ∀ ck,
        (d.poolForNode i)[nr.a0.toNat + k]? = some ck → holds ck.toNat) := by
  have hi := nodeRec?_some_lt hr
  have hopS : NodeOp.ofUInt16? nr.op = some .and := by rw [hop]; rfl
  rcases pureDag_pooled_spec hctx hi hr har hopS (by decide) rfl with ⟨_, _, _, _, _, hex, hty⟩
  have hsI : d.nodeSortExt i = .bool := by
    dsimp only [checkOpTypingB] at hty
    simp only [Bool.and_eq_true, beq_iff_eq] at hty; exact hty.2
  rcases extractPoolChildren?_map_range (d.poolForNode i) i nr.a1.toNat nr.a0.toNat hex
    with ⟨_, hmemBnd, hpoolGet0, _⟩
  rcases pureDag_pooled_uniform hctx hi hr har hopS (by decide) rfl rfl .bool holds
    (fun _ hk hsk => pureDag_ev_bool hctx hk hsk)
    with ⟨cs, hlen3, hallBool, hpoolGet, hcsRange, hevPool⟩
  have hlen : cs.length = nr.a1.toNat := by rw [hcsRange, List.length_map, List.length_range]
  have hev := hevPool ⟨.bool, foldLeft1 Core.smtAnd True (cs.map holds)⟩
    (by dsimp only [evalTheoryOp?, Bind.bind, Option.bind]
        rw [castDynList?_map_uniform .bool holds cs])
  refine ⟨hi, hsI, fun k hk => ?_, ?_⟩
  · rcases hpoolGet k hk with ⟨ck, hp, hc⟩
    rcases hpoolGet0 k hk with ⟨ck0, hp0, hc0⟩
    rw [hp, Option.some.injEq] at hp0; subst hp0
    exact ⟨ck, hp, hmemBnd _ (List.mem_of_getElem? hc0), hallBool _ (List.mem_of_getElem? hc)⟩
  · rw [hctx.holdsEq i hi, hev]; dsimp only [dynHolds]
    cases hcs : cs with
    | nil => rw [hcs] at hlen3; simp at hlen3
    | cons c0 crest =>
      rw [List.map_cons, foldLeft1_smtAnd_iff]
      constructor
      · intro ⟨hc0, hrest⟩ k hk ck hck
        rcases hpoolGet k hk with ⟨ck', hp', hc'⟩
        rw [hck, Option.some.injEq] at hp'; subst hp'
        have hm : ck.toNat ∈ c0 :: crest := hcs ▸ List.mem_of_getElem? hc'
        rcases List.mem_cons.mp hm with rfl | htl
        · exact hc0
        · exact hrest _ (List.mem_map.mpr ⟨ck.toNat, htl, rfl⟩)
      · intro hall
        have hmemAll : ∀ c ∈ c0 :: crest, holds c := by
          intro c hcM
          rw [← hcs] at hcM
          rcases List.mem_iff_getElem.mp hcM with ⟨k, hk, rfl⟩
          rcases hpoolGet k (by omega) with ⟨ck, hp, hc'⟩
          rw [List.getElem?_eq_getElem hk, Option.some.injEq] at hc'
          rw [hc']
          exact hall k (by omega) ck hp
        refine ⟨hmemAll c0 List.mem_cons_self, fun p hp => ?_⟩
        rcases List.mem_map.mp hp with ⟨c, hcM, rfl⟩
        exact hmemAll c (List.mem_cons_of_mem _ hcM)

public theorem pureDag_holds_pooled_or (hctx : PureDagEvalCtx d tm ev holds)
    {i : Nat} {nr : NodeRec} (hr : d.nodeRec? i = some nr)
    (har : nr.ar = .pooled) (hop : nr.op = NodeOp.or.toUInt16) :
    i < d.nNodes ∧ d.nodeSortExt i = .bool ∧
      (∀ k < nr.a1.toNat, ∃ ck, (d.poolForNode i)[nr.a0.toNat + k]? = some ck ∧
        ck.toNat < i ∧ d.nodeSortExt ck.toNat = .bool) ∧
      (holds i ↔ ∃ k < nr.a1.toNat, ∃ ck,
        (d.poolForNode i)[nr.a0.toNat + k]? = some ck ∧ holds ck.toNat) := by
  have hi := nodeRec?_some_lt hr
  have hopS : NodeOp.ofUInt16? nr.op = some .or := by rw [hop]; rfl
  rcases pureDag_pooled_spec hctx hi hr har hopS (by decide) rfl with ⟨_, _, _, _, _, hex, hty⟩
  have hsI : d.nodeSortExt i = .bool := by
    dsimp only [checkOpTypingB] at hty
    simp only [Bool.and_eq_true, beq_iff_eq] at hty; exact hty.2
  rcases extractPoolChildren?_map_range (d.poolForNode i) i nr.a1.toNat nr.a0.toNat hex
    with ⟨_, hmemBnd, hpoolGet0, _⟩
  rcases pureDag_pooled_uniform hctx hi hr har hopS (by decide) rfl rfl .bool holds
    (fun _ hk hsk => pureDag_ev_bool hctx hk hsk)
    with ⟨cs', hlen3, hallBool, hpoolGet, hcsRange, hevPool⟩
  have hlen' : cs'.length = nr.a1.toNat := by rw [hcsRange, List.length_map, List.length_range]
  have hev := hevPool ⟨.bool, foldLeft1 Core.smtOr False (cs'.map holds)⟩
    (by dsimp only [evalTheoryOp?, Bind.bind, Option.bind]
        rw [castDynList?_map_uniform .bool holds cs'])
  refine ⟨hi, hsI, fun k hk => ?_, ?_⟩
  · rcases hpoolGet k hk with ⟨ck, hp, hc⟩
    rcases hpoolGet0 k hk with ⟨ck0, hp0, hc0⟩
    rw [hp, Option.some.injEq] at hp0; subst hp0
    exact ⟨ck, hp, hmemBnd _ (List.mem_of_getElem? hc0), hallBool _ (List.mem_of_getElem? hc)⟩
  · rw [hctx.holdsEq i hi, hev]; dsimp only [dynHolds]
    cases hcs : cs' with
    | nil => rw [hcs] at hlen3; simp at hlen3
    | cons c0 crest =>
      rw [List.map_cons, foldLeft1_smtOr_iff]
      constructor
      · intro h
        have hexM : ∃ c ∈ c0 :: crest, holds c := by
          rcases h with hc0 | ⟨p, hp, hP⟩
          · exact ⟨c0, List.mem_cons_self, hc0⟩
          · rcases List.mem_map.mp hp with ⟨c, hcM, rfl⟩
            exact ⟨c, List.mem_cons_of_mem _ hcM, hP⟩
        rcases hexM with ⟨c, hcM, hH⟩
        rw [← hcs] at hcM
        rcases List.mem_iff_getElem.mp hcM with ⟨k, hk, rfl⟩
        rcases hpoolGet k (by omega) with ⟨ck, hp, hc'⟩
        rw [List.getElem?_eq_getElem hk, Option.some.injEq] at hc'
        exact ⟨k, by omega, ck, hp, hc' ▸ hH⟩
      · rintro ⟨k, hk, ck, hp, hH⟩
        rcases hpoolGet k hk with ⟨ck', hp', hc'⟩
        rw [hp, Option.some.injEq] at hp'; subst hp'
        have hm : ck.toNat ∈ c0 :: crest := hcs ▸ List.mem_of_getElem? hc'
        rcases List.mem_cons.mp hm with rfl | htl
        · exact Or.inl hH
        · exact Or.inr ⟨holds ck.toNat, List.mem_map.mpr ⟨ck.toNat, htl, rfl⟩, hH⟩

/-! ## 2. Unified 21-Rule Tseitin CNF Soundness (`0x0040..0x0054`) -/

private theorem pureDag_childInAnd (hctx : PureDagEvalCtx d tm ev holds)
    {a : Nat} {c : UInt32} (hc : dagChildInOpB d a NodeOp.and.toUInt16 c = true) :
    holds a → holds c.toNat := by
  unfold dagChildInOpB at hc
  cases hr : d.nodeRec? a with
  | none => simp [hr] at hc
  | some nr =>
    simp only [hr] at hc
    by_cases hop : (nr.op != NodeOp.and.toUInt16) = true
    · simp [hop] at hc
    · simp only [hop, Bool.false_eq_true, ↓reduceIte] at hc
      have hopEq : nr.op = NodeOp.and.toUInt16 :=
        Classical.byContradiction fun h => hop (bne_iff_ne.mpr h)
      by_cases har2 : nr.ar == .inline2
      · simp only [har2, ↓reduceIte, Bool.or_eq_true, beq_iff_eq] at hc
        have hbin := (pureDag_holds_binBool hctx (Or.inl ⟨rfl, rfl⟩) hr
          ((arityCode_beq_iff _ _).mp har2) hopEq).2.2.2.2.2.2
        intro ha
        rcases hc with rfl | rfl
        · exact (hbin.mp ha).1
        · exact (hbin.mp ha).2
      · simp only [har2, Bool.false_eq_true, ↓reduceIte] at hc
        by_cases harP : nr.ar == .pooled
        · simp only [harP, ↓reduceIte, List.any_eq_true, List.mem_range, beq_iff_eq] at hc
          rcases hc with ⟨k, hk, hpk⟩
          have hp := (pureDag_holds_pooled_and hctx hr
            ((arityCode_beq_iff _ _).mp harP) hopEq).2.2.2
          exact fun ha => hp.mp ha k hk c hpk
        · simp [harP] at hc

private theorem pureDag_childInOr (hctx : PureDagEvalCtx d tm ev holds)
    {o : Nat} {c : UInt32} (hc : dagChildInOpB d o NodeOp.or.toUInt16 c = true) :
    holds c.toNat → holds o := by
  unfold dagChildInOpB at hc
  cases hr : d.nodeRec? o with
  | none => simp [hr] at hc
  | some nr =>
    simp only [hr] at hc
    by_cases hop : (nr.op != NodeOp.or.toUInt16) = true
    · simp [hop] at hc
    · simp only [hop, Bool.false_eq_true, ↓reduceIte] at hc
      have hopEq : nr.op = NodeOp.or.toUInt16 :=
        Classical.byContradiction fun h => hop (bne_iff_ne.mpr h)
      by_cases har2 : nr.ar == .inline2
      · simp only [har2, ↓reduceIte, Bool.or_eq_true, beq_iff_eq] at hc
        have hbin := (pureDag_holds_binBool hctx (Or.inr (Or.inl ⟨rfl, rfl⟩)) hr
          ((arityCode_beq_iff _ _).mp har2) hopEq).2.2.2.2.2.2
        intro hcH
        rcases hc with rfl | rfl
        · exact hbin.mpr (Or.inl hcH)
        · exact hbin.mpr (Or.inr hcH)
      · simp only [har2, Bool.false_eq_true, ↓reduceIte] at hc
        by_cases harP : nr.ar == .pooled
        · simp only [harP, ↓reduceIte, List.any_eq_true, List.mem_range, beq_iff_eq] at hc
          rcases hc with ⟨k, hk, hpk⟩
          have hp := (pureDag_holds_pooled_or hctx hr
            ((arityCode_beq_iff _ _).mp harP) hopEq).2.2.2
          exact fun hcH => hp.mpr ⟨k, hk, c, hpk, hcH⟩
        · simp [harP] at hc

private theorem pureDag_tseitin2Lit_sound (hctx : PureDagEvalCtx d tm ev holds)
    {opc : UInt16} {l0 l1 : UInt32} (h : dagTseitin2LitB d opc l0 l1 = true) :
    holds l0.toNat ∨ holds l1.toNat := by
  unfold dagTseitin2LitB at h
  cases hopc : StepOp.ofUInt16? opc with
  | none => simp [hopc] at h
  | some op =>
    rw [hopc] at h
    cases op <;> try (dsimp only at h; cases h)
    · dsimp only at h
      cases hu : dagUnwrapNot? d l0.toNat with
      | none => simp [hu] at h
      | some a =>
        rw [hu] at h; simp only [Bool.and_eq_true] at h
        rw [(pureDag_unwrapNot_holds hctx hu).2.2.2.2]
        cases Classical.em (holds a.toNat) with
        | inl ha => exact Or.inr (pureDag_childInAnd hctx h.2 ha)
        | inr hna => exact Or.inl hna
    · dsimp only at h
      cases hu : dagUnwrapNot? d l1.toNat with
      | none => simp [hu] at h
      | some p =>
        rw [hu] at h; simp only [Bool.and_eq_true] at h
        rw [(pureDag_unwrapNot_holds hctx hu).2.2.2.2]
        cases Classical.em (holds p.toNat) with
        | inl hp => exact Or.inl (pureDag_childInOr hctx h.2 hp)
        | inr hnp => exact Or.inr hnp
    · dsimp only at h
      cases hr : d.nodeRec? l0.toNat with
      | none => simp [hr] at h
      | some nr =>
        rw [hr] at h; simp only [Bool.and_eq_true, beq_iff_eq] at h
        rw [← h.2, (pureDag_holds_binBool hctx (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))) hr
          ((arityCode_beq_iff _ _).mp h.1.1) h.1.2).2.2.2.2.2.2]
        exact tseitin_rule_prop_valid .cnfImpliesNeg1 rfl [] _ _ True
    · dsimp only at h
      cases hr : d.nodeRec? l0.toNat with
      | none => simp [hr] at h
      | some nr =>
        rw [hr] at h; simp only [Bool.and_eq_true, beq_iff_eq] at h
        rw [(pureDag_holds_binBool hctx (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))) hr
          ((arityCode_beq_iff _ _).mp h.1.1) h.1.2).2.2.2.2.2.2,
          pureDag_matchNot_holds hctx h.2]
        exact tseitin_rule_prop_valid .cnfImpliesNeg2 rfl [] _ _ True

private theorem pureDag_tseitin3Lit_equiv (hctx : PureDagEvalCtx d tm ev holds)
    {op : StepOp} {l0 l1 l2 : UInt32}
    (hdom : op = .cnfEquivPos1 ∨ op = .cnfEquivPos2 ∨ op = .cnfEquivNeg1 ∨ op = .cnfEquivNeg2)
    (h : dagTseitin3LitB d op.toUInt16 l0 l1 l2 = true) :
    holds l0.toNat ∨ holds l1.toNat ∨ holds l2.toNat := by
  unfold dagTseitin3LitB at h
  rw [StepOp.ofUInt16?_toUInt16] at h
  rcases hdom with rfl | rfl | rfl | rfl
  · dsimp only [StepOp.toUInt16] at h
    simp only [show (71 : UInt16) ≤ 72 by decide, ↓reduceIte] at h
    cases hu : dagUnwrapNot? d l0.toNat with
    | none => rw [hu] at h; cases h
    | some f =>
      rw [hu] at h; dsimp only at h
      cases hr : d.nodeRec? f.toNat with
      | none => rw [hr] at h; simp at h
      | some nr =>
        rw [hr] at h; dsimp only at h
        simp only [↓reduceIte, Bool.and_eq_true, beq_iff_eq] at h
        rw [(pureDag_unwrapNot_holds hctx hu).2.2.2.2,
            pureDag_holds_eq_bool hctx hr ((arityCode_beq_iff _ _).mp h.2.1.1.1) h.2.1.1.2 h.2.1.2,
            h.2.2.1, pureDag_matchNot_holds hctx h.2.2.2]
        exact tseitin_rule_prop_valid .cnfEquivPos1 rfl [] _ _ True
  · dsimp only [StepOp.toUInt16] at h
    simp only [show (72 : UInt16) ≤ 72 by decide, ↓reduceIte] at h
    cases hu : dagUnwrapNot? d l0.toNat with
    | none => rw [hu] at h; cases h
    | some f =>
      rw [hu] at h; dsimp only at h
      cases hr : d.nodeRec? f.toNat with
      | none => rw [hr] at h; simp at h
      | some nr =>
        rw [hr] at h; dsimp only at h
        simp only [show ((72 : UInt16) == 71) = false by decide, Bool.false_eq_true, ↓reduceIte,
          Bool.and_eq_true, beq_iff_eq] at h
        rw [(pureDag_unwrapNot_holds hctx hu).2.2.2.2,
            pureDag_holds_eq_bool hctx hr ((arityCode_beq_iff _ _).mp h.2.1.1.1) h.2.1.1.2 h.2.1.2,
            h.2.2.1, pureDag_matchNot_holds hctx h.2.2.2]
        exact tseitin_rule_prop_valid .cnfEquivPos2 rfl [] _ _ True
  · dsimp only [StepOp.toUInt16] at h
    simp only [show ¬ (73 : UInt16) ≤ 72 by decide, ↓reduceIte] at h
    cases hr : d.nodeRec? l0.toNat with
    | none => rw [hr] at h; simp at h
    | some nr =>
      rw [hr] at h; dsimp only at h
      simp only [show ((73 : UInt16) == 71) = false by decide,
        show ((73 : UInt16) == 72) = false by decide,
        Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at h
      rw [pureDag_holds_eq_bool hctx hr ((arityCode_beq_iff _ _).mp h.2.1.1.1) h.2.1.1.2 h.2.1.2,
          h.2.2.1, h.2.2.2]
      exact tseitin_rule_prop_valid .cnfEquivNeg1 rfl [] _ _ True
  · dsimp only [StepOp.toUInt16] at h
    simp only [show ¬ (74 : UInt16) ≤ 72 by decide, ↓reduceIte] at h
    cases hr : d.nodeRec? l0.toNat with
    | none => rw [hr] at h; simp at h
    | some nr =>
      rw [hr] at h; dsimp only at h
      simp only [show ((74 : UInt16) == 71) = false by decide,
        show ((74 : UInt16) == 72) = false by decide,
        show ((74 : UInt16) == 73) = false by decide,
        Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at h
      rw [pureDag_holds_eq_bool hctx hr ((arityCode_beq_iff _ _).mp h.2.1.1.1) h.2.1.1.2 h.2.1.2,
          pureDag_matchNot_holds hctx h.2.2.1, pureDag_matchNot_holds hctx h.2.2.2]
      exact tseitin_rule_prop_valid .cnfEquivNeg2 rfl [] _ _ True

private theorem pureDag_tseitin3Lit_xor (hctx : PureDagEvalCtx d tm ev holds)
    {op : StepOp} {l0 l1 l2 : UInt32}
    (hdom : op = .cnfXorPos1 ∨ op = .cnfXorPos2 ∨ op = .cnfXorNeg1 ∨ op = .cnfXorNeg2)
    (h : dagTseitin3LitB d op.toUInt16 l0 l1 l2 = true) :
    holds l0.toNat ∨ holds l1.toNat ∨ holds l2.toNat := by
  unfold dagTseitin3LitB at h
  rw [StepOp.ofUInt16?_toUInt16] at h
  rcases hdom with rfl | rfl | rfl | rfl
  · dsimp only [StepOp.toUInt16] at h
    simp only [show (75 : UInt16) ≤ 76 by decide, ↓reduceIte] at h
    cases hu : dagUnwrapNot? d l0.toNat with
    | none => rw [hu] at h; cases h
    | some f =>
      rw [hu] at h; dsimp only at h
      cases hb : dagBinChildren? d f.toNat NodeOp.xor.toUInt16 with
      | none => rw [hb] at h; simp at h
      | some pq =>
        rcases pq with ⟨p, q⟩; rw [hb] at h; dsimp only at h
        simp only [↓reduceIte, Bool.and_eq_true, beq_iff_eq] at h
        rw [(pureDag_unwrapNot_holds hctx hu).2.2.2.2,
            (pureDag_binChildren_bool hctx (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))) hb).2.2.2.2.2.2,
            h.2.1, h.2.2]
        exact tseitin_rule_prop_valid .cnfXorPos1 rfl [] _ _ True
  · dsimp only [StepOp.toUInt16] at h
    simp only [show (76 : UInt16) ≤ 76 by decide, ↓reduceIte] at h
    cases hu : dagUnwrapNot? d l0.toNat with
    | none => rw [hu] at h; cases h
    | some f =>
      rw [hu] at h; dsimp only at h
      cases hb : dagBinChildren? d f.toNat NodeOp.xor.toUInt16 with
      | none => rw [hb] at h; simp at h
      | some pq =>
        rcases pq with ⟨p, q⟩; rw [hb] at h; dsimp only at h
        simp only [show ((76 : UInt16) == 75) = false by decide,
          show ((76 : UInt16) == 76) = true by decide, Bool.false_eq_true, ↓reduceIte,
          Bool.and_eq_true] at h
        rw [(pureDag_unwrapNot_holds hctx hu).2.2.2.2,
            (pureDag_binChildren_bool hctx (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))) hb).2.2.2.2.2.2,
            pureDag_matchNot_holds hctx h.2.1, pureDag_matchNot_holds hctx h.2.2]
        exact tseitin_rule_prop_valid .cnfXorPos2 rfl [] _ _ True
  · dsimp only [StepOp.toUInt16] at h
    simp only [show ¬ (77 : UInt16) ≤ 76 by decide, ↓reduceIte] at h
    cases hb : dagBinChildren? d l0.toNat NodeOp.xor.toUInt16 with
    | none => rw [hb] at h; simp at h
    | some pq =>
      rcases pq with ⟨p, q⟩; rw [hb] at h; dsimp only at h
      simp only [show ((77 : UInt16) == 75) = false by decide,
        show ((77 : UInt16) == 76) = false by decide,
        Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at h
      rw [(pureDag_binChildren_bool hctx (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))) hb).2.2.2.2.2.2,
          h.2.1, pureDag_matchNot_holds hctx h.2.2]
      exact tseitin_rule_prop_valid .cnfXorNeg1 rfl [] _ _ True
  · dsimp only [StepOp.toUInt16] at h
    simp only [show ¬ (78 : UInt16) ≤ 76 by decide, ↓reduceIte] at h
    cases hb : dagBinChildren? d l0.toNat NodeOp.xor.toUInt16 with
    | none => rw [hb] at h; simp at h
    | some pq =>
      rcases pq with ⟨p, q⟩; rw [hb] at h; dsimp only at h
      simp only [show ((78 : UInt16) == 75) = false by decide,
        show ((78 : UInt16) == 76) = false by decide,
        show ((78 : UInt16) == 77) = false by decide,
        Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at h
      rw [(pureDag_binChildren_bool hctx (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))) hb).2.2.2.2.2.2,
          h.2.1, pureDag_matchNot_holds hctx h.2.2]
      exact tseitin_rule_prop_valid .cnfXorNeg2 rfl [] _ _ True

private theorem pureDag_tseitin3Lit_ite (hctx : PureDagEvalCtx d tm ev holds)
    {op : StepOp} {l0 l1 l2 : UInt32} (hs0 : d.nodeSortExt l0.toNat = .bool)
    (hdom : op = .cnfItePos1 ∨ op = .cnfItePos2 ∨ op = .cnfItePos3 ∨
      op = .cnfIteNeg1 ∨ op = .cnfIteNeg2 ∨ op = .cnfIteNeg3)
    (h : dagTseitin3LitB d op.toUInt16 l0 l1 l2 = true) :
    holds l0.toNat ∨ holds l1.toNat ∨ holds l2.toNat := by
  unfold dagTseitin3LitB at h
  rw [StepOp.ofUInt16?_toUInt16] at h
  have unpackIte {f : UInt32} (hsf : d.nodeSortExt f.toNat = .bool)
      {k : UInt32 → UInt32 → UInt32 → Bool}
      (hm : (f != noneId && match d.nodeRec? f.toNat with
        | some nr =>
          if nr.ar == .pooled && nr.op == NodeOp.ite.toUInt16 && nr.a1 == 3 then
            match (d.poolForNode f.toNat)[nr.a0.toNat]?,
                  (d.poolForNode f.toNat)[nr.a0.toNat + 1]?,
                  (d.poolForNode f.toNat)[nr.a0.toNat + 2]? with
            | some c, some t, some e => k c t e
            | _, _, _ => false
          else false
        | none => false) = true) :
      ∃ c t e, k c t e = true ∧
        (holds f.toNat ↔ Core.smtIte (holds c.toNat) (holds t.toNat) (holds e.toNat)) := by
    rcases (Bool.and_eq_true _ _).mp hm with ⟨_, hm⟩
    cases hr : d.nodeRec? f.toNat with
    | none => rw [hr] at hm; cases hm
    | some nr =>
      rw [hr] at hm; dsimp only at hm
      by_cases hcnd : ((nr.ar == .pooled && nr.op == NodeOp.ite.toUInt16) && nr.a1 == 3) = true
      · simp only [hcnd, ↓reduceIte] at hm
        simp only [Bool.and_eq_true, beq_iff_eq] at hcnd
        cases hcP : (d.poolForNode f.toNat)[nr.a0.toNat]? with
        | none => simp [hcP] at hm
        | some c =>
          cases htP : (d.poolForNode f.toNat)[nr.a0.toNat + 1]? with
          | none => simp [hcP, htP] at hm
          | some t =>
            cases heP : (d.poolForNode f.toNat)[nr.a0.toNat + 2]? with
            | none => simp [hcP, htP, heP] at hm
            | some e =>
              rw [hcP, htP, heP] at hm
              exact ⟨c, t, e, hm, pureDag_holds_ite_bool hctx hr
                ((arityCode_beq_iff _ _).mp hcnd.1.1) hcnd.1.2 hcnd.2 hcP htP heP hsf⟩
      · simp [hcnd] at hm
  rcases hdom with rfl | rfl | rfl | rfl | rfl | rfl
  · dsimp only [StepOp.toUInt16] at h
    simp only [show (79 : UInt16) ≤ 81 by decide, ↓reduceIte] at h
    cases hu : dagUnwrapNot? d l0.toNat with
    | none => rw [hu] at h; cases h
    | some f =>
      rw [hu] at h; dsimp only at h
      rcases unpackIte (pureDag_unwrapNot_holds hctx hu).2.2.2.1 h with ⟨c, t, e, hk, hiff⟩
      simp only [↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hk
      rw [(pureDag_unwrapNot_holds hctx hu).2.2.2.2, hiff, hk.1, pureDag_matchNot_holds hctx hk.2]
      exact tseitin_rule_prop_valid .cnfItePos1 rfl [] _ _ _
  · dsimp only [StepOp.toUInt16] at h
    simp only [show (80 : UInt16) ≤ 81 by decide, ↓reduceIte] at h
    cases hu : dagUnwrapNot? d l0.toNat with
    | none => rw [hu] at h; cases h
    | some f =>
      rw [hu] at h; dsimp only at h
      rcases unpackIte (pureDag_unwrapNot_holds hctx hu).2.2.2.1 h with ⟨c, t, e, hk, hiff⟩
      simp only [show ((80 : UInt16) == 79) = false by decide, Bool.false_eq_true, ↓reduceIte,
        Bool.and_eq_true, beq_iff_eq] at hk
      rw [(pureDag_unwrapNot_holds hctx hu).2.2.2.2, hiff, hk.1, hk.2]
      exact tseitin_rule_prop_valid .cnfItePos2 rfl [] _ _ _
  · dsimp only [StepOp.toUInt16] at h
    simp only [show (81 : UInt16) ≤ 81 by decide, ↓reduceIte] at h
    cases hu : dagUnwrapNot? d l0.toNat with
    | none => rw [hu] at h; cases h
    | some f =>
      rw [hu] at h; dsimp only at h
      rcases unpackIte (pureDag_unwrapNot_holds hctx hu).2.2.2.1 h with ⟨c, t, e, hk, hiff⟩
      simp only [show ((81 : UInt16) == 79) = false by decide,
        show ((81 : UInt16) == 80) = false by decide,
        Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hk
      rw [(pureDag_unwrapNot_holds hctx hu).2.2.2.2, hiff, hk.1, hk.2]
      exact tseitin_rule_prop_valid .cnfItePos3 rfl [] _ _ _
  · dsimp only [StepOp.toUInt16] at h
    simp only [show ¬ (82 : UInt16) ≤ 81 by decide, ↓reduceIte] at h
    rcases unpackIte hs0 h with ⟨c, t, e, hk, hiff⟩
    simp only [show ((82 : UInt16) == 79) = false by decide,
      show ((82 : UInt16) == 80) = false by decide,
      show ((82 : UInt16) == 81) = false by decide,
      show ((82 : UInt16) == 82) = true by decide,
      Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hk
    rw [hiff, pureDag_matchNot_holds hctx hk.1, pureDag_matchNot_holds hctx hk.2]
    exact tseitin_rule_prop_valid .cnfIteNeg1 rfl [] _ _ _
  · dsimp only [StepOp.toUInt16] at h
    simp only [show ¬ (83 : UInt16) ≤ 81 by decide, ↓reduceIte] at h
    rcases unpackIte hs0 h with ⟨c, t, e, hk, hiff⟩
    simp only [show ((83 : UInt16) == 79) = false by decide,
      show ((83 : UInt16) == 80) = false by decide,
      show ((83 : UInt16) == 81) = false by decide,
      show ((83 : UInt16) == 82) = false by decide,
      Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hk
    rw [hiff, hk.1, pureDag_matchNot_holds hctx hk.2]
    exact tseitin_rule_prop_valid .cnfIteNeg2 rfl [] _ _ _
  · dsimp only [StepOp.toUInt16] at h
    simp only [show ¬ (84 : UInt16) ≤ 81 by decide, ↓reduceIte] at h
    rcases unpackIte hs0 h with ⟨c, t, e, hk, hiff⟩
    simp only [show ((84 : UInt16) == 79) = false by decide,
      show ((84 : UInt16) == 80) = false by decide,
      show ((84 : UInt16) == 81) = false by decide,
      show ((84 : UInt16) == 82) = false by decide,
      show ((84 : UInt16) == 83) = false by decide,
      Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hk
    rw [hiff, pureDag_matchNot_holds hctx hk.1, pureDag_matchNot_holds hctx hk.2]
    exact tseitin_rule_prop_valid .cnfIteNeg3 rfl [] _ _ _

private theorem dagTseitin3LitB_op_ok {d : DagView} {op : StepOp} {l0 l1 l2 : UInt32}
    (h : dagTseitin3LitB d op.toUInt16 l0 l1 l2 = true) :
    (match op with
     | .cnfAndNeg | .cnfOrPos | .cnfImpliesPos
     | .cnfEquivPos1 | .cnfEquivPos2 | .cnfEquivNeg1 | .cnfEquivNeg2
     | .cnfXorPos1 | .cnfXorPos2 | .cnfXorNeg1 | .cnfXorNeg2
     | .cnfItePos1 | .cnfItePos2 | .cnfItePos3
     | .cnfIteNeg1 | .cnfIteNeg2 | .cnfIteNeg3 => true
     | _ => false) = true := by
  dsimp only [dagTseitin3LitB] at h
  rw [StepOp.ofUInt16?_toUInt16] at h
  cases op <;> first | rfl | cases h

private theorem pureDag_tseitin3Lit_sound (hctx : PureDagEvalCtx d tm ev holds)
    {opc : UInt16} {l0 l1 l2 : UInt32} (hs0 : d.nodeSortExt l0.toNat = .bool)
    (h : dagTseitin3LitB d opc l0 l1 l2 = true) :
    holds l0.toNat ∨ holds l1.toNat ∨ holds l2.toNat := by
  cases hopc : StepOp.ofUInt16? opc with
  | none => unfold dagTseitin3LitB at h; rw [hopc] at h; cases h
  | some op =>
    have hopcCode : opc = op.toUInt16 := (toUInt16_of_stepOpOfUInt16? hopc).symm
    rw [hopcCode] at h
    have hok := dagTseitin3LitB_op_ok h
    cases op <;> try cases hok
    · unfold dagTseitin3LitB at h; rw [StepOp.ofUInt16?_toUInt16] at h; dsimp only at h
      cases hb : dagBinChildren? d l0.toNat NodeOp.and.toUInt16 with
      | none => rw [hb] at h; cases h
      | some pq =>
        rcases pq with ⟨p, q⟩; rw [hb] at h; simp only [Bool.and_eq_true] at h
        rw [(pureDag_binChildren_bool hctx (Or.inl ⟨rfl, rfl⟩) hb).2.2.2.2.2.2,
            pureDag_matchNot_holds hctx h.1, pureDag_matchNot_holds hctx h.2]
        cases Classical.em (holds p.toNat) with
        | inr hnp => exact Or.inr (Or.inl hnp)
        | inl hp =>
          cases Classical.em (holds q.toNat) with
          | inr hnq => exact Or.inr (Or.inr hnq)
          | inl hq => exact Or.inl ⟨hp, hq⟩
    · unfold dagTseitin3LitB at h; rw [StepOp.ofUInt16?_toUInt16] at h; dsimp only at h
      cases hu : dagUnwrapNot? d l0.toNat with
      | none => rw [hu] at h; cases h
      | some o =>
        rw [hu] at h; simp only [Bool.and_eq_true] at h
        cases hb : dagBinChildren? d o.toNat NodeOp.or.toUInt16 with
        | none => rw [hb] at h; simp at h
        | some pq =>
          rcases pq with ⟨p, q⟩; rw [hb] at h
          simp only [Bool.and_eq_true, beq_iff_eq] at h; rcases h.2 with ⟨rfl, rfl⟩
          rw [(pureDag_unwrapNot_holds hctx hu).2.2.2.2,
              (pureDag_binChildren_bool hctx (Or.inr (Or.inl ⟨rfl, rfl⟩)) hb).2.2.2.2.2.2]
          cases Classical.em (holds p.toNat) with
          | inl hp => exact Or.inr (Or.inl hp)
          | inr hnp =>
            cases Classical.em (holds q.toNat) with
            | inl hq => exact Or.inr (Or.inr hq)
            | inr hnq => exact Or.inl fun hor => hor.elim hnp hnq
    · unfold dagTseitin3LitB at h; rw [StepOp.ofUInt16?_toUInt16] at h; dsimp only at h
      cases hu : dagUnwrapNot? d l0.toNat with
      | none => rw [hu] at h; cases h
      | some f =>
        rw [hu] at h; simp only [Bool.and_eq_true] at h
        cases hr : d.nodeRec? f.toNat with
        | none => rw [hr] at h; simp at h
        | some nr =>
          rw [hr] at h; simp only [Bool.and_eq_true, beq_iff_eq] at h
          rw [(pureDag_unwrapNot_holds hctx hu).2.2.2.2,
              (pureDag_holds_binBool hctx (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))) hr
                ((arityCode_beq_iff _ _).mp h.2.1.1.1) h.2.1.1.2).2.2.2.2.2.2,
              pureDag_matchNot_holds hctx h.2.2, h.2.1.2]
          exact tseitin_rule_prop_valid .cnfImpliesPos rfl [] _ _ True
    · exact pureDag_tseitin3Lit_equiv hctx (Or.inl rfl) h
    · exact pureDag_tseitin3Lit_equiv hctx (Or.inr (Or.inl rfl)) h
    · exact pureDag_tseitin3Lit_equiv hctx (Or.inr (Or.inr (Or.inl rfl))) h
    · exact pureDag_tseitin3Lit_equiv hctx (Or.inr (Or.inr (Or.inr rfl))) h
    · exact pureDag_tseitin3Lit_xor hctx (Or.inl rfl) h
    · exact pureDag_tseitin3Lit_xor hctx (Or.inr (Or.inl rfl)) h
    · exact pureDag_tseitin3Lit_xor hctx (Or.inr (Or.inr (Or.inl rfl))) h
    · exact pureDag_tseitin3Lit_xor hctx (Or.inr (Or.inr (Or.inr rfl))) h
    · exact pureDag_tseitin3Lit_ite hctx hs0 (Or.inl rfl) h
    · exact pureDag_tseitin3Lit_ite hctx hs0 (Or.inr (Or.inl rfl)) h
    · exact pureDag_tseitin3Lit_ite hctx hs0 (Or.inr (Or.inr (Or.inl rfl))) h
    · exact pureDag_tseitin3Lit_ite hctx hs0 (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) h
    · exact pureDag_tseitin3Lit_ite hctx hs0 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) h
    · exact pureDag_tseitin3Lit_ite hctx hs0 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))) h

private theorem arityCode_of_bne_false {ar want : ArityCode} (h : (ar != want) = false) :
    ar = want := by
  cases ar <;> cases want <;> first | rfl | cases h

private theorem pureDag_tseitinNary_sound (hctx : PureDagEvalCtx d tm ev holds)
    {opc : UInt16} {concl : Nat} (h : dagTseitinNaryB d opc concl = true) :
    holds concl := by
  unfold dagTseitinNaryB at h
  cases hcr : d.nodeRec? concl with
  | none => rw [hcr] at h; cases h
  | some cnr =>
    rw [hcr] at h; dsimp only at h
    cases hbadC : ((cnr.ar != .pooled || cnr.op != NodeOp.or.toUInt16) ||
        decide (cnr.a1.toNat < 2)) with
    | true => rw [hbadC] at h; cases h
    | false =>
      rw [hbadC] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at hbadC
      have harC : cnr.ar = .pooled := arityCode_of_bne_false hbadC.1.1
      have hopC : cnr.op = NodeOp.or.toUInt16 := Classical.byContradiction fun hne =>
        Bool.false_ne_true (hbadC.1.2.symm.trans (bne_iff_ne.mpr hne))
      have hge2C : 2 ≤ cnr.a1.toNat := by omega
      rcases pureDag_holds_pooled_or hctx hcr harC hopC with ⟨_, _, _, hconclOr⟩
      cases hl0 : (d.poolForNode concl)[cnr.a0.toNat]? with
      | none => rw [hl0] at h; cases h
      | some l0 =>
        rw [hl0] at h; dsimp only at h
        by_cases hopcAnd : opc == StepOp.cnfAndNeg.toUInt16
        · simp only [hopcAnd, ↓reduceIte] at h
          cases har : d.nodeRec? l0.toNat with
          | none => rw [har] at h; cases h
          | some anr =>
            rw [har] at h; dsimp only at h
            cases hbadA : ((anr.ar != .pooled || anr.op != NodeOp.and.toUInt16) ||
                cnr.a1.toNat != anr.a1.toNat + 1) with
            | true => rw [hbadA] at h; cases h
            | false =>
              rw [hbadA] at h
              simp only [Bool.false_eq_true, ↓reduceIte, List.all_eq_true, List.mem_range] at h
              simp only [Bool.or_eq_false_iff] at hbadA
              have harA : anr.ar = .pooled := arityCode_of_bne_false hbadA.1.1
              have hopA : anr.op = NodeOp.and.toUInt16 := Classical.byContradiction fun hne =>
                Bool.false_ne_true (hbadA.1.2.symm.trans (bne_iff_ne.mpr hne))
              have hlenA : cnr.a1.toNat = anr.a1.toNat + 1 := Classical.byContradiction fun hne =>
                Bool.false_ne_true (hbadA.2.symm.trans (bne_iff_ne.mpr hne))
              rcases pureDag_holds_pooled_and hctx har harA hopA with ⟨_, _, _, hl0And⟩
              cases Classical.em (holds l0.toNat) with
              | inl hl0H =>
                exact hconclOr.mpr ⟨0, by omega, l0, by rw [Nat.add_zero]; exact hl0, hl0H⟩
              | inr hnl0 =>
                have hex : ∃ k < anr.a1.toNat, ∃ pk,
                    (d.poolForNode l0.toNat)[anr.a0.toNat + k]? = some pk ∧ ¬ holds pk.toNat := by
                  apply Classical.byContradiction; intro hno
                  apply hnl0; apply hl0And.mpr; intro k hk pk hpk
                  exact Classical.byContradiction fun hnpk => hno ⟨k, hk, pk, hpk, hnpk⟩
                rcases hex with ⟨k, hk, pk, hpk, hnpk⟩
                have hmk := h k hk; rw [hpk] at hmk
                cases hlk : (d.poolForNode concl)[cnr.a0.toNat + 1 + k]? with
                | none => rw [hlk] at hmk; cases hmk
                | some lk =>
                  rw [hlk] at hmk
                  exact hconclOr.mpr ⟨k + 1, by omega, lk,
                    by rw [show cnr.a0.toNat + (k + 1) = cnr.a0.toNat + 1 + k by omega]; exact hlk,
                    (pureDag_matchNot_holds hctx hmk).mpr hnpk⟩
        · simp only [hopcAnd, Bool.false_eq_true, ↓reduceIte] at h
          by_cases hopcOr : opc == StepOp.cnfOrPos.toUInt16; rotate_left; · simp [hopcOr] at h
          simp only [hopcOr, ↓reduceIte] at h
          cases hu : dagUnwrapNot? d l0.toNat with
          | none => rw [hu] at h; cases h
          | some o =>
            rw [hu] at h; dsimp only at h; rcases (Bool.and_eq_true _ _).mp h with ⟨_, h⟩
            cases hor : d.nodeRec? o.toNat with
            | none => rw [hor] at h; cases h
            | some onr =>
              rw [hor] at h; dsimp only at h
              cases hbadO : ((onr.ar != .pooled || onr.op != NodeOp.or.toUInt16) ||
                  cnr.a1.toNat != onr.a1.toNat + 1) with
              | true => rw [hbadO] at h; cases h
              | false =>
                rw [hbadO] at h
                simp only [Bool.false_eq_true, ↓reduceIte, List.all_eq_true, List.mem_range] at h
                simp only [Bool.or_eq_false_iff] at hbadO
                have harO : onr.ar = .pooled := arityCode_of_bne_false hbadO.1.1
                have hopO : onr.op = NodeOp.or.toUInt16 := Classical.byContradiction fun hne =>
                  Bool.false_ne_true (hbadO.1.2.symm.trans (bne_iff_ne.mpr hne))
                have hlenO : cnr.a1.toNat = onr.a1.toNat + 1 := Classical.byContradiction fun hne =>
                  Bool.false_ne_true (hbadO.2.symm.trans (bne_iff_ne.mpr hne))
                rcases pureDag_holds_pooled_or hctx hor harO hopO with ⟨_, _, _, hoOr⟩
                cases Classical.em (holds o.toNat) with
                | inr hno =>
                  exact hconclOr.mpr ⟨0, by omega, l0, by rw [Nat.add_zero]; exact hl0,
                    (pureDag_unwrapNot_holds hctx hu).2.2.2.2.mpr hno⟩
                | inl hoH =>
                  rcases hoOr.mp hoH with ⟨k, hk, pk, hpk, hpkH⟩
                  have hmk := h k hk; rw [hpk] at hmk
                  cases hlk : (d.poolForNode concl)[cnr.a0.toNat + 1 + k]? with
                  | none => rw [hlk] at hmk; cases hmk
                  | some lk =>
                    rw [hlk] at hmk; simp only [beq_iff_eq] at hmk
                    exact hconclOr.mpr ⟨k + 1, by omega, lk,
                      by rw [show cnr.a0.toNat + (k + 1) = cnr.a0.toNat + 1 + k by omega]
                         exact hlk,
                      hmk ▸ hpkH⟩

private theorem pureDag_rawTseitinStepOk_sound
    {p : Prob} {c : Cert} {tm : TheoryModel}
    {ev : Nat → DynVal tm.R tm.U tm.D} {holds : Nat → Prop}
    (hctx : PureDagEvalCtx ⟨p, c⟩ tm ev holds)
    {step : StepRec} {premTerms : List TermId}
    (hR : RawTseitinStepOk p c step premTerms)
    (hprems : ∀ t ∈ premTerms, holds t.toNat) :
    holds step.header.concl.toNat := by
  let d : DagView := ⟨p, c⟩
  rcases hR with ⟨_, _, hproj | ⟨cnr, hcr, hopOr, hcl⟩⟩
  · rcases hproj with ⟨_, aTid, cIdx, hpt, _, hmatch⟩
    have haH : holds aTid.toNat := hprems aTid (by simp [hpt])
    cases har : d.nodeRec? aTid.toNat with
    | none => rw [har] at hmatch; exact hmatch.elim
    | some anr =>
      rw [har] at hmatch
      rcases hmatch with ⟨hopA, ⟨har2, _, hsel⟩ | ⟨harP, hcIdxLt, hpool⟩⟩
      · have hand := (pureDag_holds_binBool hctx (Or.inl ⟨rfl, rfl⟩) har har2 hopA).2.2.2.2.2.2
        by_cases hz : cIdx = 0
        · simp only [hz, ↓reduceIte] at hsel; rw [← hsel]; exact (hand.mp haH).1
        · simp only [hz, ↓reduceIte] at hsel; rw [← hsel]; exact (hand.mp haH).2
      · have hand := (pureDag_holds_pooled_and hctx har harP hopA).2.2.2
        exact hand.mp haH cIdx hcIdxLt step.header.concl hpool
  · rcases hcl with ⟨har2, h2 | ⟨rnr, hrr, hrar2, hropOr, h3⟩⟩ | ⟨harP, hP2 | hP3 | hPn⟩
    · rcases pureDag_holds_binBool hctx (Or.inr (Or.inl ⟨rfl, rfl⟩)) hcr har2 hopOr with
        ⟨_, _, _, _, _, _, hiff⟩
      exact hiff.mpr (pureDag_tseitin2Lit_sound hctx h2)
    · rcases pureDag_holds_binBool hctx (Or.inr (Or.inl ⟨rfl, rfl⟩)) hcr har2 hopOr with
        ⟨_, _, _, _, hs0, _, hiffC⟩
      rcases pureDag_holds_binBool hctx (Or.inr (Or.inl ⟨rfl, rfl⟩)) hrr hrar2 hropOr with
        ⟨_, _, _, _, _, _, hiffR⟩
      rcases pureDag_tseitin3Lit_sound hctx hs0 h3 with hl0 | hl1 | hl2
      · exact hiffC.mpr (Or.inl hl0)
      · exact hiffC.mpr (Or.inr (hiffR.mpr (Or.inl hl1)))
      · exact hiffC.mpr (Or.inr (hiffR.mpr (Or.inr hl2)))
    · exact (pureDag_pooled_ne_two hctx (nodeRec?_some_lt hcr) hcr harP hopOr
        (by decide) rfl hP2.1).elim
    · rcases hP3 with ⟨ha3, l0, l1, l2, hp0, hp1, hp2, h3⟩
      have ha3N : cnr.a1.toNat = 3 := by rw [ha3]; rfl
      rcases pureDag_holds_pooled_or hctx hcr harP hopOr with ⟨_, _, hpoolB, hiffC⟩
      rcases hpoolB 0 (by omega) with ⟨l0', hp0', _, hs0⟩
      rw [Nat.add_zero, hp0, Option.some.injEq] at hp0'; subst hp0'
      rcases pureDag_tseitin3Lit_sound hctx hs0 h3 with hl0 | hl1 | hl2
      · exact hiffC.mpr ⟨0, by omega, l0, by rw [Nat.add_zero]; exact hp0, hl0⟩
      · exact hiffC.mpr ⟨1, by omega, l1, hp1, hl1⟩
      · exact hiffC.mpr ⟨2, by omega, l2, hp2, hl2⟩
    · exact pureDag_tseitinNary_sound hctx hPn

end PureBool

/-- **L3 Phase-1 Soundness of `RawTseitinStepOk` under `anyModelPred` (`<= std3`).** -/
public theorem rawTseitinStepOk_sound : StepRuleSoundUnder anyModelPred RawTseitinStepOk := by
  intro p c step premTerms ⟨allSorts, allSyms, allNodes, hdag⟩ hR M _ hprems
  exact pureDag_rawTseitinStepOk_sound
    (pureDagEvalCtx_qfBasic hdag ((DagView.mk p c).liftModel M) VarEnv.empty)
    hR fun t ht => hprems t ht

/-- **Extended `.fullDtQuant` Soundness of `RawTseitinStepOk` (`<= std3`).** -/
public theorem rawTseitinStepOk_soundDt : StepRuleSoundDt RawTseitinStepOk := by
  intro p c allSorts allSyms allNodes step premTerms
  dsimp only
  intro _ _ hvt hsb _ _ _ hR M₀ _ hprems
  exact pureDag_rawTseitinStepOk_sound
    (pureDagEvalCtx_fullDtQuant hvt hsb ((DagView.mk p c).liftModelExt M₀) VarEnv.empty)
    hR fun t ht => (hprems t ht).2

/-! ## 3. Refutation of `RawDtQuantStepOk` on Quantifier-Free `nDt = 0` Problems -/

private theorem no_dt_mem_of_nDt_zero {p : Prob} (hwf : p.WellFramed) (hnDt : p.header.nDt = 0)
    {dts : Array DtDeclWire} (hdec : decodeDtTable? p.dt = some dts)
    {dw : DtDeclWire} (hmem : dw ∈ dts.toList) : False := by
  have hwfB : p.wellFramedB = true := hwf
  unfold Prob.wellFramedB at hwfB
  simp only [Bool.and_eq_true, beq_iff_eq] at hwfB
  have hdtSz : p.dt.size = 0 := by rw [hwfB.1.1.2, hnDt]; rfl
  have hdtEmpty : p.dt = #[] := Array.eq_empty_of_size_eq_zero hdtSz
  rw [hdtEmpty] at hdec
  have h0 : decodeDtTable? #[] = some #[] := rfl
  rw [h0, Option.some.injEq] at hdec
  subst hdec; cases hmem

private theorem no_dtCtorFound_of_nDt_zero {p : Prob} (hwf : p.WellFramed) (hnDt : p.header.nDt = 0)
    {sortId ctorSym : UInt32} {selOff : Nat} {cw : DtCtorWire}
    (h : RawDtCtorFound p sortId ctorSym selOff cw) : False := by
  rcases h with ⟨dts, hdec, dw, hm, _⟩
  exact no_dt_mem_of_nDt_zero hwf hnDt hdec hm

private theorem no_dtPairFound_of_nDt_zero {p : Prob} (hwf : p.WellFramed) (hnDt : p.header.nDt = 0)
    {sortId c1 c2 : UInt32} (h : RawDtPairFound p sortId c1 c2) : False := by
  rcases h with ⟨dts, hdec, dw, hm, _⟩
  exact no_dt_mem_of_nDt_zero hwf hnDt hdec hm

private theorem no_binder_of_qf {d : DagView} (hqf : d.QuantifierFree)
    {i : Nat} {nr : NodeRec} (hr : d.nodeRec? i = some nr)
    (hb : nr.op = NodeOp.forallOp.toUInt16 ∨ nr.op = NodeOp.existsOp.toUInt16) : False := by
  have hqfB : d.isQuantifierFreeB = true := hqf
  unfold DagView.isQuantifierFreeB at hqfB
  simp only [Bool.and_eq_true, List.all_eq_true] at hqfB
  have hmem : nr ∈ d.prob.nodes.toList ∨ nr ∈ d.cert.nodesX.toList := by
    unfold DagView.nodeRec? at hr
    by_cases hp : i < d.prob.nodes.size
    · simp only [hp, ↓reduceDIte, Option.some.injEq] at hr; subst hr
      exact Or.inl (Array.mem_toList_iff.mpr (Array.getElem_mem hp))
    · simp only [hp, ↓reduceDIte] at hr
      by_cases hc : i - d.prob.nodes.size < d.cert.nodesX.size
      · simp only [hc, ↓reduceDIte, Option.some.injEq] at hr; subst hr
        exact Or.inr (Array.mem_toList_iff.mpr (Array.getElem_mem hc))
      · simp [hc] at hr
  have hnb : isNonBinderRecB nr = true := hmem.elim (hqfB.1 nr) (hqfB.2 nr)
  unfold isNonBinderRecB at hnb
  rcases hb with hop | hop <;> (rw [hop] at hnb; cases hnb)

public theorem not_rawDtQuantStepOk_of_qf_noDt {p : Prob} {c : Cert}
    {step : StepRec} {premTerms : List TermId}
    (hwf : p.WellFramed) (hqf : ({ prob := p, cert := c } : DagView).QuantifierFree)
    (hnDt : p.header.nDt = 0) :
    ¬ RawDtQuantStepOk p c step premTerms := by
  rintro (⟨_, dts, dw, _, _, _, hdec, hmem, _⟩ |
          ⟨_, hcore⟩ |
          ⟨_, _, _, _, _, _, _, _, hge2, _, _, hstep⟩ |
          ⟨_, ⟨_, qnr, _, _, hqr, _, hop, _⟩ | ⟨_, _, _, _, qnr, _, _, _, _, hqr, _, hop, _⟩⟩ |
          ⟨_, _, _, _, _, qnr, _, _, _, _, hqr, _, hop, _⟩)
  · exact no_dt_mem_of_nDt_zero hwf hnDt hdec hmem
  · unfold DagDtCoreOk at hcore
    cases hopc : StepOp.ofUInt16? step.header.opc with
    | none => rw [hopc] at hcore; exact hcore
    | some op =>
      rw [hopc] at hcore
      cases op <;> try exact hcore
      · -- dtInjective
        rcases hcore with ⟨_, _, _, _, _, _, _, _, _, _, _, _,
          _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hfound, _⟩
        exact no_dtCtorFound_of_nDt_zero hwf hnDt hfound
      · -- dtClash
        rcases hcore with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hpair⟩
        exact no_dtPairFound_of_nDt_zero hwf hnDt hpair
      · -- dtCollapseSelector
        rcases hcore with ⟨_, _, _, _, _, _, _, _, _, _,
          _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hfound, _⟩
        exact no_dtCtorFound_of_nDt_zero hwf hnDt hfound
      · -- dtCollapseTester
        rcases hcore with ⟨isNeg, _, _, _, _, _, _, _, _, _, _, _, _, hif⟩
        cases isNeg
        · rcases hif with ⟨_, _, _, hfound⟩
          exact no_dtCtorFound_of_nDt_zero hwf hnDt hfound
        · exact no_dtPairFound_of_nDt_zero hwf hnDt hif.2
      · -- dtConsEq
        rcases hcore with ⟨_, _, _, _, _, _, _, _, _, _,
          _, _, _, _, _, _, _, _, _, _, hfound, _⟩
        exact no_dtCtorFound_of_nDt_zero hwf hnDt hfound
  · rcases hstep 0 (by omega) with ⟨_, _, _,
      _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hfound, _⟩
    exact no_dtCtorFound_of_nDt_zero hwf hnDt hfound
  · exact no_binder_of_qf hqf hqr (Or.inl hop)
  · exact no_binder_of_qf hqf hqr (Or.inl hop)
  · exact no_binder_of_qf hqf hqr (Or.inr hop)

#assert_std3 rawTseitinStepOk_sound
#assert_std3 rawTseitinStepOk_soundDt
#assert_std3 not_rawDtQuantStepOk_of_qf_noDt

end LeanQbe.T.Examples.Cpc.CheckCore.Proofs
