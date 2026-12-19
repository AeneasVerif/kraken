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
  · exact Nat.lt_add_right _ hp
  · simp only [hp, ↓reduceDIte] at h
    by_cases hc : i - d.prob.nodes.size < d.cert.nodesX.size
    · exact Nat.add_sub_of_le (Nat.le_of_not_lt hp) ▸ Nat.add_lt_add_left hc d.prob.nodes.size
    · simp only [hc, ↓reduceDIte] at h; cases h

private theorem bne_eq_false_eq {α : Type} [BEq α] [LawfulBEq α] {a b : α}
    (h : (a != b) = false) : a = b :=
  Classical.byContradiction fun hne => Bool.false_ne_true (h.symm.trans (bne_iff_ne.mpr hne))

private theorem arityCode_of_bne_false {ar want : ArityCode} (h : (ar != want) = false) :
    ar = want := by
  cases ar <;> cases want <;> first | rfl | cases h

private theorem foldLeft1_smtAnd_iff :
    ∀ (a : Prop) (ps : List Prop),
      foldLeft1 Core.smtAnd True (a :: ps) ↔ (a ∧ ∀ p ∈ ps, p)
  | _, [] => by unfold foldLeft1; exact ⟨fun ha => ⟨ha, fun _ h => nomatch h⟩, fun h => h.1⟩
  | a, b :: rest => by
    rw [foldLeft1, foldLeft1_smtAnd_iff (Core.smtAnd a b) rest]
    exact ⟨fun ⟨⟨ha, hb⟩, hrest⟩ => ⟨ha, fun p hp =>
        (List.mem_cons.mp hp).elim (fun h => h ▸ hb) (hrest p)⟩,
      fun ⟨ha, hall⟩ => ⟨⟨ha, hall b List.mem_cons_self⟩,
        fun p hp => hall p (List.mem_cons_of_mem _ hp)⟩⟩

private theorem foldLeft1_smtOr_iff :
    ∀ (a : Prop) (ps : List Prop),
      foldLeft1 Core.smtOr False (a :: ps) ↔ (a ∨ ∃ p ∈ ps, p)
  | _, [] => by unfold foldLeft1; exact ⟨Or.inl, fun h => h.elim id fun ⟨_, hm, _⟩ => nomatch hm⟩
  | a, b :: rest => by
    rw [foldLeft1, foldLeft1_smtOr_iff (Core.smtOr a b) rest]
    exact ⟨fun h => h.elim (fun hab => hab.elim Or.inl fun hb => Or.inr ⟨b, List.mem_cons_self, hb⟩)
        fun ⟨p, hp, hP⟩ => Or.inr ⟨p, List.mem_cons_of_mem _ hp, hP⟩,
      fun h => h.elim (fun ha => Or.inl (Or.inl ha)) fun ⟨p, hp, hP⟩ =>
        (List.mem_cons.mp hp).elim (fun heq => Or.inl (Or.inr (heq ▸ hP)))
          (fun htl => Or.inr ⟨p, htl, hP⟩)⟩

private theorem chk_bool1 {acc : Array ValidNodeInfo} {c : Nat} {s : SmtSort}
    (hc : c < acc.size) (h : checkOpTypingB acc .not [c] s = true) :
    acc[c].sort = .bool ∧ s = .bool := by
  change ([(if _ : c < acc.size then acc[c].sort else .bool)] == [.bool] && s == .bool) = true at h
  rw [dite_eq_left hc] at h
  have ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp h
  exact ⟨(List.cons.inj (beq_iff_eq.mp h1)).1, beq_iff_eq.mp h2⟩

private theorem chk_bool2 {acc : Array ValidNodeInfo} {op : NodeOp} {c0 c1 : Nat} {s : SmtSort}
    (hop : op = .and ∨ op = .or ∨ op = .implies ∨ op = .xor)
    (hc0 : c0 < acc.size) (hc1 : c1 < acc.size)
    (h : checkOpTypingB acc op [c0, c1] s = true) :
    acc[c0].sort = .bool ∧ acc[c1].sort = .bool ∧ s = .bool := by
  have fin (h1 : (true && (if _ : c0 < acc.size then acc[c0].sort else .bool) == .bool &&
      ((if _ : c1 < acc.size then acc[c1].sort else .bool) == .bool && true) &&
      s == .bool) = true) : acc[c0].sort = .bool ∧ acc[c1].sort = .bool ∧ s = .bool := by
    rw [dite_eq_left hc0, dite_eq_left hc1, Bool.true_and, Bool.and_true] at h1
    have ⟨h12, hs⟩ := (Bool.and_eq_true _ _).mp h1
    have ⟨hs0, hs1⟩ := (Bool.and_eq_true _ _).mp h12
    exact ⟨beq_iff_eq.mp hs0, beq_iff_eq.mp hs1, beq_iff_eq.mp hs⟩
  rcases hop with rfl | rfl | rfl | rfl
  · exact fin h
  · exact fin h
  · change ([(if _ : c0 < acc.size then acc[c0].sort else .bool),
      (if _ : c1 < acc.size then acc[c1].sort else .bool)] == [.bool, .bool] && s == .bool) = true
      at h
    rw [dite_eq_left hc0, dite_eq_left hc1] at h
    have ⟨hl, hs⟩ := (Bool.and_eq_true _ _).mp h
    have ⟨hs0, htl⟩ := List.cons.inj (beq_iff_eq.mp hl)
    exact ⟨hs0, (List.cons.inj htl).1, beq_iff_eq.mp hs⟩
  · exact fin h

private theorem chk_eq2 {acc : Array ValidNodeInfo} {c0 c1 : Nat} {s : SmtSort}
    (hc0 : c0 < acc.size) (hc1 : c1 < acc.size)
    (h : checkOpTypingB acc .eq [c0, c1] s = true) :
    acc[c1].sort = acc[c0].sort ∧ s = .bool := by
  change (((if _ : c1 < acc.size then acc[c1].sort else .bool) ==
      (if _ : c0 < acc.size then acc[c0].sort else .bool) && true) && s == .bool) = true at h
  rw [dite_eq_left hc0, dite_eq_left hc1, Bool.and_true] at h
  have ⟨heq, hs⟩ := (Bool.and_eq_true _ _).mp h
  exact ⟨beq_iff_eq.mp heq, beq_iff_eq.mp hs⟩

private theorem chk_ite3 {acc : Array ValidNodeInfo} {c t e : Nat}
    (hc : c < acc.size) (ht : t < acc.size) (he : e < acc.size)
    (h : checkOpTypingB acc .ite [c, t, e] .bool = true) :
    acc[c].sort = .bool ∧ acc[t].sort = .bool ∧ acc[e].sort = .bool := by
  change (match [(if _ : c < acc.size then acc[c].sort else .bool),
      (if _ : t < acc.size then acc[t].sort else .bool),
      (if _ : e < acc.size then acc[e].sort else .bool)] with
    | [.bool, s1, s2] => s1 == s2 && SmtSort.bool == s1 | _ => false) = true at h
  rw [dite_eq_left hc, dite_eq_left ht, dite_eq_left he] at h
  cases hsc : acc[c].sort <;> rw [hsc] at h <;> try cases h
  have ⟨h12, hbt⟩ := (Bool.and_eq_true _ _).mp h
  have hst : acc[t].sort = .bool := (beq_iff_eq.mp hbt).symm
  exact ⟨rfl, hst, (beq_iff_eq.mp h12).symm.trans hst⟩

private theorem chk_boolNary_sort {acc : Array ValidNodeInfo} {op : NodeOp} {cs : List Nat}
    {s : SmtSort} (hop : op = .and ∨ op = .or)
    (h : checkOpTypingB acc op cs s = true) : s = .bool := by
  rcases hop with rfl | rfl
  · change ((decide (cs.length ≥ 2) && allEqSort .bool _ && s == .bool) = true) at h
    exact beq_iff_eq.mp ((Bool.and_eq_true _ _).mp h).2
  · change ((decide (cs.length ≥ 2) && allEqSort .bool _ && s == .bool) = true) at h
    exact beq_iff_eq.mp ((Bool.and_eq_true _ _).mp h).2

private theorem foldLeft1_two_loc {α : Type} (op : α → α → α) (u x y : α) :
    foldLeft1 op u [x, y] = op x y := by
  unfold foldLeft1; unfold foldLeft1; rfl

private theorem castDynList_bool2 (tm : TheoryModel) (p q : Prop) :
    castDynList? .bool [(⟨.bool, p⟩ : DynVal tm.R tm.U tm.D), ⟨.bool, q⟩] = some [p, q] := by
  change Option.bind (castDynVal? .bool (⟨.bool, p⟩ : DynVal tm.R tm.U tm.D)) (fun x =>
    Option.bind (Option.bind (castDynVal? .bool (⟨.bool, q⟩ : DynVal tm.R tm.U tm.D))
      (fun y => some [y])) (fun tl => some (x :: tl))) = _
  rw [castDynVal?_self, castDynVal?_self]; rfl

private theorem eval_bool_not (tm : TheoryModel) (s : SmtSort) (p : Prop) :
    evalTheoryOp? tm .not s [⟨.bool, p⟩] = some ⟨.bool, ¬ p⟩ := by
  have h : castDynList? .bool [(⟨.bool, p⟩ : DynVal tm.R tm.U tm.D)] = some [p] := by
    change Option.bind (castDynVal? .bool (⟨.bool, p⟩ : DynVal tm.R tm.U tm.D))
      (fun x => some [x]) = some [p]
    rw [castDynVal?_self]; rfl
  change @Option.casesOn _ (fun _ => Option (DynVal tm.R tm.U tm.D))
    (castDynList? .bool [(⟨.bool, p⟩ : DynVal tm.R tm.U tm.D)]) none
    (fun xs => @List.casesOn _ (fun _ => Option (DynVal tm.R tm.U tm.D)) xs none fun a tl =>
      @List.casesOn _ (fun _ => Option (DynVal tm.R tm.U tm.D)) tl
        (some (⟨.bool, Core.smtNot a⟩ : DynVal tm.R tm.U tm.D)) fun _ _ => none) = _
  rw [h]; rfl

private theorem eval_bool_bin (tm : TheoryModel) (s : SmtSort) {op : NodeOp}
    {f : Prop → Prop → Prop}
    (hdom : (op = .and ∧ f = Core.smtAnd) ∨ (op = .or ∧ f = Core.smtOr) ∨
      (op = .implies ∧ f = Core.smtImp) ∨ (op = .xor ∧ f = Core.smtXor)) (p q : Prop) :
    evalTheoryOp? tm op s [⟨.bool, p⟩, ⟨.bool, q⟩] = some ⟨.bool, f p q⟩ := by
  have hcd := castDynList_bool2 tm p q
  rcases hdom with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · change Option.bind (castDynList? .bool _)
      (fun ps => some (⟨.bool, foldLeft1 Core.smtAnd True ps⟩ : DynVal tm.R tm.U tm.D)) = _
    rw [hcd]; exact congrArg (fun r => some (⟨.bool, r⟩ : DynVal tm.R tm.U tm.D))
      (foldLeft1_two_loc Core.smtAnd True p q)
  · change Option.bind (castDynList? .bool _)
      (fun ps => some (⟨.bool, foldLeft1 Core.smtOr False ps⟩ : DynVal tm.R tm.U tm.D)) = _
    rw [hcd]; exact congrArg (fun r => some (⟨.bool, r⟩ : DynVal tm.R tm.U tm.D))
      (foldLeft1_two_loc Core.smtOr False p q)
  · change @Option.casesOn _ (fun _ => Option (DynVal tm.R tm.U tm.D))
      (castDynList? .bool [(⟨.bool, p⟩ : DynVal tm.R tm.U tm.D), ⟨.bool, q⟩]) none
      (fun xs => @List.casesOn _ (fun _ => Option (DynVal tm.R tm.U tm.D)) xs none fun a t1 =>
        @List.casesOn _ (fun _ => Option (DynVal tm.R tm.U tm.D)) t1 none fun b t2 =>
          @List.casesOn _ (fun _ => Option (DynVal tm.R tm.U tm.D)) t2
            (some (⟨.bool, Core.smtImp a b⟩ : DynVal tm.R tm.U tm.D)) fun _ _ => none) = _
    rw [hcd]
  · change Option.bind (castDynList? .bool _)
      (fun ps => some (⟨.bool, foldLeft1 Core.smtXor False ps⟩ : DynVal tm.R tm.U tm.D)) = _
    rw [hcd]; exact congrArg (fun r => some (⟨.bool, r⟩ : DynVal tm.R tm.U tm.D))
      (foldLeft1_two_loc Core.smtXor False p q)

private theorem eval_bool_eq (tm : TheoryModel) (s : SmtSort) (p q : Prop) :
    evalTheoryOp? tm .eq s [⟨.bool, p⟩, ⟨.bool, q⟩] = some ⟨.bool, p = q⟩ := by
  unfold evalTheoryOp?; dsimp only [Bind.bind, Option.bind]; rw [castDynList_bool2 tm p q]

private theorem eval_bool_ite (tm : TheoryModel) (s : SmtSort) (c t e : Prop) :
    evalTheoryOp? tm .ite s [⟨.bool, c⟩, ⟨.bool, t⟩, ⟨.bool, e⟩] =
      some ⟨.bool, Core.smtIte c t e⟩ := by
  change Option.bind (castDynVal? .bool (⟨.bool, c⟩ : DynVal tm.R tm.U tm.D)) (fun vc =>
    Option.bind (castDynVal? .bool (⟨.bool, e⟩ : DynVal tm.R tm.U tm.D)) (fun ve =>
      some (⟨.bool, Core.smtIte vc t ve⟩ : DynVal tm.R tm.U tm.D))) = _
  rw [castDynVal?_self, castDynVal?_self]; rfl

section PureBool
variable {d : DagView} {tm : TheoryModel} {ev : Nat → DynVal tm.R tm.U tm.D} {holds : Nat → Prop}

public theorem pureDag_holds_not (hctx : PureDagEvalCtx d tm ev holds) {i : Nat} {nr : NodeRec}
    (hr : d.nodeRec? i = some nr) (har : nr.ar = .inline1) (hop : nr.op = NodeOp.not.toUInt16) :
    i < d.nNodes ∧ nr.a0.toNat < d.nNodes ∧ d.nodeSortExt i = .bool ∧
      d.nodeSortExt nr.a0.toNat = .bool ∧ (holds i ↔ ¬ holds nr.a0.toNat) := by
  have hi := nodeRec?_some_lt hr
  have hopS : NodeOp.ofUInt16? nr.op = some .not := by rw [hop]; rfl
  rcases pureDag_in1_spec hctx hi hr har hopS with ⟨hc0, pref, hsz, hprefS, hty⟩
  have hc0P : nr.a0.toNat < pref.size := hsz.symm ▸ hc0
  have ⟨ht0, htI⟩ := chk_bool1 hc0P hty
  have hs0 : d.nodeSortExt nr.a0.toNat = .bool := (hprefS _ hc0P).symm.trans ht0
  have ha0Lt : nr.a0.toNat < d.nNodes := Nat.lt_trans hc0 hi
  have hev := hctx.in1Eq i hi nr .not ⟨.bool, ¬ holds nr.a0.toNat⟩ hr har hopS rfl hc0
    (by rw [pureDag_ev_bool hctx ha0Lt hs0]; exact eval_bool_not tm _ _)
  exact ⟨hi, ha0Lt, htI, hs0, (hctx.holdsEq i hi).trans (by rw [hev]; rfl)⟩

public theorem pureDag_unwrapNot_holds (hctx : PureDagEvalCtx d tm ev holds)
    {i : Nat} {a : UInt32} (hu : dagUnwrapNot? d i = some a) :
    i < d.nNodes ∧ a.toNat < d.nNodes ∧ d.nodeSortExt i = .bool ∧
      d.nodeSortExt a.toNat = .bool ∧ (holds i ↔ ¬ holds a.toNat) := by
  unfold dagUnwrapNot? at hu
  cases hr : d.nodeRec? i with
  | none => rw [hr] at hu; cases hu
  | some nr =>
    rw [hr] at hu
    by_cases hcond : (nr.ar == .inline1 && nr.op == NodeOp.not.toUInt16) = true
    · simp only [hcond, ↓reduceIte, Option.some.injEq] at hu
      have ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp hcond
      subst hu
      exact pureDag_holds_not hctx hr ((arityCode_beq_iff _ _).mp h1) (beq_iff_eq.mp h2)
    · simp only [hcond] at hu; cases hu

private theorem pureDag_matchNot_holds (hctx : PureDagEvalCtx d tm ev holds)
    {i : Nat} {a : UInt32} (hm : dagMatchNotB d i a = true) :
    holds i ↔ ¬ holds a.toNat := by
  unfold dagMatchNotB at hm
  cases hu : dagUnwrapNot? d i with
  | none => rw [hu] at hm; cases hm
  | some inner =>
    rw [hu] at hm
    have ⟨_, heq⟩ := (Bool.and_eq_true _ _).mp hm
    rw [← beq_iff_eq.mp heq]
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
  have hop4 : op = .and ∨ op = .or ∨ op = .implies ∨ op = .xor := by
    rcases hdom with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))
  rcases pureDag_in2_spec hctx hi hr har hopS hnT with ⟨hc0, hc1, pref, hsz, hprefS, hty⟩
  have hc0P : nr.a0.toNat < pref.size := hsz.symm ▸ hc0
  have hc1P : nr.a1.toNat < pref.size := hsz.symm ▸ hc1
  have ⟨ht0, ht1, htI⟩ := chk_bool2 hop4 hc0P hc1P hty
  have hs0 : d.nodeSortExt nr.a0.toNat = .bool := (hprefS _ hc0P).symm.trans ht0
  have hs1 : d.nodeSortExt nr.a1.toNat = .bool := (hprefS _ hc1P).symm.trans ht1
  have ha0Lt : nr.a0.toNat < d.nNodes := Nat.lt_trans hc0 hi
  have ha1Lt : nr.a1.toNat < d.nNodes := Nat.lt_trans hc1 hi
  have hni : isIndexedPureOp op = false := by
    rcases hdom with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> rfl
  have hev := hctx.in2Eq i hi nr op ⟨.bool, f (holds nr.a0.toNat) (holds nr.a1.toNat)⟩
    hr har hopS hnT hni hc0 hc1
    (by rw [pureDag_ev_bool hctx ha0Lt hs0, pureDag_ev_bool hctx ha1Lt hs1]
        exact eval_bool_bin tm _ hdom _ _)
  exact ⟨hi, ha0Lt, ha1Lt, htI, hs0, hs1, (hctx.holdsEq i hi).trans (by rw [hev]; rfl)⟩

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
    | none => rw [hr] at hb; cases hb
    | some _ => exact nodeRec?_some_lt hr
  have hnT : op ≠ .dtTester := by
    rcases hdom with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide
  have hnU : op ≠ .dtUpdater := by
    rcases hdom with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide
  have hnb : isBinderNodeOp op = false := by
    rcases hdom with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> rfl
  rcases subBinChildren?_inv hctx hi hnT hnU hnb hb with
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
  rcases pureDag_in2_spec hctx hi hr har hopS (by decide) with ⟨hc0, hc1, pref, hsz, hprefS, hty⟩
  have hc0P : nr.a0.toNat < pref.size := hsz.symm ▸ hc0
  have hc1P : nr.a1.toNat < pref.size := hsz.symm ▸ hc1
  have ⟨heqS, _⟩ := chk_eq2 hc0P hc1P hty
  have hs1 : d.nodeSortExt nr.a1.toNat = .bool :=
    (hprefS _ hc1P).symm.trans (heqS.trans ((hprefS _ hc0P).trans hs0))
  have hev := hctx.in2Eq i hi nr .eq ⟨.bool, holds nr.a0.toNat = holds nr.a1.toNat⟩
    hr har hopS (by decide) rfl hc0 hc1
    (by rw [pureDag_ev_bool hctx (Nat.lt_trans hc0 hi) hs0,
            pureDag_ev_bool hctx (Nat.lt_trans hc1 hi) hs1]
        exact eval_bool_eq tm _ _ _)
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
    ⟨_, pref, cs, hsz, hprefS, hex, hty⟩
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
  have hcLt := hmemBnd c.toNat (hcsEq ▸ List.mem_cons_self)
  have htLt := hmemBnd t.toNat (hcsEq ▸ List.mem_cons_of_mem _ List.mem_cons_self)
  have heLt := hmemBnd e.toNat
    (hcsEq ▸ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  rw [hcsEq, hsI] at hty
  have ⟨htC, htT, htE⟩ := chk_ite3 (hsz.symm ▸ hcLt) (hsz.symm ▸ htLt) (hsz.symm ▸ heLt) hty
  have hsC := (hprefS _ (hsz.symm ▸ hcLt)).symm.trans htC
  have hsT := (hprefS _ (hsz.symm ▸ htLt)).symm.trans htT
  have hsE := (hprefS _ (hsz.symm ▸ heLt)).symm.trans htE
  have hvals : (bcs.map fun x => ev x.1) =
      [⟨.bool, holds c.toNat⟩, ⟨.bool, holds t.toNat⟩, ⟨.bool, holds e.toNat⟩] := by
    rw [show (bcs.map fun x => ev x.1) = cs.map ev by rw [← hbMap, List.map_map]; rfl,
      hcsEq, List.map_cons, List.map_cons, List.map_cons, List.map_nil,
      pureDag_ev_bool hctx (Nat.lt_trans hcLt hi) hsC,
      pureDag_ev_bool hctx (Nat.lt_trans htLt hi) hsT,
      pureDag_ev_bool hctx (Nat.lt_trans heLt hi) hsE]
  have hev := hctx.poolEq i hi nr .ite bcs
    ⟨.bool, Core.smtIte (holds c.toNat) (holds t.toNat) (holds e.toNat)⟩
    hr har hopS (by decide) rfl rfl hbcs (by rw [hvals]; exact eval_bool_ite tm _ _ _ _)
  exact (hctx.holdsEq i hi).trans (by rw [hev]; rfl)

private theorem pureDag_pooled_bool_core (hctx : PureDagEvalCtx d tm ev holds)
    {i : Nat} {nr : NodeRec} {op : NodeOp} {f : Prop → Prop → Prop} {u : Prop}
    (hop2 : (op = .and ∧ f = Core.smtAnd ∧ u = True) ∨ (op = .or ∧ f = Core.smtOr ∧ u = False))
    (hr : d.nodeRec? i = some nr) (har : nr.ar = .pooled) (hop : nr.op = op.toUInt16) :
    i < d.nNodes ∧ d.nodeSortExt i = .bool ∧
      (∀ k < nr.a1.toNat, ∃ ck, (d.poolForNode i)[nr.a0.toNat + k]? = some ck ∧
        ck.toNat < i ∧ d.nodeSortExt ck.toNat = .bool) ∧
      ∃ cs : List Nat, 3 ≤ cs.length ∧ cs.length = nr.a1.toNat ∧
        (∀ k < nr.a1.toNat, ∃ ck, (d.poolForNode i)[nr.a0.toNat + k]? = some ck ∧
          cs[k]? = some ck.toNat) ∧ (holds i ↔ foldLeft1 f u (cs.map holds)) := by
  have hi := nodeRec?_some_lt hr
  have hopS : NodeOp.ofUInt16? nr.op = some op := by rw [hop]; exact NodeOp.ofUInt16?_toUInt16 op
  have hop4 : op = .and ∨ op = .or := hop2.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)
  have hnU : op ≠ .dtUpdater := by rcases hop4 with rfl | rfl <;> decide
  have hnb : isBinderNodeOp op = false := by rcases hop4 with rfl | rfl <;> rfl
  rcases pureDag_pooled_spec hctx hi hr har hopS hnU hnb with ⟨_, _, _, _, _, hex, hty⟩
  rcases extractPoolChildren?_map_range (d.poolForNode i) i nr.a1.toNat nr.a0.toNat hex
    with ⟨_, hmemBnd, hpoolGet0, _⟩
  have huni : ∃ cs : List Nat, 3 ≤ cs.length ∧ cs.length = nr.a1.toNat ∧
      (∀ c ∈ cs, d.nodeSortExt c = .bool) ∧ (∀ k < nr.a1.toNat, ∃ ck,
        (d.poolForNode i)[nr.a0.toNat + k]? = some ck ∧ cs[k]? = some ck.toNat) ∧
      (holds i ↔ foldLeft1 f u (cs.map holds)) := by
    rcases hop2 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · rcases pureDag_pooled_uniform hctx hi hr har hopS (by decide) rfl rfl .bool holds
        (fun _ hk hsk => pureDag_ev_bool hctx hk hsk) with ⟨cs, h3, hB, hpg, hcr, hp⟩
      have hev := hp ⟨.bool, foldLeft1 Core.smtAnd True (cs.map holds)⟩ (by
        change Option.bind (castDynList? .bool _) (fun ps =>
          some (⟨.bool, foldLeft1 Core.smtAnd True ps⟩ : DynVal tm.R tm.U tm.D)) = _
        rw [castDynList?_map_uniform .bool holds cs]; rfl)
      exact ⟨cs, h3, by rw [hcr, List.length_map, List.length_range], hB, hpg,
        (hctx.holdsEq i hi).trans (by rw [hev]; rfl)⟩
    · rcases pureDag_pooled_uniform hctx hi hr har hopS (by decide) rfl rfl .bool holds
        (fun _ hk hsk => pureDag_ev_bool hctx hk hsk) with ⟨cs, h3, hB, hpg, hcr, hp⟩
      have hev := hp ⟨.bool, foldLeft1 Core.smtOr False (cs.map holds)⟩ (by
        change Option.bind (castDynList? .bool _) (fun ps =>
          some (⟨.bool, foldLeft1 Core.smtOr False ps⟩ : DynVal tm.R tm.U tm.D)) = _
        rw [castDynList?_map_uniform .bool holds cs]; rfl)
      exact ⟨cs, h3, by rw [hcr, List.length_map, List.length_range], hB, hpg,
        (hctx.holdsEq i hi).trans (by rw [hev]; rfl)⟩
  rcases huni with ⟨cs, h3, hlen, hB, hpg, hiff⟩
  refine ⟨hi, chk_boolNary_sort hop4 hty, fun k hk => ?_, cs, h3, hlen, hpg, hiff⟩
  rcases hpg k hk with ⟨ck, hp, hc⟩; rcases hpoolGet0 k hk with ⟨ck0, hp0, hc0⟩
  rw [hp, Option.some.injEq] at hp0; subst hp0
  exact ⟨ck, hp, hmemBnd _ (List.mem_of_getElem? hc0), hB _ (List.mem_of_getElem? hc)⟩

public theorem pureDag_holds_pooled_and (hctx : PureDagEvalCtx d tm ev holds)
    {i : Nat} {nr : NodeRec} (hr : d.nodeRec? i = some nr)
    (har : nr.ar = .pooled) (hop : nr.op = NodeOp.and.toUInt16) :
    i < d.nNodes ∧ d.nodeSortExt i = .bool ∧
      (∀ k < nr.a1.toNat, ∃ ck, (d.poolForNode i)[nr.a0.toNat + k]? = some ck ∧
        ck.toNat < i ∧ d.nodeSortExt ck.toNat = .bool) ∧
      (holds i ↔ ∀ k < nr.a1.toNat, ∀ ck,
        (d.poolForNode i)[nr.a0.toNat + k]? = some ck → holds ck.toNat) := by
  rcases pureDag_pooled_bool_core hctx (Or.inl ⟨rfl, rfl, rfl⟩) hr har hop with
    ⟨hi, hsI, hch, cs, hlen3, hlen, hpg, hiff⟩
  refine ⟨hi, hsI, hch, hiff.trans ?_⟩
  cases hcs : cs with
  | nil => rw [hcs] at hlen3; cases hlen3
  | cons c0 crest =>
    rw [List.map_cons, foldLeft1_smtAnd_iff]
    refine ⟨fun ⟨hc0, hrest⟩ k hk ck hck => ?_, fun hall => ?_⟩
    · rcases hpg k hk with ⟨ck', hp', hc'⟩; rw [hck, Option.some.injEq] at hp'; subst hp'
      rcases List.mem_cons.mp (hcs ▸ List.mem_of_getElem? hc') with rfl | htl
      · exact hc0
      · exact hrest _ (List.mem_map.mpr ⟨ck.toNat, htl, rfl⟩)
    · have hmemAll : ∀ c ∈ c0 :: crest, holds c := fun c hcM => by
        rcases List.mem_iff_getElem.mp (hcs.symm ▸ hcM) with ⟨k, hk, rfl⟩
        rcases hpg k (hlen ▸ hk) with ⟨ck, hp, hc'⟩
        rw [List.getElem?_eq_getElem hk, Option.some.injEq] at hc'
        exact hc' ▸ hall k (hlen ▸ hk) ck hp
      exact ⟨hmemAll c0 List.mem_cons_self, fun p hp => by
        rcases List.mem_map.mp hp with ⟨c, hcM, rfl⟩; exact hmemAll c (List.mem_cons_of_mem _ hcM)⟩

public theorem pureDag_holds_pooled_or (hctx : PureDagEvalCtx d tm ev holds)
    {i : Nat} {nr : NodeRec} (hr : d.nodeRec? i = some nr)
    (har : nr.ar = .pooled) (hop : nr.op = NodeOp.or.toUInt16) :
    i < d.nNodes ∧ d.nodeSortExt i = .bool ∧
      (∀ k < nr.a1.toNat, ∃ ck, (d.poolForNode i)[nr.a0.toNat + k]? = some ck ∧
        ck.toNat < i ∧ d.nodeSortExt ck.toNat = .bool) ∧
      (holds i ↔ ∃ k < nr.a1.toNat, ∃ ck,
        (d.poolForNode i)[nr.a0.toNat + k]? = some ck ∧ holds ck.toNat) := by
  rcases pureDag_pooled_bool_core hctx (Or.inr ⟨rfl, rfl, rfl⟩) hr har hop with
    ⟨hi, hsI, hch, cs, hlen3, hlen, hpg, hiff⟩
  refine ⟨hi, hsI, hch, hiff.trans ?_⟩
  cases hcs : cs with
  | nil => rw [hcs] at hlen3; cases hlen3
  | cons c0 crest =>
    rw [List.map_cons, foldLeft1_smtOr_iff]
    refine ⟨fun h => ?_, fun ⟨k, hk, ck, hp, hH⟩ => ?_⟩
    · have ⟨c, hcM, hH⟩ : ∃ c ∈ c0 :: crest, holds c := h.elim
        (fun hc0 => ⟨c0, List.mem_cons_self, hc0⟩) fun ⟨p, hp, hP⟩ => by
          rcases List.mem_map.mp hp with ⟨c, hcM, rfl⟩; exact ⟨c, List.mem_cons_of_mem _ hcM, hP⟩
      rcases List.mem_iff_getElem.mp (hcs.symm ▸ hcM) with ⟨k, hk, rfl⟩
      rcases hpg k (hlen ▸ hk) with ⟨ck, hp, hc'⟩
      rw [List.getElem?_eq_getElem hk, Option.some.injEq] at hc'
      exact ⟨k, hlen ▸ hk, ck, hp, hc' ▸ hH⟩
    · rcases hpg k hk with ⟨ck', hp', hc'⟩; rw [hp, Option.some.injEq] at hp'; subst hp'
      rcases List.mem_cons.mp (hcs ▸ List.mem_of_getElem? hc') with rfl | htl
      · exact Or.inl hH
      · exact Or.inr ⟨holds ck.toNat, List.mem_map.mpr ⟨ck.toNat, htl, rfl⟩, hH⟩

/-! ## 2. Unified 21-Rule Tseitin CNF Soundness (`0x0040..0x0054`) -/

private theorem dagChildInOpB_elim {i : Nat} {opC : UInt16} {c : UInt32}
    (hc : dagChildInOpB d i opC c = true) :
    ∃ nr, d.nodeRec? i = some nr ∧ nr.op = opC ∧
      ((nr.ar = .inline2 ∧ (nr.a0 = c ∨ nr.a1 = c)) ∨
       (nr.ar = .pooled ∧ ∃ k < nr.a1.toNat, (d.poolForNode i)[nr.a0.toNat + k]? = some c)) := by
  unfold dagChildInOpB at hc
  cases hr : d.nodeRec? i with
  | none => rw [hr] at hc; cases hc
  | some nr =>
    have hc' := hc; rw [hr] at hc'; dsimp only at hc'
    cases hop : (nr.op != opC) with
    | true => rw [hop] at hc'; cases hc'
    | false =>
      rw [hop] at hc'; simp only [Bool.false_eq_true, ↓reduceIte] at hc'
      have hopEq : nr.op = opC := bne_eq_false_eq hop
      cases har2 : (nr.ar == .inline2) with
      | true =>
        rw [har2] at hc'; simp only [↓reduceIte, Bool.or_eq_true, beq_iff_eq] at hc'
        exact ⟨nr, rfl, hopEq, Or.inl ⟨(arityCode_beq_iff _ _).mp har2, hc'⟩⟩
      | false =>
        rw [har2] at hc'; simp only [Bool.false_eq_true, ↓reduceIte] at hc'
        cases harP : (nr.ar == .pooled) with
        | true =>
          rw [harP] at hc'
          simp only [↓reduceIte, List.any_eq_true, List.mem_range, beq_iff_eq] at hc'
          exact ⟨nr, rfl, hopEq, Or.inr ⟨(arityCode_beq_iff _ _).mp harP, hc'⟩⟩
        | false => rw [harP] at hc'; cases hc'

private theorem pureDag_childInAnd (hctx : PureDagEvalCtx d tm ev holds)
    {a : Nat} {c : UInt32} (hc : dagChildInOpB d a NodeOp.and.toUInt16 c = true) :
    holds a → holds c.toNat := by
  rcases dagChildInOpB_elim hc with ⟨nr, hr, hopEq, ⟨har2, heq⟩ | ⟨harP, k, hk, hpk⟩⟩
  · have hbin := (pureDag_holds_binBool hctx (Or.inl ⟨rfl, rfl⟩) hr har2 hopEq).2.2.2.2.2.2
    exact fun ha => heq.elim (fun h => h ▸ (hbin.mp ha).1) (fun h => h ▸ (hbin.mp ha).2)
  · exact fun ha => (pureDag_holds_pooled_and hctx hr harP hopEq).2.2.2.mp ha k hk c hpk

private theorem pureDag_childInOr (hctx : PureDagEvalCtx d tm ev holds)
    {o : Nat} {c : UInt32} (hc : dagChildInOpB d o NodeOp.or.toUInt16 c = true) :
    holds c.toNat → holds o := by
  rcases dagChildInOpB_elim hc with ⟨nr, hr, hopEq, ⟨har2, heq⟩ | ⟨harP, k, hk, hpk⟩⟩
  · have hbin := (pureDag_holds_binBool hctx (Or.inr (Or.inl ⟨rfl, rfl⟩)) hr har2 hopEq).2.2.2.2.2.2
    exact fun hcH => hbin.mpr (heq.elim (fun h => Or.inl (h ▸ hcH)) (fun h => Or.inr (h ▸ hcH)))
  · exact fun hcH => (pureDag_holds_pooled_or hctx hr harP hopEq).2.2.2.mpr ⟨k, hk, c, hpk, hcH⟩

private theorem unwrapNot_match (hctx : PureDagEvalCtx d tm ev holds) {i : Nat}
    {k : UInt32 → Bool}
    (h : (match dagUnwrapNot? d i with | some f => k f | none => false) = true) :
    ∃ f, k f = true ∧ d.nodeSortExt f.toNat = .bool ∧ (holds i ↔ ¬ holds f.toNat) := by
  cases hu : dagUnwrapNot? d i with
  | none => rw [hu] at h; cases h
  | some f =>
    rw [hu] at h; have huH := pureDag_unwrapNot_holds hctx hu
    exact ⟨f, h, huH.2.2.2.1, huH.2.2.2.2⟩

private theorem pureDag_tseitin2Lit_sound (hctx : PureDagEvalCtx d tm ev holds)
    {opc : UInt16} {l0 l1 : UInt32} (h : dagTseitin2LitB d opc l0 l1 = true) :
    holds l0.toNat ∨ holds l1.toNat := by
  cases hopc : StepOp.ofUInt16? opc with
  | none => unfold dagTseitin2LitB at h; rw [hopc] at h; cases h
  | some op =>
    rw [(StepOp.toUInt16_of_ofUInt16? hopc).symm] at h
    refine StepOpTag.casesOn (motive := fun (op : StepOp) =>
      dagTseitin2LitB d op.toUInt16 l0 l1 = true → holds l0.toNat ∨ holds l1.toNat) op
      (fun s hi lo => ?_)
      (fun _ _ h => by unfold dagTseitin2LitB at h; rw [StepOp.ofUInt16?_toUInt16] at h; cases h)
      (fun h => by cases h) h
    cases s
    · cases hi <;>
        try (intro h; unfold dagTseitin2LitB at h; rw [StepOp.ofUInt16?_toUInt16] at h; cases h)
      · cases lo <;> try (intro h; cases h)
        · intro h; unfold dagTseitin2LitB at h; rw [StepOp.ofUInt16?_toUInt16] at h
          rcases unwrapNot_match hctx h with ⟨a, ha, _, hnot⟩
          rw [hnot]; have ⟨_, hc⟩ := (Bool.and_eq_true _ _).mp ha
          exact (Classical.em (holds a.toNat)).elim
            (fun ha => Or.inr (pureDag_childInAnd hctx hc ha)) Or.inl
        · intro h; unfold dagTseitin2LitB at h; rw [StepOp.ofUInt16?_toUInt16] at h
          rcases unwrapNot_match hctx h with ⟨p, hp, _, hnot⟩
          rw [hnot]; have ⟨_, hc⟩ := (Bool.and_eq_true _ _).mp hp
          exact (Classical.em (holds p.toNat)).elim
            (fun hp => Or.inl (pureDag_childInOr hctx hc hp)) Or.inr
      · cases lo <;> try (intro h; cases h)
        · intro h; unfold dagTseitin2LitB at h; rw [StepOp.ofUInt16?_toUInt16] at h
          cases hr : d.nodeRec? l0.toNat with
          | none => rw [hr] at h; cases h
          | some nr =>
            rw [hr] at h; dsimp only at h; simp only [Bool.and_eq_true, beq_iff_eq] at h
            rw [← h.2, (pureDag_holds_binBool hctx (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))) hr
              ((arityCode_beq_iff _ _).mp h.1.1) h.1.2).2.2.2.2.2.2]
            exact tseitin_rule_prop_valid .cnfImpliesNeg1 rfl [] _ _ True
        · intro h; unfold dagTseitin2LitB at h; rw [StepOp.ofUInt16?_toUInt16] at h
          cases hr : d.nodeRec? l0.toNat with
          | none => rw [hr] at h; cases h
          | some nr =>
            rw [hr] at h; dsimp only at h; simp only [Bool.and_eq_true, beq_iff_eq] at h
            rw [(pureDag_holds_binBool hctx (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))) hr
              ((arityCode_beq_iff _ _).mp h.1.1) h.1.2).2.2.2.2.2.2,
              pureDag_matchNot_holds hctx h.2]
            exact tseitin_rule_prop_valid .cnfImpliesNeg2 rfl [] _ _ True
    · intro h; unfold dagTseitin2LitB at h; rw [StepOp.ofUInt16?_toUInt16] at h; cases h

private theorem unpack_eq_bool (hctx : PureDagEvalCtx d tm ev holds) {f : UInt32}
    {k : NodeRec → Bool}
    (hm : (f != noneId && match d.nodeRec? f.toNat with
      | some nr => nr.ar == .inline2 && nr.op == NodeOp.eq.toUInt16 &&
          d.nodeSortExt nr.a0.toNat == .bool && k nr
      | none => false) = true) :
    ∃ nr, k nr = true ∧ (holds f.toNat ↔ (holds nr.a0.toNat = holds nr.a1.toNat)) := by
  have ⟨_, hm⟩ := (Bool.and_eq_true _ _).mp hm
  cases hr : d.nodeRec? f.toNat with
  | none => rw [hr] at hm; cases hm
  | some nr =>
    rw [hr] at hm; simp only [Bool.and_eq_true, beq_iff_eq] at hm
    exact ⟨nr, hm.2, pureDag_holds_eq_bool hctx hr
      ((arityCode_beq_iff _ _).mp hm.1.1.1) hm.1.1.2 hm.1.2⟩

private theorem unpack_ite_bool (hctx : PureDagEvalCtx d tm ev holds) {f : UInt32}
    (hsf : d.nodeSortExt f.toNat = .bool) {k : UInt32 → UInt32 → UInt32 → Bool}
    (hm : (f != noneId && match d.nodeRec? f.toNat with
      | some nr =>
        if nr.ar == .pooled && nr.op == NodeOp.ite.toUInt16 && nr.a1 == 3 then
          match (d.poolForNode f.toNat)[nr.a0.toNat]?,
                (d.poolForNode f.toNat)[nr.a0.toNat + 1]?,
                (d.poolForNode f.toNat)[nr.a0.toNat + 2]? with
          | some c, some t, some e => k c t e | _, _, _ => false
        else false
      | none => false) = true) :
    ∃ c t e, k c t e = true ∧
      (holds f.toNat ↔ Core.smtIte (holds c.toNat) (holds t.toNat) (holds e.toNat)) := by
  have ⟨_, hm⟩ := (Bool.and_eq_true _ _).mp hm
  cases hr : d.nodeRec? f.toNat with
  | none => rw [hr] at hm; cases hm
  | some nr =>
    rw [hr] at hm
    by_cases hcnd : ((nr.ar == .pooled && nr.op == NodeOp.ite.toUInt16) && nr.a1 == 3) = true
    · simp only [hcnd, ↓reduceIte] at hm; simp only [Bool.and_eq_true, beq_iff_eq] at hcnd
      cases hcP : (d.poolForNode f.toNat)[nr.a0.toNat]? with
      | none => rw [hcP] at hm; cases hm
      | some c =>
        cases htP : (d.poolForNode f.toNat)[nr.a0.toNat + 1]? with
        | none => rw [hcP, htP] at hm; cases hm
        | some t =>
          cases heP : (d.poolForNode f.toNat)[nr.a0.toNat + 2]? with
          | none => rw [hcP, htP, heP] at hm; cases hm
          | some e =>
            rw [hcP, htP, heP] at hm
            exact ⟨c, t, e, hm, pureDag_holds_ite_bool hctx hr
              ((arityCode_beq_iff _ _).mp hcnd.1.1) hcnd.1.2 hcnd.2 hcP htP heP hsf⟩
    · simp only [hcnd] at hm; cases hm

private theorem pureDag_tseitin3Lit_equiv (hctx : PureDagEvalCtx d tm ev holds)
    {op : StepOp} {l0 l1 l2 : UInt32}
    (hdom : op = .cnfEquivPos1 ∨ op = .cnfEquivPos2 ∨ op = .cnfEquivNeg1 ∨ op = .cnfEquivNeg2)
    (h : dagTseitin3LitB d op.toUInt16 l0 l1 l2 = true) :
    holds l0.toNat ∨ holds l1.toNat ∨ holds l2.toNat := by
  unfold dagTseitin3LitB at h; rw [StepOp.ofUInt16?_toUInt16] at h
  rcases hdom with rfl | rfl | rfl | rfl
  · dsimp only [StepOp.toUInt16] at h
    simp only [show (71 : UInt16) ≤ 72 by decide, ↓reduceIte] at h
    rcases unwrapNot_match hctx h with ⟨_, hf, _, hnot⟩
    rcases unpack_eq_bool hctx hf with ⟨_, hk, hiff⟩
    simp only [↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hk
    rw [hnot, hiff, hk.1, pureDag_matchNot_holds hctx hk.2]
    exact tseitin_rule_prop_valid .cnfEquivPos1 rfl [] _ _ True
  · dsimp only [StepOp.toUInt16] at h
    simp only [show (72 : UInt16) ≤ 72 by decide, ↓reduceIte] at h
    rcases unwrapNot_match hctx h with ⟨_, hf, _, hnot⟩
    rcases unpack_eq_bool hctx hf with ⟨_, hk, hiff⟩
    simp only [show ((72 : UInt16) == 71) = false by decide, Bool.false_eq_true, ↓reduceIte,
      Bool.and_eq_true, beq_iff_eq] at hk
    rw [hnot, hiff, hk.1, pureDag_matchNot_holds hctx hk.2]
    exact tseitin_rule_prop_valid .cnfEquivPos2 rfl [] _ _ True
  · dsimp only [StepOp.toUInt16] at h
    simp only [show ¬ (73 : UInt16) ≤ 72 by decide, ↓reduceIte] at h
    rcases unpack_eq_bool hctx h with ⟨_, hk, hiff⟩
    simp only [show ((73 : UInt16) == 71) = false by decide,
      show ((73 : UInt16) == 72) = false by decide,
      Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hk
    rw [hiff, hk.1, hk.2]; exact tseitin_rule_prop_valid .cnfEquivNeg1 rfl [] _ _ True
  · dsimp only [StepOp.toUInt16] at h
    simp only [show ¬ (74 : UInt16) ≤ 72 by decide, ↓reduceIte] at h
    rcases unpack_eq_bool hctx h with ⟨_, hk, hiff⟩
    simp only [show ((74 : UInt16) == 71) = false by decide,
      show ((74 : UInt16) == 72) = false by decide, show ((74 : UInt16) == 73) = false by decide,
      Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hk
    rw [hiff, pureDag_matchNot_holds hctx hk.1, pureDag_matchNot_holds hctx hk.2]
    exact tseitin_rule_prop_valid .cnfEquivNeg2 rfl [] _ _ True

private theorem unpack_xor_bool (hctx : PureDagEvalCtx d tm ev holds) {f : UInt32}
    {k : UInt32 → UInt32 → Bool}
    (hm : (f != noneId && match dagBinChildren? d f.toNat NodeOp.xor.toUInt16 with
      | some (p, q) => k p q | none => false) = true) :
    ∃ p q, k p q = true ∧ (holds f.toNat ↔ Core.smtXor (holds p.toNat) (holds q.toNat)) := by
  have ⟨_, hm⟩ := (Bool.and_eq_true _ _).mp hm
  cases hb : dagBinChildren? d f.toNat NodeOp.xor.toUInt16 with
  | none => rw [hb] at hm; cases hm
  | some pq =>
    rcases pq with ⟨p, q⟩; rw [hb] at hm
    exact ⟨p, q, hm, (pureDag_binChildren_bool hctx
      (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))) hb).2.2.2.2.2.2⟩

private theorem pureDag_tseitin3Lit_xor (hctx : PureDagEvalCtx d tm ev holds)
    {op : StepOp} {l0 l1 l2 : UInt32}
    (hdom : op = .cnfXorPos1 ∨ op = .cnfXorPos2 ∨ op = .cnfXorNeg1 ∨ op = .cnfXorNeg2)
    (h : dagTseitin3LitB d op.toUInt16 l0 l1 l2 = true) :
    holds l0.toNat ∨ holds l1.toNat ∨ holds l2.toNat := by
  unfold dagTseitin3LitB at h; rw [StepOp.ofUInt16?_toUInt16] at h
  rcases hdom with rfl | rfl | rfl | rfl
  · dsimp only [StepOp.toUInt16] at h
    simp only [show (75 : UInt16) ≤ 76 by decide, ↓reduceIte] at h
    rcases unwrapNot_match hctx h with ⟨_, hf, _, hnot⟩
    rcases unpack_xor_bool hctx hf with ⟨_, _, hk, hiff⟩
    simp only [↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hk
    rw [hnot, hiff, hk.1, hk.2]; exact tseitin_rule_prop_valid .cnfXorPos1 rfl [] _ _ True
  · dsimp only [StepOp.toUInt16] at h
    simp only [show (76 : UInt16) ≤ 76 by decide, ↓reduceIte] at h
    rcases unwrapNot_match hctx h with ⟨_, hf, _, hnot⟩
    rcases unpack_xor_bool hctx hf with ⟨_, _, hk, hiff⟩
    simp only [show ((76 : UInt16) == 75) = false by decide,
      show ((76 : UInt16) == 76) = true by decide,
      Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hk
    rw [hnot, hiff, pureDag_matchNot_holds hctx hk.1, pureDag_matchNot_holds hctx hk.2]
    exact tseitin_rule_prop_valid .cnfXorPos2 rfl [] _ _ True
  · dsimp only [StepOp.toUInt16] at h
    simp only [show ¬ (77 : UInt16) ≤ 76 by decide, ↓reduceIte] at h
    rcases unpack_xor_bool hctx h with ⟨_, _, hk, hiff⟩
    simp only [show ((77 : UInt16) == 75) = false by decide,
      show ((77 : UInt16) == 76) = false by decide,
      Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hk
    rw [hiff, hk.1, pureDag_matchNot_holds hctx hk.2]
    exact tseitin_rule_prop_valid .cnfXorNeg1 rfl [] _ _ True
  · dsimp only [StepOp.toUInt16] at h
    simp only [show ¬ (78 : UInt16) ≤ 76 by decide, ↓reduceIte] at h
    rcases unpack_xor_bool hctx h with ⟨_, _, hk, hiff⟩
    simp only [show ((78 : UInt16) == 75) = false by decide,
      show ((78 : UInt16) == 76) = false by decide, show ((78 : UInt16) == 77) = false by decide,
      Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hk
    rw [hiff, hk.1, pureDag_matchNot_holds hctx hk.2]
    exact tseitin_rule_prop_valid .cnfXorNeg2 rfl [] _ _ True

private theorem pureDag_tseitin3Lit_ite (hctx : PureDagEvalCtx d tm ev holds)
    {op : StepOp} {l0 l1 l2 : UInt32} (hs0 : d.nodeSortExt l0.toNat = .bool)
    (hdom : op = .cnfItePos1 ∨ op = .cnfItePos2 ∨ op = .cnfItePos3 ∨
      op = .cnfIteNeg1 ∨ op = .cnfIteNeg2 ∨ op = .cnfIteNeg3)
    (h : dagTseitin3LitB d op.toUInt16 l0 l1 l2 = true) :
    holds l0.toNat ∨ holds l1.toNat ∨ holds l2.toNat := by
  unfold dagTseitin3LitB at h; rw [StepOp.ofUInt16?_toUInt16] at h
  rcases hdom with rfl | rfl | rfl | rfl | rfl | rfl
  · dsimp only [StepOp.toUInt16] at h
    simp only [show (79 : UInt16) ≤ 81 by decide, ↓reduceIte] at h
    rcases unwrapNot_match hctx h with ⟨_, hf, hsf, hnot⟩
    rcases unpack_ite_bool hctx hsf hf with ⟨_, _, _, hk, hiff⟩
    simp only [↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hk
    rw [hnot, hiff, hk.1, pureDag_matchNot_holds hctx hk.2]
    exact tseitin_rule_prop_valid .cnfItePos1 rfl [] _ _ _
  · dsimp only [StepOp.toUInt16] at h
    simp only [show (80 : UInt16) ≤ 81 by decide, ↓reduceIte] at h
    rcases unwrapNot_match hctx h with ⟨_, hf, hsf, hnot⟩
    rcases unpack_ite_bool hctx hsf hf with ⟨_, _, _, hk, hiff⟩
    simp only [show ((80 : UInt16) == 79) = false by decide, Bool.false_eq_true, ↓reduceIte,
      Bool.and_eq_true, beq_iff_eq] at hk
    rw [hnot, hiff, hk.1, hk.2]; exact tseitin_rule_prop_valid .cnfItePos2 rfl [] _ _ _
  · dsimp only [StepOp.toUInt16] at h
    simp only [show (81 : UInt16) ≤ 81 by decide, ↓reduceIte] at h
    rcases unwrapNot_match hctx h with ⟨_, hf, hsf, hnot⟩
    rcases unpack_ite_bool hctx hsf hf with ⟨_, _, _, hk, hiff⟩
    simp only [show ((81 : UInt16) == 79) = false by decide,
      show ((81 : UInt16) == 80) = false by decide,
      Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hk
    rw [hnot, hiff, hk.1, hk.2]; exact tseitin_rule_prop_valid .cnfItePos3 rfl [] _ _ _
  · dsimp only [StepOp.toUInt16] at h
    simp only [show ¬ (82 : UInt16) ≤ 81 by decide, ↓reduceIte] at h
    rcases unpack_ite_bool hctx hs0 h with ⟨_, _, _, hk, hiff⟩
    simp only [show ((82 : UInt16) == 79) = false by decide,
      show ((82 : UInt16) == 80) = false by decide, show ((82 : UInt16) == 81) = false by decide,
      show ((82 : UInt16) == 82) = true by decide,
      Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hk
    rw [hiff, pureDag_matchNot_holds hctx hk.1, pureDag_matchNot_holds hctx hk.2]
    exact tseitin_rule_prop_valid .cnfIteNeg1 rfl [] _ _ _
  · dsimp only [StepOp.toUInt16] at h
    simp only [show ¬ (83 : UInt16) ≤ 81 by decide, ↓reduceIte] at h
    rcases unpack_ite_bool hctx hs0 h with ⟨_, _, _, hk, hiff⟩
    simp only [show ((83 : UInt16) == 79) = false by decide,
      show ((83 : UInt16) == 80) = false by decide, show ((83 : UInt16) == 81) = false by decide,
      show ((83 : UInt16) == 82) = false by decide,
      Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hk
    rw [hiff, hk.1, pureDag_matchNot_holds hctx hk.2]
    exact tseitin_rule_prop_valid .cnfIteNeg2 rfl [] _ _ _
  · dsimp only [StepOp.toUInt16] at h
    simp only [show ¬ (84 : UInt16) ≤ 81 by decide, ↓reduceIte] at h
    rcases unpack_ite_bool hctx hs0 h with ⟨_, _, _, hk, hiff⟩
    simp only [show ((84 : UInt16) == 79) = false by decide,
      show ((84 : UInt16) == 80) = false by decide, show ((84 : UInt16) == 81) = false by decide,
      show ((84 : UInt16) == 82) = false by decide, show ((84 : UInt16) == 83) = false by decide,
      Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hk
    rw [hiff, pureDag_matchNot_holds hctx hk.1, pureDag_matchNot_holds hctx hk.2]
    exact tseitin_rule_prop_valid .cnfIteNeg3 rfl [] _ _ _

private theorem pureDag_tseitin3Lit_base (hctx : PureDagEvalCtx d tm ev holds)
    {op : StepOp} {l0 l1 l2 : UInt32}
    (hdom : op = .cnfAndNeg ∨ op = .cnfOrPos ∨ op = .cnfImpliesPos)
    (h : dagTseitin3LitB d op.toUInt16 l0 l1 l2 = true) :
    holds l0.toNat ∨ holds l1.toNat ∨ holds l2.toNat := by
  unfold dagTseitin3LitB at h; rw [StepOp.ofUInt16?_toUInt16] at h
  rcases hdom with rfl | rfl | rfl
  · cases hb : dagBinChildren? d l0.toNat NodeOp.and.toUInt16 with
    | none => rw [hb] at h; cases h
    | some pq =>
      rcases pq with ⟨p, q⟩; rw [hb] at h; have ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp h
      rw [(pureDag_binChildren_bool hctx (Or.inl ⟨rfl, rfl⟩) hb).2.2.2.2.2.2,
          pureDag_matchNot_holds hctx h1, pureDag_matchNot_holds hctx h2]
      exact (Classical.em (holds p.toNat)).elim (fun hp => (Classical.em (holds q.toNat)).elim
        (fun hq => Or.inl ⟨hp, hq⟩) fun hnq => Or.inr (Or.inr hnq)) fun hnp => Or.inr (Or.inl hnp)
  · rcases unwrapNot_match hctx h with ⟨o, ho, _, hnot⟩
    have ⟨_, hm⟩ := (Bool.and_eq_true _ _).mp ho
    cases hb : dagBinChildren? d o.toNat NodeOp.or.toUInt16 with
    | none => rw [hb] at hm; cases hm
    | some pq =>
      rcases pq with ⟨p, q⟩; rw [hb] at hm
      simp only [Bool.and_eq_true, beq_iff_eq] at hm; rcases hm with ⟨rfl, rfl⟩
      rw [hnot, (pureDag_binChildren_bool hctx (Or.inr (Or.inl ⟨rfl, rfl⟩)) hb).2.2.2.2.2.2]
      exact (Classical.em (holds p.toNat)).elim (fun hp => Or.inr (Or.inl hp)) fun hnp =>
        (Classical.em (holds q.toNat)).elim (fun hq => Or.inr (Or.inr hq))
          fun hnq => Or.inl fun hor => hor.elim hnp hnq
  · rcases unwrapNot_match hctx h with ⟨f, hf, _, hnot⟩
    have ⟨_, hm⟩ := (Bool.and_eq_true _ _).mp hf
    cases hr : d.nodeRec? f.toNat with
    | none => rw [hr] at hm; cases hm
    | some nr =>
      rw [hr] at hm; simp only [Bool.and_eq_true, beq_iff_eq] at hm
      rw [hnot, (pureDag_holds_binBool hctx (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))) hr
        ((arityCode_beq_iff _ _).mp hm.1.1.1) hm.1.1.2).2.2.2.2.2.2,
        pureDag_matchNot_holds hctx hm.2, hm.1.2]
      exact tseitin_rule_prop_valid .cnfImpliesPos rfl [] _ _ True

private theorem pureDag_tseitin3Lit_sound (hctx : PureDagEvalCtx d tm ev holds)
    {opc : UInt16} {l0 l1 l2 : UInt32} (hs0 : d.nodeSortExt l0.toNat = .bool)
    (h : dagTseitin3LitB d opc l0 l1 l2 = true) :
    holds l0.toNat ∨ holds l1.toNat ∨ holds l2.toNat := by
  cases hopc : StepOp.ofUInt16? opc with
  | none => unfold dagTseitin3LitB at h; rw [hopc] at h; cases h
  | some op =>
    have hopcCode : opc = op.toUInt16 := (StepOp.toUInt16_of_ofUInt16? hopc).symm
    rw [hopcCode] at h
    refine StepOpTag.casesOn
      (motive := fun (op : StepOp) => dagTseitin3LitB d op.toUInt16 l0 l1 l2 = true →
        holds l0.toNat ∨ holds l1.toNat ∨ holds l2.toNat) op
      (fun s hi lo => ?_)
      (fun s lo h => by
        unfold dagTseitin3LitB at h; rw [StepOp.ofUInt16?_toUInt16] at h; cases h)
      (fun h => by cases h) h
    cases s
    · cases hi <;>
        try (intro h; unfold dagTseitin3LitB at h; rw [StepOp.ofUInt16?_toUInt16] at h; cases h)
      · cases lo <;> try (intro h; cases h)
        · exact pureDag_tseitin3Lit_base hctx (Or.inl rfl)
        · exact pureDag_tseitin3Lit_base hctx (Or.inr (Or.inl rfl))
      · cases lo <;> try (intro h; cases h)
        · exact pureDag_tseitin3Lit_base hctx (Or.inr (Or.inr rfl))
        · exact pureDag_tseitin3Lit_equiv hctx (Or.inl rfl)
        · exact pureDag_tseitin3Lit_equiv hctx (Or.inr (Or.inl rfl))
        · exact pureDag_tseitin3Lit_equiv hctx (Or.inr (Or.inr (Or.inl rfl)))
        · exact pureDag_tseitin3Lit_equiv hctx (Or.inr (Or.inr (Or.inr rfl)))
        · exact pureDag_tseitin3Lit_xor hctx (Or.inl rfl)
      · cases lo
        · exact pureDag_tseitin3Lit_xor hctx (Or.inr (Or.inl rfl))
        · exact pureDag_tseitin3Lit_xor hctx (Or.inr (Or.inr (Or.inl rfl)))
        · exact pureDag_tseitin3Lit_xor hctx (Or.inr (Or.inr (Or.inr rfl)))
        · exact pureDag_tseitin3Lit_ite hctx hs0 (Or.inl rfl)
        · exact pureDag_tseitin3Lit_ite hctx hs0 (Or.inr (Or.inl rfl))
        · exact pureDag_tseitin3Lit_ite hctx hs0 (Or.inr (Or.inr (Or.inl rfl)))
        · exact pureDag_tseitin3Lit_ite hctx hs0 (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
        · exact pureDag_tseitin3Lit_ite hctx hs0 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
    · cases hi <;>
        try (intro h; unfold dagTseitin3LitB at h; rw [StepOp.ofUInt16?_toUInt16] at h; cases h)
      cases lo <;> try (intro h; cases h)
      exact pureDag_tseitin3Lit_ite hctx hs0 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))

private theorem tseitinNary_sub_check {i cnr_id : Nat} {opC : UInt16} {cnr : NodeRec}
    {f : UInt32 → UInt32 → Bool}
    (h : (match d.nodeRec? i with
      | some nr =>
        if nr.ar != .pooled || nr.op != opC || cnr.a1.toNat != nr.a1.toNat + 1 then false
        else (List.range nr.a1.toNat).all fun k =>
          match (d.poolForNode i)[nr.a0.toNat + k]?,
                (d.poolForNode cnr_id)[cnr.a0.toNat + 1 + k]? with
          | some pk, some lk => f lk pk | _, _ => false
      | none => false) = true) :
    ∃ nr, d.nodeRec? i = some nr ∧ nr.ar = .pooled ∧ nr.op = opC ∧
      cnr.a1.toNat = nr.a1.toNat + 1 ∧
      ∀ k < nr.a1.toNat, ∀ pk, (d.poolForNode i)[nr.a0.toNat + k]? = some pk →
        ∃ lk, (d.poolForNode cnr_id)[cnr.a0.toNat + 1 + k]? = some lk ∧ f lk pk = true := by
  cases hr : d.nodeRec? i with
  | none => rw [hr] at h; cases h
  | some nr =>
    rw [hr] at h; dsimp only at h
    cases hbad : ((nr.ar != .pooled || nr.op != opC) || cnr.a1.toNat != nr.a1.toNat + 1) with
    | true => rw [hbad] at h; cases h
    | false =>
      rw [hbad] at h
      simp only [Bool.false_eq_true, ↓reduceIte, List.all_eq_true, List.mem_range] at h
      simp only [Bool.or_eq_false_iff] at hbad
      refine ⟨nr, rfl, arityCode_of_bne_false hbad.1.1, bne_eq_false_eq hbad.1.2,
        bne_eq_false_eq hbad.2, fun k hk pk hpk => ?_⟩
      have hmk := h k hk; rw [hpk] at hmk
      cases hlk : (d.poolForNode cnr_id)[cnr.a0.toNat + 1 + k]? with
      | none => rw [hlk] at hmk; cases hmk
      | some lk => rw [hlk] at hmk; exact ⟨lk, rfl, hmk⟩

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
      have h0ltC : 0 < cnr.a1.toNat :=
        Nat.lt_of_lt_of_le (by decide : 0 < 2) (Nat.le_of_not_lt hbadC.2)
      rcases pureDag_holds_pooled_or hctx hcr (arityCode_of_bne_false hbadC.1.1)
        (bne_eq_false_eq hbadC.1.2) with ⟨_, _, _, hconclOr⟩
      cases hl0 : (d.poolForNode concl)[cnr.a0.toNat]? with
      | none => rw [hl0] at h; cases h
      | some l0 =>
        rw [hl0] at h; dsimp only at h
        by_cases hopcAnd : (opc == StepOp.cnfAndNeg.toUInt16) = true
        · simp only [hopcAnd, ↓reduceIte] at h
          rcases tseitinNary_sub_check (d := d) (cnr_id := concl) h with
            ⟨anr, har, harA, hopA, hlenA, hall⟩
          rcases pureDag_holds_pooled_and hctx har harA hopA with ⟨_, _, _, hl0And⟩
          cases Classical.em (holds l0.toNat) with
          | inl hl0H => exact hconclOr.mpr ⟨0, h0ltC, l0, (Nat.add_zero _).symm ▸ hl0, hl0H⟩
          | inr hnl0 =>
            have hex : ∃ k < anr.a1.toNat, ∃ pk,
                (d.poolForNode l0.toNat)[anr.a0.toNat + k]? = some pk ∧ ¬ holds pk.toNat :=
              Classical.byContradiction fun hno => hnl0 <| hl0And.mpr fun k hk pk hpk =>
                Classical.byContradiction fun hnpk => hno ⟨k, hk, pk, hpk, hnpk⟩
            rcases hex with ⟨k, hk, pk, hpk, hnpk⟩
            rcases hall k hk pk hpk with ⟨lk, hlk, hmk⟩
            exact hconclOr.mpr ⟨k + 1, hlenA ▸ Nat.succ_lt_succ hk, lk,
              by rw [Nat.add_comm k 1, ← Nat.add_assoc]; exact hlk,
              (pureDag_matchNot_holds hctx hmk).mpr hnpk⟩
        · simp only [hopcAnd] at h
          by_cases hopcOr : (opc == StepOp.cnfOrPos.toUInt16) = true
          · simp only [hopcOr, ↓reduceIte] at h
            rcases unwrapNot_match hctx h with ⟨o, ho, _, hnot⟩
            have ⟨_, ho⟩ := (Bool.and_eq_true _ _).mp ho
            rcases tseitinNary_sub_check (d := d) (cnr_id := concl) ho with
              ⟨onr, hor, harO, hopO, hlenO, hall⟩
            rcases pureDag_holds_pooled_or hctx hor harO hopO with ⟨_, _, _, hoOr⟩
            cases Classical.em (holds o.toNat) with
            | inr hno =>
              exact hconclOr.mpr ⟨0, h0ltC, l0, (Nat.add_zero _).symm ▸ hl0, hnot.mpr hno⟩
            | inl hoH =>
              rcases hoOr.mp hoH with ⟨k, hk, pk, hpk, hpkH⟩
              rcases hall k hk pk hpk with ⟨lk, hlk, hmk⟩
              exact hconclOr.mpr ⟨k + 1, hlenO ▸ Nat.succ_lt_succ hk, lk,
                by rw [Nat.add_comm k 1, ← Nat.add_assoc]; exact hlk, beq_iff_eq.mp hmk ▸ hpkH⟩
          · simp only [hopcOr] at h; cases h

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
    have haH : holds aTid.toNat := hprems aTid (hpt ▸ List.mem_cons_self)
    cases har : d.nodeRec? aTid.toNat with
    | none => rw [har] at hmatch; exact hmatch.elim
    | some anr =>
      rw [har] at hmatch
      rcases hmatch with ⟨hopA, ⟨har2, _, hsel⟩ | ⟨harP, hcIdxLt, hpool⟩⟩
      · have hand := (pureDag_holds_binBool hctx (Or.inl ⟨rfl, rfl⟩) har har2 hopA).2.2.2.2.2.2
        by_cases hz : cIdx = 0
        · simp only [hz, ↓reduceIte] at hsel; exact hsel ▸ (hand.mp haH).1
        · simp only [hz, ↓reduceIte] at hsel; exact hsel ▸ (hand.mp haH).2
      · exact (pureDag_holds_pooled_and hctx har harP hopA).2.2.2.mp haH cIdx hcIdxLt _ hpool
  · rcases hcl with ⟨har2, h2 | ⟨rnr, hrr, hrar2, hropOr, h3⟩⟩ | ⟨harP, hP2 | hP3 | hPn⟩
    · exact (pureDag_holds_binBool hctx (Or.inr (Or.inl ⟨rfl, rfl⟩)) hcr har2 hopOr).2.2.2.2.2.2.mpr
        (pureDag_tseitin2Lit_sound hctx h2)
    · rcases pureDag_holds_binBool hctx (Or.inr (Or.inl ⟨rfl, rfl⟩)) hcr har2 hopOr with
        ⟨_, _, _, _, hs0, _, hiffC⟩
      have hiffR :=
        (pureDag_holds_binBool hctx (Or.inr (Or.inl ⟨rfl, rfl⟩)) hrr hrar2 hropOr).2.2.2.2.2.2
      rcases pureDag_tseitin3Lit_sound hctx hs0 h3 with hl0 | hl1 | hl2
      · exact hiffC.mpr (Or.inl hl0)
      · exact hiffC.mpr (Or.inr (hiffR.mpr (Or.inl hl1)))
      · exact hiffC.mpr (Or.inr (hiffR.mpr (Or.inr hl2)))
    · exact (pureDag_pooled_ne_two hctx (nodeRec?_some_lt hcr) hcr harP hopOr
        (by decide) rfl hP2.1).elim
    · rcases hP3 with ⟨ha3, l0, l1, l2, hp0, hp1, hp2, h3⟩
      have ha3N : cnr.a1.toNat = 3 := by rw [ha3]; rfl
      rcases pureDag_holds_pooled_or hctx hcr harP hopOr with ⟨_, _, hpoolB, hiffC⟩
      rcases hpoolB 0 (ha3N ▸ (by decide : 0 < 3)) with ⟨l0', hp0', _, hs0⟩
      rw [Nat.add_zero, hp0, Option.some.injEq] at hp0'; subst hp0'
      rcases pureDag_tseitin3Lit_sound hctx hs0 h3 with hl0 | hl1 | hl2
      · exact hiffC.mpr ⟨0, ha3N ▸ (by decide : 0 < 3), l0, (Nat.add_zero _).symm ▸ hp0, hl0⟩
      · exact hiffC.mpr ⟨1, ha3N ▸ (by decide : 1 < 3), l1, hp1, hl1⟩
      · exact hiffC.mpr ⟨2, ha3N ▸ (by decide : 2 < 3), l2, hp2, hl2⟩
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
  have hdtEmpty : p.dt = #[] := Array.eq_empty_of_size_eq_zero (by rw [hwfB.1.1.2, hnDt]; rfl)
  rw [hdtEmpty] at hdec
  have h0 : decodeDtTable? #[] = some #[] := rfl
  rw [h0, Option.some.injEq] at hdec
  subst hdec; cases hmem

private theorem no_dtCtorFound_of_nDt_zero {p : Prob} (hwf : p.WellFramed) (hnDt : p.header.nDt = 0)
    {sortId ctorSym : UInt32} {selOff : Nat} {cw : DtCtorWire}
    (h : RawDtCtorFound p sortId ctorSym selOff cw) : False :=
  let ⟨_, hdec, _, hm, _⟩ := h; no_dt_mem_of_nDt_zero hwf hnDt hdec hm

private theorem no_dtPairFound_of_nDt_zero {p : Prob} (hwf : p.WellFramed) (hnDt : p.header.nDt = 0)
    {sortId c1 c2 : UInt32} (h : RawDtPairFound p sortId c1 c2) : False :=
  let ⟨_, hdec, _, hm, _⟩ := h; no_dt_mem_of_nDt_zero hwf hnDt hdec hm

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
      · simp only [hc, ↓reduceDIte] at hr; cases hr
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
  · cases hopc : StepOp.ofUInt16? step.header.opc with
    | none => unfold DagDtCoreOk at hcore; rw [hopc] at hcore; exact hcore
    | some op =>
      have hcode : step.header.opc = op.toUInt16 := (StepOp.toUInt16_of_ofUInt16? hopc).symm
      rw [hcode] at hcore
      refine StepOpTag.casesOn
        (motive := fun (op : StepOp) =>
          DagDtCoreOk ⟨p, c⟩ op.toUInt16 step.header.concl.toNat → False) op
        (fun s hi lo => ?_) (fun s lo => ?_) (fun h => h) hcore
      · cases s
        · intro h; unfold DagDtCoreOk at h; rw [StepOp.ofUInt16?_toUInt16] at h; exact h
        · cases hi <;>
            try (intro h; unfold DagDtCoreOk at h; rw [StepOp.ofUInt16?_toUInt16] at h; exact h)
          cases lo <;> try exact id
          · rintro ⟨_, _, _, _, _, _, _, _, _, _, _, _,
              _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hfound, _⟩
            exact no_dtCtorFound_of_nDt_zero hwf hnDt hfound
          · rintro ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hpair⟩
            exact no_dtPairFound_of_nDt_zero hwf hnDt hpair
      · cases s
        · cases lo <;> try exact id
          · rintro ⟨_, _, _, _, _, _, _, _, _, _,
              _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hfound, _⟩
            exact no_dtCtorFound_of_nDt_zero hwf hnDt hfound
          · rintro ⟨isNeg, _, _, _, _, _, _, _, _, _, _, _, _, hif⟩
            cases isNeg
            · rcases hif with ⟨_, _, _, hfound⟩
              exact no_dtCtorFound_of_nDt_zero hwf hnDt hfound
            · exact no_dtPairFound_of_nDt_zero hwf hnDt hif.2
          · rintro ⟨_, _, _, _, _, _, _, _, _, _,
              _, _, _, _, _, _, _, _, _, _, hfound, _⟩
            exact no_dtCtorFound_of_nDt_zero hwf hnDt hfound
        · intro h; unfold DagDtCoreOk at h; rw [StepOp.ofUInt16?_toUInt16] at h; exact h
  · rcases hstep 0 (Nat.lt_of_lt_of_le (by decide : 0 + 1 < 2) hge2) with ⟨_, _, _,
      _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hfound, _⟩
    exact no_dtCtorFound_of_nDt_zero hwf hnDt hfound
  · exact no_binder_of_qf hqf hqr (Or.inl hop)
  · exact no_binder_of_qf hqf hqr (Or.inl hop)
  · exact no_binder_of_qf hqf hqr (Or.inr hop)

#assert_std3 rawTseitinStepOk_sound
#assert_std3 rawTseitinStepOk_soundDt
#assert_std3 not_rawDtQuantStepOk_of_qf_noDt

end LeanQbe.T.Examples.Cpc.CheckCore.Proofs
