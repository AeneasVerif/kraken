/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.SubBridges1a
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-!
# Evaluator-Agnostic Sub-Checker Bridges, Part 1 (`SubBridges1`)

Re-exports `SubBridges1a` (`SubEvalBundle`, `CC01`, `LFK1`/`ORD1`, `LIA B&B`, `LIA1 Cutsat`)
and proves `ArtDagHom` derivation & `subBundle_rawSubArt_sound` (`0x0088`, 32-bit `BVP1` + `LRAT`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cpc.CheckCore.Proofs

open Std.Tactic.BVDecide LeanQbe.T.Native
open LeanQbe.T.Examples.Cpc.SmtLib2 LeanQbe.T.Examples.Cpc.SmtLib2.Ops
open LeanQbe.T.Examples.Cpc.Wire LeanQbe.T.Examples.Cpc.Dag LeanQbe.T.Examples.Cpc.Rules
open LeanQbe.T.Examples.GrindCheckers LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Bitblast.Ref.BVProg LeanQbe.T.Examples.Bitblast.Spec
open LeanQbe.T.Examples.Bitblast.Proofs.Lib LeanQbe.T.Examples.Cpc.CheckCore.Spec
open LeanQbe.T.Examples.Cpc.CheckCore.Spec.Rules LeanQbe.T.Examples.Cpc.CheckCore.Spec.SubDispatch

/-! ## 7. `ArtDagHom` Derivation from `SubEvalBundle` & `subBundle_rawSubArt_sound` -/

private theorem ite_ne_bv {p : Prop} [Decidable p] {s : SmtSort} {w : Nat}
    (hs : s ≠ .bv w) (h : (if p then some s else none).getD .bool = .bv w) : False := by
  by_cases hp : p
  · rw [ite_eq_left hp] at h; exact hs h
  · rw [ite_eq_right hp] at h; cases h
private theorem resolveSortRec?_bv_bounds {acc : Array SmtSort} {r : SortRec} {w : Nat}
    (h : (resolveSortRec? acc r).getD .bool = .bv w) : 0 < w ∧ w < 2 ^ 28 := by
  unfold resolveSortRec? at h
  by_cases hne : (r.self.toNat != acc.size) = true; · simp [hne] at h
  simp only [hne, Bool.false_eq_true, ↓reduceIte] at h
  cases hk : r.kind with
  | bv =>
    rw [hk] at h; dsimp only at h
    by_cases hc : (1 ≤ r.a.toNat && r.a.toNat < maxBvWidth && r.b == 0) = true
    · simp only [hc, ↓reduceIte, Option.getD_some, SmtSort.bv.injEq] at h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc; subst h; exact ⟨hc.1.1, hc.1.2⟩
    · simp [hc] at h
  | array =>
    rw [hk] at h; dsimp only at h
    by_cases h1 : r.a.toNat < acc.size
    · by_cases h2 : r.b.toNat < acc.size <;> simp [h1, h2] at h
    · simp [h1] at h
  | seq =>
    rw [hk] at h; dsimp only at h
    by_cases h1 : r.a.toNat < acc.size
    · simp only [h1, ↓reduceDIte] at h; exact (ite_ne_bv (fun e => by cases e) h).elim
    · simp [h1] at h
  | reglan | dt => rw [hk] at h; cases h
  | _ => rw [hk] at h; dsimp only at h; exact (ite_ne_bv (fun e => by cases e) h).elim
private theorem resolveSortRecMode_full_bv_bounds {acc : Array SmtSort} {r : SortRec} {w : Nat}
    (h : (resolveSortRecMode? .fullDtQuant acc r).getD .bool = .bv w) : 0 < w ∧ w < 2 ^ 28 := by
  unfold resolveSortRecMode? at h
  by_cases hne : (r.self.toNat != acc.size) = true; · simp [hne] at h
  simp only [hne, Bool.false_eq_true, ↓reduceIte] at h
  cases hk : r.kind
  case dt => rw [hk] at h; dsimp only at h; exact (ite_ne_bv (fun e => by cases e) h).elim
  all_goals (rw [hk] at h; dsimp only at h; exact resolveSortRec?_bv_bounds h)
private theorem resolveSortsTotalMode_full_bv_bounds (rs : List SortRec) :
    ∀ (acc : Array SmtSort),
      (∀ i (hi : i < acc.size), ∀ w', acc[i] = .bv w' → 0 < w' ∧ w' < 2 ^ 28) →
      ∀ i (hi : i < (resolveSortsTotalMode .fullDtQuant rs acc).size), ∀ w,
        (resolveSortsTotalMode .fullDtQuant rs acc)[i] = .bv w → 0 < w ∧ w < 2 ^ 28
  | acc, hacc, i, hi, w, hs => by
    cases rs with
    | nil => exact hacc i hi w hs
    | cons r rest =>
      refine resolveSortsTotalMode_full_bv_bounds rest
        (acc.push ((resolveSortRecMode? .fullDtQuant acc r).getD .bool)) (fun j hj w' hjs => ?_)
        i hi w hs
      rw [Array.size_push] at hj
      by_cases hlt : j < acc.size
      · rw [Array.getElem_push_lt hlt] at hjs; exact hacc j hlt w' hjs
      · have heq : j = acc.size := Nat.le_antisymm (Nat.le_of_lt_succ hj) (Nat.le_of_not_lt hlt)
        subst heq; rw [Array.getElem_push_eq] at hjs; exact resolveSortRecMode_full_bv_bounds hjs
public theorem dag_nodeSortExt_bv_bounds (d : DagView) {i w : Nat}
    (hs : d.nodeSortExt i = .bv w) : 0 < w ∧ w < 2 ^ 28 := by
  unfold DagView.nodeSortExt at hs
  cases hnr : d.nodeRec? i with
  | none => simp [hnr] at hs
  | some nr =>
    simp only [hnr, DagView.sortOfExt] at hs
    by_cases hlt : nr.sortId.toNat < d.resolvedSortsExt.size
    · rw [Array.getElem?_eq_getElem hlt, Option.getD_some] at hs
      exact resolveSortsTotalMode_full_bv_bounds d.cert.sortsX.toList d.prob.resolvedSortsExt
        (resolveSortsTotalMode_full_bv_bounds d.prob.sorts.toList #[]
          (fun _ h0 => absurd h0 (Nat.not_lt_zero _))) nr.sortId.toNat hlt w hs
    · rw [Array.getElem?_eq_none (Nat.le_of_not_lt hlt)] at hs; cases hs
private theorem peelIteSome {α : Type} {P : Prop} [Decidable P] {v : α} {rest : Option α}
    {res : α} (h : (if P then some v else rest) = some res) :
    (P ∧ v = res) ∨ (¬ P ∧ rest = some res) := by
  by_cases hp : P
  · rw [ite_eq_left hp] at h; exact Or.inl ⟨hp, Option.some.inj h⟩
  · rw [ite_eq_right hp] at h; exact Or.inr ⟨hp, h⟩
private theorem smtIte_eq_decide {α : Type} (c : Prop) (t e : α) :
    Core.smtIte c t e = (if @decide c (Classical.propDecidable _) then t else e) := by
  dsimp only [Core.smtIte]; cases Classical.propDecidable c <;> rfl
private theorem u16_eq_of_sub {x : UInt16} {a k : Nat} (hle : a ≤ x.toNat)
    (hsub : x.toNat - a = k) {y : UInt16} (hy : a + k = y.toNat) : x = y :=
  UInt16.toNat_inj.mp (by rw [← hy, ← hsub, Nat.add_sub_of_le hle])

/-! ### Zero-Unfold `checkOpTypingB` & `evalTheoryOp?` Shape Extractors -/

private theorem map_cs1 (p : Array ValidNodeInfo) {a0 : Nat} (h0 : a0 < p.size) :
    ([a0].map fun c => if h : c < p.size then p[c].sort else .bool) = [p[a0].sort] := by
  simp only [List.map_cons, List.map_nil, h0, ↓reduceDIte]
private theorem map_cs2 (p : Array ValidNodeInfo) {a0 a1 : Nat} (h0 : a0 < p.size)
    (h1 : a1 < p.size) :
    ([a0, a1].map fun c => if h : c < p.size then p[c].sort else .bool) =
      [p[a0].sort, p[a1].sort] := by simp only [List.map_cons, List.map_nil, h0, h1, ↓reduceDIte]
private theorem map_cs3 (p : Array ValidNodeInfo) {a0 a1 a2 : Nat} (h0 : a0 < p.size)
    (h1 : a1 < p.size) (h2 : a2 < p.size) :
    ([a0, a1, a2].map fun c => if h : c < p.size then p[c].sort else .bool) =
      [p[a0].sort, p[a1].sort, p[a2].sort] := by
  simp only [List.map_cons, List.map_nil, h0, h1, h2, ↓reduceDIte]
private theorem bvNary2_sorts {p : Array ValidNodeInfo} {a0 a1 w : Nat} (h0 : a0 < p.size)
    (h1 : a1 < p.size)
    (h : (match ([a0, a1].map fun c => if h : c < p.size then p[c].sort else .bool) with
      | .bv w0 :: s1 :: rs => allEqSort (.bv w0) (s1 :: rs) && SmtSort.bv w == .bv w0
      | _ => false) = true) : p[a0].sort = .bv w ∧ p[a1].sort = .bv w := by
  rw [map_cs2 p h0 h1] at h
  cases hs0 : p[a0].sort with
  | bv w0 =>
    rw [hs0] at h; simp only [allEqSort, Bool.and_eq_true, beq_iff_eq, SmtSort.bv.injEq] at h
    exact ⟨congrArg SmtSort.bv h.2.symm, h.1.1.trans (congrArg SmtSort.bv h.2.symm)⟩
  | _ => rw [hs0] at h; cases h
private theorem bvPair2_sorts {p : Array ValidNodeInfo} {a0 a1 : Nat} {g : Nat → Bool}
    (h0 : a0 < p.size) (h1 : a1 < p.size)
    (h : (match ([a0, a1].map fun c => if h : c < p.size then p[c].sort else .bool) with
      | [.bv w0, .bv w1] => w0 == w1 && g w0 | _ => false) = true) :
    ∃ w, p[a0].sort = .bv w ∧ p[a1].sort = .bv w ∧ g w = true := by
  rw [map_cs2 p h0 h1] at h
  cases hs0 : p[a0].sort with
  | bv w0 => cases hs1 : p[a1].sort with
    | bv w1 =>
      rw [hs0, hs1] at h; rcases (Bool.and_eq_true _ _).mp h with ⟨heq, hg⟩
      exact ⟨w0, rfl, congrArg SmtSort.bv (beq_iff_eq.mp heq).symm, hg⟩
    | _ => rw [hs0, hs1] at h; cases h
  | _ => rw [hs0] at h; cases h
private theorem bvBin2_sorts {p : Array ValidNodeInfo} {a0 a1 w : Nat} (h0 : a0 < p.size)
    (h1 : a1 < p.size)
    (h : (match ([a0, a1].map fun c => if h : c < p.size then p[c].sort else .bool) with
      | [.bv w0, .bv w1] => w0 == w1 && SmtSort.bv w == .bv w0 | _ => false) = true) :
    p[a0].sort = .bv w ∧ p[a1].sort = .bv w := by
  rcases bvPair2_sorts h0 h1 h with ⟨_, h0s, h1s, hg⟩
  cases SmtSort.bv.inj (beq_iff_eq.mp hg); exact ⟨h0s, h1s⟩
private theorem bvCmp2_sorts {p : Array ValidNodeInfo} {a0 a1 : Nat} {ret : SmtSort}
    (h0 : a0 < p.size) (h1 : a1 < p.size)
    (h : (match ([a0, a1].map fun c => if h : c < p.size then p[c].sort else .bool) with
      | [.bv w0, .bv w1] => w0 == w1 && ret == .bool | _ => false) = true) :
    ∃ w, p[a0].sort = .bv w ∧ p[a1].sort = .bv w := by
  rcases bvPair2_sorts (g := fun _ => ret == .bool) h0 h1 h with ⟨w, h0s, h1s, _⟩
  exact ⟨w, h0s, h1s⟩
private theorem intCmp2_sorts {p : Array ValidNodeInfo} {a0 a1 : Nat} {ret : SmtSort}
    (h0 : a0 < p.size) (h1 : a1 < p.size)
    (h : (([a0, a1].map fun c => if h : c < p.size then p[c].sort else .bool) ==
      [.int, .int] && ret == .bool) = true) : p[a0].sort = .int ∧ p[a1].sort = .int := by
  rw [map_cs2 p h0 h1] at h
  simp only [Bool.and_eq_true, beq_iff_eq, List.cons.injEq, and_true] at h; exact h.1
private theorem bvUnary1_sorts {p : Array ValidNodeInfo} {a0 w : Nat} (h0 : a0 < p.size)
    (h : (match ([a0].map fun c => if h : c < p.size then p[c].sort else .bool) with
      | [.bv w0] => SmtSort.bv w == .bv w0 | _ => false) = true) : p[a0].sort = .bv w := by
  rw [map_cs1 p h0] at h
  cases hs0 : p[a0].sort with
  | bv w0 =>
    rw [hs0] at h; simp only [beq_iff_eq, SmtSort.bv.injEq] at h; exact congrArg SmtSort.bv h.symm
  | _ => rw [hs0] at h; cases h
private theorem bv1_exists_sort {p : Array ValidNodeInfo} {a0 : Nat} {ok : Bool} (h0 : a0 < p.size)
    (h : (match ([a0].map fun c => if h : c < p.size then p[c].sort else .bool) with
      | [.bv _] => ok | _ => false) = true) : ∃ w, p[a0].sort = .bv w := by
  rw [map_cs1 p h0] at h
  cases hs0 : p[a0].sort with | bv w => exact ⟨w, rfl⟩ | _ => rw [hs0] at h; cases h
private theorem bvNaryPool_sorts {p : Array ValidNodeInfo} {c0 c1 : Nat} {rest : List Nat} {w : Nat}
    (h0 : c0 < p.size)
    (h : (match ((c0 :: c1 :: rest).map fun c =>
        if h : c < p.size then p[c].sort else .bool) with
      | .bv w0 :: s1 :: rs => allEqSort (.bv w0) (s1 :: rs) && SmtSort.bv w == .bv w0
      | _ => false) = true) :
    allEqSort (.bv w) ((c0 :: c1 :: rest).map fun c =>
      if h : c < p.size then p[c].sort else .bool) = true := by
  simp only [List.map_cons, h0, ↓reduceDIte] at h ⊢
  cases hs0 : p[c0].sort with
  | bv w0 =>
    rw [hs0] at h; dsimp only at h; rcases (Bool.and_eq_true _ _).mp h with ⟨h1, hwEq⟩
    cases SmtSort.bv.inj (beq_iff_eq.mp hwEq)
    simpa only [allEqSort, beq_self_eq_true, Bool.true_and] using h1
  | _ => rw [hs0] at h; cases h
private theorem bvExtend2_sorts {p : Array ValidNodeInfo} {a0 a1 : Nat} {ret : SmtSort}
    (h0 : a0 < p.size) (h1 : a1 < p.size)
    (h : (match [a0, a1], ([a0, a1].map fun c => if h : c < p.size then p[c].sort else .bool) with
      | [cK, _], [.int, .bv xw] => match (if h : cK < p.size then p[cK].natLit? else none) with
        | some k => xw + k < maxBvWidth && ret == .bv (xw + k) | none => false
      | _, _ => false) = true) :
    ∃ xw, p[a1].sort = .bv xw ∧ ∀ k, p[a0].natLit? = some k → ret = .bv (xw + k) := by
  rw [map_cs2 p h0 h1] at h
  cases hs0 : p[a0].sort <;> rw [hs0] at h <;> try cases h
  cases hs1 : p[a1].sort with
  | bv xw =>
    rw [hs1] at h; refine ⟨xw, rfl, fun k hk => ?_⟩
    simp only [h0, ↓reduceDIte, hk, Bool.and_eq_true, beq_iff_eq] at h; exact h.2
  | _ => rw [hs1] at h; cases h
private theorem bvRepeat2_sorts {p : Array ValidNodeInfo} {a0 a1 : Nat} {ret : SmtSort}
    (h0 : a0 < p.size) (h1 : a1 < p.size)
    (h : (match [a0, a1], ([a0, a1].map fun c => if h : c < p.size then p[c].sort else .bool) with
      | [cK, _], [.int, .bv xw] => match (if h : cK < p.size then p[cK].natLit? else none) with
        | some k => 1 ≤ k && xw * k < maxBvWidth && ret == .bv (xw * k) | none => false
      | _, _ => false) = true) :
    ∃ xw, p[a1].sort = .bv xw ∧ ∀ k, p[a0].natLit? = some k → 0 < k ∧ ret = .bv (xw * k) := by
  rw [map_cs2 p h0 h1] at h
  cases hs0 : p[a0].sort <;> rw [hs0] at h <;> try cases h
  cases hs1 : p[a1].sort with
  | bv xw =>
    rw [hs1] at h; refine ⟨xw, rfl, fun k hk => ?_⟩
    simp only [h0, ↓reduceDIte, hk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    exact ⟨h.1.1, h.2⟩
  | _ => rw [hs1] at h; cases h
private theorem bvRotate2_sorts {p : Array ValidNodeInfo} {a0 a1 : Nat} {ret : SmtSort}
    (h0 : a0 < p.size) (h1 : a1 < p.size)
    (h : (match [a0, a1], ([a0, a1].map fun c => if h : c < p.size then p[c].sort else .bool) with
      | [cK, _], [.int, .bv xw] =>
        (if h : cK < p.size then p[cK].natLit? else none).isSome && ret == .bv xw
      | _, _ => false) = true) :
    ∃ xw, p[a1].sort = .bv xw ∧ ∀ k, p[a0].natLit? = some k → ret = .bv xw := by
  rw [map_cs2 p h0 h1] at h
  cases hs0 : p[a0].sort <;> rw [hs0] at h <;> try cases h
  cases hs1 : p[a1].sort with
  | bv xw =>
    rw [hs1] at h; refine ⟨xw, rfl, fun k hk => ?_⟩
    simp only [h0, ↓reduceDIte, hk, Option.isSome_some, Bool.true_and, beq_iff_eq] at h; exact h
  | _ => rw [hs1] at h; cases h
private theorem eval_castBv {tm : TheoryModel} {w : Nat} {σ : SmtSort}
    (f : BitVec w → Value tm.R tm.U tm.D σ) (y : BitVec w) :
    (do let y' ← castDynVal? (.bv w) (⟨.bv w, y⟩ : DynVal tm.R tm.U tm.D)
        (some ⟨σ, f y'⟩ : Option (DynVal tm.R tm.U tm.D))) = some ⟨σ, f y⟩ := by
  rw [castDynVal?_self]; rfl
private theorem eval_bvNary2_eq {tm : TheoryModel} {w : Nat} (u : BitVec w)
    (f : BitVec w → BitVec w → BitVec w) (x y : BitVec w) :
    (do let xs ← castDynList? (.bv w) ([⟨.bv w, x⟩, ⟨.bv w, y⟩] : List (DynVal tm.R tm.U tm.D))
        (some ⟨.bv w, foldLeft1 f u xs⟩ : Option (DynVal tm.R tm.U tm.D))) =
      some ⟨.bv w, f x y⟩ := by
  simp only [castDynList?, castDynVal?_self, Bind.bind, Option.bind]
  unfold foldLeft1; unfold foldLeft1; rfl
private theorem eval_naryList_eq {tm : TheoryModel} (σ : SmtSort)
    (u : Value tm.R tm.U tm.D σ) (f : Value tm.R tm.U tm.D σ → Value tm.R tm.U tm.D σ →
      Value tm.R tm.U tm.D σ) (g : Nat → Value tm.R tm.U tm.D σ) (cs : List Nat) :
    (do let xs ← castDynList? σ (cs.map fun c => (⟨σ, g c⟩ : DynVal tm.R tm.U tm.D))
        (some ⟨σ, foldLeft1 f u xs⟩ : Option (DynVal tm.R tm.U tm.D))) =
      some ⟨σ, foldLeft1 f u (cs.map g)⟩ := by
  rw [castDynList?_map_uniform σ g cs]; rfl
private theorem eval_ite_eq {tm : TheoryModel} (σ : SmtSort) (c : Prop)
    (t e : Value tm.R tm.U tm.D σ) :
    (do let c' ← castDynVal? .bool (⟨.bool, c⟩ : DynVal tm.R tm.U tm.D)
        let e' ← castDynVal? σ (⟨σ, e⟩ : DynVal tm.R tm.U tm.D)
        (some ⟨σ, Core.smtIte c' t e'⟩ : Option (DynVal tm.R tm.U tm.D))) =
      some ⟨σ, Core.smtIte c t e⟩ := by
  rw [castDynVal?_self, castDynVal?_self]; rfl
private theorem eval_bvConcat_eq {tm : TheoryModel} {w0 : Nat} {x0 : BitVec w0}
    {tl : List (DynVal tm.R tm.U tm.D)} {res : Σ w : Nat, BitVec w}
    (hloop : evalBvConcatLoop w0 x0 tl = some res) :
    (do let ⟨w, x⟩ ← evalBvConcat? ((⟨.bv w0, x0⟩ : DynVal tm.R tm.U tm.D) :: tl)
        (some ⟨.bv w, x⟩ : Option (DynVal tm.R tm.U tm.D))) = some ⟨.bv res.1, res.2⟩ := by
  change (evalBvConcatLoop w0 x0 tl).bind
    (fun p => (some ⟨.bv p.1, p.2⟩ : Option (DynVal tm.R tm.U tm.D))) = _
  rw [hloop]; rfl

section ArtHom
variable {d : DagView} {tm : TheoryModel} {ev : Nat → DynVal tm.R tm.U tm.D} {holds : Nat → Prop}

private theorem in2_typing (hB : SubEvalBundle d tm ev holds) {i : Nat} (hi : i < d.nNodes)
    {nr : NodeRec} (op : NodeOp) (hnr : d.nodeRec? i = some nr) (har : nr.ar = .inline2)
    (hop : nr.op = op.toUInt16) (hnT : op ≠ .dtTester) :
    nr.a0.toNat < i ∧ nr.a1.toNat < i ∧ NodeOp.ofUInt16? nr.op = some op ∧
    ∃ (pref : Array ValidNodeInfo) (h0P : nr.a0.toNat < pref.size) (h1P : nr.a1.toNat < pref.size),
      (pref[nr.a0.toNat]'h0P).sort = d.nodeSortExt nr.a0.toNat ∧
      (pref[nr.a1.toNat]'h1P).sort = d.nodeSortExt nr.a1.toNat ∧
      checkOpTypingB pref op [nr.a0.toNat, nr.a1.toNat] (d.nodeSortExt i) = true := by
  have hopS : NodeOp.ofUInt16? nr.op = some op := by rw [hop]; exact NodeOp.ofUInt16?_toUInt16 op
  rcases pureDag_in2_spec hB.ctx hi hnr har hopS hnT with ⟨hc0, hc1, pref, hpsz, hprefS, hty⟩
  have h0P : nr.a0.toNat < pref.size := hpsz.symm ▸ hc0
  have h1P : nr.a1.toNat < pref.size := hpsz.symm ▸ hc1
  exact ⟨hc0, hc1, hopS, pref, h0P, h1P, hprefS _ h0P, hprefS _ h1P, hty⟩
private theorem in2_spec_nat (hB : SubEvalBundle d tm ev holds) {i : Nat} (hi : i < d.nNodes)
    {nr : NodeRec} {op : NodeOp} (hr : d.nodeRec? i = some nr) (har : nr.ar = .inline2)
    (hop : NodeOp.ofUInt16? nr.op = some op) (hnotT : op ≠ .dtTester) :
    nr.a0.toNat < i ∧ nr.a1.toNat < i ∧ ∃ pref : Array ValidNodeInfo, pref.size = i ∧
      (∀ c (hc : c < pref.size), pref[c].sort = d.nodeSortExt c ∧ pref[c].natLit? = d.natLitAt? c) ∧
      checkOpTypingB pref op [nr.a0.toNat, nr.a1.toNat] (d.nodeSortExt i) = true := by
  rcases hB.nodeValidNat i hi nr hr
    (fun ⟨_, hc⟩ => hnotT (Option.some.inj (hop.symm.trans (by rw [hc]; rfl))))
    (fun h => by cases h.1.symm.trans har) (by rw [har]; decide) (by rw [har]; decide) with
    ⟨_, locSorts, _, pref, hpsz, hprefSN, hlocS, hvn⟩
  unfold validateNodeRec? at hvn
  by_cases hs : nr.sortId.toNat < locSorts.size; rotate_left; · simp [hs] at hvn
  simp only [hs, ↓reduceDIte, hop, har, Bind.bind, Option.bind] at hvn
  by_cases hbad : (isNonOpNodeTag op || isBinderNodeOp op ||
      decide (nr.a0.toNat ≥ pref.size) || decide (nr.a1.toNat ≥ pref.size)) = true
  · simp [hbad] at hvn
  simp only [hbad, Bool.false_eq_true, ↓reduceIte] at hvn
  simp only [Bool.or_eq_true, decide_eq_true_eq, _root_.not_or] at hbad; rw [hlocS hs] at hvn
  by_cases hty : checkOpTypingB pref op [nr.a0.toNat, nr.a1.toNat] (d.nodeSortExt i) = true
  · exact ⟨hpsz ▸ Nat.lt_of_not_le hbad.1.2, hpsz ▸ Nat.lt_of_not_le hbad.2,
      pref, hpsz, hprefSN, hty⟩
  · simp [hty] at hvn
private theorem pooled_spec_nat (hB : SubEvalBundle d tm ev holds) {i : Nat} (hi : i < d.nNodes)
    {nr : NodeRec} {op : NodeOp} (hr : d.nodeRec? i = some nr) (har : nr.ar = .pooled)
    (hop : NodeOp.ofUInt16? nr.op = some op) (hnotU : op ≠ .dtUpdater)
    (hnb : isBinderNodeOp op = false) :
    3 ≤ nr.a1.toNat ∧ nr.a0.toNat + nr.a1.toNat ≤ (d.poolForNode i).size ∧
    ∃ (pref : Array ValidNodeInfo) (cs : List Nat), pref.size = i ∧
      (∀ c (hc : c < pref.size), pref[c].sort = d.nodeSortExt c ∧ pref[c].natLit? = d.natLitAt? c) ∧
      extractPoolChildren? (d.poolForNode i) i nr.a0.toNat nr.a1.toNat = some cs ∧
      checkOpTypingB pref op cs (d.nodeSortExt i) = true := by
  rcases hB.nodeValidNat i hi nr hr (fun h => by cases h.1.symm.trans har)
    (fun ⟨_, hc⟩ => hnotU (Option.some.inj (hop.symm.trans (by rw [hc]; rfl))))
    (by rw [har]; decide) (by rw [har]; decide) with
    ⟨_, locSorts, _, pref, hpsz, hprefSN, hlocS, hvn⟩
  unfold validateNodeRec? at hvn
  by_cases hs : nr.sortId.toNat < locSorts.size; rotate_left; · simp [hs] at hvn
  simp only [hs, ↓reduceDIte, hop, har, hnb, Bool.false_eq_true, ↓reduceIte,
    Bind.bind, Option.bind] at hvn
  by_cases hbad : (isNonOpNodeTag op || !decide (nr.a1.toNat ≥ 3) ||
      decide (nr.a0.toNat + nr.a1.toNat > (d.poolForNode i).size)) = true
  · simp [hbad] at hvn
  simp only [hbad, Bool.false_eq_true, ↓reduceIte] at hvn
  simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq,
    _root_.not_or] at hbad
  cases hex : extractPoolChildren? (d.poolForNode i) pref.size nr.a0.toNat nr.a1.toNat with
  | none => simp [hex] at hvn
  | some cs =>
    simp only [hex] at hvn; rw [hlocS hs] at hvn; rw [hpsz] at hex
    by_cases hty : checkOpTypingB pref op cs (d.nodeSortExt i) = true
    · exact ⟨Classical.not_not.mp hbad.1.2, Nat.le_of_not_lt hbad.2,
        pref, cs, hpsz, hprefSN, hex, hty⟩
    · simp [hty] at hvn
private theorem in2Bv_step (hB : SubEvalBundle d tm ev holds) {i : Nat} (hi : i < d.nNodes)
    {nr : NodeRec} {w : Nat} {res out : BitVec w} {op : NodeOp}
    (hnr : d.nodeRec? i = some nr) (har : nr.ar = .inline2) (hsI : d.nodeSortExt i = .bv w)
    (hopB : (nr.op == op.toUInt16) = true) (hnT : op ≠ .dtTester)
    (hni : isIndexedPureOp op = false) (hres : out = res)
    (htyOp : ∀ (pref : Array ValidNodeInfo) (hc0 : nr.a0.toNat < pref.size)
      (hc1 : nr.a1.toNat < pref.size),
      checkOpTypingB pref op [nr.a0.toNat, nr.a1.toNat] (.bv w) = true →
      pref[nr.a0.toNat].sort = .bv w ∧ pref[nr.a1.toNat].sort = .bv w)
    (hevOp : evalTheoryOp? tm op (.bv w)
      [⟨.bv w, (castDynVal? (.bv w) (ev nr.a0.toNat)).getD 0#w⟩,
       ⟨.bv w, (castDynVal? (.bv w) (ev nr.a1.toNat)).getD 0#w⟩] = some ⟨.bv w, out⟩) :
    nr.a0.toNat < i ∧ nr.a1.toNat < i ∧ d.nodeSortExt nr.a0.toNat = .bv w ∧
    d.nodeSortExt nr.a1.toNat = .bv w ∧ (castDynVal? (.bv w) (ev i)).getD 0#w = res := by
  rcases in2_typing hB hi op hnr har (beq_iff_eq.mp hopB) hnT with
    ⟨hc0, hc1, hopS, pref, h0P, h1P, h0E, h1E, hty⟩
  rw [hsI] at hty; rcases htyOp pref h0P h1P hty with ⟨hs0P, hs1P⟩
  have hs0 := h0E.symm.trans hs0P; have hs1 := h1E.symm.trans hs1P
  have hev := hB.ctx.in2Eq i hi nr op _ hnr har hopS hnT hni hc0 hc1
    (by rw [pureDag_ev_typed hB.ctx (Nat.lt_trans hc0 hi) hs0 0#w,
            pureDag_ev_typed hB.ctx (Nat.lt_trans hc1 hi) hs1 0#w, hsI]; exact hevOp)
  exact ⟨hc0, hc1, hs0, hs1, by rw [hev, castDynVal?_self, Option.getD_some, hres]⟩
private theorem bvPred_typing (hB : SubEvalBundle d tm ev holds) {i : Nat} (hi : i < d.nNodes)
    {nr : NodeRec} (op : NodeOp) (hnr : d.nodeRec? i = some nr) (har : nr.ar = .inline2)
    (hop : nr.op = op.toUInt16) (hnT : op ≠ .dtTester)
    (htyOp : ∀ (pref : Array ValidNodeInfo) (hc0 : nr.a0.toNat < pref.size)
      (hc1 : nr.a1.toNat < pref.size),
      checkOpTypingB pref op [nr.a0.toNat, nr.a1.toNat] (d.nodeSortExt i) = true →
      ∃ w, pref[nr.a0.toNat].sort = .bv w ∧ pref[nr.a1.toNat].sort = .bv w) :
    ∃ w > 0, nr.a0.toNat < i ∧ nr.a1.toNat < i ∧
      d.nodeSortExt nr.a0.toNat = .bv w ∧ d.nodeSortExt nr.a1.toNat = .bv w := by
  rcases in2_typing hB hi op hnr har hop hnT with ⟨hc0, hc1, _, pref, h0P, h1P, h0E, h1E, hty⟩
  rcases htyOp pref h0P h1P hty with ⟨w, hs0P, hs1P⟩
  have hs0 := h0E.symm.trans hs0P
  exact ⟨w, (dag_nodeSortExt_bv_bounds d hs0).1, hc0, hc1, hs0, h1E.symm.trans hs1P⟩
private theorem bvPred_step (hB : SubEvalBundle d tm ev holds) {i : Nat} (hi : i < d.nNodes)
    {nr : NodeRec} {w : Nat} {P Q : Prop} {op : NodeOp}
    (hnr : d.nodeRec? i = some nr) (har : nr.ar = .inline2)
    (hs0 : d.nodeSortExt nr.a0.toNat = .bv w)
    (hopB : (nr.op == op.toUInt16) = true) (hnT : op ≠ .dtTester)
    (hni : isIndexedPureOp op = false) (hP : Q = P)
    (htyOp : ∀ (pref : Array ValidNodeInfo) (hc0 : nr.a0.toNat < pref.size)
      (hc1 : nr.a1.toNat < pref.size),
      checkOpTypingB pref op [nr.a0.toNat, nr.a1.toNat] (d.nodeSortExt i) = true →
      ∃ w', pref[nr.a0.toNat].sort = .bv w' ∧ pref[nr.a1.toNat].sort = .bv w')
    (hevOp : evalTheoryOp? tm op (d.nodeSortExt i)
      [⟨.bv w, (castDynVal? (.bv w) (ev nr.a0.toNat)).getD 0#w⟩,
       ⟨.bv w, (castDynVal? (.bv w) (ev nr.a1.toNat)).getD 0#w⟩] = some ⟨.bool, Q⟩) :
    nr.a0.toNat < i ∧ nr.a1.toNat < i ∧
    d.nodeSortExt nr.a0.toNat = d.nodeSortExt nr.a1.toNat ∧ (holds i ↔ P) := by
  have hop := beq_iff_eq.mp hopB
  rcases bvPred_typing hB hi op hnr har hop hnT htyOp with ⟨w', _, hc0, hc1, hs0', hs1'⟩
  cases SmtSort.bv.inj (hs0.symm.trans hs0')
  have hopS : NodeOp.ofUInt16? nr.op = some op := by rw [hop]; exact NodeOp.ofUInt16?_toUInt16 op
  have hev := hB.ctx.in2Eq i hi nr op _ hnr har hopS hnT hni hc0 hc1
    (by rw [pureDag_ev_typed hB.ctx (Nat.lt_trans hc0 hi) hs0 0#w,
            pureDag_ev_typed hB.ctx (Nat.lt_trans hc1 hi) hs1' 0#w]; exact hevOp)
  exact ⟨hc0, hc1, hs0.trans hs1'.symm, (hB.ctx.holdsEq i hi).trans (by rw [hev, hP]; rfl)⟩
private theorem in2_binBool (hB : SubEvalBundle d tm ev holds) {i : Nat} (hi : i < d.nNodes)
    {nr : NodeRec} {op : NodeOp} {f : Prop → Prop → Prop}
    (hnr : d.nodeRec? i = some nr) (har : nr.ar = .inline2)
    (hf : (op = .and ∧ f = And) ∨ (op = .or ∧ f = Or) ∨
      (op = .implies ∧ f = (· → ·)) ∨ (op = .xor ∧ f = Core.smtXor))
    (hnT : op ≠ .dtTester) (hop : nr.op = op.toUInt16) :
    nr.a0.toNat < i ∧ nr.a1.toNat < i ∧ d.nodeSortExt nr.a0.toNat = .bool ∧
    d.nodeSortExt nr.a1.toNat = .bool ∧ (holds i ↔ f (holds nr.a0.toNat) (holds nr.a1.toNat)) := by
  rcases in2_typing hB hi op hnr har hop hnT with ⟨hc0, hc1, _⟩
  have hb := pureDag_holds_binBool hB.ctx hf hnr har hop
  exact ⟨hc0, hc1, hb.2.2.2.2.1, hb.2.2.2.2.2.1, hb.2.2.2.2.2.2⟩
private theorem in2_intCmp_sorts (hB : SubEvalBundle d tm ev holds) {i : Nat} (hi : i < d.nNodes)
    {nr : NodeRec} (op : NodeOp) (hnr : d.nodeRec? i = some nr) (har : nr.ar = .inline2)
    (h : nr.op = op.toUInt16) (hnT : op ≠ .dtTester)
    (ht : ∀ (pref : Array ValidNodeInfo) (h0 : nr.a0.toNat < pref.size)
      (h1 : nr.a1.toNat < pref.size),
      checkOpTypingB pref op [nr.a0.toNat, nr.a1.toNat] (d.nodeSortExt i) = true →
      pref[nr.a0.toNat].sort = .int ∧ pref[nr.a1.toNat].sort = .int) :
    nr.a0.toNat < i ∧ nr.a1.toNat < i ∧ d.nodeSortExt nr.a0.toNat = .int ∧
    d.nodeSortExt nr.a1.toNat = .int := by
  rcases in2_typing hB hi op hnr har h hnT with ⟨hc0, hc1, _, pref, h0P, h1P, h0E, h1E, hty⟩
  rcases ht pref h0P h1P hty with ⟨s0, s1⟩; exact ⟨hc0, hc1, h0E.symm.trans s0, h1E.symm.trans s1⟩
private theorem evalBvConcatLoop_spec (hctx : PureDagEvalCtx d tm ev holds) :
    let bval := fun (w : Nat) (k : Nat) => (castDynVal? (.bv w) (ev k)).getD 0#w
    ∀ (rest : List Nat) (wAcc : Nat) (acc : BitVec wAcc) {tw : Nat},
      (∀ c ∈ rest, c < d.nNodes) → sumBvWidths?.loop wAcc (rest.map d.nodeSortExt) = some tw →
      (∀ c ∈ rest, ∃ cw > 0, d.nodeSortExt c = .bv cw) ∧
      (let res : Σ w : Nat, BitVec w := rest.foldl
        (fun (p : Σ w : Nat, BitVec w) ck => match d.nodeSortExt ck with
          | .bv wk => ⟨p.1 + wk, p.2 ++ bval wk ck⟩ | _ => ⟨p.1, p.2⟩) ⟨wAcc, acc⟩
      res.1 = tw ∧ evalBvConcatLoop wAcc acc (rest.map ev) = some res) := by
  intro bval rest
  induction rest with
  | nil =>
    intro wAcc acc tw _ hsum; cases Option.some.inj hsum; exact ⟨(fun _ h => by cases h), rfl, rfl⟩
  | cons ck tl ih =>
    intro wAcc acc tw hlt hsum; simp only [List.map_cons] at hsum ⊢
    cases hsk : d.nodeSortExt ck with
    | bv wk =>
      rw [hsk] at hsum; dsimp only [sumBvWidths?.loop] at hsum
      have hckLt : ck < d.nNodes := hlt ck List.mem_cons_self
      have htlLt : ∀ c ∈ tl, c < d.nNodes := fun c hc => hlt c (List.mem_cons_of_mem _ hc)
      rcases ih (wAcc + wk) (acc ++ bval wk ck) htlLt hsum with ⟨hall, hfst, hloop⟩
      refine ⟨fun c hc => ?_, ?_, ?_⟩
      · rcases List.mem_cons.mp hc with rfl | hmem
        · exact ⟨wk, (dag_nodeSortExt_bv_bounds d hsk).1, hsk⟩
        · exact hall c hmem
      · simp only [List.foldl_cons, hsk]; exact hfst
      · rw [pureDag_ev_typed hctx hckLt hsk 0#wk]
        dsimp only [evalBvConcatLoop, List.foldl_cons]; rw [hsk]; exact hloop
    | _ => rw [hsk] at hsum; dsimp only [sumBvWidths?.loop] at hsum; cases hsum
private theorem pool3_of_extract {pool : Array UInt32} {i a0 : Nat} {cs : List Nat}
    (hex : extractPoolChildren? pool i a0 3 = some cs) :
    ∃ c0 c1 c2, pool[a0]? = some c0 ∧ pool[a0 + 1]? = some c1 ∧ pool[a0 + 2]? = some c2 ∧
      c0.toNat < i ∧ c1.toNat < i ∧ c2.toNat < i ∧ cs = [c0.toNat, c1.toNat, c2.toNat] := by
  rcases extractPoolChildren?_map_range pool i 3 a0 hex with ⟨_, hmemBnd, hpoolGet, hcsRange⟩
  rcases hpoolGet 0 (by decide) with ⟨c0, hp0, _⟩
  rcases hpoolGet 1 (by decide) with ⟨c1, hp1, _⟩
  rcases hpoolGet 2 (by decide) with ⟨c2, hp2, _⟩
  rw [Nat.add_zero] at hp0
  have hcsEq : cs = [c0.toNat, c1.toNat, c2.toNat] := by
    rw [hcsRange]
    change [match pool[a0 + 0]? with | some ck => ck.toNat | none => 0,
            match pool[a0 + 1]? with | some ck => ck.toNat | none => 0,
            match pool[a0 + 2]? with | some ck => ck.toNat | none => 0] = _
    rw [Nat.add_zero, hp0, hp1, hp2]
  exact ⟨c0, c1, c2, hp0, hp1, hp2, hmemBnd _ (by simp [hcsEq]),
    hmemBnd _ (by simp [hcsEq]), hmemBnd _ (by simp [hcsEq]), hcsEq⟩
private theorem pool_nary_eval (hB : SubEvalBundle d tm ev holds) {i : Nat} (hi : i < d.nNodes)
    {nr : NodeRec} {bcs : List { c : Nat // c < i }} {cs : List Nat} (σ : SmtSort)
    (op' : NodeOp) (u : Value tm.R tm.U tm.D σ)
    (f : Value tm.R tm.U tm.D σ → Value tm.R tm.U tm.D σ → Value tm.R tm.U tm.D σ)
    (g : Nat → Value tm.R tm.U tm.D σ)
    (hnr : d.nodeRec? i = some nr) (har : nr.ar = .pooled) (hU : op' ≠ .dtUpdater)
    (hnb : isBinderNodeOp op' = false) (hni : isIndexedPureOp op' = false)
    (hbcs : extractBoundedPoolChildren? (d.poolForNode i) i nr.a0.toNat nr.a1.toNat = some bcs)
    (hvals : (bcs.map fun x => ev x.1) = cs.map fun c => ⟨σ, g c⟩)
    (hevOp : evalTheoryOp? tm op' (d.nodeSortExt i) (cs.map fun c => ⟨σ, g c⟩) =
      some ⟨σ, foldLeft1 f u (cs.map g)⟩) (hop' : nr.op = op'.toUInt16) :
    ev i = ⟨σ, foldLeft1 f u (cs.map g)⟩ :=
  hB.ctx.poolEq i hi nr op' bcs _ hnr har (by rw [hop']; exact NodeOp.ofUInt16?_toUInt16 op')
    hU hnb hni hbcs (by rw [hvals]; exact hevOp)
private theorem pool_allSort_of (hB : SubEvalBundle d tm ev holds) {i : Nat} (hi : i < d.nNodes)
    {nr : NodeRec} {op : NodeOp} {σ : SmtSort} (hnr : d.nodeRec? i = some nr)
    (har : nr.ar = .pooled) (hop : nr.op = op.toUInt16) (hnU : op ≠ .dtUpdater)
    (hnb : isBinderNodeOp op = false)
    (ht : ∀ (pref : Array ValidNodeInfo) (cs : List Nat), 3 ≤ cs.length →
      (∀ c ∈ cs, c < pref.size) → checkOpTypingB pref op cs (d.nodeSortExt i) = true →
      allEqSort σ (cs.map fun c => if h : c < pref.size then pref[c].sort else .bool) = true) :
    3 ≤ nr.a1.toNat ∧ nr.a0.toNat + nr.a1.toNat ≤ (d.poolForNode i).size ∧
    ∃ (cs : List Nat) (bcs : List { c : Nat // c < i }),
      extractPoolChildren? (d.poolForNode i) i nr.a0.toNat nr.a1.toNat = some cs ∧
      extractBoundedPoolChildren? (d.poolForNode i) i nr.a0.toNat nr.a1.toNat = some bcs ∧
      bcs.map Subtype.val = cs ∧ (∀ c ∈ cs, c < i ∧ d.nodeSortExt c = σ) := by
  rcases pooled_spec_nat hB hi hnr har (by rw [hop]; exact NodeOp.ofUInt16?_toUInt16 op)
    hnU hnb with ⟨h3, hb, pref, cs, hpsz, hsn, hex, hty⟩
  rcases extractBoundedPoolChildren?_of_extractPoolChildren?
    (d.poolForNode i) i nr.a0.toNat nr.a1.toNat cs hex with ⟨bcs, hbcs, hbMap⟩
  rcases extractPoolChildren?_map_range _ _ _ _ hex with ⟨hlen, hmb, _, _⟩
  have hall := ht pref cs (hlen ▸ h3) (fun c hc => hpsz.symm ▸ hmb c hc) hty
  refine ⟨h3, hb, cs, bcs, hex, hbcs, hbMap, fun c hc => ?_⟩
  have hcLt := hmb c hc; have hcP : c < pref.size := hpsz.symm ▸ hcLt
  exact ⟨hcLt, (hsn c hcP).1.symm.trans
    (allEqSort_mem hall (pref[c]'hcP).sort (List.mem_map.mpr ⟨c, hc, by simp [hcP]⟩))⟩

private theorem pool_bvNary (hB : SubEvalBundle d tm ev holds) {i : Nat} (hi : i < d.nNodes)
    {nr : NodeRec} (hnr : d.nodeRec? i = some nr) (har : nr.ar = .pooled)
    (hdom : nr.op = NodeOp.bvand.toUInt16 ∨ nr.op = NodeOp.bvor.toUInt16 ∨
      nr.op = NodeOp.bvxor.toUInt16 ∨ nr.op = NodeOp.bvadd.toUInt16 ∨
      nr.op = NodeOp.bvmul.toUInt16) (w : Nat) (hsI : d.nodeSortExt i = .bv w) :
    let bval := fun (w' : Nat) (k : Nat) => (castDynVal? (.bv w') (ev k)).getD 0#w'
    3 ≤ nr.a1.toNat ∧ nr.a0.toNat + nr.a1.toNat ≤ (d.poolForNode i).size ∧
    ∃ cs : List Nat, extractPoolChildren? (d.poolForNode i) i nr.a0.toNat nr.a1.toNat = some cs ∧
      (∀ c ∈ cs, c < i ∧ d.nodeSortExt c = .bv w) ∧
      (nr.op = NodeOp.bvand.toUInt16 →
        bval w i = foldLeft1 (· &&& ·) (BitVec.allOnes w) (cs.map (bval w))) ∧
      (nr.op = NodeOp.bvor.toUInt16 → bval w i = foldLeft1 (· ||| ·) 0#w (cs.map (bval w))) ∧
      (nr.op = NodeOp.bvxor.toUInt16 → bval w i = foldLeft1 (· ^^^ ·) 0#w (cs.map (bval w))) ∧
      (nr.op = NodeOp.bvadd.toUInt16 → bval w i = foldLeft1 (· + ·) 0#w (cs.map (bval w))) ∧
      (nr.op = NodeOp.bvmul.toUInt16 →
        bval w i = foldLeft1 (· * ·) (BitVec.ofNat w 1) (cs.map (bval w))) := by
  intro bval
  have htBv {op : NodeOp}
      (f : ∀ (p : Array ValidNodeInfo) (c0 c1 : Nat) (rs : List Nat), c0 < p.size →
        checkOpTypingB p op (c0 :: c1 :: rs) (.bv w) = true → allEqSort (.bv w)
          ((c0 :: c1 :: rs).map fun c => if h : c < p.size then p[c].sort else .bool) = true)
      (p : Array ValidNodeInfo) (cs : List Nat) (h3 : 3 ≤ cs.length) (hmb : ∀ c ∈ cs, c < p.size)
      (ht : checkOpTypingB p op cs (d.nodeSortExt i) = true) :
      allEqSort (.bv w) (cs.map fun c => if h : c < p.size then p[c].sort else .bool) = true := by
    rcases cs with _ | ⟨c0, _ | ⟨c1, rs⟩⟩
    · exact absurd h3 (by decide)
    · rw [List.length_singleton] at h3; exact absurd h3 (by decide)
    · rw [hsI] at ht; exact f p c0 c1 rs (hmb c0 List.mem_cons_self) ht
  have mk {op : NodeOp} (h : nr.op = op.toUInt16) (hU : op ≠ .dtUpdater)
      (hnb : isBinderNodeOp op = false)
      (f : ∀ (p : Array ValidNodeInfo) (c0 c1 : Nat) (rs : List Nat), c0 < p.size →
        checkOpTypingB p op (c0 :: c1 :: rs) (.bv w) = true → allEqSort (.bv w)
          ((c0 :: c1 :: rs).map fun c => if h : c < p.size then p[c].sort else .bool) = true) :=
    pool_allSort_of hB hi hnr har h hU hnb (htBv f)
  rcases hdom.elim (fun h => mk h (by decide) rfl fun _ _ _ _ => bvNaryPool_sorts)
    (fun h => h.elim (fun h => mk h (by decide) rfl fun _ _ _ _ => bvNaryPool_sorts)
      (fun h => h.elim (fun h => mk h (by decide) rfl fun _ _ _ _ => bvNaryPool_sorts)
        (fun h => h.elim (fun h => mk h (by decide) rfl fun _ _ _ _ => bvNaryPool_sorts)
          (fun h => mk h (by decide) rfl fun _ _ _ _ => bvNaryPool_sorts)))) with
    ⟨h3, hb, cs, bcs, hex, hbcs, hbMap, hallBv⟩
  have hvals : (bcs.map fun x => ev x.1) = cs.map fun c => ⟨.bv w, bval w c⟩ := by
    rw [← hbMap, List.map_map]; apply List.map_congr_left; rintro ⟨c, hc⟩ hmem
    exact pureDag_ev_typed hB.ctx (Nat.lt_trans hc hi)
      (hallBv c (by rw [← hbMap]; exact List.mem_map.mpr ⟨⟨c, hc⟩, hmem, rfl⟩)).2 0#w
  rcases cs with _ | ⟨c0, tl⟩
  · have hlen := (extractPoolChildren?_map_range _ _ _ _ hex).1
    rw [List.length_nil] at hlen; exact absurd (hlen ▸ h3) (by decide)
  have step (op' : NodeOp) (u : BitVec w) (f : BitVec w → BitVec w → BitVec w)
      (hU : op' ≠ .dtUpdater) (hnb : isBinderNodeOp op' = false)
      (hni : isIndexedPureOp op' = false)
      (hevOp : evalTheoryOp? tm op' (d.nodeSortExt i)
        ((c0 :: tl).map fun c => ⟨.bv w, bval w c⟩) =
        some ⟨.bv w, foldLeft1 f u ((c0 :: tl).map (bval w))⟩) (hop' : nr.op = op'.toUInt16) :
      bval w i = foldLeft1 f u ((c0 :: tl).map (bval w)) := by
    dsimp only [bval]
    rw [pool_nary_eval hB hi (.bv w) op' u f (bval w) hnr har hU hnb hni hbcs hvals hevOp hop',
      castDynVal?_self]; rfl
  exact ⟨h3, hb, c0 :: tl, hex, hallBv,
    step .bvand _ Ops.Bv.bvand (by decide) rfl rfl (eval_naryList_eq (.bv w) _ Ops.Bv.bvand _ _),
    step .bvor _ Ops.Bv.bvor (by decide) rfl rfl (eval_naryList_eq (.bv w) _ Ops.Bv.bvor _ _),
    step .bvxor _ Ops.Bv.bvxor (by decide) rfl rfl (eval_naryList_eq (.bv w) _ Ops.Bv.bvxor _ _),
    step .bvadd _ Ops.Bv.bvadd (by decide) rfl rfl (eval_naryList_eq (.bv w) _ Ops.Bv.bvadd _ _),
    step .bvmul _ Ops.Bv.bvmul (by decide) rfl rfl (eval_naryList_eq (.bv w) _ Ops.Bv.bvmul _ _)⟩
private theorem pool_bvconcat (hB : SubEvalBundle d tm ev holds) {i : Nat} (hi : i < d.nNodes)
    {nr : NodeRec} (hnr : d.nodeRec? i = some nr) (har : nr.ar = .pooled)
    (hop : nr.op = NodeOp.bvconcat.toUInt16) (w : Nat) (hsI : d.nodeSortExt i = .bv w) :
    let bval := fun (w' : Nat) (k : Nat) => (castDynVal? (.bv w') (ev k)).getD 0#w'
    3 ≤ nr.a1.toNat ∧ nr.a0.toNat + nr.a1.toNat ≤ (d.poolForNode i).size ∧
    ∃ cs : List Nat, extractPoolChildren? (d.poolForNode i) i nr.a0.toNat nr.a1.toNat = some cs ∧
      (∀ c ∈ cs, c < i ∧ ∃ cw > 0, d.nodeSortExt c = .bv cw) ∧
      evalDagBvConcatList d bval cs = ⟨w, bval w i⟩ := by
  intro bval
  rcases pooled_spec_nat hB hi hnr har (by rw [hop]; rfl : _ = some .bvconcat)
    (by decide) rfl with ⟨hlen3, hpoolBnd, pref, cs, hpsz, hprefSN, hex, hty⟩
  rcases extractBoundedPoolChildren?_of_extractPoolChildren?
    (d.poolForNode i) i nr.a0.toNat nr.a1.toNat cs hex with ⟨bcs, hbcs, hbMap⟩
  rcases extractPoolChildren?_map_range _ _ _ _ hex with ⟨hlen, hmemBnd, _, _⟩
  have hmapS : (cs.map fun c => if h : c < pref.size then pref[c].sort else .bool) =
      cs.map d.nodeSortExt := List.map_congr_left fun c hc => by
    have hcP : c < pref.size := hpsz.symm ▸ hmemBnd c hc; simp [hcP, (hprefSN c hcP).1]
  have hge2 : ¬ cs.length < 2 := Nat.not_lt.mpr (Nat.le_trans (by decide : 2 ≤ 3) (hlen ▸ hlen3))
  change (if cs.length < 2 then false else
    match sumBvWidths? (cs.map fun c => if h : c < pref.size then pref[c].sort else .bool) with
    | some tw => 1 ≤ tw && tw < maxBvWidth && d.nodeSortExt i == .bv tw
    | none => false) = true at hty
  rw [hmapS, hsI, ite_eq_right hge2] at hty
  rcases cs with _ | ⟨c0, tl⟩; · exact absurd (hlen ▸ hlen3) (by decide)
  dsimp only [List.map, sumBvWidths?] at hty
  cases hs0 : d.nodeSortExt c0 with
  | bv w0 =>
    rw [hs0] at hty; dsimp only at hty
    cases hsum : sumBvWidths?.loop w0 (tl.map d.nodeSortExt) with
    | none => rw [hsum] at hty; cases hty
    | some tw =>
      rw [hsum] at hty; simp only [Bool.and_eq_true, beq_iff_eq, SmtSort.bv.injEq] at hty
      rcases hty with ⟨_, hwEq⟩; subst hwEq
      rcases evalBvConcatLoop_spec hB.ctx tl w0 (bval w0 c0)
        (fun c hc => Nat.lt_trans (hmemBnd c (List.mem_cons_of_mem _ hc)) hi) hsum with
        ⟨htlBv, hfst, hloop⟩
      generalize hres : (tl.foldl
        (fun (p : Σ w : Nat, BitVec w) ck => match d.nodeSortExt ck with
          | .bv wk => ⟨p.1 + wk, p.2 ++ bval wk ck⟩ | _ => ⟨p.1, p.2⟩) ⟨w0, bval w0 c0⟩) = res
        at hfst hloop
      have hc0Lt : c0 < i := hmemBnd c0 List.mem_cons_self
      have hcatEq : evalDagBvConcatList d bval (c0 :: tl) = res := by
        cases tl with
        | nil => dsimp only [evalDagBvConcatList]; rw [hs0, ← hres]; rfl
        | cons _ _ => dsimp only [evalDagBvConcatList]; rw [hs0]; exact hres
      have hev := hB.ctx.poolEq i hi nr .bvconcat bcs ⟨.bv res.1, res.2⟩ hnr har (by rw [hop]; rfl)
        (by decide) rfl rfl hbcs (by
          rw [show (bcs.map fun x => ev x.1) = (c0 :: tl).map ev by
                rw [← hbMap, List.map_map]; rfl]
          dsimp only [List.map]; rw [pureDag_ev_typed hB.ctx (Nat.lt_trans hc0Lt hi) hs0 0#w0]
          exact eval_bvConcat_eq hloop)
      refine ⟨hlen3, hpoolBnd, c0 :: tl, hex, fun c hc => ?_, ?_⟩
      · rcases List.mem_cons.mp hc with rfl | hmem
        · exact ⟨hc0Lt, w0, (dag_nodeSortExt_bv_bounds d hs0).1, hs0⟩
        · exact ⟨hmemBnd c (List.mem_cons_of_mem _ hmem), htlBv c hmem⟩
      · rw [hcatEq]; rcases res with ⟨rw, rv⟩
        dsimp only at hfst hev; subst hfst; dsimp only [bval]; rw [hev, castDynVal?_self]; rfl
  | _ => rw [hs0] at hty; cases hty

private theorem in1_bv1_eval (hB : SubEvalBundle d tm ev holds) {i : Nat} (hi : i < d.nNodes)
    {nr : NodeRec} (op : NodeOp) (σ : SmtSort)
    (f : ∀ w, BitVec w → Value tm.R tm.U tm.D σ) (hnr : d.nodeRec? i = some nr)
    (har : nr.ar = .inline1) (hop : nr.op = op.toUInt16) (hni : isIndexedPureOp op = false)
    (hc0 : nr.a0.toNat < i)
    (htyOp : ∀ (pref : Array ValidNodeInfo) (hc0 : nr.a0.toNat < pref.size),
      checkOpTypingB pref op [nr.a0.toNat] (d.nodeSortExt i) = true →
      ∃ w, pref[nr.a0.toNat].sort = .bv w)
    (hevOp : ∀ w (x : BitVec w), evalTheoryOp? tm op (d.nodeSortExt i) [⟨.bv w, x⟩] =
      some ⟨σ, f w x⟩) :
    ∃ w, 0 < w ∧ w < 2 ^ 28 ∧ d.nodeSortExt nr.a0.toNat = .bv w ∧
      ev i = ⟨σ, f w ((castDynVal? (.bv w) (ev nr.a0.toNat)).getD 0#w)⟩ := by
  have hopS : NodeOp.ofUInt16? nr.op = some op := by rw [hop]; exact NodeOp.ofUInt16?_toUInt16 op
  rcases pureDag_in1_spec hB.ctx hi hnr har hopS with ⟨_, pref, hpsz, hprefS, hty⟩
  have hc0P : nr.a0.toNat < pref.size := hpsz.symm ▸ hc0
  rcases htyOp pref hc0P hty with ⟨w, hs0P⟩
  have hs0 := (hprefS _ hc0P).symm.trans hs0P; have hw := dag_nodeSortExt_bv_bounds d hs0
  refine ⟨w, hw.1, hw.2, hs0, hB.ctx.in1Eq i hi nr op _ hnr har hopS hni hc0 ?_⟩
  exact (congrArg (fun v => evalTheoryOp? tm op (d.nodeSortExt i) [v])
    (pureDag_ev_typed hB.ctx (Nat.lt_trans hc0 hi) hs0 0#w)).trans
    (hevOp w ((castDynVal? (.bv w) (ev nr.a0.toNat)).getD 0#w))
private theorem bvIdx_step (hB : SubEvalBundle d tm ev holds) {i : Nat} (hi : i < d.nNodes)
    {nr : NodeRec} {op : NodeOp} {Q P : Nat → Nat → Prop} (hnr : d.nodeRec? i = some nr)
    (har : nr.ar = .inline2) (hop : nr.op = op.toUInt16) (hnT : op ≠ .dtTester)
    (htyOp : ∀ (pref : Array ValidNodeInfo) (hc0 : nr.a0.toNat < pref.size)
      (hc1 : nr.a1.toNat < pref.size),
      checkOpTypingB pref op [nr.a0.toNat, nr.a1.toNat] (d.nodeSortExt i) = true →
      ∃ xw, pref[nr.a1.toNat].sort = .bv xw ∧ ∀ k, pref[nr.a0.toNat].natLit? = some k → Q xw k)
    (hkP : nr.a0.toNat < i → nr.a1.toNat < i → ∀ (xw : Nat), d.nodeSortExt nr.a1.toNat = .bv xw →
      ∀ (k : Nat), d.natLitAt? nr.a0.toNat = some k → Q xw k → P xw k) :
    nr.a0.toNat < i ∧ nr.a1.toNat < i ∧
    ∃ xw > 0, d.nodeSortExt nr.a1.toNat = .bv xw ∧
      ∀ k, d.natLitAt? nr.a0.toNat = some k → P xw k := by
  have hopS : NodeOp.ofUInt16? nr.op = some op := by rw [hop]; exact NodeOp.ofUInt16?_toUInt16 op
  rcases in2_spec_nat hB hi hnr har hopS hnT with ⟨hc0, hc1, pref, hpsz, hprefSN, hty⟩
  have hc0P : nr.a0.toNat < pref.size := hpsz.symm ▸ hc0
  have hc1P : nr.a1.toNat < pref.size := hpsz.symm ▸ hc1
  rcases htyOp pref hc0P hc1P hty with ⟨xw, hs1P, hQ⟩
  have hs1 := (hprefSN _ hc1P).1.symm.trans hs1P
  exact ⟨hc0, hc1, xw, (dag_nodeSortExt_bv_bounds d hs1).1, hs1, fun k hk =>
    hkP hc0 hc1 xw hs1 k hk (hQ k ((hprefSN _ hc0P).2.trans hk))⟩
end ArtHom
public theorem artDagHom_of_subEvalBundle {d : DagView} {tm : TheoryModel}
    {ev : Nat → DynVal tm.R tm.U tm.D} {holds : Nat → Prop}
    (hB : SubEvalBundle d tm ev holds) :
    ArtDagHom d (fun w i => (castDynVal? (.bv w) (ev i)).getD 0#w)
      (fun i => (castDynVal? .int (ev i)).getD 0) holds where
  bvWidthPos := fun _ _ _ hs => dag_nodeSortExt_bv_bounds d hs
  intLit := fun i hi nr limbs hnr har hl => hB.intHom.1 i hi nr limbs hnr har hl
  bvLit := fun i hi nr limbs w hnr hs har hop hl => (hB.bvHom w).1 i hi nr limbs hnr hs har hop hl
  litBound := fun i hi nr hnr har _ => by
    rcases hB.ctx.nodeValid i hi nr hnr (fun h => by cases h.1.symm.trans har)
      (fun h => by cases h.1.symm.trans har) (by rw [har]; decide) (by rw [har]; decide) with
      ⟨_, locSorts, _, _, _, _, _, hvn⟩
    unfold validateNodeRec? at hvn
    by_cases hs : nr.sortId.toNat < locSorts.size; rotate_left; · simp [hs] at hvn
    simp only [hs, ↓reduceDIte] at hvn
    cases hopS : NodeOp.ofUInt16? nr.op with
    | none => simp [hopS] at hvn
    | some _ =>
      simp only [hopS, har, Bind.bind, Option.bind] at hvn
      by_cases hgt : nr.a0.toNat + nr.a1.toNat > (d.litsForNode i).size
      · simp [hgt] at hvn
      · exact Nat.le_of_not_lt hgt
  boolConst := hB.boolConst
  in1 := fun i hi nr hnr har => by
    let bval := fun (w : Nat) (k : Nat) => (castDynVal? (.bv w) (ev k)).getD 0#w
    have hc0 : nr.a0.toNat < i := by
      rcases hB.ctx.nodeValid i hi nr hnr (fun h => by cases h.1.symm.trans har)
        (fun h => by cases h.1.symm.trans har) (by rw [har]; decide) (by rw [har]; decide) with
        ⟨_, locSorts, _, pref, hpsz, _, _, hvn⟩
      unfold validateNodeRec? at hvn
      by_cases hs : nr.sortId.toNat < locSorts.size; rotate_left; · simp [hs] at hvn
      simp only [hs, ↓reduceDIte] at hvn
      cases hop : NodeOp.ofUInt16? nr.op with
      | none => simp [hop] at hvn
      | some op =>
        simp only [hop, har, Bind.bind, Option.bind] at hvn
        by_cases hbad : (isNonOpNodeTag op || isBinderNodeOp op ||
            decide (nr.a0.toNat ≥ pref.size) || nr.a1 != 0) = true
        · simp [hbad] at hvn
        · simp only [Bool.or_eq_true, decide_eq_true_eq, _root_.not_or] at hbad
          exact hpsz ▸ Nat.lt_of_not_le hbad.1.2
    have ha0Lt := Nat.lt_trans hc0 hi
    refine ⟨hc0, ?_, fun hop => ⟨(pureDag_holds_not hB.ctx hnr har hop).2.2.2.1,
      (pureDag_holds_not hB.ctx hnr har hop).2.2.2.2⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro hop; have hopS : NodeOp.ofUInt16? nr.op = some .purify := by rw [hop]; rfl
      rcases pureDag_in1_spec hB.ctx hi hnr har hopS with ⟨_, pref, hpsz, hprefS, hty⟩
      have hc0P : nr.a0.toNat < pref.size := hpsz.symm ▸ hc0
      change (match ([nr.a0.toNat].map fun c => if h : c < pref.size then pref[c].sort else .bool)
        with | [s] => d.nodeSortExt i == s | _ => false) = true at hty
      rw [map_cs1 pref hc0P, beq_iff_eq] at hty; have hsEq := (hprefS _ hc0P).symm.trans hty.symm
      refine ⟨fun w hsI => ?_, fun hsI => ?_⟩
      · have hs0 := hsEq.trans hsI
        have hev := hB.ctx.in1Eq i hi nr .purify ⟨.bv w, bval w nr.a0.toNat⟩ hnr har hopS rfl hc0
          (by rw [pureDag_ev_typed hB.ctx ha0Lt hs0 0#w]; rfl)
        exact ⟨hs0, by rw [hev, castDynVal?_self]; rfl⟩
      · have hs0 := hsEq.trans hsI
        have hev := hB.ctx.in1Eq i hi nr .purify ⟨.bool, holds nr.a0.toNat⟩ hnr har hopS rfl hc0
          (by rw [pureDag_ev_bool hB.ctx ha0Lt hs0]; rfl)
        exact ⟨hs0, (hB.ctx.holdsEq i hi).trans (by rw [hev]; rfl)⟩
    · intro hop w hsI; have hopS : NodeOp.ofUInt16? nr.op = some .bvnot := by rw [hop]; rfl
      rcases pureDag_in1_spec hB.ctx hi hnr har hopS with ⟨_, pref, hpsz, hprefS, hty⟩
      have hc0P : nr.a0.toNat < pref.size := hpsz.symm ▸ hc0; rw [hsI] at hty
      have hs0 := (hprefS _ hc0P).symm.trans (bvUnary1_sorts hc0P hty)
      have hev := hB.ctx.in1Eq i hi nr .bvnot ⟨.bv w, ~~~(bval w nr.a0.toNat)⟩ hnr har hopS rfl hc0
        (by rw [pureDag_ev_typed hB.ctx ha0Lt hs0 0#w]; rfl)
      exact ⟨hs0, by rw [hev, castDynVal?_self]; rfl⟩
    · intro hop w hsI; have hopS : NodeOp.ofUInt16? nr.op = some .bvneg := by rw [hop]; rfl
      rcases pureDag_in1_spec hB.ctx hi hnr har hopS with ⟨_, pref, hpsz, hprefS, hty⟩
      have hc0P : nr.a0.toNat < pref.size := hpsz.symm ▸ hc0; rw [hsI] at hty
      exact ⟨(hprefS _ hc0P).symm.trans (bvUnary1_sorts hc0P hty),
        ((hB.bvHom w).2 i hi nr hnr hsI).1 har hop⟩
    · intro hop; rcases in1_bv1_eval hB hi .bvnego .bool (fun _ x => Bv.bvnego x) hnr har hop rfl
        hc0 (fun _ => bv1_exists_sort) (fun _ _ => rfl) with ⟨w, hw, _, hs0, hev⟩
      exact ⟨w, hw, hs0, (hB.ctx.holdsEq i hi).trans (by rw [hev]; rfl)⟩
    · intro hop; rcases in1_bv1_eval hB hi .bvSize .int (fun w _ => (w : Int)) hnr har hop rfl hc0
        (fun _ => bv1_exists_sort) (fun _ _ => rfl) with ⟨w, hw1, hw2, hs0, hev⟩
      exact ⟨w, hw1, hw2, hs0, by rw [hev, castDynVal?_self]; rfl⟩
    · intro hop; rcases in1_bv1_eval hB hi .ubvToInt .int (fun _ x => (x.toNat : Int)) hnr har hop
        rfl hc0 (fun _ => bv1_exists_sort) (fun _ _ => rfl) with ⟨w, hw, _, hs0, hev⟩
      exact ⟨w, hw, hs0, by rw [hev, castDynVal?_self]; rfl⟩
    · intro hop; rcases in1_bv1_eval hB hi .sbvToInt .int (fun _ x => x.toInt) hnr har hop rfl hc0
        (fun _ => bv1_exists_sort) (fun _ _ => rfl) with ⟨w, hw, _, hs0, hev⟩
      exact ⟨w, hw, hs0, by rw [hev, castDynVal?_self]; rfl⟩
  in2Bv := fun _ hi _ _ _ hnr har hsI heval => by
    unfold evalArtBvBinOp? at heval
    repeat (
      rcases peelIteSome heval with ⟨h, r⟩ | ⟨_, heval⟩
      · first
        | exact in2Bv_step hB hi hnr har hsI h (by decide) rfl r (fun _ => bvNary2_sorts)
            (eval_bvNary2_eq _ _ _ _)
        | exact in2Bv_step hB hi hnr har hsI h (by decide) rfl r (fun _ => bvBin2_sorts)
            (eval_castBv (σ := .bv _) _ _))
    cases heval
  in2ConcatComp := fun i hi nr hnr har => by
    let bval := fun (w : Nat) (k : Nat) => (castDynVal? (.bv w) (ev k)).getD 0#w
    constructor
    · intro hop
      rcases in2_typing hB hi .bvconcat hnr har hop (by decide) with
        ⟨hc0, hc1, hopS, pref, hc0P, hc1P, h0E, h1E, hty⟩
      change (if ([nr.a0.toNat, nr.a1.toNat] : List Nat).length < 2 then false else
        match sumBvWidths? ([nr.a0.toNat, nr.a1.toNat].map fun c =>
            if h : c < pref.size then pref[c].sort else .bool) with
        | some tw => 1 ≤ tw && tw < maxBvWidth && d.nodeSortExt i == .bv tw
        | none => false) = true at hty
      rw [List.length_cons, List.length_cons, List.length_nil, ite_eq_right (Nat.lt_irrefl 2),
        map_cs2 pref hc0P hc1P] at hty
      cases hs0P : pref[nr.a0.toNat].sort with
      | bv w0 => cases hs1P : pref[nr.a1.toNat].sort with
        | bv w1 =>
          rw [hs0P, hs1P] at hty; dsimp only [sumBvWidths?, sumBvWidths?.loop] at hty
          simp only [Bool.and_eq_true, beq_iff_eq] at hty
          have hs0 := h0E.symm.trans hs0P; have hs1 := h1E.symm.trans hs1P
          have hev := hB.ctx.in2Eq i hi nr .bvconcat
            ⟨.bv (w0 + w1), bval w0 nr.a0.toNat ++ bval w1 nr.a1.toNat⟩ hnr har hopS (by decide)
            rfl hc0 hc1 (by rw [pureDag_ev_typed hB.ctx (Nat.lt_trans hc0 hi) hs0 0#w0,
                                pureDag_ev_typed hB.ctx (Nat.lt_trans hc1 hi) hs1 0#w1]; rfl)
          exact ⟨w0, w1, (dag_nodeSortExt_bv_bounds d hs0).1, (dag_nodeSortExt_bv_bounds d hs1).1,
            hc0, hc1, hs0, hs1, hty.2, by rw [hev, castDynVal?_self]; rfl⟩
        | _ => rw [hs0P, hs1P] at hty; cases hty
      | _ => rw [hs0P] at hty; cases hty
    · intro hop
      rcases in2_typing hB hi .bvcomp hnr har hop (by decide) with
        ⟨hc0, hc1, hopS, pref, hc0P, hc1P, h0E, h1E, hty⟩
      rcases bvPair2_sorts (g := fun _ => d.nodeSortExt i == .bv 1) hc0P hc1P hty with
        ⟨w0, hs0P, hs1P, hsIEq⟩
      have hs0 := h0E.symm.trans hs0P; have hs1 := h1E.symm.trans hs1P
      have hev := hB.ctx.in2Eq i hi nr .bvcomp
        ⟨.bv 1, Bv.bvcomp (bval w0 nr.a0.toNat) (bval w0 nr.a1.toNat)⟩ hnr har hopS (by decide)
        rfl hc0 hc1 (by rw [pureDag_ev_typed hB.ctx (Nat.lt_trans hc0 hi) hs0 0#w0,
                            pureDag_ev_typed hB.ctx (Nat.lt_trans hc1 hi) hs1 0#w0]
                        exact eval_castBv (σ := .bv 1) (Bv.bvcomp (bval w0 nr.a0.toNat)) _)
      exact ⟨w0, (dag_nodeSortExt_bv_bounds d hs0).1, hc0, hc1, hs0, hs1, beq_iff_eq.mp hsIEq,
        by rw [hev, castDynVal?_self]; rfl⟩
  in2Idx := fun i hi nr hnr har => by
    have hidx1 := hB.idxBv.1 i hi nr hnr har
    refine ⟨?_,
      fun hop => bvIdx_step hB hi hnr har hop (by decide) (fun _ => bvExtend2_sorts)
        (fun hc0 hc1 xw hs1 k hk h => ⟨h, (hidx1.2 xw k hc0 hc1 hs1 hk).1 hop h⟩),
      fun hop => bvIdx_step hB hi hnr har hop (by decide) (fun _ => bvExtend2_sorts)
        (fun hc0 hc1 xw hs1 k hk h => ⟨h, (hidx1.2 xw k hc0 hc1 hs1 hk).2.1 hop h⟩),
      fun hop => bvIdx_step hB hi hnr har hop (by decide) (fun _ => bvRepeat2_sorts)
        (fun hc0 hc1 xw hs1 k hk h => ⟨h.1, h.2, (hidx1.2 xw k hc0 hc1 hs1 hk).2.2.1 hop h.2⟩),
      fun hop => bvIdx_step hB hi hnr har hop (by decide) (fun _ => bvRotate2_sorts)
        (fun hc0 hc1 xw hs1 k hk h => ⟨h, (hidx1.2 xw k hc0 hc1 hs1 hk).2.2.2.1 hop h⟩),
      fun hop => bvIdx_step hB hi hnr har hop (by decide) (fun _ => bvRotate2_sorts)
        (fun hc0 hc1 xw hs1 k hk h => ⟨h, (hidx1.2 xw k hc0 hc1 hs1 hk).2.2.2.2 hop h⟩)⟩
    intro hop
    rcases in2_spec_nat hB hi hnr har (by rw [hop]; rfl : _ = some .intToBv) (by decide) with
      ⟨hc0, hc1, pref, hpsz, hprefSN, hty⟩
    have hc0P : nr.a0.toNat < pref.size := hpsz.symm ▸ hc0
    have hc1P : nr.a1.toNat < pref.size := hpsz.symm ▸ hc1
    change (match [nr.a0.toNat, nr.a1.toNat], ([nr.a0.toNat, nr.a1.toNat].map fun c =>
        if h : c < pref.size then pref[c].sort else .bool) with
      | [cW, _], [.int, .int] =>
        match (if h : cW < pref.size then pref[cW].natLit? else none) with
        | some w => 1 ≤ w && w < maxBvWidth && d.nodeSortExt i == .bv w | none => false
      | _, _ => false) = true at hty
    rw [map_cs2 pref hc0P hc1P] at hty
    cases hs0P : pref[nr.a0.toNat].sort <;> rw [hs0P] at hty <;> try cases hty
    cases hs1P : pref[nr.a1.toNat].sort <;> rw [hs1P] at hty <;> try cases hty
    have hs1 := (hprefSN _ hc1P).1.symm.trans hs1P
    refine ⟨hc0, hc1, hs1, fun k hk => ?_⟩
    simp only [hc0P, ↓reduceDIte, (hprefSN _ hc0P).2, hk, Bool.and_eq_true, decide_eq_true_eq,
      beq_iff_eq] at hty
    exact ⟨hty.1.1, hty.2, hidx1.1 hop hc0 hc1 hs1 k hk hty.2⟩
  in2BoolCmp := fun i hi nr hnr har => by
    refine ⟨in2_binBool hB hi hnr har (Or.inl ⟨rfl, rfl⟩) (by decide),
      in2_binBool hB hi hnr har (Or.inr (Or.inl ⟨rfl, rfl⟩)) (by decide),
      in2_binBool hB hi hnr har (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))) (by decide),
      in2_binBool hB hi hnr har (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))) (by decide),
      ?_, ?_, ?_, ?_, ?_⟩
    · intro hop
      rcases pureDag_holds_eq_any hB.ctx hnr har hop with ⟨hc0, hc1, hsEq, hiff⟩
      have ha0Lt := Nat.lt_trans hc0 hi; have ha1Lt := Nat.lt_trans hc1 hi
      exact ⟨hc0, hc1, hsEq,
        fun hs0 => hiff.trans
          (pureDag_ev_eq_typed_iff hB.ctx ha0Lt ha1Lt hs0 (hsEq.symm.trans hs0) 0),
        fun hs0 => (pureDag_holds_eq_bool hB.ctx hnr har hop hs0).trans
          ⟨fun h => h ▸ Iff.rfl, propext⟩,
        fun w hs0 => hiff.trans
          (pureDag_ev_eq_typed_iff hB.ctx ha0Lt ha1Lt hs0 (hsEq.symm.trans hs0) 0#w)⟩
    · intro hop
      rcases pureDag_holds_distinct_any hB.ctx hnr har hop with ⟨hc0, hc1, hsEq, hiff⟩
      have ha0Lt := Nat.lt_trans hc0 hi; have ha1Lt := Nat.lt_trans hc1 hi
      refine ⟨hc0, hc1, hsEq, fun hs0 => ?_, fun w hs0 => hiff.trans (not_congr
        (pureDag_ev_eq_typed_iff hB.ctx ha0Lt ha1Lt hs0 (hsEq.symm.trans hs0) 0#w))⟩
      rw [pureDag_ev_bool hB.ctx ha0Lt hs0,
          pureDag_ev_bool hB.ctx ha1Lt (hsEq.symm.trans hs0)] at hiff
      exact hiff.trans ⟨fun hne hI => hne (congrArg (Sigma.mk SmtSort.bool) (propext hI)),
        fun hne hE => hne (eq_of_heq (Sigma.mk.inj hE).2 ▸ Iff.rfl)⟩
    · intro hcmp hneEq
      rcases hcmp.elim (fun h => in2_intCmp_sorts hB hi .intLe hnr har h (by decide)
          (fun _ => intCmp2_sorts)) (fun h => h.elim
        (fun h => in2_intCmp_sorts hB hi .intLt hnr har h (by decide) (fun _ => intCmp2_sorts))
        (fun h => h.elim
          (fun h => in2_intCmp_sorts hB hi .intGe hnr har h (by decide) (fun _ => intCmp2_sorts))
          (fun h => h.elim
            (fun h => in2_intCmp_sorts hB hi .intGt hnr har h (by decide) (fun _ => intCmp2_sorts))
            (fun h => (hneEq h).elim)))) with ⟨hc0, hc1, hs0, hs1⟩
      have hiff := pureDag_holds_intCmp_iff hB.ctx hnr har hs0 hs1 hcmp
      have hne (a b : NodeOp) (h : a.toUInt16 ≠ b.toUInt16) : (a.toUInt16 = b.toUInt16) ↔ False :=
        iff_false_intro h
      exact ⟨hc0, hc1, hs0, hs1, fun h => by simpa [h] using hiff,
        fun h => by rw [h] at hiff; simpa [hne .intLt .intLe (by decide)] using hiff,
        fun h => by
          rw [h] at hiff
          simpa [hne .intGe .intLe (by decide), hne .intGe .intLt (by decide)] using hiff,
        fun h => by
          rw [h] at hiff
          simpa [hne .intGt .intLe (by decide), hne .intGt .intLt (by decide),
            hne .intGt .intGe (by decide)] using hiff⟩
    · rintro P ⟨w, _, hs0, heval⟩
      unfold evalArtBvPredOp? at heval
      repeat (
        rcases peelIteSome heval with ⟨h, hP⟩ | ⟨_, heval⟩
        · exact bvPred_step hB hi hnr har hs0 h (by decide) rfl hP
            (fun _ => bvCmp2_sorts) (eval_castBv (σ := .bool) _ _))
      cases heval
    · rintro ⟨hlo, hhi⟩
      let g := fun op (h : nr.op = op.toUInt16) hT ht => bvPred_typing hB hi op hnr har h hT ht
      match hsub : nr.op.toNat - 0x005C with
      | 0  => exact g .bvult (u16_eq_of_sub hlo hsub rfl) (by decide) (fun _ => bvCmp2_sorts)
      | 1  => exact g .bvule (u16_eq_of_sub hlo hsub rfl) (by decide) (fun _ => bvCmp2_sorts)
      | 2  => exact g .bvugt (u16_eq_of_sub hlo hsub rfl) (by decide) (fun _ => bvCmp2_sorts)
      | 3  => exact g .bvuge (u16_eq_of_sub hlo hsub rfl) (by decide) (fun _ => bvCmp2_sorts)
      | 4  => exact g .bvslt (u16_eq_of_sub hlo hsub rfl) (by decide) (fun _ => bvCmp2_sorts)
      | 5  => exact g .bvsle (u16_eq_of_sub hlo hsub rfl) (by decide) (fun _ => bvCmp2_sorts)
      | 6  => exact g .bvsgt (u16_eq_of_sub hlo hsub rfl) (by decide) (fun _ => bvCmp2_sorts)
      | 7  => exact g .bvsge (u16_eq_of_sub hlo hsub rfl) (by decide) (fun _ => bvCmp2_sorts)
      | 8  => exact g .bvuaddo (u16_eq_of_sub hlo hsub rfl) (by decide) (fun _ => bvCmp2_sorts)
      | 9  => exact g .bvsaddo (u16_eq_of_sub hlo hsub rfl) (by decide) (fun _ => bvCmp2_sorts)
      | 10 => exact g .bvumulo (u16_eq_of_sub hlo hsub rfl) (by decide) (fun _ => bvCmp2_sorts)
      | 11 => exact g .bvsmulo (u16_eq_of_sub hlo hsub rfl) (by decide) (fun _ => bvCmp2_sorts)
      | 12 => exact g .bvusubo (u16_eq_of_sub hlo hsub rfl) (by decide) (fun _ => bvCmp2_sorts)
      | 13 => exact g .bvssubo (u16_eq_of_sub hlo hsub rfl) (by decide) (fun _ => bvCmp2_sorts)
      | 14 => exact g .bvsdivo (u16_eq_of_sub hlo hsub rfl) (by decide) (fun _ => bvCmp2_sorts)
      | n + 15 =>
        have hle14 : nr.op.toNat - 0x005C ≤ 14 := Nat.sub_le_sub_right hhi 0x005C
        rw [hsub] at hle14
        exact absurd hle14 (Nat.not_le.mpr
          (Nat.lt_of_lt_of_le (by decide : 14 < 15) (Nat.le_add_left 15 n)))
  pooled := fun i hi nr hnr har => by
    let bval := fun (w : Nat) (k : Nat) => (castDynVal? (.bv w) (ev k)).getD 0#w
    refine ⟨?_, ?_, ?_, pool_bvNary hB hi hnr har, pool_bvconcat hB hi hnr har⟩
    · intro hop ha3; have ha3N : nr.a1.toNat = 3 := by rw [ha3]; rfl
      rcases pooled_spec_nat hB hi hnr har (by rw [hop]; rfl : _ = some .bvextract)
        (by decide) rfl with ⟨_, hpoolBnd, pref, cs, hpsz, hprefSN, hex, hty⟩
      rw [ha3N] at hpoolBnd hex
      rcases pool3_of_extract hex with ⟨cHi, cLo, cX, hp0, hp1, hp2, hc0, hc1, hc2, hcsEq⟩
      have hc0P : cHi.toNat < pref.size := hpsz.symm ▸ hc0
      have hc1P : cLo.toNat < pref.size := hpsz.symm ▸ hc1
      have hc2P : cX.toNat < pref.size := hpsz.symm ▸ hc2
      rw [hcsEq] at hty
      change (match [cHi.toNat, cLo.toNat, cX.toNat],
          ([cHi.toNat, cLo.toNat, cX.toNat].map fun c =>
            if h : c < pref.size then pref[c].sort else .bool) with
        | [cHi', cLo', _], [.int, .int, .bv xw] =>
          match (if h : cHi' < pref.size then pref[cHi'].natLit? else none),
                (if h : cLo' < pref.size then pref[cLo'].natLit? else none) with
          | some hiN, some loN => loN ≤ hiN && hiN < xw && d.nodeSortExt i == .bv (hiN - loN + 1)
          | _, _ => false
        | _, _ => false) = true at hty
      rw [map_cs3 pref hc0P hc1P hc2P] at hty
      cases hs0P : pref[cHi.toNat].sort <;> rw [hs0P] at hty <;> try cases hty
      cases hs1P : pref[cLo.toNat].sort <;> rw [hs1P] at hty <;> try cases hty
      cases hs2P : pref[cX.toNat].sort with
      | bv xw =>
        rw [hs2P] at hty; have hsX := (hprefSN _ hc2P).1.symm.trans hs2P
        refine ⟨hpoolBnd, cHi, cLo, cX, xw, hp0, hp1, hp2, hc0, hc1, hc2,
          (dag_nodeSortExt_bv_bounds d hsX).1, hsX, fun lo w hlo hsI => ?_⟩
        simp only [hc0P, hc1P, ↓reduceDIte, (hprefSN _ hc0P).2, (hprefSN _ hc1P).2, hlo] at hty
        cases hhi : d.natLitAt? cHi.toNat with
        | none => rw [hhi] at hty; cases hty
        | some hiN =>
          rw [hhi, hsI] at hty
          simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, SmtSort.bv.injEq] at hty
          rcases hty with ⟨⟨hloHi, hhiLt⟩, hwEq⟩; subst hwEq
          refine ⟨Nat.succ_pos _, ?_, hB.idxBv.2 i hi nr cHi cLo cX xw hiN lo hnr har hop ha3
            hp0 hp1 hp2 hc0 hc1 hc2 hsX hhi hlo hsI⟩
          rw [← Nat.add_assoc, Nat.add_sub_of_le hloHi]; exact hhiLt
      | _ => rw [hs2P] at hty; cases hty
    · intro hop ha3; have ha3N : nr.a1.toNat = 3 := by rw [ha3]; rfl
      rcases pooled_spec_nat hB hi hnr har (by rw [hop]; rfl : _ = some .ite)
        (by decide) rfl with ⟨_, hpoolBnd, pref, cs, hpsz, hprefSN, hex, hty⟩
      rcases extractBoundedPoolChildren?_of_extractPoolChildren?
        (d.poolForNode i) i nr.a0.toNat nr.a1.toNat cs hex with ⟨bcs, hbcs, hbMap⟩
      rw [ha3N] at hpoolBnd hex
      rcases pool3_of_extract hex with ⟨c0, c1, c2, hp0, hp1, hp2, hc0, hc1, hc2, hcsEq⟩
      have hc0P : c0.toNat < pref.size := hpsz.symm ▸ hc0
      have hc1P : c1.toNat < pref.size := hpsz.symm ▸ hc1
      have hc2P : c2.toNat < pref.size := hpsz.symm ▸ hc2
      rw [hcsEq] at hty
      change (match ([c0.toNat, c1.toNat, c2.toNat].map fun c =>
          if h : c < pref.size then pref[c].sort else .bool) with
        | [.bool, s1, s2] => s1 == s2 && d.nodeSortExt i == s1 | _ => false) = true at hty
      rw [map_cs3 pref hc0P hc1P hc2P] at hty
      cases hs0P : pref[c0.toNat].sort <;> rw [hs0P] at hty <;> try cases hty
      simp only [Bool.and_eq_true, beq_iff_eq] at hty
      have hs0 := (hprefSN _ hc0P).1.symm.trans hs0P
      have hs1 := (hprefSN _ hc1P).1.symm.trans hty.2.symm
      have hs2 := (hprefSN _ hc2P).1.symm.trans (hty.1.symm.trans hty.2.symm)
      have hbMapEq : (bcs.map fun x => ev x.1) = [ev c0.toNat, ev c1.toNat, ev c2.toNat] := by
        have h1 : (bcs.map fun x => ev x.1) = cs.map ev := by rw [← hbMap, List.map_map]; rfl
        rw [h1, hcsEq]; rfl
      refine ⟨hpoolBnd, c0, c1, c2, hp0, hp1, hp2, hc0, hc1, hc2, hs0, hs1, hs2,
        fun hsI => ?_, fun w hsI => ?_⟩
      · have hev := hB.ctx.poolEq i hi nr .ite bcs
          ⟨.bool, Core.smtIte (holds c0.toNat) (holds c1.toNat) (holds c2.toNat)⟩
          hnr har (by rw [hop]; rfl) (by decide) rfl rfl hbcs
          (by rw [hbMapEq, pureDag_ev_bool hB.ctx (Nat.lt_trans hc0 hi) hs0,
                  pureDag_ev_bool hB.ctx (Nat.lt_trans hc1 hi) (hs1.trans hsI),
                  pureDag_ev_bool hB.ctx (Nat.lt_trans hc2 hi) (hs2.trans hsI)]
              exact eval_ite_eq .bool (holds c0.toNat) (holds c1.toNat) (holds c2.toNat))
        exact (hB.ctx.holdsEq i hi).trans
          (by rw [hev]; dsimp only [dynHolds]; rw [smtIte_eq_decide])
      · have hev := hB.ctx.poolEq i hi nr .ite bcs
          ⟨.bv w, Core.smtIte (holds c0.toNat) (bval w c1.toNat) (bval w c2.toNat)⟩
          hnr har (by rw [hop]; rfl) (by decide) rfl rfl hbcs
          (by rw [hbMapEq, pureDag_ev_bool hB.ctx (Nat.lt_trans hc0 hi) hs0,
                  pureDag_ev_typed hB.ctx (Nat.lt_trans hc1 hi) (hs1.trans hsI) 0#w,
                  pureDag_ev_typed hB.ctx (Nat.lt_trans hc2 hi) (hs2.trans hsI) 0#w]
              exact eval_ite_eq (.bv w) (holds c0.toNat) (bval w c1.toNat) (bval w c2.toNat))
        rw [hev, castDynVal?_self, Option.getD_some, smtIte_eq_decide]
    · intro hdom
      have mk {op : NodeOp} (h : nr.op = op.toUInt16) (hU : op ≠ .dtUpdater)
          (hnb : isBinderNodeOp op = false)
          (ht : ∀ (p : Array ValidNodeInfo) (cs : List Nat), 3 ≤ cs.length →
            (∀ c ∈ cs, c < p.size) → checkOpTypingB p op cs (d.nodeSortExt i) = true →
            allEqSort .bool (cs.map fun c => if h : c < p.size then p[c].sort else .bool) = true) :=
        pool_allSort_of hB hi hnr har h hU hnb ht
      rcases hdom.elim
        (fun h => mk h (by decide) rfl fun _ _ _ _ ht =>
          ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp ht).1).2)
        (fun h => h.elim
          (fun h => mk h (by decide) rfl fun _ _ _ _ ht =>
            ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp ht).1).2)
          (fun h => mk h (by decide) rfl fun _ _ _ _ ht =>
            ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp ht).1).2)) with
        ⟨h3, hb, cs, bcs, hex, hbcs, hbMap, hallBool⟩
      have hvals : (bcs.map fun x => ev x.1) = cs.map fun c => ⟨.bool, holds c⟩ := by
        rw [← hbMap, List.map_map]; apply List.map_congr_left; rintro ⟨c, hc⟩ hmem
        exact pureDag_ev_bool hB.ctx (Nat.lt_trans hc hi)
          (hallBool c (by rw [← hbMap]; exact List.mem_map.mpr ⟨⟨c, hc⟩, hmem, rfl⟩)).2
      have step (op' : NodeOp) (u : Prop) (f : Prop → Prop → Prop) (hU : op' ≠ .dtUpdater)
          (hnb : isBinderNodeOp op' = false) (hni : isIndexedPureOp op' = false)
          (hevOp : evalTheoryOp? tm op' (d.nodeSortExt i) (cs.map fun c => ⟨.bool, holds c⟩) =
            some ⟨.bool, foldLeft1 f u (cs.map holds)⟩) (hop' : nr.op = op'.toUInt16) :
          holds i ↔ foldLeft1 f u (cs.map holds) :=
        (hB.ctx.holdsEq i hi).trans (by
          rw [pool_nary_eval hB hi .bool op' u f holds hnr har hU hnb hni hbcs hvals hevOp hop']
          rfl)
      exact ⟨h3, hb, cs, hex, hallBool,
        step .and True Core.smtAnd (by decide) rfl rfl (eval_naryList_eq .bool _ Core.smtAnd _ _),
        step .or False Core.smtOr (by decide) rfl rfl (eval_naryList_eq .bool _ Core.smtOr _ _),
        step .xor False Core.smtXor (by decide) rfl rfl (eval_naryList_eq .bool _ Core.smtXor _ _)⟩

public theorem subBundle_rawSubArt_sound {d : DagView} {tm : TheoryModel}
    {ev : Nat → DynVal tm.R tm.U tm.D} {holds : Nat → Prop}
    (hB : SubEvalBundle d tm ev holds) {step : StepRec} {premTerms : List TermId}
    (hOk : RawSubArtStepOk d.prob d.cert step premTerms)
    (hPrems : ∀ t ∈ premTerms, holds t.toNat) :
    holds step.header.concl.toNat := by
  apply Classical.byContradiction
  intro hNotConcl
  rcases hOk with ⟨_, _, _, bvExpr, _, _, hUnsat, hSat⟩
  rcases hSat _ _ holds (artDagHom_of_subEvalBundle hB) hPrems hNotConcl with ⟨assign, hEval⟩
  exact absurd hEval (by rw [hUnsat assign]; decide)

#assert_std3 subBundle_rawSubArt_sound

end LeanQbe.T.Examples.Cpc.CheckCore.Proofs
