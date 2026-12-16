/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.SubBridges1a
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
import Init.GrindInstances.Ring.Int
import Init.Grind.Ordered.Int
import Init.Omega

/-!
# Evaluator-Agnostic Sub-Checker Bridges, Part 1 (`SubBridges1`)

Re-exports `SubBridges1a` (`SubEvalBundle`, `CC01`, `LFK1`/`ORD1`, `LIA B&B`, `LIA1 Cutsat`)
and proves `ArtDagHom` derivation & `subBundle_rawSubArt_sound` (`0x0088`, 32-bit `BVP1` + `LRAT`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cpc.CheckCore.Proofs

open Std.Tactic.BVDecide
open Lean.Grind
open LeanQbe.T.Native
open LeanQbe.T.Examples.Cpc.SmtLib2
open LeanQbe.T.Examples.Cpc.SmtLib2.Ops
open LeanQbe.T.Examples.Cpc.Wire
open LeanQbe.T.Examples.Cpc.Dag
open LeanQbe.T.Examples.Cpc.Rules
open LeanQbe.T.Examples.GrindCheckers
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Bitblast.Ref.BVProg
open LeanQbe.T.Examples.Bitblast.Spec
open LeanQbe.T.Examples.Bitblast.Proofs.Lib
open LeanQbe.T.Examples.Cpc.CheckCore.Spec
open LeanQbe.T.Examples.Cpc.CheckCore.Spec.Rules
open LeanQbe.T.Examples.Cpc.CheckCore.Spec.SubDispatch

/-! ## 7. `ArtDagHom` Derivation from `SubEvalBundle` & `subBundle_rawSubArt_sound` -/

private theorem resolveSortRec?_bv_bounds {acc : Array SmtSort} {r : SortRec} {w : Nat}
    (h : (resolveSortRec? acc r).getD .bool = .bv w) : 0 < w ∧ w < 2 ^ 28 := by
  unfold resolveSortRec? at h
  by_cases hne : (r.self.toNat != acc.size) = true
  · simp [hne] at h
  simp only [hne, Bool.false_eq_true, ↓reduceIte] at h
  cases hk : r.kind <;> rw [hk] at h <;> dsimp only at h
  · split at h <;> cases h
  · split at h <;> cases h
  · split at h <;> cases h
  · by_cases hc : (1 ≤ r.a.toNat && r.a.toNat < maxBvWidth && r.b == 0) = true
    · simp only [hc, ↓reduceIte, Option.getD_some, SmtSort.bv.injEq] at h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      have hlt : r.a.toNat < 2 ^ 28 := hc.1.2; exact ⟨by omega, by omega⟩
    · simp [hc] at h
  · by_cases h1 : r.a.toNat < acc.size
    · by_cases h2 : r.b.toNat < acc.size <;> simp [h1, h2] at h
    · simp [h1] at h
  · split at h <;> cases h
  · by_cases h1 : r.a.toNat < acc.size
    · simp only [h1, ↓reduceDIte] at h; split at h <;> cases h
    · simp [h1] at h
  · split at h <;> cases h
  · cases h
  · cases h

private theorem resolveSortRecMode_full_bv_bounds {acc : Array SmtSort} {r : SortRec} {w : Nat}
    (h : (resolveSortRecMode? .fullDtQuant acc r).getD .bool = .bv w) : 0 < w ∧ w < 2 ^ 28 := by
  unfold resolveSortRecMode? at h
  by_cases hne : (r.self.toNat != acc.size) = true
  · simp [hne] at h
  simp only [hne, Bool.false_eq_true, ↓reduceIte] at h
  cases hk : r.kind
  case dt => rw [hk] at h; dsimp only at h; split at h <;> cases h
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
      · have heq : j = acc.size := by omega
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

section ArtHom
variable {d : DagView} {tm : TheoryModel} {ev : Nat → DynVal tm.R tm.U tm.D} {holds : Nat → Prop}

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
  · exact ⟨by omega, by omega, pref, hpsz, hprefSN, hty⟩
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
    · exact ⟨by omega, by omega, pref, cs, hpsz, hprefSN, hex, hty⟩
    · simp [hty] at hvn

private theorem artDagHom_in2Bv (hB : SubEvalBundle d tm ev holds) {i : Nat} (hi : i < d.nNodes)
    {nr : NodeRec} {w : Nat} {res : BitVec w} (hnr : d.nodeRec? i = some nr)
    (har : nr.ar = .inline2) (hsI : d.nodeSortExt i = .bv w)
    (heval : evalArtBvBinOp? nr.op ((castDynVal? (.bv w) (ev nr.a0.toNat)).getD 0#w)
      ((castDynVal? (.bv w) (ev nr.a1.toNat)).getD 0#w) = some res) :
    let bval := fun (w' : Nat) (k : Nat) => (castDynVal? (.bv w') (ev k)).getD 0#w'
    nr.a0.toNat < i ∧ nr.a1.toNat < i ∧
    d.nodeSortExt nr.a0.toNat = .bv w ∧ d.nodeSortExt nr.a1.toNat = .bv w ∧ bval w i = res := by
  intro bval
  have stepOp {op : NodeOp} {out : BitVec w}
      (hopB : (nr.op == op.toUInt16) = true) (hnT : op ≠ .dtTester)
      (hni : isIndexedPureOp op = false) (hres : out = res)
      (htyOp : ∀ (pref : Array ValidNodeInfo) (hc0 : nr.a0.toNat < pref.size)
        (hc1 : nr.a1.toNat < pref.size),
        checkOpTypingB pref op [nr.a0.toNat, nr.a1.toNat] (.bv w) = true →
        pref[nr.a0.toNat].sort = .bv w ∧ pref[nr.a1.toNat].sort = .bv w)
      (hevOp : evalTheoryOp? tm op (.bv w)
        [⟨.bv w, bval w nr.a0.toNat⟩, ⟨.bv w, bval w nr.a1.toNat⟩] = some ⟨.bv w, out⟩) :
      nr.a0.toNat < i ∧ nr.a1.toNat < i ∧
      d.nodeSortExt nr.a0.toNat = .bv w ∧ d.nodeSortExt nr.a1.toNat = .bv w ∧ bval w i = res := by
    have hopS : NodeOp.ofUInt16? nr.op = some op := by
      rw [beq_iff_eq.mp hopB]; exact NodeOp.ofUInt16?_toUInt16 op
    rcases pureDag_in2_spec hB.ctx hi hnr har hopS hnT with ⟨hc0, hc1, pref, _, hprefS, hty⟩
    have hc0P : nr.a0.toNat < pref.size := by omega
    have hc1P : nr.a1.toNat < pref.size := by omega
    rw [hsI] at hty; rcases htyOp pref hc0P hc1P hty with ⟨hs0P, hs1P⟩
    have hs0 := (hprefS _ hc0P).symm.trans hs0P; have hs1 := (hprefS _ hc1P).symm.trans hs1P
    have hev := hB.ctx.in2Eq i hi nr op _ hnr har hopS hnT hni hc0 hc1
      (by rw [pureDag_ev_typed hB.ctx (Nat.lt_trans hc0 hi) hs0 0#w,
              pureDag_ev_typed hB.ctx (Nat.lt_trans hc1 hi) hs1 0#w, hsI]; exact hevOp)
    exact ⟨hc0, hc1, hs0, hs1,
      by dsimp only [bval]; rw [hev, castDynVal?_self, Option.getD_some, hres]⟩
  have htyNary {op : NodeOp}
      (h : op ∈ ([.bvand, .bvor, .bvxor, .bvadd, .bvmul] : List NodeOp))
      (pref : Array ValidNodeInfo) (hc0 : nr.a0.toNat < pref.size) (hc1 : nr.a1.toNat < pref.size)
      (hty : checkOpTypingB pref op [nr.a0.toNat, nr.a1.toNat] (.bv w) = true) :
      pref[nr.a0.toNat].sort = .bv w ∧ pref[nr.a1.toNat].sort = .bv w := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl <;> {
      dsimp only [checkOpTypingB, NodeOp.casesOn] at hty
      simp only [List.map_cons, List.map_nil, hc0, hc1, ↓reduceDIte] at hty
      cases hs0P : pref[nr.a0.toNat].sort with
      | bv w0 =>
        rw [hs0P] at hty
        simp only [allEqSort, Bool.and_eq_true, beq_iff_eq, SmtSort.bv.injEq] at hty
        exact ⟨congrArg SmtSort.bv hty.2.symm, hty.1.1.trans (congrArg SmtSort.bv hty.2.symm)⟩
      | _ => rw [hs0P] at hty; cases hty }
  have htyBin {op : NodeOp}
      (h : op ∈ ([.bvnand, .bvnor, .bvxnor, .bvsub, .bvudiv, .bvurem, .bvsdiv, .bvsrem, .bvsmod,
        .bvshl, .bvlshr, .bvashr] : List NodeOp))
      (pref : Array ValidNodeInfo) (hc0 : nr.a0.toNat < pref.size) (hc1 : nr.a1.toNat < pref.size)
      (hty : checkOpTypingB pref op [nr.a0.toNat, nr.a1.toNat] (.bv w) = true) :
      pref[nr.a0.toNat].sort = .bv w ∧ pref[nr.a1.toNat].sort = .bv w := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> {
      dsimp only [checkOpTypingB, NodeOp.casesOn] at hty
      simp only [List.map_cons, List.map_nil, hc0, hc1, ↓reduceDIte] at hty
      cases hs0P : pref[nr.a0.toNat].sort with
      | bv w0 =>
        cases hs1P : pref[nr.a1.toNat].sort with
        | bv w1 =>
          rw [hs0P, hs1P] at hty
          simp only [Bool.and_eq_true, beq_iff_eq, SmtSort.bv.injEq] at hty
          exact ⟨congrArg SmtSort.bv hty.2.symm, congrArg SmtSort.bv (hty.1.symm.trans hty.2.symm)⟩
        | _ => rw [hs0P, hs1P] at hty; cases hty
      | _ => rw [hs0P] at hty; cases hty }
  unfold evalArtBvBinOp? at heval
  repeat (
    rcases peelIteSome heval with ⟨h, hres⟩ | ⟨_, heval⟩
    · first
      | exact stepOp h (by decide) rfl hres (htyNary (by simp))
          (by dsimp only [evalTheoryOp?, NodeOp.casesOn]
              simp only [castDynList?, castDynVal?_self, Bind.bind, Option.bind]
              unfold foldLeft1; unfold foldLeft1; rfl)
      | exact stepOp h (by decide) rfl hres (htyBin (by simp))
          (by dsimp only [evalTheoryOp?, NodeOp.casesOn]; simp only [castDynVal?_self]; rfl))
  cases heval

private theorem artDagHom_in2BoolCmp (hB : SubEvalBundle d tm ev holds) {i : Nat}
    (hi : i < d.nNodes) {nr : NodeRec} (hnr : d.nodeRec? i = some nr) (har : nr.ar = .inline2) :
    let bval := fun (w : Nat) (k : Nat) => (castDynVal? (.bv w) (ev k)).getD 0#w
    let ival := fun (k : Nat) => (castDynVal? .int (ev k)).getD 0
    (nr.op = NodeOp.and.toUInt16 → nr.a0.toNat < i ∧ nr.a1.toNat < i ∧
      d.nodeSortExt nr.a0.toNat = .bool ∧ d.nodeSortExt nr.a1.toNat = .bool ∧
      (holds i ↔ (holds nr.a0.toNat ∧ holds nr.a1.toNat))) ∧
    (nr.op = NodeOp.or.toUInt16 → nr.a0.toNat < i ∧ nr.a1.toNat < i ∧
      d.nodeSortExt nr.a0.toNat = .bool ∧ d.nodeSortExt nr.a1.toNat = .bool ∧
      (holds i ↔ (holds nr.a0.toNat ∨ holds nr.a1.toNat))) ∧
    (nr.op = NodeOp.xor.toUInt16 → nr.a0.toNat < i ∧ nr.a1.toNat < i ∧
      d.nodeSortExt nr.a0.toNat = .bool ∧ d.nodeSortExt nr.a1.toNat = .bool ∧
      (holds i ↔ Core.smtXor (holds nr.a0.toNat) (holds nr.a1.toNat))) ∧
    (nr.op = NodeOp.implies.toUInt16 → nr.a0.toNat < i ∧ nr.a1.toNat < i ∧
      d.nodeSortExt nr.a0.toNat = .bool ∧ d.nodeSortExt nr.a1.toNat = .bool ∧
      (holds i ↔ (holds nr.a0.toNat → holds nr.a1.toNat))) ∧
    (nr.op = NodeOp.eq.toUInt16 → nr.a0.toNat < i ∧ nr.a1.toNat < i ∧
      d.nodeSortExt nr.a0.toNat = d.nodeSortExt nr.a1.toNat ∧
      (d.nodeSortExt nr.a0.toNat = .int → (holds i ↔ ival nr.a0.toNat = ival nr.a1.toNat)) ∧
      (d.nodeSortExt nr.a0.toNat = .bool → (holds i ↔ (holds nr.a0.toNat ↔ holds nr.a1.toNat))) ∧
      (∀ w, d.nodeSortExt nr.a0.toNat = .bv w →
        (holds i ↔ bval w nr.a0.toNat = bval w nr.a1.toNat))) ∧
    (nr.op = NodeOp.distinct.toUInt16 → nr.a0.toNat < i ∧ nr.a1.toNat < i ∧
      d.nodeSortExt nr.a0.toNat = d.nodeSortExt nr.a1.toNat ∧
      (d.nodeSortExt nr.a0.toNat = .bool →
        (holds i ↔ ¬ (holds nr.a0.toNat ↔ holds nr.a1.toNat))) ∧
      (∀ w, d.nodeSortExt nr.a0.toNat = .bv w →
        (holds i ↔ bval w nr.a0.toNat ≠ bval w nr.a1.toNat))) ∧
    (IsIntCmpOp nr.op → nr.op ≠ NodeOp.eq.toUInt16 →
      nr.a0.toNat < i ∧ nr.a1.toNat < i ∧
      d.nodeSortExt nr.a0.toNat = .int ∧ d.nodeSortExt nr.a1.toNat = .int ∧
      (nr.op = NodeOp.intLe.toUInt16 → (holds i ↔ ival nr.a0.toNat ≤ ival nr.a1.toNat)) ∧
      (nr.op = NodeOp.intLt.toUInt16 → (holds i ↔ ival nr.a0.toNat < ival nr.a1.toNat)) ∧
      (nr.op = NodeOp.intGe.toUInt16 → (holds i ↔ ival nr.a1.toNat ≤ ival nr.a0.toNat)) ∧
      (nr.op = NodeOp.intGt.toUInt16 → (holds i ↔ ival nr.a1.toNat < ival nr.a0.toNat))) ∧
    (∀ P : Prop,
      (∃ w > 0, d.nodeSortExt nr.a0.toNat = .bv w ∧
        evalArtBvPredOp? nr.op (bval w nr.a0.toNat) (bval w nr.a1.toNat) = some P) →
      nr.a0.toNat < i ∧ nr.a1.toNat < i ∧ d.nodeSortExt nr.a0.toNat = d.nodeSortExt nr.a1.toNat ∧
      (holds i ↔ P)) ∧
    ((0x005C ≤ nr.op.toNat ∧ nr.op.toNat ≤ 0x006A) →
      ∃ w > 0, nr.a0.toNat < i ∧ nr.a1.toNat < i ∧
        d.nodeSortExt nr.a0.toNat = .bv w ∧ d.nodeSortExt nr.a1.toNat = .bv w) := by
  intro bval ival
  have bvPredTyping {op : NodeOp}
      (h : op ∈ ([.bvult, .bvule, .bvugt, .bvuge, .bvslt, .bvsle, .bvsgt, .bvsge,
        .bvuaddo, .bvsaddo, .bvumulo, .bvsmulo, .bvusubo, .bvssubo, .bvsdivo] : List NodeOp))
      (hop : nr.op = op.toUInt16) :
      ∃ w > 0, nr.a0.toNat < i ∧ nr.a1.toNat < i ∧
        d.nodeSortExt nr.a0.toNat = .bv w ∧ d.nodeSortExt nr.a1.toNat = .bv w := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    have hopS : NodeOp.ofUInt16? nr.op = some op := by rw [hop]; exact NodeOp.ofUInt16?_toUInt16 op
    have hnT : op ≠ .dtTester := by
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl <;> decide
    rcases pureDag_in2_spec hB.ctx hi hnr har hopS hnT with ⟨hc0, hc1, pref, _, hprefS, hty⟩
    have hc0P : nr.a0.toNat < pref.size := by omega
    have hc1P : nr.a1.toNat < pref.size := by omega
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl <;> {
      dsimp only [checkOpTypingB, NodeOp.casesOn] at hty
      simp only [List.map_cons, List.map_nil, hc0P, hc1P, ↓reduceDIte] at hty
      cases hs0P : pref[nr.a0.toNat].sort with
      | bv w0 =>
        cases hs1P : pref[nr.a1.toNat].sort with
        | bv w1 =>
          rw [hs0P, hs1P] at hty; simp only [Bool.and_eq_true, beq_iff_eq] at hty
          have hs0 := (hprefS _ hc0P).symm.trans hs0P
          exact ⟨w0, (dag_nodeSortExt_bv_bounds d hs0).1, hc0, hc1, hs0,
            (hprefS _ hc1P).symm.trans (hs1P.trans (congrArg SmtSort.bv hty.1.symm))⟩
        | _ => rw [hs0P, hs1P] at hty; cases hty
      | _ => rw [hs0P] at hty; cases hty }
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hop
    rcases pureDag_in2_spec hB.ctx hi hnr har (by rw [hop]; rfl : _ = some .and) (by decide) with
      ⟨hc0, hc1, _, _, _, _⟩
    have hb := pureDag_holds_binBool hB.ctx (Or.inl ⟨rfl, rfl⟩) hnr har hop
    exact ⟨hc0, hc1, hb.2.2.2.2.1, hb.2.2.2.2.2.1, hb.2.2.2.2.2.2⟩
  · intro hop
    rcases pureDag_in2_spec hB.ctx hi hnr har (by rw [hop]; rfl : _ = some .or) (by decide) with
      ⟨hc0, hc1, _, _, _, _⟩
    have hb := pureDag_holds_binBool hB.ctx (Or.inr (Or.inl ⟨rfl, rfl⟩)) hnr har hop
    exact ⟨hc0, hc1, hb.2.2.2.2.1, hb.2.2.2.2.2.1, hb.2.2.2.2.2.2⟩
  · intro hop
    rcases pureDag_in2_spec hB.ctx hi hnr har (by rw [hop]; rfl : _ = some .xor) (by decide) with
      ⟨hc0, hc1, _, _, _, _⟩
    have hb := pureDag_holds_binBool hB.ctx (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))) hnr har hop
    exact ⟨hc0, hc1, hb.2.2.2.2.1, hb.2.2.2.2.2.1, hb.2.2.2.2.2.2⟩
  · intro hop
    rcases pureDag_in2_spec hB.ctx hi hnr har (by rw [hop]; rfl : _ = some .implies)
      (by decide) with ⟨hc0, hc1, _, _, _, _⟩
    have hb := pureDag_holds_binBool hB.ctx (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))) hnr har hop
    exact ⟨hc0, hc1, hb.2.2.2.2.1, hb.2.2.2.2.2.1, hb.2.2.2.2.2.2⟩
  · intro hop
    rcases pureDag_holds_eq_any hB.ctx hnr har hop with ⟨hc0, hc1, hsEq, hiff⟩
    have ha0Lt := Nat.lt_trans hc0 hi; have ha1Lt := Nat.lt_trans hc1 hi
    refine ⟨hc0, hc1, hsEq, fun hs0 => hiff.trans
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
    have hint {op : NodeOp} (hdom : op = .intLe ∨ op = .intLt ∨ op = .intGe ∨ op = .intGt)
        (hop : nr.op = op.toUInt16) :
        nr.a0.toNat < i ∧ nr.a1.toNat < i ∧
        d.nodeSortExt nr.a0.toNat = .int ∧ d.nodeSortExt nr.a1.toNat = .int := by
      have hopS : NodeOp.ofUInt16? nr.op = some op := by
        rw [hop]; exact NodeOp.ofUInt16?_toUInt16 op
      have hnT : op ≠ .dtTester := by rcases hdom with rfl | rfl | rfl | rfl <;> decide
      rcases pureDag_in2_spec hB.ctx hi hnr har hopS hnT with ⟨hc0, hc1, pref, _, hprefS, hty⟩
      have hc0P : nr.a0.toNat < pref.size := by omega
      have hc1P : nr.a1.toNat < pref.size := by omega
      rcases hdom with rfl | rfl | rfl | rfl <;> {
        dsimp only [checkOpTypingB, NodeOp.casesOn] at hty
        simp only [List.map_cons, List.map_nil, hc0P, hc1P, ↓reduceDIte,
          Bool.and_eq_true, beq_iff_eq, List.cons.injEq, and_true] at hty
        exact ⟨hc0, hc1, (hprefS _ hc0P).symm.trans hty.1.1, (hprefS _ hc1P).symm.trans hty.1.2⟩ }
    have ⟨hc0, hc1, hs0, hs1⟩ : nr.a0.toNat < i ∧ nr.a1.toNat < i ∧
        d.nodeSortExt nr.a0.toNat = .int ∧ d.nodeSortExt nr.a1.toNat = .int := by
      rcases hcmp with h | h | h | h | h
      · exact hint (Or.inl rfl) h
      · exact hint (Or.inr (Or.inl rfl)) h
      · exact hint (Or.inr (Or.inr (Or.inl rfl))) h
      · exact hint (Or.inr (Or.inr (Or.inr rfl))) h
      · exact (hneEq h).elim
    have hiff := pureDag_holds_intCmp_iff hB.ctx hnr har hs0 hs1 hcmp
    have hltNe : (NodeOp.intLt.toUInt16 = NodeOp.intLe.toUInt16) ↔ False := by decide
    have hgeNe1 : (NodeOp.intGe.toUInt16 = NodeOp.intLe.toUInt16) ↔ False := by decide
    have hgeNe2 : (NodeOp.intGe.toUInt16 = NodeOp.intLt.toUInt16) ↔ False := by decide
    have hgtNe1 : (NodeOp.intGt.toUInt16 = NodeOp.intLe.toUInt16) ↔ False := by decide
    have hgtNe2 : (NodeOp.intGt.toUInt16 = NodeOp.intLt.toUInt16) ↔ False := by decide
    have hgtNe3 : (NodeOp.intGt.toUInt16 = NodeOp.intGe.toUInt16) ↔ False := by decide
    exact ⟨hc0, hc1, hs0, hs1, fun h => by simpa [h] using hiff,
      fun h => by rw [h] at hiff; simpa [hltNe] using hiff,
      fun h => by rw [h] at hiff; simpa [hgeNe1, hgeNe2] using hiff,
      fun h => by rw [h] at hiff; simpa [hgtNe1, hgtNe2, hgtNe3] using hiff⟩
  · intro P ⟨w, _, hs0, heval⟩
    have stepPred {op : NodeOp} {Q : Prop}
        (hdom : op ∈ ([.bvult, .bvule, .bvugt, .bvuge, .bvslt, .bvsle, .bvsgt, .bvsge,
          .bvuaddo, .bvsaddo, .bvumulo, .bvsmulo, .bvusubo, .bvssubo, .bvsdivo] : List NodeOp))
        (hopB : (nr.op == op.toUInt16) = true) (hnT : op ≠ .dtTester)
        (hni : isIndexedPureOp op = false) (hP : Q = P)
        (hevOp : evalTheoryOp? tm op (d.nodeSortExt i)
          [⟨.bv w, bval w nr.a0.toNat⟩, ⟨.bv w, bval w nr.a1.toNat⟩] = some ⟨.bool, Q⟩) :
        nr.a0.toNat < i ∧ nr.a1.toNat < i ∧
        d.nodeSortExt nr.a0.toNat = d.nodeSortExt nr.a1.toNat ∧ (holds i ↔ P) := by
      have hop := beq_iff_eq.mp hopB
      rcases bvPredTyping hdom hop with ⟨w', _, hc0, hc1, hs0', hs1'⟩
      cases SmtSort.bv.inj (hs0.symm.trans hs0')
      have hopS : NodeOp.ofUInt16? nr.op = some op := by
        rw [hop]; exact NodeOp.ofUInt16?_toUInt16 op
      have hev := hB.ctx.in2Eq i hi nr op _ hnr har hopS hnT hni hc0 hc1
        (by rw [pureDag_ev_typed hB.ctx (Nat.lt_trans hc0 hi) hs0 0#w,
                pureDag_ev_typed hB.ctx (Nat.lt_trans hc1 hi) hs1' 0#w]; exact hevOp)
      exact ⟨hc0, hc1, hs0.trans hs1'.symm, (hB.ctx.holdsEq i hi).trans (by rw [hev, hP]; rfl)⟩
    unfold evalArtBvPredOp? at heval
    repeat (
      rcases peelIteSome heval with ⟨h, hP⟩ | ⟨_, heval⟩
      · exact stepPred (by simp) h (by decide) rfl hP
          (by dsimp only [evalTheoryOp?]; simp only [castDynVal?_self]; rfl))
    cases heval
  · rintro ⟨hlo, hhi⟩
    have hcases :
        nr.op.toNat = NodeOp.bvult.toUInt16.toNat ∨ nr.op.toNat = NodeOp.bvule.toUInt16.toNat ∨
        nr.op.toNat = NodeOp.bvugt.toUInt16.toNat ∨ nr.op.toNat = NodeOp.bvuge.toUInt16.toNat ∨
        nr.op.toNat = NodeOp.bvslt.toUInt16.toNat ∨ nr.op.toNat = NodeOp.bvsle.toUInt16.toNat ∨
        nr.op.toNat = NodeOp.bvsgt.toUInt16.toNat ∨ nr.op.toNat = NodeOp.bvsge.toUInt16.toNat ∨
        nr.op.toNat = NodeOp.bvuaddo.toUInt16.toNat ∨ nr.op.toNat = NodeOp.bvsaddo.toUInt16.toNat ∨
        nr.op.toNat = NodeOp.bvumulo.toUInt16.toNat ∨ nr.op.toNat = NodeOp.bvsmulo.toUInt16.toNat ∨
        nr.op.toNat = NodeOp.bvusubo.toUInt16.toNat ∨ nr.op.toNat = NodeOp.bvssubo.toUInt16.toNat ∨
        nr.op.toNat = NodeOp.bvsdivo.toUInt16.toNat := by
      change nr.op.toNat = 92 ∨ nr.op.toNat = 93 ∨ nr.op.toNat = 94 ∨ nr.op.toNat = 95 ∨
        nr.op.toNat = 96 ∨ nr.op.toNat = 97 ∨ nr.op.toNat = 98 ∨ nr.op.toNat = 99 ∨
        nr.op.toNat = 100 ∨ nr.op.toNat = 101 ∨ nr.op.toNat = 102 ∨ nr.op.toNat = 103 ∨
        nr.op.toNat = 104 ∨ nr.op.toNat = 105 ∨ nr.op.toNat = 106; omega
    have toU16 {k : UInt16} (hn : nr.op.toNat = k.toNat) : nr.op = k :=
      UInt16.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq hn)
    rcases hcases with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
      exact bvPredTyping (by simp) (toU16 h)

private theorem evalBvConcatLoop_spec (hctx : PureDagEvalCtx d tm ev holds) :
    let bval := fun (w : Nat) (k : Nat) => (castDynVal? (.bv w) (ev k)).getD 0#w
    ∀ (rest : List Nat) (wAcc : Nat) (acc : BitVec wAcc) {tw : Nat},
      (∀ c ∈ rest, c < d.nNodes) →
      sumBvWidths?.loop wAcc (rest.map d.nodeSortExt) = some tw →
      (∀ c ∈ rest, ∃ cw > 0, d.nodeSortExt c = .bv cw) ∧
      (let res : Σ w : Nat, BitVec w := rest.foldl
        (fun (p : Σ w : Nat, BitVec w) ck => match d.nodeSortExt ck with
          | .bv wk => ⟨p.1 + wk, p.2 ++ bval wk ck⟩ | _ => ⟨p.1, p.2⟩) ⟨wAcc, acc⟩
      res.1 = tw ∧ evalBvConcatLoop wAcc acc (rest.map ev) = some res) := by
  intro bval rest
  induction rest with
  | nil =>
    intro wAcc acc tw _ hsum
    cases Option.some.inj hsum
    exact ⟨(fun _ hm => by cases hm), rfl, rfl⟩
  | cons ck tl ih =>
    intro wAcc acc tw hlt hsum
    simp only [List.map_cons] at hsum ⊢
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

private theorem artDagHom_pooled (hB : SubEvalBundle d tm ev holds) {i : Nat} (hi : i < d.nNodes)
    {nr : NodeRec} (hnr : d.nodeRec? i = some nr) (har : nr.ar = .pooled) :
    let bval := fun (w : Nat) (k : Nat) => (castDynVal? (.bv w) (ev k)).getD 0#w
    (nr.op = NodeOp.bvextract.toUInt16 → nr.a1 = 3 →
      nr.a0.toNat + 3 ≤ (d.poolForNode i).size ∧
      ∃ cHi cLo cX xw,
        (d.poolForNode i)[nr.a0.toNat]? = some cHi ∧
        (d.poolForNode i)[nr.a0.toNat + 1]? = some cLo ∧
        (d.poolForNode i)[nr.a0.toNat + 2]? = some cX ∧
        cHi.toNat < i ∧ cLo.toNat < i ∧ cX.toNat < i ∧
        0 < xw ∧ d.nodeSortExt cX.toNat = .bv xw ∧
        ∀ lo w, d.natLitAt? cLo.toNat = some lo → d.nodeSortExt i = .bv w →
          0 < w ∧ lo + w ≤ xw ∧ bval w i = BitVec.extractLsb' lo w (bval xw cX.toNat)) ∧
    (nr.op = NodeOp.ite.toUInt16 → nr.a1 = 3 →
      nr.a0.toNat + 3 ≤ (d.poolForNode i).size ∧
      ∃ c0 c1 c2,
        (d.poolForNode i)[nr.a0.toNat]? = some c0 ∧
        (d.poolForNode i)[nr.a0.toNat + 1]? = some c1 ∧
        (d.poolForNode i)[nr.a0.toNat + 2]? = some c2 ∧
        c0.toNat < i ∧ c1.toNat < i ∧ c2.toNat < i ∧
        d.nodeSortExt c0.toNat = .bool ∧
        d.nodeSortExt c1.toNat = d.nodeSortExt i ∧ d.nodeSortExt c2.toNat = d.nodeSortExt i ∧
        (d.nodeSortExt i = .bool →
          (holds i ↔ if @decide (holds c0.toNat) (Classical.propDecidable _)
                      then holds c1.toNat else holds c2.toNat)) ∧
        (∀ w, d.nodeSortExt i = .bv w →
          bval w i = if @decide (holds c0.toNat) (Classical.propDecidable _)
                     then bval w c1.toNat else bval w c2.toNat)) ∧
    ((nr.op = NodeOp.and.toUInt16 ∨ nr.op = NodeOp.or.toUInt16 ∨ nr.op = NodeOp.xor.toUInt16) →
      3 ≤ nr.a1.toNat ∧ nr.a0.toNat + nr.a1.toNat ≤ (d.poolForNode i).size ∧
      ∃ cs : List Nat,
        extractPoolChildren? (d.poolForNode i) i nr.a0.toNat nr.a1.toNat = some cs ∧
        (∀ c ∈ cs, c < i ∧ d.nodeSortExt c = .bool) ∧
        (nr.op = NodeOp.and.toUInt16 → (holds i ↔ foldLeft1 Core.smtAnd True (cs.map holds))) ∧
        (nr.op = NodeOp.or.toUInt16 → (holds i ↔ foldLeft1 Core.smtOr False (cs.map holds))) ∧
        (nr.op = NodeOp.xor.toUInt16 → (holds i ↔ foldLeft1 Core.smtXor False (cs.map holds)))) ∧
    ((nr.op = NodeOp.bvand.toUInt16 ∨ nr.op = NodeOp.bvor.toUInt16 ∨
      nr.op = NodeOp.bvxor.toUInt16 ∨ nr.op = NodeOp.bvadd.toUInt16 ∨
      nr.op = NodeOp.bvmul.toUInt16) → ∀ w, d.nodeSortExt i = .bv w →
      3 ≤ nr.a1.toNat ∧ nr.a0.toNat + nr.a1.toNat ≤ (d.poolForNode i).size ∧
      ∃ cs : List Nat,
        extractPoolChildren? (d.poolForNode i) i nr.a0.toNat nr.a1.toNat = some cs ∧
        (∀ c ∈ cs, c < i ∧ d.nodeSortExt c = .bv w) ∧
        (nr.op = NodeOp.bvand.toUInt16 →
          bval w i = foldLeft1 (· &&& ·) (BitVec.allOnes w) (cs.map (bval w))) ∧
        (nr.op = NodeOp.bvor.toUInt16 → bval w i = foldLeft1 (· ||| ·) 0#w (cs.map (bval w))) ∧
        (nr.op = NodeOp.bvxor.toUInt16 → bval w i = foldLeft1 (· ^^^ ·) 0#w (cs.map (bval w))) ∧
        (nr.op = NodeOp.bvadd.toUInt16 → bval w i = foldLeft1 (· + ·) 0#w (cs.map (bval w))) ∧
        (nr.op = NodeOp.bvmul.toUInt16 →
          bval w i = foldLeft1 (· * ·) (BitVec.ofNat w 1) (cs.map (bval w)))) ∧
    (nr.op = NodeOp.bvconcat.toUInt16 → ∀ w, d.nodeSortExt i = .bv w →
      3 ≤ nr.a1.toNat ∧ nr.a0.toNat + nr.a1.toNat ≤ (d.poolForNode i).size ∧
      ∃ cs : List Nat,
        extractPoolChildren? (d.poolForNode i) i nr.a0.toNat nr.a1.toNat = some cs ∧
        (∀ c ∈ cs, c < i ∧ ∃ cw > 0, d.nodeSortExt c = .bv cw) ∧
        evalDagBvConcatList d bval cs = ⟨w, bval w i⟩) := by
  intro bval
  have pool3 {cs : List Nat}
      (hex : extractPoolChildren? (d.poolForNode i) i nr.a0.toNat 3 = some cs) :
      ∃ c0 c1 c2,
        (d.poolForNode i)[nr.a0.toNat]? = some c0 ∧
        (d.poolForNode i)[nr.a0.toNat + 1]? = some c1 ∧
        (d.poolForNode i)[nr.a0.toNat + 2]? = some c2 ∧
        c0.toNat < i ∧ c1.toNat < i ∧ c2.toNat < i ∧ cs = [c0.toNat, c1.toNat, c2.toNat] := by
    rcases extractPoolChildren?_map_range (d.poolForNode i) i 3 nr.a0.toNat hex with
      ⟨_, hmemBnd, hpoolGet, hcsRange⟩
    rcases hpoolGet 0 (by omega) with ⟨c0, hp0, _⟩
    rcases hpoolGet 1 (by omega) with ⟨c1, hp1, _⟩
    rcases hpoolGet 2 (by omega) with ⟨c2, hp2, _⟩
    rw [Nat.add_zero] at hp0
    have hcsEq : cs = [c0.toNat, c1.toNat, c2.toNat] := by
      rw [hcsRange]
      change [match (d.poolForNode i)[nr.a0.toNat + 0]? with | some ck => ck.toNat | none => 0,
              match (d.poolForNode i)[nr.a0.toNat + 1]? with | some ck => ck.toNat | none => 0,
              match (d.poolForNode i)[nr.a0.toNat + 2]? with | some ck => ck.toNat | none => 0] = _
      rw [Nat.add_zero, hp0, hp1, hp2]
    exact ⟨c0, c1, c2, hp0, hp1, hp2, hmemBnd _ (by simp [hcsEq]),
      hmemBnd _ (by simp [hcsEq]), hmemBnd _ (by simp [hcsEq]), hcsEq⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro hop ha3
    have ha3N : nr.a1.toNat = 3 := by rw [ha3]; rfl
    rcases pooled_spec_nat hB hi hnr har (by rw [hop]; rfl : _ = some .bvextract)
      (by decide) rfl with ⟨_, hpoolBnd, pref, cs, _, hprefSN, hex, hty⟩
    rw [ha3N] at hpoolBnd hex
    rcases pool3 hex with ⟨cHi, cLo, cX, hp0, hp1, hp2, hc0, hc1, hc2, hcsEq⟩
    have hc0P : cHi.toNat < pref.size := by omega
    have hc1P : cLo.toNat < pref.size := by omega
    have hc2P : cX.toNat < pref.size := by omega
    rw [hcsEq] at hty; dsimp only [checkOpTypingB] at hty
    simp only [List.map_cons, List.map_nil, hc0P, hc1P, hc2P, ↓reduceDIte] at hty
    cases hs0P : pref[cHi.toNat].sort <;> rw [hs0P] at hty <;> try cases hty
    cases hs1P : pref[cLo.toNat].sort <;> rw [hs1P] at hty <;> try cases hty
    cases hs2P : pref[cX.toNat].sort with
    | bv xw =>
      rw [hs2P] at hty; have hsX := (hprefSN _ hc2P).1.symm.trans hs2P
      refine ⟨hpoolBnd, cHi, cLo, cX, xw, hp0, hp1, hp2, hc0, hc1, hc2,
        (dag_nodeSortExt_bv_bounds d hsX).1, hsX, fun lo w hlo hsI => ?_⟩
      dsimp only at hty
      simp only [hc0P, hc1P, ↓reduceDIte, (hprefSN _ hc0P).2, (hprefSN _ hc1P).2, hlo] at hty
      cases hhi : d.natLitAt? cHi.toNat with
      | none => rw [hhi] at hty; cases hty
      | some hiN =>
        rw [hhi, hsI] at hty
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, SmtSort.bv.injEq] at hty
        rcases hty with ⟨_, hwEq⟩; subst hwEq
        exact ⟨by omega, by omega, hB.idxBv.2 i hi nr cHi cLo cX xw hiN lo hnr har hop ha3
          hp0 hp1 hp2 hc0 hc1 hc2 hsX hhi hlo hsI⟩
    | _ => rw [hs2P] at hty; cases hty
  · intro hop ha3
    have ha3N : nr.a1.toNat = 3 := by rw [ha3]; rfl
    rcases pooled_spec_nat hB hi hnr har (by rw [hop]; rfl : _ = some .ite)
      (by decide) rfl with ⟨_, hpoolBnd, pref, cs, _, hprefSN, hex, hty⟩
    rcases extractBoundedPoolChildren?_of_extractPoolChildren?
      (d.poolForNode i) i nr.a0.toNat nr.a1.toNat cs hex with ⟨bcs, hbcs, hbMap⟩
    rw [ha3N] at hpoolBnd hex
    rcases pool3 hex with ⟨c0, c1, c2, hp0, hp1, hp2, hc0, hc1, hc2, hcsEq⟩
    have hc0P : c0.toNat < pref.size := by omega
    have hc1P : c1.toNat < pref.size := by omega
    have hc2P : c2.toNat < pref.size := by omega
    rw [hcsEq] at hty; dsimp only [checkOpTypingB] at hty
    simp only [List.map_cons, List.map_nil, hc0P, hc1P, hc2P, ↓reduceDIte] at hty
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
            dsimp only [evalTheoryOp?]; simp only [castDynVal?_self, Bind.bind, Option.bind])
      exact (hB.ctx.holdsEq i hi).trans
        (by rw [hev]; dsimp only [dynHolds]; rw [smtIte_eq_decide])
    · have hev := hB.ctx.poolEq i hi nr .ite bcs
        ⟨.bv w, Core.smtIte (holds c0.toNat) (bval w c1.toNat) (bval w c2.toNat)⟩
        hnr har (by rw [hop]; rfl) (by decide) rfl rfl hbcs
        (by rw [hbMapEq, pureDag_ev_bool hB.ctx (Nat.lt_trans hc0 hi) hs0,
                pureDag_ev_typed hB.ctx (Nat.lt_trans hc1 hi) (hs1.trans hsI) 0#w,
                pureDag_ev_typed hB.ctx (Nat.lt_trans hc2 hi) (hs2.trans hsI) 0#w]
            dsimp only [evalTheoryOp?]; simp only [castDynVal?_self, Bind.bind, Option.bind]; rfl)
      dsimp only [bval]; rw [hev, castDynVal?_self, Option.getD_some, smtIte_eq_decide]
  · intro hdom
    rcases (show ∃ op : NodeOp, (op = .and ∨ op = .or ∨ op = .xor) ∧ nr.op = op.toUInt16 by
      rcases hdom with h | h | h
      · exact ⟨.and, Or.inl rfl, h⟩
      · exact ⟨.or, Or.inr (Or.inl rfl), h⟩
      · exact ⟨.xor, Or.inr (Or.inr rfl), h⟩) with ⟨op, h1, hop⟩
    have hopS : NodeOp.ofUInt16? nr.op = some op := by
      rw [hop]; exact NodeOp.ofUInt16?_toUInt16 op
    have hnU : op ≠ .dtUpdater := by rcases h1 with rfl | rfl | rfl <;> decide
    have hnb : isBinderNodeOp op = false := by rcases h1 with rfl | rfl | rfl <;> rfl
    rcases pooled_spec_nat hB hi hnr har hopS hnU hnb with
      ⟨hlen3, hpoolBnd, pref, cs, _, hprefSN, hex, hty⟩
    rcases extractBoundedPoolChildren?_of_extractPoolChildren?
      (d.poolForNode i) i nr.a0.toNat nr.a1.toNat cs hex with ⟨bcs, hbcs, hbMap⟩
    have hmemBnd := (extractPoolChildren?_map_range _ _ _ _ hex).2.1
    have hallEq : allEqSort .bool
        (cs.map fun c => if h : c < pref.size then pref[c].sort else .bool) = true := by
      rcases h1 with rfl | rfl | rfl <;>
        (dsimp only [checkOpTypingB] at hty; simp only [Bool.and_eq_true] at hty; exact hty.1.2)
    have hallBool (c : Nat) (hc : c ∈ cs) : c < i ∧ d.nodeSortExt c = .bool := by
      have hcLt := hmemBnd c hc; have hcP : c < pref.size := by omega
      exact ⟨hcLt, (hprefSN c hcP).1.symm.trans
        (allEqSort_mem hallEq (pref[c]'hcP).sort (List.mem_map.mpr ⟨c, hc, by simp [hcP]⟩))⟩
    have hvals : (bcs.map fun x => ev x.1) = cs.map fun c => ⟨.bool, holds c⟩ := by
      rw [← hbMap, List.map_map]; apply List.map_congr_left; rintro ⟨c, hc⟩ hmem
      exact pureDag_ev_bool hB.ctx (Nat.lt_trans hc hi)
        (hallBool c (by rw [← hbMap]; exact List.mem_map.mpr ⟨⟨c, hc⟩, hmem, rfl⟩)).2
    exact ⟨hlen3, hpoolBnd, cs, hex, hallBool,
      fun hA => (hB.ctx.holdsEq i hi).trans (by
        rw [hB.ctx.poolEq i hi nr .and bcs ⟨.bool, foldLeft1 Core.smtAnd True (cs.map holds)⟩
          hnr har (by rw [hA]; rfl) (by decide) rfl rfl hbcs
          (by rw [hvals]; dsimp only [evalTheoryOp?, Bind.bind, Option.bind]
              rw [castDynList?_map_uniform .bool holds cs])]; rfl),
      fun hO => (hB.ctx.holdsEq i hi).trans (by
        rw [hB.ctx.poolEq i hi nr .or bcs ⟨.bool, foldLeft1 Core.smtOr False (cs.map holds)⟩
          hnr har (by rw [hO]; rfl) (by decide) rfl rfl hbcs
          (by rw [hvals]; dsimp only [evalTheoryOp?, Bind.bind, Option.bind]
              rw [castDynList?_map_uniform .bool holds cs])]; rfl),
      fun hX => (hB.ctx.holdsEq i hi).trans (by
        rw [hB.ctx.poolEq i hi nr .xor bcs ⟨.bool, foldLeft1 Core.smtXor False (cs.map holds)⟩
          hnr har (by rw [hX]; rfl) (by decide) rfl rfl hbcs
          (by rw [hvals]; dsimp only [evalTheoryOp?, Bind.bind, Option.bind]
              rw [castDynList?_map_uniform .bool holds cs])]; rfl)⟩
  · intro hdom w hsI
    rcases (show ∃ op : NodeOp,
        op ∈ ([.bvand, .bvor, .bvxor, .bvadd, .bvmul] : List NodeOp) ∧ nr.op = op.toUInt16 by
      rcases hdom with h | h | h | h | h
      · exact ⟨.bvand, by simp, h⟩
      · exact ⟨.bvor, by simp, h⟩
      · exact ⟨.bvxor, by simp, h⟩
      · exact ⟨.bvadd, by simp, h⟩
      · exact ⟨.bvmul, by simp, h⟩) with ⟨op, h1, hop⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
    have hopS : NodeOp.ofUInt16? nr.op = some op := by
      rw [hop]; exact NodeOp.ofUInt16?_toUInt16 op
    have hnU : op ≠ .dtUpdater := by rcases h1 with rfl | rfl | rfl | rfl | rfl <;> decide
    have hnb : isBinderNodeOp op = false := by rcases h1 with rfl | rfl | rfl | rfl | rfl <;> rfl
    rcases pooled_spec_nat hB hi hnr har hopS hnU hnb with
      ⟨hlen3, hpoolBnd, pref, cs, _, hprefSN, hex, hty⟩
    rcases extractBoundedPoolChildren?_of_extractPoolChildren?
      (d.poolForNode i) i nr.a0.toNat nr.a1.toNat cs hex with ⟨bcs, hbcs, hbMap⟩
    rcases extractPoolChildren?_map_range _ _ _ _ hex with ⟨hlen, hmemBnd, _, _⟩
    have hallEq : allEqSort (.bv w)
        (cs.map fun c => if h : c < pref.size then pref[c].sort else .bool) = true := by
      rw [hsI] at hty
      rcases cs with _ | ⟨c0, _ | ⟨c1, rest⟩⟩
      · simp at hlen; omega
      · simp at hlen; omega
      · have hc0P : c0 < pref.size := by have := hmemBnd c0 List.mem_cons_self; omega
        rcases h1 with rfl | rfl | rfl | rfl | rfl <;> {
          dsimp only [checkOpTypingB, NodeOp.casesOn] at hty
          simp only [List.map_cons, hc0P, ↓reduceDIte] at hty ⊢
          cases hs0P : pref[c0].sort with
          | bv w0 =>
            rw [hs0P] at hty; dsimp only at hty
            rcases Bool.and_eq_true _ _ |>.mp hty with ⟨h1', hwEq⟩
            cases SmtSort.bv.inj (beq_iff_eq.mp hwEq)
            simpa only [allEqSort, beq_self_eq_true, Bool.true_and] using h1'
          | _ => rw [hs0P] at hty; cases hty }
    have hallBv (c : Nat) (hc : c ∈ cs) : c < i ∧ d.nodeSortExt c = .bv w := by
      have hcLt := hmemBnd c hc; have hcP : c < pref.size := by omega
      exact ⟨hcLt, (hprefSN c hcP).1.symm.trans
        (allEqSort_mem hallEq (pref[c]'hcP).sort (List.mem_map.mpr ⟨c, hc, by simp [hcP]⟩))⟩
    have hvals : (bcs.map fun x => ev x.1) = cs.map fun c => ⟨.bv w, bval w c⟩ := by
      rw [← hbMap, List.map_map]; apply List.map_congr_left; rintro ⟨c, hc⟩ hmem
      exact pureDag_ev_typed hB.ctx (Nat.lt_trans hc hi)
        (hallBv c (by rw [← hbMap]; exact List.mem_map.mpr ⟨⟨c, hc⟩, hmem, rfl⟩)).2 0#w
    have mkOne {op' : NodeOp} {u : BitVec w} {f : BitVec w → BitVec w → BitVec w}
        (h' : (op' = .bvand ∧ u = BitVec.allOnes w ∧ f = (· &&& ·)) ∨
          (op' = .bvor ∧ u = 0#w ∧ f = (· ||| ·)) ∨
          (op' = .bvxor ∧ u = 0#w ∧ f = (· ^^^ ·)) ∨
          (op' = .bvadd ∧ u = 0#w ∧ f = (· + ·)) ∨
          (op' = .bvmul ∧ u = BitVec.ofNat w 1 ∧ f = (· * ·)))
        (hop' : nr.op = op'.toUInt16) : bval w i = foldLeft1 f u (cs.map (bval w)) := by
      cases hcs : cs with
      | nil => rw [hcs] at hlen; simp at hlen; omega
      | cons c0 tl =>
        have hnU' : op' ≠ .dtUpdater := by
          rcases h' with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide
        have hnb' : isBinderNodeOp op' = false := by
          rcases h' with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> rfl
        have hni' : isIndexedPureOp op' = false := by
          rcases h' with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> rfl
        have h1u := castDynList?_map_uniform (.bv w) (bval w) (c0 :: tl)
        have hev := hB.ctx.poolEq i hi nr op' bcs
          ⟨.bv w, foldLeft1 f u ((c0 :: tl).map (bval w))⟩ hnr har
          (by rw [hop']; exact NodeOp.ofUInt16?_toUInt16 op') hnU' hnb' hni' hbcs
          (by rw [hvals, hcs]
              rcases h' with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
                ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> {
                dsimp only [evalTheoryOp?]
                change (castDynList? (.bv w)
                  ((c0 :: tl).map fun c => ⟨.bv w, bval w c⟩)).bind _ = _
                rw [h1u]; rfl })
        dsimp only [bval]; rw [hev, castDynVal?_self]; rfl
    exact ⟨hlen3, hpoolBnd, cs, hex, hallBv,
      mkOne (Or.inl ⟨rfl, rfl, rfl⟩),
      mkOne (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)),
      mkOne (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))),
      mkOne (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))),
      mkOne (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))))⟩
  · intro hop w hsI
    rcases pooled_spec_nat hB hi hnr har (by rw [hop]; rfl : _ = some .bvconcat)
      (by decide) rfl with ⟨hlen3, hpoolBnd, pref, cs, _, hprefSN, hex, hty⟩
    rcases extractBoundedPoolChildren?_of_extractPoolChildren?
      (d.poolForNode i) i nr.a0.toNat nr.a1.toNat cs hex with ⟨bcs, hbcs, hbMap⟩
    rcases extractPoolChildren?_map_range _ _ _ _ hex with ⟨hlen, hmemBnd, _, _⟩
    have hmapS : (cs.map fun c => if h : c < pref.size then pref[c].sort else .bool) =
        cs.map d.nodeSortExt :=
      List.map_congr_left fun c hc => by
        have hcP : c < pref.size := by have := hmemBnd c hc; omega
        simp [hcP, (hprefSN c hcP).1]
    have hge2 : ¬ cs.length < 2 := by omega
    dsimp only [checkOpTypingB] at hty; rw [hmapS, hsI] at hty; simp only [hge2, ↓reduceIte] at hty
    rcases cs with _ | ⟨c0, tl⟩
    · simp at hlen; omega
    · dsimp only [List.map, sumBvWidths?] at hty
      cases hs0 : d.nodeSortExt c0 with
      | bv w0 =>
        rw [hs0] at hty; dsimp only at hty
        cases hsum : sumBvWidths?.loop w0 (tl.map d.nodeSortExt) with
        | none => rw [hsum] at hty; cases hty
        | some tw =>
          rw [hsum] at hty; simp only [Bool.and_eq_true, beq_iff_eq, SmtSort.bv.injEq] at hty
          rcases hty with ⟨_, hwEq⟩; subst hwEq
          have htlLt : ∀ c ∈ tl, c < d.nNodes := fun c hc =>
            Nat.lt_trans (hmemBnd c (List.mem_cons_of_mem _ hc)) hi
          have hspec := evalBvConcatLoop_spec hB.ctx tl w0 (bval w0 c0) htlLt hsum
          rcases hspec with ⟨htlBv, hfst, hloop⟩
          generalize hres : (tl.foldl
            (fun (p : Σ w : Nat, BitVec w) ck => match d.nodeSortExt ck with
              | .bv wk => ⟨p.1 + wk, p.2 ++ bval wk ck⟩ | _ => ⟨p.1, p.2⟩) ⟨w0, bval w0 c0⟩) = res
            at hfst hloop
          have hc0Lt : c0 < i := hmemBnd c0 List.mem_cons_self
          have hvals : (bcs.map fun x => ev x.1) = (c0 :: tl).map ev := by
            rw [← hbMap, List.map_map]; rfl
          have hcatEq : evalDagBvConcatList d bval (c0 :: tl) = res := by
            cases tl with
            | nil => dsimp only [evalDagBvConcatList]; rw [hs0, ← hres]; rfl
            | cons _ _ => dsimp only [evalDagBvConcatList]; rw [hs0]; exact hres
          have hev := hB.ctx.poolEq i hi nr .bvconcat bcs ⟨.bv res.1, res.2⟩ hnr har
            (by rw [hop]; rfl) (by decide) rfl rfl hbcs
            (by rw [hvals]; dsimp only [List.map]
                rw [pureDag_ev_typed hB.ctx (Nat.lt_trans hc0Lt hi) hs0 0#w0]
                dsimp only [evalTheoryOp?, evalBvConcat?, Bind.bind, Option.bind]
                rw [hloop])
          refine ⟨hlen3, hpoolBnd, c0 :: tl, hex, fun c hc => ?_, ?_⟩
          · rcases List.mem_cons.mp hc with rfl | hmem
            · exact ⟨hc0Lt, w0, (dag_nodeSortExt_bv_bounds d hs0).1, hs0⟩
            · exact ⟨hmemBnd c (List.mem_cons_of_mem _ hmem), htlBv c hmem⟩
          · rw [hcatEq]
            rcases res with ⟨rw, rv⟩
            dsimp only at hfst hev; subst hfst
            dsimp only [bval]; rw [hev, castDynVal?_self]; rfl
      | _ => rw [hs0] at hty; cases hty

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
      · omega
  boolConst := hB.boolConst
  in1 := fun i hi nr hnr har => by
    let bval := fun (w : Nat) (k : Nat) => (castDynVal? (.bv w) (ev k)).getD 0#w
    let ival := fun (k : Nat) => (castDynVal? .int (ev k)).getD 0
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
        · simp only [Bool.or_eq_true, decide_eq_true_eq, _root_.not_or] at hbad; omega
    have ha0Lt := Nat.lt_trans hc0 hi
    have in1BvSort {op : NodeOp}
        (h : op = .bvnego ∨ op = .bvSize ∨ op = .ubvToInt ∨ op = .sbvToInt)
        (hopS : NodeOp.ofUInt16? nr.op = some op) : ∃ w, d.nodeSortExt nr.a0.toNat = .bv w := by
      rcases pureDag_in1_spec hB.ctx hi hnr har hopS with ⟨_, pref, _, hprefS, hty⟩
      have hc0P : nr.a0.toNat < pref.size := by omega
      rcases h with rfl | rfl | rfl | rfl <;> {
        dsimp only [checkOpTypingB, NodeOp.casesOn] at hty
        simp only [List.map_cons, List.map_nil, hc0P, ↓reduceDIte] at hty
        cases hs0P : pref[nr.a0.toNat].sort with
        | bv w => exact ⟨w, (hprefS _ hc0P).symm.trans hs0P⟩
        | _ => rw [hs0P] at hty; cases hty }
    refine ⟨hc0, ?_, fun hop => ⟨(pureDag_holds_not hB.ctx hnr har hop).2.2.2.1,
      (pureDag_holds_not hB.ctx hnr har hop).2.2.2.2⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro hop; have hopS : NodeOp.ofUInt16? nr.op = some .purify := by rw [hop]; rfl
      rcases pureDag_in1_spec hB.ctx hi hnr har hopS with ⟨_, pref, _, hprefS, hty⟩
      have hc0P : nr.a0.toNat < pref.size := by omega
      dsimp only [checkOpTypingB, NodeOp.casesOn] at hty
      simp only [List.map_cons, List.map_nil, hc0P, ↓reduceDIte, beq_iff_eq] at hty
      have hsEq := (hprefS _ hc0P).symm.trans hty.symm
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
      rcases pureDag_in1_spec hB.ctx hi hnr har hopS with ⟨_, pref, _, hprefS, hty⟩
      have hc0P : nr.a0.toNat < pref.size := by omega
      dsimp only [checkOpTypingB, NodeOp.casesOn] at hty
      simp only [List.map_cons, List.map_nil, hc0P, ↓reduceDIte, hsI] at hty
      cases hs0P : pref[nr.a0.toNat].sort <;> rw [hs0P] at hty <;> try cases hty
      simp only [beq_iff_eq, SmtSort.bv.injEq] at hty
      have hs0 := (hprefS _ hc0P).symm.trans (hs0P.trans (congrArg SmtSort.bv hty.symm))
      have hev := hB.ctx.in1Eq i hi nr .bvnot ⟨.bv w, ~~~(bval w nr.a0.toNat)⟩ hnr har hopS rfl hc0
        (by rw [pureDag_ev_typed hB.ctx ha0Lt hs0 0#w]; rfl)
      exact ⟨hs0, by rw [hev, castDynVal?_self]; rfl⟩
    · intro hop w hsI; have hopS : NodeOp.ofUInt16? nr.op = some .bvneg := by rw [hop]; rfl
      rcases pureDag_in1_spec hB.ctx hi hnr har hopS with ⟨_, pref, _, hprefS, hty⟩
      have hc0P : nr.a0.toNat < pref.size := by omega
      dsimp only [checkOpTypingB, NodeOp.casesOn] at hty
      simp only [List.map_cons, List.map_nil, hc0P, ↓reduceDIte, hsI] at hty
      cases hs0P : pref[nr.a0.toNat].sort <;> rw [hs0P] at hty <;> try cases hty
      simp only [beq_iff_eq, SmtSort.bv.injEq] at hty
      exact ⟨(hprefS _ hc0P).symm.trans (hs0P.trans (congrArg SmtSort.bv hty.symm)),
        ((hB.bvHom w).2 i hi nr hnr hsI).1 har hop⟩
    · intro hop; have hopS : NodeOp.ofUInt16? nr.op = some .bvnego := by rw [hop]; rfl
      rcases in1BvSort (Or.inl rfl) hopS with ⟨w, hs0⟩
      have hev := hB.ctx.in1Eq i hi nr .bvnego ⟨.bool, Bv.bvnego (bval w nr.a0.toNat)⟩
        hnr har hopS rfl hc0 (by rw [pureDag_ev_typed hB.ctx ha0Lt hs0 0#w]; rfl)
      exact ⟨w, (dag_nodeSortExt_bv_bounds d hs0).1, hs0,
        (hB.ctx.holdsEq i hi).trans (by rw [hev]; rfl)⟩
    · intro hop; have hopS : NodeOp.ofUInt16? nr.op = some .bvSize := by rw [hop]; rfl
      rcases in1BvSort (Or.inr (Or.inl rfl)) hopS with ⟨w, hs0⟩
      have hw := dag_nodeSortExt_bv_bounds d hs0
      have hev := hB.ctx.in1Eq i hi nr .bvSize ⟨.int, (w : Int)⟩
        hnr har hopS rfl hc0 (by rw [pureDag_ev_typed hB.ctx ha0Lt hs0 0#w]; rfl)
      exact ⟨w, hw.1, hw.2, hs0, by rw [hev, castDynVal?_self]; rfl⟩
    · intro hop; have hopS : NodeOp.ofUInt16? nr.op = some .ubvToInt := by rw [hop]; rfl
      rcases in1BvSort (Or.inr (Or.inr (Or.inl rfl))) hopS with ⟨w, hs0⟩
      have hev := hB.ctx.in1Eq i hi nr .ubvToInt ⟨.int, ((bval w nr.a0.toNat).toNat : Int)⟩
        hnr har hopS rfl hc0 (by rw [pureDag_ev_typed hB.ctx ha0Lt hs0 0#w]; rfl)
      exact ⟨w, (dag_nodeSortExt_bv_bounds d hs0).1, hs0, by rw [hev, castDynVal?_self]; rfl⟩
    · intro hop; have hopS : NodeOp.ofUInt16? nr.op = some .sbvToInt := by rw [hop]; rfl
      rcases in1BvSort (Or.inr (Or.inr (Or.inr rfl))) hopS with ⟨w, hs0⟩
      have hev := hB.ctx.in1Eq i hi nr .sbvToInt ⟨.int, (bval w nr.a0.toNat).toInt⟩
        hnr har hopS rfl hc0 (by rw [pureDag_ev_typed hB.ctx ha0Lt hs0 0#w]; rfl)
      exact ⟨w, (dag_nodeSortExt_bv_bounds d hs0).1, hs0, by rw [hev, castDynVal?_self]; rfl⟩
  in2Bv := fun _ hi _ _ _ hnr har hsI heval => artDagHom_in2Bv hB hi hnr har hsI heval
  in2ConcatComp := fun i hi nr hnr har => by
    let bval := fun (w : Nat) (k : Nat) => (castDynVal? (.bv w) (ev k)).getD 0#w
    constructor
    · intro hop; have hopS : NodeOp.ofUInt16? nr.op = some .bvconcat := by rw [hop]; rfl
      rcases pureDag_in2_spec hB.ctx hi hnr har hopS (by decide) with
        ⟨hc0, hc1, pref, _, hprefS, hty⟩
      have hc0P : nr.a0.toNat < pref.size := by omega
      have hc1P : nr.a1.toNat < pref.size := by omega
      dsimp only [checkOpTypingB, NodeOp.casesOn] at hty
      simp only [List.length_cons, List.length_nil, show ¬ (2 < 2) by omega, ↓reduceIte,
        List.map_cons, List.map_nil, hc0P, hc1P, ↓reduceDIte] at hty
      cases hs0P : pref[nr.a0.toNat].sort with
      | bv w0 =>
        cases hs1P : pref[nr.a1.toNat].sort with
        | bv w1 =>
          rw [hs0P, hs1P] at hty; dsimp only [sumBvWidths?, sumBvWidths?.loop] at hty
          simp only [Bool.and_eq_true, beq_iff_eq] at hty
          have hs0 := (hprefS _ hc0P).symm.trans hs0P; have hs1 := (hprefS _ hc1P).symm.trans hs1P
          have hev := hB.ctx.in2Eq i hi nr .bvconcat
            ⟨.bv (w0 + w1), bval w0 nr.a0.toNat ++ bval w1 nr.a1.toNat⟩ hnr har hopS (by decide)
            rfl hc0 hc1
            (by rw [pureDag_ev_typed hB.ctx (Nat.lt_trans hc0 hi) hs0 0#w0,
                    pureDag_ev_typed hB.ctx (Nat.lt_trans hc1 hi) hs1 0#w1]; rfl)
          exact ⟨w0, w1, (dag_nodeSortExt_bv_bounds d hs0).1, (dag_nodeSortExt_bv_bounds d hs1).1,
            hc0, hc1, hs0, hs1, hty.2, by rw [hev, castDynVal?_self]; rfl⟩
        | _ => rw [hs0P, hs1P] at hty; cases hty
      | _ => rw [hs0P] at hty; cases hty
    · intro hop; have hopS : NodeOp.ofUInt16? nr.op = some .bvcomp := by rw [hop]; rfl
      rcases pureDag_in2_spec hB.ctx hi hnr har hopS (by decide) with
        ⟨hc0, hc1, pref, _, hprefS, hty⟩
      have hc0P : nr.a0.toNat < pref.size := by omega
      have hc1P : nr.a1.toNat < pref.size := by omega
      dsimp only [checkOpTypingB, NodeOp.casesOn] at hty
      simp only [List.map_cons, List.map_nil, hc0P, hc1P, ↓reduceDIte] at hty
      cases hs0P : pref[nr.a0.toNat].sort with
      | bv w0 =>
        cases hs1P : pref[nr.a1.toNat].sort with
        | bv w1 =>
          rw [hs0P, hs1P] at hty; simp only [Bool.and_eq_true, beq_iff_eq] at hty
          rcases hty with ⟨hwEq, hsIEq⟩; subst hwEq
          have hs0 := (hprefS _ hc0P).symm.trans hs0P; have hs1 := (hprefS _ hc1P).symm.trans hs1P
          have hev := hB.ctx.in2Eq i hi nr .bvcomp
            ⟨.bv 1, Bv.bvcomp (bval w0 nr.a0.toNat) (bval w0 nr.a1.toNat)⟩ hnr har hopS (by decide)
            rfl hc0 hc1
            (by rw [pureDag_ev_typed hB.ctx (Nat.lt_trans hc0 hi) hs0 0#w0,
                    pureDag_ev_typed hB.ctx (Nat.lt_trans hc1 hi) hs1 0#w0]
                dsimp only [evalTheoryOp?]; simp [castDynVal?_self]; rfl)
          exact ⟨w0, (dag_nodeSortExt_bv_bounds d hs0).1, hc0, hc1, hs0, hs1, hsIEq,
            by rw [hev, castDynVal?_self]; rfl⟩
        | _ => rw [hs0P, hs1P] at hty; cases hty
      | _ => rw [hs0P] at hty; cases hty
  in2Idx := fun i hi nr hnr har => by
    have hidx1 := hB.idxBv.1 i hi nr hnr har
    have bvIdx {op : NodeOp} {P : Nat → Nat → Prop}
        (h : op = .bvZeroExtend ∨ op = .bvSignExtend ∨ op = .bvRepeat ∨
          op = .bvRotateLeft ∨ op = .bvRotateRight)
        (hop : nr.op = op.toUInt16)
        (hkP : ∀ (hc0 : nr.a0.toNat < i) (hc1 : nr.a1.toNat < i) (xw : Nat)
          (hs1 : d.nodeSortExt nr.a1.toNat = .bv xw) (k : Nat)
          (hk : d.natLitAt? nr.a0.toNat = some k),
          (match op with
           | .bvZeroExtend | .bvSignExtend =>
             decide (xw + k < maxBvWidth) && d.nodeSortExt i == .bv (xw + k)
           | .bvRepeat =>
             decide (1 ≤ k) && decide (xw * k < maxBvWidth) && d.nodeSortExt i == .bv (xw * k)
           | _ => true && d.nodeSortExt i == .bv xw) = true → P xw k) :
        nr.a0.toNat < i ∧ nr.a1.toNat < i ∧
        ∃ xw > 0, d.nodeSortExt nr.a1.toNat = .bv xw ∧
          ∀ k, d.natLitAt? nr.a0.toNat = some k → P xw k := by
      have hopS : NodeOp.ofUInt16? nr.op = some op := by
        rw [hop]; exact NodeOp.ofUInt16?_toUInt16 op
      have hnT : op ≠ .dtTester := by
        rcases h with rfl | rfl | rfl | rfl | rfl <;> decide
      rcases in2_spec_nat hB hi hnr har hopS hnT with ⟨hc0, hc1, pref, _, hprefSN, hty⟩
      have hc0P : nr.a0.toNat < pref.size := by omega
      have hc1P : nr.a1.toNat < pref.size := by omega
      rcases h with rfl | rfl | rfl | rfl | rfl <;> {
        dsimp only [checkOpTypingB, NodeOp.casesOn] at hty
        simp only [List.map_cons, List.map_nil, hc0P, hc1P, ↓reduceDIte] at hty
        cases hs0P : pref[nr.a0.toNat].sort <;> rw [hs0P] at hty <;> try cases hty
        cases hs1P : pref[nr.a1.toNat].sort with
        | bv xw =>
          rw [hs1P] at hty; have hs1 := (hprefSN _ hc1P).1.symm.trans hs1P
          refine ⟨hc0, hc1, xw, (dag_nodeSortExt_bv_bounds d hs1).1, hs1, fun k hk => ?_⟩
          dsimp only at hty; simp only [hc0P, ↓reduceDIte, (hprefSN _ hc0P).2, hk,
            Option.isSome_some] at hty
          exact hkP hc0 hc1 xw hs1 k hk hty
        | _ => rw [hs1P] at hty; cases hty }
    refine ⟨?_,
      fun hop => bvIdx (Or.inl rfl) hop fun hc0 hc1 xw hs1 k hk hty => by
        simp only [Bool.and_eq_true, beq_iff_eq] at hty
        exact ⟨hty.2, (hidx1.2 xw k hc0 hc1 hs1 hk).1 hop hty.2⟩,
      fun hop => bvIdx (Or.inr (Or.inl rfl)) hop fun hc0 hc1 xw hs1 k hk hty => by
        simp only [Bool.and_eq_true, beq_iff_eq] at hty
        exact ⟨hty.2, (hidx1.2 xw k hc0 hc1 hs1 hk).2.1 hop hty.2⟩,
      fun hop => bvIdx (Or.inr (Or.inr (Or.inl rfl))) hop fun hc0 hc1 xw hs1 k hk hty => by
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hty
        exact ⟨by omega, hty.2, (hidx1.2 xw k hc0 hc1 hs1 hk).2.2.1 hop hty.2⟩,
      fun hop => bvIdx (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) hop fun hc0 hc1 xw hs1 k hk hty => by
        simp only [Bool.true_and, beq_iff_eq] at hty
        exact ⟨hty, (hidx1.2 xw k hc0 hc1 hs1 hk).2.2.2.1 hop hty⟩,
      fun hop => bvIdx (Or.inr (Or.inr (Or.inr (Or.inr rfl)))) hop fun hc0 hc1 xw hs1 k hk hty => by
        simp only [Bool.true_and, beq_iff_eq] at hty
        exact ⟨hty, (hidx1.2 xw k hc0 hc1 hs1 hk).2.2.2.2 hop hty⟩⟩
    intro hop
    rcases in2_spec_nat hB hi hnr har (by rw [hop]; rfl : _ = some .intToBv) (by decide) with
      ⟨hc0, hc1, pref, _, hprefSN, hty⟩
    have hc0P : nr.a0.toNat < pref.size := by omega
    have hc1P : nr.a1.toNat < pref.size := by omega
    dsimp only [checkOpTypingB] at hty
    simp only [List.map_cons, List.map_nil, hc0P, hc1P, ↓reduceDIte] at hty
    cases hs0P : pref[nr.a0.toNat].sort <;> rw [hs0P] at hty <;> try cases hty
    cases hs1P : pref[nr.a1.toNat].sort <;> rw [hs1P] at hty <;> try cases hty
    have hs1 := (hprefSN _ hc1P).1.symm.trans hs1P
    refine ⟨hc0, hc1, hs1, fun k hk => ?_⟩
    dsimp only at hty; simp only [hc0P, ↓reduceDIte, (hprefSN _ hc0P).2, hk,
      Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hty
    exact ⟨by omega, hty.2, hidx1.1 hop hc0 hc1 hs1 k hk hty.2⟩
  in2BoolCmp := fun _ hi _ hnr har => artDagHom_in2BoolCmp hB hi hnr har
  pooled := fun _ hi _ hnr har => artDagHom_pooled hB hi hnr har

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
