/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.Ref.Aig
public import LeanQbe.T.Examples.Bitblast.Ref.BVProgInit
public import LeanQbe.T.Examples.CircuitLib.AigStrash
import LeanQbe.T.Examples.Cec.Seq.AigGrind

/-!
# Shared `BVProgInit.RadixTree` & 1-Bit `Assignment` Lemmas (`CircuitLib.RadixTree`)

Pure `<= std3` shared proof library for `Bitblast.Ref.BVProgInit.RadixTree` lookup-after-insert
and `bvpAssignOfBool` (`RArray`-backed 1-bit boolean assignment) lemmas. Shared across
`Bitblast.Proofs.Lib.Bvp1`, `Cec.BvAigBlast`, `Cec.MulCutNative.LinkSpec`, and
`Cec.Seq.AigToBvp1`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.CircuitLib.RadixTree

open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Bitblast.Ref.BVProgInit (RadixTree u32Bound)

/-! ## 1. `BVProgInit.RadixTree` Lookup-After-Insert Lemmas (`idx < 2^32`) -/

private theorem nat_beq_false {a b : Nat} (h : a ≠ b) : Nat.beq a b = false := by
  cases hc : Nat.beq a b
  · rfl
  · exact absurd (Nat.beq_eq.mp hc) h

private theorem r_blt0 : Nat.blt 0 2 = true := rfl
private theorem r_blt1 : Nat.blt 1 2 = true := rfl
private theorem r_blt2 : Nat.blt 2 2 = false := rfl
private theorem r_blt3 : Nat.blt 3 2 = false := rfl
private theorem r_beq00 : Nat.beq 0 0 = true := rfl
private theorem r_beq10 : Nat.beq 1 0 = false := rfl
private theorem r_beq22 : Nat.beq 2 2 = true := rfl
private theorem r_beq32 : Nat.beq 3 2 = false := rfl

private theorem radixTree_getAux_empty {α : Type} (fuel idx : Nat) :
    RadixTree.getAux (α := α) fuel .empty idx = none := by
  cases fuel <;> rfl

private theorem radixTree_getAux_insertAux_same {α : Type} :
    ∀ (fuel : Nat) (t : RadixTree α) (idx : Nat) (x : α),
      idx < 4 ^ fuel →
      RadixTree.getAux fuel (RadixTree.insertAux fuel t idx x) idx = some x
  | 0, .empty, _, _, _ => rfl
  | 0, .node _ _ _ _ _, _, _, _ => rfl
  | fuel + 1, t, idx, x, hlt => by
    have hpow : 4 ^ (fuel + 1) = 4 ^ fuel * 4 := Nat.pow_succ 4 fuel
    cases t with
    | empty =>
      by_cases h0 : idx = 0
      · subst h0; rfl
      · have hq : idx / 4 < 4 ^ fuel := by omega
        have hrem : idx % 4 = 0 ∨ idx % 4 = 1 ∨ idx % 4 = 2 ∨ idx % 4 = 3 := by omega
        have hne0 := nat_beq_false h0
        rcases hrem with hr | hr | hr | hr <;>
          (dsimp only [RadixTree.insertAux]
           simp only [hne0, hr, r_blt0, r_blt1, r_blt2, r_blt3,
             r_beq00, r_beq10, r_beq22, r_beq32]
           dsimp only [RadixTree.getAux]
           simp only [hne0, hr, r_blt0, r_blt1, r_blt2, r_blt3,
             r_beq00, r_beq10, r_beq22, r_beq32]
           exact radixTree_getAux_insertAux_same fuel .empty (idx / 4) x hq)
    | node v c0 c1 c2 c3 =>
      by_cases h0 : idx = 0
      · subst h0; rfl
      · have hq : idx / 4 < 4 ^ fuel := by omega
        have hrem : idx % 4 = 0 ∨ idx % 4 = 1 ∨ idx % 4 = 2 ∨ idx % 4 = 3 := by omega
        have hne0 := nat_beq_false h0
        rcases hrem with hr | hr | hr | hr
        · dsimp only [RadixTree.insertAux]; simp only [hne0, hr, r_blt0, r_beq00]
          dsimp only [RadixTree.getAux]; simp only [hne0, hr, r_blt0, r_beq00]
          exact radixTree_getAux_insertAux_same fuel c0 (idx / 4) x hq
        · dsimp only [RadixTree.insertAux]; simp only [hne0, hr, r_blt1, r_beq10]
          dsimp only [RadixTree.getAux]; simp only [hne0, hr, r_blt1, r_beq10]
          exact radixTree_getAux_insertAux_same fuel c1 (idx / 4) x hq
        · dsimp only [RadixTree.insertAux]; simp only [hne0, hr, r_blt2, r_beq22]
          dsimp only [RadixTree.getAux]; simp only [hne0, hr, r_blt2, r_beq22]
          exact radixTree_getAux_insertAux_same fuel c2 (idx / 4) x hq
        · dsimp only [RadixTree.insertAux]; simp only [hne0, hr, r_blt3, r_beq32]
          dsimp only [RadixTree.getAux]; simp only [hne0, hr, r_blt3, r_beq32]
          exact radixTree_getAux_insertAux_same fuel c3 (idx / 4) x hq

private theorem radixTree_getAux_insertAux_ne {α : Type} :
    ∀ (fuel : Nat) (t : RadixTree α) (i j : Nat) (x : α),
      i < 4 ^ fuel → j < 4 ^ fuel → i ≠ j →
      RadixTree.getAux fuel (RadixTree.insertAux fuel t i x) j = RadixTree.getAux fuel t j
  | 0, _, i, j, _, hi, hj, _ => by rw [Nat.pow_zero] at hi hj; omega
  | fuel + 1, t, i, j, x, hi, hj, hne => by
    have hpow : 4 ^ (fuel + 1) = 4 ^ fuel * 4 := Nat.pow_succ 4 fuel
    cases t with
    | empty =>
      rw [radixTree_getAux_empty]
      by_cases hi0 : i = 0
      · subst hi0
        have hbj := nat_beq_false (show j ≠ 0 from fun h => hne h.symm)
        dsimp only [RadixTree.insertAux]
        dsimp only [RadixTree.getAux]; simp only [hbj]
        have hrj : j % 4 = 0 ∨ j % 4 = 1 ∨ j % 4 = 2 ∨ j % 4 = 3 := by omega
        rcases hrj with hr | hr | hr | hr <;>
          (simp only [hr, r_blt0, r_blt1, r_blt2, r_blt3,
             r_beq00, r_beq10, r_beq22, r_beq32]
           exact radixTree_getAux_empty fuel (j / 4))
      · have hbi := nat_beq_false hi0
        by_cases hj0 : j = 0
        · subst hj0
          have hri : i % 4 = 0 ∨ i % 4 = 1 ∨ i % 4 = 2 ∨ i % 4 = 3 := by omega
          rcases hri with hr | hr | hr | hr <;>
            (dsimp only [RadixTree.insertAux]
             simp only [hbi, hr, r_blt0, r_blt1, r_blt2, r_blt3,
               r_beq00, r_beq10, r_beq22, r_beq32]
             rfl)
        · have hbj := nat_beq_false hj0
          have hiq : i / 4 < 4 ^ fuel := by omega
          have hjq : j / 4 < 4 ^ fuel := by omega
          have hri : i % 4 = 0 ∨ i % 4 = 1 ∨ i % 4 = 2 ∨ i % 4 = 3 := by omega
          have hrj : j % 4 = 0 ∨ j % 4 = 1 ∨ j % 4 = 2 ∨ j % 4 = 3 := by omega
          rcases hri with h1 | h1 | h1 | h1 <;> rcases hrj with h2 | h2 | h2 | h2 <;>
            (dsimp only [RadixTree.insertAux]
             simp only [hbi, h1, r_blt0, r_blt1, r_blt2, r_blt3,
               r_beq00, r_beq10, r_beq22, r_beq32]
             dsimp only [RadixTree.getAux]
             simp only [hbj, h2, r_blt0, r_blt1, r_blt2, r_blt3,
               r_beq00, r_beq10, r_beq22, r_beq32])
          all_goals
            first
            | exact radixTree_getAux_empty fuel (j / 4)
            | (rw [radixTree_getAux_insertAux_ne fuel .empty (i / 4) (j / 4) x hiq hjq (by omega)]
               exact radixTree_getAux_empty fuel (j / 4))
    | node v c0 c1 c2 c3 =>
      by_cases hi0 : i = 0
      · subst hi0
        have hbj := nat_beq_false (show j ≠ 0 from fun h => hne h.symm)
        dsimp only [RadixTree.insertAux]
        conv => lhs; dsimp only [RadixTree.getAux]
        conv => rhs; dsimp only [RadixTree.getAux]
        simp only [hbj]
      · have hbi := nat_beq_false hi0
        by_cases hj0 : j = 0
        · subst hj0
          have hri : i % 4 = 0 ∨ i % 4 = 1 ∨ i % 4 = 2 ∨ i % 4 = 3 := by omega
          rcases hri with hr | hr | hr | hr <;>
            (dsimp only [RadixTree.insertAux]
             simp only [hbi, hr, r_blt0, r_blt1, r_blt2, r_blt3,
               r_beq00, r_beq10, r_beq22, r_beq32]
             rfl)
        · have hbj := nat_beq_false hj0
          have hiq : i / 4 < 4 ^ fuel := by omega
          have hjq : j / 4 < 4 ^ fuel := by omega
          have hri : i % 4 = 0 ∨ i % 4 = 1 ∨ i % 4 = 2 ∨ i % 4 = 3 := by omega
          have hrj : j % 4 = 0 ∨ j % 4 = 1 ∨ j % 4 = 2 ∨ j % 4 = 3 := by omega
          rcases hri with h1 | h1 | h1 | h1 <;> rcases hrj with h2 | h2 | h2 | h2 <;>
            (dsimp only [RadixTree.insertAux]
             simp only [hbi, h1, r_blt0, r_blt1, r_blt2, r_blt3,
               r_beq00, r_beq10, r_beq22, r_beq32]
             conv => lhs; dsimp only [RadixTree.getAux]
             conv => rhs; dsimp only [RadixTree.getAux]
             simp only [hbj, h2, r_blt0, r_blt1, r_blt2, r_blt3,
               r_beq00, r_beq10, r_beq22, r_beq32])
          all_goals
            first
            | rfl
            | exact radixTree_getAux_insertAux_ne fuel _ (i / 4) (j / 4) x hiq hjq (by omega)

public theorem radixTree_get?_empty {α : Type} (idx : Nat) :
    (RadixTree.empty : RadixTree α).get? idx = none := rfl

public theorem radixTree_get?_insert_same {α : Type} (t : RadixTree α) {idx : Nat} (x : α)
    (h : idx < u32Bound) : (t.insert idx x).get? idx = some x :=
  radixTree_getAux_insertAux_same 16 t idx x (by dsimp only [u32Bound] at h; exact h)

public theorem radixTree_get?_insert_ne {α : Type} (t : RadixTree α) {i j : Nat} (x : α)
    (hi : i < u32Bound) (hj : j < u32Bound) (hne : i ≠ j) :
    (t.insert i x).get? j = t.get? j :=
  radixTree_getAux_insertAux_ne 16 t i j x
    (by dsimp only [u32Bound] at hi; exact hi) (by dsimp only [u32Bound] at hj; exact hj) hne

/-! ## 2. 1-Bit Boolean `BVProgInit.Assignment` Builder & Lookup Lemmas -/

/-- Build a `BVProgInit.Assignment` mapping variable `i < n` to 1-bit `BitVec.ofBool (iv i)`. -/
@[expose] public def bvpAssignOfBool (iv : Nat → Bool) (n : Nat) : BVProgInit.Assignment :=
  let rec build (lo len : Nat) : BVProgInit.Assignment :=
    match len with
    | 0 => .leaf ⟨BitVec.ofBool (iv lo)⟩
    | 1 => .leaf ⟨BitVec.ofBool (iv lo)⟩
    | m + 2 =>
      let half := (m + 2) / 2
      .branch (lo + half) (build lo half) (build (lo + half) (m + 2 - half))
  build 0 n

private theorem bvpAssignOfBool_build_get (iv : Nat → Bool) :
    ∀ (len lo i : Nat), lo ≤ i → i < lo + len →
      (bvpAssignOfBool.build iv lo len).get i = ⟨BitVec.ofBool (iv i)⟩ := by
  intro len
  induction len using Nat.strongRecOn with
  | ind len ih =>
    intro lo i hlo hhi
    match len with
    | 0 => omega
    | 1 =>
      have : i = lo := by omega
      subst this; unfold bvpAssignOfBool.build Lean.RArray.get; rfl
    | m + 2 =>
      by_cases hlt : i < lo + (m + 2) / 2
      · have hble : (lo + (m + 2) / 2).ble i = false := by
          cases h : (lo + (m + 2) / 2).ble i
          · rfl
          · have := Nat.ble_eq.mp h; omega
        have hstep : (bvpAssignOfBool.build iv lo (m + 2)).get i =
            (bvpAssignOfBool.build iv lo ((m + 2) / 2)).get i := by
          conv => lhs; unfold bvpAssignOfBool.build; unfold Lean.RArray.get
          dsimp only; rw [hble]
        rw [hstep]
        exact ih _ (by omega) lo i hlo hlt
      · have hble : (lo + (m + 2) / 2).ble i = true := Nat.ble_eq.mpr (by omega)
        have hstep : (bvpAssignOfBool.build iv lo (m + 2)).get i =
            (bvpAssignOfBool.build iv (lo + (m + 2) / 2) (m + 2 - (m + 2) / 2)).get i := by
          conv => lhs; unfold bvpAssignOfBool.build; unfold Lean.RArray.get
          dsimp only; rw [hble]
        rw [hstep]
        exact ih _ (by omega) (lo + (m + 2) / 2) i (by omega) (by omega)

public theorem bvpAssignOfBool_get (iv : Nat → Bool) {n i : Nat} (hi : i < n) :
    (bvpAssignOfBool iv n).get i = ⟨BitVec.ofBool (iv i)⟩ :=
  bvpAssignOfBool_build_get iv n 0 i (Nat.zero_le _) (by omega)

public theorem bvExpr_eval_var1 (iv : Nat → Bool) {n i : Nat} (hi : i < n) :
    BVProgInit.BVExpr.eval (bvpAssignOfBool iv n) (BVProgInit.BVExpr.var (w := 1) i) =
      BitVec.ofBool (iv i) := by
  dsimp only [BVProgInit.BVExpr.eval]
  rw [bvpAssignOfBool_get iv hi]
  rfl

/-! ## 3. `O(log N)` `RadixTree`-Backed Smart-AND Strasher (`TreeGatesRel`, `treeMkAnd`) -/

section TreeStrash
open LeanQbe.T.Examples.CircuitLib.AigStrash
open LeanQbe.T.Examples.Cec.Seq.AigGrind

/-- Simulation relation between a `RadixTree` gate map `(nPi, newCount, newGates)` and `g : Aig`. -/
public structure TreeGatesRel (nPi newCount : Nat)
    (newGates : RadixTree (UInt32 × UInt32)) (g : Aig) : Prop where
  wf : g.Wf
  atoms_eq : g.A = nPi
  sz_eq : g.nodes.size = newCount
  len_le : nPi + 1 + newCount ≤ 0x04000000
  get_ok : ∀ i (hi : i < g.nodes.size), newGates.get? (nPi + 1 + i) = some g.nodes[i]

/-- `O(log N)` smart-AND + hint-checked gate constructor on `(newGates, newCount)` backed by
`CircuitLib.AigStrash.smartAndClassify`. -/
@[expose] public def treeMkAnd (nPi newCount : Nat) (newGates : RadixTree (UInt32 × UInt32))
    (lhs rhs : UInt32) (hint : Nat) :
    Option (RadixTree (UInt32 × UInt32) × Nat × UInt32) :=
  match smartAndClassify lhs rhs with
  | .constLit out => some (newGates, newCount, out)
  | .gate l r =>
    let push :=
      let nid := nPi + 1 + newCount
      match Nat.blt nid aigerMaxM with
      | true => some (newGates.insert nid (l, r), newCount + 1, UInt32.ofNat (2 * nid))
      | false => none
    if Nat.blt nPi hint && Nat.blt hint (nPi + 1 + newCount) then
      match newGates.get? hint with
      | some (gl, gr) =>
        if gl == l && gr == r then
          some (newGates, newCount, UInt32.ofNat (2 * hint))
        else
          push
      | none => push
    else
      push

private theorem treePushGate_ok {nPi nc nc' : Nat}
    {ng ng' : RadixTree (UInt32 × UInt32)} {g : Aig} {l r out : UInt32}
    (hrel : TreeGatesRel nPi nc ng g) (hl : LitWf g l) (hr : LitWf g r)
    (hm : (match Nat.blt (nPi + 1 + nc) aigerMaxM with
      | true => some (ng.insert (nPi + 1 + nc) (l, r), nc + 1,
          UInt32.ofNat (2 * (nPi + 1 + nc)))
      | false => none) = some (ng', nc', out)) :
    ∃ g' : Aig, g ≤ g' ∧ TreeGatesRel nPi nc' ng' g' ∧ LitWf g' out ∧
      ∀ ρ, g'.evalLit ρ out = (g.evalLit ρ l && g.evalLit ρ r) := by
  rcases hltb : Nat.blt (nPi + 1 + nc) aigerMaxM with _ | _
  · simp [hltb] at hm
  simp only [hltb, Option.some.injEq, Prod.mk.injEq] at hm
  rcases hm with ⟨rfl, rfl, rfl⟩
  have hlt : nPi + 1 + nc < aigerMaxM := Nat.blt_eq.mp hltb
  have hnid32 : nPi + 1 + nc < u32Bound := by unfold aigerMaxM u32Bound at *; omega
  have h2_32 : 2 * (g.A + 1 + g.nodes.size) < 2 ^ 32 := by
    rw [hrel.atoms_eq, hrel.sz_eq]; unfold aigerMaxM at hlt; omega
  let gp := g.pushNode l r
  have hgp2 : gp.2 = UInt32.ofNat (2 * (nPi + 1 + nc)) := by
    simp [gp, Aig.pushNode, hrel.atoms_eq, hrel.sz_eq]
  refine ⟨gp.1, Aig.pushNode_extends g l r, {
    wf := Aig.pushNode_wf hrel.wf hl hr
    atoms_eq := hrel.atoms_eq
    sz_eq := by simp [gp, Aig.pushNode, hrel.sz_eq]
    len_le := by unfold aigerMaxM at hlt; omega
    get_ok := fun i hi => by
      simp only [gp, Aig.pushNode, Array.size_push] at hi
      by_cases hi_lt : i < g.nodes.size
      · simp only [gp, Aig.pushNode, Array.getElem_push_lt hi_lt]
        rw [radixTree_get?_insert_ne ng _ hnid32 (by rw [← hrel.sz_eq] at hnid32; omega)
          (by rw [← hrel.sz_eq]; omega)]
        exact hrel.get_ok i hi_lt
      · obtain rfl : i = g.nodes.size := by omega
        simp only [gp, Aig.pushNode, Array.getElem_push_eq]
        rw [hrel.sz_eq]
        exact radixTree_get?_insert_same ng (l, r) hnid32
  }, ?_, fun ρ => ?_⟩
  · unfold LitWf
    rw [u32_ofNat_two_mul_lsr1 _ (by unfold aigerMaxM at hlt; omega)]
    simp [gp, Aig.pushNode, hrel.atoms_eq, hrel.sz_eq]
  · rw [← hgp2]; exact Aig.pushNode_evalLit hrel.wf ρ hl hr h2_32

public theorem treeMkAnd_ok {nPi nc nc' : Nat}
    {ng ng' : RadixTree (UInt32 × UInt32)} {g : Aig} {lhs rhs out : UInt32} {hint : Nat}
    (hrel : TreeGatesRel nPi nc ng g)
    (hl : LitWf g lhs) (hr : LitWf g rhs)
    (hm : treeMkAnd nPi nc ng lhs rhs hint = some (ng', nc', out)) :
    ∃ g' : Aig, g ≤ g' ∧ TreeGatesRel nPi nc' ng' g' ∧ LitWf g' out ∧
      ∀ ρ, g'.evalLit ρ out = (g.evalLit ρ lhs && g.evalLit ρ rhs) := by
  unfold treeMkAnd at hm
  have hspec := smartAndClassify_spec g lhs rhs
  cases hcl : smartAndClassify lhs rhs with
  | constLit c =>
    rw [hcl] at hm hspec
    simp only [Option.some.injEq, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl, rfl⟩
    exact ⟨g, Aig.extends_rfl g, hrel, hspec.1 hl hr, hspec.2⟩
  | gate l r =>
    rw [hcl] at hm hspec
    obtain ⟨hlw, hrw⟩ := hspec.2.1 hl hr
    suffices hlr : ∃ g' : Aig, g ≤ g' ∧ TreeGatesRel nPi nc' ng' g' ∧ LitWf g' out ∧
        ∀ ρ, g'.evalLit ρ out = (g.evalLit ρ l && g.evalLit ρ r) by
      obtain ⟨g', he', hr', ho', hev'⟩ := hlr
      exact ⟨g', he', hr', ho', fun ρ => (hev' ρ).trans (hspec.2.2 ρ)⟩
    by_cases hhb : (Nat.blt nPi hint && Nat.blt hint (nPi + 1 + nc)) = true
    · simp only [hhb, ↓reduceIte] at hm
      simp only [Bool.and_eq_true] at hhb
      have hh1 : nPi < hint := Nat.blt_eq.mp hhb.1
      have hh2 : hint < nPi + 1 + nc := Nat.blt_eq.mp hhb.2
      have hi_lt : hint - (nPi + 1) < g.nodes.size := by rw [hrel.sz_eq]; omega
      have hget_h := hrel.get_ok (hint - (nPi + 1)) hi_lt
      rw [show nPi + 1 + (hint - (nPi + 1)) = hint by omega] at hget_h
      rw [hget_h] at hm; dsimp only at hm
      by_cases hglr : (g.nodes[hint - (nPi + 1)].1 == l &&
          g.nodes[hint - (nPi + 1)].2 == r) = true
      · simp only [hglr, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hm
        rcases hm with ⟨rfl, rfl, rfl⟩
        simp only [Bool.and_eq_true, beq_iff_eq] at hglr
        have h2h : 2 * hint < 2 ^ 32 := by have := hrel.len_le; omega
        refine ⟨g, Aig.extends_rfl g, hrel, ?_, fun ρ => ?_⟩
        · unfold LitWf
          rw [u32_ofNat_two_mul_lsr1 _ h2h, hrel.atoms_eq, hrel.sz_eq]; omega
        · rw [evalNode_ofNat2_eq g ρ hint h2h,
            show hint = g.A + 1 + (hint - (nPi + 1)) by rw [hrel.atoms_eq]; omega,
            Aig.evalNode_gate hrel.wf ρ hi_lt, hglr.1, hglr.2]
      · simp only [hglr, Bool.false_eq_true, ↓reduceIte] at hm
        exact treePushGate_ok hrel hlw hrw hm
    · simp only [hhb, Bool.false_eq_true, ↓reduceIte] at hm
      exact treePushGate_ok hrel hlw hrw hm

end TreeStrash

end LeanQbe.T.Examples.CircuitLib.RadixTree
