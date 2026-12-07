/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Std.Tactic.BVDecide.Bitblast.BVExpr.Basic
public import LeanQbe.T.Examples.Bitblast.Ref.Aig
public import LeanQbe.T.Examples.Bitblast.Ref.BVProg
public import LeanQbe.T.Examples.Arisca.ArtCore
public import LeanQbe.T.Examples.Arisca.ArtSound
public import LeanQbe.T.Examples.Arisca.Spec.Sem
public import LeanQbe.T.Examples.Cec.Ref.Miter
public import LeanQbe.T.Examples.Cec.Ref.Wire
public import LeanQbe.T.Examples.Cec.Model.Strash
public import LeanQbe.T.Examples.Cec.Model.Checker
public import LeanQbe.T.Examples.Cec.Seq.Aiger
public import LeanQbe.T.Examples.Cec.Seq.AigerMiter
public import LeanQbe.T.Examples.Cec.Seq.Aiger19Arisca
public import LeanQbe.T.Examples.Cec.Seq.AigerEncode
public import LeanQbe.T.Examples.Cec.BvAigOps

/-!
# Certified `BVP1` → `Aig` / `CEC2` / Binary `AIGER` Bridge & Kernel FRAIG Verifier
  (`Cec.BvAigBridge`, Readiness R13 / `P1-01` Gap 5 & `T2a`)

Provides one shared certified `<= std3` bitblasting and proof-checking bridge from `BVP1` word
programs (`BVProg.parseWords ws = some e`) to:
1. **`blastWordsToMiter` & `blastWordsToCecProb`**: `HashMap`-free, `@[expose]` DAG bitblaster
   over all 32 `BVP1` opcodes using `BVProg.RadixTree`, emitting multi-output `w`-bit miters for
   `not (lhs == rhs)` and single-output `[(root, 0)]` miters for general formulas.
2. **Zero-Custom-Axiom Kernel FRAIG + DPLL Verifier (`verifyCecFraig` / `verifyBvpFraig`)**:
   `RadixTree`-backed (`0` `WellFounded.fix`, `0` `dirtyMap`) `CEH2`-equivalent FRAIG proof
   checker proving `unsat_of_verifyBvpFraig` (`<= std3`, `0` solver axioms!).
3. **Native `cec_check_bytes` Bridge (`unsat_of_bvp_cec_prob` / `unsat_of_bvp_cec_words`)**:
   connects `parseCecProb (encodeCecProbOf p)` + `MiterEquiv` to `e.Unsat` without
   `_leanqbe.bv_solve.ax`.
4. **Shared `T2a` `arisca_check_bytes` Bridge (`blastWordsToAigerMiter` /
   `unsat_of_bvp_arisca_miter` / `unsat_of_bvp_arisca_words`)**: connects canonical binary AIGER
   `encodeAigerSeq` + `Arisca.parseAig` + `ariscaCircuitProp 2#32` (`SPEC_MITER`) to `e.Unsat`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cec

open Std.Tactic.BVDecide
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Bitblast.Ref.BVProg (RadixTree BinTree u32Bound isU32)
open LeanQbe.T.Examples.Arisca.Spec
open LeanQbe.T.Examples.Cec.Ref
open LeanQbe.T.Examples.Cec.Model
open LeanQbe.T.Examples.Cec.Seq

@[expose] public section

/-! ## 1. `BVProg.RadixTree` Lookup Lemmas (`idx < 2^32`) -/

private theorem nat_beq_false_loc {a b : Nat} (h : a ≠ b) : Nat.beq a b = false := by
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

private theorem radix_getAux_empty_loc {α : Type} (fuel idx : Nat) :
    RadixTree.getAux (α := α) fuel .empty idx = none := by
  cases fuel <;> rfl

private theorem radix_getAux_insertAux_same_loc {α : Type} :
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
        have hne0 := nat_beq_false_loc h0
        rcases hrem with hr | hr | hr | hr <;>
          (unfold RadixTree.insertAux
           simp only [hne0, hr, r_blt0, r_blt1, r_blt2, r_blt3, r_beq00, r_beq10, r_beq22, r_beq32]
           unfold RadixTree.getAux
           simp only [hne0, hr, r_blt0, r_blt1, r_blt2, r_blt3, r_beq00, r_beq10, r_beq22, r_beq32]
           exact radix_getAux_insertAux_same_loc fuel .empty (idx / 4) x hq)
    | node v c0 c1 c2 c3 =>
      by_cases h0 : idx = 0
      · subst h0; rfl
      · have hq : idx / 4 < 4 ^ fuel := by omega
        have hrem : idx % 4 = 0 ∨ idx % 4 = 1 ∨ idx % 4 = 2 ∨ idx % 4 = 3 := by omega
        have hne0 := nat_beq_false_loc h0
        rcases hrem with hr | hr | hr | hr
        · unfold RadixTree.insertAux; simp only [hne0, hr, r_blt0, r_beq00]
          unfold RadixTree.getAux; simp only [hne0, hr, r_blt0, r_beq00]
          exact radix_getAux_insertAux_same_loc fuel c0 (idx / 4) x hq
        · unfold RadixTree.insertAux; simp only [hne0, hr, r_blt1, r_beq10]
          unfold RadixTree.getAux; simp only [hne0, hr, r_blt1, r_beq10]
          exact radix_getAux_insertAux_same_loc fuel c1 (idx / 4) x hq
        · unfold RadixTree.insertAux; simp only [hne0, hr, r_blt2, r_beq22]
          unfold RadixTree.getAux; simp only [hne0, hr, r_blt2, r_beq22]
          exact radix_getAux_insertAux_same_loc fuel c2 (idx / 4) x hq
        · unfold RadixTree.insertAux; simp only [hne0, hr, r_blt3, r_beq32]
          unfold RadixTree.getAux; simp only [hne0, hr, r_blt3, r_beq32]
          exact radix_getAux_insertAux_same_loc fuel c3 (idx / 4) x hq

private theorem radix_getAux_insertAux_ne_loc {α : Type} :
    ∀ (fuel : Nat) (t : RadixTree α) (i j : Nat) (x : α),
      i < 4 ^ fuel → j < 4 ^ fuel → i ≠ j →
      RadixTree.getAux fuel (RadixTree.insertAux fuel t i x) j = RadixTree.getAux fuel t j
  | 0, _, i, j, _, hi, hj, _ => by simp at hi hj; omega
  | fuel + 1, t, i, j, x, hi, hj, hne => by
    have hpow : 4 ^ (fuel + 1) = 4 ^ fuel * 4 := Nat.pow_succ 4 fuel
    cases t with
    | empty =>
      rw [radix_getAux_empty_loc]
      by_cases hi0 : i = 0
      · subst hi0
        have hbj := nat_beq_false_loc (show j ≠ 0 from fun h => hne h.symm)
        unfold RadixTree.insertAux; dsimp only
        unfold RadixTree.getAux; simp only [hbj]
        have hrj : j % 4 = 0 ∨ j % 4 = 1 ∨ j % 4 = 2 ∨ j % 4 = 3 := by omega
        rcases hrj with hr | hr | hr | hr <;>
          (simp only [hr, r_blt0, r_blt1, r_blt2, r_blt3, r_beq00, r_beq10, r_beq22, r_beq32]
           exact radix_getAux_empty_loc fuel (j / 4))
      · have hbi := nat_beq_false_loc hi0
        by_cases hj0 : j = 0
        · subst hj0
          have hri : i % 4 = 0 ∨ i % 4 = 1 ∨ i % 4 = 2 ∨ i % 4 = 3 := by omega
          rcases hri with hr | hr | hr | hr <;>
            (unfold RadixTree.insertAux
             simp only [hbi, hr, r_blt0, r_blt1, r_blt2, r_blt3, r_beq00, r_beq10, r_beq22, r_beq32]
             rfl)
        · have hbj := nat_beq_false_loc hj0
          have hiq : i / 4 < 4 ^ fuel := by omega
          have hjq : j / 4 < 4 ^ fuel := by omega
          have hri : i % 4 = 0 ∨ i % 4 = 1 ∨ i % 4 = 2 ∨ i % 4 = 3 := by omega
          have hrj : j % 4 = 0 ∨ j % 4 = 1 ∨ j % 4 = 2 ∨ j % 4 = 3 := by omega
          rcases hri with h1 | h1 | h1 | h1 <;> rcases hrj with h2 | h2 | h2 | h2 <;>
            (unfold RadixTree.insertAux
             simp only [hbi, h1, r_blt0, r_blt1, r_blt2, r_blt3, r_beq00, r_beq10, r_beq22, r_beq32]
             unfold RadixTree.getAux
             simp only [hbj, h2, r_blt0, r_blt1, r_blt2, r_blt3, r_beq00, r_beq10,
               r_beq22, r_beq32])
          all_goals
            first
            | exact radix_getAux_empty_loc fuel (j / 4)
            | (rw [radix_getAux_insertAux_ne_loc fuel .empty (i / 4) (j / 4) x hiq hjq (by omega)]
               exact radix_getAux_empty_loc fuel (j / 4))
    | node v c0 c1 c2 c3 =>
      by_cases hi0 : i = 0
      · subst hi0
        have hbj := nat_beq_false_loc (show j ≠ 0 from fun h => hne h.symm)
        unfold RadixTree.insertAux; dsimp only
        conv => lhs; unfold RadixTree.getAux
        conv => rhs; unfold RadixTree.getAux
        simp only [hbj]
      · have hbi := nat_beq_false_loc hi0
        by_cases hj0 : j = 0
        · subst hj0
          have hri : i % 4 = 0 ∨ i % 4 = 1 ∨ i % 4 = 2 ∨ i % 4 = 3 := by omega
          rcases hri with hr | hr | hr | hr <;>
            (unfold RadixTree.insertAux
             simp only [hbi, hr, r_blt0, r_blt1, r_blt2, r_blt3, r_beq00, r_beq10, r_beq22, r_beq32]
             rfl)
        · have hbj := nat_beq_false_loc hj0
          have hiq : i / 4 < 4 ^ fuel := by omega
          have hjq : j / 4 < 4 ^ fuel := by omega
          have hri : i % 4 = 0 ∨ i % 4 = 1 ∨ i % 4 = 2 ∨ i % 4 = 3 := by omega
          have hrj : j % 4 = 0 ∨ j % 4 = 1 ∨ j % 4 = 2 ∨ j % 4 = 3 := by omega
          rcases hri with h1 | h1 | h1 | h1 <;> rcases hrj with h2 | h2 | h2 | h2 <;>
            (unfold RadixTree.insertAux
             simp only [hbi, h1, r_blt0, r_blt1, r_blt2, r_blt3, r_beq00, r_beq10, r_beq22, r_beq32]
             conv => lhs; unfold RadixTree.getAux
             conv => rhs; unfold RadixTree.getAux
             simp only [hbj, h2, r_blt0, r_blt1, r_blt2, r_blt3, r_beq00, r_beq10,
               r_beq22, r_beq32])
          all_goals
            first
            | rfl
            | exact radix_getAux_insertAux_ne_loc fuel _ (i / 4) (j / 4) x hiq hjq (by omega)

theorem radixGet_empty {α : Type} (idx : Nat) :
    (RadixTree.empty : RadixTree α).get? idx = none := rfl

theorem radixGet_insert_same {α : Type} (t : RadixTree α) {idx : Nat} (x : α)
    (h : idx < u32Bound) : (t.insert idx x).get? idx = some x :=
  radix_getAux_insertAux_same_loc 16 t idx x (by simpa [u32Bound] using h)

theorem radixGet_insert_ne {α : Type} (t : RadixTree α) {i j : Nat} (x : α)
    (hi : i < u32Bound) (hj : j < u32Bound) (hne : i ≠ j) :
    (t.insert i x).get? j = t.get? j :=
  radix_getAux_insertAux_ne_loc 16 t i j x
    (by simpa [u32Bound] using hi) (by simpa [u32Bound] using hj) hne

/-! ## 2. Primary-Input Variable Allocation (`blastVars`) & Lockstep Valuation -/

/-- Allocated `BVP1` variable slot `{bvIdx, width, base}` with 1-based AIG atoms
`[base .. base + width)`. -/
structure VarAlloc where
  bvIdx : Nat
  width : Nat
  base : Nat

/-- Parse `n` `{bvIdx, width}` pairs in lockstep with `BVProg.parseVars`, assigning contiguous
1-based AIG atom ranges `[1 .. nPi]`. -/
def blastVars :
    Nat → Nat → Nat → BinTree VarAlloc → List VarAlloc → List Nat →
    Option (BinTree VarAlloc × List VarAlloc × Nat × List Nat)
  | 0, _, curAtom, tree, acc, ws =>
    match Nat.blt curAtom aigerMaxM with
    | true => some (tree, acc.reverse, curAtom - 1, ws)
    | false => none
  | n + 1, idx, curAtom, tree, acc, bvIdx :: width :: rest =>
    match isU32 bvIdx && isU32 width && isU32 idx with
    | true =>
      let va : VarAlloc := ⟨bvIdx, width, curAtom⟩
      blastVars n (idx + 1) (curAtom + width) (tree.insert idx va) (va :: acc) rest
    | false => none
  | _ + 1, _, _, _, _, _ => none

/-- Induced 1-based AIG atom valuation `ρ` for a `BVExpr.Assignment` across `varsList`. -/
def evalVarAlloc (assign : BVExpr.Assignment) : List VarAlloc → Nat → Bool
  | [], _ => false
  | va :: rest, n =>
    if va.base ≤ n ∧ n < va.base + va.width then
      ((BVExpr.var (w := va.width) va.bvIdx).eval assign).getLsbD (n - va.base)
    else
      evalVarAlloc assign rest n

private def VarListOrdered : Nat → List VarAlloc → Nat → Prop
  | lo, [], hi => lo = hi
  | lo, va :: rest, hi =>
    lo ≤ va.base ∧ VarListOrdered (va.base + va.width) rest hi

private theorem varListOrdered_bounds {lo hi : Nat} {vs : List VarAlloc}
    (hord : VarListOrdered lo vs hi) :
    lo ≤ hi ∧ ∀ va ∈ vs, lo ≤ va.base ∧ va.base + va.width ≤ hi := by
  induction vs generalizing lo with
  | nil =>
    unfold VarListOrdered at hord
    subst hord
    exact ⟨Nat.le_refl _, fun _ hm => by cases hm⟩
  | cons va rest ih =>
    unfold VarListOrdered at hord
    obtain ⟨hle_rest, hall_rest⟩ := ih hord.2
    refine ⟨by omega, fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with rfl | hmem
    · exact ⟨hord.1, hle_rest⟩
    · obtain ⟨h1, h2⟩ := hall_rest x hmem
      exact ⟨by omega, h2⟩

private theorem varListOrdered_append {lo mid hi : Nat} {xs ys : List VarAlloc}
    (h1 : VarListOrdered lo xs mid) (h2 : VarListOrdered mid ys hi) :
    VarListOrdered lo (xs ++ ys) hi := by
  induction xs generalizing lo with
  | nil =>
    unfold VarListOrdered at h1
    subst h1; exact h2
  | cons x rest ih =>
    unfold VarListOrdered at h1 ⊢
    exact ⟨h1.1, ih h1.2⟩

private theorem evalVarAlloc_mem {lo hi : Nat} {vs : List VarAlloc}
    (hord : VarListOrdered lo vs hi) (assign : BVExpr.Assignment)
    {va : VarAlloc} (hmem : va ∈ vs) {j : Nat} (hj : j < va.width) :
    evalVarAlloc assign vs (va.base + j) =
      ((BVExpr.var (w := va.width) va.bvIdx).eval assign).getLsbD j := by
  induction vs generalizing lo with
  | nil => cases hmem
  | cons hd tl ih =>
    unfold VarListOrdered at hord
    obtain ⟨_, hall_tl⟩ := varListOrdered_bounds hord.2
    unfold evalVarAlloc
    rcases List.mem_cons.mp hmem with rfl | htl
    · have hcond : va.base ≤ va.base + j ∧ va.base + j < va.base + va.width := by omega
      rw [ite_eq_left hcond, Nat.add_sub_cancel_left]
    · obtain ⟨hb1, _⟩ := hall_tl va htl
      have hnot : ¬ (hd.base ≤ va.base + j ∧ va.base + j < hd.base + hd.width) := by omega
      rw [ite_eq_right hnot]
      exact ih hord.2 htl

private theorem blastVars_lockstep :
    ∀ (n idx curAtom : Nat) (vt vt' : BinTree BVProg.VarEntry)
      (bt bt' : BinTree VarAlloc) (acc vs : List VarAlloc) (nPi : Nat)
      (ws rest1 rest2 : List Nat),
      1 ≤ curAtom →
      VarListOrdered 1 acc.reverse curAtom →
      (∀ s < idx, ∀ ve, vt.get? s = some ve →
        ∃ va ∈ acc.reverse, bt.get? s = some va ∧ va.bvIdx = ve.bvIdx ∧ va.width = ve.width) →
      BVProg.parseVars n idx vt ws = some (vt', rest1) →
      blastVars n idx curAtom bt acc ws = some (bt', vs, nPi, rest2) →
      rest2 = rest1 ∧
      nPi + 1 < aigerMaxM ∧
      VarListOrdered 1 vs (nPi + 1) ∧
      (∀ s < idx + n, ∀ ve, vt'.get? s = some ve →
        ∃ va ∈ vs, bt'.get? s = some va ∧ va.bvIdx = ve.bvIdx ∧ va.width = ve.width)
  | 0, idx, curAtom, vt, vt', bt, bt', acc, vs, nPi, ws, rest1, rest2,
      hcur, hord, hrel, hp, hb => by
    simp only [BVProg.parseVars, Option.some.injEq, Prod.mk.injEq] at hp
    rcases hp with ⟨rfl, rfl⟩
    unfold blastVars at hb
    rcases hlt : Nat.blt curAtom aigerMaxM with _ | _
    · simp [hlt] at hb
    simp only [hlt, Option.some.injEq, Prod.mk.injEq] at hb
    rcases hb with ⟨rfl, rfl, rfl, rfl⟩
    have hlt' : curAtom < aigerMaxM := Nat.blt_eq.mp hlt
    have hplus : curAtom - 1 + 1 = curAtom := by omega
    rw [hplus]
    exact ⟨rfl, hlt', hord, fun s hs ve hve => hrel s (by omega) ve hve⟩
  | n + 1, idx, curAtom, vt, vt', bt, bt', acc, vs, nPi, ws, rest1, rest2,
      hcur, hord, hrel, hp, hb => by
    rcases ws with _ | ⟨bvIdx, _ | ⟨width, rest⟩⟩
    · simp [BVProg.parseVars] at hp
    · simp [BVProg.parseVars] at hp
    · unfold BVProg.parseVars at hp
      unfold blastVars at hb
      rcases hok : (isU32 bvIdx && isU32 width && isU32 idx) with _ | _
      · simp [hok] at hb
      simp only [hok] at hb
      simp only [Bool.and_eq_true] at hok
      have hok12 : (isU32 bvIdx && isU32 width) = true := by simp [hok.1.1, hok.1.2]
      simp only [hok12] at hp
      have hidx32 : idx < u32Bound := Nat.blt_eq.mp hok.2
      let va : VarAlloc := ⟨bvIdx, width, curAtom⟩
      have hord' : VarListOrdered 1 (va :: acc).reverse (curAtom + width) := by
        rw [List.reverse_cons]
        exact varListOrdered_append hord ⟨Nat.le_refl _, rfl⟩
      have hstep :
          rest2 = rest1 ∧ nPi + 1 < aigerMaxM ∧ VarListOrdered 1 vs (nPi + 1) ∧
          (∀ s < (idx + 1) + n, ∀ ve, vt'.get? s = some ve →
            ∃ va ∈ vs, bt'.get? s = some va ∧ va.bvIdx = ve.bvIdx ∧ va.width = ve.width) := by
        refine blastVars_lockstep n (idx + 1) (curAtom + width)
          (vt.insert idx ⟨bvIdx, width⟩) vt' (bt.insert idx va) bt' (va :: acc) vs nPi
          rest rest1 rest2 (by omega) hord' ?_ hp hb
        intro s hs ve hve
        have hs32 : s < u32Bound := by omega
        by_cases hsi : s = idx
        · subst hsi
          rw [radixGet_insert_same vt _ hidx32, Option.some.injEq] at hve
          subst hve
          refine ⟨va, by simp, radixGet_insert_same bt va hidx32, rfl, rfl⟩
        · rw [radixGet_insert_ne vt _ hidx32 hs32 (Ne.symm hsi)] at hve
          obtain ⟨va0, hmem0, hget0, hb0, hw0⟩ := hrel s (by omega) ve hve
          refine ⟨va0, ?_, ?_, hb0, hw0⟩
          · rw [List.reverse_cons]; exact List.mem_append_left _ hmem0
          · rw [radixGet_insert_ne bt _ hidx32 hs32 (Ne.symm hsi)]; exact hget0
      exact ⟨hstep.1, hstep.2.1, hstep.2.2.1, fun s hs => hstep.2.2.2 s (by omega)⟩

/-- Literal vector emitted for an allocated variable `va : VarAlloc`. -/
def blastVarVec (va : VarAlloc) : Array UInt32 :=
  Array.ofFn fun j : Fin va.width => UInt32.ofNat (2 * (va.base + j.val))

private theorem blastVarVec_ok {g : Aig} {lo hi : Nat} {vs : List VarAlloc}
    (hg : BlastAigWf g) (hord : VarListOrdered lo vs hi) (hlo : 1 ≤ lo) (hhi : hi ≤ g.A + 1)
    {va : VarAlloc} (hmem : va ∈ vs) :
    VecWf g va.width (blastVarVec va) ∧
    ∀ assign : BVExpr.Assignment,
      VecEval g (evalVarAlloc assign vs) (blastVarVec va)
        ((BVExpr.var (w := va.width) va.bvIdx).eval assign) := by
  obtain ⟨_, hall⟩ := varListOrdered_bounds hord
  obtain ⟨hb_lo, hb_hi⟩ := hall va hmem
  have hlen32 : 2 * (g.A + 1 + g.nodes.size) < 2 ^ 32 := by
    have := hg.len_le; unfold aigerMaxM at this; omega
  refine ⟨⟨by simp [blastVarVec], fun j hj => ?_⟩, fun assign j hj => ?_⟩
  · unfold blastVarVec LitWf
    have hsz : j < (Array.ofFn fun k : Fin va.width => UInt32.ofNat (2 * (va.base + k.val))).size :=
      by simp [hj]
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hsz]
    simp only [Array.getElem_ofFn, Option.getD_some]
    have h2 : 2 * (va.base + j) < 2 ^ 32 := by omega
    rw [UInt32.toNat_shiftRight, UInt32.toNat_ofNat', Nat.mod_eq_of_lt h2,
      show (1 : UInt32).toNat = 1 from rfl, show 1 % 32 = 1 from rfl,
      Nat.shiftRight_eq_div_pow, Nat.pow_one]
    omega
  · unfold blastVarVec
    have hsz : j < (Array.ofFn fun k : Fin va.width => UInt32.ofNat (2 * (va.base + k.val))).size :=
      by simp [hj]
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hsz]
    simp only [Array.getElem_ofFn, Option.getD_some]
    have h2 : 2 * (va.base + j) < 2 ^ 32 := by omega
    rw [evalNode_ofNat2_eq h2, Aig.evalNode_atom g _ (by omega) (by omega),
      evalVarAlloc_mem hord assign hmem hj]

/-! ## 3. Lockstep 32-Opcode `BVP1` Node Bitblaster (`blastDecodeNode`, `blastNodes`) -/

/-- Bitblasted DAG node in `blastNodes` (preserving operand vectors on `.boolEq`/`.boolNeq`
for multi-output miter extraction). -/
inductive BlastNode where
  | bv (w : Nat) (lits : Array UInt32)
  | bool (lit : UInt32)
  | boolEq (w : Nat) (lit : UInt32) (lhs rhs : Array UInt32)
  | boolNeq (w : Nat) (lit : UInt32) (lhs rhs : Array UInt32)

/-- Extract the 1-bit Boolean literal from any Boolean `BlastNode`. -/
def BlastNode.boolLit? : BlastNode → Option UInt32
  | .bool l | .boolEq _ l _ _ | .boolNeq _ l _ _ => some l
  | .bv _ _ => none

/-- Structural well-formedness of a `BlastNode` in `g`. -/
def BlastNodeWf (g : Aig) : BlastNode → Prop
  | .bv w lits => VecWf g w lits
  | .bool lit => LitWf g lit
  | .boolEq w lit lhs rhs => LitWf g lit ∧ VecWf g w lhs ∧ VecWf g w rhs
  | .boolNeq w lit lhs rhs => LitWf g lit ∧ VecWf g w lhs ∧ VecWf g w rhs

theorem BlastNodeWf.extend {g g' : Aig} {bn : BlastNode} (hext : g ≤ g')
    (hw : BlastNodeWf g bn) : BlastNodeWf g' bn := by
  cases bn with
  | bv _ _ => exact VecWf.extend hext hw
  | bool _ => exact LitWf.extend hext hw
  | boolEq _ _ _ _ =>
    exact ⟨LitWf.extend hext hw.1, VecWf.extend hext hw.2.1, VecWf.extend hext hw.2.2⟩
  | boolNeq _ _ _ _ =>
    exact ⟨LitWf.extend hext hw.1, VecWf.extend hext hw.2.1, VecWf.extend hext hw.2.2⟩

/-- Semantic correspondence between `BVProg.ProgNode` and `BlastNode` for `(assign, ρ)`. -/
def BlastNodeSem (g : Aig) (assign : BVExpr.Assignment) (ρ : Nat → Bool) :
    BVProg.ProgNode → BlastNode → Prop
  | .bv w expr, .bv bw lits => bw = w ∧ VecEval g ρ lits (expr.eval assign)
  | .bool expr, .bool lit => g.evalLit ρ lit = expr.eval assign
  | .bool expr, .boolEq w lit lhs rhs =>
    g.evalLit ρ lit = expr.eval assign ∧
    ((∀ j < w, g.evalLit ρ (lhs.getD j 0) = g.evalLit ρ (rhs.getD j 0)) →
      expr.eval assign = true)
  | .bool expr, .boolNeq w lit lhs rhs =>
    g.evalLit ρ lit = expr.eval assign ∧
    ((∀ j < w, g.evalLit ρ (lhs.getD j 0) = g.evalLit ρ (rhs.getD j 0)) →
      expr.eval assign = false)
  | _, _ => False

theorem BlastNodeSem.extend {g g' : Aig} {assign : BVExpr.Assignment} {ρ : Nat → Bool}
    {pn : BVProg.ProgNode} {bn : BlastNode}
    (hext : g ≤ g') (hwf : BlastNodeWf g bn) (hsem : BlastNodeSem g assign ρ pn bn) :
    BlastNodeSem g' assign ρ pn bn := by
  cases pn <;> cases bn <;> try exact False.elim hsem
  · rcases hsem with ⟨rfl, hev⟩
    exact ⟨rfl, hev.extend hext hwf⟩
  · dsimp only [BlastNodeSem] at hsem ⊢
    rw [Aig.evalLit_extend_node hext hwf]; exact hsem
  · dsimp only [BlastNodeSem] at hsem ⊢
    refine ⟨by rw [Aig.evalLit_extend_node hext hwf.1]; exact hsem.1, fun hall => hsem.2 ?_⟩
    intro j hj
    have hlj := Aig.evalLit_extend_node (ρ := ρ) hext (hwf.2.1.bd j hj)
    have hrj := Aig.evalLit_extend_node (ρ := ρ) hext (hwf.2.2.bd j hj)
    rw [← hlj, ← hrj]
    exact hall j hj
  · dsimp only [BlastNodeSem] at hsem ⊢
    refine ⟨by rw [Aig.evalLit_extend_node hext hwf.1]; exact hsem.1, fun hall => hsem.2 ?_⟩
    intro j hj
    have hlj := Aig.evalLit_extend_node (ρ := ρ) hext (hwf.2.1.bd j hj)
    have hrj := Aig.evalLit_extend_node (ρ := ρ) hext (hwf.2.2.bd j hj)
    rw [← hlj, ← hrj]
    exact hall j hj

private theorem BlastNodeSem.asBool {g : Aig} {assign : BVExpr.Assignment} {ρ : Nat → Bool}
    {expr : BVLogicalExpr} {bn : BlastNode}
    (hwf : BlastNodeWf g bn) (hsem : BlastNodeSem g assign ρ (.bool expr) bn) :
    ∃ lit, bn.boolLit? = some lit ∧ LitWf g lit ∧ g.evalLit ρ lit = expr.eval assign := by
  cases bn with
  | bv _ _ => exact False.elim hsem
  | bool lit => exact ⟨lit, rfl, hwf, hsem⟩
  | boolEq _ lit _ _ => exact ⟨lit, rfl, hwf.1, hsem.1⟩
  | boolNeq _ lit _ _ => exact ⟨lit, rfl, hwf.1, hsem.1⟩

/-- Helper for binary `BVExpr` AIG operators (`and`, `or`, `xor`, `add`, `mul`, `udiv`, `umod`). -/
def blastBvBin (g : Aig) (bnodes : BinTree BlastNode) (w a b : Nat) (bop : BVBinOp) :
    Option (Aig × BlastNode) :=
  match bnodes.get? a, bnodes.get? b with
  | some (.bv lw lhs), some (.bv rw rhs) =>
    match Nat.beq lw w && Nat.beq rw w with
    | true =>
      match bop with
      | .and => (blastAndVec g w lhs rhs).map fun (g1, o) => (g1, .bv w o)
      | .or => (blastOrVec g w lhs rhs).map fun (g1, o) => (g1, .bv w o)
      | .xor => (blastXorVec g w lhs rhs).map fun (g1, o) => (g1, .bv w o)
      | .add => (blastAddVec g w lhs rhs).map fun (g1, o) => (g1, .bv w o)
      | .mul => (blastMulVec g w lhs rhs).map fun (g1, o) => (g1, .bv w o)
      | .udiv => (blastDivModVec g w lhs rhs).map fun (g1, q, _) => (g1, .bv w q)
      | .umod => (blastDivModVec g w lhs rhs).map fun (g1, _, r) => (g1, .bv w r)
    | false => none
  | _, _ => none

/-- Helper for unary `BVExpr` AIG operators (`not`, `rotl`, `rotr`, `ashrc`, `reverse`,
`clz`, `cpop`). -/
def blastBvUn (g : Aig) (bnodes : BinTree BlastNode) (w a : Nat) (uop : BVUnOp) :
    Option (Aig × BlastNode) :=
  match bnodes.get? a with
  | some (.bv ew src) =>
    match Nat.beq ew w with
    | true =>
      match uop with
      | .not => some (g, .bv w (blastNotVec w src))
      | .rotateLeft n => some (g, .bv w (blastRotLVec w n src))
      | .rotateRight n => some (g, .bv w (blastRotRVec w n src))
      | .arithShiftRightConst n => some (g, .bv w (blastAshrCVec w n src))
      | .reverse => some (g, .bv w (blastReverseVec w src))
      | .clz => (blastClzVec g w src).map fun (g1, o) => (g1, .bv w o)
      | .cpop => (blastCpopVec g w src).map fun (g1, o) => (g1, .bv w o)
    | false => none
  | _ => none

/-- Helper for binary `Gate` AIG nodes (`and`, `xor`, `beq`, `or`). -/
def blastGateNode (g : Aig) (bnodes : BinTree BlastNode) (w a b : Nat) (gt : Gate) :
    Option (Aig × BlastNode) :=
  match Nat.beq w 1 with
  | true =>
    match (bnodes.get? a).bind BlastNode.boolLit?, (bnodes.get? b).bind BlastNode.boolLit? with
    | some la, some lb =>
      let res := match gt with
        | .and => mkAndChecked g la lb
        | .xor => mkXorChecked g la lb
        | .beq => mkBeqChecked g la lb
        | .or => mkOrChecked g la lb
      res.map fun (g1, o) => (g1, .bool o)
    | _, _ => none
  | false => none

/-- Bitblast a single `{op, w, a, b, c}` `BVP1` node entry in exact 5-level dispatch lockstep
with `BVProg.decodeNode`. -/
def blastDecodeNode (g : Aig) (bvars : BinTree VarAlloc) (cwords : BinTree Nat)
    (bnodes : BinTree BlastNode) (op w a b c : Nat) : Option (Aig × BlastNode) :=
  match Nat.blt op 16 with
  | true =>
    match Nat.blt op 8 with
    | true =>
      match Nat.blt op 4 with
      | true =>
        match Nat.blt op 2 with
        | true =>
          match Nat.beq op 0 with
          | true =>
            match bvars.get? a with
            | some va =>
              match Nat.beq va.width w with
              | true => some (g, .bv w (blastVarVec va))
              | false => none
            | none => none
          | false =>
            let nw := (w + 31) / 32
            match BVProg.readConstNatAux cwords a nw 0 with
            | some val => some (g, .bv w (blastConstVec w (BitVec.ofNat w val)))
            | none => none
        | false =>
          match Nat.beq op 2 with
          | true =>
            match bnodes.get? b with
            | some (.bv _ src) => some (g, .bv w (blastExtractVec a w src))
            | _ => none
          | false => blastBvBin g bnodes w a b .and
      | false =>
        match Nat.blt op 6 with
        | true =>
          match Nat.beq op 4 with
          | true => blastBvBin g bnodes w a b .or
          | false => blastBvBin g bnodes w a b .xor
        | false =>
          match Nat.beq op 6 with
          | true => blastBvBin g bnodes w a b .add
          | false => blastBvBin g bnodes w a b .mul
    | false =>
      match Nat.blt op 12 with
      | true =>
        match Nat.blt op 10 with
        | true =>
          match Nat.beq op 8 with
          | true => blastBvBin g bnodes w a b .udiv
          | false => blastBvBin g bnodes w a b .umod
        | false =>
          match Nat.beq op 10 with
          | true => blastBvUn g bnodes w a .not
          | false => blastBvUn g bnodes w a (.rotateLeft b)
      | false =>
        match Nat.blt op 14 with
        | true =>
          match Nat.beq op 12 with
          | true => blastBvUn g bnodes w a (.rotateRight b)
          | false => blastBvUn g bnodes w a (.arithShiftRightConst b)
        | false =>
          match Nat.beq op 14 with
          | true => blastBvUn g bnodes w a .reverse
          | false => blastBvUn g bnodes w a .clz
  | false =>
    match Nat.blt op 24 with
    | true =>
      match Nat.blt op 20 with
      | true =>
        match Nat.blt op 18 with
        | true =>
          match Nat.beq op 16 with
          | true => blastBvUn g bnodes w a .cpop
          | false =>
            match bnodes.get? a, bnodes.get? b with
            | some (.bv lw lhs), some (.bv rw rhs) =>
              match Nat.beq w (lw + rw) with
              | true => some (g, .bv (lw + rw) (blastAppendVec lw rw lhs rhs))
              | false => none
            | _, _ => none
        | false =>
          match Nat.beq op 18 with
          | true =>
            match bnodes.get? a with
            | some (.bv ew src) =>
              match Nat.beq w (ew * b) with
              | true => some (g, .bv (ew * b) (blastReplicateVec ew b src))
              | false => none
            | _ => none
          | false =>
            match bnodes.get? a, bnodes.get? b with
            | some (.bv lw lhs), some (.bv rw rhs) =>
              match Nat.beq lw w with
              | true =>
                (blastVarShiftVec .shl g w rw lhs rhs).map fun (g1, o) => (g1, .bv w o)
              | false => none
            | _, _ => none
      | false =>
        match Nat.blt op 22 with
        | true =>
          match Nat.beq op 20 with
          | true =>
            match bnodes.get? a, bnodes.get? b with
            | some (.bv lw lhs), some (.bv rw rhs) =>
              match Nat.beq lw w with
              | true =>
                (blastVarShiftVec .ushr g w rw lhs rhs).map fun (g1, o) => (g1, .bv w o)
              | false => none
            | _, _ => none
          | false =>
            match bnodes.get? a, bnodes.get? b with
            | some (.bv lw lhs), some (.bv rw rhs) =>
              match Nat.beq lw w with
              | true =>
                (blastVarShiftVec .ashr g w rw lhs rhs).map fun (g1, o) => (g1, .bv w o)
              | false => none
            | _, _ => none
        | false =>
          match Nat.beq op 22 with
          | true =>
            match Nat.beq w 1 with
            | true =>
              match bnodes.get? a, bnodes.get? b with
              | some (.bv lw lhs), some (.bv rw rhs) =>
                match Nat.beq rw lw with
                | true =>
                  (blastEqVec g lw lhs rhs).map fun (g1, eqLit) =>
                    (g1, .boolEq lw eqLit lhs rhs)
                | false => none
              | _, _ => none
            | false => none
          | false =>
            match Nat.beq w 1 with
            | true =>
              match bnodes.get? a, bnodes.get? b with
              | some (.bv lw lhs), some (.bv rw rhs) =>
                match Nat.beq rw lw with
                | true =>
                  (blastUltVec g lw lhs rhs).map fun (g1, ultLit) => (g1, .bool ultLit)
                | false => none
              | _, _ => none
            | false => none
    | false =>
      match Nat.blt op 28 with
      | true =>
        match Nat.blt op 26 with
        | true =>
          match Nat.beq op 24 with
          | true =>
            match Nat.beq w 1 with
            | true =>
              match bnodes.get? a with
              | some (.bv ew src) =>
                let lit := if b < ew then src.getD b 0 else 0
                some (g, .bool lit)
              | _ => none
            | false => none
          | false =>
            match Nat.beq w 1 && Nat.blt a 2 with
            | true => some (g, .bool (if Nat.beq a 1 then 1 else 0))
            | false => none
        | false =>
          match Nat.beq op 26 with
          | true =>
            match Nat.beq w 1 with
            | true =>
              match bnodes.get? a with
              | some (.boolEq ew eqLit lhs rhs) =>
                some (g, .boolNeq ew (eqLit ^^^ 1) lhs rhs)
              | some bn =>
                match bn.boolLit? with
                | some lit => some (g, .bool (lit ^^^ 1))
                | none => none
              | none => none
            | false => none
          | false => blastGateNode g bnodes w a b .and
      | false =>
        match Nat.blt op 32 with
        | true =>
          match Nat.blt op 30 with
          | true =>
            match Nat.beq op 28 with
            | true => blastGateNode g bnodes w a b .xor
            | false => blastGateNode g bnodes w a b .beq
          | false =>
            match Nat.beq op 30 with
            | true => blastGateNode g bnodes w a b .or
            | false =>
              match Nat.beq w 1 with
              | true =>
                match (bnodes.get? a).bind BlastNode.boolLit?,
                      (bnodes.get? b).bind BlastNode.boolLit?,
                      (bnodes.get? c).bind BlastNode.boolLit? with
                | some ld, some ll, some lr =>
                  (mkIteChecked g ld ll lr).map fun (g1, o) => (g1, .bool o)
                | _, _, _ => none
              | false => none
        | false => none

/-- Bitblast `n` 5-word node entries sequentially in lockstep with `BVProg.parseNodes`. -/
def blastNodes (bvars : BinTree VarAlloc) (cwords : BinTree Nat) :
    Nat → Nat → Aig → BinTree BlastNode → List Nat →
    Option (Aig × BinTree BlastNode × List Nat)
  | 0, _, g, bnodes, ws => some (g, bnodes, ws)
  | n + 1, idx, g, bnodes, op :: w :: a :: b :: c :: rest =>
    match isU32 op && isU32 w && isU32 a && isU32 b && isU32 c && isU32 idx with
    | true =>
      match blastDecodeNode g bvars cwords bnodes op w a b c with
      | some (g1, bn) => blastNodes bvars cwords n (idx + 1) g1 (bnodes.insert idx bn) rest
      | none => none
    | false => none
  | _ + 1, _, _, _, _ => none

private def dummyAssign : BVExpr.Assignment := .leaf ⟨0#1⟩

private def NodesRel (g : Aig) (vs : List VarAlloc)
    (pnodes : BinTree BVProg.ProgNode) (bnodes : BinTree BlastNode) (bound : Nat) : Prop :=
  ∀ k < bound, ∀ pn, pnodes.get? k = some pn →
    ∃ bn, bnodes.get? k = some bn ∧ BlastNodeWf g bn ∧
      ∀ assign : BVExpr.Assignment, BlastNodeSem g assign (evalVarAlloc assign vs) pn bn

private theorem NodesRel.lookup {g : Aig} {vs : List VarAlloc}
    {pnodes : BinTree BVProg.ProgNode} {bnodes : BinTree BlastNode} {bound : Nat}
    (hrel : NodesRel g vs pnodes bnodes bound)
    (hnone : ∀ k, bound ≤ k → k < u32Bound → pnodes.get? k = none)
    (k : Nat) (hk32 : k < u32Bound) {pn : BVProg.ProgNode} (hget : pnodes.get? k = some pn) :
    ∃ bn, bnodes.get? k = some bn ∧ BlastNodeWf g bn ∧
      ∀ assign : BVExpr.Assignment, BlastNodeSem g assign (evalVarAlloc assign vs) pn bn := by
  by_cases hk : k < bound
  · exact hrel k hk pn hget
  · rw [hnone k (Nat.le_of_not_lt hk) hk32] at hget; cases hget

private theorem blastBvBin_ok {g g' : Aig} {vs : List VarAlloc}
    {pnodes : BinTree BVProg.ProgNode} {bnodes : BinTree BlastNode} {bound : Nat}
    (hg : BlastAigWf g) (hrel : NodesRel g vs pnodes bnodes bound)
    (hnone : ∀ k, bound ≤ k → k < u32Bound → pnodes.get? k = none)
    {w a b : Nat} (ha32 : a < u32Bound) (hb32 : b < u32Bound)
    {bop : BVBinOp} {pn : BVProg.ProgNode} {bn : BlastNode}
    (hp : BVProg.mkBvBin pnodes w a b bop = some pn)
    (hb : blastBvBin g bnodes w a b bop = some (g', bn)) :
    g ≤ g' ∧ BlastAigWf g' ∧ BlastNodeWf g' bn ∧
    ∀ assign : BVExpr.Assignment, BlastNodeSem g' assign (evalVarAlloc assign vs) pn bn := by
  unfold BVProg.mkBvBin at hp
  unfold blastBvBin at hb
  rcases ha : pnodes.get? a with _ | pna; · rw [ha] at hp; simp at hp
  rw [ha] at hp
  rcases hb0 : pnodes.get? b with _ | pnb; · rw [hb0] at hp; cases pna <;> simp at hp
  rw [hb0] at hp
  obtain ⟨bna, hba, hwfa, hsema⟩ := hrel.lookup hnone a ha32 ha
  obtain ⟨bnb, hbb, hwfb, hsemb⟩ := hrel.lookup hnone b hb32 hb0
  rw [hba, hbb] at hb
  cases pna with
  | bool _ => simp at hp
  | bv lw el =>
    cases pnb with
    | bool _ => simp at hp
    | bv rw_ er =>
      dsimp only at hp
      by_cases hlw : lw = w
      · subst lw
        by_cases hrw : rw_ = w
        · subst rw_
          simp only [↓reduceDIte] at hp
          injection hp with hp_eq; subst hp_eq
          cases bna with
          | bv blw lhs =>
            cases bnb with
            | bv brw rhs =>
              have hblw : blw = w := (hsema dummyAssign).1
              have hbrw : brw = w := (hsemb dummyAssign).1
              subst blw brw
              dsimp only at hb
              have hbeq_t : (Nat.beq w w && Nat.beq w w) = true := by
                simp [Nat.beq_refl]
              rw [hbeq_t] at hb; dsimp only at hb
              cases bop with
              | and =>
                rcases ho : blastAndVec g w lhs rhs with _ | ⟨g1, out⟩
                · rw [ho] at hb; simp at hb
                rw [ho] at hb; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hb
                rcases hb with ⟨rfl, rfl⟩
                obtain ⟨he, hg', hw', hev⟩ := blastAndVec_ok hg hwfa hwfb ho
                exact ⟨he, hg', hw', fun assign =>
                  ⟨rfl, hev _ _ _ (hsema assign).2 (hsemb assign).2⟩⟩
              | or =>
                rcases ho : blastOrVec g w lhs rhs with _ | ⟨g1, out⟩
                · rw [ho] at hb; simp at hb
                rw [ho] at hb; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hb
                rcases hb with ⟨rfl, rfl⟩
                obtain ⟨he, hg', hw', hev⟩ := blastOrVec_ok hg hwfa hwfb ho
                exact ⟨he, hg', hw', fun assign =>
                  ⟨rfl, hev _ _ _ (hsema assign).2 (hsemb assign).2⟩⟩
              | xor =>
                rcases ho : blastXorVec g w lhs rhs with _ | ⟨g1, out⟩
                · rw [ho] at hb; simp at hb
                rw [ho] at hb; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hb
                rcases hb with ⟨rfl, rfl⟩
                obtain ⟨he, hg', hw', hev⟩ := blastXorVec_ok hg hwfa hwfb ho
                exact ⟨he, hg', hw', fun assign =>
                  ⟨rfl, hev _ _ _ (hsema assign).2 (hsemb assign).2⟩⟩
              | add =>
                rcases ho : blastAddVec g w lhs rhs with _ | ⟨g1, out⟩
                · rw [ho] at hb; simp at hb
                rw [ho] at hb; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hb
                rcases hb with ⟨rfl, rfl⟩
                obtain ⟨he, hg', hw', hev⟩ := blastAddVec_ok hg hwfa hwfb ho
                exact ⟨he, hg', hw', fun assign =>
                  ⟨rfl, hev _ _ _ (hsema assign).2 (hsemb assign).2⟩⟩
              | mul =>
                rcases ho : blastMulVec g w lhs rhs with _ | ⟨g1, out⟩
                · rw [ho] at hb; simp at hb
                rw [ho] at hb; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hb
                rcases hb with ⟨rfl, rfl⟩
                obtain ⟨he, hg', hw', hev⟩ := blastMulVec_ok hg hwfa hwfb ho
                exact ⟨he, hg', hw', fun assign =>
                  ⟨rfl, hev _ _ _ (hsema assign).2 (hsemb assign).2⟩⟩
              | udiv =>
                rcases ho : blastDivModVec g w lhs rhs with _ | ⟨g1, qOut, rOut⟩
                · rw [ho] at hb; simp at hb
                rw [ho] at hb; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hb
                rcases hb with ⟨rfl, rfl⟩
                obtain ⟨he, hg', hqw, _, hev⟩ := blastDivModVec_ok hg hwfa hwfb ho
                exact ⟨he, hg', hqw, fun assign =>
                  ⟨rfl, (hev _ _ _ (hsema assign).2 (hsemb assign).2).1⟩⟩
              | umod =>
                rcases ho : blastDivModVec g w lhs rhs with _ | ⟨g1, qOut, rOut⟩
                · rw [ho] at hb; simp at hb
                rw [ho] at hb; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hb
                rcases hb with ⟨rfl, rfl⟩
                obtain ⟨he, hg', _, hrw, hev⟩ := blastDivModVec_ok hg hwfa hwfb ho
                exact ⟨he, hg', hrw, fun assign =>
                  ⟨rfl, (hev _ _ _ (hsema assign).2 (hsemb assign).2).2⟩⟩
            | _ => exact False.elim (hsemb dummyAssign)
          | _ => exact False.elim (hsema dummyAssign)
        · simp only [↓reduceDIte, hrw] at hp; cases hp
      · simp only [hlw, ↓reduceDIte] at hp; cases hp

private theorem blastBvUn_ok {g g' : Aig} {vs : List VarAlloc}
    {pnodes : BinTree BVProg.ProgNode} {bnodes : BinTree BlastNode} {bound : Nat}
    (hg : BlastAigWf g) (hrel : NodesRel g vs pnodes bnodes bound)
    (hnone : ∀ k, bound ≤ k → k < u32Bound → pnodes.get? k = none)
    {w a : Nat} (ha32 : a < u32Bound) {uop : BVUnOp} {pn : BVProg.ProgNode} {bn : BlastNode}
    (hp : BVProg.mkBvUn pnodes w a uop = some pn)
    (hb : blastBvUn g bnodes w a uop = some (g', bn)) :
    g ≤ g' ∧ BlastAigWf g' ∧ BlastNodeWf g' bn ∧
    ∀ assign : BVExpr.Assignment, BlastNodeSem g' assign (evalVarAlloc assign vs) pn bn := by
  unfold BVProg.mkBvUn at hp
  unfold blastBvUn at hb
  rcases ha : pnodes.get? a with _ | pna; · rw [ha] at hp; simp at hp
  rw [ha] at hp
  obtain ⟨bna, hba, hwfa, hsema⟩ := hrel.lookup hnone a ha32 ha
  rw [hba] at hb
  cases pna with
  | bool _ => simp at hp
  | bv ew e =>
    dsimp only at hp
    by_cases hew : ew = w
    · subst ew
      simp only [↓reduceDIte] at hp
      injection hp with hp_eq; subst hp_eq
      cases bna with
      | bv bew src =>
        have hbew : bew = w := (hsema dummyAssign).1
        subst bew
        dsimp only at hb
        rw [Nat.beq_refl] at hb; dsimp only at hb
        cases uop with
        | not =>
          simp only [Option.some.injEq, Prod.mk.injEq] at hb; rcases hb with ⟨rfl, rfl⟩
          obtain ⟨hw', hev⟩ := blastNotVec_ok hwfa
          exact ⟨Aig.extends_rfl g, hg, hw', fun assign => ⟨rfl, hev _ _ (hsema assign).2⟩⟩
        | rotateLeft n =>
          simp only [Option.some.injEq, Prod.mk.injEq] at hb; rcases hb with ⟨rfl, rfl⟩
          obtain ⟨hw', hev⟩ := blastRotLVec_ok (n := n) hwfa
          exact ⟨Aig.extends_rfl g, hg, hw', fun assign => ⟨rfl, hev _ _ (hsema assign).2⟩⟩
        | rotateRight n =>
          simp only [Option.some.injEq, Prod.mk.injEq] at hb; rcases hb with ⟨rfl, rfl⟩
          obtain ⟨hw', hev⟩ := blastRotRVec_ok (n := n) hwfa
          exact ⟨Aig.extends_rfl g, hg, hw', fun assign => ⟨rfl, hev _ _ (hsema assign).2⟩⟩
        | arithShiftRightConst n =>
          simp only [Option.some.injEq, Prod.mk.injEq] at hb; rcases hb with ⟨rfl, rfl⟩
          obtain ⟨hw', hev⟩ := blastAshrCVec_ok (n := n) hwfa
          exact ⟨Aig.extends_rfl g, hg, hw', fun assign => ⟨rfl, hev _ _ (hsema assign).2⟩⟩
        | reverse =>
          simp only [Option.some.injEq, Prod.mk.injEq] at hb; rcases hb with ⟨rfl, rfl⟩
          obtain ⟨hw', hev⟩ := blastReverseVec_ok hwfa
          exact ⟨Aig.extends_rfl g, hg, hw', fun assign => ⟨rfl, hev _ _ (hsema assign).2⟩⟩
        | clz =>
          rcases ho : blastClzVec g w src with _ | ⟨g1, out⟩
          · rw [ho] at hb; simp at hb
          rw [ho] at hb; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hb
          rcases hb with ⟨rfl, rfl⟩
          obtain ⟨he, hg', hw', hev⟩ := blastClzVec_ok hg hwfa ho
          exact ⟨he, hg', hw', fun assign => ⟨rfl, hev _ _ (hsema assign).2⟩⟩
        | cpop =>
          rcases ho : blastCpopVec g w src with _ | ⟨g1, out⟩
          · rw [ho] at hb; simp at hb
          rw [ho] at hb; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hb
          rcases hb with ⟨rfl, rfl⟩
          obtain ⟨he, hg', hw', hev⟩ := blastCpopVec_ok hg hwfa ho
          exact ⟨he, hg', hw', fun assign => ⟨rfl, hev _ _ (hsema assign).2⟩⟩
      | _ => exact False.elim (hsema dummyAssign)
    · simp only [hew, ↓reduceDIte] at hp; cases hp

private theorem blastGateNode_ok {g g' : Aig} {vs : List VarAlloc}
    {pnodes : BinTree BVProg.ProgNode} {bnodes : BinTree BlastNode} {bound : Nat}
    (hg : BlastAigWf g) (hrel : NodesRel g vs pnodes bnodes bound)
    (hnone : ∀ k, bound ≤ k → k < u32Bound → pnodes.get? k = none)
    {w a b : Nat} (ha32 : a < u32Bound) (hb32 : b < u32Bound)
    {gt : Gate} {pn : BVProg.ProgNode} {bn : BlastNode}
    (hp : BVProg.mkGateNode pnodes w a b gt = some pn)
    (hb : blastGateNode g bnodes w a b gt = some (g', bn)) :
    g ≤ g' ∧ BlastAigWf g' ∧ BlastNodeWf g' bn ∧
    ∀ assign : BVExpr.Assignment, BlastNodeSem g' assign (evalVarAlloc assign vs) pn bn := by
  unfold BVProg.mkGateNode at hp
  unfold blastGateNode at hb
  rcases hw1 : Nat.beq w 1 with _ | _
  · rw [hw1] at hp; simp at hp
  rw [hw1] at hp hb; dsimp only at hp hb
  rcases ha : pnodes.get? a with _ | pna; · rw [ha] at hp; simp at hp
  rw [ha] at hp
  rcases hb0 : pnodes.get? b with _ | pnb; · rw [hb0] at hp; cases pna <;> simp at hp
  rw [hb0] at hp
  obtain ⟨bna, hba, hwfa, hsema⟩ := hrel.lookup hnone a ha32 ha
  obtain ⟨bnb, hbb, hwfb, hsemb⟩ := hrel.lookup hnone b hb32 hb0
  rw [hba, hbb] at hb; dsimp only [Option.bind] at hb
  cases pna with
  | bv _ _ => simp at hp
  | bool el =>
    cases pnb with
    | bv _ _ => simp at hp
    | bool er =>
      simp only [Option.some.injEq] at hp; subst hp
      obtain ⟨la, hla, hwla, _⟩ := (hsema dummyAssign).asBool hwfa
      obtain ⟨lb, hlb, hwlb, _⟩ := (hsemb dummyAssign).asBool hwfb
      rw [hla, hlb] at hb; dsimp only at hb
      cases gt with
      | and =>
        rcases ho : mkAndChecked g la lb with _ | ⟨g1, out⟩
        · rw [ho] at hb; simp at hb
        rw [ho] at hb; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hb
        rcases hb with ⟨rfl, rfl⟩
        obtain ⟨he, hg', hout, hev⟩ := mkAndChecked_ok hg hwla hwlb ho
        refine ⟨he, hg', hout, fun assign => ?_⟩
        obtain ⟨la', hla', _, heva⟩ := (hsema assign).asBool hwfa
        obtain ⟨lb', hlb', _, hevb⟩ := (hsemb assign).asBool hwfb
        rw [hla] at hla'; injection hla' with hla_eq; subst la'
        rw [hlb] at hlb'; injection hlb' with hlb_eq; subst lb'
        dsimp only [BlastNodeSem]; rw [hev _, heva, hevb]; rfl
      | xor =>
        rcases ho : mkXorChecked g la lb with _ | ⟨g1, out⟩
        · rw [ho] at hb; simp at hb
        rw [ho] at hb; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hb
        rcases hb with ⟨rfl, rfl⟩
        obtain ⟨he, hg', hout, hev⟩ := mkXorChecked_ok hg hwla hwlb ho
        refine ⟨he, hg', hout, fun assign => ?_⟩
        obtain ⟨la', hla', _, heva⟩ := (hsema assign).asBool hwfa
        obtain ⟨lb', hlb', _, hevb⟩ := (hsemb assign).asBool hwfb
        rw [hla] at hla'; injection hla' with hla_eq; subst la'
        rw [hlb] at hlb'; injection hlb' with hlb_eq; subst lb'
        dsimp only [BlastNodeSem]; rw [hev _, heva, hevb]; rfl
      | beq =>
        rcases ho : mkBeqChecked g la lb with _ | ⟨g1, out⟩
        · rw [ho] at hb; simp at hb
        rw [ho] at hb; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hb
        rcases hb with ⟨rfl, rfl⟩
        obtain ⟨he, hg', hout, hev⟩ := mkBeqChecked_ok hg hwla hwlb ho
        refine ⟨he, hg', hout, fun assign => ?_⟩
        obtain ⟨la', hla', _, heva⟩ := (hsema assign).asBool hwfa
        obtain ⟨lb', hlb', _, hevb⟩ := (hsemb assign).asBool hwfb
        rw [hla] at hla'; injection hla' with hla_eq; subst la'
        rw [hlb] at hlb'; injection hlb' with hlb_eq; subst lb'
        dsimp only [BlastNodeSem]; rw [hev _, heva, hevb]; rfl
      | or =>
        rcases ho : mkOrChecked g la lb with _ | ⟨g1, out⟩
        · rw [ho] at hb; simp at hb
        rw [ho] at hb; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hb
        rcases hb with ⟨rfl, rfl⟩
        obtain ⟨he, hg', hout, hev⟩ := mkOrChecked_ok hg hwla hwlb ho
        refine ⟨he, hg', hout, fun assign => ?_⟩
        obtain ⟨la', hla', _, heva⟩ := (hsema assign).asBool hwfa
        obtain ⟨lb', hlb', _, hevb⟩ := (hsemb assign).asBool hwfb
        rw [hla] at hla'; injection hla' with hla_eq; subst la'
        rw [hlb] at hlb'; injection hlb' with hlb_eq; subst lb'
        dsimp only [BlastNodeSem]; rw [hev _, heva, hevb]; rfl

private theorem blastVarShift_node_ok (kind : ShiftKind) {g g' : Aig} {vs : List VarAlloc}
    {pnodes : BinTree BVProg.ProgNode} {bnodes : BinTree BlastNode} {bound : Nat}
    (hg : BlastAigWf g) (hrel : NodesRel g vs pnodes bnodes bound)
    (hnone : ∀ k, bound ≤ k → k < u32Bound → pnodes.get? k = none)
    {w a b lw rw_ : Nat} {el : BVExpr lw} {er : BVExpr rw_}
    (ha32 : a < u32Bound) (hb32 : b < u32Bound) {bn : BlastNode}
    {mkShift : ∀ {lw rw : Nat}, BVExpr lw → BVExpr rw → lw = w → BVExpr w}
    (hmk_ev : ∀ {rw : Nat} (el' : BVExpr w) (er' : BVExpr rw) (assign : BVExpr.Assignment),
      (mkShift el' er' rfl).eval assign = match kind with
        | .shl => (el'.eval assign) <<< (er'.eval assign)
        | .ushr => (el'.eval assign) >>> (er'.eval assign)
        | .ashr => BitVec.sshiftRight' (el'.eval assign) (er'.eval assign))
    {pn : BVProg.ProgNode}
    (ha : pnodes.get? a = some (.bv lw el))
    (hb0 : pnodes.get? b = some (.bv rw_ er))
    (hp : (if h : lw = w then some (BVProg.ProgNode.bv w (mkShift el er h)) else none) = some pn)
    (hb : (match bnodes.get? a, bnodes.get? b with
      | some (.bv lw lhs), some (.bv rw rhs) =>
        match Nat.beq lw w with
        | true => (blastVarShiftVec kind g w rw lhs rhs).map fun (g1, o) => (g1, BlastNode.bv w o)
        | false => none
      | _, _ => none) = some (g', bn)) :
    g ≤ g' ∧ BlastAigWf g' ∧ BlastNodeWf g' bn ∧
    ∀ assign : BVExpr.Assignment, BlastNodeSem g' assign (evalVarAlloc assign vs) pn bn := by
  obtain ⟨bna, hba, hwfa, hsema⟩ := hrel.lookup hnone a ha32 ha
  obtain ⟨bnb, hbb, hwfb, hsemb⟩ := hrel.lookup hnone b hb32 hb0
  rw [hba, hbb] at hb
  by_cases hlw : lw = w
  · subst lw
    simp only [↓reduceDIte] at hp; injection hp with hp_eq; subst hp_eq
    cases bna with
    | bv blw lhs =>
      cases bnb with
      | bv brw rhs =>
        have hblw : blw = w := (hsema dummyAssign).1
        have hbrw : brw = rw_ := (hsemb dummyAssign).1
        subst blw brw
        dsimp only at hb
        rw [Nat.beq_refl] at hb; dsimp only at hb
        rcases ho : blastVarShiftVec kind g w rw_ lhs rhs with _ | ⟨g1, out⟩
        · rw [ho] at hb; simp at hb
        rw [ho] at hb; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hb
        rcases hb with ⟨rfl, rfl⟩
        obtain ⟨he, hg', hw', hev⟩ := blastVarShiftVec_ok kind hg hwfa hwfb ho
        refine ⟨he, hg', hw', fun assign => ⟨rfl, ?_⟩⟩
        rw [hmk_ev el er assign]
        exact hev _ _ _ (hsema assign).2 (hsemb assign).2
      | _ => exact False.elim (hsemb dummyAssign)
    | _ => exact False.elim (hsema dummyAssign)
  · simp only [hlw, ↓reduceDIte] at hp; cases hp

private theorem blastDecodeNode_ok {g g' : Aig} {nVars nPi : Nat}
    {vt : BinTree BVProg.VarEntry} {bt : BinTree VarAlloc} {vs : List VarAlloc}
    {cwords : BinTree Nat}
    {pnodes : BinTree BVProg.ProgNode} {bnodes : BinTree BlastNode} {bound : Nat}
    (hg : BlastAigWf g)
    (hA : g.A = nPi)
    (hord : VarListOrdered 1 vs (nPi + 1))
    (hvars : ∀ s < nVars, ∀ ve, vt.get? s = some ve →
      ∃ va ∈ vs, bt.get? s = some va ∧ va.bvIdx = ve.bvIdx ∧ va.width = ve.width)
    (hvnone : ∀ s, nVars ≤ s → s < u32Bound → vt.get? s = none)
    (hrel : NodesRel g vs pnodes bnodes bound)
    (hnone : ∀ k, bound ≤ k → k < u32Bound → pnodes.get? k = none)
    {op w a b c : Nat} (ha32 : a < u32Bound) (hb32 : b < u32Bound) (hc32 : c < u32Bound)
    {pn : BVProg.ProgNode} {bn : BlastNode}
    (hp : BVProg.decodeNode vt cwords pnodes op w a b c = some pn)
    (hb : blastDecodeNode g bt cwords bnodes op w a b c = some (g', bn)) :
    g ≤ g' ∧ BlastAigWf g' ∧ BlastNodeWf g' bn ∧
    ∀ assign : BVExpr.Assignment, BlastNodeSem g' assign (evalVarAlloc assign vs) pn bn := by
  unfold BVProg.decodeNode at hp
  unfold blastDecodeNode at hb
  cases h16 : Nat.blt op 16 <;> rw [h16] at hp hb <;> dsimp only at hp hb
  · -- op ≥ 16
    cases h24 : Nat.blt op 24 <;> rw [h24] at hp hb <;> dsimp only at hp hb
    · -- op ≥ 24
      cases h28 : Nat.blt op 28 <;> rw [h28] at hp hb <;> dsimp only at hp hb
      · -- 28 ≤ op < 32
        cases h32 : Nat.blt op 32 <;> rw [h32] at hp hb <;> dsimp only at hp hb
        · simp at hp
        · cases h30 : Nat.blt op 30 <;> rw [h30] at hp hb <;> dsimp only at hp hb
          · cases h30e : Nat.beq op 30 <;> rw [h30e] at hp hb <;> dsimp only at hp hb
            · -- op = 31 (ite)
              rcases hw1 : Nat.beq w 1 with _ | _; · rw [hw1] at hp; simp at hp
              rw [hw1] at hp hb; dsimp only at hp hb
              rcases ha : pnodes.get? a with _ | pna; · rw [ha] at hp; simp at hp
              rw [ha] at hp
              rcases hb0 : pnodes.get? b with _ | pnb
              · rw [hb0] at hp; cases pna <;> simp at hp
              rw [hb0] at hp
              rcases hc0 : pnodes.get? c with _ | pnc
              · rw [hc0] at hp; cases pna <;> cases pnb <;> simp at hp
              rw [hc0] at hp
              obtain ⟨bna, hba, hwfa, hsema⟩ := hrel.lookup hnone a ha32 ha
              obtain ⟨bnb, hbb, hwfb, hsemb⟩ := hrel.lookup hnone b hb32 hb0
              obtain ⟨bnc, hbc, hwfc, hsemc⟩ := hrel.lookup hnone c hc32 hc0
              rw [hba, hbb, hbc] at hb; dsimp only [Option.bind] at hb
              cases pna with
              | bv _ _ => simp at hp
              | bool ed =>
                cases pnb with
                | bv _ _ => simp at hp
                | bool el =>
                  cases pnc with
                  | bv _ _ => simp at hp
                  | bool er =>
                    simp only [Option.some.injEq] at hp; subst hp
                    obtain ⟨ld, hld, hwld, _⟩ := (hsema dummyAssign).asBool hwfa
                    obtain ⟨ll, hll, hwll, _⟩ := (hsemb dummyAssign).asBool hwfb
                    obtain ⟨lr, hlr, hwlr, _⟩ := (hsemc dummyAssign).asBool hwfc
                    rw [hld, hll, hlr] at hb; dsimp only at hb
                    rcases ho : mkIteChecked g ld ll lr with _ | ⟨g1, out⟩
                    · rw [ho] at hb; simp at hb
                    rw [ho] at hb
                    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hb
                    rcases hb with ⟨rfl, rfl⟩
                    obtain ⟨he, hg', hout, hev⟩ := mkIteChecked_ok hg hwld hwll hwlr ho
                    refine ⟨he, hg', hout, fun assign => ?_⟩
                    obtain ⟨ld', hld', _, hevd⟩ := (hsema assign).asBool hwfa
                    obtain ⟨ll', hll', _, hevl⟩ := (hsemb assign).asBool hwfb
                    obtain ⟨lr', hlr', _, hevr⟩ := (hsemc assign).asBool hwfc
                    rw [hld] at hld'; injection hld' with hld_eq; subst ld'
                    rw [hll] at hll'; injection hll' with hll_eq; subst ll'
                    rw [hlr] at hlr'; injection hlr' with hlr_eq; subst lr'
                    dsimp only [BlastNodeSem]; rw [hev _, hevd, hevl, hevr]
                    simp only [BVLogicalExpr.eval]
                    cases ed.eval assign <;> cases el.eval assign <;>
                      cases er.eval assign <;> rfl
            · exact blastGateNode_ok hg hrel hnone ha32 hb32 hp hb
          · cases h28e : Nat.beq op 28 <;> rw [h28e] at hp hb <;> dsimp only at hp hb
            · exact blastGateNode_ok hg hrel hnone ha32 hb32 hp hb
            · exact blastGateNode_ok hg hrel hnone ha32 hb32 hp hb
      · -- 24 ≤ op < 28
        cases h26 : Nat.blt op 26 <;> rw [h26] at hp hb <;> dsimp only at hp hb
        · cases h26e : Nat.beq op 26 <;> rw [h26e] at hp hb <;> dsimp only at hp hb
          · exact blastGateNode_ok hg hrel hnone ha32 hb32 hp hb
          · -- op = 26 (bnot)
            rcases hw1 : Nat.beq w 1 with _ | _; · rw [hw1] at hp; simp at hp
            rw [hw1] at hp hb; dsimp only at hp hb
            rcases ha : pnodes.get? a with _ | pna; · rw [ha] at hp; simp at hp
            rw [ha] at hp
            obtain ⟨bna, hba, hwfa, hsema⟩ := hrel.lookup hnone a ha32 ha
            rw [hba] at hb
            cases pna with
            | bv _ _ => simp at hp
            | bool x =>
              simp only [Option.some.injEq] at hp; subst hp
              cases bna with
              | bv _ _ => exact False.elim (hsema dummyAssign)
              | bool lit =>
                simp only [BlastNode.boolLit?, Option.some.injEq, Prod.mk.injEq] at hb
                rcases hb with ⟨rfl, rfl⟩
                refine ⟨Aig.extends_rfl g, hg, hwfa.xor1, fun assign => ?_⟩
                dsimp only [BlastNodeSem]
                rw [Aig.evalLit_xor_one, hsema assign]; rfl
              | boolEq ew eqLit lhs rhs =>
                simp only [Option.some.injEq, Prod.mk.injEq] at hb
                rcases hb with ⟨rfl, rfl⟩
                refine ⟨Aig.extends_rfl g, hg, ⟨hwfa.1.xor1, hwfa.2.1, hwfa.2.2⟩,
                  fun assign => ⟨?_, fun hall => ?_⟩⟩
                · rw [Aig.evalLit_xor_one, (hsema assign).1]; rfl
                · have htr := (hsema assign).2 hall
                  simp [BVLogicalExpr.eval, htr]
              | boolNeq ew eqLit lhs rhs =>
                simp only [BlastNode.boolLit?, Option.some.injEq, Prod.mk.injEq] at hb
                rcases hb with ⟨rfl, rfl⟩
                refine ⟨Aig.extends_rfl g, hg, hwfa.1.xor1, fun assign => ?_⟩
                dsimp only [BlastNodeSem]
                rw [Aig.evalLit_xor_one, (hsema assign).1]; rfl
        · cases h24e : Nat.beq op 24 <;> rw [h24e] at hp hb <;> dsimp only at hp hb
          · -- op = 25 (bconst)
            rcases hok : (Nat.beq w 1 && Nat.blt a 2) with _ | _
            · rw [hok] at hp; simp at hp
            rw [hok] at hp hb
            simp only [Option.some.injEq, Prod.mk.injEq] at hp hb
            subst hp; rcases hb with ⟨rfl, rfl⟩
            refine ⟨Aig.extends_rfl g, hg, ?_, fun _ => ?_⟩
            · cases Nat.beq a 1 <;> simp [BlastNodeWf, LitWf.zero, LitWf.one]
            · cases Nat.beq a 1 <;> simp [BlastNodeSem]
          · -- op = 24 (getLsbD)
            rcases hw1 : Nat.beq w 1 with _ | _; · rw [hw1] at hp; simp at hp
            rw [hw1] at hp hb; dsimp only at hp hb
            rcases ha : pnodes.get? a with _ | pna; · rw [ha] at hp; simp at hp
            rw [ha] at hp
            obtain ⟨bna, hba, hwfa, hsema⟩ := hrel.lookup hnone a ha32 ha
            rw [hba] at hb
            cases pna with
            | bool _ => simp at hp
            | bv ew e =>
              simp only [Option.some.injEq] at hp; subst hp
              cases bna with
              | bv bew src =>
                have hbew : bew = ew := (hsema dummyAssign).1
                subst bew
                simp only [Option.some.injEq, Prod.mk.injEq] at hb
                rcases hb with ⟨rfl, rfl⟩
                refine ⟨Aig.extends_rfl g, hg, ?_, fun assign => ?_⟩
                · dsimp only [BlastNodeWf]
                  split
                  · exact hwfa.bd b (by assumption)
                  · exact LitWf.zero g
                · dsimp only [BlastNodeSem, BVLogicalExpr.eval, BVPred.eval]
                  split
                  · next hlt => exact (hsema assign).2 b hlt
                  · next hge =>
                    rw [BitVec.getLsbD_of_ge _ _ (by omega)]
                    exact Aig.evalLit_zero g _
              | _ => exact False.elim (hsema dummyAssign)
    · -- 16 ≤ op < 24
      cases h20 : Nat.blt op 20 <;> rw [h20] at hp hb <;> dsimp only at hp hb
      · -- 20 ≤ op < 24
        cases h22 : Nat.blt op 22 <;> rw [h22] at hp hb <;> dsimp only at hp hb
        · -- 22 ≤ op < 24 (eq / ult)
          cases h22e : Nat.beq op 22 <;> rw [h22e] at hp hb <;> dsimp only at hp hb
          · -- op = 23 (ult)
            unfold BVProg.mkPredBin at hp
            rcases hw1 : Nat.beq w 1 with _ | _; · rw [hw1] at hp; simp at hp
            rw [hw1] at hp hb; dsimp only at hp hb
            rcases ha : pnodes.get? a with _ | pna; · rw [ha] at hp; simp at hp
            rw [ha] at hp
            rcases hb0 : pnodes.get? b with _ | pnb
            · rw [hb0] at hp; cases pna <;> simp at hp
            rw [hb0] at hp
            obtain ⟨bna, hba, hwfa, hsema⟩ := hrel.lookup hnone a ha32 ha
            obtain ⟨bnb, hbb, hwfb, hsemb⟩ := hrel.lookup hnone b hb32 hb0
            rw [hba, hbb] at hb
            cases pna with
            | bool _ => simp at hp
            | bv lw el =>
              cases pnb with
              | bool _ => simp at hp
              | bv rw_ er =>
                dsimp only at hp
                by_cases hrw : rw_ = lw
                · subst rw_
                  simp only [↓reduceDIte] at hp; injection hp with hp_eq; subst hp_eq
                  cases bna with
                  | bv blw lhs =>
                    cases bnb with
                    | bv brw rhs =>
                      have hblw : blw = lw := (hsema dummyAssign).1
                      have hbrw : brw = lw := (hsemb dummyAssign).1
                      subst blw brw
                      dsimp only at hb; rw [Nat.beq_refl] at hb; dsimp only at hb
                      rcases ho : blastUltVec g lw lhs rhs with _ | ⟨g1, uLit⟩
                      · rw [ho] at hb; simp at hb
                      rw [ho] at hb
                      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hb
                      rcases hb with ⟨rfl, rfl⟩
                      obtain ⟨he, hg', huw, hev⟩ := blastUltVec_ok hg hwfa hwfb ho
                      exact ⟨he, hg', huw, fun assign =>
                        hev _ _ _ (hsema assign).2 (hsemb assign).2⟩
                    | _ => exact False.elim (hsemb dummyAssign)
                  | _ => exact False.elim (hsema dummyAssign)
                · simp only [hrw, ↓reduceDIte] at hp; cases hp
          · -- op = 22 (eq)
            unfold BVProg.mkPredBin at hp
            rcases hw1 : Nat.beq w 1 with _ | _; · rw [hw1] at hp; simp at hp
            rw [hw1] at hp hb; dsimp only at hp hb
            rcases ha : pnodes.get? a with _ | pna; · rw [ha] at hp; simp at hp
            rw [ha] at hp
            rcases hb0 : pnodes.get? b with _ | pnb
            · rw [hb0] at hp; cases pna <;> simp at hp
            rw [hb0] at hp
            obtain ⟨bna, hba, hwfa, hsema⟩ := hrel.lookup hnone a ha32 ha
            obtain ⟨bnb, hbb, hwfb, hsemb⟩ := hrel.lookup hnone b hb32 hb0
            rw [hba, hbb] at hb
            cases pna with
            | bool _ => simp at hp
            | bv lw el =>
              cases pnb with
              | bool _ => simp at hp
              | bv rw_ er =>
                dsimp only at hp
                by_cases hrw : rw_ = lw
                · subst rw_
                  simp only [↓reduceDIte] at hp; injection hp with hp_eq; subst hp_eq
                  cases bna with
                  | bv blw lhs =>
                    cases bnb with
                    | bv brw rhs =>
                      have hblw : blw = lw := (hsema dummyAssign).1
                      have hbrw : brw = lw := (hsemb dummyAssign).1
                      subst blw brw
                      dsimp only at hb; rw [Nat.beq_refl] at hb; dsimp only at hb
                      rcases ho : blastEqVec g lw lhs rhs with _ | ⟨g1, eqLit⟩
                      · rw [ho] at hb; simp at hb
                      rw [ho] at hb
                      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hb
                      rcases hb with ⟨rfl, rfl⟩
                      obtain ⟨he, hg', heqw, hev⟩ := blastEqVec_ok hg hwfa hwfb ho
                      refine ⟨he, hg', ⟨heqw, hwfa.extend he, hwfb.extend he⟩,
                        fun assign => ⟨hev _ _ _ (hsema assign).2 (hsemb assign).2, fun hall => ?_⟩⟩
                      have heq_bv : el.eval assign = er.eval assign := by
                        apply BitVec.eq_of_getLsbD_eq; intro j hj
                        have hlj := ((hsema assign).2.extend he hwfa) j hj
                        have hrj := ((hsemb assign).2.extend he hwfb) j hj
                        rw [← hlj, ← hrj, hall j hj]
                      simp [BVLogicalExpr.eval, BVPred.eval, BVBinPred.eval, heq_bv]
                    | _ => exact False.elim (hsemb dummyAssign)
                  | _ => exact False.elim (hsema dummyAssign)
                · simp only [hrw, ↓reduceDIte] at hp; cases hp
        · -- 20 ≤ op < 22 (ushr / ashr)
          cases h20e : Nat.beq op 20 <;> rw [h20e] at hp hb <;> dsimp only at hp hb
          · rcases ha : pnodes.get? a with _ | ⟨lw, el⟩ | _
            · rw [ha] at hp; simp at hp
            · rcases hb0 : pnodes.get? b with _ | ⟨rw_, er⟩ | _
              · rw [ha, hb0] at hp; simp at hp
              · rw [ha, hb0] at hp; dsimp only at hp
                exact blastVarShift_node_ok .ashr hg hrel hnone ha32 hb32
                  (mkShift := fun l r h => .arithShiftRight (h ▸ l) r)
                  (fun _ _ _ => rfl) ha hb0 hp hb
              · rw [ha, hb0] at hp; simp at hp
            · rw [ha] at hp; simp at hp
          · rcases ha : pnodes.get? a with _ | ⟨lw, el⟩ | _
            · rw [ha] at hp; simp at hp
            · rcases hb0 : pnodes.get? b with _ | ⟨rw_, er⟩ | _
              · rw [ha, hb0] at hp; simp at hp
              · rw [ha, hb0] at hp; dsimp only at hp
                exact blastVarShift_node_ok .ushr hg hrel hnone ha32 hb32
                  (mkShift := fun l r h => .shiftRight (h ▸ l) r)
                  (fun _ _ _ => rfl) ha hb0 hp hb
              · rw [ha, hb0] at hp; simp at hp
            · rw [ha] at hp; simp at hp
      · -- 16 ≤ op < 20
        cases h18 : Nat.blt op 18 <;> rw [h18] at hp hb <;> dsimp only at hp hb
        · cases h18e : Nat.beq op 18 <;> rw [h18e] at hp hb <;> dsimp only at hp hb
          · rcases ha : pnodes.get? a with _ | ⟨lw, el⟩ | _
            · rw [ha] at hp; simp at hp
            · rcases hb0 : pnodes.get? b with _ | ⟨rw_, er⟩ | _
              · rw [ha, hb0] at hp; simp at hp
              · rw [ha, hb0] at hp; dsimp only at hp
                exact blastVarShift_node_ok .shl hg hrel hnone ha32 hb32
                  (mkShift := fun l r h => .shiftLeft (h ▸ l) r)
                  (fun _ _ _ => rfl) ha hb0 hp hb
              · rw [ha, hb0] at hp; simp at hp
            · rw [ha] at hp; simp at hp
          · -- op = 18 (replicate)
            rcases ha : pnodes.get? a with _ | pna; · rw [ha] at hp; simp at hp
            rw [ha] at hp
            obtain ⟨bna, hba, hwfa, hsema⟩ := hrel.lookup hnone a ha32 ha
            rw [hba] at hb
            cases pna with
            | bool _ => simp at hp
            | bv ew e =>
              dsimp only at hp
              by_cases heq : w = ew * b
              · subst w
                simp only [↓reduceDIte] at hp; injection hp with hp_eq; subst hp_eq
                cases bna with
                | bv bew src =>
                  have hbew : bew = ew := (hsema dummyAssign).1
                  subst bew
                  dsimp only at hb; rw [Nat.beq_refl] at hb
                  simp only [Option.some.injEq, Prod.mk.injEq] at hb
                  rcases hb with ⟨rfl, rfl⟩
                  obtain ⟨hw', hev⟩ := blastReplicateVec_ok (n := b) hwfa
                  exact ⟨Aig.extends_rfl g, hg, hw',
                    fun assign => ⟨rfl, hev _ _ (hsema assign).2⟩⟩
                | _ => exact False.elim (hsema dummyAssign)
              · simp only [heq, ↓reduceDIte] at hp; cases hp
        · cases h16e : Nat.beq op 16 <;> rw [h16e] at hp hb <;> dsimp only at hp hb
          · -- op = 17 (append)
            rcases ha : pnodes.get? a with _ | pna; · rw [ha] at hp; simp at hp
            rw [ha] at hp
            rcases hb0 : pnodes.get? b with _ | pnb
            · rw [hb0] at hp; cases pna <;> simp at hp
            rw [hb0] at hp
            obtain ⟨bna, hba, hwfa, hsema⟩ := hrel.lookup hnone a ha32 ha
            obtain ⟨bnb, hbb, hwfb, hsemb⟩ := hrel.lookup hnone b hb32 hb0
            rw [hba, hbb] at hb
            cases pna with
            | bool _ => simp at hp
            | bv lw el =>
              cases pnb with
              | bool _ => simp at hp
              | bv rw_ er =>
                dsimp only at hp
                by_cases heq : w = lw + rw_
                · subst w
                  simp only [↓reduceDIte] at hp; injection hp with hp_eq; subst hp_eq
                  cases bna with
                  | bv blw lhs =>
                    cases bnb with
                    | bv brw rhs =>
                      have hblw : blw = lw := (hsema dummyAssign).1
                      have hbrw : brw = rw_ := (hsemb dummyAssign).1
                      subst blw brw
                      dsimp only at hb; rw [Nat.beq_refl] at hb
                      simp only [Option.some.injEq, Prod.mk.injEq] at hb
                      rcases hb with ⟨rfl, rfl⟩
                      obtain ⟨hw', hev⟩ := blastAppendVec_ok hwfa hwfb
                      exact ⟨Aig.extends_rfl g, hg, hw',
                        fun assign => ⟨rfl, hev _ _ _ (hsema assign).2 (hsemb assign).2⟩⟩
                    | _ => exact False.elim (hsemb dummyAssign)
                  | _ => exact False.elim (hsema dummyAssign)
                · simp only [heq, ↓reduceDIte] at hp; cases hp
          · exact blastBvUn_ok hg hrel hnone ha32 hp hb
  · -- op < 16
    cases h8 : Nat.blt op 8 <;> rw [h8] at hp hb <;> dsimp only at hp hb
    · -- 8 ≤ op < 16
      cases h12 : Nat.blt op 12 <;> rw [h12] at hp hb <;> dsimp only at hp hb
      · cases h14 : Nat.blt op 14 <;> rw [h14] at hp hb <;> dsimp only at hp hb
        · cases h14e : Nat.beq op 14 <;> rw [h14e] at hp hb <;> dsimp only at hp hb <;>
            exact blastBvUn_ok hg hrel hnone ha32 hp hb
        · cases h12e : Nat.beq op 12 <;> rw [h12e] at hp hb <;> dsimp only at hp hb <;>
            exact blastBvUn_ok hg hrel hnone ha32 hp hb
      · cases h10 : Nat.blt op 10 <;> rw [h10] at hp hb <;> dsimp only at hp hb
        · cases h10e : Nat.beq op 10 <;> rw [h10e] at hp hb <;> dsimp only at hp hb <;>
            exact blastBvUn_ok hg hrel hnone ha32 hp hb
        · cases h8e : Nat.beq op 8 <;> rw [h8e] at hp hb <;> dsimp only at hp hb <;>
            exact blastBvBin_ok hg hrel hnone ha32 hb32 hp hb
    · -- 0 ≤ op < 8
      cases h4 : Nat.blt op 4 <;> rw [h4] at hp hb <;> dsimp only at hp hb
      · cases h6 : Nat.blt op 6 <;> rw [h6] at hp hb <;> dsimp only at hp hb
        · cases h6e : Nat.beq op 6 <;> rw [h6e] at hp hb <;> dsimp only at hp hb <;>
            exact blastBvBin_ok hg hrel hnone ha32 hb32 hp hb
        · cases h4e : Nat.beq op 4 <;> rw [h4e] at hp hb <;> dsimp only at hp hb <;>
            exact blastBvBin_ok hg hrel hnone ha32 hb32 hp hb
      · cases h2 : Nat.blt op 2 <;> rw [h2] at hp hb <;> dsimp only at hp hb
        · cases h2e : Nat.beq op 2 <;> rw [h2e] at hp hb <;> dsimp only at hp hb
          · exact blastBvBin_ok hg hrel hnone ha32 hb32 hp hb
          · -- op = 2 (extract)
            rcases hb0 : pnodes.get? b with _ | pnb; · rw [hb0] at hp; simp at hp
            rw [hb0] at hp
            obtain ⟨bnb, hbb, hwfb, hsemb⟩ := hrel.lookup hnone b hb32 hb0
            rw [hbb] at hb
            cases pnb with
            | bool _ => simp at hp
            | bv ew e =>
              simp only [Option.some.injEq] at hp; subst hp
              cases bnb with
              | bv bew src =>
                have hbew' : bew = ew := (hsemb dummyAssign).1
                subst bew
                simp only [Option.some.injEq, Prod.mk.injEq] at hb
                rcases hb with ⟨rfl, rfl⟩
                obtain ⟨hw', hev⟩ := blastExtractVec_ok a w hwfb
                exact ⟨Aig.extends_rfl g, hg, hw',
                  fun assign => ⟨rfl, hev _ _ (hsemb assign).2⟩⟩
              | _ => exact False.elim (hsemb dummyAssign)
        · cases h0e : Nat.beq op 0 <;> rw [h0e] at hp hb <;> dsimp only at hp hb
          · -- op = 1 (const)
            rcases hc : BVProg.readConstNatAux cwords a ((w + 31) / 32) 0 with _ | val
            · rw [hc] at hp; simp at hp
            rw [hc] at hp hb
            simp only [Option.some.injEq, Prod.mk.injEq] at hp hb
            subst hp; rcases hb with ⟨rfl, rfl⟩
            obtain ⟨hw', hev⟩ := blastConstVec_ok g w (BitVec.ofNat w val)
            exact ⟨Aig.extends_rfl g, hg, hw', fun _ => ⟨rfl, hev _⟩⟩
          · -- op = 0 (var)
            rcases hv : vt.get? a with _ | ve
            · rw [hv] at hp; simp at hp
            rw [hv] at hp; dsimp only at hp
            have ha_lt : a < nVars := by
              by_cases hlt : a < nVars
              · exact hlt
              · rw [hvnone a (Nat.le_of_not_lt hlt) ha32] at hv; cases hv
            obtain ⟨va, hmem, hbva, hb_eq, hw_eq⟩ := hvars a ha_lt ve hv
            rw [hbva] at hb; dsimp only at hb
            rw [hw_eq] at hb
            rcases hbw : Nat.beq ve.width w with _ | _
            · rw [hbw] at hp; simp at hp
            rw [hbw] at hp hb
            have hweq : ve.width = w := Nat.beq_eq.mp hbw
            simp only [Option.some.injEq, Prod.mk.injEq] at hp hb
            subst hp; rcases hb with ⟨rfl, rfl⟩
            obtain ⟨hw', hev⟩ := blastVarVec_ok hg hord (Nat.le_refl _) (by omega) hmem
            rw [hw_eq, hweq] at hw' hev
            rw [hb_eq] at hev
            exact ⟨Aig.extends_rfl g, hg, hw', fun assign => ⟨rfl, hev assign⟩⟩

private theorem parseVars_none_ge :
    ∀ (n idx : Nat) (vt vt' : BinTree BVProg.VarEntry) (ws rest : List Nat),
      (∀ s, idx ≤ s → s < u32Bound → vt.get? s = none) →
      idx + n ≤ u32Bound →
      BVProg.parseVars n idx vt ws = some (vt', rest) →
      ∀ s, idx + n ≤ s → s < u32Bound → vt'.get? s = none
  | 0, idx, vt, vt', ws, rest, hnone, _, hp => by
    simp only [BVProg.parseVars, Option.some.injEq, Prod.mk.injEq] at hp
    rcases hp with ⟨rfl, rfl⟩
    intro s hs hs32; exact hnone s (by omega) hs32
  | n + 1, idx, vt, vt', ws, rest, hnone, hbd, hp => by
    rcases ws with _ | ⟨bvIdx, _ | ⟨width, rest0⟩⟩
    · simp [BVProg.parseVars] at hp
    · simp [BVProg.parseVars] at hp
    · unfold BVProg.parseVars at hp
      rcases hok : (isU32 bvIdx && isU32 width) with _ | _
      · simp [hok] at hp
      simp only [hok] at hp
      have hidx32 : idx < u32Bound := by omega
      have hnone' : ∀ s, idx + 1 ≤ s → s < u32Bound →
          (vt.insert idx ⟨bvIdx, width⟩).get? s = none := by
        intro s hs hs32
        rw [radixGet_insert_ne vt _ hidx32 hs32 (by omega)]
        exact hnone s (by omega) hs32
      have ih := parseVars_none_ge n (idx + 1) _ vt' rest0 rest hnone' (by omega) hp
      intro s hs hs32
      exact ih s (by omega) hs32

private theorem blastNodes_lockstep {nVars nPi : Nat}
    {vt : BinTree BVProg.VarEntry} {bt : BinTree VarAlloc} {vs : List VarAlloc}
    {cwords : BinTree Nat}
    (hord : VarListOrdered 1 vs (nPi + 1))
    (hvars : ∀ s < nVars, ∀ ve, vt.get? s = some ve →
      ∃ va ∈ vs, bt.get? s = some va ∧ va.bvIdx = ve.bvIdx ∧ va.width = ve.width)
    (hvnone : ∀ s, nVars ≤ s → s < u32Bound → vt.get? s = none) :
    ∀ (n idx : Nat) (g g' : Aig)
      (pnodes pnodes' : BinTree BVProg.ProgNode)
      (bnodes bnodes' : BinTree BlastNode)
      (ws rest1 rest2 : List Nat),
      BlastAigWf g →
      g.A = nPi →
      NodesRel g vs pnodes bnodes idx →
      (∀ k, idx ≤ k → k < u32Bound → pnodes.get? k = none) →
      BVProg.parseNodes vt cwords n idx pnodes ws = some (pnodes', rest1) →
      blastNodes bt cwords n idx g bnodes ws = some (g', bnodes', rest2) →
      rest2 = rest1 ∧ g ≤ g' ∧ BlastAigWf g' ∧ NodesRel g' vs pnodes' bnodes' (idx + n)
  | 0, idx, g, g', pnodes, pnodes', bnodes, bnodes', ws, rest1, rest2,
      hg, _, hrel, _, hp, hb => by
    simp only [BVProg.parseNodes, Option.some.injEq, Prod.mk.injEq] at hp
    simp only [blastNodes, Option.some.injEq, Prod.mk.injEq] at hb
    rcases hp with ⟨rfl, rfl⟩
    rcases hb with ⟨rfl, rfl, rfl⟩
    exact ⟨rfl, Aig.extends_rfl g, hg, fun k hk => hrel k (by omega)⟩
  | n + 1, idx, g, g', pnodes, pnodes', bnodes, bnodes', ws, rest1, rest2,
      hg, hA, hrel, hnone, hp, hb => by
    rcases ws with _ | ⟨op, _ | ⟨w, _ | ⟨a, _ | ⟨b, _ | ⟨c, rest0⟩⟩⟩⟩⟩
    · simp [BVProg.parseNodes] at hp
    · simp [BVProg.parseNodes] at hp
    · simp [BVProg.parseNodes] at hp
    · simp [BVProg.parseNodes] at hp
    · simp [BVProg.parseNodes] at hp
    · unfold BVProg.parseNodes at hp
      unfold blastNodes at hb
      rcases hok : (isU32 op && isU32 w && isU32 a && isU32 b && isU32 c && isU32 idx) with _ | _
      · simp [hok] at hb
      simp only [hok] at hb
      simp only [Bool.and_eq_true] at hok
      have hok5 : (isU32 op && isU32 w && isU32 a && isU32 b && isU32 c) = true := by
        simp [hok.1.1.1.1.1, hok.1.1.1.1.2, hok.1.1.1.2, hok.1.1.2, hok.1.2]
      rw [hok5] at hp; dsimp only at hp
      rcases hdp : BVProg.decodeNode vt cwords pnodes op w a b c with _ | pn
      · rw [hdp] at hp; simp at hp
      rw [hdp] at hp
      rcases hdb : blastDecodeNode g bt cwords bnodes op w a b c with _ | ⟨g1, bn⟩
      · rw [hdb] at hb; simp at hb
      rw [hdb] at hb
      have ha32 : a < u32Bound := Nat.blt_eq.mp hok.1.1.1.2
      have hb32 : b < u32Bound := Nat.blt_eq.mp hok.1.1.2
      have hc32 : c < u32Bound := Nat.blt_eq.mp hok.1.2
      have hidx32 : idx < u32Bound := Nat.blt_eq.mp hok.2
      obtain ⟨he1, hg1, hbn_wf, hbn_sem⟩ :=
        blastDecodeNode_ok hg hA hord hvars hvnone hrel hnone ha32 hb32 hc32 hdp hdb
      have hrel1 : NodesRel g1 vs (pnodes.insert idx pn) (bnodes.insert idx bn) (idx + 1) := by
        intro k hk pn0 hget0
        have hk32 : k < u32Bound := by omega
        by_cases hki : k = idx
        · subst hki
          rw [radixGet_insert_same pnodes pn hidx32, Option.some.injEq] at hget0
          subst hget0
          exact ⟨bn, radixGet_insert_same bnodes bn hidx32, hbn_wf, hbn_sem⟩
        · rw [radixGet_insert_ne pnodes pn hidx32 hk32 (Ne.symm hki)] at hget0
          obtain ⟨bn0, hb0, hwf0, hsem0⟩ := hrel k (by omega) pn0 hget0
          refine ⟨bn0, ?_, hwf0.extend he1,
            fun assign => (hsem0 assign).extend he1 hwf0⟩
          rw [radixGet_insert_ne bnodes bn hidx32 hk32 (Ne.symm hki)]
          exact hb0
      have hnone1 : ∀ k, idx + 1 ≤ k → k < u32Bound → (pnodes.insert idx pn).get? k = none := by
        intro k hk hk32
        rw [radixGet_insert_ne pnodes pn hidx32 hk32 (by omega)]
        exact hnone k (by omega) hk32
      obtain ⟨hrest, he2, hg', hrel'⟩ :=
        blastNodes_lockstep hord hvars hvnone n (idx + 1) g1 g'
          (pnodes.insert idx pn) pnodes' (bnodes.insert idx bn) bnodes' rest0 rest1 rest2
          hg1 (he1.1.symm.trans hA) hrel1 hnone1 hp hb
      exact ⟨hrest, Aig.extends_trans he1 he2, hg',
        fun k hk => hrel' k (by omega)⟩

/-! ## 4. Shared `CompiledMiter`, `blastWordsToCecProb`, & `blastWordsToAigerMiter` -/

/-- Compiled dual-output AIG miter shared by `CEC2`/`CEH2` and `T2a` binary `AIGER`/`Arisca`. -/
structure CompiledMiter where
  g : Aig
  lhsLits : List UInt32
  rhsLits : List UInt32

/-- Extract final `CompiledMiter` from bitblasted root node `bn`. -/
def finishMiterRoot (g : Aig) (bn : BlastNode) : Option CompiledMiter :=
  match bn with
  | .boolNeq w lit lhs rhs =>
    if Nat.blt 0 w && Nat.blt w (cecMaxOut + 1) then
      some { g := g, lhsLits := lhs.toList, rhsLits := rhs.toList }
    else
      some { g := g, lhsLits := [lit], rhsLits := [0] }
  | _ =>
    match bn.boolLit? with
    | some lit => some { g := g, lhsLits := [lit], rhsLits := [0] }
    | none => none

/-- Compile a `BVP1` 32-bit word stream `ws` into a `CompiledMiter`:
emits `w` output pairs `(lhs[j], rhs[j])` when root is `not (lhs == rhs)` (`1 ≤ w ≤ cecMaxOut`),
and `([rootLit], [0])` otherwise. -/
def blastWordsToMiter : List Nat → Option CompiledMiter
  | magic :: ver :: nVars :: nNodes :: nCwords :: root :: r0 :: r1 :: rest =>
    match isU32 magic && isU32 ver && isU32 nVars && isU32 nNodes &&
          isU32 nCwords && isU32 root && isU32 r0 && isU32 r1 &&
          Nat.beq magic BVProg.bvpMagic && Nat.beq ver BVProg.bvpVersion &&
          Nat.blt 0 nNodes && Nat.blt root nNodes with
    | true =>
      match blastVars nVars 0 1 .empty [] rest with
      | some (bvars, _vs, nPi, rest1) =>
        match BVProg.parseCwords nCwords 0 .empty rest1 with
        | some (cwords, rest2) =>
          match blastNodes bvars cwords nNodes 0 { A := nPi, nodes := #[] } .empty rest2 with
          | some (g, bnodes, []) =>
            match bnodes.get? root with
            | some bn => finishMiterRoot g bn
            | none => none
          | _ => none
        | none => none
      | none => none
    | false => none
  | _ => none

/-- Compile `BVP1` word stream `ws` into a `CecProb` (`CEC2` problem). -/
def blastWordsToCecProb (ws : List Nat) : Option CecProb :=
  match blastWordsToMiter ws with
  | none => none
  | some m => some { orig := m.g, outs := List.zip m.lhsLits m.rhsLits }

/-- Compile `BVP1` word stream `ws` into a combinational `AigerSeq` miter (`L = 0`,
`outs = lhsLits ++ rhsLits` of even length `2 * w ≤ 256`) for `T2a` `arisca_check_bytes`. -/
def blastWordsToAigerMiter (ws : List Nat) : Option AigerSeq :=
  match blastWordsToMiter ws with
  | none => none
  | some m =>
    let w := m.lhsLits.length
    if Nat.blt 0 w && Nat.blt w 129 then
      some {
        I := m.g.A
        L := 0
        O := 2 * w
        A := m.g.nodes.size
        latchNext := #[]
        latchReset := #[]
        outs := (m.lhsLits ++ m.rhsLits).toArray
        ands := m.g.nodes
      }
    else
      none

private theorem finishMiterRoot_sound {g : Aig} {vs : List VarAlloc}
    {e : BVLogicalExpr} {bn : BlastNode} {m : CompiledMiter}
    (hg_wf : BlastAigWf g)
    (hwf_root : BlastNodeWf g bn)
    (hsem_root : ∀ assign : BVExpr.Assignment,
      BlastNodeSem g assign (evalVarAlloc assign vs) (.bool e) bn)
    (hfin : finishMiterRoot g bn = some m) :
    BlastAigWf m.g ∧
    1 ≤ m.lhsLits.length ∧
    m.lhsLits.length = m.rhsLits.length ∧
    m.lhsLits.length ≤ cecMaxOut ∧
    (∀ l ∈ m.lhsLits, LitWf m.g l) ∧
    (∀ r ∈ m.rhsLits, LitWf m.g r) ∧
    ((∀ ρ : Nat → Bool, ∀ j, j < m.lhsLits.length →
      m.g.evalLit ρ (m.lhsLits.getD j 0) =
        m.g.evalLit ρ (m.rhsLits.getD j 0)) → e.Unsat) := by
  have hsingle : ∀ (lit : UInt32), LitWf g lit →
      (∀ assign : BVExpr.Assignment, g.evalLit (evalVarAlloc assign vs) lit = e.eval assign) →
      BlastAigWf g ∧ 1 ≤ ([lit] : List UInt32).length ∧
      ([lit] : List UInt32).length = ([0] : List UInt32).length ∧
      ([lit] : List UInt32).length ≤ cecMaxOut ∧
      (∀ l ∈ ([lit] : List UInt32), LitWf g l) ∧
      (∀ r ∈ ([0] : List UInt32), LitWf g r) ∧
      ((∀ ρ : Nat → Bool, ∀ j, j < ([lit] : List UInt32).length →
        g.evalLit ρ (([lit] : List UInt32).getD j 0) =
          g.evalLit ρ (([0] : List UInt32).getD j 0)) → e.Unsat) := by
    intro lit hlit hev
    refine ⟨hg_wf, by simp, rfl, by simp; unfold cecMaxOut; omega,
      fun l hl => by simp only [List.mem_singleton] at hl; subst l; exact hlit,
      fun r hr => by simp only [List.mem_singleton] at hr; subst r; exact LitWf.zero g,
      fun hall assign => ?_⟩
    have h0 := hall (evalVarAlloc assign vs) 0 (by simp)
    simp only [List.getD_cons_zero, Aig.evalLit_zero] at h0
    rw [← hev assign, h0]
  unfold finishMiterRoot at hfin
  cases bn with
  | bv _ _ => exact False.elim (hsem_root dummyAssign)
  | bool lit =>
    dsimp only [BlastNode.boolLit?] at hfin
    injection hfin with h_eq; subst m
    exact hsingle lit hwf_root hsem_root
  | boolEq w lit lhs rhs =>
    dsimp only [BlastNode.boolLit?] at hfin
    injection hfin with h_eq; subst m
    exact hsingle lit hwf_root.1 (fun assign => (hsem_root assign).1)
  | boolNeq w lit lhs rhs =>
    dsimp (config := { zeta := false }) only [] at hfin
    by_cases hcond : (Nat.blt 0 w && Nat.blt w (cecMaxOut + 1)) = true
    · rw [ite_eq_left hcond] at hfin
      injection hfin with h_eq; subst m
      dsimp only []
      simp only [Bool.and_eq_true] at hcond
      have hw_pos : 0 < w := Nat.blt_eq.mp hcond.1
      have hw_le : w ≤ cecMaxOut := Nat.le_of_lt_succ (Nat.blt_eq.mp hcond.2)
      have hl_len : lhs.toList.length = w := by simpa using hwf_root.2.1.sz
      have hr_len : rhs.toList.length = w := by simpa using hwf_root.2.2.sz
      refine ⟨hg_wf, ?_, ?_, ?_, ?_, ?_, fun hall assign => ?_⟩
      · rw [hl_len]; exact hw_pos
      · rw [hl_len, hr_len]
      · rw [hl_len]; exact hw_le
      · intro l hl
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hl
        have hj_w : j < w := hl_len ▸ hj
        have hgd : lhs.getD j 0 = lhs.toList[j] := by
          have hj_sz : j < lhs.size := by rw [hwf_root.2.1.sz]; exact hj_w
          rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hj_sz]; rfl
        rw [← hgd]; exact hwf_root.2.1.bd j hj_w
      · intro r hr
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hr
        have hj_w : j < w := hr_len ▸ hj
        have hgd : rhs.getD j 0 = rhs.toList[j] := by
          have hj_sz : j < rhs.size := by rw [hwf_root.2.2.sz]; exact hj_w
          rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hj_sz]; rfl
        rw [← hgd]; exact hwf_root.2.2.bd j hj_w
      · apply (hsem_root assign).2
        intro j hj
        have hj_l : j < lhs.toList.length := hl_len.symm ▸ hj
        have hj_r : j < rhs.toList.length := hr_len.symm ▸ hj
        have hlj : lhs.getD j 0 = lhs.toList.getD j 0 := by
          have hj_sz : j < lhs.size := by rw [hwf_root.2.1.sz]; exact hj
          rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hj_sz,
            List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj_l]; rfl
        have hrj : rhs.getD j 0 = rhs.toList.getD j 0 := by
          have hj_sz : j < rhs.size := by rw [hwf_root.2.2.sz]; exact hj
          rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hj_sz,
            List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj_r]; rfl
        rw [hlj, hrj]
        exact hall (evalVarAlloc assign vs) j hj_l
    · rw [ite_eq_right hcond] at hfin
      injection hfin with h_eq; subst m
      exact hsingle lit hwf_root.1 (fun assign => (hsem_root assign).1)

/-- Fundamental soundness & well-formedness theorem for `blastWordsToMiter`. -/
theorem blastWordsToMiter_sound {ws : List Nat} {e : BVLogicalExpr} {m : CompiledMiter}
    (hp : BVProg.parseWords ws = some e) (hb : blastWordsToMiter ws = some m) :
    BlastAigWf m.g ∧
    1 ≤ m.lhsLits.length ∧
    m.lhsLits.length = m.rhsLits.length ∧
    m.lhsLits.length ≤ cecMaxOut ∧
    (∀ l ∈ m.lhsLits, LitWf m.g l) ∧
    (∀ r ∈ m.rhsLits, LitWf m.g r) ∧
    ((∀ ρ : Nat → Bool, ∀ j, j < m.lhsLits.length →
      m.g.evalLit ρ (m.lhsLits.getD j 0) =
        m.g.evalLit ρ (m.rhsLits.getD j 0)) → e.Unsat) := by
  rcases ws with _ | ⟨magic, _ | ⟨ver, _ | ⟨nVars, _ | ⟨nNodes, _ | ⟨nCwords,
      _ | ⟨root, _ | ⟨r0, _ | ⟨r1, rest⟩⟩⟩⟩⟩⟩⟩⟩
  · simp [BVProg.parseWords] at hp
  · simp [BVProg.parseWords] at hp
  · simp [BVProg.parseWords] at hp
  · simp [BVProg.parseWords] at hp
  · simp [BVProg.parseWords] at hp
  · simp [BVProg.parseWords] at hp
  · simp [BVProg.parseWords] at hp
  · simp [BVProg.parseWords] at hp
  rw [BVProg.parseWords] at hp
  rw [blastWordsToMiter] at hb
  rcases hhdr : (isU32 magic && isU32 ver && isU32 nVars && isU32 nNodes &&
      isU32 nCwords && isU32 root && isU32 r0 && isU32 r1 &&
      Nat.beq magic BVProg.bvpMagic && Nat.beq ver BVProg.bvpVersion &&
      Nat.blt 0 nNodes && Nat.blt root nNodes) with _ | _
  · rw [hhdr] at hp; cases hp
  rw [hhdr] at hp hb; dsimp (config := { zeta := false }) only [] at hp hb
  simp only [Bool.and_eq_true] at hhdr
  have hnVars32 : nVars < u32Bound := Nat.blt_eq.mp hhdr.1.1.1.1.1.1.1.1.1.2
  have hroot_lt : root < nNodes := Nat.blt_eq.mp hhdr.2
  rcases hpv : BVProg.parseVars nVars 0 .empty rest with _ | ⟨vt, rest1⟩
  · rw [hpv] at hp; cases hp
  rw [hpv] at hp
  rcases hbv : blastVars nVars 0 1 .empty [] rest with _ | ⟨bt, vs, nPi, rest1'⟩
  · rw [hbv] at hb; cases hb
  rw [hbv] at hb; dsimp (config := { zeta := false }) only [] at hp hb
  obtain ⟨hrest1, hnPi_lt, hord, hvars⟩ := blastVars_lockstep nVars 0 1 .empty vt .empty bt [] vs
    nPi rest rest1 rest1' (Nat.le_refl _) rfl (fun _ hs => by omega) hpv hbv
  subst rest1'
  have hvnone := parseVars_none_ge nVars 0 .empty vt rest rest1
    (fun _ _ _ => rfl) (Nat.le_of_lt (by simpa using hnVars32)) hpv
  rcases hcw : BVProg.parseCwords nCwords 0 .empty rest1 with _ | ⟨cwords, rest2⟩
  · rw [hcw] at hp; cases hp
  rw [hcw] at hp hb; dsimp (config := { zeta := false }) only [] at hp hb
  rcases hpn : BVProg.parseNodes vt cwords nNodes 0 .empty rest2 with _ | ⟨pnodes, rest3⟩
  · rw [hpn] at hp; cases hp
  rw [hpn] at hp
  rcases rest3 with _ | ⟨_, _⟩
  · have hg0_wf : BlastAigWf { A := nPi, nodes := #[] } := {
      wf := fun _ hi => by simp at hi
      sorted := fun _ hi => by simp at hi
      len_le := Nat.le_of_lt (by simpa using hnPi_lt)
    }
    rcases hbn : blastNodes bt cwords nNodes 0 { A := nPi, nodes := #[] } .empty rest2
        with _ | ⟨g, bnodes, rest3'⟩
    · rw [hbn] at hb; cases hb
    rw [hbn] at hb
    obtain ⟨hrest3, _, hg_wf, hrel⟩ := blastNodes_lockstep hord
      (fun s hs => hvars s (by simpa using hs)) (fun s hs => hvnone s (by simpa using hs))
      nNodes 0 { A := nPi, nodes := #[] } g .empty pnodes .empty bnodes rest2 [] rest3'
      hg0_wf rfl (fun _ hk => by omega) (fun _ _ _ => rfl) hpn hbn
    subst rest3'
    dsimp (config := { zeta := false }) only [] at hp hb
    rcases hroot_p : pnodes.get? root with _ | pn_root
    · rw [hroot_p] at hp; cases hp
    rw [hroot_p] at hp
    cases pn_root with
    | bv _ _ => cases hp
    | bool e' =>
      dsimp (config := { zeta := false }) only [] at hp
      injection hp with hp_eq; subst e'
      obtain ⟨bn_root, hroot_b, hwf_root, hsem_root⟩ :=
        hrel root (by simpa using hroot_lt) (.bool e) hroot_p
      rw [hroot_b] at hb
      exact finishMiterRoot_sound hg_wf hwf_root hsem_root hb
  · cases hp

/-- Well-formedness + soundness of `blastWordsToCecProb`. -/
theorem blastWordsToCecProb_sound {ws : List Nat} {e : BVLogicalExpr} {p : CecProb}
    (hp : BVProg.parseWords ws = some e) (hb : blastWordsToCecProb ws = some p) :
    ProbWf p ∧ (MiterEquiv p.toMiter → e.Unsat) := by
  unfold blastWordsToCecProb at hb
  rcases hm : blastWordsToMiter ws with _ | m
  · rw [hm] at hb; cases hb
  rw [hm] at hb; dsimp only [] at hb; injection hb with hb_eq; subst p
  obtain ⟨hg_wf, hge1, hlen_eq, hle_max, hl_wf, hr_wf, hunsat⟩ :=
    blastWordsToMiter_sound hp hm
  have hzip_len : (List.zip m.lhsLits m.rhsLits).length = m.lhsLits.length := by
    simp [hlen_eq]
  have hmax_lt : aigerMaxM < cecMaxNodes := by unfold aigerMaxM cecMaxNodes; omega
  have hpwf : ProbWf { orig := m.g, outs := List.zip m.lhsLits m.rhsLits } := {
    orig_wf := hg_wf.wf
    orig_bd := Nat.lt_of_le_of_lt hg_wf.len_le hmax_lt
    outs_ne := by dsimp only []; rw [hzip_len]; exact hge1
    outs_le := by dsimp only []; rw [hzip_len]; exact hle_max
    outs_bd := fun q hq => by
      dsimp only [] at hq ⊢
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hq
      have hjl : j < m.lhsLits.length := by rw [hzip_len] at hj; exact hj
      have hjr : j < m.rhsLits.length := by omega
      simp only [List.getElem_zip]
      exact ⟨hl_wf _ (List.getElem_mem hjl), hr_wf _ (List.getElem_mem hjr)⟩
  }
  refine ⟨hpwf, fun hequiv => hunsat fun ρ j hj => ?_⟩
  have hjr : j < m.rhsLits.length := by omega
  have hjz : j < (List.zip m.lhsLits m.rhsLits).length := by rw [hzip_len]; exact hj
  have hmem : (m.lhsLits[j], m.rhsLits[j]) ∈ List.zip m.lhsLits m.rhsLits := by
    have hge : (List.zip m.lhsLits m.rhsLits)[j]'hjz = (m.lhsLits[j], m.rhsLits[j]) :=
      List.getElem_zip
    rw [← hge]; exact List.getElem_mem hjz
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjr, Option.getD_some]
  exact hequiv ρ (m.lhsLits[j], m.rhsLits[j]) hmem

/-- Native `cec_check_bytes` bridge (`<= std3`): `CEC2` acceptance on `encodeCecProbOf p`
implies `e.Unsat` without `_leanqbe.bv_solve.ax`. -/
theorem unsat_of_bvp_cec_prob (ws : List Nat) (e : BVLogicalExpr) (p : CecProb)
    (hparse : BVProg.parseWords ws = some e)
    (hblast : blastWordsToCecProb ws = some p)
    (hcec : ∃ p', parseCecProb (encodeCecProbOf p) = some p' ∧ MiterEquiv p'.toMiter) :
    e.Unsat := by
  obtain ⟨hpwf, hunsat⟩ := blastWordsToCecProb_sound hparse hblast
  obtain ⟨p', hp', hmeq⟩ := hcec
  rw [parseCecProb_encodeCecProbOf hpwf, Option.some.injEq] at hp'
  subst hp'
  exact hunsat hmeq

/-- Word-parameterized native `cec_check_bytes` reflection theorem (`<= std3`) requiring only
`BVProg.parseWords ws = some e` in the kernel (`< 5 ms`). -/
theorem unsat_of_bvp_cec_words (ws : List Nat) (e : BVLogicalExpr)
    (hcec : ∃ p, blastWordsToCecProb ws = some p ∧
      ∃ p', parseCecProb (encodeCecProbOf p) = some p' ∧ MiterEquiv p'.toMiter)
    (hparse : BVProg.parseWords ws = some e) :
    e.Unsat := by
  obtain ⟨p, hblast, hcec'⟩ := hcec
  exact unsat_of_bvp_cec_prob ws e p hparse hblast hcec'

/-! ## 6. Shared `T2a` Binary `AIGER` + `arisca_check_bytes` (`SPEC_MITER`) Soundness Bridge -/

private theorem evalLit_congr_atoms {g : Aig} {ρ1 ρ2 : Nat → Bool}
    (hagree : ∀ n, 1 ≤ n → n ≤ g.A → ρ1 n = ρ2 n) (l : UInt32) :
    g.evalLit ρ1 l = g.evalLit ρ2 l := by
  have hinit : Aig.initVals g.A ρ1 = Aig.initVals g.A ρ2 := by
    apply Array.ext_getElem?
    intro i
    by_cases hi : i < g.A + 1
    · have hi1 : i < (Aig.initVals g.A ρ1).size := by simp [Aig.initVals, hi]
      have hi2 : i < (Aig.initVals g.A ρ2).size := by simp [Aig.initVals, hi]
      rw [Array.getElem?_eq_getElem hi1, Array.getElem?_eq_getElem hi2]
      simp only [Aig.initVals, Array.getElem_ofFn, Option.some.injEq]
      by_cases h0 : i = 0
      · subst h0; rfl
      · simp [h0, hagree i (by omega) (by omega)]
    · have hi1 : (Aig.initVals g.A ρ1).size ≤ i := by simp [Aig.initVals]; omega
      have hi2 : (Aig.initVals g.A ρ2).size ≤ i := by simp [Aig.initVals]; omega
      rw [Array.getElem?_eq_none hi1, Array.getElem?_eq_none hi2]
  unfold Aig.evalLit Aig.evalNode Aig.evalNodes
  rw [hinit]

private theorem boolListToNat_lt_two_pow : ∀ (bs : List Bool), boolListToNat bs < 2 ^ bs.length
  | [] => by simp [boolListToNat]
  | b :: bs => by
    have ih := boolListToNat_lt_two_pow bs
    simp only [boolListToNat, List.length_cons, Nat.pow_succ]
    cases b <;> simp <;> omega

private theorem boolListToNat_testBit :
    ∀ (bs : List Bool) (j : Nat) (hj : j < bs.length),
      (boolListToNat bs).testBit j = bs[j]
  | [], _, hj => by simp at hj
  | b :: bs, 0, _ => by
    simp only [boolListToNat, List.getElem_cons_zero, Nat.testBit_zero]
    cases b <;> simp [Nat.add_mul_mod_self_left]
  | b :: bs, j + 1, hj => by
    simp only [List.length_cons] at hj
    have ih := boolListToNat_testBit bs j (by omega)
    simp only [List.getElem_cons_succ, boolListToNat]
    have hdiv : (b.toNat + 2 * boolListToNat bs) / 2 = boolListToNat bs := by
      cases b <;> simp <;> omega
    rw [Nat.testBit_succ, hdiv, ih]

/-- Well-formedness of `blastWordsToAigerMiter`. -/
theorem blastWordsToAigerMiter_wf {ws : List Nat} {e : BVLogicalExpr} {gSeq : AigerSeq}
    (hparse : BVProg.parseWords ws = some e)
    (hblast : blastWordsToAigerMiter ws = some gSeq) :
    gSeq.Wf ∧ gSeq.L = 0 ∧ gSeq.O ≤ 256 := by
  unfold blastWordsToAigerMiter at hblast
  rcases hm : blastWordsToMiter ws with _ | m
  · rw [hm] at hblast; simp at hblast
  rw [hm] at hblast; dsimp only at hblast
  rcases hok : (Nat.blt 0 m.lhsLits.length && Nat.blt m.lhsLits.length 129) with _ | _
  · rw [hok] at hblast; simp at hblast
  rw [hok] at hblast; simp only [ ↓reduceIte, Option.some.injEq] at hblast
  subst hblast
  simp only [Bool.and_eq_true] at hok
  have hw_pos : 0 < m.lhsLits.length := Nat.blt_eq.mp hok.1
  have hw_lt : m.lhsLits.length < 129 := Nat.blt_eq.mp hok.2
  obtain ⟨hg_wf, _, hlen_eq, _, hl_wf, hr_wf, _⟩ := blastWordsToMiter_sound hparse hm
  have hM_le : m.g.A + 0 + m.g.nodes.size ≤ aigerMaxM := by
    have := hg_wf.len_le; omega
  refine ⟨{
    m_le := hM_le
    latchNext_sz := rfl
    latchReset_sz := rfl
    outs_sz := by simp [List.length_append, hlen_eq]; omega
    ands_sz := rfl
    latchNext_bd := fun _ hi => by simp at hi
    outs_bd := fun j hj => by
      dsimp only [AigerSeq.M] at hj ⊢
      have hmem : ((m.lhsLits ++ m.rhsLits).toArray)[j] ∈ m.lhsLits ++ m.rhsLits := by
        simp
      have hlit_wf : LitWf m.g (((m.lhsLits ++ m.rhsLits).toArray)[j]) := by
        rcases List.mem_append.mp hmem with hl | hr
        · exact hl_wf _ hl
        · exact hr_wf _ hr
      unfold LitWf at hlit_wf
      have hdiv : ((((m.lhsLits ++ m.rhsLits).toArray)[j]) >>> 1).toNat =
          (((m.lhsLits ++ m.rhsLits).toArray)[j]).toNat / 2 := by
        rw [UInt32.toNat_shiftRight]; exact Nat.shiftRight_eq_div_pow _ 1
      rw [hdiv] at hlit_wf; omega
    ands_wf := fun j hj => by
      dsimp only at hj ⊢
      rw [Nat.add_zero]
      exact ⟨(hg_wf.wf j hj).1, (hg_wf.wf j hj).2, hg_wf.sorted j hj⟩
  }, rfl, by dsimp only; omega⟩

/-- Shared `T2a` `arisca_check_bytes` (`SPEC_MITER = 2#32`) soundness bridge (`<= std3`):
if `blastWordsToAigerMiter ws = some gSeq` and `Arisca.parseAig` + `ariscaCircuitProp 2#32`
holds on `encodeAigerSeq gSeq`, then `e.Unsat`! -/
theorem unsat_of_bvp_arisca_miter (ws : List Nat) (e : BVLogicalExpr) (gSeq : AigerSeq)
    (hparse : BVProg.parseWords ws = some e)
    (hblast : blastWordsToAigerMiter ws = some gSeq)
    (har : ∃ ga : LeanQbe.T.Examples.Arisca.Aig,
      LeanQbe.T.Examples.Arisca.parseAig ((encodeAigerSeq gSeq).map UInt8.toNat) = some ga ∧
      ariscaCircuitProp 2#32 ga) :
    e.Unsat := by
  obtain ⟨hwf_seq, hL0, hO_le⟩ := blastWordsToAigerMiter_wf hparse hblast
  obtain ⟨ga, hpa, hprop⟩ := har
  have hpa_eq := arisca_parseAig_encodeAigerSeq hwf_seq hL0 (by omega)
  rw [hpa_eq, Option.some.injEq] at hpa
  subst hpa
  unfold blastWordsToAigerMiter at hblast
  rcases hm : blastWordsToMiter ws with _ | m
  · rw [hm] at hblast; simp at hblast
  rw [hm] at hblast; dsimp only at hblast
  rcases hok : (Nat.blt 0 m.lhsLits.length && Nat.blt m.lhsLits.length 129) with _ | _
  · rw [hok] at hblast; simp at hblast
  rw [hok] at hblast; simp only [↓reduceIte, Option.some.injEq] at hblast
  obtain ⟨_, _, hlen_eq, _, _, _, hunsat⟩ := blastWordsToMiter_sound hparse hm
  apply hunsat
  intro ρ j hj
  let w := m.lhsLits.length
  let iv : Nat → Bool := fun k => ρ (k + 1)
  unfold ariscaCircuitProp at hprop
  simp only [↓reduceIte] at hprop
  have hout_len : gSeq.toArisca.outs.length = 2 * w := by
    rw [← hblast]; simp [AigerSeq.toArisca, List.length_append, ← hlen_eq, w]; omega
  have hdiv2 : gSeq.toArisca.outs.length / 2 = w := by rw [hout_len]; omega
  have hslice_eq := hprop.2.2.2 iv
  rw [toArisca_outSlice gSeq hwf_seq hL0 iv 0 _,
    toArisca_outSlice gSeq hwf_seq hL0 iv _ _] at hslice_eq
  have hj_div : j < gSeq.toArisca.outs.length / 2 := by rw [hdiv2]; exact hj
  have hev_len : (gSeq.evalComb iv).length = 2 * w := by
    rw [← hblast]; simp [AigerSeq.evalComb, w]
  have hbit_eq := congrArg (fun v => v.getLsbD j) hslice_eq
  simp only [BitVec.getLsbD_ofNat, decide_eq_true hj_div, Bool.true_and] at hbit_eq
  rw [hdiv2] at hbit_eq
  have hl_bs_len : (((gSeq.evalComb iv).drop 0).take w).length = w := by
    simp [hev_len]; omega
  have hr_bs_len : (((gSeq.evalComb iv).drop w).take w).length = w := by
    simp [hev_len]; omega
  rw [boolListToNat_testBit _ j (by omega), boolListToNat_testBit _ j (by omega)] at hbit_eq
  simp only [List.drop_zero, List.getElem_take, List.getElem_drop] at hbit_eq
  have hcomb_bit : ∀ k (hk : k < 2 * w),
      (gSeq.evalComb iv)[k]'(by rw [hev_len]; exact hk) =
        m.g.evalLit ρ (((m.lhsLits ++ m.rhsLits)[k]'(by
          rw [List.length_append, ← hlen_eq]; dsimp only [w] at hk; omega))) := by
    intro k hk
    subst hblast
    simp only [AigerSeq.evalComb, List.getElem_ofFn, AigerSeq.evalLit]
    have htoAig : ({
        I := m.g.A, L := 0, O := 2 * w, A := m.g.nodes.size,
        latchNext := #[], latchReset := #[],
        outs := (m.lhsLits ++ m.rhsLits).toArray, ands := m.g.nodes } : AigerSeq).toAig =
        m.g := by
      cases m.g; simp [AigerSeq.toAig]
    have hget_out : ((m.lhsLits ++ m.rhsLits).toArray).getD k 0 =
        (m.lhsLits ++ m.rhsLits)[k]'(by
          rw [List.length_append, ← hlen_eq]; dsimp only [w] at hk; omega) := by
      have hk_sz : k < (m.lhsLits ++ m.rhsLits).toArray.size := by
        simp only [List.size_toArray, List.length_append, ← hlen_eq]; dsimp only [w] at hk; omega
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hk_sz]; rfl
    rw [htoAig, hget_out]
    apply evalLit_congr_atoms
    intro n hn1 hnA
    simp [AigerSeq.aigEnv, hn1, hnA, iv, Nat.sub_add_cancel hn1]
  rw [hcomb_bit j (by omega), hcomb_bit (w + j) (by omega),
    List.getElem_append_left hj] at hbit_eq
  have hjr : j < m.rhsLits.length := by omega
  have hr_get : (m.lhsLits ++ m.rhsLits)[w + j]'(by
      rw [List.length_append, ← hlen_eq]; dsimp only [w]; omega) =
      m.rhsLits[j]'hjr := by
    rw [List.getElem_append_right (Nat.le_add_right w j)]
    simp [w]
  rw [hr_get] at hbit_eq
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjr]
  exact hbit_eq

/-- Word-parameterized `T2a` `arisca_check_bytes` reflection theorem (`<= std3`) requiring
only `BVProg.parseWords ws = some e` in the kernel (`< 5 ms`). -/
theorem unsat_of_bvp_arisca_words (ws : List Nat) (e : BVLogicalExpr)
    (har : ∃ gSeq : AigerSeq, blastWordsToAigerMiter ws = some gSeq ∧
      ∃ ga : LeanQbe.T.Examples.Arisca.Aig,
        LeanQbe.T.Examples.Arisca.parseAig ((encodeAigerSeq gSeq).map UInt8.toNat) = some ga ∧
        ariscaCircuitProp 2#32 ga)
    (hparse : BVProg.parseWords ws = some e) :
    e.Unsat := by
  obtain ⟨gSeq, hblast, har'⟩ := har
  exact unsat_of_bvp_arisca_miter ws e gSeq hparse hblast har'

end
end LeanQbe.T.Examples.Cec
