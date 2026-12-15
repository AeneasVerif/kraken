/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.Ref.Aig
public import LeanQbe.T.Examples.Cec.Seq.AigGrind

/-!
# Reusable Sub-AIG Embedding & Guarded Compare-Point Helpers (`Cec.Seq.SubAig`)

Pure-Lean helpers for instantiating a sub-AIG into a larger AIG with custom atom
remapping (`appendSubAig`) and appending guard-conjunction compare points
(`pushGuardedPairs`), with well-formedness and semantic evaluation theorems.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cec.Seq

open LeanQbe.T.Examples.Bitblast.Ref

@[expose] public section

private theorem two_mul_le_lt {a b c : Nat} (hab : a ≤ b) (hbc : 2 * b < c) : 2 * a < c :=
  Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 2 hab) hbc

private theorem bool_ite_not_eq_xor (a b : Bool) : (if b then !a else a) = (a ^^ b) := by
  cases a <;> cases b <;> rfl

private theorem add_two_mul_succ (a b : Nat) : a + 1 + 1 + 2 * b = a + 2 * (b + 1) := by
  rw [Nat.mul_succ, Nat.add_comm (2 * b) 2, ← Nat.add_assoc]

private theorem pushNode_out_lt {g : Aig} {lhs rhs : UInt32}
    (hb : 2 * (g.A + 1 + g.nodes.size) < 4294967296) :
    ((g.pushNode lhs rhs).2 >>> 1).toNat <
      (g.pushNode lhs rhs).1.A + 1 + (g.pushNode lhs rhs).1.nodes.size := by
  rw [AigGrind.aig_pushNode_out_lsr1 _ _ _ hb, AigGrind.aig_pushNode_A,
    AigGrind.aig_pushNode_nodes_size, ← Nat.add_assoc]; exact Nat.lt_succ_self _

private theorem pushPair_bounds {g : Aig} (guardLit lhs rhs : UInt32) {n : Nat}
    (hb : 2 * (g.A + 1 + g.nodes.size + 2 * (n + 1)) < 4294967296) :
    let g1 := (g.pushNode guardLit lhs).1; let g2 := (g1.pushNode guardLit rhs).1
    2 * (g.A + 1 + g.nodes.size) < 4294967296 ∧ 2 * (g1.A + 1 + g1.nodes.size) < 4294967296 ∧
    2 * (g2.A + 1 + g2.nodes.size + 2 * n) < 4294967296 := by
  have h1 := AigGrind.aig_pushNode_nodes_size g guardLit lhs
  have h2 := AigGrind.aig_pushNode_nodes_size (g.pushNode guardLit lhs).1 guardLit rhs
  refine ⟨two_mul_le_lt (Nat.le_add_right _ _) hb, ?_, ?_⟩
  · show 2 * (g.A + 1 + (g.pushNode guardLit lhs).1.nodes.size) < 4294967296
    rw [h1, ← Nat.add_assoc]; exact two_mul_le_lt (Nat.add_le_add_left
      (Nat.le_trans (Nat.le_succ 1) (Nat.le_mul_of_pos_right 2 (Nat.succ_pos _))) _) hb
  · show 2 * (g.A + 1 + ((g.pushNode guardLit lhs).1.pushNode guardLit rhs).1.nodes.size +
      2 * n) < 4294967296
    rw [h2, h1, Nat.add_assoc (g.A + 1), add_two_mul_succ, ← Nat.add_assoc (g.A + 1)]; exact hb

private theorem lift_pairs_wf {g g' : Aig} (hExt : g ≤ g') {hd : UInt32 × UInt32}
    {tl : List (UInt32 × UInt32)} (hpWf : ∀ p ∈ hd :: tl,
      (p.1 >>> 1).toNat < g.A + 1 + g.nodes.size ∧ (p.2 >>> 1).toNat < g.A + 1 + g.nodes.size) :
    ∀ p ∈ tl, (p.1 >>> 1).toNat < g'.A + 1 + g'.nodes.size ∧
      (p.2 >>> 1).toNat < g'.A + 1 + g'.nodes.size := fun p hp =>
  let h := hpWf p (List.mem_cons_of_mem hd hp)
  ⟨AigGrind.aig_extends_lit_lt hExt h.1, AigGrind.aig_extends_lit_lt hExt h.2⟩

/-! ## 1. Literal & Push-Node Helpers -/

theorem u32_and_one_cases (l : UInt32) : (l &&& 1) = 0 ∨ (l &&& 1) = 1 :=
  AigGrind.u32_and_one_cases l
theorem lsr1_u32_two_mul_lt {k N : Nat} (hk : k < N) (hbound : 2 * N < 4294967296) :
    ((UInt32.ofNat (2 * k)) >>> 1).toNat = k :=
  AigGrind.u32_ofNat_two_mul_lsr1 k (two_mul_le_lt (Nat.le_of_lt hk) hbound)
theorem lsr1_xor_one_eq (b : UInt32) : ((b ^^^ 1) >>> 1).toNat = (b >>> 1).toNat :=
  AigGrind.u32_lsr1_xor1 b
theorem pushNode_out_lsr1 {g : Aig} {lhs rhs : UInt32}
    (hb : 2 * (g.A + 1 + g.nodes.size) < 4294967296) :
    ((g.pushNode lhs rhs).2 >>> 1).toNat = g.A + 1 + g.nodes.size :=
  AigGrind.aig_pushNode_out_lsr1 g lhs rhs hb
theorem evalLit_xor_and_one (g : Aig) (ρ : Nat → Bool) (base l : UInt32) :
    g.evalLit ρ (base ^^^ (l &&& 1)) = ((g.evalLit ρ base) ^^ ((l &&& 1) != 0)) := by
  rw [AigGrind.evalLit_xor_and_one]; exact bool_ite_not_eq_xor _ _
theorem evalLit_congr_atoms {g : Aig} {ρ1 ρ2 : Nat → Bool}
    (h : ∀ n, 1 ≤ n → n ≤ g.A → ρ1 n = ρ2 n) (l : UInt32) :
    g.evalLit ρ1 l = g.evalLit ρ2 l := AigGrind.evalLit_congr_atoms h l
theorem eval_atom_two_mul {g : Aig} (ρ : Nat → Bool) {k : Nat}
    (h1 : 1 ≤ k) (hk : k ≤ g.A) (hb : 2 * (g.A + 1) < 4294967296) :
    g.evalLit ρ (UInt32.ofNat (2 * k)) = ρ k :=
  AigGrind.evalLit_atom_two_mul g ρ h1 hk (two_mul_le_lt (Nat.le_succ_of_le hk) hb)

/-! ## 2. Sub-AIG Embedding (`appendSubAig`) -/

/-- Remap a literal `l` from a sub-AIG of `subA` atoms into a host AIG with `baseA` atoms,
starting at gate offset `baseN`, substituting sub-atoms `1..subA` via `atomLits`. -/
def remapSubLit (subA baseA baseN : Nat) (atomLits : Nat → UInt32) (l : UInt32) : UInt32 :=
  let n := (l >>> 1).toNat
  let base : UInt32 :=
    if n = 0 then 0 else if n ≤ subA then atomLits n
    else UInt32.ofNat (2 * (baseA + 1 + baseN + (n - (subA + 1))))
  base ^^^ (l &&& 1)

private theorem lsr1_remapSubLit_lt {subA baseA baseN k bound : Nat} {atomLits : Nat → UInt32}
    (hAtoms : ∀ n, 1 ≤ n → n ≤ subA → (atomLits n >>> 1).toNat < baseA + 1 + baseN)
    {l : UInt32} (hl : (l >>> 1).toNat < subA + 1 + k)
    (hbound : 2 * (baseA + 1 + baseN + k) < 4294967296) (hk : baseA + 1 + baseN + k ≤ bound) :
    ((remapSubLit subA baseA baseN atomLits l) >>> 1).toNat < bound := by
  dsimp only [remapSubLit]; rw [AigGrind.u32_xor_and1_lsr1]; split
  · rw [AigGrind.u32_zero_lsr1]
    exact Nat.lt_of_lt_of_le (Nat.add_pos_left (Nat.add_pos_left (Nat.succ_pos baseA) baseN) k) hk
  · next hnz =>
    split
    · next hle =>
      exact Nat.lt_of_lt_of_le (hAtoms _ (Nat.pos_of_ne_zero hnz) hle)
        (Nat.le_trans (Nat.le_add_right _ k) hk)
    · next hgt =>
      have hlt : baseA + 1 + baseN + ((l >>> 1).toNat - (subA + 1)) < baseA + 1 + baseN + k :=
        Nat.add_lt_add_left (Nat.sub_lt_left_of_lt_add (Nat.lt_of_not_ge hgt) hl) _
      rw [lsr1_u32_two_mul_lt hlt hbound]; exact Nat.lt_of_lt_of_le hlt hk

/-- Append the first `k` gates of `sub` onto `g` starting at `baseN = g.nodes.size`. -/
def appendSubAigAux (g sub : Aig) (atomLits : Nat → UInt32) (baseN : Nat) : Nat → Aig
  | 0 => g
  | k + 1 =>
    let gPrev := appendSubAigAux g sub atomLits baseN k
    if h : k < sub.nodes.size then
      let gate := sub.nodes[k]'h
      (gPrev.pushNode (remapSubLit sub.A g.A baseN atomLits gate.1)
        (remapSubLit sub.A g.A baseN atomLits gate.2)).1
    else gPrev

/-- Append all gates of `sub` onto `g`, returning the extended AIG and literal remapper. -/
def appendSubAig (g sub : Aig) (atomLits : Nat → UInt32) : Aig × (UInt32 → UInt32) :=
  (appendSubAigAux g sub atomLits g.nodes.size sub.nodes.size,
   remapSubLit sub.A g.A g.nodes.size atomLits)

private theorem appendSubAigAux_A (g sub : Aig) (atomLits : Nat → UInt32) (baseN k : Nat) :
    (appendSubAigAux g sub atomLits baseN k).A = g.A := by
  induction k with | zero => rfl | succ _ ih => dsimp only [appendSubAigAux]; split <;> exact ih
private theorem appendSubAigAux_size (g sub : Aig) (atomLits : Nat → UInt32)
    {k : Nat} (hk : k ≤ sub.nodes.size) :
    (appendSubAigAux g sub atomLits g.nodes.size k).nodes.size = g.nodes.size + k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hk' : k < sub.nodes.size := hk
    simp only [appendSubAigAux, hk', ↓reduceDIte, AigGrind.aig_pushNode_nodes_size,
      ih (Nat.le_of_lt hk'), Nat.add_assoc]
private theorem appendSubAigAux_extends (g sub : Aig) (atomLits : Nat → UInt32) (baseN k : Nat) :
    g ≤ appendSubAigAux g sub atomLits baseN k := by
  induction k with
  | zero => exact Aig.extends_rfl g
  | succ _ ih =>
    dsimp only [appendSubAigAux]; split
    · exact Aig.extends_trans ih (Aig.pushNode_extends _ _ _)
    · exact ih
private theorem appendSubAigAux_step_extends (g sub : Aig) (atomLits : Nat → UInt32)
    (baseN k : Nat) :
    appendSubAigAux g sub atomLits baseN k ≤ appendSubAigAux g sub atomLits baseN (k + 1) := by
  dsimp only [appendSubAigAux]; split
  · exact Aig.pushNode_extends _ _ _
  · exact Aig.extends_rfl _

private theorem appendSubAigAux_remap_lt {g sub : Aig} {atomLits : Nat → UInt32}
    (hAtoms : ∀ n, 1 ≤ n → n ≤ sub.A → (atomLits n >>> 1).toNat < g.A + 1 + g.nodes.size)
    (hbound : 2 * (g.A + 1 + g.nodes.size + sub.nodes.size) < 4294967296)
    {k : Nat} (hk : k ≤ sub.nodes.size) {l : UInt32} (hl : (l >>> 1).toNat < sub.A + 1 + k) :
    (remapSubLit sub.A g.A g.nodes.size atomLits l >>> 1).toNat <
      (appendSubAigAux g sub atomLits g.nodes.size k).A + 1 +
      (appendSubAigAux g sub atomLits g.nodes.size k).nodes.size := by
  rw [appendSubAigAux_A, appendSubAigAux_size g sub atomLits hk]
  exact lsr1_remapSubLit_lt hAtoms hl (two_mul_le_lt (Nat.add_le_add_left hk _) hbound)
    (Nat.le_of_eq (Nat.add_assoc _ _ _))

private theorem appendSubAigAux_wf {g sub : Aig} (hg : g.Wf) (hsub : sub.Wf)
    {atomLits : Nat → UInt32}
    (hAtoms : ∀ n, 1 ≤ n → n ≤ sub.A → (atomLits n >>> 1).toNat < g.A + 1 + g.nodes.size)
    (hbound : 2 * (g.A + 1 + g.nodes.size + sub.nodes.size) < 4294967296)
    {k : Nat} (hk : k ≤ sub.nodes.size) : (appendSubAigAux g sub atomLits g.nodes.size k).Wf := by
  induction k with
  | zero => exact hg
  | succ k ih =>
    have hk' : k < sub.nodes.size := hk; have hle := Nat.le_of_lt hk'; have hgate := hsub k hk'
    simp only [appendSubAigAux, hk', ↓reduceDIte]
    exact Aig.pushNode_wf (ih hle) (appendSubAigAux_remap_lt hAtoms hbound hle hgate.1)
      (appendSubAigAux_remap_lt hAtoms hbound hle hgate.2)

private theorem evalLit_remapSubLit_eval {g sub : Aig} (hg : g.Wf) (hsub : sub.Wf)
    (ρ : Nat → Bool) {atomLits : Nat → UInt32}
    (hAtoms : ∀ n, 1 ≤ n → n ≤ sub.A → (atomLits n >>> 1).toNat < g.A + 1 + g.nodes.size)
    (hbound : 2 * (g.A + 1 + g.nodes.size + sub.nodes.size) < 4294967296)
    (k : Nat) (hk : k ≤ sub.nodes.size) :
    let gK := appendSubAigAux g sub atomLits g.nodes.size k
    let ρSub : Nat → Bool := fun n =>
      if 1 ≤ n ∧ n ≤ sub.A then g.evalLit ρ (atomLits n) else false
    ∀ l : UInt32, (l >>> 1).toNat < sub.A + 1 + k →
      gK.evalLit ρ (remapSubLit sub.A g.A g.nodes.size atomLits l) = sub.evalLit ρSub l := by
  induction k with
  | zero =>
    intro g0 ρSub l hl
    change g.evalLit ρ (remapSubLit sub.A g.A g.nodes.size atomLits l) = sub.evalLit ρSub l
    dsimp only [remapSubLit]; rw [evalLit_xor_and_one]; split
    · next hz =>
      rw [Aig.evalLit_zero, Bool.false_xor]; unfold Aig.evalLit
      rw [hz, Aig.evalNode_zero]; cases ((l &&& 1) != 0) <;> rfl
    · next hnz =>
      have hle : (l >>> 1).toNat ≤ sub.A := Nat.le_of_lt_succ hl
      have hge : 1 ≤ (l >>> 1).toNat := Nat.pos_of_ne_zero hnz
      simp only [hle, ↓reduceIte]; conv => rhs; unfold Aig.evalLit
      rw [Aig.evalNode_atom sub ρSub hge hle]
      simp only [ρSub, hge, hle, and_self, ↓reduceIte, ← bool_ite_not_eq_xor]
  | succ k ih =>
    intro gSucc ρSub l hl
    have hkLt : k < sub.nodes.size := hk; have hkLe := Nat.le_of_lt hkLt
    have ihK := ih hkLe; dsimp only at ihK
    let gK := appendSubAigAux g sub atomLits g.nodes.size k
    let f := remapSubLit sub.A g.A g.nodes.size atomLits
    by_cases hlt : (l >>> 1).toNat < sub.A + 1 + k
    · rw [Aig.evalLit_extend_node (appendSubAigAux_step_extends g sub atomLits g.nodes.size k)
        (appendSubAigAux_remap_lt hAtoms hbound hkLe hlt)]; exact ihK l hlt
    · have heq : (l >>> 1).toNat = sub.A + 1 + k :=
        Nat.le_antisymm (Nat.le_of_lt_succ hl) (Nat.le_of_not_lt hlt)
      have hgate := hsub k hkLt; let gt := sub.nodes[k]'hkLt
      have hSzK := appendSubAigAux_size g sub atomLits hkLe
      have hAK := appendSubAigAux_A g sub atomLits g.nodes.size k
      have hPush := Aig.pushNode_evalLit (appendSubAigAux_wf hg hsub hAtoms hbound hkLe) ρ
        (appendSubAigAux_remap_lt hAtoms hbound hkLe hgate.1)
        (appendSubAigAux_remap_lt hAtoms hbound hkLe hgate.2) (by
          rw [hAK, hSzK, ← Nat.add_assoc]; exact two_mul_le_lt (Nat.add_le_add_left hkLe _) hbound)
      have hGateNode : gSucc = (gK.pushNode (f gt.1) (f gt.2)).1 := by
        simp only [gSucc, appendSubAigAux, hkLt, ↓reduceDIte, gK, f, gt]
      have hPushOut : (gK.pushNode (f gt.1) (f gt.2)).2 =
          UInt32.ofNat (2 * (g.A + 1 + g.nodes.size + k)) := by
        dsimp only [Aig.pushNode]; rw [hAK, hSzK, ← Nat.add_assoc]
      have hRemap : f l = (UInt32.ofNat (2 * (g.A + 1 + g.nodes.size + k))) ^^^ (l &&& 1) := by
        dsimp only [f, remapSubLit]
        have hnz : sub.A + 1 + k ≠ 0 := Nat.ne_of_gt (Nat.add_pos_left (Nat.succ_pos sub.A) k)
        have hng : ¬ sub.A + 1 + k ≤ sub.A :=
          Nat.not_le_of_gt (Nat.lt_of_lt_of_le (Nat.lt_succ_self sub.A) (Nat.le_add_right _ k))
        simp only [heq, hnz, hng, ↓reduceIte, Nat.add_sub_cancel_left]
      change gSucc.evalLit ρ (f l) = sub.evalLit ρSub l
      rw [hRemap, evalLit_xor_and_one, ← hPushOut, hGateNode, hPush, ihK _ hgate.1, ihK _ hgate.2]
      conv => rhs; unfold Aig.evalLit
      rw [heq, Aig.evalNode_gate hsub ρSub hkLt, ← bool_ite_not_eq_xor]

theorem appendSubAig_wf {g sub : Aig} (hg : g.Wf) (hsub : sub.Wf) {atomLits : Nat → UInt32}
    (hAtoms : ∀ n, 1 ≤ n → n ≤ sub.A → (atomLits n >>> 1).toNat < g.A + 1 + g.nodes.size)
    (hbound : 2 * (g.A + 1 + g.nodes.size + sub.nodes.size) < 4294967296) :
    (appendSubAig g sub atomLits).1.Wf := appendSubAigAux_wf hg hsub hAtoms hbound (Nat.le_refl _)
theorem appendSubAig_A (g sub : Aig) (atomLits : Nat → UInt32) :
    (appendSubAig g sub atomLits).1.A = g.A :=
  appendSubAigAux_A g sub atomLits g.nodes.size sub.nodes.size
theorem appendSubAig_size (g sub : Aig) (atomLits : Nat → UInt32) :
    (appendSubAig g sub atomLits).1.nodes.size = g.nodes.size + sub.nodes.size :=
  appendSubAigAux_size g sub atomLits (Nat.le_refl _)
theorem appendSubAig_extends (g sub : Aig) (atomLits : Nat → UInt32) :
    g ≤ (appendSubAig g sub atomLits).1 :=
  appendSubAigAux_extends g sub atomLits g.nodes.size sub.nodes.size
theorem appendSubAig_remap_lt {g sub : Aig} {atomLits : Nat → UInt32}
    (hAtoms : ∀ n, 1 ≤ n → n ≤ sub.A → (atomLits n >>> 1).toNat < g.A + 1 + g.nodes.size)
    (hbound : 2 * (g.A + 1 + g.nodes.size + sub.nodes.size) < 4294967296)
    {l : UInt32} (hl : (l >>> 1).toNat < sub.A + 1 + sub.nodes.size) :
    (((appendSubAig g sub atomLits).2 l) >>> 1).toNat <
      (appendSubAig g sub atomLits).1.A + 1 + (appendSubAig g sub atomLits).1.nodes.size :=
  appendSubAigAux_remap_lt hAtoms hbound (Nat.le_refl _) hl
theorem appendSubAig_evalLit {g sub : Aig} (hg : g.Wf) (hsub : sub.Wf)
    (ρ : Nat → Bool) {atomLits : Nat → UInt32}
    (hAtoms : ∀ n, 1 ≤ n → n ≤ sub.A → (atomLits n >>> 1).toNat < g.A + 1 + g.nodes.size)
    (hbound : 2 * (g.A + 1 + g.nodes.size + sub.nodes.size) < 4294967296)
    {l : UInt32} (hl : (l >>> 1).toNat < sub.A + 1 + sub.nodes.size) :
    let res := appendSubAig g sub atomLits
    let ρSub : Nat → Bool := fun n =>
      if 1 ≤ n ∧ n ≤ sub.A then g.evalLit ρ (atomLits n) else false
    res.1.evalLit ρ (res.2 l) = sub.evalLit ρSub l :=
  evalLit_remapSubLit_eval hg hsub ρ hAtoms hbound sub.nodes.size (Nat.le_refl _) l hl

/-! ## 3. Guarded Compare-Point Conjunctions (`pushGuardedPairs`) -/

/-- Push a list of guarded compare-point pairs `(guardLit && lhs, guardLit && rhs)` onto
an AIG, accumulating `(g_final, comparePairs)`. -/
def pushGuardedPairs (g : Aig) (guardLit : UInt32) :
    List (UInt32 × UInt32) → Aig × List (UInt32 × UInt32)
  | [] => (g, [])
  | (lhs, rhs) :: rest =>
    let (g1, litL) := g.pushNode guardLit lhs
    let (g2, litR) := g1.pushNode guardLit rhs
    let (g3, tail) := pushGuardedPairs g2 guardLit rest
    (g3, (litL, litR) :: tail)

theorem pushGuardedPairs_A (g : Aig) (guardLit : UInt32) (pairs : List (UInt32 × UInt32)) :
    (pushGuardedPairs g guardLit pairs).1.A = g.A := by
  induction pairs generalizing g with
  | nil => rfl | cons _ _ ih => dsimp only [pushGuardedPairs]; rw [ih]; rfl
theorem pushGuardedPairs_size (g : Aig) (guardLit : UInt32) (pairs : List (UInt32 × UInt32)) :
    (pushGuardedPairs g guardLit pairs).1.nodes.size = g.nodes.size + 2 * pairs.length := by
  induction pairs generalizing g with
  | nil => exact (Nat.add_zero _).symm
  | cons _ _ ih =>
    dsimp only [pushGuardedPairs, List.length_cons]
    rw [ih, AigGrind.aig_pushNode_nodes_size, AigGrind.aig_pushNode_nodes_size]
    exact add_two_mul_succ _ _
theorem pushGuardedPairs_extends (g : Aig) (guardLit : UInt32) (pairs : List (UInt32 × UInt32)) :
    g ≤ (pushGuardedPairs g guardLit pairs).1 := by
  induction pairs generalizing g with
  | nil => exact Aig.extends_rfl g
  | cons p rest ih =>
    rcases p with ⟨lhs, rhs⟩; dsimp only [pushGuardedPairs]
    exact Aig.extends_trans (Aig.extends_trans
      (Aig.pushNode_extends g guardLit lhs) (Aig.pushNode_extends _ guardLit rhs)) (ih _)
theorem pushGuardedPairs_wf {g : Aig} (hwf : g.Wf) {guardLit : UInt32}
    (hgLit : (guardLit >>> 1).toNat < g.A + 1 + g.nodes.size) {pairs : List (UInt32 × UInt32)}
    (hpWf : ∀ p ∈ pairs,
      (p.1 >>> 1).toNat < g.A + 1 + g.nodes.size ∧ (p.2 >>> 1).toNat < g.A + 1 + g.nodes.size) :
    (pushGuardedPairs g guardLit pairs).1.Wf := by
  induction pairs generalizing g with
  | nil => exact hwf
  | cons p rest ih =>
    have hHead := hpWf p List.mem_cons_self; dsimp only [pushGuardedPairs]
    have h01 := Aig.pushNode_extends g guardLit p.1
    have h02 := Aig.extends_trans h01 (Aig.pushNode_extends _ guardLit p.2)
    have hwf2 := Aig.pushNode_wf (Aig.pushNode_wf hwf hgLit hHead.1)
      (AigGrind.aig_extends_lit_lt h01 hgLit) (AigGrind.aig_extends_lit_lt h01 hHead.2)
    exact ih hwf2 (AigGrind.aig_extends_lit_lt h02 hgLit) (lift_pairs_wf h02 hpWf)
theorem pushGuardedPairs_outs_lt {g : Aig} {guardLit : UInt32} {pairs : List (UInt32 × UInt32)}
    (hpWf : ∀ p ∈ pairs,
      (p.1 >>> 1).toNat < g.A + 1 + g.nodes.size ∧ (p.2 >>> 1).toNat < g.A + 1 + g.nodes.size)
    (hgLit : (guardLit >>> 1).toNat < g.A + 1 + g.nodes.size)
    (hbound : 2 * (g.A + 1 + g.nodes.size + 2 * pairs.length) < 4294967296)
    {q : UInt32 × UInt32} (hq : q ∈ (pushGuardedPairs g guardLit pairs).2) :
    (q.1 >>> 1).toNat < (pushGuardedPairs g guardLit pairs).1.A + 1 +
      (pushGuardedPairs g guardLit pairs).1.nodes.size ∧
    (q.2 >>> 1).toNat < (pushGuardedPairs g guardLit pairs).1.A + 1 +
      (pushGuardedPairs g guardLit pairs).1.nodes.size := by
  induction pairs generalizing g with
  | nil => cases hq
  | cons hd tl ih =>
    dsimp only [pushGuardedPairs] at hq ⊢; dsimp only [List.length_cons] at hbound
    have ⟨hb0, hb1, hb2⟩ := pushPair_bounds guardLit hd.1 hd.2 hbound
    have h01 := Aig.pushNode_extends g guardLit hd.1
    have h12 := Aig.pushNode_extends (g.pushNode guardLit hd.1).1 guardLit hd.2
    have h02 := Aig.extends_trans h01 h12
    have hExt := pushGuardedPairs_extends ((g.pushNode guardLit hd.1).1.pushNode guardLit hd.2).1
      guardLit tl
    rcases List.mem_cons.mp hq with rfl | hqTl
    · exact ⟨AigGrind.aig_extends_lit_lt (Aig.extends_trans h12 hExt) (pushNode_out_lt hb0),
             AigGrind.aig_extends_lit_lt hExt (pushNode_out_lt hb1)⟩
    · exact ih (lift_pairs_wf h02 hpWf) (AigGrind.aig_extends_lit_lt h02 hgLit) hb2 hqTl
theorem pushGuardedPairs_spec {g : Aig} (hwf : g.Wf) (ρ : Nat → Bool) {guardLit : UInt32}
    (hgLit : (guardLit >>> 1).toNat < g.A + 1 + g.nodes.size) {pairs : List (UInt32 × UInt32)}
    (hpWf : ∀ p ∈ pairs,
      (p.1 >>> 1).toNat < g.A + 1 + g.nodes.size ∧ (p.2 >>> 1).toNat < g.A + 1 + g.nodes.size)
    (hbound : 2 * (g.A + 1 + g.nodes.size + 2 * pairs.length) < 4294967296) :
    (∀ p ∈ pairs, ∃ q ∈ (pushGuardedPairs g guardLit pairs).2,
      (pushGuardedPairs g guardLit pairs).1.evalLit ρ q.1 =
        (g.evalLit ρ guardLit && g.evalLit ρ p.1) ∧
      (pushGuardedPairs g guardLit pairs).1.evalLit ρ q.2 =
        (g.evalLit ρ guardLit && g.evalLit ρ p.2)) ∧
    (∀ q ∈ (pushGuardedPairs g guardLit pairs).2, ∃ p ∈ pairs,
      (pushGuardedPairs g guardLit pairs).1.evalLit ρ q.1 =
        (g.evalLit ρ guardLit && g.evalLit ρ p.1) ∧
      (pushGuardedPairs g guardLit pairs).1.evalLit ρ q.2 =
        (g.evalLit ρ guardLit && g.evalLit ρ p.2)) := by
  induction pairs generalizing g with
  | nil => exact ⟨(by intro _ h; cases h), (by intro _ h; cases h)⟩
  | cons head rest ih =>
    rcases head with ⟨lhs, rhs⟩; have hHead := hpWf (lhs, rhs) List.mem_cons_self
    dsimp only [List.length_cons] at hbound; dsimp only [pushGuardedPairs]
    have ⟨hb0, hb1, hb2⟩ := pushPair_bounds guardLit lhs rhs hbound
    let g1 := (g.pushNode guardLit lhs).1; let g2 := (g1.pushNode guardLit rhs).1
    have h01 : g ≤ g1 := Aig.pushNode_extends g guardLit lhs
    have h12 : g1 ≤ g2 := Aig.pushNode_extends g1 guardLit rhs
    have h02 := Aig.extends_trans h01 h12; have h23 := pushGuardedPairs_extends g2 guardLit rest
    have hwf1 : g1.Wf := Aig.pushNode_wf hwf hgLit hHead.1
    have hwf2 : g2.Wf := Aig.pushNode_wf hwf1
      (AigGrind.aig_extends_lit_lt h01 hgLit) (AigGrind.aig_extends_lit_lt h01 hHead.2)
    have ihRes := ih (g := g2) hwf2 (AigGrind.aig_extends_lit_lt h02 hgLit)
      (lift_pairs_wf h02 hpWf) hb2
    have hEv1 : (pushGuardedPairs g2 guardLit rest).1.evalLit ρ (g.pushNode guardLit lhs).2 =
        (g.evalLit ρ guardLit && g.evalLit ρ lhs) := by
      rw [Aig.evalLit_extend_node (Aig.extends_trans h12 h23) (pushNode_out_lt hb0)]
      exact Aig.pushNode_evalLit hwf ρ hgLit hHead.1 hb0
    have hEv2 : (pushGuardedPairs g2 guardLit rest).1.evalLit ρ (g1.pushNode guardLit rhs).2 =
        (g.evalLit ρ guardLit && g.evalLit ρ rhs) := by
      rw [Aig.evalLit_extend_node h23 (pushNode_out_lt hb1),
        Aig.pushNode_evalLit hwf1 ρ (AigGrind.aig_extends_lit_lt h01 hgLit)
          (AigGrind.aig_extends_lit_lt h01 hHead.2) hb1,
        Aig.evalLit_extend_node h01 hgLit, Aig.evalLit_extend_node h01 hHead.2]
    have hLift {p q : UInt32 × UInt32} (hpw : (p.1 >>> 1).toNat < g.A + 1 + g.nodes.size ∧
        (p.2 >>> 1).toNat < g.A + 1 + g.nodes.size)
        (hq : (pushGuardedPairs g2 guardLit rest).1.evalLit ρ q.1 =
            (g2.evalLit ρ guardLit && g2.evalLit ρ p.1) ∧
          (pushGuardedPairs g2 guardLit rest).1.evalLit ρ q.2 =
            (g2.evalLit ρ guardLit && g2.evalLit ρ p.2)) := by
      rw [Aig.evalLit_extend_node h02 hgLit, Aig.evalLit_extend_node h02 hpw.1,
        Aig.evalLit_extend_node h02 hpw.2] at hq; exact hq
    refine ⟨fun p hp => ?_, fun q hq => ?_⟩
    · rcases List.mem_cons.mp hp with rfl | hpRest
      · exact ⟨_, List.mem_cons_self, hEv1, hEv2⟩
      · rcases ihRes.1 p hpRest with ⟨q, hqMem, hqEq⟩
        exact ⟨q, List.mem_cons_of_mem _ hqMem, hLift (hpWf p hp) hqEq⟩
    · rcases List.mem_cons.mp hq with rfl | hqRest
      · exact ⟨(lhs, rhs), List.mem_cons_self, hEv1, hEv2⟩
      · rcases ihRes.2 q hqRest with ⟨p, hpMem, hpEq⟩
        exact ⟨p, List.mem_cons_of_mem _ hpMem, hLift (hpWf p (List.mem_cons_of_mem _ hpMem)) hpEq⟩

end
end LeanQbe.T.Examples.Cec.Seq

namespace LeanQbe.T.Examples.Cec.Seq.AigGrind
open LeanQbe.T.Examples.Cec.Seq
attribute [scoped grind =] appendSubAig_A appendSubAig_size pushGuardedPairs_A pushGuardedPairs_size
attribute [scoped grind .] appendSubAig_extends appendSubAig_wf appendSubAig_remap_lt
  pushGuardedPairs_extends pushGuardedPairs_wf pushGuardedPairs_outs_lt
end LeanQbe.T.Examples.Cec.Seq.AigGrind
