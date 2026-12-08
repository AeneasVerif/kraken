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
open scoped LeanQbe.T.Examples.Cec.Seq.AigGrind

@[expose] public section

/-! ## 1. Literal & Push-Node Helpers -/

theorem u32_and_one_cases (l : UInt32) : (l &&& 1) = 0 ∨ (l &&& 1) = 1 :=
  AigGrind.u32_and_one_cases l

theorem lsr1_u32_two_mul_lt {k N : Nat} (hk : k < N)
    (hbound : 2 * N < 4294967296) :
    ((UInt32.ofNat (2 * k)) >>> 1).toNat = k :=
  AigGrind.u32_ofNat_two_mul_lsr1 k (by omega)

theorem lsr1_xor_one_eq (b : UInt32) : ((b ^^^ 1) >>> 1).toNat = (b >>> 1).toNat :=
  AigGrind.u32_lsr1_xor1 b

theorem pushNode_out_lsr1 {g : Aig} {lhs rhs : UInt32}
    (hb : 2 * (g.A + 1 + g.nodes.size) < 4294967296) :
    ((g.pushNode lhs rhs).2 >>> 1).toNat = g.A + 1 + g.nodes.size :=
  AigGrind.aig_pushNode_out_lsr1 g lhs rhs hb

theorem evalLit_xor_and_one (g : Aig) (ρ : Nat → Bool) (base l : UInt32) :
    g.evalLit ρ (base ^^^ (l &&& 1)) =
      ((g.evalLit ρ base) ^^ ((l &&& 1) != 0)) := by
  rw [AigGrind.evalLit_xor_and_one]; cases ((l &&& 1) != 0) <;> simp

theorem evalLit_congr_atoms {g : Aig} {ρ1 ρ2 : Nat → Bool}
    (h : ∀ n, 1 ≤ n → n ≤ g.A → ρ1 n = ρ2 n) (l : UInt32) :
    g.evalLit ρ1 l = g.evalLit ρ2 l :=
  AigGrind.evalLit_congr_atoms h l

theorem eval_atom_two_mul {g : Aig} (ρ : Nat → Bool) {k : Nat}
    (h1 : 1 ≤ k) (hk : k ≤ g.A) (hb : 2 * (g.A + 1) < 4294967296) :
    g.evalLit ρ (UInt32.ofNat (2 * k)) = ρ k :=
  AigGrind.evalLit_atom_two_mul g ρ h1 hk (by omega)

/-! ## 2. Sub-AIG Embedding (`appendSubAig`) -/

/-- Remap a literal `l` from a sub-AIG of `subA` atoms into a host AIG with `baseA` atoms,
starting at gate offset `baseN`, substituting sub-atoms `1..subA` via `atomLits`. -/
def remapSubLit (subA baseA baseN : Nat) (atomLits : Nat → UInt32) (l : UInt32) : UInt32 :=
  let n := (l >>> 1).toNat
  let neg := l &&& 1
  let base : UInt32 :=
    if n = 0 then 0
    else if n ≤ subA then atomLits n
    else UInt32.ofNat (2 * (baseA + 1 + baseN + (n - (subA + 1))))
  base ^^^ neg

private theorem lsr1_remapSubLit_lt {subA baseA baseN k bound : Nat}
    {atomLits : Nat → UInt32}
    (hAtoms : ∀ n, 1 ≤ n → n ≤ subA → (atomLits n >>> 1).toNat < baseA + 1 + baseN)
    {l : UInt32} (hl : (l >>> 1).toNat < subA + 1 + k)
    (hbound : 2 * (baseA + 1 + baseN + k) < 4294967296)
    (hk : baseA + 1 + baseN + k ≤ bound) :
    ((remapSubLit subA baseA baseN atomLits l) >>> 1).toNat < bound := by
  dsimp only [remapSubLit]
  rw [AigGrind.u32_xor_and1_lsr1]
  split
  · aig_step_grind
  · split
    · exact Nat.lt_of_lt_of_le (hAtoms _ (by omega) ‹_›) (by omega)
    · rw [lsr1_u32_two_mul_lt (N := baseA + 1 + baseN + k) (by omega) hbound]; omega

/-- Append the first `k` gates of `sub` onto `g` starting at `baseN = g.nodes.size`. -/
def appendSubAigAux (g sub : Aig) (atomLits : Nat → UInt32) (baseN : Nat) : Nat → Aig
  | 0 => g
  | k + 1 =>
    let gPrev := appendSubAigAux g sub atomLits baseN k
    if h : k < sub.nodes.size then
      let gate := sub.nodes[k]'h
      let l1 := remapSubLit sub.A g.A baseN atomLits gate.1
      let l2 := remapSubLit sub.A g.A baseN atomLits gate.2
      (gPrev.pushNode l1 l2).1
    else gPrev

/-- Append all gates of `sub` onto `g`, returning the extended AIG and literal remapper. -/
def appendSubAig (g sub : Aig) (atomLits : Nat → UInt32) : Aig × (UInt32 → UInt32) :=
  (appendSubAigAux g sub atomLits g.nodes.size sub.nodes.size,
   remapSubLit sub.A g.A g.nodes.size atomLits)

private theorem appendSubAigAux_A (g sub : Aig) (atomLits : Nat → UInt32)
    (baseN k : Nat) :
    (appendSubAigAux g sub atomLits baseN k).A = g.A := by
  induction k with
  | zero => rfl
  | succ k ih => dsimp only [appendSubAigAux]; split <;> aig_step_grind

private theorem appendSubAigAux_size (g sub : Aig) (atomLits : Nat → UInt32)
    {k : Nat} (hk : k ≤ sub.nodes.size) :
    (appendSubAigAux g sub atomLits g.nodes.size k).nodes.size = g.nodes.size + k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hk' : k < sub.nodes.size := hk
    simp only [appendSubAigAux, hk', ↓reduceDIte, Aig.pushNode, Array.size_push,
      ih (Nat.le_of_lt hk')]; omega

private theorem appendSubAigAux_extends (g sub : Aig) (atomLits : Nat → UInt32)
    (baseN k : Nat) :
    g ≤ appendSubAigAux g sub atomLits baseN k := by
  induction k with
  | zero => exact Aig.extends_rfl g
  | succ k ih => dsimp only [appendSubAigAux]; split <;> aig_step_grind

private theorem appendSubAigAux_step_extends (g sub : Aig) (atomLits : Nat → UInt32)
    (baseN k : Nat) :
    appendSubAigAux g sub atomLits baseN k ≤
      appendSubAigAux g sub atomLits baseN (k + 1) := by
  dsimp only [appendSubAigAux]; split <;> aig_step_grind

private theorem appendSubAigAux_wf {g sub : Aig} (hg : g.Wf) (hsub : sub.Wf)
    {atomLits : Nat → UInt32}
    (hAtoms : ∀ n, 1 ≤ n → n ≤ sub.A → (atomLits n >>> 1).toNat < g.A + 1 + g.nodes.size)
    (hbound : 2 * (g.A + 1 + g.nodes.size + sub.nodes.size) < 4294967296)
    {k : Nat} (hk : k ≤ sub.nodes.size) :
    (appendSubAigAux g sub atomLits g.nodes.size k).Wf := by
  induction k with
  | zero => exact hg
  | succ k ih =>
    have hk' : k < sub.nodes.size := hk
    have hgate := hsub k hk'
    have hAPrev := appendSubAigAux_A g sub atomLits g.nodes.size k
    have hszPrev := appendSubAigAux_size g sub atomLits (Nat.le_of_lt hk')
    simp only [appendSubAigAux, hk', ↓reduceDIte]
    exact Aig.pushNode_wf (ih (Nat.le_of_lt hk'))
      (by rw [hAPrev, hszPrev]; exact lsr1_remapSubLit_lt hAtoms hgate.1 (by omega) (by omega))
      (by rw [hAPrev, hszPrev]; exact lsr1_remapSubLit_lt hAtoms hgate.2 (by omega) (by omega))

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
    dsimp only [remapSubLit]
    rw [evalLit_xor_and_one]
    split
    · next hz => unfold Aig.evalLit; rw [hz]; aig_step_grind
    · next hnz =>
      have hle : (l >>> 1).toNat ≤ sub.A := by omega
      have hge : 1 ≤ (l >>> 1).toNat := by omega
      simp only [hle, ↓reduceIte]
      conv => rhs; unfold Aig.evalLit
      rw [Aig.evalNode_atom sub ρSub hge hle]
      simp only [ρSub, hge, hle, and_self, ↓reduceIte]
  | succ k ih =>
    intro gSucc ρSub l hl
    have hkLt : k < sub.nodes.size := hk
    have ihK := ih (Nat.le_of_lt hkLt)
    dsimp only at ihK
    let gK := appendSubAigAux g sub atomLits g.nodes.size k
    have hExtK : gK ≤ gSucc := appendSubAigAux_step_extends g sub atomLits g.nodes.size k
    have hSzK : gK.nodes.size = g.nodes.size + k :=
      appendSubAigAux_size g sub atomLits (Nat.le_of_lt hkLt)
    have hAK : gK.A = g.A := appendSubAigAux_A g sub atomLits g.nodes.size k
    have hWfK : gK.Wf := appendSubAigAux_wf hg hsub hAtoms hbound (Nat.le_of_lt hkLt)
    by_cases hlt : (l >>> 1).toNat < sub.A + 1 + k
    · rw [Aig.evalLit_extend_node hExtK (by
          rw [hAK, hSzK]; exact lsr1_remapSubLit_lt hAtoms hlt (by omega) (by omega))]
      exact ihK l hlt
    · have heq : (l >>> 1).toNat = sub.A + 1 + k := by omega
      have hgate := hsub k hkLt
      have h1 : ((remapSubLit sub.A g.A g.nodes.size atomLits (sub.nodes[k]'hkLt).1) >>> 1).toNat <
          gK.A + 1 + gK.nodes.size := by
        rw [hAK, hSzK]; exact lsr1_remapSubLit_lt hAtoms hgate.1 (by omega) (by omega)
      have h2 : ((remapSubLit sub.A g.A g.nodes.size atomLits (sub.nodes[k]'hkLt).2) >>> 1).toNat <
          gK.A + 1 + gK.nodes.size := by
        rw [hAK, hSzK]; exact lsr1_remapSubLit_lt hAtoms hgate.2 (by omega) (by omega)
      have hPush := Aig.pushNode_evalLit hWfK ρ h1 h2 (by rw [hAK, hSzK]; omega)
      have hGateNode : gSucc = (gK.pushNode
          (remapSubLit sub.A g.A g.nodes.size atomLits (sub.nodes[k]'hkLt).1)
          (remapSubLit sub.A g.A g.nodes.size atomLits (sub.nodes[k]'hkLt).2)).1 := by
        simp [gSucc, appendSubAigAux, hkLt, gK]
      have hPushOut : (gK.pushNode
          (remapSubLit sub.A g.A g.nodes.size atomLits (sub.nodes[k]'hkLt).1)
          (remapSubLit sub.A g.A g.nodes.size atomLits (sub.nodes[k]'hkLt).2)).2 =
          UInt32.ofNat (2 * (g.A + 1 + g.nodes.size + k)) := by
        simp [Aig.pushNode, hAK, hSzK, Nat.add_assoc]
      have hRemapBase : remapSubLit sub.A g.A g.nodes.size atomLits l =
          (UInt32.ofNat (2 * (g.A + 1 + g.nodes.size + k))) ^^^ (l &&& 1) := by
        dsimp only [remapSubLit]; grind
      rw [hRemapBase, evalLit_xor_and_one, ← hPushOut, hGateNode, hPush,
        ihK _ hgate.1, ihK _ hgate.2]
      conv => rhs; unfold Aig.evalLit
      rw [heq, Aig.evalNode_gate hsub ρSub hkLt]

theorem appendSubAig_wf {g sub : Aig} (hg : g.Wf) (hsub : sub.Wf)
    {atomLits : Nat → UInt32}
    (hAtoms : ∀ n, 1 ≤ n → n ≤ sub.A → (atomLits n >>> 1).toNat < g.A + 1 + g.nodes.size)
    (hbound : 2 * (g.A + 1 + g.nodes.size + sub.nodes.size) < 4294967296) :
    (appendSubAig g sub atomLits).1.Wf :=
  appendSubAigAux_wf hg hsub hAtoms hbound (Nat.le_refl _)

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
      (appendSubAig g sub atomLits).1.A + 1 + (appendSubAig g sub atomLits).1.nodes.size := by
  dsimp only [appendSubAig]
  rw [appendSubAigAux_A, appendSubAigAux_size g sub atomLits (Nat.le_refl _)]
  exact lsr1_remapSubLit_lt hAtoms hl hbound (by omega)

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

theorem pushGuardedPairs_A (g : Aig) (guardLit : UInt32)
    (pairs : List (UInt32 × UInt32)) :
    (pushGuardedPairs g guardLit pairs).1.A = g.A := by
  induction pairs generalizing g with
  | nil => rfl
  | cons _ _ ih => dsimp only [pushGuardedPairs]; rw [ih]; rfl

theorem pushGuardedPairs_size (g : Aig) (guardLit : UInt32)
    (pairs : List (UInt32 × UInt32)) :
    (pushGuardedPairs g guardLit pairs).1.nodes.size = g.nodes.size + 2 * pairs.length := by
  induction pairs generalizing g with
  | nil => simp [pushGuardedPairs]
  | cons _ _ ih => dsimp only [pushGuardedPairs, List.length_cons]; rw [ih]; aig_step_grind

theorem pushGuardedPairs_extends (g : Aig) (guardLit : UInt32)
    (pairs : List (UInt32 × UInt32)) :
    g ≤ (pushGuardedPairs g guardLit pairs).1 := by
  induction pairs generalizing g with
  | nil => exact Aig.extends_rfl g
  | cons p rest ih =>
    rcases p with ⟨lhs, rhs⟩
    dsimp only [pushGuardedPairs]
    have := Aig.pushNode_extends g guardLit lhs
    have := Aig.pushNode_extends (g.pushNode guardLit lhs).1 guardLit rhs
    have := ih ((g.pushNode guardLit lhs).1.pushNode guardLit rhs).1
    aig_step_grind

theorem pushGuardedPairs_wf {g : Aig} (hwf : g.Wf) {guardLit : UInt32}
    (hgLit : (guardLit >>> 1).toNat < g.A + 1 + g.nodes.size)
    {pairs : List (UInt32 × UInt32)}
    (hpWf : ∀ p ∈ pairs,
      (p.1 >>> 1).toNat < g.A + 1 + g.nodes.size ∧
      (p.2 >>> 1).toNat < g.A + 1 + g.nodes.size) :
    (pushGuardedPairs g guardLit pairs).1.Wf := by
  induction pairs generalizing g with
  | nil => exact hwf
  | cons p rest ih =>
    have := hpWf p List.mem_cons_self
    dsimp only [pushGuardedPairs]
    exact ih (by aig_step_grind) (by aig_step_grind) fun q hq => by
      have := hpWf q (List.mem_cons_of_mem p hq); aig_step_grind

theorem pushGuardedPairs_outs_lt {g : Aig} {guardLit : UInt32}
    {pairs : List (UInt32 × UInt32)}
    (hpWf : ∀ p ∈ pairs,
      (p.1 >>> 1).toNat < g.A + 1 + g.nodes.size ∧
      (p.2 >>> 1).toNat < g.A + 1 + g.nodes.size)
    (hgLit : (guardLit >>> 1).toNat < g.A + 1 + g.nodes.size)
    (hbound : 2 * (g.A + 1 + g.nodes.size + 2 * pairs.length) < 4294967296)
    {q : UInt32 × UInt32} (hq : q ∈ (pushGuardedPairs g guardLit pairs).2) :
    (q.1 >>> 1).toNat < (pushGuardedPairs g guardLit pairs).1.A + 1 +
      (pushGuardedPairs g guardLit pairs).1.nodes.size ∧
    (q.2 >>> 1).toNat < (pushGuardedPairs g guardLit pairs).1.A + 1 +
      (pushGuardedPairs g guardLit pairs).1.nodes.size := by
  induction pairs generalizing g with
  | nil => simp [pushGuardedPairs] at hq
  | cons hd tl ih =>
    dsimp only [pushGuardedPairs] at hq ⊢
    simp only [List.length_cons] at hbound
    let r2 := ((g.pushNode guardLit hd.1).1.pushNode guardLit hd.2).1
    have hExt : r2 ≤ (pushGuardedPairs r2 guardLit tl).1 := pushGuardedPairs_extends _ _ _
    rcases List.mem_cons.mp hq with rfl | hqTl
    · aig_step_grind
    · exact ih (fun p hp => by have := hpWf p (List.mem_cons_of_mem hd hp); aig_step_grind)
        (by aig_step_grind) (by aig_step_grind) hqTl

theorem pushGuardedPairs_spec {g : Aig} (hwf : g.Wf)
    (ρ : Nat → Bool) {guardLit : UInt32}
    (hgLit : (guardLit >>> 1).toNat < g.A + 1 + g.nodes.size)
    {pairs : List (UInt32 × UInt32)}
    (hpWf : ∀ p ∈ pairs,
      (p.1 >>> 1).toNat < g.A + 1 + g.nodes.size ∧
      (p.2 >>> 1).toNat < g.A + 1 + g.nodes.size)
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
  | nil => simp [pushGuardedPairs]
  | cons head rest ih =>
    rcases head with ⟨lhs, rhs⟩
    have hHead := hpWf (lhs, rhs) List.mem_cons_self
    simp only [List.length_cons] at hbound
    dsimp only [pushGuardedPairs]
    have hExt01 := Aig.pushNode_extends g guardLit lhs
    have hExt12 := Aig.pushNode_extends (g.pushNode guardLit lhs).1 guardLit rhs
    have hExt23 := pushGuardedPairs_extends
      ((g.pushNode guardLit lhs).1.pushNode guardLit rhs).1 guardLit rest
    have ihRes := ih (g := ((g.pushNode guardLit lhs).1.pushNode guardLit rhs).1)
      (by aig_step_grind) (by aig_step_grind)
      (fun q hq => by have := hpWf q (List.mem_cons_of_mem _ hq); aig_step_grind)
      (by aig_step_grind)
    clear ih
    have hEv1 : (pushGuardedPairs ((g.pushNode guardLit lhs).1.pushNode guardLit rhs).1
          guardLit rest).1.evalLit ρ (g.pushNode guardLit lhs).2 =
        (g.evalLit ρ guardLit && g.evalLit ρ lhs) := by aig_step_grind
    have hEv2 : (pushGuardedPairs ((g.pushNode guardLit lhs).1.pushNode guardLit rhs).1
          guardLit rest).1.evalLit ρ ((g.pushNode guardLit lhs).1.pushNode guardLit rhs).2 =
        (g.evalLit ρ guardLit && g.evalLit ρ rhs) := by aig_step_grind
    constructor
    · intro p hp
      rcases List.mem_cons.mp hp with rfl | hpRest
      · exact ⟨_, List.mem_cons_self, hEv1, hEv2⟩
      · rcases ihRes.1 p hpRest with ⟨q, hqMem, hq1, hq2⟩
        have := hpWf p hp
        exact ⟨q, List.mem_cons_of_mem _ hqMem, by aig_step_grind, by aig_step_grind⟩
    · intro q hq
      rcases List.mem_cons.mp hq with rfl | hqRest
      · exact ⟨(lhs, rhs), List.mem_cons_self, hEv1, hEv2⟩
      · rcases ihRes.2 q hqRest with ⟨p, hpMem, hp1, hp2⟩
        have := hpWf p (List.mem_cons_of_mem _ hpMem)
        exact ⟨p, List.mem_cons_of_mem _ hpMem, by aig_step_grind, by aig_step_grind⟩

end

end LeanQbe.T.Examples.Cec.Seq

namespace LeanQbe.T.Examples.Cec.Seq.AigGrind

open LeanQbe.T.Examples.Cec.Seq

attribute [scoped grind =]
  appendSubAig_A
  appendSubAig_size
  pushGuardedPairs_A
  pushGuardedPairs_size

attribute [scoped grind .]
  appendSubAig_extends
  appendSubAig_wf
  appendSubAig_remap_lt
  pushGuardedPairs_extends
  pushGuardedPairs_wf
  pushGuardedPairs_outs_lt

end LeanQbe.T.Examples.Cec.Seq.AigGrind
