/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.Ref.Aig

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

/-! ## 1. Literal & Push-Node Helpers -/

theorem u32_and_one_cases (l : UInt32) : (l &&& 1) = 0 ∨ (l &&& 1) = 1 := by
  have hle : (l &&& 1).toNat < 2 := by
    rw [UInt32.toNat_and, show (1 : UInt32).toNat = 1 from rfl, Nat.and_one_is_mod]
    omega
  have hbv : (l &&& 1).toNat = 0 ∨ (l &&& 1).toNat = 1 := by omega
  rcases hbv with h0 | h1
  · left; exact congrArg UInt32.ofBitVec (BitVec.eq_of_toNat_eq h0)
  · right; exact congrArg UInt32.ofBitVec (BitVec.eq_of_toNat_eq h1)

theorem lsr1_u32_two_mul_lt {k N : Nat} (hk : k < N)
    (hbound : 2 * N < 4294967296) :
    ((UInt32.ofNat (2 * k)) >>> 1).toNat = k := by
  have h2k : (UInt32.ofNat (2 * k)).toNat = 2 * k := by
    simp [UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by omega : 2 * k < 4294967296)]
  rw [UInt32.toNat_shiftRight, h2k, show (1 : UInt32).toNat = 1 from rfl,
    show 1 % 32 = 1 from rfl, Nat.shiftRight_eq_div_pow, Nat.pow_one]
  omega

theorem lsr1_xor_one_eq (b : UInt32) : ((b ^^^ 1) >>> 1).toNat = (b >>> 1).toNat := by
  have h : ((b ^^^ 1) >>> 1).toBitVec = (b >>> 1).toBitVec := by
    apply BitVec.eq_of_toNat_eq
    change ((b ^^^ 1) >>> 1).toNat = (b >>> 1).toNat
    rw [UInt32.toNat_shiftRight, UInt32.toNat_shiftRight, UInt32.toNat_xor,
      show (1 : UInt32).toNat = 1 from rfl, Nat.mod_eq_of_lt (by decide : 1 < 32)]
    apply Nat.eq_of_testBit_eq
    intro k
    simp only [Nat.testBit_shiftRight, Nat.testBit_xor]
    have hk : (1 : Nat).testBit (k + 1) = false := by
      have hpow : 1 < 2 ^ (k + 1) :=
        Nat.lt_of_lt_of_le (by decide) (Nat.pow_le_pow_right (by decide) (by omega : 1 ≤ k + 1))
      rw [Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt hpow]
      decide
    rw [Nat.add_comm 1 k, hk, Bool.xor_false]
  exact congrArg (fun x => x.toNat) (congrArg UInt32.ofBitVec h)

theorem pushNode_out_lsr1 {g : Aig} {lhs rhs : UInt32}
    (hb : 2 * (g.A + 1 + g.nodes.size) < 4294967296) :
    ((g.pushNode lhs rhs).2 >>> 1).toNat = g.A + 1 + g.nodes.size := by
  have h2 : (g.pushNode lhs rhs).2.toNat = 2 * (g.A + 1 + g.nodes.size) := by
    simp [Aig.pushNode, UInt32.toNat_ofNat', Nat.mod_eq_of_lt hb]
  rw [UInt32.toNat_shiftRight, h2, show (1 : UInt32).toNat = 1 from rfl,
    show 1 % 32 = 1 from rfl, Nat.shiftRight_eq_div_pow, Nat.pow_one]
  omega

theorem evalLit_xor_and_one (g : Aig) (ρ : Nat → Bool) (base l : UInt32) :
    g.evalLit ρ (base ^^^ (l &&& 1)) =
      ((g.evalLit ρ base) ^^ ((l &&& 1) != 0)) := by
  rcases u32_and_one_cases l with h0 | h1
  · rw [h0]
    have hb : base ^^^ 0 = base := by simp
    have hne : ((0 : UInt32) != 0) = false := by decide
    rw [hb, hne, Bool.xor_false]
  · rw [h1, Aig.evalLit_xor_one]
    have hne : ((1 : UInt32) != 0) = true := by decide
    rw [hne, Bool.xor_true]

theorem evalLit_congr_atoms {g : Aig} {ρ1 ρ2 : Nat → Bool}
    (h : ∀ n, 1 ≤ n → n ≤ g.A → ρ1 n = ρ2 n) (l : UInt32) :
    g.evalLit ρ1 l = g.evalLit ρ2 l := by
  have hInit : Aig.initVals g.A ρ1 = Aig.initVals g.A ρ2 := by
    apply Array.ext
    · simp [Aig.initVals]
    · intro i hi1 _
      simp only [Aig.initVals, Array.getElem_ofFn]
      split
      · rfl
      · next hne =>
        have hiPos : 1 ≤ i := by
          have : i ≠ 0 := by intro hz; subst hz; simp at hne
          omega
        have hiLe : i ≤ g.A := by
          simp only [Aig.initVals, Array.size_ofFn] at hi1
          omega
        exact h i hiPos hiLe
  simp [Aig.evalLit, Aig.evalNode, Aig.evalNodes, hInit]

theorem eval_atom_two_mul {g : Aig} (ρ : Nat → Bool) {k : Nat}
    (h1 : 1 ≤ k) (hk : k ≤ g.A) (hb : 2 * (g.A + 1) < 4294967296) :
    g.evalLit ρ (UInt32.ofNat (2 * k)) = ρ k := by
  have h2k : (UInt32.ofNat (2 * k)).toNat = 2 * k := by
    simp [UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by omega : 2 * k < 4294967296)]
  have hlsr : ((UInt32.ofNat (2 * k)) >>> 1).toNat = k :=
    lsr1_u32_two_mul_lt (by omega : k < g.A + 1) hb
  have hand : ((UInt32.ofNat (2 * k)) &&& 1) = 0 := by
    apply congrArg UInt32.ofBitVec
    apply BitVec.eq_of_toNat_eq
    change ((UInt32.ofNat (2 * k)) &&& 1).toNat = (0 : UInt32).toNat
    rw [UInt32.toNat_and, show (1 : UInt32).toNat = 1 from rfl,
      show (0 : UInt32).toNat = 0 from rfl, Nat.and_one_is_mod, h2k]
    omega
  unfold Aig.evalLit
  rw [hlsr, hand]
  have hne : ((0 : UInt32) != 0) = false := by decide
  rw [hne, Bool.xor_false]
  exact Aig.evalNode_atom g ρ h1 hk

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
  have hneg : ∀ b : UInt32, ((b ^^^ (l &&& 1)) >>> 1).toNat = (b >>> 1).toNat := by
    intro b
    rcases u32_and_one_cases l with h0 | h1
    · rw [h0]
      have hz : b ^^^ 0 = b := by simp
      rw [hz]
    · rw [h1]; exact lsr1_xor_one_eq b
  rw [hneg]
  split
  · have h0 : ((0 : UInt32) >>> 1).toNat = 0 := by decide
    rw [h0]
    omega
  · next hnz =>
    split
    · next hle =>
      have h1 : 1 ≤ (l >>> 1).toNat := by omega
      exact Nat.lt_of_lt_of_le (hAtoms _ h1 hle) (by omega)
    · next hgt =>
      have hsub : baseA + 1 + baseN + ((l >>> 1).toNat - (subA + 1)) <
          baseA + 1 + baseN + k := by omega
      rw [lsr1_u32_two_mul_lt hsub hbound]
      omega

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
  | succ k ih =>
    dsimp only [appendSubAigAux]
    split
    · simp only [Aig.pushNode]; exact ih
    · exact ih

private theorem appendSubAigAux_size (g sub : Aig) (atomLits : Nat → UInt32)
    {k : Nat} (hk : k ≤ sub.nodes.size) :
    (appendSubAigAux g sub atomLits g.nodes.size k).nodes.size = g.nodes.size + k := by
  induction k with
  | zero => simp [appendSubAigAux]
  | succ k ih =>
    have hk' : k < sub.nodes.size := hk
    dsimp only [appendSubAigAux]
    simp only [hk', ↓reduceDIte, Aig.pushNode, Array.size_push]
    rw [ih (Nat.le_of_lt hk')]
    omega

private theorem appendSubAigAux_extends (g sub : Aig) (atomLits : Nat → UInt32)
    (baseN k : Nat) :
    g ≤ appendSubAigAux g sub atomLits baseN k := by
  induction k with
  | zero => exact Aig.extends_rfl g
  | succ k ih =>
    dsimp only [appendSubAigAux]
    split
    · exact Aig.extends_trans ih (Aig.pushNode_extends _ _ _)
    · exact ih

private theorem appendSubAigAux_step_extends (g sub : Aig) (atomLits : Nat → UInt32)
    (baseN k : Nat) :
    appendSubAigAux g sub atomLits baseN k ≤
      appendSubAigAux g sub atomLits baseN (k + 1) := by
  dsimp only [appendSubAigAux]
  split
  · exact Aig.pushNode_extends _ _ _
  · exact Aig.extends_rfl _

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
    have hwfPrev := ih (Nat.le_of_lt hk')
    have hszPrev := appendSubAigAux_size g sub atomLits (Nat.le_of_lt hk')
    have hAPrev := appendSubAigAux_A g sub atomLits g.nodes.size k
    have hgate := hsub k hk'
    have hbK : 2 * (g.A + 1 + g.nodes.size + k) < 4294967296 := by omega
    have h1 : ((remapSubLit sub.A g.A g.nodes.size atomLits (sub.nodes[k]'hk').1) >>> 1).toNat <
        (appendSubAigAux g sub atomLits g.nodes.size k).A + 1 +
          (appendSubAigAux g sub atomLits g.nodes.size k).nodes.size := by
      rw [hAPrev, hszPrev]
      exact lsr1_remapSubLit_lt hAtoms hgate.1 hbK (by omega)
    have h2 : ((remapSubLit sub.A g.A g.nodes.size atomLits (sub.nodes[k]'hk').2) >>> 1).toNat <
        (appendSubAigAux g sub atomLits g.nodes.size k).A + 1 +
          (appendSubAigAux g sub atomLits g.nodes.size k).nodes.size := by
      rw [hAPrev, hszPrev]
      exact lsr1_remapSubLit_lt hAtoms hgate.2 hbK (by omega)
    dsimp only [appendSubAigAux]
    simp only [hk', ↓reduceDIte]
    exact Aig.pushNode_wf hwfPrev h1 h2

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
    · next hz =>
      have hSubZero : sub.evalNode ρSub (l >>> 1).toNat = false := by
        rw [hz]; exact Aig.evalNode_zero sub ρSub
      have hG0 : g.evalLit ρ 0 = false := Aig.evalLit_zero g ρ
      rw [hG0, Bool.false_xor]
      unfold Aig.evalLit
      rw [hSubZero, Bool.false_xor]
    · next hnz =>
      have hle : (l >>> 1).toNat ≤ sub.A := by omega
      have hge : 1 ≤ (l >>> 1).toNat := by omega
      have hIf : (if (l >>> 1).toNat ≤ sub.A then atomLits (l >>> 1).toNat
          else UInt32.ofNat (2 * (g.A + 1 + g.nodes.size + ((l >>> 1).toNat - (sub.A + 1))))) =
          atomLits (l >>> 1).toNat := by simp only [hle, ↓reduceIte]
      rw [hIf]
      have hSubAt : sub.evalNode ρSub (l >>> 1).toNat =
          g.evalLit ρ (atomLits (l >>> 1).toNat) := by
        rw [Aig.evalNode_atom sub ρSub hge hle]
        dsimp only [ρSub]
        simp only [hge, hle, and_self, ↓reduceIte]
      conv => rhs; unfold Aig.evalLit
      rw [hSubAt]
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
    · have hlBound :
          ((remapSubLit sub.A g.A g.nodes.size atomLits l) >>> 1).toNat <
            gK.A + 1 + gK.nodes.size := by
        rw [hAK, hSzK]
        exact lsr1_remapSubLit_lt hAtoms hlt (by omega) (by omega)
      rw [Aig.evalLit_extend_node hExtK hlBound]
      exact ihK l hlt
    · have heq : (l >>> 1).toNat = sub.A + 1 + k := by omega
      have hnz : ¬ ((l >>> 1).toNat = 0) := by omega
      have hngt : ¬ ((l >>> 1).toNat ≤ sub.A) := by omega
      have hdiff : (l >>> 1).toNat - (sub.A + 1) = k := by omega
      have hgate := hsub k hkLt
      have hbK : 2 * (gK.A + 1 + gK.nodes.size) < 4294967296 := by
        rw [hAK, hSzK]; omega
      have h1 : ((remapSubLit sub.A g.A g.nodes.size atomLits (sub.nodes[k]'hkLt).1) >>> 1).toNat <
          gK.A + 1 + gK.nodes.size := by
        rw [hAK, hSzK]
        exact lsr1_remapSubLit_lt hAtoms hgate.1 (by omega) (by omega)
      have h2 : ((remapSubLit sub.A g.A g.nodes.size atomLits (sub.nodes[k]'hkLt).2) >>> 1).toNat <
          gK.A + 1 + gK.nodes.size := by
        rw [hAK, hSzK]
        exact lsr1_remapSubLit_lt hAtoms hgate.2 (by omega) (by omega)
      have hPush := Aig.pushNode_evalLit hWfK ρ h1 h2 hbK
      have hGateNode : gSucc = (gK.pushNode
          (remapSubLit sub.A g.A g.nodes.size atomLits (sub.nodes[k]'hkLt).1)
          (remapSubLit sub.A g.A g.nodes.size atomLits (sub.nodes[k]'hkLt).2)).1 := by
        dsimp only [gSucc, appendSubAigAux]
        simp [hkLt, gK]
      have hPushOut : (gK.pushNode
          (remapSubLit sub.A g.A g.nodes.size atomLits (sub.nodes[k]'hkLt).1)
          (remapSubLit sub.A g.A g.nodes.size atomLits (sub.nodes[k]'hkLt).2)).2 =
          UInt32.ofNat (2 * (g.A + 1 + g.nodes.size + k)) := by
        simp [Aig.pushNode, hAK, hSzK, Nat.add_assoc]
      have hRemapBase :
          remapSubLit sub.A g.A g.nodes.size atomLits l =
            (UInt32.ofNat (2 * (g.A + 1 + g.nodes.size + k))) ^^^ (l &&& 1) := by
        dsimp only [remapSubLit]
        simp only [hnz, ↓reduceIte, hngt, hdiff, Nat.add_assoc]
      rw [hRemapBase, evalLit_xor_and_one, ← hPushOut, hGateNode, hPush]
      rw [ihK (sub.nodes[k]'hkLt).1 hgate.1, ihK (sub.nodes[k]'hkLt).2 hgate.2]
      have hSubGate := Aig.evalNode_gate hsub ρSub hkLt
      have hSubLit : sub.evalLit ρSub l =
          ((sub.evalLit ρSub (sub.nodes[k]'hkLt).1 &&
            sub.evalLit ρSub (sub.nodes[k]'hkLt).2) ^^ ((l &&& 1) != 0)) := by
        conv => lhs; unfold Aig.evalLit
        rw [heq, hSubGate]
      exact hSubLit.symm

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
  | cons p rest ih =>
    dsimp only [pushGuardedPairs]
    rw [ih _]
    rfl

theorem pushGuardedPairs_size (g : Aig) (guardLit : UInt32)
    (pairs : List (UInt32 × UInt32)) :
    (pushGuardedPairs g guardLit pairs).1.nodes.size = g.nodes.size + 2 * pairs.length := by
  induction pairs generalizing g with
  | nil => simp [pushGuardedPairs]
  | cons p rest ih =>
    dsimp only [pushGuardedPairs, List.length_cons]
    rw [ih _]
    simp only [Aig.pushNode, Array.size_push]
    omega

theorem pushGuardedPairs_extends (g : Aig) (guardLit : UInt32)
    (pairs : List (UInt32 × UInt32)) :
    g ≤ (pushGuardedPairs g guardLit pairs).1 := by
  induction pairs generalizing g with
  | nil => exact Aig.extends_rfl g
  | cons p rest ih =>
    dsimp only [pushGuardedPairs]
    exact Aig.extends_trans (Aig.pushNode_extends _ _ _)
      (Aig.extends_trans (Aig.pushNode_extends _ _ _) (ih _))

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
    have hp := hpWf p List.mem_cons_self
    let res1 := g.pushNode guardLit p.1
    let res2 := res1.1.pushNode guardLit p.2
    have hwf1 : res1.1.Wf := Aig.pushNode_wf hwf hgLit hp.1
    have hgLit1 : (guardLit >>> 1).toNat < res1.1.A + 1 + res1.1.nodes.size := by
      simp only [res1, Aig.pushNode, Array.size_push]; omega
    have hr1 : (p.2 >>> 1).toNat < res1.1.A + 1 + res1.1.nodes.size := by
      simp only [res1, Aig.pushNode, Array.size_push]; omega
    have hwf2 : res2.1.Wf := Aig.pushNode_wf hwf1 hgLit1 hr1
    dsimp only [pushGuardedPairs]
    refine ih hwf2
      (by simp only [Aig.pushNode, Array.size_push]; omega)
      (fun q hq => ?_)
    have hq0 := hpWf q (List.mem_cons_of_mem p hq)
    simp only [Aig.pushNode, Array.size_push]
    omega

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
  | nil =>
    exact ⟨fun _ hp => False.elim (List.not_mem_nil hp),
      fun _ hq => by simp [pushGuardedPairs] at hq⟩
  | cons head rest ih =>
    have hHead := hpWf head List.mem_cons_self
    let res1 := g.pushNode guardLit head.1
    let res2 := res1.1.pushNode guardLit head.2
    have hwf1 : res1.1.Wf := Aig.pushNode_wf hwf hgLit hHead.1
    have hgLit1 : (guardLit >>> 1).toNat < res1.1.A + 1 + res1.1.nodes.size := by
      simp only [res1, Aig.pushNode, Array.size_push]; omega
    have hr1 : (head.2 >>> 1).toNat < res1.1.A + 1 + res1.1.nodes.size := by
      simp only [res1, Aig.pushNode, Array.size_push]; omega
    have hwf2 : res2.1.Wf := Aig.pushNode_wf hwf1 hgLit1 hr1
    have hExt01 : g ≤ res1.1 := Aig.pushNode_extends _ _ _
    have hExt12 : res1.1 ≤ res2.1 := Aig.pushNode_extends _ _ _
    have hExt02 : g ≤ res2.1 := Aig.extends_trans hExt01 hExt12
    have hExt23 : res2.1 ≤ (pushGuardedPairs res2.1 guardLit rest).1 :=
      pushGuardedPairs_extends res2.1 guardLit rest
    have hExt13 : res1.1 ≤ (pushGuardedPairs res2.1 guardLit rest).1 :=
      Aig.extends_trans hExt12 hExt23
    have hb0 : 2 * (g.A + 1 + g.nodes.size) < 4294967296 := by
      simp only [List.length_cons] at hbound; omega
    have hb1 : 2 * (res1.1.A + 1 + res1.1.nodes.size) < 4294967296 := by
      simp only [res1, Aig.pushNode, Array.size_push, List.length_cons] at hbound ⊢; omega
    have hEv1 : (pushGuardedPairs res2.1 guardLit rest).1.evalLit ρ res1.2 =
        (g.evalLit ρ guardLit && g.evalLit ρ head.1) := by
      have hLit1 : (res1.2 >>> 1).toNat < res1.1.A + 1 + res1.1.nodes.size := by
        rw [pushNode_out_lsr1 hb0]
        simp only [res1, Aig.pushNode, Array.size_push]; omega
      rw [Aig.evalLit_extend_node hExt13 hLit1]
      exact Aig.pushNode_evalLit hwf ρ hgLit hHead.1 hb0
    have hEv2 : (pushGuardedPairs res2.1 guardLit rest).1.evalLit ρ res2.2 =
        (g.evalLit ρ guardLit && g.evalLit ρ head.2) := by
      have hLit2 : (res2.2 >>> 1).toNat < res2.1.A + 1 + res2.1.nodes.size := by
        rw [pushNode_out_lsr1 hb1]
        simp only [res2, Aig.pushNode, Array.size_push]; omega
      rw [Aig.evalLit_extend_node hExt23 hLit2]
      have hP2 := Aig.pushNode_evalLit hwf1 ρ hgLit1 hr1 hb1
      dsimp only at hP2
      rw [hP2, Aig.evalLit_extend_node hExt01 hgLit, Aig.evalLit_extend_node hExt01 hHead.2]
    have ihRes := ih hwf2
      (by simp only [res2, res1, Aig.pushNode, Array.size_push]; omega)
      (fun q hq => by
        have hq0 := hpWf q (List.mem_cons_of_mem head hq)
        simp only [res2, res1, Aig.pushNode, Array.size_push]; omega)
      (by
        simp only [res2, res1, Aig.pushNode, Array.size_push, List.length_cons] at hbound ⊢
        omega)
    constructor
    · intro p hp
      rcases List.mem_cons.mp hp with rfl | hpRest
      · exact ⟨(res1.2, res2.2), List.mem_cons_self, hEv1, hEv2⟩
      · rcases ihRes.1 p hpRest with ⟨q, hqMem, hq1, hq2⟩
        have hp0 := hpWf p hp
        refine ⟨q, List.mem_cons_of_mem _ hqMem, ?_, ?_⟩
        · dsimp only [pushGuardedPairs]
          rw [hq1, Aig.evalLit_extend_node hExt02 hgLit, Aig.evalLit_extend_node hExt02 hp0.1]
        · dsimp only [pushGuardedPairs]
          rw [hq2, Aig.evalLit_extend_node hExt02 hgLit, Aig.evalLit_extend_node hExt02 hp0.2]
    · intro q hq
      dsimp only [pushGuardedPairs] at hq
      rcases List.mem_cons.mp hq with rfl | hqRest
      · exact ⟨head, List.mem_cons_self, hEv1, hEv2⟩
      · rcases ihRes.2 q hqRest with ⟨p, hpMem, hp1, hp2⟩
        have hp0 := hpWf p (List.mem_cons_of_mem head hpMem)
        refine ⟨p, List.mem_cons_of_mem head hpMem, ?_, ?_⟩
        · dsimp only [pushGuardedPairs]
          rw [hp1, Aig.evalLit_extend_node hExt02 hgLit, Aig.evalLit_extend_node hExt02 hp0.1]
        · dsimp only [pushGuardedPairs]
          rw [hp2, Aig.evalLit_extend_node hExt02 hgLit, Aig.evalLit_extend_node hExt02 hp0.2]

end

end LeanQbe.T.Examples.Cec.Seq
