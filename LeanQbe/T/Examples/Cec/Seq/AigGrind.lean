/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.Ref.Aig
public import LeanQbe.T.Examples.Bitblast.Proofs.Lib.AigRefLemmas

/-!
# Scoped `grind` Automation Pack for `Bitblast.Ref.Aig` (`Cec.Seq.AigGrind`)

Lives outside `Bitblast/Ref/` (preserving `[P-Ref]` purity) and provides a single canonical
`[scoped grind]` rule pack for `UInt32` AIG literal bit-ops, `Aig.Extends` monotonicity,
`Aig.pushNode`, and `Aig.evalNode`/`Aig.evalLit` evaluation (`<= std3`, `0` sorry, zero meta
imports).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cec.Seq.AigGrind

open LeanQbe.T.Examples.Bitblast.Ref

public section

/-! ## 1. Canonical `UInt32` Literal Bit-Operations -/

@[scoped grind =]
theorem u32_lsr1_toNat (x : UInt32) : (x >>> 1).toNat = x.toNat / 2 := by
  rw [UInt32.toNat_shiftRight, show (1 : UInt32).toNat = 1 from rfl,
    Nat.mod_eq_of_lt (by decide : 1 < 32), Nat.shiftRight_eq_div_pow, Nat.pow_one]

@[scoped grind =]
theorem u32_and1_toNat (x : UInt32) : (x &&& 1).toNat = x.toNat % 2 := by
  rw [UInt32.toNat_and, show (1 : UInt32).toNat = 1 from rfl, Nat.and_one_is_mod]

@[scoped grind hom]
theorem u32_ofBv_shr1_toNat (x : BitVec 32) :
    (UInt32.ofBitVec x >>> 1).toNat = x.toNat / 2 := by
  rw [u32_lsr1_toNat, UInt32.toNat_ofBitVec]

theorem u32_and1_bne0 (x : UInt32) : ((x &&& 1) != 0) = (x.toNat % 2 == 1) := by
  have h1 := u32_and1_toNat x
  rcases Nat.mod_two_eq_zero_or_one x.toNat with hm | hm
  · have hz : x &&& 1 = 0 :=
      UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq (by change (x &&& 1).toNat = 0; omega))
    simp [hz, hm]
  · have ho : x &&& 1 = 1 :=
      UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq (by change (x &&& 1).toNat = 1; omega))
    simp [ho, hm]

theorem u32_and1_ne0 (x : UInt32) : ((x &&& 1) != 0) = x.toBitVec.getLsbD 0 := by
  rw [u32_and1_bne0, BitVec.getLsbD, Nat.testBit_zero]
  rfl

@[scoped grind =]
theorem u32_xor1_lsr1 (l : UInt32) : (l ^^^ 1) >>> 1 = l >>> 1 := by
  apply UInt32.eq_of_toBitVec_eq
  apply BitVec.eq_of_toNat_eq
  change ((l ^^^ 1) >>> 1).toNat = (l >>> 1).toNat
  rw [u32_lsr1_toNat, u32_lsr1_toNat]
  change (l.toBitVec ^^^ 1#32).toNat / 2 = l.toNat / 2
  rw [BitVec.toNat_xor, show (1#32 : BitVec 32).toNat = 1 from rfl, UInt32.toNat_toBitVec]
  have hsh : (l.toNat ^^^ 1) >>> 1 = l.toNat >>> 1 := by
    rw [Nat.shiftRight_xor_distrib]; simp
  simpa only [Nat.shiftRight_eq_div_pow, Nat.pow_one] using hsh

@[scoped grind hom]
theorem u32_lsr1_xor1 (l : UInt32) : ((l ^^^ 1) >>> 1).toNat = (l >>> 1).toNat :=
  congrArg UInt32.toNat (u32_xor1_lsr1 l)

@[scoped grind hom]
theorem u32_and1_xor1 (l : UInt32) : ((l ^^^ 1) &&& 1).toNat = 1 - (l &&& 1).toNat := by
  rw [u32_and1_toNat, u32_and1_toNat]
  change (l.toBitVec ^^^ 1#32).toNat % 2 = 1 - l.toNat % 2
  rw [BitVec.toNat_xor, show (1#32 : BitVec 32).toNat = 1 from rfl]
  have htb : Nat.testBit (l.toNat ^^^ 1) 0 = !(Nat.testBit l.toNat 0) := by
    rw [Nat.testBit_xor]; simp
  simp only [Nat.testBit_zero] at htb
  change (l.toNat ^^^ 1) % 2 = 1 - l.toNat % 2
  rcases Nat.mod_two_eq_zero_or_one l.toNat with hm | hm
  · rw [hm] at htb
    have h1 : (l.toNat ^^^ 1) % 2 = 1 := by simpa using htb
    omega
  · rw [hm] at htb
    have h0 : (l.toNat ^^^ 1) % 2 ≠ 1 := by simpa using htb
    have hlt := Nat.mod_lt (l.toNat ^^^ 1) (by decide : 0 < 2)
    omega

@[scoped simp]
theorem u32_xor1_and1 (l : UInt32) : (((l ^^^ 1) &&& 1) != 0) = !((l &&& 1) != 0) := by
  rw [u32_and1_ne0, u32_and1_ne0]
  change (l.toBitVec ^^^ 1#32).getLsbD 0 = !(l.toBitVec.getLsbD 0)
  simp

theorem u32_and_one_cases (l : UInt32) : (l &&& 1) = 0 ∨ (l &&& 1) = 1 := by
  have h1 := u32_and1_toNat l
  rcases Nat.mod_two_eq_zero_or_one l.toNat with hm | hm
  · exact Or.inl (UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq (by
      change (l &&& 1).toNat = 0; omega)))
  · exact Or.inr (UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq (by
      change (l &&& 1).toNat = 1; omega)))

@[scoped grind =]
theorem u32_xor_and1_lsr1 (l a : UInt32) : (l ^^^ (a &&& 1)) >>> 1 = l >>> 1 := by
  rcases u32_and_one_cases a with h0 | h1
  · rw [h0]; simp
  · rw [h1, u32_xor1_lsr1]

@[scoped simp]
theorem u32_xor_and1_and1 (l a : UInt32) :
    (((l ^^^ (a &&& 1)) &&& 1) != 0) = (((l &&& 1) != 0) ^^ ((a &&& 1) != 0)) := by
  rw [u32_and1_ne0, u32_and1_ne0, u32_and1_ne0]
  change (l.toBitVec ^^^ (a.toBitVec &&& 1#32)).getLsbD 0 =
    (l.toBitVec.getLsbD 0 ^^ a.toBitVec.getLsbD 0)
  simp

@[scoped grind =]
theorem u32_ofNat_two_mul_lsr1 (n : Nat) (h : 2 * n < 2 ^ 32) :
    (UInt32.ofNat (2 * n) >>> 1).toNat = n := by
  rw [u32_lsr1_toNat, UInt32.toNat_ofNat', Nat.mod_eq_of_lt h]; omega

@[scoped grind =]
theorem u32_ofNat_two_mul_and1 (n : Nat) (h : 2 * n < 2 ^ 32) :
    (UInt32.ofNat (2 * n) &&& 1) = 0 := by
  apply UInt32.eq_of_toBitVec_eq
  apply BitVec.eq_of_toNat_eq
  change (UInt32.ofNat (2 * n) &&& 1).toNat = 0
  rw [u32_and1_toNat, UInt32.toNat_ofNat', Nat.mod_eq_of_lt h]; omega

@[scoped grind →]
theorem u32_lsr1_lt_of_toNat_lt {l : UInt32} {n : Nat} (h : l.toNat < 2 * n) :
    (l >>> 1).toNat < n := by
  rw [u32_lsr1_toNat]; omega

@[scoped grind =] theorem u32_zero_lsr1 : ((0 : UInt32) >>> 1) = 0 := rfl
@[scoped grind =] theorem u32_one_lsr1 : ((1 : UInt32) >>> 1) = 0 := rfl
@[scoped grind =] theorem u32_zero_and1 : ((0 : UInt32) &&& 1) = 0 := rfl
@[scoped grind =] theorem u32_one_and1 : ((1 : UInt32) &&& 1) = 1 := rfl

@[scoped grind .]
theorem u32_and1_lt2 (l : UInt32) : (l &&& 1).toNat < 2 := by
  rw [u32_and1_toNat]; omega

@[scoped grind →]
theorem u32_lsr1_le_of_toNat_le {l : UInt32} {n : Nat} (h : l.toNat ≤ 2 * n + 1) :
    (l >>> 1).toNat ≤ n := by
  rw [u32_lsr1_toNat]; omega

@[scoped grind →]
theorem litWf_toNat_le {l : UInt32} {N : Nat} (h : (l >>> 1).toNat < N) :
    l.toNat ≤ 2 * (N - 1) + 1 := by
  rw [u32_lsr1_toNat] at h; omega

@[scoped grind =]
theorem u32_ofNat_two_mul_add1_lsr1 (n : Nat) (h : 2 * n + 1 < 2 ^ 32) :
    (UInt32.ofNat (2 * n + 1) >>> 1).toNat = n := by
  rw [u32_lsr1_toNat, UInt32.toNat_ofNat', Nat.mod_eq_of_lt h]; omega

@[scoped grind =]
theorem u32_ofNat_two_mul_add1_and1 (n : Nat) (h : 2 * n + 1 < 2 ^ 32) :
    (UInt32.ofNat (2 * n + 1) &&& 1) = 1 := by
  apply UInt32.eq_of_toBitVec_eq
  apply BitVec.eq_of_toNat_eq
  change (UInt32.ofNat (2 * n + 1) &&& 1).toNat = 1
  rw [u32_and1_toNat, UInt32.toNat_ofNat', Nat.mod_eq_of_lt h]; omega

@[scoped grind =]
theorem u32_ofNat_two_mul_add_bit_lsr1 (n b : Nat) (hb : b < 2) (h : 2 * n + b < 2 ^ 32) :
    (UInt32.ofNat (2 * n + b) >>> 1).toNat = n := by
  rw [u32_lsr1_toNat, UInt32.toNat_ofNat', Nat.mod_eq_of_lt h]; omega

@[scoped grind =]
theorem u32_ofNat_two_mul_add_bit_and1 (n : Nat) (l : UInt32)
    (h : 2 * n + (l &&& 1).toNat < 2 ^ 32) :
    (UInt32.ofNat (2 * n + (l &&& 1).toNat) &&& 1) = (l &&& 1) := by
  apply UInt32.eq_of_toBitVec_eq
  apply BitVec.eq_of_toNat_eq
  change (UInt32.ofNat (2 * n + (l &&& 1).toNat) &&& 1).toNat = (l &&& 1).toNat
  have hb := u32_and1_lt2 l
  rw [u32_and1_toNat, UInt32.toNat_ofNat', Nat.mod_eq_of_lt h]; omega

@[scoped simp]
theorem u32_xor_ite_lsr1 (a : UInt32) (b : Bool) :
    (a ^^^ (if b then 1 else 0)) >>> 1 = a >>> 1 := by
  cases b
  · simp
  · simpa using u32_xor1_lsr1 a

/-! ## 2. Scoped `grind` Rules for `Bitblast.Ref.Aig` -/

attribute [scoped grind hom] UInt32.toNat_ofBitVec

attribute [scoped grind =]
  Aig.evalNodes_size
  Aig.evalNode_zero
  Aig.evalNode_atom
  Aig.evalNode_gate
  Aig.evalLit_zero
  Aig.evalLit_one
  Aig.evalLit_xor_one

attribute [scoped grind .]
  Aig.extends_rfl
  Aig.extends_trans
  Aig.pushNode_extends
  Aig.pushNode_wf

scoped grind_pattern Aig.evalNode_extend => g'.evalNode ρ n, g ≤ g'
scoped grind_pattern Aig.evalLit_extend_node => g'.evalLit ρ l, g ≤ g'
scoped grind_pattern Aig.evalLit_extend => g'.evalLit ρ l, g ≤ g'

@[scoped grind =]
theorem aig_pushNode_evalLit {g : Aig} (hwf : g.Wf) (ρ : Nat → Bool) {lhs rhs : UInt32}
    (hl : (lhs >>> 1).toNat < g.A + 1 + g.nodes.size)
    (hr : (rhs >>> 1).toNat < g.A + 1 + g.nodes.size)
    (hbound : 2 * (g.A + 1 + g.nodes.size) < 2 ^ 32) :
    (g.pushNode lhs rhs).1.evalLit ρ (g.pushNode lhs rhs).2 =
      (g.evalLit ρ lhs && g.evalLit ρ rhs) :=
  Aig.pushNode_evalLit hwf ρ hl hr hbound

@[scoped grind →]
theorem aig_extends_A {g g' : Aig} (h : g ≤ g') : g.A = g'.A := h.1

@[scoped grind →]
theorem aig_extends_size_le {g g' : Aig} (h : g ≤ g') : g.nodes.size ≤ g'.nodes.size := h.2.1

@[scoped grind .]
theorem aig_extends_lit_lt {g g' : Aig} {l : UInt32} (h : g ≤ g')
    (hl : (l >>> 1).toNat < g.A + 1 + g.nodes.size) :
    (l >>> 1).toNat < g'.A + 1 + g'.nodes.size := by
  have := h.1; have := h.2.1; omega

@[scoped grind =]
theorem aig_pushNode_A (g : Aig) (lhs rhs : UInt32) :
    (g.pushNode lhs rhs).1.A = g.A := rfl

@[scoped grind =]
theorem aig_pushNode_nodes_size (g : Aig) (lhs rhs : UInt32) :
    (g.pushNode lhs rhs).1.nodes.size = g.nodes.size + 1 := by
  simp [Aig.pushNode]

@[scoped grind =]
theorem aig_pushNode_out_lsr1 (g : Aig) (lhs rhs : UInt32)
    (hb : 2 * (g.A + 1 + g.nodes.size) < 2 ^ 32) :
    ((g.pushNode lhs rhs).2 >>> 1).toNat = g.A + 1 + g.nodes.size := by
  simp only [Aig.pushNode]
  exact u32_ofNat_two_mul_lsr1 _ hb

@[scoped grind =]
theorem evalNode_ofNat2_eq (g : Aig) (ρ : Nat → Bool) (n : Nat) (h : 2 * n < 2 ^ 32) :
    g.evalLit ρ (UInt32.ofNat (2 * n)) = g.evalNode ρ n := by
  unfold Aig.evalLit
  rw [u32_ofNat_two_mul_lsr1 n h, u32_ofNat_two_mul_and1 n h]
  simp

@[scoped grind hom]
theorem evalLit_xor_and_one (g : Aig) (ρ : Nat → Bool) (l a : UInt32) :
    g.evalLit ρ (l ^^^ (a &&& 1)) =
      if (a &&& 1) != 0 then !(g.evalLit ρ l) else g.evalLit ρ l := by
  rcases u32_and_one_cases a with h0 | h1
  · rw [h0]; simp
  · rw [h1, Aig.evalLit_xor_one]; simp

@[scoped simp]
theorem evalLit_xor_ite (g : Aig) (ρ : Nat → Bool) (a : UInt32) (b : Bool) :
    g.evalLit ρ (a ^^^ (if b then 1 else 0)) = (g.evalLit ρ a ^^ b) := by
  cases b
  · simp
  · simpa using Aig.evalLit_xor_one g ρ a

@[scoped grind =]
theorem evalLit_atom_two_mul (g : Aig) (ρ : Nat → Bool) {k : Nat}
    (h1 : 1 ≤ k) (h2 : k ≤ g.A) (hb : 2 * k < 2 ^ 32) :
    g.evalLit ρ (UInt32.ofNat (2 * k)) = ρ k := by
  rw [evalNode_ofNat2_eq g ρ k hb]
  exact Aig.evalNode_atom g ρ h1 h2

theorem evalNode_of_getElem? {g : Aig} (hwf : g.Wf) (ρ : Nat → Bool) {i : Nat}
    {a b : UInt32} (h : g.nodes[i]? = some (a, b)) :
    g.evalNode ρ (g.A + 1 + i) = (g.evalLit ρ a && g.evalLit ρ b) := by
  have ⟨hi, heq⟩ := Array.getElem?_eq_some_iff.mp h
  rw [Aig.evalNode_gate hwf ρ hi, heq]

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
          simp only [Aig.initVals, Array.size_ofFn] at hi1; omega
        exact h i hiPos hiLe
  simp [Aig.evalLit, Aig.evalNode, Aig.evalNodes, hInit]

/-! ## 3. Scoped `Array.getD` Simp Rules -/

@[scoped simp]
theorem aig_array_getD_eq_getElem {α : Type} {a : Array α} {i : Nat} {d : α}
    (hi : i < a.size) : a.getD i d = a[i]'hi := by
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hi]; rfl

@[scoped simp]
theorem aig_array_getD_of_size_le {α : Type} {a : Array α} {i : Nat} {d : α}
    (hi : a.size ≤ i) : a.getD i d = d := by
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none hi]; rfl

@[scoped simp]
theorem aig_array_ofFn_getD_lt {α : Type} {n : Nat} (f : Fin n → α) (d : α)
    {i : Nat} (hi : i < n) : (Array.ofFn f).getD i d = f ⟨i, hi⟩ := by
  rw [aig_array_getD_eq_getElem (by simp [hi]), Array.getElem_ofFn]

@[scoped simp]
theorem aig_array_push_getD_lt {α : Type} (a : Array α) (v d : α) {i : Nat}
    (hi : i < a.size) : (a.push v).getD i d = a.getD i d := by
  rw [aig_array_getD_eq_getElem (by simp; omega), aig_array_getD_eq_getElem hi,
    Array.getElem_push_lt hi]

@[scoped simp]
theorem aig_array_push_getD_eq {α : Type} (a : Array α) (v d : α) :
    (a.push v).getD a.size d = v := by
  rw [aig_array_getD_eq_getElem (by simp), Array.getElem_push_eq]

@[scoped simp]
theorem aig_array_setIfInBounds_getD {α : Type} {a : Array α} (i j : Nat) (v d : α)
    (hi : i < a.size) :
    (a.setIfInBounds i v).getD j d = if j = i then v else a.getD j d := by
  by_cases hji : j = i
  · subst hji
    rw [aig_array_getD_eq_getElem (by simp [hi]), Array.getElem_setIfInBounds]
    · simp
    · exact hi
  · by_cases hj : j < a.size
    · rw [aig_array_getD_eq_getElem (by simp [hj]), aig_array_getD_eq_getElem hj,
        Array.getElem_setIfInBounds]
      · have hij : i ≠ j := fun h => hji h.symm
        simp [hji, hij]
      · exact hj
    · have hge : a.size ≤ j := Nat.le_of_not_lt hj
      rw [aig_array_getD_of_size_le (by simp; exact hge), aig_array_getD_of_size_le hge]
      simp [hji]

/-! ## 4. Lightweight `aig_step_grind` Macro -/

/-- Closes multi-gate `Aig.Extends` transitivity, literal-bound monotonicity, and
`Aig.evalLit_extend_node` goals using the `AigGrind` scoped rule pack. -/
macro "aig_step_grind" : tactic =>
  `(tactic| grind (ematch := 4))

macro "aig_step_grind" "[" ts:Lean.Parser.Tactic.grindParam,* "]" : tactic =>
  `(tactic| grind (ematch := 4) [$ts,*])

end

end LeanQbe.T.Examples.Cec.Seq.AigGrind
