/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.Ref.Aig
public import LeanQbe.T.Examples.Cec.Ref.Miter
public import LeanQbe.T.Examples.Cec.Ref.Wire

/-!
# Working-AIG Structural Hashing & `SubstOk` Soundness (`Cec.Model.Strash`)

Pure mathematical soundness proofs for working-AIG coordinates (`0` C0/WP/Proof imports):
- `SubstOk orig newAig subst cur` without `just_ref` (overwrites `subst[target]` directly).
- Deterministic `aigMkAnd` (parametric in `hint : Option Nat`) / `aigMkAndStrash`, `aigXor`,
  `aigXorStrash`, `aigOr`, `aigOrStrash` soundness.
- Forward `strashStep` / `strashRange`, working-coordinate `substUpdate_ok` /
  `substUpdateList_ok`, and `foldMiterXor_ok`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cec.Model

open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Cec.Ref

/-! ## 1. Working-AIG Substitution Invariant & Helpers -/

section Defs
@[expose] public section

/-- Working-AIG inductive invariant for forward structural hashing + equivalence rewriting:
1. `orig` and `newAig` are topologically well-formed with matching atom counts `newAig.A = orig.A`.
2. Every processed original node `n < cur` maps via `subst[n]` to a valid literal in `newAig`
   that evaluates identically to `2 * n` in `orig` under every primary-input assignment `ρ`. -/
structure SubstOk (orig newAig : Aig) (subst : Array UInt32) (cur : Nat) : Prop where
  orig_wf : orig.Wf
  new_wf : newAig.Wf
  atoms_eq : newAig.A = orig.A
  cur_ge : orig.A + 1 ≤ cur
  cur_le : cur ≤ orig.A + 1 + orig.nodes.size
  subst_sz : subst.size = orig.A + 1 + orig.nodes.size
  subst_bd : ∀ n < cur, (subst.getD n 0 >>> 1).toNat < newAig.A + 1 + newAig.nodes.size
  subst_ok : ∀ n < cur, ∀ ρ : Nat → Bool,
    newAig.evalLit ρ (subst.getD n 0) = orig.evalLit ρ (UInt32.ofNat (2 * n))

/-- Initialize working AIG (`#[]`) and identity substitution on `0 .. orig.A`. -/
def initSubst (orig : Aig) : Aig × Array UInt32 × Nat :=
  let origLen := orig.A + 1 + orig.nodes.size
  let newAig : Aig := { A := orig.A, nodes := #[] }
  let subst := Array.ofFn (n := origLen) fun i =>
    if i.1 ≤ orig.A then UInt32.ofNat (2 * i.1) else 0
  (newAig, subst, orig.A + 1)

/-- One forward strash step on original gate `cur` using optional hash-table `hint`. -/
def strashStep (orig newAig : Aig) (subst : Array UInt32) (cur : Nat)
    (hint : Option Nat := none) : Aig × Array UInt32 × Nat :=
  let gate := orig.nodes.getD (cur - (orig.A + 1)) (0, 0)
  let s0 := substLit subst gate.1
  let s1 := substLit subst gate.2
  let res := aigMkAnd newAig s0 s1 hint
  (res.1, subst.set! cur res.2, cur + 1)

/-- Deterministic forward strash over `[cur, stopNode)` using `aigMkAndStrash`. -/
def strashRange (orig : Aig) (stopNode : Nat) (newAig : Aig) (subst : Array UInt32)
    (cur : Nat) : Aig × Array UInt32 × Nat :=
  if _hlt : cur < stopNode then
    let gate := orig.nodes.getD (cur - (orig.A + 1)) (0, 0)
    let s0 := substLit subst gate.1
    let s1 := substLit subst gate.2
    let res := aigMkAndStrash newAig s0 s1
    strashRange orig stopNode res.1 (subst.set! cur res.2) (cur + 1)
  else
    (newAig, subst, cur)
termination_by stopNode - cur

/-- Batch-overwrite `subst[target_j] := rhs_j` along parallel target/rhs lists. -/
def substUpdateList (subst : Array UInt32) : List Nat → List UInt32 → Array UInt32
  | t :: ts, r :: rs => substUpdateList (subst.set! t r) ts rs
  | _, _ => subst

/-- Fold miter XOR-OR difference disjunction over `outs` into `acc` using `aigXorStrash` /
`aigOrStrash`. -/
def foldMiterXor (g : Aig) (subst : Array UInt32) (acc : UInt32) :
    List (UInt32 × UInt32) → Aig × UInt32
  | [] => (g, acc)
  | (l, r) :: rest =>
    let (g1, x) := aigXorStrash g (substLit subst l) (substLit subst r)
    let (g2, acc') := aigOrStrash g1 acc x
    foldMiterXor g2 subst acc' rest

end
end Defs

public section

/-! ## 2. Bitwise, Array, & Substitution Evaluation Lemmas -/

theorem u32_lsr1_xor1 (l : UInt32) : ((l ^^^ 1) >>> 1).toNat = (l >>> 1).toNat := by
  have : ((l ^^^ 1) >>> 1) = (l >>> 1) := by
    apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro i
    simp [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_xor]
  rw [this]

private theorem u32_xor1_and1_ne (l : UInt32) :
    (((l ^^^ 1) &&& 1) != 0) = !((l &&& 1) != 0) := by
  have hx : ((l ^^^ (1 : UInt32)) &&& (1 : UInt32)) =
      (l &&& (1 : UInt32)) ^^^ (1 : UInt32) := by
    apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro i _
    simp [BitVec.getLsbD_and, BitVec.getLsbD_xor]
    cases l.toBitVec.getLsbD i <;> cases decide (i = 0) <;> rfl
  rw [hx]
  rcases Nat.mod_two_eq_zero_or_one l.toNat with hmod | hmod
  · have h0 : (l &&& (1 : UInt32)) = 0 := by
      apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
      change (l &&& (1 : UInt32)).toNat = 0
      rw [UInt32.toNat_and, show (1 : UInt32).toNat = 1 from rfl, Nat.and_one_is_mod, hmod]
    rw [h0]; decide
  · have h1 : (l &&& (1 : UInt32)) = 1 := by
      apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
      change (l &&& (1 : UInt32)).toNat = 1
      rw [UInt32.toNat_and, show (1 : UInt32).toNat = 1 from rfl, Nat.and_one_is_mod, hmod]
    rw [h1]; decide

theorem evalNode_ofNat2_eq {g : Aig} {ρ : Nat → Bool} {n : Nat} (hn : 2 * n < 2 ^ 32) :
    g.evalLit ρ (UInt32.ofNat (2 * n)) = g.evalNode ρ n := by
  unfold Aig.evalLit
  have hto : (UInt32.ofNat (2 * n)).toNat = 2 * n := by
    rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt hn]
  have hshr : ((UInt32.ofNat (2 * n)) >>> 1).toNat = n := by
    rw [UInt32.toNat_shiftRight, hto, show (1 : UInt32).toNat = 1 from rfl,
      show 1 % 32 = 1 from rfl, Nat.shiftRight_eq_div_pow, Nat.pow_one]
    omega
  have hand : (UInt32.ofNat (2 * n) &&& 1) = 0 := by
    apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
    change (UInt32.ofNat (2 * n) &&& 1).toNat = (0 : UInt32).toNat
    rw [UInt32.toNat_and, hto, show (1 : UInt32).toNat = 1 from rfl,
      show (0 : UInt32).toNat = 0 from rfl, Nat.and_one_is_mod]
    omega
  rw [hshr, hand]
  simp

private theorem setIfInBounds_getD {α : Type} (arr : Array α) (i j : Nat) (v d : α)
    (hi : i < arr.size) :
    (arr.set! i v).getD j d = if j = i then v else arr.getD j d := by
  by_cases hji : j = i
  · subst hji
    simp [Array.set!_eq_setIfInBounds, Array.getD_eq_getD_getElem?, hi]
  · simp [Array.set!_eq_setIfInBounds, Array.getD_eq_getD_getElem?, hji, Ne.symm hji]

private theorem substLit_lsr1 (subst : Array UInt32) (l : UInt32) :
    (substLit subst l >>> 1).toNat = ((subst.getD (l >>> 1).toNat 0) >>> 1).toNat := by
  unfold substLit
  rcases Nat.mod_two_eq_zero_or_one l.toNat with hm | hm
  · have h0 : (l &&& (1 : UInt32)) = 0 := by
      apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
      change (l &&& (1 : UInt32)).toNat = 0
      rw [UInt32.toNat_and, show (1 : UInt32).toNat = 1 from rfl, Nat.and_one_is_mod, hm]
    rw [h0, UInt32.xor_zero]
  · have h1 : (l &&& (1 : UInt32)) = 1 := by
      apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
      change (l &&& (1 : UInt32)).toNat = 1
      rw [UInt32.toNat_and, show (1 : UInt32).toNat = 1 from rfl, Nat.and_one_is_mod, hm]
    rw [h1, u32_lsr1_xor1]

theorem substLit_bound {orig newAig : Aig} {subst : Array UInt32} {cur : Nat}
    (hok : SubstOk orig newAig subst cur) (l : UInt32) (hl : (l >>> 1).toNat < cur) :
    (substLit subst l >>> 1).toNat < newAig.A + 1 + newAig.nodes.size := by
  rw [substLit_lsr1]
  exact hok.subst_bd _ hl

theorem substLit_eval {orig newAig : Aig} {subst : Array UInt32} {cur : Nat}
    (hok : SubstOk orig newAig subst cur) (l : UInt32)
    (hl : (l >>> 1).toNat < cur) (hcur : 2 * cur < 2 ^ 32) (ρ : Nat → Bool) :
    newAig.evalLit ρ (substLit subst l) = orig.evalLit ρ l := by
  unfold substLit
  have hsb := hok.subst_ok (l >>> 1).toNat hl ρ
  have h2n : 2 * (l >>> 1).toNat < 2 ^ 32 := by omega
  rw [evalNode_ofNat2_eq h2n] at hsb
  rcases Nat.mod_two_eq_zero_or_one l.toNat with hm | hm
  · have h0 : (l &&& (1 : UInt32)) = 0 := by
      apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
      change (l &&& (1 : UInt32)).toNat = 0
      rw [UInt32.toNat_and, show (1 : UInt32).toNat = 1 from rfl, Nat.and_one_is_mod, hm]
    have h0b : ((l &&& 1) != 0) = false := by rw [h0]; rfl
    rw [h0, UInt32.xor_zero, hsb]
    unfold Aig.evalLit
    rw [h0b]
    simp
  · have h1 : (l &&& (1 : UInt32)) = 1 := by
      apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
      change (l &&& (1 : UInt32)).toNat = 1
      rw [UInt32.toNat_and, show (1 : UInt32).toNat = 1 from rfl, Nat.and_one_is_mod, hm]
    have h1b : ((l &&& 1) != 0) = true := by rw [h1]; rfl
    rw [h1, Aig.evalLit_xor_one, hsb]
    unfold Aig.evalLit
    rw [h1b]
    simp

/-! ## 3. Pure `aigMkAnd` / `aigXor` / `aigOr` Correctness Lemmas -/

private theorem aigMkAnd_push_case (g : Aig) (l r : UInt32) (hint : Option Nat) :
    let res : Aig × UInt32 :=
      match hint with
      | some idx =>
        if checkStrashHint g l r idx then (g, UInt32.ofNat (2 * idx))
        else g.pushNode l r
      | none => g.pushNode l r
    g ≤ res.1 ∧
    (g.Wf → (l >>> 1).toNat < g.A + 1 + g.nodes.size →
      (r >>> 1).toNat < g.A + 1 + g.nodes.size → res.1.Wf) ∧
    res.1.nodes.size ≤ g.nodes.size + 1 ∧
    ((l >>> 1).toNat < g.A + 1 + g.nodes.size →
      (r >>> 1).toNat < g.A + 1 + g.nodes.size →
      2 * (g.A + 1 + g.nodes.size) < 2 ^ 32 →
      (res.2 >>> 1).toNat < res.1.A + 1 + res.1.nodes.size) ∧
    (g.Wf → ∀ ρ : Nat → Bool,
      (l >>> 1).toNat < g.A + 1 + g.nodes.size →
      (r >>> 1).toNat < g.A + 1 + g.nodes.size →
      2 * (g.A + 1 + g.nodes.size) < 2 ^ 32 →
      res.1.evalLit ρ res.2 = (g.evalLit ρ l && g.evalLit ρ r)) := by
  have hpush :
      g ≤ (g.pushNode l r).1 ∧
      (g.Wf → (l >>> 1).toNat < g.A + 1 + g.nodes.size →
        (r >>> 1).toNat < g.A + 1 + g.nodes.size → (g.pushNode l r).1.Wf) ∧
      (g.pushNode l r).1.nodes.size ≤ g.nodes.size + 1 ∧
      ((l >>> 1).toNat < g.A + 1 + g.nodes.size →
        (r >>> 1).toNat < g.A + 1 + g.nodes.size →
        2 * (g.A + 1 + g.nodes.size) < 2 ^ 32 →
        ((g.pushNode l r).2 >>> 1).toNat <
          (g.pushNode l r).1.A + 1 + (g.pushNode l r).1.nodes.size) ∧
      (g.Wf → ∀ ρ : Nat → Bool,
        (l >>> 1).toNat < g.A + 1 + g.nodes.size →
        (r >>> 1).toNat < g.A + 1 + g.nodes.size →
        2 * (g.A + 1 + g.nodes.size) < 2 ^ 32 →
        (g.pushNode l r).1.evalLit ρ (g.pushNode l r).2 =
          (g.evalLit ρ l && g.evalLit ρ r)) := by
    refine ⟨Aig.pushNode_extends g l r, fun hw hl hr => Aig.pushNode_wf hw hl hr, ?_, ?_, ?_⟩
    · simp [Aig.pushNode]
    · intro _ _ hbd
      have h2 : (g.pushNode l r).2.toNat = 2 * (g.A + 1 + g.nodes.size) := by
        simp [Aig.pushNode, UInt32.toNat_ofNat', Nat.mod_eq_of_lt hbd]
      rw [UInt32.toNat_shiftRight, h2, show (1 : UInt32).toNat = 1 from rfl,
        show 1 % 32 = 1 from rfl, Nat.shiftRight_eq_div_pow, Nat.pow_one]
      simp only [Aig.pushNode, Array.size_push]
      omega
    · intro hw ρ hl hr hbd
      exact Aig.pushNode_evalLit hw ρ hl hr hbd
  cases hint with
  | none => exact hpush
  | some idx =>
    dsimp only
    by_cases hchk : checkStrashHint g l r idx = true
    · simp only [hchk, ↓reduceIte]
      unfold checkStrashHint at hchk
      split at hchk
      · next hlt =>
        simp only [Bool.and_eq_true, beq_iff_eq] at hchk
        refine ⟨Aig.extends_rfl g, fun hw _ _ => hw, Nat.le_succ _, fun _ _ hbd => ?_,
          fun hw ρ _ _ hbd => ?_⟩
        · have h2i : 2 * idx < 2 ^ 32 := by omega
          have hto : (UInt32.ofNat (2 * idx)).toNat = 2 * idx := by
            rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt h2i]
          rw [UInt32.toNat_shiftRight, hto, show (1 : UInt32).toNat = 1 from rfl,
            show 1 % 32 = 1 from rfl, Nat.shiftRight_eq_div_pow, Nat.pow_one]
          omega
        · have h2i : 2 * idx < 2 ^ 32 := by omega
          have hidx_eq : idx = g.A + 1 + (idx - (g.A + 1)) := by omega
          rw [evalNode_ofNat2_eq h2i, hidx_eq, Aig.evalNode_gate hw ρ hlt.2, hchk.1, hchk.2]
      · simp at hchk
    · simp only [hchk, Bool.false_eq_true, ↓reduceIte]
      exact hpush

theorem aigMkAnd_props (g : Aig) (lhs rhs : UInt32) (hint : Option Nat) :
    let res := aigMkAnd g lhs rhs hint
    g ≤ res.1 ∧
    res.1.nodes.size ≤ g.nodes.size + 1 ∧
    (g.Wf → (lhs >>> 1).toNat < g.A + 1 + g.nodes.size →
      (rhs >>> 1).toNat < g.A + 1 + g.nodes.size → res.1.Wf) ∧
    ((lhs >>> 1).toNat < g.A + 1 + g.nodes.size →
      (rhs >>> 1).toNat < g.A + 1 + g.nodes.size →
      2 * (g.A + 1 + g.nodes.size) < 2 ^ 32 →
      (res.2 >>> 1).toNat < res.1.A + 1 + res.1.nodes.size) ∧
    (g.Wf → ∀ ρ : Nat → Bool,
      (lhs >>> 1).toNat < g.A + 1 + g.nodes.size →
      (rhs >>> 1).toNat < g.A + 1 + g.nodes.size →
      2 * (g.A + 1 + g.nodes.size) < 2 ^ 32 →
      res.1.evalLit ρ res.2 = (g.evalLit ρ lhs && g.evalLit ρ rhs)) := by
  unfold aigMkAnd
  by_cases h0 : (lhs == 0 || rhs == 0) = true
  · simp only [h0, ↓reduceIte]
    refine ⟨Aig.extends_rfl g, Nat.le_succ _, fun hw _ _ => hw,
      fun _ _ _ => by simp; omega, fun _ ρ _ _ _ => ?_⟩
    rw [Aig.evalLit_zero]
    rcases Bool.or_eq_true _ _ |>.mp h0 with h1 | h2
    · rw [beq_iff_eq.mp h1, Aig.evalLit_zero]; rfl
    · rw [beq_iff_eq.mp h2, Aig.evalLit_zero]; simp
  · simp only [h0, Bool.false_eq_true, ↓reduceIte]
    by_cases h1l : (lhs == 1) = true
    · simp only [h1l, ↓reduceIte]
      refine ⟨Aig.extends_rfl g, Nat.le_succ _, fun hw _ _ => hw, fun _ hr _ => hr,
        fun _ ρ _ _ _ => ?_⟩
      rw [beq_iff_eq.mp h1l, Aig.evalLit_one, Bool.true_and]
    · simp only [h1l, Bool.false_eq_true, ↓reduceIte]
      by_cases h1r : (rhs == 1) = true
      · simp only [h1r, ↓reduceIte]
        refine ⟨Aig.extends_rfl g, Nat.le_succ _, fun hw _ _ => hw, fun hl _ _ => hl,
          fun _ ρ _ _ _ => ?_⟩
        rw [beq_iff_eq.mp h1r, Aig.evalLit_one, Bool.and_true]
      · simp only [h1r, Bool.false_eq_true, ↓reduceIte]
        by_cases heq : (lhs == rhs) = true
        · simp only [heq, ↓reduceIte]
          refine ⟨Aig.extends_rfl g, Nat.le_succ _, fun hw _ _ => hw, fun hl _ _ => hl,
            fun _ ρ _ _ _ => ?_⟩
          rw [beq_iff_eq.mp heq, Bool.and_self]
        · simp only [heq, Bool.false_eq_true, ↓reduceIte]
          by_cases hcomp : (lhs == (rhs ^^^ 1)) = true
          · simp only [hcomp, ↓reduceIte]
            refine ⟨Aig.extends_rfl g, Nat.le_succ _, fun hw _ _ => hw,
              fun _ _ _ => by simp; omega, fun _ ρ _ _ _ => ?_⟩
            rw [beq_iff_eq.mp hcomp, Aig.evalLit_zero, Aig.evalLit_xor_one]
            cases g.evalLit ρ rhs <;> rfl
          · simp only [hcomp, Bool.false_eq_true, ↓reduceIte]
            by_cases hgt : lhs > rhs
            · simp only [hgt, ↓reduceIte]
              have hp := aigMkAnd_push_case g rhs lhs hint
              dsimp only at hp
              refine ⟨hp.1, hp.2.2.1, fun hw hl hr => hp.2.1 hw hr hl,
                fun hl hr hbd => hp.2.2.2.1 hr hl hbd,
                fun hw ρ hl hr hbd =>
                  (hp.2.2.2.2 hw ρ hr hl hbd).trans (Bool.and_comm _ _)⟩
            · simp only [hgt, ↓reduceIte]
              have hp := aigMkAnd_push_case g lhs rhs hint
              dsimp only at hp
              refine ⟨hp.1, hp.2.2.1, hp.2.1, hp.2.2.2.1, hp.2.2.2.2⟩

theorem aigMkAnd_extends (g : Aig) (lhs rhs : UInt32) (hint : Option Nat) :
    g ≤ (aigMkAnd g lhs rhs hint).1 := (aigMkAnd_props g lhs rhs hint).1

theorem aigMkAnd_size_le (g : Aig) (lhs rhs : UInt32) (hint : Option Nat) :
    (aigMkAnd g lhs rhs hint).1.nodes.size ≤ g.nodes.size + 1 :=
  (aigMkAnd_props g lhs rhs hint).2.1

theorem aigMkAnd_wf {g : Aig} (hwf : g.Wf) {lhs rhs : UInt32} (hint : Option Nat)
    (hl : (lhs >>> 1).toNat < g.A + 1 + g.nodes.size)
    (hr : (rhs >>> 1).toNat < g.A + 1 + g.nodes.size) :
    (aigMkAnd g lhs rhs hint).1.Wf :=
  (aigMkAnd_props g lhs rhs hint).2.2.1 hwf hl hr

theorem aigMkAnd_bound {g : Aig} {lhs rhs : UInt32} (hint : Option Nat)
    (hl : (lhs >>> 1).toNat < g.A + 1 + g.nodes.size)
    (hr : (rhs >>> 1).toNat < g.A + 1 + g.nodes.size)
    (hbound : 2 * (g.A + 1 + g.nodes.size) < 2 ^ 32) :
    let res := aigMkAnd g lhs rhs hint
    (res.2 >>> 1).toNat < res.1.A + 1 + res.1.nodes.size :=
  (aigMkAnd_props g lhs rhs hint).2.2.2.1 hl hr hbound

theorem aigMkAnd_evalLit {g : Aig} (hwf : g.Wf) (ρ : Nat → Bool) {lhs rhs : UInt32}
    (hint : Option Nat)
    (hl : (lhs >>> 1).toNat < g.A + 1 + g.nodes.size)
    (hr : (rhs >>> 1).toNat < g.A + 1 + g.nodes.size)
    (hbound : 2 * (g.A + 1 + g.nodes.size) < 2 ^ 32) :
    let res := aigMkAnd g lhs rhs hint
    res.1.evalLit ρ res.2 = (g.evalLit ρ lhs && g.evalLit ρ rhs) :=
  (aigMkAnd_props g lhs rhs hint).2.2.2.2 hwf ρ hl hr hbound

theorem aigMkAndStrash_props (g : Aig) (lhs rhs : UInt32) :
    let res := aigMkAndStrash g lhs rhs
    g ≤ res.1 ∧
    res.1.nodes.size ≤ g.nodes.size + 1 ∧
    (g.Wf → (lhs >>> 1).toNat < g.A + 1 + g.nodes.size →
      (rhs >>> 1).toNat < g.A + 1 + g.nodes.size → res.1.Wf) ∧
    ((lhs >>> 1).toNat < g.A + 1 + g.nodes.size →
      (rhs >>> 1).toNat < g.A + 1 + g.nodes.size →
      2 * (g.A + 1 + g.nodes.size) < 2 ^ 32 →
      (res.2 >>> 1).toNat < res.1.A + 1 + res.1.nodes.size) ∧
    (g.Wf → ∀ ρ : Nat → Bool,
      (lhs >>> 1).toNat < g.A + 1 + g.nodes.size →
      (rhs >>> 1).toNat < g.A + 1 + g.nodes.size →
      2 * (g.A + 1 + g.nodes.size) < 2 ^ 32 →
      res.1.evalLit ρ res.2 = (g.evalLit ρ lhs && g.evalLit ρ rhs)) :=
  aigMkAnd_props g lhs rhs _

private theorem aigXor_core_ok (step : Aig → UInt32 → UInt32 → Aig × UInt32)
    (hstep : ∀ g a b,
      let res := step g a b
      g ≤ res.1 ∧ res.1.nodes.size ≤ g.nodes.size + 1 ∧
      (g.Wf → (a >>> 1).toNat < g.A + 1 + g.nodes.size →
        (b >>> 1).toNat < g.A + 1 + g.nodes.size → res.1.Wf) ∧
      ((a >>> 1).toNat < g.A + 1 + g.nodes.size →
        (b >>> 1).toNat < g.A + 1 + g.nodes.size →
        2 * (g.A + 1 + g.nodes.size) < 2 ^ 32 →
        (res.2 >>> 1).toNat < res.1.A + 1 + res.1.nodes.size) ∧
      (g.Wf → ∀ ρ : Nat → Bool,
        (a >>> 1).toNat < g.A + 1 + g.nodes.size →
        (b >>> 1).toNat < g.A + 1 + g.nodes.size →
        2 * (g.A + 1 + g.nodes.size) < 2 ^ 32 →
        res.1.evalLit ρ res.2 = (g.evalLit ρ a && g.evalLit ρ b)))
    {g : Aig} (hwf : g.Wf) (ρ : Nat → Bool) {a b : UInt32}
    (ha : (a >>> 1).toNat < g.A + 1 + g.nodes.size)
    (hb : (b >>> 1).toNat < g.A + 1 + g.nodes.size)
    (hbd : 2 * (g.A + 1 + g.nodes.size + 3) < 2 ^ 32) :
    let (g1, nab) := step g a b
    let (g2, naNb) := step g1 (a ^^^ 1) (b ^^^ 1)
    let res := step g2 (nab ^^^ 1) (naNb ^^^ 1)
    g ≤ res.1 ∧ res.1.Wf ∧ res.1.nodes.size ≤ g.nodes.size + 3 ∧
    (res.2 >>> 1).toNat < res.1.A + 1 + res.1.nodes.size ∧
    res.1.evalLit ρ res.2 = (g.evalLit ρ a != g.evalLit ρ b) := by
  have p1 := hstep g a b
  have he1 := p1.1
  have hsz1 := p1.2.1
  have hw1 := p1.2.2.1 hwf ha hb
  have hbd1 := p1.2.2.2.1 ha hb (by omega)
  have ha1 : ((a ^^^ 1) >>> 1).toNat < (step g a b).1.A + 1 + (step g a b).1.nodes.size := by
    rw [u32_lsr1_xor1]; have := he1.1; have := he1.2.1; omega
  have hb1 : ((b ^^^ 1) >>> 1).toNat < (step g a b).1.A + 1 + (step g a b).1.nodes.size := by
    rw [u32_lsr1_xor1]; have := he1.1; have := he1.2.1; omega
  have p2 := hstep (step g a b).1 (a ^^^ 1) (b ^^^ 1)
  have he2 := p2.1
  have hsz2 := p2.2.1
  have hw2 := p2.2.2.1 hw1 ha1 hb1
  have hbd2 := p2.2.2.2.1 ha1 hb1 (by have := he1.1; omega)
  have hbd1' : (((step g a b).2 ^^^ 1) >>> 1).toNat <
      (step (step g a b).1 (a ^^^ 1) (b ^^^ 1)).1.A + 1 +
      (step (step g a b).1 (a ^^^ 1) (b ^^^ 1)).1.nodes.size := by
    rw [u32_lsr1_xor1]; have := he2.1; have := he2.2.1; omega
  have hbd2' : (((step (step g a b).1 (a ^^^ 1) (b ^^^ 1)).2 ^^^ 1) >>> 1).toNat <
      (step (step g a b).1 (a ^^^ 1) (b ^^^ 1)).1.A + 1 +
      (step (step g a b).1 (a ^^^ 1) (b ^^^ 1)).1.nodes.size := by
    rw [u32_lsr1_xor1]; exact hbd2
  have p3 := hstep (step (step g a b).1 (a ^^^ 1) (b ^^^ 1)).1
    ((step g a b).2 ^^^ 1) ((step (step g a b).1 (a ^^^ 1) (b ^^^ 1)).2 ^^^ 1)
  have h2bd2 : 2 * ((step (step g a b).1 (a ^^^ 1) (b ^^^ 1)).1.A + 1 +
      (step (step g a b).1 (a ^^^ 1) (b ^^^ 1)).1.nodes.size) < 2 ^ 32 := by
    have := he1.1; have := he2.1; omega
  dsimp only
  refine ⟨Aig.extends_trans he1 (Aig.extends_trans he2 p3.1),
    p3.2.2.1 hw2 hbd1' hbd2', by have := p3.2.1; omega,
    p3.2.2.2.1 hbd1' hbd2' h2bd2, ?_⟩
  have ha0 : ((a ^^^ 1) >>> 1).toNat < g.A + 1 + g.nodes.size := by rw [u32_lsr1_xor1]; exact ha
  have hb0 : ((b ^^^ 1) >>> 1).toNat < g.A + 1 + g.nodes.size := by rw [u32_lsr1_xor1]; exact hb
  rw [p3.2.2.2.2 hw2 ρ hbd1' hbd2' h2bd2, Aig.evalLit_xor_one, Aig.evalLit_xor_one,
    Aig.evalLit_extend_node he2 hbd1,
    p2.2.2.2.2 hw1 ρ ha1 hb1 (by have := he1.1; omega),
    p1.2.2.2.2 hwf ρ ha hb (by omega),
    Aig.evalLit_extend_node he1 ha0, Aig.evalLit_extend_node he1 hb0,
    Aig.evalLit_xor_one, Aig.evalLit_xor_one]
  cases g.evalLit ρ a <;> cases g.evalLit ρ b <;> rfl

theorem aigXor_ok {g : Aig} (hwf : g.Wf) (ρ : Nat → Bool) {a b : UInt32}
    (ha : (a >>> 1).toNat < g.A + 1 + g.nodes.size)
    (hb : (b >>> 1).toNat < g.A + 1 + g.nodes.size)
    (hbd : 2 * (g.A + 1 + g.nodes.size + 3) < 2 ^ 32) :
    let res := aigXor g a b
    g ≤ res.1 ∧ res.1.Wf ∧ res.1.nodes.size ≤ g.nodes.size + 3 ∧
    (res.2 >>> 1).toNat < res.1.A + 1 + res.1.nodes.size ∧
    res.1.evalLit ρ res.2 = (g.evalLit ρ a != g.evalLit ρ b) :=
  aigXor_core_ok (fun g l r => aigMkAnd g l r none)
    (fun g l r => aigMkAnd_props g l r none) hwf ρ ha hb hbd

theorem aigXorStrash_ok {g : Aig} (hwf : g.Wf) (ρ : Nat → Bool) {a b : UInt32}
    (ha : (a >>> 1).toNat < g.A + 1 + g.nodes.size)
    (hb : (b >>> 1).toNat < g.A + 1 + g.nodes.size)
    (hbd : 2 * (g.A + 1 + g.nodes.size + 3) < 2 ^ 32) :
    let res := aigXorStrash g a b
    g ≤ res.1 ∧ res.1.Wf ∧ res.1.nodes.size ≤ g.nodes.size + 3 ∧
    (res.2 >>> 1).toNat < res.1.A + 1 + res.1.nodes.size ∧
    res.1.evalLit ρ res.2 = (g.evalLit ρ a != g.evalLit ρ b) :=
  aigXor_core_ok aigMkAndStrash aigMkAndStrash_props hwf ρ ha hb hbd

private theorem aigOr_core_ok (step : Aig → UInt32 → UInt32 → Aig × UInt32)
    (hstep : ∀ g a b,
      let res := step g a b
      g ≤ res.1 ∧ res.1.nodes.size ≤ g.nodes.size + 1 ∧
      (g.Wf → (a >>> 1).toNat < g.A + 1 + g.nodes.size →
        (b >>> 1).toNat < g.A + 1 + g.nodes.size → res.1.Wf) ∧
      ((a >>> 1).toNat < g.A + 1 + g.nodes.size →
        (b >>> 1).toNat < g.A + 1 + g.nodes.size →
        2 * (g.A + 1 + g.nodes.size) < 2 ^ 32 →
        (res.2 >>> 1).toNat < res.1.A + 1 + res.1.nodes.size) ∧
      (g.Wf → ∀ ρ : Nat → Bool,
        (a >>> 1).toNat < g.A + 1 + g.nodes.size →
        (b >>> 1).toNat < g.A + 1 + g.nodes.size →
        2 * (g.A + 1 + g.nodes.size) < 2 ^ 32 →
        res.1.evalLit ρ res.2 = (g.evalLit ρ a && g.evalLit ρ b)))
    {g : Aig} (hwf : g.Wf) (ρ : Nat → Bool) {a b : UInt32}
    (ha : (a >>> 1).toNat < g.A + 1 + g.nodes.size)
    (hb : (b >>> 1).toNat < g.A + 1 + g.nodes.size)
    (hbd : 2 * (g.A + 1 + g.nodes.size) < 2 ^ 32) :
    let (g1, nand) := step g (a ^^^ 1) (b ^^^ 1)
    let res := (g1, nand ^^^ 1)
    g ≤ res.1 ∧ res.1.Wf ∧ res.1.nodes.size ≤ g.nodes.size + 1 ∧
    (res.2 >>> 1).toNat < res.1.A + 1 + res.1.nodes.size ∧
    res.1.evalLit ρ res.2 = (g.evalLit ρ a || g.evalLit ρ b) := by
  have p := hstep g (a ^^^ 1) (b ^^^ 1)
  have ha1 : ((a ^^^ 1) >>> 1).toNat < g.A + 1 + g.nodes.size := by rw [u32_lsr1_xor1]; exact ha
  have hb1 : ((b ^^^ 1) >>> 1).toNat < g.A + 1 + g.nodes.size := by rw [u32_lsr1_xor1]; exact hb
  dsimp only
  refine ⟨p.1, p.2.2.1 hwf ha1 hb1, p.2.1,
    by rw [u32_lsr1_xor1]; exact p.2.2.2.1 ha1 hb1 hbd, ?_⟩
  rw [Aig.evalLit_xor_one, p.2.2.2.2 hwf ρ ha1 hb1 hbd, Aig.evalLit_xor_one, Aig.evalLit_xor_one]
  cases g.evalLit ρ a <;> cases g.evalLit ρ b <;> rfl

theorem aigOr_ok {g : Aig} (hwf : g.Wf) (ρ : Nat → Bool) {a b : UInt32}
    (ha : (a >>> 1).toNat < g.A + 1 + g.nodes.size)
    (hb : (b >>> 1).toNat < g.A + 1 + g.nodes.size)
    (hbd : 2 * (g.A + 1 + g.nodes.size) < 2 ^ 32) :
    let res := aigOr g a b
    g ≤ res.1 ∧ res.1.Wf ∧ res.1.nodes.size ≤ g.nodes.size + 1 ∧
    (res.2 >>> 1).toNat < res.1.A + 1 + res.1.nodes.size ∧
    res.1.evalLit ρ res.2 = (g.evalLit ρ a || g.evalLit ρ b) :=
  aigOr_core_ok (fun g l r => aigMkAnd g l r none)
    (fun g l r => aigMkAnd_props g l r none) hwf ρ ha hb hbd

theorem aigOrStrash_ok {g : Aig} (hwf : g.Wf) (ρ : Nat → Bool) {a b : UInt32}
    (ha : (a >>> 1).toNat < g.A + 1 + g.nodes.size)
    (hb : (b >>> 1).toNat < g.A + 1 + g.nodes.size)
    (hbd : 2 * (g.A + 1 + g.nodes.size) < 2 ^ 32) :
    let res := aigOrStrash g a b
    g ≤ res.1 ∧ res.1.Wf ∧ res.1.nodes.size ≤ g.nodes.size + 1 ∧
    (res.2 >>> 1).toNat < res.1.A + 1 + res.1.nodes.size ∧
    res.1.evalLit ρ res.2 = (g.evalLit ρ a || g.evalLit ρ b) :=
  aigOr_core_ok aigMkAndStrash aigMkAndStrash_props hwf ρ ha hb hbd

/-! ## 4. Working-AIG Strash, Overwrite (`substUpdate`), & Miter Fold Soundness -/

theorem initSubst_ok {orig : Aig} (hwf : orig.Wf)
    (hbd : orig.A + 1 + orig.nodes.size < cecMaxNodes) :
    let (newAig, subst, cur) := initSubst orig
    SubstOk orig newAig subst cur ∧ newAig.nodes.size ≤ cur - (orig.A + 1) := by
  dsimp only [initSubst]
  refine ⟨⟨hwf, fun _ hi => by simp at hi, rfl, Nat.le_refl _, by omega, by simp, ?_, ?_⟩,
    by simp⟩
  · intro n hn
    have hlt : n < orig.A + 1 + orig.nodes.size := by omega
    simp only [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn]
    split
    · split
      · simp only [Option.getD_some]
        have h2n : 2 * n < 2 ^ 32 := by unfold cecMaxNodes at hbd; omega
        have hto : (UInt32.ofNat (2 * n)).toNat = 2 * n := by
          rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt h2n]
        rw [UInt32.toNat_shiftRight, hto, show (1 : UInt32).toNat = 1 from rfl,
          show 1 % 32 = 1 from rfl, Nat.shiftRight_eq_div_pow, Nat.pow_one]
        omega
      · omega
    · omega
  · intro n hn ρ
    have hlt : n < orig.A + 1 + orig.nodes.size := by omega
    simp only [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn]
    split
    · split
      · simp only [Option.getD_some]
        have h2n : 2 * n < 2 ^ 32 := by unfold cecMaxNodes at hbd; omega
        rw [evalNode_ofNat2_eq h2n, evalNode_ofNat2_eq h2n]
        by_cases hn0 : n = 0
        · subst hn0; rw [Aig.evalNode_zero, Aig.evalNode_zero]
        · rw [Aig.evalNode_atom _ _ (by omega) (by omega),
            Aig.evalNode_atom _ _ (by omega) (by omega)]
      · omega
    · omega

theorem substOk_extend {orig g g' : Aig} {subst : Array UInt32} {cur : Nat}
    (hok : SubstOk orig g subst cur) (hext : g ≤ g') (hwf' : g'.Wf) :
    SubstOk orig g' subst cur :=
  ⟨hok.orig_wf, hwf', by rw [← hext.1, hok.atoms_eq], hok.cur_ge, hok.cur_le,
    hok.subst_sz,
    fun n hn => by have hb := hok.subst_bd n hn; obtain ⟨hA, hle, _⟩ := hext; omega,
    fun n hn ρ => by
      rw [Aig.evalLit_extend_node hext (hok.subst_bd n hn)]; exact hok.subst_ok n hn ρ⟩

/-- Soundness of overwriting `subst[target] := r_w` in working-AIG coordinates (no `just_ref`). -/
theorem substUpdate_ok {orig newAig : Aig} {subst : Array UInt32} {cur : Nat}
    (hok : SubstOk orig newAig subst cur) {target : Nat} {r_w : UInt32}
    (ht : target < cur)
    (hr_bd : (r_w >>> 1).toNat < newAig.A + 1 + newAig.nodes.size)
    (heq : ∀ ρ : Nat → Bool, newAig.evalLit ρ (subst.getD target 0) = newAig.evalLit ρ r_w) :
    SubstOk orig newAig (subst.set! target r_w) cur := by
  have hsz_lt : target < subst.size := by rw [hok.subst_sz]; have := hok.cur_le; omega
  refine ⟨hok.orig_wf, hok.new_wf, hok.atoms_eq, hok.cur_ge, hok.cur_le,
    by simp [hok.subst_sz], ?_, ?_⟩
  · intro n hn
    rw [setIfInBounds_getD _ _ _ _ _ hsz_lt]
    split
    · exact hr_bd
    · exact hok.subst_bd n hn
  · intro n hn ρ
    rw [setIfInBounds_getD _ _ _ _ _ hsz_lt]
    split
    · next hnt => subst hnt; rw [← heq ρ]; exact hok.subst_ok n hn ρ
    · exact hok.subst_ok n hn ρ

/-- Batch working-AIG overwrite for parallel `(target, rhs)` pairs (`EQUIV_ART_CUT`). -/
theorem substUpdateList_ok {orig newAig : Aig} {cur : Nat}
    (subst : Array UInt32) (hok : SubstOk orig newAig subst cur)
    (targets : List Nat) (rhs : List UInt32) (hlen : targets.length = rhs.length)
    (ht_bd : ∀ t ∈ targets, t < cur)
    (hr_bd : ∀ r ∈ rhs, (r >>> 1).toNat < newAig.A + 1 + newAig.nodes.size)
    (heq : ∀ j (hj : j < targets.length) (ρ : Nat → Bool),
      newAig.evalLit ρ (subst.getD targets[j] 0) = newAig.evalLit ρ (rhs[j]'(hlen ▸ hj)))
    (hnodup : targets.Nodup) :
    SubstOk orig newAig (substUpdateList subst targets rhs) cur := by
  induction targets generalizing subst rhs with
  | nil => cases rhs <;> simp_all [substUpdateList]
  | cons t ts ih =>
    cases rhs with
    | nil => simp at hlen
    | cons r rs =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      rw [List.nodup_cons] at hnodup
      have hok1 := substUpdate_ok hok (ht_bd t (by simp)) (hr_bd r (by simp))
        (fun ρ => heq 0 (by simp) ρ)
      refine ih (subst.set! t r) hok1 rs hlen (fun t' ht' => ht_bd t' (by simp [ht']))
        (fun r' hr' => hr_bd r' (by simp [hr'])) (fun j hj ρ => ?_) hnodup.2
      have hne : ts[j] ≠ t := fun h => hnodup.1 (h ▸ List.getElem_mem hj)
      have hlt : t < subst.size := by
        rw [hok.subst_sz]; have := hok.cur_le; have := ht_bd t (by simp); omega
      rw [setIfInBounds_getD _ _ _ _ _ hlt]
      simp only [hne, ↓reduceIte]
      exact heq (j + 1) (Nat.succ_lt_succ hj) ρ

/-- Single forward strash step correctness in working-AIG coordinates. -/
theorem strashStep_ok {orig newAig : Aig} {subst : Array UInt32} {cur : Nat}
    (hok : SubstOk orig newAig subst cur) (hint : Option Nat)
    (hsz : newAig.nodes.size ≤ cur - (orig.A + 1))
    (hlt : cur < orig.A + 1 + orig.nodes.size)
    (horig_bd : orig.A + 1 + orig.nodes.size < cecMaxNodes) :
    let (newAig', subst', cur') := strashStep orig newAig subst cur hint
    SubstOk orig newAig' subst' cur' ∧
    newAig ≤ newAig' ∧
    newAig'.nodes.size ≤ cur' - (orig.A + 1) := by
  unfold cecMaxNodes at horig_bd
  have hcur_ge := hok.cur_ge
  have hcur_bd : 2 * cur < 2 ^ 32 := by omega
  have hsz_lt : cur < subst.size := by rw [hok.subst_sz]; exact hlt
  have hi : cur - (orig.A + 1) < orig.nodes.size := by omega
  have hgate : orig.nodes.getD (cur - (orig.A + 1)) (0, 0) =
      orig.nodes[cur - (orig.A + 1)]'hi := by
    simp [Array.getD_eq_getD_getElem?, hi]
  have hwf_gate := hok.orig_wf (cur - (orig.A + 1)) hi
  rw [show orig.A + 1 + (cur - (orig.A + 1)) = cur by omega] at hwf_gate
  have hl0 := substLit_bound hok _ hwf_gate.1
  have hl1 := substLit_bound hok _ hwf_gate.2
  have hnew_bd : 2 * (newAig.A + 1 + newAig.nodes.size) < 2 ^ 32 := by
    rw [hok.atoms_eq]; omega
  unfold strashStep
  rw [hgate]
  have hm := aigMkAnd_props newAig
    (substLit subst (orig.nodes[cur - (orig.A + 1)]'hi).1)
    (substLit subst (orig.nodes[cur - (orig.A + 1)]'hi).2) hint
  dsimp only at hm ⊢
  obtain ⟨hext, hmsz, hmwf, hmbd, hmev⟩ := hm
  refine ⟨⟨hok.orig_wf, hmwf hok.new_wf hl0 hl1, by rw [← hext.1, hok.atoms_eq],
      by omega, by omega, by simp [hok.subst_sz], ?_, ?_⟩, hext, by omega⟩
  · intro n hn
    rw [setIfInBounds_getD _ _ _ _ _ hsz_lt]
    split
    · exact hmbd hl0 hl1 hnew_bd
    · have hnbd := hok.subst_bd n (by omega)
      obtain ⟨hA, hle, _⟩ := hext
      omega
  · intro n hn ρ
    rw [setIfInBounds_getD _ _ _ _ _ hsz_lt]
    split
    · next heq =>
      have hn_eq : n = cur := heq
      subst heq
      rw [hmev hok.new_wf ρ hl0 hl1 hnew_bd, substLit_eval hok _ hwf_gate.1 hcur_bd ρ,
        substLit_eval hok _ hwf_gate.2 hcur_bd ρ]
      have heval0 := Aig.evalNode_gate hok.orig_wf ρ hi
      have hcur_eq : orig.A + 1 + (n - (orig.A + 1)) = n := by omega
      rw [hcur_eq] at heval0
      rw [evalNode_ofNat2_eq hcur_bd, heval0]
    · have hnbd := hok.subst_bd n (by omega)
      rw [Aig.evalLit_extend_node hext hnbd]
      exact hok.subst_ok n (by omega) ρ

/-- Multi-step forward strash range correctness (`strashRange`). -/
theorem strashRange_ok {orig : Aig} (stopNode : Nat)
    (hstop : stopNode ≤ orig.A + 1 + orig.nodes.size)
    (horig_bd : orig.A + 1 + orig.nodes.size < cecMaxNodes)
    (newAig : Aig) (subst : Array UInt32) (cur : Nat)
    (hok : SubstOk orig newAig subst cur)
    (hsz : newAig.nodes.size ≤ cur - (orig.A + 1)) :
    let (newAig', subst', cur') := strashRange orig stopNode newAig subst cur
    SubstOk orig newAig' subst' cur' ∧
    newAig ≤ newAig' ∧
    newAig'.nodes.size ≤ cur' - (orig.A + 1) ∧
    (cur ≤ stopNode → cur' = stopNode) := by
  dsimp only
  rw [strashRange]
  split
  · next hlt =>
    have h1 := strashStep_ok hok
      (let gate := orig.nodes.getD (cur - (orig.A + 1)) (0, 0)
       let s0 := substLit subst gate.1
       let s1 := substLit subst gate.2
       let (l, r) := if s0 > s1 then (s1, s0) else (s0, s1)
       findStrashGate newAig l r)
      hsz (by omega) horig_bd
    dsimp only [strashStep] at h1
    have h2 := strashRange_ok stopNode hstop horig_bd _ _ (cur + 1) h1.1 h1.2.2
    refine ⟨h2.1, Aig.extends_trans h1.2.1 h2.2.1, h2.2.2.1, fun _ => h2.2.2.2 (by omega)⟩
  · next hge =>
    exact ⟨hok, Aig.extends_rfl newAig, hsz, fun hle => by omega⟩
termination_by stopNode - cur

/-- Miter XOR-OR folding soundness over all output pairs. -/
theorem foldMiterXor_ok {orig g : Aig} (hwf : g.Wf) (ρ : Nat → Bool) {subst : Array UInt32}
    (hok : SubstOk orig g subst (orig.A + 1 + orig.nodes.size))
    (outs : List (UInt32 × UInt32)) (acc : UInt32)
    (houts : ∀ p ∈ outs, (p.1 >>> 1).toNat < orig.A + 1 + orig.nodes.size ∧
      (p.2 >>> 1).toNat < orig.A + 1 + orig.nodes.size)
    (hacc : (acc >>> 1).toNat < g.A + 1 + g.nodes.size)
    (hbd : 2 * (g.A + 1 + g.nodes.size + 4 * outs.length) < 2 ^ 32)
    (hcur_bd : 2 * (orig.A + 1 + orig.nodes.size) < 2 ^ 32) :
    let res := foldMiterXor g subst acc outs
    g ≤ res.1 ∧
    res.1.Wf ∧
    res.1.nodes.size ≤ g.nodes.size + 4 * outs.length ∧
    (res.2 >>> 1).toNat < res.1.A + 1 + res.1.nodes.size ∧
    res.1.evalLit ρ res.2 =
      (g.evalLit ρ acc || outs.any (fun p => orig.evalLit ρ p.1 != orig.evalLit ρ p.2)) := by
  induction outs generalizing g acc with
  | nil =>
    unfold foldMiterXor; dsimp only
    exact ⟨Aig.extends_rfl g, hwf, by simp, hacc, by simp⟩
  | cons p rest ih =>
    rcases p with ⟨l, r⟩
    have hlr := houts (l, r) (by simp)
    have hsl := substLit_bound hok l hlr.1
    have hsr := substLit_bound hok r hlr.2
    have hlen_c : ((l, r) :: rest).length = rest.length + 1 := rfl
    have hpx := aigXorStrash_ok hwf ρ hsl hsr (by omega)
    dsimp only at hpx
    obtain ⟨hex, hbx, hszx, hbdx, hevx⟩ := hpx
    have hacc1 : (acc >>> 1).toNat <
        (aigXorStrash g (substLit subst l) (substLit subst r)).1.A + 1 +
        (aigXorStrash g (substLit subst l) (substLit subst r)).1.nodes.size := by
      obtain ⟨hA, hle, _⟩ := hex; omega
    have h2o : 2 * ((aigXorStrash g (substLit subst l) (substLit subst r)).1.A + 1 +
        (aigXorStrash g (substLit subst l) (substLit subst r)).1.nodes.size) < 2 ^ 32 := by
      obtain ⟨hA, _⟩ := hex; omega
    have hpo := aigOrStrash_ok hbx ρ hacc1 hbdx h2o
    dsimp only at hpo
    obtain ⟨heo, hbo, hszo, hbdo, hevo⟩ := hpo
    have hext12 := Aig.extends_trans hex heo
    have hok2 := substOk_extend hok hext12 hbo
    have hbd_ih : 2 * ((aigOrStrash (aigXorStrash g (substLit subst l) (substLit subst r)).1
        acc (aigXorStrash g (substLit subst l) (substLit subst r)).2).1.A + 1 +
        (aigOrStrash (aigXorStrash g (substLit subst l) (substLit subst r)).1
          acc (aigXorStrash g (substLit subst l) (substLit subst r)).2).1.nodes.size +
        4 * rest.length) < 2 ^ 32 := by
      obtain ⟨hA1, _⟩ := hex; obtain ⟨hA2, _⟩ := heo; omega
    have ih' := ih hbo hok2 _ (fun q hq => houts q (by simp [hq])) hbdo hbd_ih
    unfold foldMiterXor; dsimp only
    refine ⟨Aig.extends_trans hext12 ih'.1, ih'.2.1,
      by obtain ⟨_, _, hsz', _⟩ := ih'; omega, ih'.2.2.2.1, ?_⟩
    rw [ih'.2.2.2.2, hevo, Aig.evalLit_extend_node hex hacc, hevx,
      substLit_eval hok l hlr.1 hcur_bd ρ, substLit_eval hok r hlr.2 hcur_bd ρ]
    simp only [List.any_cons, Bool.or_assoc]

end

end LeanQbe.T.Examples.Cec.Model
