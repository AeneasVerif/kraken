/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.Ref.Aig
public import LeanQbe.T.Examples.Cec.Ref.Miter
public import LeanQbe.T.Examples.Cec.Model.Strash
public import LeanQbe.T.Examples.Cec.Seq.Model

/-!
# Three-Valued Kleene Logic, 3-Valued AIG Semantics, & Dual-Rail Encoding (`Cec.Seq.TernaryLogic`)

Foundational 3-valued (`0/1/X`) logic and dual-rail (`Bool × Bool`) AIG constructions:
- `Tri` (`false | true | x`), information ordering (`Refines : Tri → Bool → Prop` and
  `TriRefines : Tri → Tri → Prop`), monotone Kleene strong 3-valued gate semantics
  (`triNot`, `triAnd`, `triOr`, `triXor`, `triMux`, `triMuxAig`), and `TriBits` vectors.
- Kleene strong 3-valued AIG evaluation (`aigEvalNodeTri`, `aigEvalLitTri`) with Boolean
  agreement (`aigEvalLitTri_ofBool`) and monotonicity (`aigEvalLitTri_mono`,
  `aigEvalLitTri_refines`).
- Dual-rail 2-valued encoding (`DualRail` = `(val, defBit)`), exact correspondence theorems
  for all dual-rail Boolean gates (`drNot`, `drAnd`, `drOr`, `drXor`, `drMux`, `drMuxAig`),
  and dual-rail AIG constructors + compiler (`aigDrAnd`, `aigDrOr`, `aigDrXor`,
  `aigCompileDualRail`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cec.Seq

open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Cec.Ref
open LeanQbe.T.Examples.Cec.Model

@[expose] public section

/-! ## 1. Three-Valued Logic (`Tri`), Information Ordering, & Kleene Gate Semantics -/

/-- Three-valued Kleene logic value (`false`, `true`, or unknown/don't-care `x`). -/
inductive Tri where
  | false
  | true
  | x
  deriving DecidableEq, Repr

namespace Tri

/-- Embed a 2-valued `Bool` into `Tri`. -/
def ofBool : Bool → Tri
  | Bool.false => .false
  | Bool.true => .true

@[simp] theorem ofBool_false : ofBool Bool.false = .false := rfl
@[simp] theorem ofBool_true : ofBool Bool.true = .true := rfl

theorem ofBool_injective : Function.Injective ofBool := by
  intro a b h
  cases a <;> cases b <;> simp_all

@[simp] theorem ofBool_inj {a b : Bool} : ofBool a = ofBool b ↔ a = b :=
  ofBool_injective.eq_iff

@[simp] theorem ofBool_ne_x (b : Bool) : ofBool b ≠ .x := by
  cases b <;> simp

@[simp] theorem x_ne_ofBool (b : Bool) : .x ≠ ofBool b := by
  cases b <;> simp

end Tri

/-- Refinement relation between a 3-valued specification `spec` and a 2-valued implementation
`impl`: wherever `spec` is definite (`false` or `true`), `impl` must agree. -/
def Refines (spec : Tri) (impl : Bool) : Prop :=
  match spec with
  | .false => impl = false
  | .true => impl = true
  | .x => True

@[simp] theorem refines_x (impl : Bool) : Refines .x impl := trivial

@[simp] theorem refines_false (impl : Bool) : Refines .false impl ↔ impl = false := Iff.rfl

@[simp] theorem refines_true (impl : Bool) : Refines .true impl ↔ impl = true := Iff.rfl

@[simp] theorem refines_ofBool (a b : Bool) : Refines (Tri.ofBool a) b ↔ b = a := by
  cases a <;> simp [Refines]

theorem refines_def_iff (spec : Tri) (impl : Bool) :
    Refines spec impl ↔ ∀ b : Bool, spec = Tri.ofBool b → impl = b := by
  cases spec <;> cases impl <;> simp [Refines]

/-- Information ordering on `Tri` (`TriRefines a b` means `b` is at least as defined as `a`). -/
def TriRefines (a b : Tri) : Prop :=
  a = .x ∨ a = b

@[simp] theorem triRefines_refl (a : Tri) : TriRefines a a := Or.inr rfl

@[simp] theorem triRefines_x (b : Tri) : TriRefines .x b := Or.inl rfl

theorem triRefines_trans {a b c : Tri} (hab : TriRefines a b) (hbc : TriRefines b c) :
    TriRefines a c := by
  rcases hab with rfl | rfl
  · exact Or.inl rfl
  · exact hbc

theorem triRefines_antisymm {a b : Tri} (hab : TriRefines a b) (hba : TriRefines b a) :
    a = b := by
  rcases hab with rfl | rfl
  · rcases hba with rfl | h
    · rfl
    · exact h.symm
  · rfl

theorem refines_iff_triRefines (spec : Tri) (impl : Bool) :
    Refines spec impl ↔ TriRefines spec (Tri.ofBool impl) := by
  cases spec <;> cases impl <;> simp [Refines, TriRefines]

theorem refines_of_triRefines {a b : Tri} {v : Bool}
    (hab : TriRefines a b) (hb : Refines b v) : Refines a v := by
  rw [refines_iff_triRefines] at hb ⊢
  exact triRefines_trans hab hb

/-- Kleene 3-valued negation. -/
def triNot : Tri → Tri
  | .false => .true
  | .true => .false
  | .x => .x

/-- Kleene strong 3-valued conjunction (`false` dominates `x`). -/
def triAnd : Tri → Tri → Tri
  | .false, _ => .false
  | _, .false => .false
  | .true, .true => .true
  | _, _ => .x

/-- Kleene strong 3-valued disjunction (`true` dominates `x`). -/
def triOr : Tri → Tri → Tri
  | .true, _ => .true
  | _, .true => .true
  | .false, .false => .false
  | _, _ => .x

/-- Kleene strong 3-valued exclusive-or. -/
def triXor : Tri → Tri → Tri
  | .false, b => b
  | .true, b => triNot b
  | .x, _ => .x

/-- Kleene strong 3-valued multiplexer: when `sel = .x`, yields `t` if `t = f` and both are
definite, and `.x` otherwise. -/
def triMux (sel t f : Tri) : Tri :=
  match sel with
  | .true => t
  | .false => f
  | .x =>
    match t, f with
    | .false, .false => .false
    | .true, .true => .true
    | _, _ => .x

/-- Gate-level AIG expansion of a 2-to-1 mux `(sel && t) || (!sel && f)`. -/
def triMuxAig (sel t f : Tri) : Tri :=
  triOr (triAnd sel t) (triAnd (triNot sel) f)

@[simp] theorem triNot_false : triNot .false = .true := rfl
@[simp] theorem triNot_true : triNot .true = .false := rfl
@[simp] theorem triNot_x : triNot .x = .x := rfl
@[simp] theorem triNot_not (a : Tri) : triNot (triNot a) = a := by cases a <;> rfl

@[simp] theorem triNot_ofBool (b : Bool) : triNot (Tri.ofBool b) = Tri.ofBool (!b) := by
  cases b <;> rfl

@[simp] theorem triAnd_ofBool (a b : Bool) :
    triAnd (Tri.ofBool a) (Tri.ofBool b) = Tri.ofBool (a && b) := by
  cases a <;> cases b <;> rfl

@[simp] theorem triOr_ofBool (a b : Bool) :
    triOr (Tri.ofBool a) (Tri.ofBool b) = Tri.ofBool (a || b) := by
  cases a <;> cases b <;> rfl

@[simp] theorem triXor_ofBool (a b : Bool) :
    triXor (Tri.ofBool a) (Tri.ofBool b) = Tri.ofBool (a ^^ b) := by
  cases a <;> cases b <;> rfl

@[simp] theorem triMux_ofBool (s t f : Bool) :
    triMux (Tri.ofBool s) (Tri.ofBool t) (Tri.ofBool f) =
      Tri.ofBool (if s then t else f) := by
  cases s <;> cases t <;> cases f <;> rfl

@[simp] theorem triMux_true (t f : Tri) : triMux .true t f = t := rfl
@[simp] theorem triMux_false (t f : Tri) : triMux .false t f = f := rfl

theorem triOr_eq_not_and_not (a b : Tri) :
    triOr a b = triNot (triAnd (triNot a) (triNot b)) := by
  cases a <;> cases b <;> rfl

theorem triXor_eq_aig (a b : Tri) :
    triXor a b = triAnd (triNot (triAnd a b)) (triNot (triAnd (triNot a) (triNot b))) := by
  cases a <;> cases b <;> rfl

theorem triMuxAig_refines_triMux (sel t f : Tri) :
    TriRefines (triMuxAig sel t f) (triMux sel t f) := by
  cases sel <;> cases t <;> cases f <;> simp [triMuxAig, triMux, triAnd, triOr, triNot, TriRefines]

theorem triNot_mono {a b : Tri} (h : TriRefines a b) : TriRefines (triNot a) (triNot b) := by
  rcases h with rfl | rfl <;> simp [TriRefines]

theorem triAnd_mono {a₁ a₂ b₁ b₂ : Tri} (ha : TriRefines a₁ a₂) (hb : TriRefines b₁ b₂) :
    TriRefines (triAnd a₁ b₁) (triAnd a₂ b₂) := by
  cases a₁ <;> cases a₂ <;> cases b₁ <;> cases b₂ <;> simp_all [TriRefines, triAnd]

theorem triOr_mono {a₁ a₂ b₁ b₂ : Tri} (ha : TriRefines a₁ a₂) (hb : TriRefines b₁ b₂) :
    TriRefines (triOr a₁ b₁) (triOr a₂ b₂) := by
  cases a₁ <;> cases a₂ <;> cases b₁ <;> cases b₂ <;> simp_all [TriRefines, triOr]

theorem triXor_mono {a₁ a₂ b₁ b₂ : Tri} (ha : TriRefines a₁ a₂) (hb : TriRefines b₁ b₂) :
    TriRefines (triXor a₁ b₁) (triXor a₂ b₂) := by
  cases a₁ <;> cases a₂ <;> cases b₁ <;> cases b₂ <;> simp_all [TriRefines, triXor, triNot]

theorem triMux_mono {s₁ s₂ t₁ t₂ f₁ f₂ : Tri}
    (hs : TriRefines s₁ s₂) (ht : TriRefines t₁ t₂) (hf : TriRefines f₁ f₂) :
    TriRefines (triMux s₁ t₁ f₁) (triMux s₂ t₂ f₂) := by
  cases s₁ <;> cases s₂ <;> cases t₁ <;> cases t₂ <;> cases f₁ <;> cases f₂ <;>
    simp_all [TriRefines, triMux]

theorem triMuxAig_mono {s₁ s₂ t₁ t₂ f₁ f₂ : Tri}
    (hs : TriRefines s₁ s₂) (ht : TriRefines t₁ t₂) (hf : TriRefines f₁ f₂) :
    TriRefines (triMuxAig s₁ t₁ f₁) (triMuxAig s₂ t₂ f₂) :=
  triOr_mono (triAnd_mono hs ht) (triAnd_mono (triNot_mono hs) hf)

theorem refines_triNot {a : Tri} {b : Bool} (h : Refines a b) :
    Refines (triNot a) (!b) := by
  rw [refines_iff_triRefines, ← triNot_ofBool]
  exact triNot_mono ((refines_iff_triRefines a b).mp h)

theorem refines_triAnd {a₁ a₂ : Tri} {b₁ b₂ : Bool}
    (h1 : Refines a₁ b₁) (h2 : Refines a₂ b₂) :
    Refines (triAnd a₁ a₂) (b₁ && b₂) := by
  rw [refines_iff_triRefines, ← triAnd_ofBool]
  exact triAnd_mono ((refines_iff_triRefines a₁ b₁).mp h1)
    ((refines_iff_triRefines a₂ b₂).mp h2)

theorem refines_triOr {a₁ a₂ : Tri} {b₁ b₂ : Bool}
    (h1 : Refines a₁ b₁) (h2 : Refines a₂ b₂) :
    Refines (triOr a₁ a₂) (b₁ || b₂) := by
  rw [refines_iff_triRefines, ← triOr_ofBool]
  exact triOr_mono ((refines_iff_triRefines a₁ b₁).mp h1)
    ((refines_iff_triRefines a₂ b₂).mp h2)

theorem refines_triXor {a₁ a₂ : Tri} {b₁ b₂ : Bool}
    (h1 : Refines a₁ b₁) (h2 : Refines a₂ b₂) :
    Refines (triXor a₁ a₂) (b₁ ^^ b₂) := by
  rw [refines_iff_triRefines, ← triXor_ofBool]
  exact triXor_mono ((refines_iff_triRefines a₁ b₁).mp h1)
    ((refines_iff_triRefines a₂ b₂).mp h2)

theorem refines_triMux {s t f : Tri} {sb tb fb : Bool}
    (hs : Refines s sb) (ht : Refines t tb) (hf : Refines f fb) :
    Refines (triMux s t f) (if sb then tb else fb) := by
  rw [refines_iff_triRefines, ← triMux_ofBool]
  exact triMux_mono ((refines_iff_triRefines s sb).mp hs)
    ((refines_iff_triRefines t tb).mp ht) ((refines_iff_triRefines f fb).mp hf)

/-- `n`-bit 3-valued signal vector indexed by `Fin n`. -/
abbrev TriBits (n : Nat) : Type := Fin n → Tri

namespace TriBits

/-- Reindex an `m`-bit ternary vector to `n`-bit along `m = n`. -/
def cast {m n : Nat} (h : m = n) (v : TriBits m) : TriBits n :=
  fun i => v (i.cast h.symm)

@[simp] theorem cast_rfl {n : Nat} (v : TriBits n) : cast rfl v = v := rfl

@[simp] theorem cast_apply {m n : Nat} (h : m = n) (v : TriBits m) (i : Fin n) :
    cast h v i = v (i.cast h.symm) := rfl

@[simp] theorem cast_cast {m n k : Nat} (h1 : m = n) (h2 : n = k) (v : TriBits m) :
    cast h2 (cast h1 v) = cast (h1.trans h2) v := by
  subst h1; subst h2; rfl

/-- Embed a 2-valued `Bits n` vector into `TriBits n`. -/
def ofBits {n : Nat} (v : Bits n) : TriBits n :=
  fun i => Tri.ofBool (v i)

@[simp] theorem ofBits_apply {n : Nat} (v : Bits n) (i : Fin n) :
    ofBits v i = Tri.ofBool (v i) := rfl

/-- All-`x` `n`-bit ternary vector. -/
def allX (n : Nat) : TriBits n := fun _ => .x

/-- All-`false` `n`-bit ternary vector. -/
def zero (n : Nat) : TriBits n := fun _ => .false

end TriBits

/-- Pointwise refinement between a 3-valued vector `spec` and a 2-valued vector `impl`. -/
def VecRefines {n : Nat} (spec : TriBits n) (impl : Bits n) : Prop :=
  ∀ i : Fin n, Refines (spec i) (impl i)

/-- Pointwise information ordering between two 3-valued vectors. -/
def VecTriRefines {n : Nat} (a b : TriBits n) : Prop :=
  ∀ i : Fin n, TriRefines (a i) (b i)

@[simp] theorem vecTriRefines_refl {n : Nat} (a : TriBits n) : VecTriRefines a a :=
  fun i => triRefines_refl (a i)

theorem vecTriRefines_trans {n : Nat} {a b c : TriBits n}
    (hab : VecTriRefines a b) (hbc : VecTriRefines b c) : VecTriRefines a c :=
  fun i => triRefines_trans (hab i) (hbc i)

@[simp] theorem vecRefines_allX {n : Nat} (impl : Bits n) :
    VecRefines (TriBits.allX n) impl :=
  fun _ => trivial

@[simp] theorem vecRefines_ofBits {n : Nat} (v : Bits n) :
    VecRefines (TriBits.ofBits v) v :=
  fun i => by simp [TriBits.ofBits]

theorem vecRefines_ofBits_iff {n : Nat} (u v : Bits n) :
    VecRefines (TriBits.ofBits u) v ↔ v = u := by
  constructor
  · intro h; funext i; exact (refines_ofBool (u i) (v i)).mp (h i)
  · intro h; subst h; exact vecRefines_ofBits v

theorem vecRefines_iff_vecTriRefines {n : Nat} (spec : TriBits n) (impl : Bits n) :
    VecRefines spec impl ↔ VecTriRefines spec (TriBits.ofBits impl) := by
  constructor
  · intro h i; exact (refines_iff_triRefines (spec i) (impl i)).mp (h i)
  · intro h i; exact (refines_iff_triRefines (spec i) (impl i)).mpr (h i)

theorem vecRefines_cast {m n : Nat} (h : m = n) {spec : TriBits m} {impl : Bits m}
    (hr : VecRefines spec impl) :
    VecRefines (TriBits.cast h spec) (Bits.cast h impl) := by
  subst h
  exact hr

/-! ## 2. Kleene Strong 3-Valued AIG Evaluation -/

/-- Evaluate an AIG literal against an array of 3-valued node values. -/
def aigEvalLitInTri (vals : Array Tri) (l : UInt32) : Tri :=
  let v := vals.getD (l >>> 1).toNat .false
  if (l &&& 1) != 0 then triNot v else v

/-- Initial 3-valued node array of length `A + 1` (`0 ↦ .false`, `1..A ↦ ρ n`). -/
def aigInitValsTri (A : Nat) (ρ : Nat → Tri) : Array Tri :=
  Array.ofFn (n := A + 1) fun i => if i.val == 0 then .false else ρ i.val

/-- Single fold step evaluating one AND gate under Kleene strong 3-valued semantics. -/
def aigStepValTri (vals : Array Tri) (gate : UInt32 × UInt32) : Array Tri :=
  vals.push (triAnd (aigEvalLitInTri vals gate.1) (aigEvalLitInTri vals gate.2))

/-- Left-fold 3-valued evaluation of all nodes `0 .. A + nodes.size`. -/
def aigEvalNodesTri (g : Aig) (ρ : Nat → Tri) : Array Tri :=
  g.nodes.foldl aigStepValTri (aigInitValsTri g.A ρ)

/-- Evaluate AIG node `n` under 3-valued atom assignment `ρ : Nat → Tri`. -/
def aigEvalNodeTri (g : Aig) (ρ : Nat → Tri) (n : Nat) : Tri :=
  (aigEvalNodesTri g ρ).getD n .false

/-- Evaluate AIG literal `l` under 3-valued atom assignment `ρ : Nat → Tri`. -/
def aigEvalLitTri (g : Aig) (ρ : Nat → Tri) (l : UInt32) : Tri :=
  let v := aigEvalNodeTri g ρ (l >>> 1).toNat
  if (l &&& 1) != 0 then triNot v else v

private theorem aigInitValsTri_size (A : Nat) (ρ : Nat → Tri) :
    (aigInitValsTri A ρ).size = A + 1 := by
  simp [aigInitValsTri]

private theorem foldl_stepValTri_size (gs : List (UInt32 × UInt32)) (acc : Array Tri) :
    (gs.foldl aigStepValTri acc).size = acc.size + gs.length := by
  induction gs generalizing acc with
  | nil => simp
  | cons g gs ih =>
    simp only [List.foldl_cons, List.length_cons]
    rw [ih, aigStepValTri, Array.size_push]
    omega

theorem aigEvalNodesTri_size (g : Aig) (ρ : Nat → Tri) :
    (aigEvalNodesTri g ρ).size = g.A + 1 + g.nodes.size := by
  unfold aigEvalNodesTri
  rw [← Array.foldl_toList, foldl_stepValTri_size, aigInitValsTri_size, Array.length_toList]

private theorem foldl_stepValTri_getElem_lt (gs : List (UInt32 × UInt32)) (acc : Array Tri)
    {n : Nat} (hn : n < acc.size) :
    (gs.foldl aigStepValTri acc)[n]'(by rw [foldl_stepValTri_size]; omega) = acc[n]'hn := by
  induction gs generalizing acc with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.foldl_cons]
    have hn' : n < (aigStepValTri acc g).size := by simp [aigStepValTri]; omega
    rw [ih (aigStepValTri acc g) hn']
    simp [aigStepValTri, Array.getElem_push, hn]

theorem aigEvalNodeTri_zero (g : Aig) (ρ : Nat → Tri) :
    aigEvalNodeTri g ρ 0 = .false := by
  unfold aigEvalNodeTri aigEvalNodesTri
  rw [← Array.foldl_toList]
  have h0 : 0 < (aigInitValsTri g.A ρ).size := by rw [aigInitValsTri_size]; omega
  have hsz : 0 < (g.nodes.toList.foldl aigStepValTri (aigInitValsTri g.A ρ)).size := by
    rw [foldl_stepValTri_size]; omega
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hsz, Option.getD_some]
  rw [foldl_stepValTri_getElem_lt g.nodes.toList (aigInitValsTri g.A ρ) h0]
  simp [aigInitValsTri]

theorem aigEvalNodeTri_atom (g : Aig) (ρ : Nat → Tri) {n : Nat} (h1 : 1 ≤ n) (h2 : n ≤ g.A) :
    aigEvalNodeTri g ρ n = ρ n := by
  unfold aigEvalNodeTri aigEvalNodesTri
  rw [← Array.foldl_toList]
  have hn : n < (aigInitValsTri g.A ρ).size := by rw [aigInitValsTri_size]; omega
  have hsz : n < (g.nodes.toList.foldl aigStepValTri (aigInitValsTri g.A ρ)).size := by
    rw [foldl_stepValTri_size]; omega
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hsz, Option.getD_some]
  rw [foldl_stepValTri_getElem_lt g.nodes.toList (aigInitValsTri g.A ρ) hn]
  have hne : n ≠ 0 := by omega
  simp [aigInitValsTri, hne]

@[simp] theorem aigEvalLitTri_zero (g : Aig) (ρ : Nat → Tri) :
    aigEvalLitTri g ρ 0 = .false := by
  simp [aigEvalLitTri, aigEvalNodeTri_zero]

@[simp] theorem aigEvalLitTri_one (g : Aig) (ρ : Nat → Tri) :
    aigEvalLitTri g ρ 1 = .true := by
  simp [aigEvalLitTri, aigEvalNodeTri_zero]

private theorem u32_xor1_lsr1_t (l : UInt32) : ((l ^^^ 1) >>> 1) = (l >>> 1) := by
  have h : ((l ^^^ 1) >>> 1).toBitVec = (l >>> 1).toBitVec := by
    apply BitVec.eq_of_toNat_eq
    change ((l ^^^ 1) >>> 1).toNat = (l >>> 1).toNat
    rw [UInt32.toNat_shiftRight, UInt32.toNat_shiftRight, UInt32.toNat_xor]
    rw [show (1 : UInt32).toNat = 1 from rfl, Nat.mod_eq_of_lt (by decide : 1 < 32)]
    apply Nat.eq_of_testBit_eq
    intro k
    simp only [Nat.testBit_shiftRight, Nat.testBit_xor]
    have hk : (1 : Nat).testBit (k + 1) = false := by
      have hpow : 1 < 2 ^ (k + 1) :=
        Nat.lt_of_lt_of_le (by decide) (Nat.pow_le_pow_right (by decide) (by omega : 1 ≤ k + 1))
      rw [Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt hpow]
      decide
    rw [Nat.add_comm 1 k, hk, Bool.xor_false]
  exact congrArg UInt32.ofBitVec h

private theorem u32_xor1_and1_t (l : UInt32) :
    (((l ^^^ 1) &&& 1) != 0) = !((l &&& 1) != 0) := by
  have hb : ∀ x : UInt32, (x != 0) = (x.toNat != 0) := by
    intro x
    by_cases hx : x = 0
    · subst hx; decide
    · have hne : x.toNat ≠ 0 := fun h =>
        hx (congrArg UInt32.ofBitVec (BitVec.eq_of_toNat_eq h))
      have h1 : (x != 0) = true := by simp [bne, hx]
      have h2 : (x.toNat != 0) = true := by simp [bne, hne]
      rw [h1, h2]
  rw [hb, hb, UInt32.toNat_and, UInt32.toNat_and, UInt32.toNat_xor]
  rw [show (1 : UInt32).toNat = 1 from rfl, Nat.and_one_is_mod, Nat.and_one_is_mod]
  have htb : ∀ n : Nat, (n % 2 != 0) = n.testBit 0 := by
    intro n
    rw [Nat.testBit_zero]
    rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [h]
  rw [htb, htb, Nat.testBit_xor]
  simp

theorem aigEvalLitTri_xor_one (g : Aig) (ρ : Nat → Tri) (l : UInt32) :
    aigEvalLitTri g ρ (l ^^^ 1) = triNot (aigEvalLitTri g ρ l) := by
  unfold aigEvalLitTri
  rw [u32_xor1_lsr1_t, u32_xor1_and1_t]
  cases ((l &&& 1) != 0) <;> simp

private theorem aigEvalNodesTri_ofBool (g : Aig) (ρ : Nat → Bool) :
    aigEvalNodesTri g (fun k => Tri.ofBool (ρ k)) = (Aig.evalNodes g ρ).map Tri.ofBool := by
  unfold aigEvalNodesTri Aig.evalNodes
  rw [← Array.foldl_toList, ← Array.foldl_toList]
  have hinit : aigInitValsTri g.A (fun k => Tri.ofBool (ρ k)) =
      (Aig.initVals g.A ρ).map Tri.ofBool := by
    apply Array.ext
    · simp [aigInitValsTri, Aig.initVals]
    · intro i hi1 hi2
      simp only [aigInitValsTri, Aig.initVals, Array.getElem_map, Array.getElem_ofFn]
      split <;> rfl
  rw [hinit]
  have hfold : ∀ (gs : List (UInt32 × UInt32)) (acc : Array Bool),
      gs.foldl aigStepValTri (acc.map Tri.ofBool) =
        (gs.foldl Aig.stepVal acc).map Tri.ofBool := by
    intro gs acc
    induction gs generalizing acc with
    | nil => rfl
    | cons gate gs ih =>
      simp only [List.foldl_cons]
      have hstep : aigStepValTri (acc.map Tri.ofBool) gate =
          (Aig.stepVal acc gate).map Tri.ofBool := by
        simp only [aigStepValTri, Aig.stepVal, Array.map_push]
        congr 1
        have hlit : ∀ l, aigEvalLitInTri (acc.map Tri.ofBool) l =
            Tri.ofBool (Aig.evalLitIn acc l) := by
          intro l
          simp only [aigEvalLitInTri, Aig.evalLitIn, Array.getD_eq_getD_getElem?,
            Array.getElem?_map]
          cases acc[(l >>> 1).toNat]? with
          | none => cases ((l &&& 1) != 0) <;> rfl
          | some b =>
            simp only [Option.map_some, Option.getD_some]
            cases b <;> cases ((l &&& 1) != 0) <;> rfl
        rw [hlit gate.1, hlit gate.2, triAnd_ofBool]
      rw [hstep, ih]
  exact hfold g.nodes.toList (Aig.initVals g.A ρ)

theorem aigEvalNodeTri_ofBool (g : Aig) (ρ : Nat → Bool) (n : Nat) :
    aigEvalNodeTri g (fun k => Tri.ofBool (ρ k)) n = Tri.ofBool (g.evalNode ρ n) := by
  unfold aigEvalNodeTri Aig.evalNode
  rw [aigEvalNodesTri_ofBool, Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?,
    Array.getElem?_map]
  cases (Aig.evalNodes g ρ)[n]? <;> rfl

theorem aigEvalLitTri_ofBool (g : Aig) (ρ : Nat → Bool) (l : UInt32) :
    aigEvalLitTri g (fun k => Tri.ofBool (ρ k)) l = Tri.ofBool (g.evalLit ρ l) := by
  unfold aigEvalLitTri Aig.evalLit
  rw [aigEvalNodeTri_ofBool]
  cases g.evalNode ρ (l >>> 1).toNat <;> cases ((l &&& 1) != 0) <;> rfl

private theorem foldl_stepValTri_mono (gs : List (UInt32 × UInt32)) (acc₁ acc₂ : Array Tri)
    (hsz : acc₁.size = acc₂.size)
    (hrel : ∀ n (hn : n < acc₁.size), TriRefines acc₁[n] (acc₂[n]'(by omega))) :
    (gs.foldl aigStepValTri acc₁).size = (gs.foldl aigStepValTri acc₂).size ∧
    ∀ n (hn : n < acc₁.size + gs.length),
      TriRefines ((gs.foldl aigStepValTri acc₁)[n]'(by rw [foldl_stepValTri_size]; exact hn))
        ((gs.foldl aigStepValTri acc₂)[n]'(by
          rw [foldl_stepValTri_size, ← hsz]; exact hn)) := by
  induction gs generalizing acc₁ acc₂ with
  | nil =>
    refine ⟨hsz, fun n hn => hrel n (by simpa using hn)⟩
  | cons gate gs ih =>
    simp only [List.foldl_cons, List.length_cons]
    have hlit : ∀ l, TriRefines (aigEvalLitInTri acc₁ l) (aigEvalLitInTri acc₂ l) := by
      intro l
      simp only [aigEvalLitInTri, Array.getD_eq_getD_getElem?]
      have hnode : TriRefines (acc₁[(l >>> 1).toNat]?.getD .false)
          (acc₂[(l >>> 1).toNat]?.getD .false) := by
        by_cases hlt : (l >>> 1).toNat < acc₁.size
        · have hlt2 : (l >>> 1).toNat < acc₂.size := by omega
          rw [Array.getElem?_eq_getElem hlt, Array.getElem?_eq_getElem hlt2]
          exact hrel _ hlt
        · have hge2 : acc₂.size ≤ (l >>> 1).toNat := by omega
          rw [Array.getElem?_eq_none (Nat.le_of_not_lt hlt), Array.getElem?_eq_none hge2]
          exact triRefines_refl .false
      cases ((l &&& 1) != 0)
      · simpa using hnode
      · simpa using triNot_mono hnode
    have hnextSz : (aigStepValTri acc₁ gate).size = (aigStepValTri acc₂ gate).size := by
      simp [aigStepValTri, hsz]
    have hih := ih (aigStepValTri acc₁ gate) (aigStepValTri acc₂ gate) hnextSz (by
      intro n hn
      simp only [aigStepValTri, Array.size_push] at hn
      simp only [aigStepValTri, Array.getElem_push]
      split
      · next hlt =>
        have hlt2 : n < acc₂.size := by omega
        simp only [hlt2, ↓reduceDIte]
        exact hrel n hlt
      · next hge =>
        have hge2 : ¬ n < acc₂.size := by omega
        simp only [hge2, ↓reduceDIte]
        exact triAnd_mono (hlit gate.1) (hlit gate.2))
    refine ⟨hih.1, fun n hn => ?_⟩
    exact hih.2 n (by simp only [aigStepValTri, Array.size_push]; omega)

private theorem aigEvalNodesTri_mono (g : Aig) {ρ₁ ρ₂ : Nat → Tri}
    (hρ : ∀ k, TriRefines (ρ₁ k) (ρ₂ k)) :
    (aigEvalNodesTri g ρ₁).size = (aigEvalNodesTri g ρ₂).size ∧
    ∀ n (hn : n < (aigEvalNodesTri g ρ₁).size),
      TriRefines ((aigEvalNodesTri g ρ₁)[n]) ((aigEvalNodesTri g ρ₂)[n]'(by
        have h1 := aigEvalNodesTri_size g ρ₁
        have h2 := aigEvalNodesTri_size g ρ₂
        omega)) := by
  have hfold := foldl_stepValTri_mono g.nodes.toList
    (aigInitValsTri g.A ρ₁) (aigInitValsTri g.A ρ₂)
    (by simp [aigInitValsTri_size]) (fun n hn => by
      simp only [aigInitValsTri, Array.getElem_ofFn]
      split
      · exact triRefines_refl .false
      · exact hρ n)
  have h1 : aigEvalNodesTri g ρ₁ = g.nodes.toList.foldl aigStepValTri (aigInitValsTri g.A ρ₁) := by
    simp [aigEvalNodesTri, ← Array.foldl_toList]
  have h2 : aigEvalNodesTri g ρ₂ = g.nodes.toList.foldl aigStepValTri (aigInitValsTri g.A ρ₂) := by
    simp [aigEvalNodesTri, ← Array.foldl_toList]
  refine ⟨by rw [h1, h2]; exact hfold.1, fun n hn => ?_⟩
  have hn' : n < (aigInitValsTri g.A ρ₁).size + g.nodes.toList.length := by
    rw [aigInitValsTri_size, Array.length_toList]
    rw [aigEvalNodesTri_size] at hn
    exact hn
  simpa [h1, h2] using hfold.2 n hn'

theorem aigEvalNodeTri_mono (g : Aig) {ρ₁ ρ₂ : Nat → Tri}
    (hρ : ∀ k, TriRefines (ρ₁ k) (ρ₂ k)) (n : Nat) :
    TriRefines (aigEvalNodeTri g ρ₁ n) (aigEvalNodeTri g ρ₂ n) := by
  have hm := aigEvalNodesTri_mono g hρ
  unfold aigEvalNodeTri
  simp only [Array.getD_eq_getD_getElem?]
  by_cases hn : n < (aigEvalNodesTri g ρ₁).size
  · have hn2 : n < (aigEvalNodesTri g ρ₂).size := by rw [← hm.1]; exact hn
    rw [Array.getElem?_eq_getElem hn, Array.getElem?_eq_getElem hn2]
    exact hm.2 n hn
  · have hn2 : (aigEvalNodesTri g ρ₂).size ≤ n := by rw [← hm.1]; exact Nat.le_of_not_lt hn
    rw [Array.getElem?_eq_none (Nat.le_of_not_lt hn), Array.getElem?_eq_none hn2]
    exact triRefines_refl .false

theorem aigEvalLitTri_mono (g : Aig) {ρ₁ ρ₂ : Nat → Tri}
    (hρ : ∀ k, TriRefines (ρ₁ k) (ρ₂ k)) (l : UInt32) :
    TriRefines (aigEvalLitTri g ρ₁ l) (aigEvalLitTri g ρ₂ l) := by
  unfold aigEvalLitTri
  have hn := aigEvalNodeTri_mono g hρ (l >>> 1).toNat
  cases ((l &&& 1) != 0)
  · simpa using hn
  · simpa using triNot_mono hn

theorem aigEvalLitTri_refines (g : Aig) {ρ₃ : Nat → Tri} {ρ₂ : Nat → Bool}
    (hρ : ∀ k, Refines (ρ₃ k) (ρ₂ k)) (l : UInt32) :
    Refines (aigEvalLitTri g ρ₃ l) (g.evalLit ρ₂ l) := by
  rw [refines_iff_triRefines, ← aigEvalLitTri_ofBool]
  exact aigEvalLitTri_mono g (fun k => (refines_iff_triRefines (ρ₃ k) (ρ₂ k)).mp (hρ k)) l

private theorem foldl_stepValTri_prefix (gs1 gs2 : List (UInt32 × UInt32))
    (acc1 acc2 : Array Tri) (hsz : acc1.size = acc2.size)
    (heq : ∀ k (hk : k < acc1.size), acc1[k] = acc2[k]'(by omega))
    (hle : gs1.length ≤ gs2.length)
    (hpref : ∀ i (hi : i < gs1.length), gs2[i]'(Nat.lt_of_lt_of_le hi hle) = gs1[i])
    {n : Nat} (hn : n < acc1.size + gs1.length) :
    (gs2.foldl aigStepValTri acc2)[n]'(by rw [foldl_stepValTri_size]; omega) =
      (gs1.foldl aigStepValTri acc1)[n]'(by rw [foldl_stepValTri_size]; omega) := by
  induction gs1 generalizing gs2 acc1 acc2 with
  | nil =>
    simp only [List.length_nil, Nat.add_zero] at hn
    simp only [List.foldl_nil]
    rw [foldl_stepValTri_getElem_lt gs2 acc2 (by omega)]
    exact (heq n hn).symm
  | cons g1 gs1 ih =>
    cases gs2 with
    | nil => simp at hle
    | cons g2 gs2 =>
      have hg : g2 = g1 := hpref 0 (by simp)
      subst hg
      simp only [List.foldl_cons, List.length_cons] at hle hn ⊢
      have hstep_sz : (aigStepValTri acc1 g2).size = (aigStepValTri acc2 g2).size := by
        simp [aigStepValTri, hsz]
      have hlit : ∀ l, aigEvalLitInTri acc1 l = aigEvalLitInTri acc2 l := by
        intro l
        have hv : acc1[(l >>> 1).toNat]?.getD .false =
            acc2[(l >>> 1).toNat]?.getD .false := by
          by_cases hl : (l >>> 1).toNat < acc1.size
          · have hl2 : (l >>> 1).toNat < acc2.size := by omega
            rw [Array.getElem?_eq_getElem hl, Array.getElem?_eq_getElem hl2, heq _ hl]
          · have hl2 : acc2.size ≤ (l >>> 1).toNat := by omega
            rw [Array.getElem?_eq_none (Nat.le_of_not_lt hl), Array.getElem?_eq_none hl2]
        simp only [aigEvalLitInTri, Array.getD_eq_getD_getElem?, hv]
      have hstep_eq : ∀ k (hk : k < (aigStepValTri acc1 g2).size),
          (aigStepValTri acc1 g2)[k] = (aigStepValTri acc2 g2)[k]'(by omega) := by
        intro k hk
        simp only [aigStepValTri, Array.size_push] at hk
        simp only [aigStepValTri, Array.getElem_push]
        split
        · next hlt =>
          have hlt2 : k < acc2.size := by omega
          simp [hlt2, heq k hlt]
        · next hge =>
          have hge2 : ¬ k < acc2.size := by omega
          simp [hge2, hlit]
      exact ih gs2 (aigStepValTri acc1 g2) (aigStepValTri acc2 g2) hstep_sz hstep_eq
        (Nat.le_of_succ_le_succ hle) (fun i hi => hpref (i + 1) (Nat.succ_lt_succ hi))
        (by rw [aigStepValTri, Array.size_push]; omega)

private theorem aigEvalNodesTri_extend {g g' : Aig} {ρ : Nat → Tri} (hext : g ≤ g')
    {n : Nat} (hn : n < g.A + 1 + g.nodes.size) :
    (aigEvalNodesTri g' ρ)[n]'(by
      rw [aigEvalNodesTri_size]; have := hext.1; have := hext.2.1; omega) =
      (aigEvalNodesTri g ρ)[n]'(by rw [aigEvalNodesTri_size]; omega) := by
  have h1 : (aigEvalNodesTri g' ρ)[n]'(by
      rw [aigEvalNodesTri_size]; have := hext.1; have := hext.2.1; omega) =
      (g'.nodes.toList.foldl aigStepValTri (aigInitValsTri g'.A ρ))[n]'(by
        rw [foldl_stepValTri_size, aigInitValsTri_size, Array.length_toList]
        have := hext.1; have := hext.2.1; omega) := by
    simp [aigEvalNodesTri, ← Array.foldl_toList]
  have h2 : (aigEvalNodesTri g ρ)[n]'(by rw [aigEvalNodesTri_size]; omega) =
      (g.nodes.toList.foldl aigStepValTri (aigInitValsTri g.A ρ))[n]'(by
        rw [foldl_stepValTri_size, aigInitValsTri_size, Array.length_toList]; omega) := by
    simp [aigEvalNodesTri, ← Array.foldl_toList]
  rw [h1, h2]
  exact foldl_stepValTri_prefix g.nodes.toList g'.nodes.toList
    (aigInitValsTri g.A ρ) (aigInitValsTri g'.A ρ)
    (by simp [aigInitValsTri_size, hext.1]) (fun k _ => by simp [aigInitValsTri])
    (by simpa using hext.2.1)
    (fun i hi => by
      have hi' : i < g.nodes.size := by simpa using hi
      have hi2 : i < g'.nodes.size := Nat.lt_of_lt_of_le hi' hext.2.1
      have hmem := hext.2.2 i hi'
      rw [Array.getElem?_eq_getElem hi2, Option.some.injEq] at hmem
      simpa using hmem)
    (by simpa [aigInitValsTri_size] using hn)

theorem aigEvalNodeTri_extend {g g' : Aig} {ρ : Nat → Tri} (hext : g ≤ g')
    {n : Nat} (hn : n < g.A + 1 + g.nodes.size) :
    aigEvalNodeTri g' ρ n = aigEvalNodeTri g ρ n := by
  unfold aigEvalNodeTri
  have hn1 : n < (aigEvalNodesTri g ρ).size := by rw [aigEvalNodesTri_size]; exact hn
  have hn2 : n < (aigEvalNodesTri g' ρ).size := by
    rw [aigEvalNodesTri_size]; have := hext.1; have := hext.2.1; omega
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hn1,
    Array.getElem?_eq_getElem hn2, Option.getD_some]
  exact aigEvalNodesTri_extend hext hn

private theorem aigEvalNodeTri_take_eq {g : Aig} {ρ : Nat → Tri} {k n : Nat}
    (hk : k ≤ g.nodes.size) (hn : n < g.A + 1 + k) :
    let gk : Aig := { A := g.A, nodes := g.nodes.take k }
    aigEvalNodeTri g ρ n = aigEvalNodeTri gk ρ n := by
  intro gk
  have hext : gk ≤ g := by
    refine ⟨rfl, ?_, fun i hi => ?_⟩
    · simp [gk]; omega
    · have hi' : i < g.nodes.size := by simp [gk] at hi; omega
      rw [Array.getElem?_eq_getElem hi']
      simp [gk]
  exact aigEvalNodeTri_extend hext (by simp [gk]; omega)

private theorem aigEvalLitTri_take_eq {g : Aig} {ρ : Nat → Tri} {k : Nat} {l : UInt32}
    (hk : k ≤ g.nodes.size) (hl : (l >>> 1).toNat < g.A + 1 + k) :
    let gk : Aig := { A := g.A, nodes := g.nodes.take k }
    aigEvalLitTri g ρ l = aigEvalLitTri gk ρ l := by
  intro gk
  unfold aigEvalLitTri
  rw [aigEvalNodeTri_take_eq hk hl]

private theorem take_succ_toList_t {α : Type} (arr : Array α) {i : Nat} (hi : i < arr.size) :
    (arr.take (i + 1)).toList = (arr.take i).toList ++ [arr[i]] := by
  simp only [Array.take, Array.toList_extract]
  exact List.take_succ_eq_append_getElem (by simpa using hi)

theorem aigEvalNodeTri_gate {g : Aig} (hwf : g.Wf) (ρ : Nat → Tri) {i : Nat}
    (hi : i < g.nodes.size) :
    aigEvalNodeTri g ρ (g.A + 1 + i) =
      triAnd (aigEvalLitTri g ρ g.nodes[i].1) (aigEvalLitTri g ρ g.nodes[i].2) := by
  have htake : aigEvalNodeTri g ρ (g.A + 1 + i) =
      aigEvalNodeTri { A := g.A, nodes := g.nodes.take (i + 1) } ρ (g.A + 1 + i) :=
    aigEvalNodeTri_take_eq (Nat.succ_le_of_lt hi) (by omega)
  rw [htake]
  let gi : Aig := { A := g.A, nodes := g.nodes.take i }
  have h1 : (g.nodes[i].1 >>> 1).toNat < g.A + 1 + i := (hwf i hi).1
  have h2 : (g.nodes[i].2 >>> 1).toNat < g.A + 1 + i := (hwf i hi).2
  have hl1 : aigEvalLitTri g ρ g.nodes[i].1 = aigEvalLitTri gi ρ g.nodes[i].1 :=
    aigEvalLitTri_take_eq (Nat.le_of_lt hi) h1
  have hl2 : aigEvalLitTri g ρ g.nodes[i].2 = aigEvalLitTri gi ρ g.nodes[i].2 :=
    aigEvalLitTri_take_eq (Nat.le_of_lt hi) h2
  rw [hl1, hl2]
  have hsz_gi : (aigEvalNodesTri gi ρ).size = g.A + 1 + i := by
    rw [aigEvalNodesTri_size]; simp [gi]; omega
  have hfold : aigEvalNodesTri { A := g.A, nodes := g.nodes.take (i + 1) } ρ =
      aigStepValTri (aigEvalNodesTri gi ρ) g.nodes[i] := by
    unfold aigEvalNodesTri
    rw [← Array.foldl_toList, ← Array.foldl_toList, take_succ_toList_t g.nodes hi,
      List.foldl_append]
    rfl
  unfold aigEvalNodeTri
  rw [hfold, aigStepValTri]
  have hlt : g.A + 1 + i <
      ((aigEvalNodesTri gi ρ).push
        (triAnd (aigEvalLitInTri (aigEvalNodesTri gi ρ) g.nodes[i].1)
                (aigEvalLitInTri (aigEvalNodesTri gi ρ) g.nodes[i].2))).size := by
    rw [Array.size_push, hsz_gi]; omega
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hlt, Option.getD_some,
    Array.getElem_push]
  simp only [hsz_gi, Nat.lt_irrefl, ↓reduceDIte]
  rfl

/-! ## 3. Dual-Rail 2-Valued Encoding & Exact AIG Gate Correspondence -/

/-- Dual-rail Boolean encoding of a 3-valued signal: `defBit = true` means known `val`,
`defBit = false` means `X` (for any `val`). -/
structure DualRail where
  val : Bool
  defBit : Bool
  deriving DecidableEq, Repr

namespace DualRail

/-- Convert `DualRail` to `(val, defBit) : Bool × Bool`. -/
def toPair (d : DualRail) : Bool × Bool := (d.val, d.defBit)

/-- Construct `DualRail` from `(val, defBit) : Bool × Bool`. -/
def ofPair (p : Bool × Bool) : DualRail := ⟨p.1, p.2⟩

/-- Decode a dual-rail pair `(val, defBit)` to `Tri`. -/
@[simp] def decode (d : DualRail) : Tri :=
  if d.defBit then Tri.ofBool d.val else .x

/-- Canonical dual-rail encoding of a `Tri` value (maps `.x` to `(false, false)`). -/
@[simp] def encode : Tri → DualRail
  | .false => ⟨false, true⟩
  | .true => ⟨true, true⟩
  | .x => ⟨false, false⟩

/-- Embed a definite Boolean into `DualRail`. -/
@[simp] def ofBool (b : Bool) : DualRail := ⟨b, true⟩

/-- Dual-rail representation of `X` carrying arbitrary value bit `v`. -/
@[simp] def xVal (v : Bool) : DualRail := ⟨v, false⟩

/-- Refinement predicate directly on a dual-rail encoding: `defBit = true → impl = val`. -/
def RefinesBool (d : DualRail) (impl : Bool) : Prop :=
  d.defBit = true → impl = d.val

@[simp] theorem decode_encode (t : Tri) : (encode t).decode = t := by
  cases t <;> rfl

@[simp] theorem decode_ofBool (b : Bool) : (ofBool b).decode = Tri.ofBool b := rfl

@[simp] theorem decode_xVal (v : Bool) : (xVal v).decode = .x := rfl

theorem refines_decode_iff (d : DualRail) (impl : Bool) :
    Refines d.decode impl ↔ d.RefinesBool impl := by
  rcases d with ⟨v, df⟩
  cases v <;> cases df <;> cases impl <;> simp [Refines, RefinesBool]

end DualRail

/-- Dual-rail NOT gate. -/
def drNot (a : DualRail) : DualRail :=
  ⟨!a.val, a.defBit⟩

/-- Dual-rail AND gate: definite iff both inputs are definite OR one is definite `false`. -/
def drAnd (a b : DualRail) : DualRail :=
  ⟨a.val && b.val,
    (a.defBit && b.defBit) || (a.defBit && !a.val) || (b.defBit && !b.val)⟩

/-- Dual-rail OR gate: definite iff both inputs are definite OR one is definite `true`. -/
def drOr (a b : DualRail) : DualRail :=
  ⟨a.val || b.val,
    (a.defBit && b.defBit) || (a.defBit && a.val) || (b.defBit && b.val)⟩

/-- Dual-rail XOR gate: definite iff both inputs are definite. -/
def drXor (a b : DualRail) : DualRail :=
  ⟨a.val ^^ b.val, a.defBit && b.defBit⟩

/-- Dual-rail strong 2-to-1 MUX: definite if `sel` and chosen arm are definite, OR both arms
are definite and equal. -/
def drMux (sel t f : DualRail) : DualRail :=
  ⟨if sel.val then t.val else f.val,
    (sel.defBit && (if sel.val then t.defBit else f.defBit)) ||
      (t.defBit && f.defBit && (t.val == f.val))⟩

/-- Dual-rail gate-level AIG MUX `(sel && t) || (!sel && f)`. -/
def drMuxAig (sel t f : DualRail) : DualRail :=
  drOr (drAnd sel t) (drAnd (drNot sel) f)

theorem drNot_decode (a : DualRail) : (drNot a).decode = triNot a.decode := by
  rcases a with ⟨v, df⟩
  cases v <;> cases df <;> rfl

theorem drAnd_decode (a b : DualRail) :
    (drAnd a b).decode = triAnd a.decode b.decode := by
  rcases a with ⟨av, ad⟩
  rcases b with ⟨bv, bd⟩
  cases av <;> cases ad <;> cases bv <;> cases bd <;> rfl

theorem drOr_decode (a b : DualRail) :
    (drOr a b).decode = triOr a.decode b.decode := by
  rcases a with ⟨av, ad⟩
  rcases b with ⟨bv, bd⟩
  cases av <;> cases ad <;> cases bv <;> cases bd <;> rfl

theorem drXor_decode (a b : DualRail) :
    (drXor a b).decode = triXor a.decode b.decode := by
  rcases a with ⟨av, ad⟩
  rcases b with ⟨bv, bd⟩
  cases av <;> cases ad <;> cases bv <;> cases bd <;> rfl

theorem drMux_decode (sel t f : DualRail) :
    (drMux sel t f).decode = triMux sel.decode t.decode f.decode := by
  rcases sel with ⟨sv, sd⟩
  rcases t with ⟨tv, td⟩
  rcases f with ⟨fv, fd⟩
  cases sv <;> cases sd <;> cases tv <;> cases td <;> cases fv <;> cases fd <;> rfl

theorem drMuxAig_decode (sel t f : DualRail) :
    (drMuxAig sel t f).decode = triMuxAig sel.decode t.decode f.decode := by
  simp only [drMuxAig, drOr_decode, drAnd_decode, drNot_decode, triMuxAig]

/-! ### 3.1 Dual-Rail AIG Gate Constructors & Compiler -/

/-- Evaluate a literal pair `(valLit, defLit)` in `g` under `ρ` as a `DualRail` value. -/
def evalDrPair (g : Aig) (ρ : Nat → Bool) (p : UInt32 × UInt32) : DualRail :=
  ⟨g.evalLit ρ p.1, g.evalLit ρ p.2⟩

/-- Negate a dual-rail literal pair `(valLit, defLit)`. -/
def aigDrNot (p : UInt32 × UInt32) : UInt32 × UInt32 :=
  (p.1 ^^^ 1, p.2)

private theorem u32_lsr1_xor1_d (l : UInt32) : ((l ^^^ 1) >>> 1) = (l >>> 1) :=
  u32_xor1_lsr1_t l

theorem aigDrNot_eval (g : Aig) (ρ : Nat → Bool) (p : UInt32 × UInt32) :
    evalDrPair g ρ (aigDrNot p) = drNot (evalDrPair g ρ p) := by
  simp [evalDrPair, aigDrNot, drNot, Aig.evalLit_xor_one]

/-- Construct a dual-rail AND gate in `g` using `aigMkAnd` and `aigOr` (at most 6 gates). -/
def aigDrAnd (g : Aig) (a b : UInt32 × UInt32) : Aig × (UInt32 × UInt32) :=
  let (g1, v) := aigMkAnd g a.1 b.1
  let (g2, d1) := aigMkAnd g1 a.2 b.2
  let (g3, d2) := aigMkAnd g2 a.2 (a.1 ^^^ 1)
  let (g4, d3) := aigMkAnd g3 b.2 (b.1 ^^^ 1)
  let (g5, d12) := aigOr g4 d1 d2
  let (g6, d) := aigOr g5 d12 d3
  (g6, (v, d))

/-- Construct a dual-rail OR gate in `g` using `aigOr` and `aigMkAnd` (at most 6 gates). -/
def aigDrOr (g : Aig) (a b : UInt32 × UInt32) : Aig × (UInt32 × UInt32) :=
  let (g1, v) := aigOr g a.1 b.1
  let (g2, d1) := aigMkAnd g1 a.2 b.2
  let (g3, d2) := aigMkAnd g2 a.2 a.1
  let (g4, d3) := aigMkAnd g3 b.2 b.1
  let (g5, d12) := aigOr g4 d1 d2
  let (g6, d) := aigOr g5 d12 d3
  (g6, (v, d))

/-- Construct a dual-rail XOR gate in `g` using `aigXor` and `aigMkAnd` (at most 4 gates). -/
def aigDrXor (g : Aig) (a b : UInt32 × UInt32) : Aig × (UInt32 × UInt32) :=
  let (g1, v) := aigXor g a.1 b.1
  let (g2, d) := aigMkAnd g1 a.2 b.2
  (g2, (v, d))

/-- Construct a Boolean AIG multiplexer `(sel && t) || (!sel && f)` (at most 3 gates). -/
def aigMux (g : Aig) (sel t f : UInt32) : Aig × UInt32 :=
  let (g1, st) := aigMkAnd g sel t
  let (g2, nsf) := aigMkAnd g1 (sel ^^^ 1) f
  aigOr g2 st nsf

theorem aigMux_ok {g : Aig} (hwf : g.Wf) (ρ : Nat → Bool) {sel t f : UInt32}
    (hs : (sel >>> 1).toNat < g.A + 1 + g.nodes.size)
    (ht : (t >>> 1).toNat < g.A + 1 + g.nodes.size)
    (hf : (f >>> 1).toNat < g.A + 1 + g.nodes.size)
    (hbd : 2 * (g.A + 1 + g.nodes.size + 3) < 2 ^ 32) :
    let res := aigMux g sel t f
    g ≤ res.1 ∧ res.1.Wf ∧ res.1.nodes.size ≤ g.nodes.size + 3 ∧
    (res.2 >>> 1).toNat < res.1.A + 1 + res.1.nodes.size ∧
    res.1.evalLit ρ res.2 = (if g.evalLit ρ sel then g.evalLit ρ t else g.evalLit ρ f) := by
  have p1 := aigMkAnd_props g sel t none
  have he1 := p1.1
  have hwf1 := p1.2.2.1 hwf hs ht
  have hb1 := p1.2.2.2.1 hs ht (by omega)
  have hs1 : ((sel ^^^ 1) >>> 1).toNat < (aigMkAnd g sel t).1.A + 1 +
      (aigMkAnd g sel t).1.nodes.size := by
    rw [u32_lsr1_xor1_d]; have := he1.1; have := he1.2.1; omega
  have hf1 : (f >>> 1).toNat < (aigMkAnd g sel t).1.A + 1 +
      (aigMkAnd g sel t).1.nodes.size := by
    have := he1.1; have := he1.2.1; omega
  have p2 := aigMkAnd_props (aigMkAnd g sel t).1 (sel ^^^ 1) f none
  have he2 := p2.1
  have hwf2 := p2.2.2.1 hwf1 hs1 hf1
  have hbd12 : (aigMkAnd g sel t).1.nodes.size ≤ g.nodes.size + 1 := p1.2.1
  have hbd2 : 2 * ((aigMkAnd g sel t).1.A + 1 + (aigMkAnd g sel t).1.nodes.size) < 2 ^ 32 := by
    have := he1.1; omega
  have hb2 := p2.2.2.2.1 hs1 hf1 hbd2
  have hb1' : ((aigMkAnd g sel t).2 >>> 1).toNat <
      (aigMkAnd (aigMkAnd g sel t).1 (sel ^^^ 1) f).1.A + 1 +
      (aigMkAnd (aigMkAnd g sel t).1 (sel ^^^ 1) f).1.nodes.size := by
    have := he2.1; have := he2.2.1; omega
  have hbd3 : 2 * ((aigMkAnd (aigMkAnd g sel t).1 (sel ^^^ 1) f).1.A + 1 +
      (aigMkAnd (aigMkAnd g sel t).1 (sel ^^^ 1) f).1.nodes.size) < 2 ^ 32 := by
    have := he1.1; have := he2.1; have := p2.2.1; omega
  have p3 := aigOr_ok hwf2 ρ hb1' hb2 hbd3
  dsimp only [aigMux]
  refine ⟨Aig.extends_trans he1 (Aig.extends_trans he2 p3.1), p3.2.1,
    by have := p2.2.1; have := p3.2.2.1; omega, p3.2.2.2.1, ?_⟩
  rw [p3.2.2.2.2, Aig.evalLit_extend_node he2 hb1,
    p2.2.2.2.2 hwf1 ρ hs1 hf1 hbd2,
    p1.2.2.2.2 hwf ρ hs ht (by omega),
    Aig.evalLit_extend_node he1 (by rw [u32_lsr1_xor1_d]; exact hs),
    Aig.evalLit_extend_node he1 hf, Aig.evalLit_xor_one]
  cases g.evalLit ρ sel <;> cases g.evalLit ρ t <;> cases g.evalLit ρ f <;> rfl

theorem aigDrAnd_ok {g : Aig} (hwf : g.Wf) (ρ : Nat → Bool) {a b : UInt32 × UInt32}
    (ha1 : (a.1 >>> 1).toNat < g.A + 1 + g.nodes.size)
    (ha2 : (a.2 >>> 1).toNat < g.A + 1 + g.nodes.size)
    (hb1 : (b.1 >>> 1).toNat < g.A + 1 + g.nodes.size)
    (hb2 : (b.2 >>> 1).toNat < g.A + 1 + g.nodes.size)
    (hbd : 2 * (g.A + 1 + g.nodes.size + 6) < 2 ^ 32) :
    let res := aigDrAnd g a b
    g ≤ res.1 ∧ res.1.Wf ∧ res.1.nodes.size ≤ g.nodes.size + 6 ∧
    (res.2.1 >>> 1).toNat < res.1.A + 1 + res.1.nodes.size ∧
    (res.2.2 >>> 1).toNat < res.1.A + 1 + res.1.nodes.size ∧
    evalDrPair res.1 ρ res.2 = drAnd (evalDrPair g ρ a) (evalDrPair g ρ b) ∧
    (evalDrPair res.1 ρ res.2).decode =
      triAnd (evalDrPair g ρ a).decode (evalDrPair g ρ b).decode := by
  let r1 := aigMkAnd g a.1 b.1; let g1 := r1.1; let v := r1.2
  have p1 := aigMkAnd_props g a.1 b.1 none
  have he1 : g ≤ g1 := p1.1
  have hw1 : g1.Wf := p1.2.2.1 hwf ha1 hb1
  have hA1 : g1.A = g.A := he1.1.symm
  have hge1 : g.nodes.size ≤ g1.nodes.size := he1.2.1
  have hN1 : g1.nodes.size ≤ g.nodes.size + 1 := p1.2.1
  have hvBd : (v >>> 1).toNat < g1.A + 1 + g1.nodes.size := p1.2.2.2.1 ha1 hb1 (by omega)
  have ha1n0 : ((a.1 ^^^ 1) >>> 1).toNat < g.A + 1 + g.nodes.size := by
    rw [u32_lsr1_xor1_d]; exact ha1
  have hb1n0 : ((b.1 ^^^ 1) >>> 1).toNat < g.A + 1 + g.nodes.size := by
    rw [u32_lsr1_xor1_d]; exact hb1
  let r2 := aigMkAnd g1 a.2 b.2; let g2 := r2.1; let d1 := r2.2
  have p2 := aigMkAnd_props g1 a.2 b.2 none
  have he2 : g1 ≤ g2 := p2.1
  have hw2 : g2.Wf := p2.2.2.1 hw1 (by omega) (by omega)
  have hA2 : g2.A = g.A := he2.1.symm.trans hA1
  have hge2 : g1.nodes.size ≤ g2.nodes.size := he2.2.1
  have hN2 : g2.nodes.size ≤ g.nodes.size + 2 := Nat.le_trans p2.2.1 (by omega)
  have hd1Bd : (d1 >>> 1).toNat < g2.A + 1 + g2.nodes.size :=
    p2.2.2.2.1 (by omega) (by omega) (by omega)
  let r3 := aigMkAnd g2 a.2 (a.1 ^^^ 1); let g3 := r3.1; let d2 := r3.2
  have p3 := aigMkAnd_props g2 a.2 (a.1 ^^^ 1) none
  have he3 : g2 ≤ g3 := p3.1
  have hw3 : g3.Wf := p3.2.2.1 hw2 (by omega) (by rw [u32_lsr1_xor1_d]; omega)
  have hA3 : g3.A = g.A := he3.1.symm.trans hA2
  have hge3 : g2.nodes.size ≤ g3.nodes.size := he3.2.1
  have hN3 : g3.nodes.size ≤ g.nodes.size + 3 := Nat.le_trans p3.2.1 (by omega)
  have hd2Bd : (d2 >>> 1).toNat < g3.A + 1 + g3.nodes.size :=
    p3.2.2.2.1 (by omega) (by rw [u32_lsr1_xor1_d]; omega) (by omega)
  let r4 := aigMkAnd g3 b.2 (b.1 ^^^ 1); let g4 := r4.1; let d3 := r4.2
  have p4 := aigMkAnd_props g3 b.2 (b.1 ^^^ 1) none
  have he4 : g3 ≤ g4 := p4.1
  have hw4 : g4.Wf := p4.2.2.1 hw3 (by omega) (by rw [u32_lsr1_xor1_d]; omega)
  have hA4 : g4.A = g.A := he4.1.symm.trans hA3
  have hge4 : g3.nodes.size ≤ g4.nodes.size := he4.2.1
  have hN4 : g4.nodes.size ≤ g.nodes.size + 4 := Nat.le_trans p4.2.1 (by omega)
  have hd3Bd : (d3 >>> 1).toNat < g4.A + 1 + g4.nodes.size :=
    p4.2.2.2.1 (by omega) (by rw [u32_lsr1_xor1_d]; omega) (by omega)
  let r5 := aigOr g4 d1 d2; let g5 := r5.1; let d12 := r5.2
  have p5 := aigOr_ok hw4 ρ (a := d1) (b := d2) (by omega) (by omega) (by omega)
  have he5 : g4 ≤ g5 := p5.1
  have hw5 : g5.Wf := p5.2.1
  have hA5 : g5.A = g.A := he5.1.symm.trans hA4
  have hge5 : g4.nodes.size ≤ g5.nodes.size := he5.2.1
  have hN5 : g5.nodes.size ≤ g.nodes.size + 5 := Nat.le_trans p5.2.2.1 (by omega)
  have hd12Bd : (d12 >>> 1).toNat < g5.A + 1 + g5.nodes.size := p5.2.2.2.1
  let r6 := aigOr g5 d12 d3; let g6 := r6.1; let d := r6.2
  have p6 := aigOr_ok hw5 ρ (a := d12) (b := d3) hd12Bd (by omega) (by omega)
  have he6 : g5 ≤ g6 := p6.1
  have he16 : g ≤ g6 := Aig.extends_trans he1 (Aig.extends_trans he2
    (Aig.extends_trans he3 (Aig.extends_trans he4 (Aig.extends_trans he5 he6))))
  have he26 : g1 ≤ g6 := Aig.extends_trans he2
    (Aig.extends_trans he3 (Aig.extends_trans he4 (Aig.extends_trans he5 he6)))
  have he36 : g2 ≤ g6 := Aig.extends_trans he3 (Aig.extends_trans he4 (Aig.extends_trans he5 he6))
  have he46 : g3 ≤ g6 := Aig.extends_trans he4 (Aig.extends_trans he5 he6)
  have he56 : g4 ≤ g6 := Aig.extends_trans he5 he6
  have he12 : g ≤ g2 := Aig.extends_trans he1 he2
  have he13 : g ≤ g3 := Aig.extends_trans he12 he3
  have hvEq : g6.evalLit ρ v = (g.evalLit ρ a.1 && g.evalLit ρ b.1) := by
    rw [Aig.evalLit_extend_node he26 hvBd]
    exact p1.2.2.2.2 hwf ρ ha1 hb1 (by omega)
  have hd1Eq : g4.evalLit ρ d1 = (g.evalLit ρ a.2 && g.evalLit ρ b.2) := by
    rw [Aig.evalLit_extend_node (Aig.extends_trans he3 he4) hd1Bd,
      p2.2.2.2.2 hw1 ρ (by omega) (by omega) (by omega),
      Aig.evalLit_extend_node he1 ha2, Aig.evalLit_extend_node he1 hb2]
  have hd2Eq : g4.evalLit ρ d2 = (g.evalLit ρ a.2 && !(g.evalLit ρ a.1)) := by
    rw [Aig.evalLit_extend_node he4 hd2Bd,
      p3.2.2.2.2 hw2 ρ (by omega) (by rw [u32_lsr1_xor1_d]; omega) (by omega),
      Aig.evalLit_extend_node he12 ha2, Aig.evalLit_extend_node he12 ha1n0, Aig.evalLit_xor_one]
  have hd3Eq : g5.evalLit ρ d3 = (g.evalLit ρ b.2 && !(g.evalLit ρ b.1)) := by
    rw [Aig.evalLit_extend_node he5 hd3Bd,
      p4.2.2.2.2 hw3 ρ (by omega) (by rw [u32_lsr1_xor1_d]; omega) (by omega),
      Aig.evalLit_extend_node he13 hb2, Aig.evalLit_extend_node he13 hb1n0, Aig.evalLit_xor_one]
  have hdEq : g6.evalLit ρ d =
      ((g.evalLit ρ a.2 && g.evalLit ρ b.2) || (g.evalLit ρ a.2 && !(g.evalLit ρ a.1)) ||
       (g.evalLit ρ b.2 && !(g.evalLit ρ b.1))) := by
    rw [p6.2.2.2.2, p5.2.2.2.2, hd1Eq, hd2Eq, hd3Eq]
  have hev : evalDrPair (aigDrAnd g a b).1 ρ (aigDrAnd g a b).2 =
      drAnd (evalDrPair g ρ a) (evalDrPair g ρ b) := by
    change evalDrPair g6 ρ (v, d) = _
    simp only [evalDrPair, drAnd, hvEq, hdEq]
  have hvBd6 : (v >>> 1).toNat < g6.A + 1 + g6.nodes.size := by
    have hAg6 : g1.A = g6.A := he26.1
    have hNg6 : g1.nodes.size ≤ g6.nodes.size := he26.2.1
    omega
  refine ⟨he16, p6.2.1, Nat.le_trans p6.2.2.1 (by omega), hvBd6, p6.2.2.2.1, hev, ?_⟩
  rw [hev, drAnd_decode]

theorem aigDrOr_ok {g : Aig} (hwf : g.Wf) (ρ : Nat → Bool) {a b : UInt32 × UInt32}
    (ha1 : (a.1 >>> 1).toNat < g.A + 1 + g.nodes.size)
    (ha2 : (a.2 >>> 1).toNat < g.A + 1 + g.nodes.size)
    (hb1 : (b.1 >>> 1).toNat < g.A + 1 + g.nodes.size)
    (hb2 : (b.2 >>> 1).toNat < g.A + 1 + g.nodes.size)
    (hbd : 2 * (g.A + 1 + g.nodes.size + 6) < 2 ^ 32) :
    let res := aigDrOr g a b
    g ≤ res.1 ∧ res.1.Wf ∧ res.1.nodes.size ≤ g.nodes.size + 6 ∧
    (res.2.1 >>> 1).toNat < res.1.A + 1 + res.1.nodes.size ∧
    (res.2.2 >>> 1).toNat < res.1.A + 1 + res.1.nodes.size ∧
    evalDrPair res.1 ρ res.2 = drOr (evalDrPair g ρ a) (evalDrPair g ρ b) ∧
    (evalDrPair res.1 ρ res.2).decode =
      triOr (evalDrPair g ρ a).decode (evalDrPair g ρ b).decode := by
  let r1 := aigOr g a.1 b.1; let g1 := r1.1; let v := r1.2
  have p1 := aigOr_ok hwf ρ (a := a.1) (b := b.1) ha1 hb1 (by omega)
  have he1 : g ≤ g1 := p1.1
  have hw1 : g1.Wf := p1.2.1
  have hA1 : g1.A = g.A := he1.1.symm
  have hge1 : g.nodes.size ≤ g1.nodes.size := he1.2.1
  have hN1 : g1.nodes.size ≤ g.nodes.size + 1 := p1.2.2.1
  have hvBd : (v >>> 1).toNat < g1.A + 1 + g1.nodes.size := p1.2.2.2.1
  let r2 := aigMkAnd g1 a.2 b.2; let g2 := r2.1; let d1 := r2.2
  have p2 := aigMkAnd_props g1 a.2 b.2 none
  have he2 : g1 ≤ g2 := p2.1
  have hw2 : g2.Wf := p2.2.2.1 hw1 (by omega) (by omega)
  have hA2 : g2.A = g.A := he2.1.symm.trans hA1
  have hge2 : g1.nodes.size ≤ g2.nodes.size := he2.2.1
  have hN2 : g2.nodes.size ≤ g.nodes.size + 2 := Nat.le_trans p2.2.1 (by omega)
  have hd1Bd : (d1 >>> 1).toNat < g2.A + 1 + g2.nodes.size :=
    p2.2.2.2.1 (by omega) (by omega) (by omega)
  let r3 := aigMkAnd g2 a.2 a.1; let g3 := r3.1; let d2 := r3.2
  have p3 := aigMkAnd_props g2 a.2 a.1 none
  have he3 : g2 ≤ g3 := p3.1
  have hw3 : g3.Wf := p3.2.2.1 hw2 (by omega) (by omega)
  have hA3 : g3.A = g.A := he3.1.symm.trans hA2
  have hge3 : g2.nodes.size ≤ g3.nodes.size := he3.2.1
  have hN3 : g3.nodes.size ≤ g.nodes.size + 3 := Nat.le_trans p3.2.1 (by omega)
  have hd2Bd : (d2 >>> 1).toNat < g3.A + 1 + g3.nodes.size :=
    p3.2.2.2.1 (by omega) (by omega) (by omega)
  let r4 := aigMkAnd g3 b.2 b.1; let g4 := r4.1; let d3 := r4.2
  have p4 := aigMkAnd_props g3 b.2 b.1 none
  have he4 : g3 ≤ g4 := p4.1
  have hw4 : g4.Wf := p4.2.2.1 hw3 (by omega) (by omega)
  have hA4 : g4.A = g.A := he4.1.symm.trans hA3
  have hge4 : g3.nodes.size ≤ g4.nodes.size := he4.2.1
  have hN4 : g4.nodes.size ≤ g.nodes.size + 4 := Nat.le_trans p4.2.1 (by omega)
  have hd3Bd : (d3 >>> 1).toNat < g4.A + 1 + g4.nodes.size :=
    p4.2.2.2.1 (by omega) (by omega) (by omega)
  let r5 := aigOr g4 d1 d2; let g5 := r5.1; let d12 := r5.2
  have p5 := aigOr_ok hw4 ρ (a := d1) (b := d2) (by omega) (by omega) (by omega)
  have he5 : g4 ≤ g5 := p5.1
  have hw5 : g5.Wf := p5.2.1
  have hA5 : g5.A = g.A := he5.1.symm.trans hA4
  have hge5 : g4.nodes.size ≤ g5.nodes.size := he5.2.1
  have hN5 : g5.nodes.size ≤ g.nodes.size + 5 := Nat.le_trans p5.2.2.1 (by omega)
  have hd12Bd : (d12 >>> 1).toNat < g5.A + 1 + g5.nodes.size := p5.2.2.2.1
  let r6 := aigOr g5 d12 d3; let g6 := r6.1; let d := r6.2
  have p6 := aigOr_ok hw5 ρ (a := d12) (b := d3) hd12Bd (by omega) (by omega)
  have he6 : g5 ≤ g6 := p6.1
  have he16 : g ≤ g6 := Aig.extends_trans he1 (Aig.extends_trans he2
    (Aig.extends_trans he3 (Aig.extends_trans he4 (Aig.extends_trans he5 he6))))
  have he26 : g1 ≤ g6 := Aig.extends_trans he2
    (Aig.extends_trans he3 (Aig.extends_trans he4 (Aig.extends_trans he5 he6)))
  have he12 : g ≤ g2 := Aig.extends_trans he1 he2
  have he13 : g ≤ g3 := Aig.extends_trans he12 he3
  have hvEq : g6.evalLit ρ v = (g.evalLit ρ a.1 || g.evalLit ρ b.1) := by
    rw [Aig.evalLit_extend_node he26 hvBd]
    exact p1.2.2.2.2
  have hd1Eq : g4.evalLit ρ d1 = (g.evalLit ρ a.2 && g.evalLit ρ b.2) := by
    rw [Aig.evalLit_extend_node (Aig.extends_trans he3 he4) hd1Bd,
      p2.2.2.2.2 hw1 ρ (by omega) (by omega) (by omega),
      Aig.evalLit_extend_node he1 ha2, Aig.evalLit_extend_node he1 hb2]
  have hd2Eq : g4.evalLit ρ d2 = (g.evalLit ρ a.2 && g.evalLit ρ a.1) := by
    rw [Aig.evalLit_extend_node he4 hd2Bd,
      p3.2.2.2.2 hw2 ρ (by omega) (by omega) (by omega),
      Aig.evalLit_extend_node he12 ha2, Aig.evalLit_extend_node he12 ha1]
  have hd3Eq : g5.evalLit ρ d3 = (g.evalLit ρ b.2 && g.evalLit ρ b.1) := by
    rw [Aig.evalLit_extend_node he5 hd3Bd,
      p4.2.2.2.2 hw3 ρ (by omega) (by omega) (by omega),
      Aig.evalLit_extend_node he13 hb2, Aig.evalLit_extend_node he13 hb1]
  have hdEq : g6.evalLit ρ d =
      ((g.evalLit ρ a.2 && g.evalLit ρ b.2) || (g.evalLit ρ a.2 && g.evalLit ρ a.1) ||
       (g.evalLit ρ b.2 && g.evalLit ρ b.1)) := by
    rw [p6.2.2.2.2, p5.2.2.2.2, hd1Eq, hd2Eq, hd3Eq]
  have hev : evalDrPair (aigDrOr g a b).1 ρ (aigDrOr g a b).2 =
      drOr (evalDrPair g ρ a) (evalDrPair g ρ b) := by
    change evalDrPair g6 ρ (v, d) = _
    simp only [evalDrPair, drOr, hvEq, hdEq]
  have hvBd6 : (v >>> 1).toNat < g6.A + 1 + g6.nodes.size := by
    have hAg6 : g1.A = g6.A := he26.1
    have hNg6 : g1.nodes.size ≤ g6.nodes.size := he26.2.1
    omega
  refine ⟨he16, p6.2.1, Nat.le_trans p6.2.2.1 (by omega), hvBd6, p6.2.2.2.1, hev, ?_⟩
  rw [hev, drOr_decode]

theorem aigDrXor_ok {g : Aig} (hwf : g.Wf) (ρ : Nat → Bool) {a b : UInt32 × UInt32}
    (ha1 : (a.1 >>> 1).toNat < g.A + 1 + g.nodes.size)
    (ha2 : (a.2 >>> 1).toNat < g.A + 1 + g.nodes.size)
    (hb1 : (b.1 >>> 1).toNat < g.A + 1 + g.nodes.size)
    (hb2 : (b.2 >>> 1).toNat < g.A + 1 + g.nodes.size)
    (hbd : 2 * (g.A + 1 + g.nodes.size + 4) < 2 ^ 32) :
    let res := aigDrXor g a b
    g ≤ res.1 ∧ res.1.Wf ∧ res.1.nodes.size ≤ g.nodes.size + 4 ∧
    (res.2.1 >>> 1).toNat < res.1.A + 1 + res.1.nodes.size ∧
    (res.2.2 >>> 1).toNat < res.1.A + 1 + res.1.nodes.size ∧
    evalDrPair res.1 ρ res.2 = drXor (evalDrPair g ρ a) (evalDrPair g ρ b) ∧
    (evalDrPair res.1 ρ res.2).decode =
      triXor (evalDrPair g ρ a).decode (evalDrPair g ρ b).decode := by
  let r1 := aigXor g a.1 b.1; let g1 := r1.1; let v := r1.2
  have p1 := aigXor_ok hwf ρ (a := a.1) (b := b.1) ha1 hb1 (by omega)
  have he1 : g ≤ g1 := p1.1; have hw1 : g1.Wf := p1.2.1
  have hA1 : g1.A = g.A := he1.1.symm
  have hge1 : g.nodes.size ≤ g1.nodes.size := he1.2.1
  have hN1 : g1.nodes.size ≤ g.nodes.size + 3 := p1.2.2.1
  have hvBd : (v >>> 1).toNat < g1.A + 1 + g1.nodes.size := p1.2.2.2.1
  let r2 := aigMkAnd g1 a.2 b.2; let g2 := r2.1; let d := r2.2
  have p2 := aigMkAnd_props g1 a.2 b.2 none
  have he2 : g1 ≤ g2 := p2.1; have hw2 : g2.Wf := p2.2.2.1 hw1 (by omega) (by omega)
  have hdBd : (d >>> 1).toNat < g2.A + 1 + g2.nodes.size :=
    p2.2.2.2.1 (by omega) (by omega) (by omega)
  have hev : evalDrPair (aigDrXor g a b).1 ρ (aigDrXor g a b).2 =
      drXor (evalDrPair g ρ a) (evalDrPair g ρ b) := by
    change evalDrPair g2 ρ (v, d) = _
    simp only [evalDrPair, drXor]
    congr 1
    · rw [Aig.evalLit_extend_node he2 hvBd, p1.2.2.2.2]
    · rw [p2.2.2.2.2 hw1 ρ (by omega) (by omega) (by omega),
        Aig.evalLit_extend_node he1 ha2, Aig.evalLit_extend_node he1 hb2]
  have hvBd2 : (v >>> 1).toNat < g2.A + 1 + g2.nodes.size := by
    have hAg2 : g1.A = g2.A := he2.1
    have hNg2 : g1.nodes.size ≤ g2.nodes.size := he2.2.1
    omega
  refine ⟨Aig.extends_trans he1 he2, hw2, Nat.le_trans p2.2.1 (by omega), hvBd2, hdBd, hev, ?_⟩
  rw [hev, drXor_decode]

/-- Forward compiler mapping an original `Aig` into dual-rail form in `drBase`, given
`atomMap k = (valLit, defLit)` for atom `k ∈ [1 .. orig.A]`. -/
def aigCompileDualRailAux (orig : Aig) (idx : Nat) (acc : Aig × Array (UInt32 × UInt32)) :
    Aig × Array (UInt32 × UInt32) :=
  if h : idx < orig.nodes.size then
    let gate := orig.nodes[idx]'h
    let p1 := acc.2.getD (gate.1 >>> 1).toNat (0, 1)
    let a := if (gate.1 &&& 1) != 0 then aigDrNot p1 else p1
    let p2 := acc.2.getD (gate.2 >>> 1).toNat (0, 1)
    let b := if (gate.2 &&& 1) != 0 then aigDrNot p2 else p2
    let (g', out) := aigDrAnd acc.1 a b
    aigCompileDualRailAux orig (idx + 1) (g', acc.2.push out)
  else
    acc
termination_by orig.nodes.size - idx

/-- Compile an `orig : Aig` into a 2-valued dual-rail `Aig` starting from `drBase`, returning
the extended `Aig` and node map `node ↦ (valLit, defLit)`. -/
def aigCompileDualRail (orig drBase : Aig) (atomMap : Nat → UInt32 × UInt32) :
    Aig × Array (UInt32 × UInt32) :=
  let initMap : Array (UInt32 × UInt32) :=
    Array.ofFn (n := orig.A + 1) fun i =>
      if i.val == 0 then (0, 1) else atomMap i.val
  aigCompileDualRailAux orig 0 (drBase, initMap)

private def drCompiledInv (orig drBase : Aig) (atomMap : Nat → UInt32 × UInt32)
    (idx : Nat) (g : Aig) (mp : Array (UInt32 × UInt32)) : Prop :=
  drBase ≤ g ∧ g.Wf ∧ g.nodes.size ≤ drBase.nodes.size + 6 * idx ∧
  mp.size = orig.A + 1 + idx ∧
  (∀ n (hn : n < mp.size),
    (mp[n].1 >>> 1).toNat < g.A + 1 + g.nodes.size ∧
    (mp[n].2 >>> 1).toNat < g.A + 1 + g.nodes.size) ∧
  (∀ ρ : Nat → Bool, ∀ n < mp.size,
    let ρTri : Nat → Tri := fun k =>
      (evalDrPair drBase ρ (atomMap k)).decode
    (evalDrPair g ρ (mp.getD n (0, 1))).decode =
      aigEvalNodeTri orig ρTri n)

private theorem aigCompileDualRailAux_ok (orig drBase : Aig) (hwfOrig : orig.Wf)
    (hwfDr : drBase.Wf) (atomMap : Nat → UInt32 × UInt32)
    (hAtomBd : ∀ k, 1 ≤ k → k ≤ orig.A →
      ((atomMap k).1 >>> 1).toNat < drBase.A + 1 + drBase.nodes.size ∧
      ((atomMap k).2 >>> 1).toNat < drBase.A + 1 + drBase.nodes.size)
    (hbd : 2 * (drBase.A + 1 + drBase.nodes.size + 6 * orig.nodes.size) < 2 ^ 32)
    (idx : Nat) (hidx : idx ≤ orig.nodes.size)
    (acc : Aig × Array (UInt32 × UInt32))
    (hinv : drCompiledInv orig drBase atomMap idx acc.1 acc.2) :
    drCompiledInv orig drBase atomMap orig.nodes.size
      (aigCompileDualRailAux orig idx acc).1
      (aigCompileDualRailAux orig idx acc).2 := by
  unfold aigCompileDualRailAux
  split
  · next hlt =>
    rcases acc with ⟨g, mp⟩
    dsimp only at hinv ⊢
    rcases hinv with ⟨hext, hwfG, hszG, hszM, hbdM, hsem⟩
    have hgate := hwfOrig idx hlt
    have hn1 : (orig.nodes[idx].1 >>> 1).toNat < mp.size := by omega
    have hn2 : (orig.nodes[idx].2 >>> 1).toNat < mp.size := by omega
    have hp1Bd := hbdM _ hn1
    have hp2Bd := hbdM _ hn2
    let p1 := mp.getD (orig.nodes[idx].1 >>> 1).toNat (0, 1)
    let a := if (orig.nodes[idx].1 &&& 1) != 0 then aigDrNot p1 else p1
    let p2 := mp.getD (orig.nodes[idx].2 >>> 1).toNat (0, 1)
    let b := if (orig.nodes[idx].2 &&& 1) != 0 then aigDrNot p2 else p2
    have ha1 : (a.1 >>> 1).toNat < g.A + 1 + g.nodes.size := by
      dsimp only [a, p1]
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hn1, Option.getD_some]
      split
      · simp only [aigDrNot, u32_lsr1_xor1_d]; exact hp1Bd.1
      · exact hp1Bd.1
    have ha2 : (a.2 >>> 1).toNat < g.A + 1 + g.nodes.size := by
      dsimp only [a, p1]
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hn1, Option.getD_some]
      split
      · simp only [aigDrNot]; exact hp1Bd.2
      · exact hp1Bd.2
    have hb1 : (b.1 >>> 1).toNat < g.A + 1 + g.nodes.size := by
      dsimp only [b, p2]
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hn2, Option.getD_some]
      split
      · simp only [aigDrNot, u32_lsr1_xor1_d]; exact hp2Bd.1
      · exact hp2Bd.1
    have hb2 : (b.2 >>> 1).toNat < g.A + 1 + g.nodes.size := by
      dsimp only [b, p2]
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hn2, Option.getD_some]
      split
      · simp only [aigDrNot]; exact hp2Bd.2
      · exact hp2Bd.2
    have hbdStep : 2 * (g.A + 1 + g.nodes.size + 6) < 2 ^ 32 := by
      have hAg : g.A = drBase.A := hext.1.symm
      omega
    have hstep : ∀ ρ : Nat → Bool,
        g ≤ (aigDrAnd g a b).1 ∧ (aigDrAnd g a b).1.Wf ∧
        (aigDrAnd g a b).1.nodes.size ≤ g.nodes.size + 6 ∧
        ((aigDrAnd g a b).2.1 >>> 1).toNat <
          (aigDrAnd g a b).1.A + 1 + (aigDrAnd g a b).1.nodes.size ∧
        ((aigDrAnd g a b).2.2 >>> 1).toNat <
          (aigDrAnd g a b).1.A + 1 + (aigDrAnd g a b).1.nodes.size ∧
        (evalDrPair (aigDrAnd g a b).1 ρ (aigDrAnd g a b).2).decode =
          triAnd (evalDrPair g ρ a).decode (evalDrPair g ρ b).decode := by
      intro ρ
      have hr := aigDrAnd_ok hwfG ρ ha1 ha2 hb1 hb2 hbdStep
      exact ⟨hr.1, hr.2.1, hr.2.2.1, hr.2.2.2.1, hr.2.2.2.2.1, hr.2.2.2.2.2.2⟩
    have h0 := hstep (fun _ => false)
    have hA0 : (aigDrAnd g a b).1.A = g.A := h0.1.1.symm
    have hge0 : g.nodes.size ≤ (aigDrAnd g a b).1.nodes.size := h0.1.2.1
    have hsz0 : (aigDrAnd g a b).1.nodes.size ≤ g.nodes.size + 6 := h0.2.2.1
    refine aigCompileDualRailAux_ok orig drBase hwfOrig hwfDr atomMap hAtomBd hbd
      (idx + 1) hlt ((aigDrAnd g a b).1, mp.push (aigDrAnd g a b).2)
      ⟨Aig.extends_trans hext h0.1, h0.2.1, Nat.le_trans hsz0 (by omega),
        by simp [Array.size_push, hszM]; omega, ?_, ?_⟩
    · intro n hn
      simp only [Array.size_push] at hn
      simp only [Array.getElem_push]
      split
      · next hn' =>
        have hb := hbdM n hn'
        exact ⟨by omega, by omega⟩
      · exact ⟨h0.2.2.2.1, h0.2.2.2.2.1⟩
    · intro ρ n hn
      simp only [Array.size_push] at hn
      let ρTri : Nat → Tri := fun k => (evalDrPair drBase ρ (atomMap k)).decode
      by_cases hn' : n < mp.size
      · have hmem := hbdM n hn'
        have hget : (mp.push (aigDrAnd g a b).2).getD n (0, 1) = mp.getD n (0, 1) := by
          simp [Array.getD_eq_getD_getElem?, Array.getElem?_push, Nat.ne_of_lt hn']
        rw [hget]
        have hmp_eq : mp.getD n (0, 1) = mp[n] := by
          simp [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hn']
        have hExtEval : evalDrPair (aigDrAnd g a b).1 ρ (mp.getD n (0, 1)) =
            evalDrPair g ρ (mp.getD n (0, 1)) := by
          rw [hmp_eq]
          simp only [evalDrPair]
          rw [Aig.evalLit_extend_node h0.1 hmem.1, Aig.evalLit_extend_node h0.1 hmem.2]
        rw [hExtEval]
        exact hsem ρ n hn'
      · have hneq : n = orig.A + 1 + idx := by omega
        subst hneq
        have hget : (mp.push (aigDrAnd g a b).2).getD (orig.A + 1 + idx) (0, 1) =
            (aigDrAnd g a b).2 := by
          rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by simp [hszM])]
          simp [Array.getElem_push, hszM]
        dsimp only [ρTri]
        rw [hget, (hstep ρ).2.2.2.2.2, aigEvalNodeTri_gate hwfOrig _ hlt]
        have hevalLit : ∀ (l : UInt32) (hl : (l >>> 1).toNat < mp.size),
            (evalDrPair g ρ (let p := mp.getD (l >>> 1).toNat (0, 1);
              if (l &&& 1) != 0 then aigDrNot p else p)).decode =
            aigEvalLitTri orig ρTri l := by
          intro l hl
          have hnode : (evalDrPair g ρ (mp.getD (l >>> 1).toNat (0, 1))).decode =
              aigEvalNodeTri orig ρTri (l >>> 1).toNat := hsem ρ (l >>> 1).toNat hl
          by_cases hneg : ((l &&& 1) != 0) = true
          · simp only [hneg, ↓reduceIte]
            rw [aigDrNot_eval, drNot_decode, hnode]
            simp [aigEvalLitTri, hneg]
          · simp only [hneg, Bool.false_eq_true, ↓reduceIte]
            rw [hnode]
            simp [aigEvalLitTri, hneg]
        congr 1
        · exact hevalLit orig.nodes[idx].1 hn1
        · exact hevalLit orig.nodes[idx].2 hn2
  · next hge =>
    have heq : idx = orig.nodes.size := by omega
    subst heq
    exact hinv
termination_by orig.nodes.size - idx

theorem aigCompileDualRail_ok (orig drBase : Aig) (hwfOrig : orig.Wf) (hwfDr : drBase.Wf)
    (atomMap : Nat → UInt32 × UInt32)
    (hAtomBd : ∀ k, 1 ≤ k → k ≤ orig.A →
      ((atomMap k).1 >>> 1).toNat < drBase.A + 1 + drBase.nodes.size ∧
      ((atomMap k).2 >>> 1).toNat < drBase.A + 1 + drBase.nodes.size)
    (hbd : 2 * (drBase.A + 1 + drBase.nodes.size + 6 * orig.nodes.size) < 2 ^ 32) :
    let res := aigCompileDualRail orig drBase atomMap
    drBase ≤ res.1 ∧ res.1.Wf ∧
    res.2.size = orig.A + 1 + orig.nodes.size ∧
    (∀ n (hn : n < res.2.size),
      (res.2[n].1 >>> 1).toNat < res.1.A + 1 + res.1.nodes.size ∧
      (res.2[n].2 >>> 1).toNat < res.1.A + 1 + res.1.nodes.size) ∧
    (∀ ρ : Nat → Bool, ∀ n < orig.A + 1 + orig.nodes.size,
      let ρTri : Nat → Tri := fun k => (evalDrPair drBase ρ (atomMap k)).decode
      (evalDrPair res.1 ρ (res.2.getD n (0, 1))).decode = aigEvalNodeTri orig ρTri n) := by
  let initMap : Array (UInt32 × UInt32) :=
    Array.ofFn (n := orig.A + 1) fun i => if i.val == 0 then (0, 1) else atomMap i.val
  have hinit : drCompiledInv orig drBase atomMap 0 drBase initMap := by
    refine ⟨Aig.extends_rfl drBase, hwfDr, by simp, by simp [initMap], ?_, ?_⟩
    · intro n hn
      simp only [initMap, Array.size_ofFn] at hn
      simp only [initMap, Array.getElem_ofFn]
      split
      · simp; omega
      · next hne =>
        have hnz : n ≠ 0 := by simpa using hne
        exact hAtomBd n (Nat.pos_of_ne_zero hnz) (by omega)
    · intro ρ n hn
      simp only [initMap, Array.size_ofFn] at hn
      simp only [initMap, Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, hn, ↓reduceDIte,
        Option.getD_some]
      split
      · next hz =>
        have hz' : n = 0 := by simpa using hz
        subst hz'
        simp [evalDrPair, aigEvalNodeTri_zero]
      · next hne =>
        have hnz : n ≠ 0 := by simpa using hne
        rw [aigEvalNodeTri_atom orig _ (Nat.pos_of_ne_zero hnz) (by omega)]
  have hfin := aigCompileDualRailAux_ok orig drBase hwfOrig hwfDr atomMap hAtomBd hbd
    0 (Nat.zero_le _) (drBase, initMap) hinit
  refine ⟨hfin.1, hfin.2.1, hfin.2.2.2.1, hfin.2.2.2.2.1, fun ρ n hn => hfin.2.2.2.2.2 ρ n ?_⟩
  rw [hfin.2.2.2.1]
  exact hn

end

end LeanQbe.T.Examples.Cec.Seq
