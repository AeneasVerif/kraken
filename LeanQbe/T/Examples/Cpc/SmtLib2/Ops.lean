/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cpc.SmtLib2.Sort
public import LeanQbe.T.Examples.Cpc.SmtLib2.RealField
public import LeanQbe.T.Examples.Cpc.SmtLib2.Value
public import LeanQbe.T.Examples.Cpc.SmtLib2.Model
import Init.Data.BitVec.Lemmas
import Init.Omega

/-!
# SMT-LIB 2.6 Theory Operators & Axiom Lemmas (`SmtLib2/Ops.lean`)

Pure L0 specification of SMT-LIB 2.6 operators and their standard axiom lemmas
across all six PR 0.1 theories, with **zero** LeanQbe compiler imports:

1. `Ops.Core` — propositional connectives over `Prop`, polymorphic equality,
   `ite`, variadic connectives, `distinct` at every sort, and `@purify`.
2. `Ops.Ints` — integer arithmetic, model-parameterized Boute Euclidean `div`
   and `mod` (uninterpreted at `0`), total `div_total`/`mod_total`, `divisible`,
   comparisons, and cvc5 `Ints.eo` helpers (`int.pow2`, `int.is_pow2`, `int.log2`).
3. `Ops.Reals` — ordered field operations polymorphic over `[RealField R]`,
   model-parameterized real division (uninterpreted at `0`), `div_total`, `abs`,
   comparisons, and `Reals_Ints` conversions (`to_real`, `to_int`, `is_int`).
4. `Ops.Bv` — full SMT-LIB 2.6/2.7 `FixedSizeBitVectors` + `ArithBvConv`
   operators with exact SMT-LIB total division (`bvudiv x 0 = allOnes`,
   `bvurem x 0 = x`, `bvsdiv`, `bvsrem`, `bvsmod`), shifts, extraction,
   extension, repeat, rotate, comparisons, overflow predicates, and conversions.
5. `Ops.Arrays` — `ArraysEx` (`select`, `store`, `const`, `@array_deq_diff`)
   over arbitrary sorts with read-over-write and extensionality axioms.
6. `Ops.Uf` — arbitrary-arity uninterpreted function application & congruence.

Hygiene: there is NO module-level `open Classical`; classical choice is confined
strictly to the definitions that mathematically require it (`smtIte`, `realDiv`,
`realAbs`, `Arrays.store`, `Arrays.deqDiff`), leaving all computable operators
free of spurious `Classical.choice` pollution.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cpc.SmtLib2.Ops

/-! ## 1. Core Theory (`Bool` as `Prop`, polymorphic `=`, `ite`, `distinct`) -/

namespace Core

@[expose] public def smtTrue : Prop := True

@[expose] public def smtFalse : Prop := False

@[expose] public def smtNot (p : Prop) : Prop := ¬ p

@[expose] public def smtAnd (p q : Prop) : Prop := p ∧ q

@[expose] public def smtOr (p q : Prop) : Prop := p ∨ q

@[expose] public def smtXor (p q : Prop) : Prop := (p ∧ ¬ q) ∨ (¬ p ∧ q)

@[expose] public def smtImp (p q : Prop) : Prop := p → q

@[expose] public def smtEq {α : Type} (x y : α) : Prop := x = y

/-- Polymorphic SMT-LIB 2.6 `ite` over any sort carrier `α` using `Classical.propDecidable`. -/
@[expose] public noncomputable def smtIte {α : Type} (c : Prop) (t e : α) : α :=
  @ite α c (Classical.propDecidable c) t e

/-- Propositional characterization of Boolean `ite` without choice. -/
@[expose] public def smtIteProp (c t e : Prop) : Prop := (c ∧ t) ∨ (¬ c ∧ e)

/-- Variadic conjunction (`:left-assoc`, identity `True`). -/
@[expose] public def smtAndN : List Prop → Prop
  | []      => True
  | p :: ps => p ∧ smtAndN ps

/-- Variadic disjunction (`:left-assoc`, identity `False`). -/
@[expose] public def smtOrN : List Prop → Prop
  | []      => False
  | p :: ps => p ∨ smtOrN ps

/-- Variadic left-associative exclusive-or (`:left-assoc`, identity `False`). -/
@[expose] public def smtXorN : List Prop → Prop
  | []           => False
  | [p]          => p
  | p :: q :: ps => smtXorN (smtXor p q :: ps)

/-- Variadic right-associative implication (`:right-assoc`, identity `True`). -/
@[expose] public def smtImpN : List Prop → Prop
  | []      => True
  | [p]     => p
  | p :: ps => p → smtImpN ps

/-- Variadic chainable equality (`:chainable`, SMT-LIB 2.6 `(= x₁ x₂ ... xₙ)`). -/
@[expose] public def smtEqChain {α : Type} : List α → Prop
  | []           => True
  | [_]          => True
  | x :: y :: xs => x = y ∧ smtEqChain (y :: xs)

/-- Variadic pairwise distinctness at ANY sort (`:pairwise`, SMT-LIB 2.6 `(distinct ...)`). -/
@[expose] public def smtDistinct {α : Type} (xs : List α) : Prop :=
  xs.Pairwise (· ≠ ·)

/-- cvc5 `@purify` semantic identity wrapper. -/
@[expose] public def smtPurify {α : Type} (x : α) : α := x

/-! ### Core SMT-LIB 2.6 Axiom & Algebraic Lemmas -/

public theorem em (p : Prop) : smtOr p (smtNot p) :=
  Classical.em p

public theorem not_not (p : Prop) : smtNot (smtNot p) ↔ p :=
  Classical.not_not

public theorem not_not_eq (p : Prop) : smtNot (smtNot p) = p :=
  propext Classical.not_not

public theorem not_true_eq : smtNot smtTrue = smtFalse :=
  propext ⟨fun h => h trivial, False.elim⟩

public theorem not_false_eq : smtNot smtFalse = smtTrue :=
  propext ⟨fun _ => trivial, fun _ h => h⟩

public theorem and_comm (p q : Prop) : smtAnd p q = smtAnd q p :=
  propext And.comm

public theorem and_assoc (p q r : Prop) : smtAnd (smtAnd p q) r = smtAnd p (smtAnd q r) :=
  propext _root_.and_assoc

public theorem and_idem (p : Prop) : smtAnd p p = p :=
  propext ⟨fun h => h.1, fun h => ⟨h, h⟩⟩

public theorem and_true (p : Prop) : smtAnd p smtTrue = p :=
  _root_.and_true p

public theorem and_false (p : Prop) : smtAnd p smtFalse = smtFalse :=
  _root_.and_false p

public theorem or_comm (p q : Prop) : smtOr p q = smtOr q p :=
  propext Or.comm

public theorem or_assoc (p q r : Prop) : smtOr (smtOr p q) r = smtOr p (smtOr q r) :=
  propext _root_.or_assoc

public theorem or_idem (p : Prop) : smtOr p p = p :=
  propext ⟨fun h => h.elim id id, Or.inl⟩

public theorem or_true (p : Prop) : smtOr p smtTrue = smtTrue :=
  _root_.or_true p

public theorem or_false (p : Prop) : smtOr p smtFalse = p :=
  _root_.or_false p

public theorem and_or_distrib (p q r : Prop) :
    smtAnd p (smtOr q r) = smtOr (smtAnd p q) (smtAnd p r) :=
  propext and_or_left

public theorem or_and_distrib (p q r : Prop) :
    smtOr p (smtAnd q r) = smtAnd (smtOr p q) (smtOr p r) :=
  propext or_and_left

public theorem imp_iff_or (p q : Prop) : smtImp p q ↔ smtOr (smtNot p) q := by
  cases Classical.em p with
  | inl hp => simp [smtImp, smtOr, smtNot, hp]
  | inr hnp => simp [smtImp, smtOr, smtNot, hnp]

public theorem not_and (p q : Prop) : smtNot (smtAnd p q) ↔ smtOr (smtNot p) (smtNot q) :=
  Classical.not_and_iff_not_or_not

public theorem not_or (p q : Prop) : smtNot (smtOr p q) ↔ smtAnd (smtNot p) (smtNot q) :=
  _root_.not_or

public theorem not_imp (p q : Prop) : smtNot (smtImp p q) ↔ smtAnd p (smtNot q) :=
  Classical.not_imp_iff_and_not

public theorem xor_comm (p q : Prop) : smtXor p q = smtXor q p :=
  propext ⟨fun | .inl h => .inr ⟨h.2, h.1⟩ | .inr h => .inl ⟨h.2, h.1⟩,
           fun | .inl h => .inr ⟨h.2, h.1⟩ | .inr h => .inl ⟨h.2, h.1⟩⟩

public theorem xor_iff_not_iff (p q : Prop) : smtXor p q ↔ ¬ (p ↔ q) := by
  constructor
  · rintro (⟨hp, hnq⟩ | ⟨hnp, hq⟩) hiff
    · exact hnq (hiff.mp hp)
    · exact hnp (hiff.mpr hq)
  · intro h
    cases Classical.em p with
    | inl hp =>
      cases Classical.em q with
      | inl hq => exact (h ⟨fun _ => hq, fun _ => hp⟩).elim
      | inr hnq => exact Or.inl ⟨hp, hnq⟩
    | inr hnp =>
      cases Classical.em q with
      | inl hq => exact Or.inr ⟨hnp, hq⟩
      | inr hnq => exact (h ⟨fun hp => (hnp hp).elim, fun hq => (hnq hq).elim⟩).elim

public theorem xor_iff_ne (p q : Prop) : smtXor p q ↔ p ≠ q := by
  rw [xor_iff_not_iff, ne_eq, Value.bool_eq_iff]

public theorem xor_assoc (p q r : Prop) : smtXor (smtXor p q) r = smtXor p (smtXor q r) := by
  apply propext
  rcases Value.bool_eq_true_or_false p with rfl | rfl <;>
  rcases Value.bool_eq_true_or_false q with rfl | rfl <;>
  rcases Value.bool_eq_true_or_false r with rfl | rfl <;>
  simp [smtXor]

public theorem xor_self (p : Prop) : smtXor p p = smtFalse :=
  propext ⟨fun | .inl ⟨h, hn⟩ => hn h | .inr ⟨hn, h⟩ => hn h, False.elim⟩

public theorem xor_false (p : Prop) : smtXor p smtFalse = p :=
  propext ⟨fun | .inl ⟨h, _⟩ => h | .inr ⟨_, h⟩ => h.elim, fun h => .inl ⟨h, id⟩⟩

public theorem xor_true (p : Prop) : smtXor p smtTrue = smtNot p :=
  propext ⟨fun | .inl ⟨_, h⟩ => (h trivial).elim | .inr ⟨hn, _⟩ => hn,
           fun hn => .inr ⟨hn, trivial⟩⟩

public theorem ite_true {α : Type} (t e : α) : smtIte smtTrue t e = t := by
  unfold smtIte smtTrue
  simp

public theorem ite_false {α : Type} (t e : α) : smtIte smtFalse t e = e := by
  unfold smtIte smtFalse
  simp

public theorem ite_of_pos {α : Type} {c : Prop} (hc : c) (t e : α) : smtIte c t e = t := by
  unfold smtIte
  simp [hc]

public theorem ite_of_neg {α : Type} {c : Prop} (hc : ¬ c) (t e : α) : smtIte c t e = e := by
  unfold smtIte
  simp [hc]

public theorem ite_same {α : Type} (c : Prop) (x : α) : smtIte c x x = x := by
  cases Classical.em c with
  | inl hc => exact ite_of_pos hc x x
  | inr hc => exact ite_of_neg hc x x

public theorem ite_not {α : Type} (c : Prop) (t e : α) :
    smtIte (smtNot c) t e = smtIte c e t := by
  unfold smtNot
  cases Classical.em c with
  | inl hc =>
    rw [ite_of_pos hc, ite_of_neg (fun h => h hc)]
  | inr hc =>
    rw [ite_of_neg hc, ite_of_pos hc]

public theorem ite_lift_app {α β : Type} (f : α → β) (c : Prop) (t e : α) :
    f (smtIte c t e) = smtIte c (f t) (f e) := by
  cases Classical.em c with
  | inl hc => rw [ite_of_pos hc, ite_of_pos hc]
  | inr hc => rw [ite_of_neg hc, ite_of_neg hc]

public theorem ite_eq_iteProp (c t e : Prop) : smtIte c t e = smtIteProp c t e := by
  cases Classical.em c with
  | inl hc =>
    rw [ite_of_pos hc]
    exact propext
      ⟨fun ht => .inl ⟨hc, ht⟩,
       fun | .inl ⟨_, ht⟩ => ht | .inr ⟨hnc, _⟩ => (hnc hc).elim⟩
  | inr hnc =>
    rw [ite_of_neg hnc]
    exact propext
      ⟨fun he => .inr ⟨hnc, he⟩,
       fun | .inl ⟨hc, _⟩ => (hnc hc).elim | .inr ⟨_, he⟩ => he⟩

public theorem eq_refl {α : Type} (x : α) : smtEq x x := rfl

public theorem eq_symm {α : Type} {x y : α} (h : smtEq x y) : smtEq y x := h.symm

public theorem eq_trans {α : Type} {x y z : α} (h₁ : smtEq x y) (h₂ : smtEq y z) : smtEq x z :=
  h₁.trans h₂

public theorem andN_iff (ps : List Prop) : smtAndN ps ↔ ∀ p ∈ ps, p := by
  induction ps with
  | nil => simp [smtAndN]
  | cons p ps ih =>
    constructor
    · rintro ⟨hp, hps⟩ q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · exact hp
      · exact ih.mp hps q hq
    · intro h
      exact ⟨h p (List.mem_cons_self ..), ih.mpr fun q hq => h q (List.mem_cons_of_mem _ hq)⟩

public theorem orN_iff (ps : List Prop) : smtOrN ps ↔ ∃ p ∈ ps, p := by
  induction ps with
  | nil => simp [smtOrN]
  | cons p ps ih =>
    constructor
    · rintro (hp | hps)
      · exact ⟨p, List.mem_cons_self .., hp⟩
      · rcases ih.mp hps with ⟨q, hq, hqp⟩
        exact ⟨q, List.mem_cons_of_mem _ hq, hqp⟩
    · rintro ⟨q, hq, hqp⟩
      rcases List.mem_cons.mp hq with rfl | hq
      · exact Or.inl hqp
      · exact Or.inr (ih.mpr ⟨q, hq, hqp⟩)

public theorem eqChain_iff {α : Type} :
    ∀ xs : List α, smtEqChain xs ↔ ∀ x ∈ xs, ∀ y ∈ xs, x = y
  | [] => by simp [smtEqChain]
  | [x] => by simp [smtEqChain]
  | x :: y :: xs => by
    rw [smtEqChain, eqChain_iff (y :: xs)]
    constructor
    · rintro ⟨hxy, hrest⟩ a ha b hb
      rcases List.mem_cons.mp ha with ha' | ha <;>
      rcases List.mem_cons.mp hb with hb' | hb
      · rw [ha', hb']
      · rw [ha']; exact hxy.trans (hrest y (List.mem_cons_self ..) b hb)
      · rw [hb']; exact (hxy.trans (hrest y (List.mem_cons_self ..) a ha)).symm
      · exact hrest a ha b hb
    · intro h
      refine ⟨h x (List.mem_cons_self ..) y (List.mem_cons_of_mem _ (List.mem_cons_self ..)), ?_⟩
      intro a ha b hb
      exact h a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb)

public theorem distinct_nil {α : Type} : smtDistinct ([] : List α) :=
  List.Pairwise.nil

public theorem distinct_singleton {α : Type} (x : α) : smtDistinct [x] :=
  List.pairwise_singleton _ _

public theorem distinct_two {α : Type} (x y : α) : smtDistinct [x, y] ↔ x ≠ y := by
  simp [smtDistinct]

public theorem distinct_cons {α : Type} (x : α) (xs : List α) :
    smtDistinct (x :: xs) ↔ (∀ y ∈ xs, x ≠ y) ∧ smtDistinct xs :=
  List.pairwise_cons

/-- Cardinality conflict on `Bool`: three propositions can never be pairwise distinct. -/
public theorem distinct_bool_three_false (p q r : Prop) : ¬ smtDistinct [p, q, r] := by
  intro h
  rcases List.pairwise_cons.mp h with ⟨hp, hqr⟩
  rcases List.pairwise_cons.mp hqr with ⟨hq, _⟩
  rcases Value.bool_card_two p q r with hpq | hpr | hqr'
  · exact hp q (List.mem_cons_self ..) hpq
  · exact hp r (List.mem_cons_of_mem _ (List.mem_cons_self ..)) hpr
  · exact hq r (List.mem_cons_self ..) hqr'

public theorem purify_eq {α : Type} (x : α) : smtPurify x = x := rfl

end Core

/-! ## 2. Integers Theory (`Ints`, Boute Euclidean `div`/`mod`, cvc5 `Ints.eo`) -/

namespace Ints

@[expose] public def intNeg (a : Int) : Int := -a

@[expose] public def intAbs (a : Int) : Int := (a.natAbs : Int)

@[expose] public def intAdd (a b : Int) : Int := a + b

@[expose] public def intSub (a b : Int) : Int := a - b

@[expose] public def intMul (a b : Int) : Int := a * b

/-- SMT-LIB 2.6 integer division `(div a b)`: Boute Euclidean for `b ≠ 0`,
uninterpreted `M.divZ a` for `b = 0`. Computable and choice-free. -/
@[expose] public def intDiv {sig : Sig} (M : Model sig) (a b : Int) : Int :=
  M.intDiv a b

/-- SMT-LIB 2.6 integer modulo `(mod a b)`: Boute Euclidean for `b ≠ 0`,
uninterpreted `M.modZ a` for `b = 0`. Computable and choice-free. -/
@[expose] public def intMod {sig : Sig} (M : Model sig) (a b : Int) : Int :=
  M.intMod a b

/-- cvc5 `div_total`: coincides with Lean `Int.ediv` (`a / 0 = 0`). Computable, choice-free. -/
@[expose] public def intDivTotal (a b : Int) : Int :=
  if b = 0 then 0 else Int.ediv a b

/-- cvc5 `mod_total`: coincides with Lean `Int.emod` (`a % 0 = a`). Computable, choice-free. -/
@[expose] public def intModTotal (a b : Int) : Int :=
  if b = 0 then a else Int.emod a b

/-- SMT-LIB 2.6 `((_ divisible n) a)`: `∃ k : Int, a = n * k`. -/
@[expose] public def intDivisible (n : Nat) (a : Int) : Prop :=
  ∃ k : Int, a = (n : Int) * k

@[expose] public def intLe (a b : Int) : Prop := a ≤ b

@[expose] public def intLt (a b : Int) : Prop := a < b

@[expose] public def intGe (a b : Int) : Prop := b ≤ a

@[expose] public def intGt (a b : Int) : Prop := b < a

/-- Variadic integer sum (`[] => 0`). -/
@[expose] public def intAddN : List Int → Int
  | []      => 0
  | x :: xs => x + intAddN xs

/-- Variadic integer product (`[] => 1`). -/
@[expose] public def intMulN : List Int → Int
  | []      => 1
  | x :: xs => x * intMulN xs

/-- Variadic left-associative integer subtraction `(- a b₁ ... bₖ)`. -/
@[expose] public def intSubN (a : Int) (bs : List Int) : Int :=
  bs.foldl (· - ·) a

/-- cvc5 `int.pow2`: `2^n` for `n ≥ 0`, `0` for `n < 0`. Computable, choice-free. -/
@[expose] public def intPow2 (n : Int) : Int :=
  if 0 ≤ n then ((2 ^ n.toNat : Nat) : Int) else 0

/-- cvc5 `int.is_pow2`: `∃ k : Nat, n = 2^k`. -/
@[expose] public def intIsPow2 (n : Int) : Prop :=
  ∃ k : Nat, n = ((2 ^ k : Nat) : Int)

/-- Computable Boolean decision procedure for `intIsPow2`. -/
@[expose] public def intIsPow2B (n : Int) : Bool :=
  if 0 < n then
    let m := n.toNat
    decide (m &&& (m - 1) == 0)
  else
    false

/-- cvc5 `int.log2`: `⌊log₂ n⌋` for `n > 0`, `0` for `n ≤ 0`. Computable, choice-free. -/
@[expose] public def intLog2 (n : Int) : Int :=
  if 0 < n then (Nat.log2 n.toNat : Int) else 0

/-! ### Ints SMT-LIB 2.6 Axiom Lemmas (Boute Euclidean `div`/`mod` & Arithmetic) -/

public theorem intAbs_eq_ite (a : Int) : intAbs a = if a < 0 then -a else a := by
  unfold intAbs
  omega

public theorem intAbs_nonneg (a : Int) : 0 ≤ intAbs a := by
  unfold intAbs
  omega

public theorem intAbs_neg (a : Int) : intAbs (-a) = intAbs a := by
  unfold intAbs
  simp [Int.natAbs_neg]

public theorem intAbs_mul (a b : Int) : intAbs (a * b) = intAbs a * intAbs b := by
  unfold intAbs
  simp [Int.natAbs_mul]

/-- SMT-LIB 2.6 Boute Euclidean division identity: `b * (a div b) + (a mod b) = a` for `b ≠ 0`. -/
public theorem intDiv_mod_spec {sig : Sig} (M : Model sig) (a : Int) {b : Int} (hb : b ≠ 0) :
    b * intDiv M a b + intMod M a b = a :=
  M.intDiv_mod_spec a hb

/-- SMT-LIB 2.6 Boute Euclidean remainder lower bound: `0 ≤ a mod b` for `b ≠ 0`. -/
public theorem intMod_nonneg {sig : Sig} (M : Model sig) (a : Int) {b : Int} (hb : b ≠ 0) :
    0 ≤ intMod M a b :=
  M.intMod_nonneg a hb

/-- SMT-LIB 2.6 Boute Euclidean remainder upper bound: `a mod b < |b|` for `b ≠ 0`. -/
public theorem intMod_lt_abs {sig : Sig} (M : Model sig) (a : Int) {b : Int} (hb : b ≠ 0) :
    intMod M a b < intAbs b :=
  M.intMod_lt_natAbs a hb

/-- Full Boute Euclidean specification bundled as one theorem. -/
public theorem boute_div_mod_spec {sig : Sig} (M : Model sig) (a : Int) {b : Int} (hb : b ≠ 0) :
    b * intDiv M a b + intMod M a b = a ∧ 0 ≤ intMod M a b ∧ intMod M a b < intAbs b :=
  ⟨intDiv_mod_spec M a hb, intMod_nonneg M a hb, intMod_lt_abs M a hb⟩

/-- Uniqueness of Boute Euclidean quotient and remainder for `b ≠ 0`. -/
public theorem boute_div_mod_unique {sig : Sig} (M : Model sig) {a b q r : Int}
    (hb : b ≠ 0) (heq : b * q + r = a) (hlo : 0 ≤ r) (hhi : r < intAbs b) :
    q = intDiv M a b ∧ r = intMod M a b :=
  M.intDiv_mod_unique hb heq hlo hhi

/-- Boute sign law for quotient: `a div (-b) = -(a div b)` for `b ≠ 0`. -/
public theorem intDiv_neg_right {sig : Sig} (M : Model sig) (a : Int) {b : Int} (hb : b ≠ 0) :
    intDiv M a (-b) = -(intDiv M a b) := by
  have hnb : -b ≠ 0 := by omega
  rw [intDiv, intDiv, M.intDiv_of_ne_zero a hnb, M.intDiv_of_ne_zero a hb]
  exact Int.ediv_neg a b

/-- Boute sign law for remainder: `a mod (-b) = a mod b` for `b ≠ 0`. -/
public theorem intMod_neg_right {sig : Sig} (M : Model sig) (a : Int) {b : Int} (hb : b ≠ 0) :
    intMod M a (-b) = intMod M a b := by
  have hnb : -b ≠ 0 := by omega
  rw [intMod, intMod, M.intMod_of_ne_zero a hnb, M.intMod_of_ne_zero a hb]
  exact Int.emod_neg a b

public theorem intDiv_zero {sig : Sig} (M : Model sig) (a : Int) :
    intDiv M a 0 = M.divZ a :=
  M.intDiv_zero a

public theorem intMod_zero {sig : Sig} (M : Model sig) (a : Int) :
    intMod M a 0 = M.modZ a :=
  M.intMod_zero a

public theorem intDiv_one {sig : Sig} (M : Model sig) (a : Int) :
    intDiv M a 1 = a := by
  rw [intDiv, M.intDiv_of_ne_zero a (by decide)]
  exact Int.ediv_one a

public theorem intMod_one {sig : Sig} (M : Model sig) (a : Int) :
    intMod M a 1 = 0 := by
  rw [intMod, M.intMod_of_ne_zero a (by decide)]
  exact Int.emod_one a

public theorem intDivTotal_eq_ediv (a b : Int) : intDivTotal a b = Int.ediv a b := by
  unfold intDivTotal
  split
  · rename_i h; subst h; exact (Int.ediv_zero a).symm
  · rfl

public theorem intModTotal_eq_emod (a b : Int) : intModTotal a b = Int.emod a b := by
  unfold intModTotal
  split
  · rename_i h; subst h; exact (Int.emod_zero a).symm
  · rfl

public theorem intDiv_eq_divTotal {sig : Sig} (M : Model sig) (a : Int) {b : Int} (hb : b ≠ 0) :
    intDiv M a b = intDivTotal a b := by
  rw [intDiv, M.intDiv_of_ne_zero a hb, intDivTotal_eq_ediv]

public theorem intMod_eq_modTotal {sig : Sig} (M : Model sig) (a : Int) {b : Int} (hb : b ≠ 0) :
    intMod M a b = intModTotal a b := by
  rw [intMod, M.intMod_of_ne_zero a hb, intModTotal_eq_emod]

public theorem intDivisible_iff_mod_zero {sig : Sig} (M : Model sig) {n : Nat}
    (hn : 0 < n) (a : Int) :
    intDivisible n a ↔ intMod M a (n : Int) = 0 := by
  have hne : (n : Int) ≠ 0 := by omega
  constructor
  · rintro ⟨k, rfl⟩
    rw [intMod, M.intMod_of_ne_zero _ hne]
    exact Int.mul_emod_right (n : Int) k
  · intro h
    refine ⟨intDiv M a (n : Int), ?_⟩
    have hspec := intDiv_mod_spec M a hne
    omega

public theorem intLe_tight_of_lt (a b : Int) : intLt a b ↔ intLe (a + 1) b := by
  unfold intLt intLe
  omega

public theorem intLt_iff_not_ge (a b : Int) : intLt a b ↔ ¬ intGe a b := by
  unfold intLt intGe
  omega

public theorem intPow2_nonneg (n : Int) : 0 ≤ intPow2 n := by
  unfold intPow2
  split
  · exact Int.natCast_nonneg _
  · omega

public theorem intPow2_pos {n : Int} (hn : 0 ≤ n) : 0 < intPow2 n := by
  unfold intPow2
  simp only [hn, ite_true]
  exact Int.natCast_pos.mpr (Nat.two_pow_pos _)

public theorem intPow2_add {m n : Int} (hm : 0 ≤ m) (hn : 0 ≤ n) :
    intPow2 (m + n) = intPow2 m * intPow2 n := by
  have hmn : 0 ≤ m + n := by omega
  unfold intPow2
  simp only [hmn, hm, hn, ite_true]
  have htoNat : (m + n).toNat = m.toNat + n.toNat := by omega
  rw [htoNat, Nat.pow_add, Int.natCast_mul]

public theorem intIsPow2_pow2 (k : Nat) : intIsPow2 (intPow2 (k : Int)) := by
  refine ⟨k, ?_⟩
  unfold intPow2
  simp

end Ints

/-! ## 3. Reals & `Reals_Ints` Theory (Abstract `[RealField R]`) -/

namespace Reals

open Lean.Grind

@[expose] public def realNeg {R : Type} [RealField R] (x : R) : R := -x

@[expose] public def realAdd {R : Type} [RealField R] (x y : R) : R := x + y

@[expose] public def realSub {R : Type} [RealField R] (x y : R) : R := x - y

@[expose] public def realMul {R : Type} [RealField R] (x y : R) : R := x * y

/-- SMT-LIB 2.6 real division `(/ x y)`: field quotient for `y ≠ 0`,
uninterpreted `M.divR x` for `y = 0`. -/
@[expose] public noncomputable def realDiv {sig : Sig} (M : Model sig) (x y : M.R) : M.R :=
  M.realDiv x y

/-- cvc5 `/_total`: totalized field division (`x / 0 = 0`). Computable/polymorphic. -/
@[expose] public def realDivTotal {R : Type} [RealField R] (x y : R) : R := x / y

/-- Real absolute value using `Classical.propDecidable` (abstract `RealField` need not
have decidable order). -/
@[expose] public noncomputable def realAbs {R : Type} [RealField R] (x : R) : R :=
  @ite R (0 ≤ x) (Classical.propDecidable _) x (-x)

@[expose] public def realLe {R : Type} [RealField R] (x y : R) : Prop := x ≤ y

@[expose] public def realLt {R : Type} [RealField R] (x y : R) : Prop := x < y

@[expose] public def realGe {R : Type} [RealField R] (x y : R) : Prop := y ≤ x

@[expose] public def realGt {R : Type} [RealField R] (x y : R) : Prop := y < x

/-- SMT-LIB 2.6 `to_real : Int → Real`. -/
@[expose] public def toReal {R : Type} [RealField R] (n : Int) : R :=
  RealField.ofInt n

/-- SMT-LIB 2.6 `to_int : Real → Int` (floor). -/
@[expose] public def toInt {R : Type} [RealField R] (x : R) : Int :=
  RealField.floor x

/-- SMT-LIB 2.6 `is_int : Real → Bool`. -/
@[expose] public def isInt {R : Type} [RealField R] (x : R) : Prop :=
  RealField.isInt x

/-- Variadic real sum (`[] => 0`). -/
@[expose] public def realAddN {R : Type} [RealField R] : List R → R
  | []      => 0
  | x :: xs => x + realAddN xs

/-- Variadic real product (`[] => 1`). -/
@[expose] public def realMulN {R : Type} [RealField R] : List R → R
  | []      => 1
  | x :: xs => x * realMulN xs

/-- Variadic left-associative real subtraction. -/
@[expose] public def realSubN {R : Type} [RealField R] (x : R) (ys : List R) : R :=
  ys.foldl (· - ·) x

/-! ### Reals & `Reals_Ints` SMT-LIB 2.6 Axiom Lemmas -/

section Generic

variable {R : Type} [RealField R]

public theorem realAdd_comm (x y : R) : realAdd x y = realAdd y x :=
  Semiring.add_comm x y

public theorem realAdd_assoc (x y z : R) :
    realAdd (realAdd x y) z = realAdd x (realAdd y z) :=
  Semiring.add_assoc x y z

public theorem realAdd_zero (x : R) : realAdd x 0 = x :=
  Semiring.add_zero x

public theorem realNeg_add_cancel (x : R) : realAdd (realNeg x) x = 0 :=
  Ring.neg_add_cancel x

public theorem realMul_comm (x y : R) : realMul x y = realMul y x :=
  CommSemiring.mul_comm x y

public theorem realMul_assoc (x y z : R) :
    realMul (realMul x y) z = realMul x (realMul y z) :=
  Semiring.mul_assoc x y z

public theorem realMul_one (x : R) : realMul x 1 = x :=
  Semiring.mul_one x

public theorem realLeft_distrib (x y z : R) :
    realMul x (realAdd y z) = realAdd (realMul x y) (realMul x z) :=
  Semiring.left_distrib x y z

public theorem realDivTotal_zero (x : R) : realDivTotal x 0 = 0 :=
  Field.div_zero

public theorem realDivTotal_mul_cancel (x : R) {y : R} (hy : y ≠ 0) :
    realDivTotal x y * y = x :=
  Field.div_mul_cancel hy

public theorem realLe_refl (x : R) : realLe x x :=
  Std.le_refl x

public theorem realLe_trans {x y z : R} (h₁ : realLe x y) (h₂ : realLe y z) : realLe x z :=
  Std.le_trans h₁ h₂

public theorem realLe_antisymm {x y : R} (h₁ : realLe x y) (h₂ : realLe y x) : x = y :=
  Std.le_antisymm h₁ h₂

public theorem realLe_total (x y : R) : realLe x y ∨ realLe y x :=
  Std.le_total

public theorem realLt_iff_not_ge (x y : R) : realLt x y ↔ ¬ realGe x y := by
  constructor
  · intro h hge
    exact Preorder.not_ge_of_lt h hge
  · intro h
    exact LinearOrder.lt_of_not_le h

public theorem realTrichotomy (x y : R) : realLt x y ∨ x = y ∨ realLt y x :=
  LinearOrder.trichotomy x y

public theorem realAbs_of_nonneg {x : R} (hx : 0 ≤ x) : realAbs x = x := by
  unfold realAbs
  simp [hx]

public theorem realAbs_of_nonpos {x : R} (hx : x ≤ 0) : realAbs x = -x := by
  unfold realAbs
  cases Classical.em (0 ≤ x) with
  | inl h0 =>
    have hEq : x = 0 := Std.le_antisymm hx h0
    subst hEq
    simp [AddCommGroup.neg_zero]
  | inr h0 =>
    simp [h0]

public theorem realAbs_nonneg (x : R) : 0 ≤ realAbs x := by
  cases Std.le_total (a := (0 : R)) (b := x) with
  | inl hx => rw [realAbs_of_nonneg hx]; exact hx
  | inr hx => rw [realAbs_of_nonpos hx]; exact OrderedAdd.neg_nonneg_iff.mpr hx

public theorem realAbs_neg (x : R) : realAbs (-x) = realAbs x := by
  cases Std.le_total (a := (0 : R)) (b := x) with
  | inl hx =>
    have hnx : -x ≤ 0 := by
      have h := OrderedAdd.add_le_left hx (-x)
      rwa [AddCommMonoid.zero_add, AddCommGroup.add_neg_cancel] at h
    rw [realAbs_of_nonneg hx, realAbs_of_nonpos hnx, AddCommGroup.neg_neg]
  | inr hx =>
    rw [realAbs_of_nonpos hx, realAbs_of_nonneg (OrderedAdd.neg_nonneg_iff.mpr hx)]

/-- SMT-LIB 2.6 `Reals_Ints` floor specification:
`to_real (to_int x) ≤ x < to_real (to_int x + 1)`. -/
public theorem toInt_spec (x : R) :
    realLe (toReal (toInt x)) x ∧ realLt x (toReal (toInt x + 1)) :=
  ⟨RealField.floor_le_self x, RealField.lt_floor_add_one_self x⟩

public theorem toInt_toReal (n : Int) : toInt (toReal (R := R) n) = n :=
  RealField.floor_ofInt n

public theorem toReal_inj {m n : Int} : toReal (R := R) m = toReal n ↔ m = n :=
  RealField.ofInt_inj

public theorem toReal_le_iff {m n : Int} : realLe (toReal (R := R) m) (toReal n) ↔ m ≤ n :=
  RealField.ofInt_le_iff

public theorem toReal_lt_iff {m n : Int} : realLt (toReal (R := R) m) (toReal n) ↔ m < n :=
  RealField.ofInt_lt_iff

public theorem isInt_iff_exists (x : R) : isInt x ↔ ∃ n : Int, toReal n = x :=
  RealField.isInt_iff_exists x

public theorem isInt_iff_toReal_toInt (x : R) : isInt x ↔ toReal (toInt x) = x :=
  Iff.rfl

public theorem isInt_toReal (n : Int) : isInt (toReal (R := R) n) :=
  RealField.isInt_ofInt n

end Generic

public theorem realDiv_zero {sig : Sig} (M : Model sig) (x : M.R) :
    letI : RealField M.R := M.realField
    realDiv M x 0 = M.divR x :=
  M.realDiv_zero x

public theorem realDiv_of_ne_zero {sig : Sig} (M : Model sig) (x : M.R) {y : M.R}
    (hy : letI : RealField M.R := M.realField; y ≠ 0) :
    letI : RealField M.R := M.realField
    realDiv M x y = realDivTotal x y :=
  M.realDiv_of_ne_zero x hy

public theorem realDiv_mul_cancel {sig : Sig} (M : Model sig) (x : M.R) {y : M.R}
    (hy : letI : RealField M.R := M.realField; y ≠ 0) :
    letI : RealField M.R := M.realField
    realDiv M x y * y = x :=
  M.realDiv_mul_cancel x hy

public theorem isInt_rat_iff (q : Rat) : isInt (R := Rat) q ↔ q.den = 1 :=
  RealField.rat_isInt_iff_den_eq_one q

end Reals

/-! ## 4. Fixed-Size BitVectors Theory (`Bv`, SMT-LIB 2.6 + 2.7 + `ArithBvConv`) -/

namespace Bv

/-! ### Bitwise operators -/

@[expose] public def bvnot {w : Nat} (x : BitVec w) : BitVec w := ~~~x

@[expose] public def bvand {w : Nat} (x y : BitVec w) : BitVec w := x &&& y

@[expose] public def bvor {w : Nat} (x y : BitVec w) : BitVec w := x ||| y

@[expose] public def bvxor {w : Nat} (x y : BitVec w) : BitVec w := x ^^^ y

@[expose] public def bvnand {w : Nat} (x y : BitVec w) : BitVec w := ~~~(x &&& y)

@[expose] public def bvnor {w : Nat} (x y : BitVec w) : BitVec w := ~~~(x ||| y)

@[expose] public def bvxnor {w : Nat} (x y : BitVec w) : BitVec w := ~~~(x ^^^ y)

@[expose] public def bvcomp {w : Nat} (x y : BitVec w) : BitVec 1 := BitVec.ofBool (x == y)

/-! ### Arithmetic operators (SMT-LIB 2.6 total division & remainder) -/

@[expose] public def bvneg {w : Nat} (x : BitVec w) : BitVec w := -x

@[expose] public def bvadd {w : Nat} (x y : BitVec w) : BitVec w := x + y

@[expose] public def bvsub {w : Nat} (x y : BitVec w) : BitVec w := x - y

@[expose] public def bvmul {w : Nat} (x y : BitVec w) : BitVec w := x * y

/-- SMT-LIB 2.6 total unsigned division (`bvudiv x 0 = BitVec.allOnes w`). -/
@[expose] public def bvudiv {w : Nat} (x y : BitVec w) : BitVec w := BitVec.smtUDiv x y

/-- SMT-LIB 2.6 total unsigned remainder (`bvurem x 0 = x`). -/
@[expose] public def bvurem {w : Nat} (x y : BitVec w) : BitVec w := BitVec.umod x y

/-- SMT-LIB 2.6 total signed division (`bvsdiv`). -/
@[expose] public def bvsdiv {w : Nat} (x y : BitVec w) : BitVec w := BitVec.smtSDiv x y

/-- SMT-LIB 2.6 total signed remainder (`bvsrem`, `bvsrem x 0 = x`). -/
@[expose] public def bvsrem {w : Nat} (x y : BitVec w) : BitVec w := BitVec.srem x y

/-- SMT-LIB 2.6 total signed modulo (`bvsmod`, `bvsmod x 0 = x`). -/
@[expose] public def bvsmod {w : Nat} (x y : BitVec w) : BitVec w := BitVec.smod x y

/-! ### Shifts -/

@[expose] public def bvshl {w : Nat} (x y : BitVec w) : BitVec w := x <<< y.toNat

@[expose] public def bvlshr {w : Nat} (x y : BitVec w) : BitVec w := x >>> y.toNat

@[expose] public def bvashr {w : Nat} (x y : BitVec w) : BitVec w := x.sshiftRight y.toNat

/-! ### Structural / Indexed operators -/

@[expose] public def bvconcat {m n : Nat} (x : BitVec m) (y : BitVec n) : BitVec (m + n) :=
  x ++ y

@[expose] public def bvextract (hi lo : Nat) {w : Nat} (x : BitVec w) : BitVec (hi - lo + 1) :=
  BitVec.extractLsb hi lo x

@[expose] public def bvzeroExtend (k : Nat) {w : Nat} (x : BitVec w) : BitVec (w + k) :=
  BitVec.zeroExtend (w + k) x

@[expose] public def bvsignExtend (k : Nat) {w : Nat} (x : BitVec w) : BitVec (w + k) :=
  BitVec.signExtend (w + k) x

@[expose] public def bvrepeat (k : Nat) {w : Nat} (x : BitVec w) : BitVec (w * k) :=
  BitVec.replicate k x

@[expose] public def bvrotateLeft (k : Nat) {w : Nat} (x : BitVec w) : BitVec w :=
  BitVec.rotateLeft x k

@[expose] public def bvrotateRight (k : Nat) {w : Nat} (x : BitVec w) : BitVec w :=
  BitVec.rotateRight x k

/-! ### Comparisons (returning `Prop` = `Value .bool`) -/

@[expose] public def bvult {w : Nat} (x y : BitVec w) : Prop := x.ult y = true

@[expose] public def bvule {w : Nat} (x y : BitVec w) : Prop := x.ule y = true

@[expose] public def bvugt {w : Nat} (x y : BitVec w) : Prop := y.ult x = true

@[expose] public def bvuge {w : Nat} (x y : BitVec w) : Prop := y.ule x = true

@[expose] public def bvslt {w : Nat} (x y : BitVec w) : Prop := x.slt y = true

@[expose] public def bvsle {w : Nat} (x y : BitVec w) : Prop := x.sle y = true

@[expose] public def bvsgt {w : Nat} (x y : BitVec w) : Prop := y.slt x = true

@[expose] public def bvsge {w : Nat} (x y : BitVec w) : Prop := y.sle x = true

/-! ### SMT-LIB 2.7 / cvc5 Overflow Predicates (returning `Prop`) -/

@[expose] public def bvnego {w : Nat} (x : BitVec w) : Prop := x.negOverflow = true

@[expose] public def bvuaddo {w : Nat} (x y : BitVec w) : Prop := x.uaddOverflow y = true

@[expose] public def bvsaddo {w : Nat} (x y : BitVec w) : Prop := x.saddOverflow y = true

@[expose] public def bvusubo {w : Nat} (x y : BitVec w) : Prop := x.usubOverflow y = true

@[expose] public def bvssubo {w : Nat} (x y : BitVec w) : Prop := x.ssubOverflow y = true

@[expose] public def bvumulo {w : Nat} (x y : BitVec w) : Prop := x.umulOverflow y = true

@[expose] public def bvsmulo {w : Nat} (x y : BitVec w) : Prop := x.smulOverflow y = true

@[expose] public def bvsdivo {w : Nat} (x y : BitVec w) : Prop := x.sdivOverflow y = true

/-! ### `ArithBvConv` & cvc5 `@bvsize` -/

@[expose] public def intToBv (w : Nat) (n : Int) : BitVec w := BitVec.ofInt w n

@[expose] public def ubvToInt {w : Nat} (x : BitVec w) : Int := (x.toNat : Int)

@[expose] public def sbvToInt {w : Nat} (x : BitVec w) : Int := x.toInt

@[expose] public def bvsize {w : Nat} (_ : BitVec w) : Int := (w : Int)

/-! ### Variadic bit-vector operators -/

@[expose] public def bvandN {w : Nat} : List (BitVec w) → BitVec w
  | []      => BitVec.allOnes w
  | x :: xs => x &&& bvandN xs

@[expose] public def bvorN {w : Nat} : List (BitVec w) → BitVec w
  | []      => BitVec.zero w
  | x :: xs => x ||| bvorN xs

@[expose] public def bvxorN {w : Nat} : List (BitVec w) → BitVec w
  | []      => BitVec.zero w
  | x :: xs => x ^^^ bvxorN xs

@[expose] public def bvaddN {w : Nat} : List (BitVec w) → BitVec w
  | []      => BitVec.zero w
  | x :: xs => x + bvaddN xs

@[expose] public def bvmulN {w : Nat} : List (BitVec w) → BitVec w
  | []      => BitVec.ofNat w 1
  | x :: xs => x * bvmulN xs

/-! ### BitVec SMT-LIB 2.6 Axiom Lemmas -/

/-- SMT-LIB 2.6 `bvudiv` by zero returns `allOnes w` (NOT Lean's `0`). -/
public theorem bvudiv_zero {w : Nat} (x : BitVec w) :
    bvudiv x (0#w) = BitVec.allOnes w :=
  BitVec.smtUDiv_zero

/-- SMT-LIB 2.6 `bvurem` by zero returns `x`. -/
public theorem bvurem_zero {w : Nat} (x : BitVec w) :
    bvurem x (0#w) = x :=
  BitVec.umod_zero

/-- Away from zero, SMT-LIB `bvudiv` coincides with Lean `BitVec.udiv`. -/
public theorem bvudiv_of_ne_zero {w : Nat} (x : BitVec w) {y : BitVec w} (hy : y ≠ 0#w) :
    bvudiv x y = x / y := by
  unfold bvudiv BitVec.smtUDiv
  simp [hy]

/-- Unsigned division-remainder identity: `bvudiv x y * y + bvurem x y = x` for `y ≠ 0`. -/
public theorem bvudiv_mul_add_bvurem {w : Nat} (x : BitVec w) {y : BitVec w} (hy : y ≠ 0#w) :
    bvudiv x y * y + bvurem x y = x := by
  rw [bvudiv_of_ne_zero x hy]
  change (x / y) * y + (x % y) = x
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_udiv, BitVec.toNat_umod]
  have hdiv := Nat.div_add_mod x.toNat y.toNat
  have hmul : (x.toNat / y.toNat) * y.toNat + x.toNat % y.toNat = x.toNat := by
    rw [Nat.mul_comm]; exact hdiv
  have hlt : (x.toNat / y.toNat) * y.toNat < 2 ^ w := by
    have : (x.toNat / y.toNat) * y.toNat ≤ x.toNat := by omega
    exact Nat.lt_of_le_of_lt this x.isLt
  rw [Nat.mod_eq_of_lt hlt, hmul, Nat.mod_eq_of_lt x.isLt]

/-- Unsigned remainder is strictly less than a nonzero divisor. -/
public theorem bvurem_lt {w : Nat} (x : BitVec w) {y : BitVec w} (hy : y ≠ 0#w) :
    bvult (bvurem x y) y := by
  change (x % y).ult y = true
  unfold BitVec.ult
  simp only [decide_eq_true_eq, BitVec.toNat_umod]
  have hypos : 0 < y.toNat := by
    have hne : y.toNat ≠ 0 := by
      intro h0
      exact hy (BitVec.eq_of_toNat_eq (by simpa using h0))
    omega
  exact Nat.mod_lt x.toNat hypos

public theorem bvudiv_one {w : Nat} (x : BitVec w) : bvudiv x (1#w) = x := by
  by_cases hw : w = 0
  · subst hw; exact Subsingleton.elim _ _
  · have h1 : (1#w) ≠ 0#w := by
      intro h
      have ht := congrArg BitVec.toNat h
      have hpow : 1 < 2 ^ w := Nat.one_lt_two_pow hw
      simp [Nat.mod_eq_of_lt hpow] at ht
    rw [bvudiv_of_ne_zero x h1]
    apply BitVec.eq_of_toNat_eq
    simp

public theorem bvurem_one {w : Nat} (x : BitVec w) : bvurem x (1#w) = 0#w := by
  by_cases hw : w = 0
  · subst hw; exact Subsingleton.elim _ _
  · change x % (1#w) = 0#w
    apply BitVec.eq_of_toNat_eq
    simp

/-- SMT-LIB 2.6 `bvsdiv` by zero: `1` if `x <ₛ 0`, else `allOnes w`. -/
public theorem bvsdiv_zero {w : Nat} (x : BitVec w) :
    bvsdiv x (0#w) = if x.slt 0#w = true then 1#w else BitVec.allOnes w :=
  BitVec.smtSDiv_zero

/-- SMT-LIB 2.6 `bvsrem` by zero returns `x`. -/
public theorem bvsrem_zero {w : Nat} (x : BitVec w) : bvsrem x (0#w) = x :=
  BitVec.srem_zero

/-- SMT-LIB 2.6 `bvsmod` by zero returns `x`. -/
public theorem bvsmod_zero {w : Nat} (x : BitVec w) : bvsmod x (0#w) = x :=
  BitVec.smod_zero

/-- SMT-LIB 2.6 `bvxnor` agrees with its official definition `(x & y) | (~x & ~y)`. -/
public theorem bvxnor_eq_smt_def {w : Nat} (x y : BitVec w) :
    bvxnor x y = bvor (bvand x y) (bvand (bvnot x) (bvnot y)) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [bvxnor, bvor, bvand, bvnot, hi]
  cases x[i] <;> cases y[i] <;> rfl

public theorem bvcomp_eq_one_iff {w : Nat} (x y : BitVec w) :
    bvcomp x y = 1#1 ↔ x = y := by
  unfold bvcomp
  cases h : (x == y) with
  | true =>
    have hxy : x = y := eq_of_beq h
    simp [hxy]
  | false =>
    have hxy : x ≠ y := fun heq => by simp [heq] at h
    simp [hxy]

public theorem bvcomp_eq_zero_iff {w : Nat} (x y : BitVec w) :
    bvcomp x y = 0#1 ↔ x ≠ y := by
  unfold bvcomp
  cases h : (x == y) with
  | true =>
    have hxy : x = y := eq_of_beq h
    simp [hxy]
  | false =>
    have hxy : x ≠ y := fun heq => by simp [heq] at h
    simp [hxy]

public theorem bvnot_not {w : Nat} (x : BitVec w) : bvnot (bvnot x) = x :=
  BitVec.not_not

public theorem bvxor_self {w : Nat} (x : BitVec w) : bvxor x x = 0#w :=
  BitVec.xor_self

public theorem bvxor_allOnes {w : Nat} (x : BitVec w) :
    bvxor x (BitVec.allOnes w) = bvnot x :=
  BitVec.xor_allOnes

public theorem bvand_allOnes {w : Nat} (x : BitVec w) :
    bvand x (BitVec.allOnes w) = x :=
  BitVec.and_allOnes

public theorem bvor_zero {w : Nat} (x : BitVec w) :
    bvor x (0#w) = x :=
  BitVec.or_zero

public theorem bvsub_eq_add_neg {w : Nat} (x y : BitVec w) :
    bvsub x y = bvadd x (bvneg y) :=
  BitVec.sub_eq_add_neg x y

public theorem bvadd_comm {w : Nat} (x y : BitVec w) : bvadd x y = bvadd y x :=
  BitVec.add_comm x y

public theorem bvadd_assoc {w : Nat} (x y z : BitVec w) :
    bvadd (bvadd x y) z = bvadd x (bvadd y z) :=
  BitVec.add_assoc x y z

public theorem bvmul_comm {w : Nat} (x y : BitVec w) : bvmul x y = bvmul y x :=
  BitVec.mul_comm x y

public theorem bvmul_assoc {w : Nat} (x y z : BitVec w) :
    bvmul (bvmul x y) z = bvmul x (bvmul y z) :=
  BitVec.mul_assoc x y z

public theorem bvand_comm {w : Nat} (x y : BitVec w) : bvand x y = bvand y x :=
  BitVec.and_comm x y

public theorem bvor_comm {w : Nat} (x y : BitVec w) : bvor x y = bvor y x :=
  BitVec.or_comm x y

public theorem bvxor_comm {w : Nat} (x y : BitVec w) : bvxor x y = bvxor y x :=
  BitVec.xor_comm x y

public theorem bvshl_zero {w : Nat} (x : BitVec w) : bvshl x (0#w) = x := by
  simp [bvshl]

public theorem bvlshr_zero {w : Nat} (x : BitVec w) : bvlshr x (0#w) = x := by
  simp [bvlshr]

public theorem bvashr_zero {w : Nat} (x : BitVec w) : bvashr x (0#w) = x := by
  simp [bvashr]

public theorem bvrotateLeft_zero {w : Nat} (x : BitVec w) : bvrotateLeft 0 x = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [bvrotateLeft, BitVec.rotateLeft, BitVec.rotateLeftAux, hi]

public theorem bvrotateRight_zero {w : Nat} (x : BitVec w) : bvrotateRight 0 x = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [bvrotateRight, BitVec.rotateRight, BitVec.rotateRightAux, hi]

public theorem bvextract_whole {w : Nat} (hw : 0 < w) (x : BitVec w) :
    (bvextract (w - 1) 0 x).cast (by omega) = x := by
  apply BitVec.eq_of_toNat_eq
  simp [bvextract, BitVec.extractLsb, BitVec.extractLsb']

public theorem bvzeroExtend_zero {w : Nat} (x : BitVec w) :
    bvzeroExtend 0 x = x := by
  simp [bvzeroExtend]

public theorem bvsignExtend_zero {w : Nat} (x : BitVec w) :
    bvsignExtend 0 x = x := by
  simp [bvsignExtend]

public theorem bvult_iff {w : Nat} (x y : BitVec w) : bvult x y ↔ x.toNat < y.toNat := by
  simp [bvult, BitVec.ult]

public theorem bvule_iff {w : Nat} (x y : BitVec w) : bvule x y ↔ x.toNat ≤ y.toNat := by
  simp [bvule, BitVec.ule]

public theorem bvugt_iff {w : Nat} (x y : BitVec w) : bvugt x y ↔ y.toNat < x.toNat := by
  simp [bvugt, BitVec.ult]

public theorem bvuge_iff {w : Nat} (x y : BitVec w) : bvuge x y ↔ y.toNat ≤ x.toNat := by
  simp [bvuge, BitVec.ule]

public theorem bvslt_iff {w : Nat} (x y : BitVec w) : bvslt x y ↔ x.toInt < y.toInt := by
  simp [bvslt, BitVec.slt]

public theorem bvsle_iff {w : Nat} (x y : BitVec w) : bvsle x y ↔ x.toInt ≤ y.toInt := by
  simp [bvsle, BitVec.sle]

public theorem bvsgt_iff {w : Nat} (x y : BitVec w) : bvsgt x y ↔ y.toInt < x.toInt := by
  simp [bvsgt, BitVec.slt]

public theorem bvsge_iff {w : Nat} (x y : BitVec w) : bvsge x y ↔ y.toInt ≤ x.toInt := by
  simp [bvsge, BitVec.sle]

public theorem bvult_zero_false {w : Nat} (x : BitVec w) : ¬ bvult x (0#w) := by
  rw [bvult_iff]
  simp

public theorem bvult_iff_not_bvuge {w : Nat} (x y : BitVec w) : bvult x y ↔ ¬ bvuge x y := by
  rw [bvult_iff, bvuge_iff]
  omega

public theorem bvslt_iff_not_bvsge {w : Nat} (x y : BitVec w) : bvslt x y ↔ ¬ bvsge x y := by
  rw [bvslt_iff, bvsge_iff]
  omega

public theorem intToBv_ubvToInt {w : Nat} (x : BitVec w) : intToBv w (ubvToInt x) = x := by
  apply BitVec.eq_of_toNat_eq
  simp only [intToBv, ubvToInt, BitVec.toNat_ofInt]
  rw [← Int.natCast_emod, Int.toNat_natCast, Nat.mod_eq_of_lt x.isLt]

public theorem intToBv_sbvToInt {w : Nat} (x : BitVec w) : intToBv w (sbvToInt x) = x :=
  BitVec.ofInt_toInt

public theorem ubvToInt_nonneg {w : Nat} (x : BitVec w) : 0 ≤ ubvToInt x :=
  Int.natCast_nonneg _

public theorem ubvToInt_lt {w : Nat} (x : BitVec w) : ubvToInt x < ((2 ^ w : Nat) : Int) :=
  Int.ofNat_lt.mpr x.isLt

end Bv

/-! ## 5. Extensional Arrays Theory (`ArraysEx`: `select`, `store`, `const`, `deqDiff`) -/

namespace Arrays

/-- SMT-LIB 2.6 `select`: array lookup. Computable and choice-free. -/
@[expose] public def select {α β : Type} (a : α → β) (i : α) : β :=
  a i

/-- SMT-LIB 2.6 `store`: functional array update over any index type `α` using
`Classical.propDecidable` (Ruling 5 — no `EqSort` restriction). -/
@[expose] public noncomputable def store {α β : Type} (a : α → β) (i : α) (v : β) : α → β :=
  fun j => @ite β (j = i) (Classical.propDecidable _) v (a j)

/-- SMT-LIB / cvc5 constant array `((as const (Array σ τ)) v)`. Computable, choice-free. -/
@[expose] public def constArray {α β : Type} (v : β) : α → β :=
  fun _ => v

/-- cvc5 `@array_deq_diff` Skolem witness: selects an index where `a` and `b` differ
whenever `a ≠ b` (Ruling 3, interpreted choice operator). -/
@[expose] public noncomputable def deqDiff {α β : Type} (hα : Nonempty α) (a b : α → β) : α :=
  @Classical.epsilon α hα (fun i => a i ≠ b i)

/-! ### `ArraysEx` SMT-LIB 2.6 Axiom Lemmas -/

/-- SMT-LIB 2.6 read-over-write same index (ROW1): `select (store a i v) i = v`. -/
public theorem select_store {α β : Type} (a : α → β) (i : α) (v : β) :
    select (store a i v) i = v := by
  unfold select store
  simp

/-- SMT-LIB 2.6 read-over-write distinct index (ROW2):
`i ≠ j → select (store a i v) j = select a j`. -/
public theorem select_store_ne {α β : Type} (a : α → β) {i j : α} (hij : i ≠ j) (v : β) :
    select (store a i v) j = select a j := by
  unfold select store
  have hji : j ≠ i := hij.symm
  simp [hji]

/-- Symmetric orientation of ROW2: `j ≠ i → select (store a i v) j = select a j`. -/
public theorem select_store_ne' {α β : Type} (a : α → β) {i j : α} (hji : j ≠ i) (v : β) :
    select (store a i v) j = select a j :=
  select_store_ne a hji.symm v

public theorem select_store_ite {α β : Type} (a : α → β) (i j : α) (v : β) :
    select (store a i v) j = Core.smtIte (j = i) v (select a j) :=
  rfl

public theorem select_const {α β : Type} (v : β) (i : α) :
    select (constArray v) i = v :=
  rfl

/-- SMT-LIB 2.6 `ArraysEx` extensionality axiom. -/
public theorem array_ext {α β : Type} {a b : α → β}
    (h : ∀ i, select a i = select b i) : a = b :=
  funext h

public theorem array_ext_iff {α β : Type} {a b : α → β} :
    a = b ↔ ∀ i, select a i = select b i :=
  ⟨fun h _ => h ▸ rfl, array_ext⟩

/-- Redundant store elimination: `store a i (select a i) = a`. -/
public theorem store_same {α β : Type} (a : α → β) (i : α) :
    store a i (select a i) = a := by
  apply array_ext
  intro j
  cases Classical.em (i = j) with
  | inl hij => subst hij; exact select_store a i (select a i)
  | inr hij => exact select_store_ne a hij (select a i)

/-- Store overwrite absorption: `store (store a i v₁) i v₂ = store a i v₂`. -/
public theorem store_overwrite {α β : Type} (a : α → β) (i : α) (v₁ v₂ : β) :
    store (store a i v₁) i v₂ = store a i v₂ := by
  apply array_ext
  intro j
  cases Classical.em (i = j) with
  | inl hij =>
    subst hij
    rw [select_store, select_store]
  | inr hij =>
    rw [select_store_ne _ hij, select_store_ne _ hij, select_store_ne _ hij]

/-- Store commutativity at distinct indices. -/
public theorem store_comm {α β : Type} (a : α → β) {i j : α} (hij : i ≠ j) (v w : β) :
    store (store a i v) j w = store (store a j w) i v := by
  apply array_ext
  intro k
  cases Classical.em (j = k) with
  | inl hjk =>
    subst hjk
    rw [select_store, select_store_ne _ hij, select_store]
  | inr hjk =>
    rw [select_store_ne _ hjk]
    cases Classical.em (i = k) with
    | inl hik =>
      subst hik
      rw [select_store, select_store]
    | inr hik =>
      rw [select_store_ne _ hik, select_store_ne _ hik, select_store_ne _ hjk]

/-- Soundness of `@array_deq_diff` (`arrays_ext`): unequal arrays differ at `deqDiff`. -/
public theorem deqDiff_spec {α β : Type} (hα : Nonempty α) {a b : α → β} (hab : a ≠ b) :
    select a (deqDiff hα a b) ≠ select b (deqDiff hα a b) := by
  have hex : ∃ i : α, a i ≠ b i := by
    apply Classical.byContradiction
    intro hne
    apply hab
    apply funext
    intro i
    apply Classical.byContradiction
    intro hi
    exact hne ⟨i, hi⟩
  exact @Classical.epsilon_spec α (fun i => a i ≠ b i) hex

/-- Contrapositive form of `arrays_ext`: agreeing at `deqDiff` implies array equality. -/
public theorem eq_of_select_deqDiff {α β : Type} (hα : Nonempty α) {a b : α → β}
    (h : select a (deqDiff hα a b) = select b (deqDiff hα a b)) : a = b := by
  apply Classical.byContradiction
  intro hab
  exact deqDiff_spec hα hab h

end Arrays

/-! ## 6. Uninterpreted Functions (`UF`: Application & Congruence) -/

namespace Uf

/-- Apply an arbitrary-arity curried `FunVal` to a matching `ArgsVal` tuple. Computable. -/
@[expose] public def apply {R : Type} {U D : Nat → Type}
    {dom : List SmtSort} {cod : SmtSort}
    (f : FunVal R U D dom cod) (args : ArgsVal R U D dom) : Value R U D cod :=
  FunVal.apply f args

/-- Apply declared function symbol `i` in model `M` to argument tuple `args`. Computable. -/
@[expose] public def symApply {sig : Sig} (M : Model sig)
    (i : Fin sig.funs.length) (args : M.Args (sig.funs.get i).args) :
    M.Val (sig.funs.get i).ret :=
  M.symApply i args

@[expose] public def apply1 {α β : Type} (f : α → β) (x : α) : β := f x

@[expose] public def apply2 {α β γ : Type} (f : α → β → γ) (x : α) (y : β) : γ := f x y

@[expose] public def apply3 {α β γ δ : Type} (f : α → β → γ → δ)
    (x : α) (y : β) (z : γ) : δ := f x y z

public theorem apply_nil {R : Type} {U D : Nat → Type} {cod : SmtSort}
    (v : Value R U D cod) : apply (dom := []) v .nil = v :=
  rfl

public theorem apply_cons {R : Type} {U D : Nat → Type}
    {σ : SmtSort} {σs : List SmtSort} {cod : SmtSort}
    (f : FunVal R U D (σ :: σs) cod) (x : Value R U D σ) (xs : ArgsVal R U D σs) :
    apply f (.cons x xs) = apply (f x) xs :=
  rfl

/-- General congruence for arbitrary-arity uninterpreted functions. -/
public theorem cong {R : Type} {U D : Nat → Type}
    {dom : List SmtSort} {cod : SmtSort}
    {f g : FunVal R U D dom cod} {a b : ArgsVal R U D dom}
    (hf : f = g) (ha : a = b) : apply f a = apply g b :=
  FunVal.apply_congr hf ha

/-- Congruence for declared function symbols in a model `M`. -/
public theorem sym_cong {sig : Sig} (M : Model sig) (i : Fin sig.funs.length)
    {a b : M.Args (sig.funs.get i).args} (hab : a = b) :
    symApply M i a = symApply M i b :=
  FunVal.apply_congr rfl hab

public theorem cong1 {α β : Type} (f : α → β) {x y : α} (h : x = y) :
    apply1 f x = apply1 f y :=
  congrArg f h

public theorem cong2 {α β γ : Type} (f : α → β → γ) {x₁ x₂ : α} {y₁ y₂ : β}
    (hx : x₁ = x₂) (hy : y₁ = y₂) : apply2 f x₁ y₁ = apply2 f x₂ y₂ := by
  subst hx; subst hy; rfl

public theorem cong3 {α β γ δ : Type} (f : α → β → γ → δ)
    {x₁ x₂ : α} {y₁ y₂ : β} {z₁ z₂ : γ}
    (hx : x₁ = x₂) (hy : y₁ = y₂) (hz : z₁ = z₂) :
    apply3 f x₁ y₁ z₁ = apply3 f x₂ y₂ z₂ := by
  subst hx; subst hy; subst hz; rfl

/-- Extensionality for curried `FunVal`s. -/
public theorem ext {R : Type} {U D : Nat → Type}
    {dom : List SmtSort} {cod : SmtSort} {f g : FunVal R U D dom cod}
    (h : ∀ args : ArgsVal R U D dom, apply f args = apply g args) : f = g :=
  FunVal.ext h

end Uf

end LeanQbe.T.Examples.Cpc.SmtLib2.Ops
