module

public import LeanQbe.T.Examples.FiatCrypto.Core.Assoc

/-!
# Positional Representation and Weight Lemmas (`FiatCrypto.Core.Positional`)

Faithful port of Fiat-Crypto `Core.v` `Weight` (`Core.v:640-703`) and `Positional`
(`Core.v:705-1231`) over nonnegative `Nat` weights and expression trees `E`, with
subtraction via nonnegative `balance` (`Positional.sub`), `mulmod`, `squaremod`,
`chained_carries`, `add`, `scmul`, and `encode` (`<= std3`, no Mathlib).
-/

set_option autoImplicit false

@[expose] public section

namespace LeanQbe.T.Examples.FiatCrypto.Core.Positional

open LeanQbe.T.Examples.FiatCrypto.Core
open LeanQbe.T.Examples.FiatCrypto.Core.Assoc (evalC)

/-! ## 1. Weight Properties (`Core.v:640-703`) -/

/-- Standard fiat-crypto positional weight system invariants (`Core.v:1233`). -/
structure WeightProps (wt : Nat → Nat) : Prop where
  weight_0 : wt 0 = 1
  weight_pos : ∀ i, 0 < wt i
  weight_multiples : ∀ i, wt (i + 1) % wt i = 0
  weight_divides : ∀ i, 0 < wt (i + 1) / wt i

theorem WeightProps.weight_nz {wt : Nat → Nat} (hwt : WeightProps wt) (i : Nat) : wt i ≠ 0 :=
  Nat.ne_of_gt (hwt.weight_pos i)

theorem WeightProps.weight_multiples_add {wt : Nat → Nat} (hwt : WeightProps wt) (i j : Nat) :
    wt (i + j) % wt i = 0 := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h1 : wt i ∣ wt (i + j) := Nat.dvd_of_mod_eq_zero ih
    have h2 : wt (i + j) ∣ wt (i + j + 1) := Nat.dvd_of_mod_eq_zero (hwt.weight_multiples (i + j))
    exact Nat.mod_eq_zero_of_dvd (Nat.dvd_trans h1 h2)

theorem WeightProps.weight_multiples_full {wt : Nat → Nat} (hwt : WeightProps wt) {i j : Nat}
    (hij : i ≤ j) : wt j % wt i = 0 := by
  have hj : j = i + (j - i) := by omega
  rw [hj]
  exact hwt.weight_multiples_add i (j - i)

theorem WeightProps.weight_div_mod {wt : Nat → Nat} (hwt : WeightProps wt) {i j : Nat}
    (hij : i ≤ j) : wt j = wt i * (wt j / wt i) :=
  (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero (hwt.weight_multiples_full hij))).symm

theorem WeightProps.weight_divides_full {wt : Nat → Nat} (hwt : WeightProps wt) {i j : Nat}
    (hij : i ≤ j) : 0 < wt j / wt i := by
  have hpos := hwt.weight_pos j
  have hmul := hwt.weight_div_mod hij
  cases h : wt j / wt i with
  | zero => rw [h, Nat.mul_zero] at hmul; omega
  | succ _ => exact Nat.succ_pos _

/-! ## 2. Positional Conversion & Evaluation (`Core.v:712-789`) -/

/-- Pair each limb of `xs` with its positional weight `wt 0, wt 1, ..., wt (n - 1)`. -/
def to_associational (wt : Nat → Nat) (n : Nat) (xs : List E) : List (Nat × E) :=
  ((List.range n).map wt).zip xs

/-- Positional evaluation of an `n`-limb expression list under valuation `ρ`. -/
def eval (ρ : Nat → Nat) (wt : Nat → Nat) (n : Nat) (xs : List E) : Int :=
  Assoc.eval ρ (to_associational wt n xs)

theorem eval_to_associational (ρ : Nat → Nat) (wt : Nat → Nat) (n : Nat) (xs : List E) :
    Assoc.eval ρ (to_associational wt n xs) = eval ρ wt n xs := rfl

@[simp] theorem eval_nil (ρ : Nat → Nat) (wt : Nat → Nat) (n : Nat) :
    eval ρ wt n [] = 0 := by
  simp [eval, to_associational]

@[simp] theorem eval_zero (ρ : Nat → Nat) (wt : Nat → Nat) (xs : List E) :
    eval ρ wt 0 xs = 0 := rfl

/-- Helper: shifted positional evaluation starting at weight index `off`. -/
private def toAssocFrom (wt : Nat → Nat) (off : Nat) : Nat → List E → List (Nat × E)
  | 0, _ => []
  | _, [] => []
  | n + 1, x :: xs => (wt off, x) :: toAssocFrom wt (off + 1) n xs

private theorem zip_map_range_eq (wt : Nat → Nat) :
    ∀ (off n : Nat) (xs : List E),
      ((List.range n).map (fun i => wt (off + i))).zip xs = toAssocFrom wt off n xs
  | _, 0, _ => by simp [toAssocFrom]
  | _, n + 1, [] => by simp [toAssocFrom]
  | off, n + 1, x :: xs => by
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, List.zip_cons_cons]
    simp only [Nat.add_zero, toAssocFrom]
    congr 1
    have hfun : (fun i => wt (off + i)) ∘ Nat.succ = fun i => wt (off + 1 + i) := by
      funext i; simp only [Function.comp_apply]; congr 1; omega
    rw [hfun]
    exact zip_map_range_eq wt (off + 1) n xs

private theorem to_associational_eq_from (wt : Nat → Nat) (n : Nat) (xs : List E) :
    to_associational wt n xs = toAssocFrom wt 0 n xs := by
  have h := zip_map_range_eq wt 0 n xs
  simpa [to_associational] using h

theorem eval_cons (ρ : Nat → Nat) (wt : Nat → Nat) (n : Nat) (x : E) (xs : List E) :
    eval ρ wt (n + 1) (x :: xs) =
      (wt 0 : Int) * x.eval ρ + eval ρ (fun i => wt (i + 1)) n xs := by
  simp only [eval, to_associational_eq_from, toAssocFrom, Assoc.eval_cons]
  congr 1
  have hshift : ∀ (off m : Nat) (ys : List E),
      toAssocFrom wt (off + 1) m ys = toAssocFrom (fun i => wt (i + 1)) off m ys := by
    intro off m
    induction m generalizing off with
    | zero => intro _; rfl
    | succ m ih =>
      intro ys
      cases ys with
      | nil => rfl
      | cons y ys =>
        simp only [toAssocFrom]
        rw [ih (off + 1)]
  rw [hshift 0 n xs]

/-- Positional zero vector of length `n`. -/
def zeros (n : Nat) : List E := List.replicate n (E.const 0)

@[simp] theorem length_zeros (n : Nat) : (zeros n).length = n := List.length_replicate

private theorem eval_toAssocFrom_zeros (ρ : Nat → Nat) (wt : Nat → Nat) :
    ∀ (off n m : Nat), Assoc.eval ρ (toAssocFrom wt off n (zeros m)) = 0
  | _, 0, _ => rfl
  | _, _ + 1, 0 => rfl
  | off, n + 1, m + 1 => by
    simp only [zeros, List.replicate_succ, toAssocFrom, Assoc.eval_cons, E.eval,
      Int.natCast_zero, Int.mul_zero, Int.zero_add]
    exact eval_toAssocFrom_zeros ρ wt (off + 1) n m

theorem eval_zeros (ρ : Nat → Nat) (wt : Nat → Nat) (n : Nat) :
    eval ρ wt n (zeros n) = 0 := by
  rw [eval, to_associational_eq_from]
  exact eval_toAssocFrom_zeros ρ wt 0 n n

/-- Update index `i` of a list by applying `f`. -/
def updateNth {α : Type} : Nat → (α → α) → List α → List α
  | _, _, [] => []
  | 0, f, x :: xs => f x :: xs
  | i + 1, f, x :: xs => x :: updateNth i f xs

@[simp] theorem length_updateNth {α : Type} (i : Nat) (f : α → α) (xs : List α) :
    (updateNth i f xs).length = xs.length := by
  induction xs generalizing i with
  | nil => cases i <;> rfl
  | cons x xs ih =>
    cases i with
    | zero => rfl
    | succ i => simp [updateNth, ih]

/-- Add expression `x` into limb `i` of positional list `ls` using `E.mkAdd`. -/
def add_to_nth (i : Nat) (x : E) (ls : List E) : List E :=
  updateNth i (fun y => E.mkAdd x y) ls

@[simp] theorem length_add_to_nth (i : Nat) (x : E) (ls : List E) :
    (add_to_nth i x ls).length = ls.length := length_updateNth i _ ls

private theorem eval_toAssocFrom_add_to_nth (ρ : Nat → Nat) (wt : Nat → Nat) :
    ∀ (off n i : Nat) (x : E) (xs : List E),
      i < xs.length → xs.length = n →
      Assoc.eval ρ (toAssocFrom wt off n (add_to_nth i x xs)) =
        (wt (off + i) : Int) * x.eval ρ + Assoc.eval ρ (toAssocFrom wt off n xs)
  | _, _, _, _, [], hi, _ => by simp at hi
  | off, 0, _, _, _ :: _, _, hn => by simp at hn
  | off, n + 1, 0, x, y :: ys, _, _ => by
    simp only [add_to_nth, updateNth, toAssocFrom, Assoc.eval_cons, E.eval_mkAdd, Nat.add_zero]
    grind
  | off, n + 1, i + 1, x, y :: ys, hi, hn => by
    have hi' : i < ys.length := by simp at hi; omega
    have hn' : ys.length = n := by simp at hn; omega
    have ih := eval_toAssocFrom_add_to_nth ρ wt (off + 1) n i x ys hi' hn'
    simp only [add_to_nth, updateNth, toAssocFrom, Assoc.eval_cons] at ih ⊢
    rw [ih]
    have hidx : off + 1 + i = off + (i + 1) := by omega
    rw [hidx]
    grind

theorem eval_add_to_nth (ρ : Nat → Nat) (wt : Nat → Nat) (n i : Nat) (x : E) (xs : List E)
    (hi : i < xs.length) (hn : xs.length = n) :
    eval ρ wt n (add_to_nth i x xs) = (wt i : Int) * x.eval ρ + eval ρ wt n xs := by
  simp only [eval, to_associational_eq_from]
  have h := eval_toAssocFrom_add_to_nth ρ wt 0 n i x xs hi hn
  simpa using h

/-! ## 3. Placing Associational Terms into Positional Limbs (`Core.v:791-890`) -/

/-- Place term `(w, e)` at the highest index `j ≤ i` whose weight divides `w`. -/
def place (wt : Nat → Nat) (t : Nat × E) : Nat → Nat × E
  | 0 => (0, E.mkMul (E.const t.1) t.2)
  | i + 1 =>
    if t.1 % wt (i + 1) == 0 then
      (i + 1, E.mkMul (E.const (t.1 / wt (i + 1))) t.2)
    else
      place wt t i

theorem place_in_range (wt : Nat → Nat) (t : Nat × E) (n : Nat) :
    (place wt t n).1 < n + 1 := by
  induction n with
  | zero => simp [place]
  | succ n ih =>
    simp only [place]
    split
    · omega
    · exact Nat.lt_trans ih (Nat.lt_succ_self _)

theorem weight_place (ρ : Nat → Nat) (wt : Nat → Nat) (hwt0 : wt 0 = 1)
    (t : Nat × E) (i : Nat) :
    (wt (place wt t i).1 : Int) * (place wt t i).2.eval ρ = (t.1 : Int) * t.2.eval ρ := by
  induction i with
  | zero =>
    simp [place, hwt0, E.eval_mkMul, E.eval]
  | succ i ih =>
    simp only [place]
    by_cases hmod : t.1 % wt (i + 1) = 0
    · simp only [beq_iff_eq, hmod, ↓reduceIte, E.eval_mkMul, E.eval]
      have hdiv : wt (i + 1) * (t.1 / wt (i + 1)) = t.1 :=
        Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hmod)
      have hdivI : (wt (i + 1) : Int) * ((t.1 / wt (i + 1) : Nat) : Int) = (t.1 : Int) := by
        exact_mod_cast hdiv
      rw [← Int.mul_assoc, hdivI]
    · simp only [beq_iff_eq, hmod, ↓reduceIte]
      exact ih

/-- Convert an associational polynomial to an `n`-limb positional list. -/
def from_associational (wt : Nat → Nat) (n : Nat) (p : List (Nat × E)) : List E :=
  p.foldr (fun t ls =>
    let q := place wt t (n - 1)
    add_to_nth q.1 q.2 ls) (zeros n)

@[simp] theorem length_from_associational (wt : Nat → Nat) (n : Nat) (p : List (Nat × E)) :
    (from_associational wt n p).length = n := by
  induction p with
  | nil => simp [from_associational]
  | cons t ps ih =>
    simp only [from_associational, List.foldr_cons, length_add_to_nth] at ih ⊢
    exact ih

theorem eval_from_associational (ρ : Nat → Nat) (wt : Nat → Nat) (hwt0 : wt 0 = 1)
    (n : Nat) (p : List (Nat × E)) (hn : n ≠ 0 ∨ p = []) :
    eval ρ wt n (from_associational wt n p) = Assoc.eval ρ p := by
  rcases hn with hnz | rfl
  · induction p with
    | nil => simp [from_associational, eval_zeros]
    | cons t ps ih =>
      have hcons : from_associational wt n (t :: ps) =
          add_to_nth (place wt t (n - 1)).1 (place wt t (n - 1)).2
            (from_associational wt n ps) := rfl
      rw [hcons]
      have hlen : (from_associational wt n ps).length = n := length_from_associational wt n ps
      have hlt : (place wt t (n - 1)).1 < (from_associational wt n ps).length := by
        rw [hlen]
        have h := place_in_range wt t (n - 1)
        omega
      rw [eval_add_to_nth ρ wt n _ _ _ hlt hlen, weight_place ρ wt hwt0, ih, Assoc.eval_cons]
  · simp [from_associational, eval_zeros]

/-! ## 4. Positional Operations: `mulmod`, `squaremod`, `add`, `carry`, `sub` (`Core.v:916-1125`) -/

/-- Positional modular multiplication (`Core.v:920-925`). -/
def mulmod (wt : Nat → Nat) (s : Nat) (c : List (Nat × Nat)) (n : Nat)
    (a b : List E) : List E :=
  let aA := to_associational wt n a
  let bA := to_associational wt n b
  let abA := Assoc.mul aA bA
  let abmA := Assoc.repeat_reduce n s c abA
  from_associational wt n abmA

@[simp] theorem length_mulmod (wt : Nat → Nat) (s : Nat) (c : List (Nat × Nat)) (n : Nat)
    (a b : List E) : (mulmod wt s c n a b).length = n :=
  length_from_associational wt n _

theorem eval_mulmod (ρ : Nat → Nat) (wt : Nat → Nat) (hwt : WeightProps wt)
    (s : Nat) (c : List (Nat × Nat)) (n : Nat) (a b : List E) (hs : s ≠ 0) :
    eval ρ wt n (mulmod wt s c n a b) % ((s : Int) - (evalC c : Int)) =
      (eval ρ wt n a * eval ρ wt n b) % ((s : Int) - (evalC c : Int)) := by
  unfold mulmod
  by_cases hn : n = 0
  · subst hn
    simp [eval, to_associational, from_associational]
  · rw [eval_from_associational ρ wt hwt.weight_0 n _ (Or.inl hn)]
    rw [Assoc.eval_repeat_reduce ρ n s c _ hs, Assoc.eval_mul]
    rfl

/-- Positional modular squaring using pre-scaled `Assoc.reduce_square` (`Core.v:935-939`). -/
def squaremod (wt : Nat → Nat) (s : Nat) (c : List (Nat × Nat)) (n : Nat)
    (a : List E) : List E :=
  let aA := to_associational wt n a
  let aaA := Assoc.reduce_square s c aA
  let aamA := Assoc.repeat_reduce (n - 1) s c aaA
  from_associational wt n aamA

@[simp] theorem length_squaremod (wt : Nat → Nat) (s : Nat) (c : List (Nat × Nat)) (n : Nat)
    (a : List E) : (squaremod wt s c n a).length = n :=
  length_from_associational wt n _

theorem eval_squaremod (ρ : Nat → Nat) (wt : Nat → Nat) (hwt : WeightProps wt)
    (s : Nat) (c : List (Nat × Nat)) (n : Nat) (a : List E) (hs : s ≠ 0) :
    eval ρ wt n (squaremod wt s c n a) % ((s : Int) - (evalC c : Int)) =
      (eval ρ wt n a * eval ρ wt n a) % ((s : Int) - (evalC c : Int)) := by
  unfold squaremod
  by_cases hn : n = 0
  · subst hn
    simp [eval, to_associational, from_associational]
  · rw [eval_from_associational ρ wt hwt.weight_0 n _ (Or.inl hn)]
    rw [Assoc.eval_repeat_reduce ρ (n - 1) s c _ hs, Assoc.eval_reduce_square ρ s c _ hs]
    rfl

/-- Positional limbwise addition (`Core.v:949-952`). -/
def add (wt : Nat → Nat) (n : Nat) (a b : List E) : List E :=
  from_associational wt n (to_associational wt n a ++ to_associational wt n b)

@[simp] theorem length_add (wt : Nat → Nat) (n : Nat) (a b : List E) :
    (add wt n a b).length = n :=
  length_from_associational wt n _

theorem eval_add (ρ : Nat → Nat) (wt : Nat → Nat) (hwt : WeightProps wt)
    (n : Nat) (a b : List E) :
    eval ρ wt n (add wt n a b) = eval ρ wt n a + eval ρ wt n b := by
  unfold add
  by_cases hn : n = 0
  · subst hn; simp [eval, to_associational, from_associational]
  · rw [eval_from_associational ρ wt hwt.weight_0 n _ (Or.inl hn), Assoc.eval_app]
    rfl

/-- Single carry at limb `index`, expanding `n` limbs to `m` limbs (`Core.v:965-969`). -/
def carry (wt : Nat → Nat) (n m index : Nat) (p : List E) : List E :=
  from_associational wt m
    (Assoc.carry (wt index) (wt (index + 1) / wt index) (to_associational wt n p))

@[simp] theorem length_carry (wt : Nat → Nat) (n m index : Nat) (p : List E) :
    (carry wt n m index p).length = m :=
  length_from_associational wt m _

theorem eval_carry (ρ : Nat → Nat) (wt : Nat → Nat) (hwt : WeightProps wt)
    (n m index : Nat) (p : List E) (hm : m ≠ 0) :
    eval ρ wt m (carry wt n m index p) = eval ρ wt n p := by
  unfold carry
  rw [eval_from_associational ρ wt hwt.weight_0 m _ (Or.inl hm)]
  rw [Assoc.eval_carry ρ _ _ _ (Nat.ne_of_gt (hwt.weight_divides index)) (hwt.weight_nz index)]
  rfl

/-- Carry at limb `index` followed by modular reduction back to `n` limbs (`Core.v:983-987`). -/
def carry_reduce (wt : Nat → Nat) (n s : Nat) (c : List (Nat × Nat))
    (index : Nat) (p : List E) : List E :=
  from_associational wt n
    (Assoc.reduce s c (to_associational wt (n + 1) (carry wt n (n + 1) index p)))

@[simp] theorem length_carry_reduce (wt : Nat → Nat) (n s : Nat) (c : List (Nat × Nat))
    (index : Nat) (p : List E) : (carry_reduce wt n s c index p).length = n :=
  length_from_associational wt n _

theorem eval_carry_reduce (ρ : Nat → Nat) (wt : Nat → Nat) (hwt : WeightProps wt)
    (n s : Nat) (c : List (Nat × Nat)) (index : Nat) (p : List E) (hs : s ≠ 0) (hn : n ≠ 0) :
    eval ρ wt n (carry_reduce wt n s c index p) % ((s : Int) - (evalC c : Int)) =
      eval ρ wt n p % ((s : Int) - (evalC c : Int)) := by
  unfold carry_reduce
  rw [eval_from_associational ρ wt hwt.weight_0 n _ (Or.inl hn)]
  rw [Assoc.eval_reduce ρ s c _ hs, eval_to_associational]
  rw [eval_carry ρ wt hwt n (n + 1) index p (Nat.succ_ne_zero n)]

/-- Apply a carry schedule `idxs` left-to-right (head index carried first, `Core.v:1008`). -/
def chained_carries (wt : Nat → Nat) (n s : Nat) (c : List (Nat × Nat))
    (p : List E) (idxs : List Nat) : List E :=
  idxs.foldl (fun acc idx => carry_reduce wt n s c idx acc) p

theorem length_chained_carries (wt : Nat → Nat) (n s : Nat) (c : List (Nat × Nat))
    (p : List E) (idxs : List Nat) (hp : p.length = n) :
    (chained_carries wt n s c p idxs).length = n := by
  unfold chained_carries
  induction idxs generalizing p with
  | nil => exact hp
  | cons idx rest ih => exact ih _ (length_carry_reduce wt n s c idx p)

theorem eval_chained_carries (ρ : Nat → Nat) (wt : Nat → Nat) (hwt : WeightProps wt)
    (n s : Nat) (c : List (Nat × Nat)) (p : List E) (idxs : List Nat)
    (hs : s ≠ 0) (hn : n ≠ 0) :
    eval ρ wt n (chained_carries wt n s c p idxs) % ((s : Int) - (evalC c : Int)) =
      eval ρ wt n p % ((s : Int) - (evalC c : Int)) := by
  unfold chained_carries
  induction idxs generalizing p with
  | nil => rfl
  | cons idx rest ih =>
    simp only [List.foldl_cons]
    rw [ih, eval_carry_reduce ρ wt hwt n s c idx p hs hn]

/-- Scalar multiplication of a positional list by `x`. -/
def scmul (wt : Nat → Nat) (n : Nat) (x : E) (a : List E) : List E :=
  from_associational wt n (Assoc.mul (to_associational wt n a) [(1, x)])

@[simp] theorem length_scmul (wt : Nat → Nat) (n : Nat) (x : E) (a : List E) :
    (scmul wt n x a).length = n :=
  length_from_associational wt n _

theorem eval_scmul (ρ : Nat → Nat) (wt : Nat → Nat) (hwt : WeightProps wt)
    (n : Nat) (x : E) (a : List E) :
    eval ρ wt n (scmul wt n x a) = x.eval ρ * eval ρ wt n a := by
  unfold scmul
  by_cases hn : n = 0
  · subst hn; simp [eval, to_associational, from_associational]
  · rw [eval_from_associational ρ wt hwt.weight_0 n _ (Or.inl hn), Assoc.eval_mul]
    simp [eval]
    grind

/-- Encode an integer expression `x` into `n` positional limbs reduced modulo `s - evalC c`. -/
def encode (wt : Nat → Nat) (n s : Nat) (c : List (Nat × Nat)) (x : E) : List E :=
  chained_carries wt n s c (from_associational wt n [(1, x)]) (List.range n)

theorem eval_encode (ρ : Nat → Nat) (wt : Nat → Nat) (hwt : WeightProps wt)
    (n s : Nat) (c : List (Nat × Nat)) (x : E) (hs : s ≠ 0) (hn : n ≠ 0) :
    eval ρ wt n (encode wt n s c x) % ((s : Int) - (evalC c : Int)) =
      x.eval ρ % ((s : Int) - (evalC c : Int)) := by
  unfold encode
  rw [eval_chained_carries ρ wt hwt n s c _ _ hs hn]
  rw [eval_from_associational ρ wt hwt.weight_0 n _ (Or.inl hn)]
  simp

/-- Nonnegative positional subtraction via modular `balance`: `(balance[i] + a[i]) - b[i]`.
Avoids negative intermediates so `E.rng` certifies every limb nonnegative. -/
def sub (wt : Nat → Nat) (n : Nat) (balance a b : List E) : List E :=
  List.zipWith E.sub (add wt n balance a) b

theorem length_sub (wt : Nat → Nat) (n : Nat) (balance a b : List E) (hb : b.length = n) :
    (sub wt n balance a b).length = n := by
  simp [sub, hb]

private theorem eval_toAssocFrom_zipWith_sub (ρ : Nat → Nat) (wt : Nat → Nat) :
    ∀ (off n : Nat) (xs ys : List E),
      xs.length = n → ys.length = n →
      Assoc.eval ρ (toAssocFrom wt off n (List.zipWith E.sub xs ys)) =
        Assoc.eval ρ (toAssocFrom wt off n xs) - Assoc.eval ρ (toAssocFrom wt off n ys)
  | _, 0, _, _, _, _ => by simp [toAssocFrom]
  | off, n + 1, x :: xs, y :: ys, hxs, hys => by
    simp only [List.zipWith_cons_cons, toAssocFrom, Assoc.eval_cons, E.eval]
    have hxs' : xs.length = n := by simp at hxs; omega
    have hys' : ys.length = n := by simp at hys; omega
    rw [eval_toAssocFrom_zipWith_sub ρ wt (off + 1) n xs ys hxs' hys']
    grind
  | _, _ + 1, [], _, hxs, _ => by simp at hxs
  | _, _ + 1, _, [], _, hys => by simp at hys

theorem eval_sub (ρ : Nat → Nat) (wt : Nat → Nat) (hwt : WeightProps wt)
    (n s : Nat) (c : List (Nat × Nat)) (balance a b : List E)
    (hb : b.length = n)
    (hbal : eval ρ wt n balance % ((s : Int) - (evalC c : Int)) = 0) :
    eval ρ wt n (sub wt n balance a b) % ((s : Int) - (evalC c : Int)) =
      (eval ρ wt n a - eval ρ wt n b) % ((s : Int) - (evalC c : Int)) := by
  unfold sub
  have hsub : eval ρ wt n (List.zipWith E.sub (add wt n balance a) b) =
      eval ρ wt n (add wt n balance a) - eval ρ wt n b := by
    simp only [eval, to_associational_eq_from]
    exact eval_toAssocFrom_zipWith_sub ρ wt 0 n _ _ (length_add wt n balance a) hb
  rw [hsub, eval_add ρ wt hwt n balance a]
  have hre : eval ρ wt n balance + eval ρ wt n a - eval ρ wt n b =
      eval ρ wt n balance + (eval ρ wt n a - eval ρ wt n b) := by omega
  rw [hre, Int.add_emod, hbal, Int.zero_add, Int.emod_emod]

end LeanQbe.T.Examples.FiatCrypto.Core.Positional
