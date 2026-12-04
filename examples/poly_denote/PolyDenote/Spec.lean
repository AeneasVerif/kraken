module

public import PolyDenote.Wire

/-!
# `PolyDenote.Spec`: polynomials as linear combinations of monomial words

The C0 normalizer is specified without mentioning any ring: a record list is a formal linear
combination `LC` of monomial words with `Int` coefficients, and two of them are equal as
polynomials when every monomial word has the same total coefficient (`LC.coeff`).

`PolyEq.den` turns that into an equation in every ring: equal coefficients give equal
denotations (`LC.den`), and `denoteK_eq_den` identifies `LC.den` of the records of a byte stream
with the kernel-fast `denoteK`.
-/

set_option autoImplicit false

@[expose] public section

namespace PolyDenote

open Lean.Grind Lean.Grind.CommRing

attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast

/-- A formal linear combination of monomial words: `(monomial word, coefficient)` pairs. -/
abbrev LC := List (Nat × Int)

/-- Total coefficient of the monomial word `q`. -/
def LC.coeff : LC → Nat → Int
  | [], _ => 0
  | (m, k) :: t, q => (if m = q then k else 0) + LC.coeff t q

/-- The negated linear combination. -/
def LC.neg (l : LC) : LC := l.map fun r => (r.1, -r.2)

/-- `o = a - b` as polynomials: every monomial word has the same total coefficient. -/
def PolyEq (o a b : LC) : Prop := ∀ q, o.coeff q = a.coeff q - b.coeff q

variable {α : Type}

/-- Denotation of a monomial word. -/
noncomputable abbrev monDen [Semiring α] (ctx : Context α) (m : Nat) : α := (monOf 4 m).denote ctx

/-- Denotation of a linear combination: `Σ k • m`. -/
noncomputable def LC.den [Ring α] (ctx : Context α) : LC → α
  | [] => 0
  | (m, k) :: t => k • monDen ctx m + LC.den ctx t

/-- The records of the first `count` records of the stream `r`. -/
noncomputable def lcOf : Nat → Nat → LC
  | 0, _ => []
  | count + 1, r =>
    (recMonWord (headRec r), coefK (recCoefWord (headRec r))) :: lcOf count (tailRecs r)

/-! ## 1. Coefficients -/

theorem LC.coeff_append (l₁ l₂ : LC) (q : Nat) :
    LC.coeff (l₁ ++ l₂) q = LC.coeff l₁ q + LC.coeff l₂ q := by
  induction l₁ with
  | nil => simp [LC.coeff]
  | cons r t ih => obtain ⟨m, k⟩ := r; simp only [List.cons_append, LC.coeff, ih]; omega

theorem LC.coeff_neg (l : LC) (q : Nat) : LC.coeff l.neg q = -LC.coeff l q := by
  induction l with
  | nil => rfl
  | cons r t ih =>
    obtain ⟨m, k⟩ := r
    simp only [LC.neg, List.map_cons, LC.coeff] at ih ⊢
    rw [ih]; split <;> omega

theorem LC.coeff_filter (l : LC) (m q : Nat) :
    LC.coeff (l.filter fun r => r.1 != m) q = if q = m then 0 else LC.coeff l q := by
  induction l with
  | nil => simp [LC.coeff]
  | cons r t ih =>
    obtain ⟨m', k⟩ := r
    by_cases hm : m' = m
    · subst hm
      simp only [List.filter_cons, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, ih, LC.coeff]
      by_cases hq : q = m' <;> simp [hq, Ne.symm]
    · have hne : (m' != m) = true := by simpa using hm
      simp only [List.filter_cons, hne, ↓reduceIte, LC.coeff, ih]
      by_cases hq : q = m
      · subst hq; simp [hm]
      · simp [hq]

/-! ## 2. Denotations -/

theorem LC.den_append [Ring α] (ctx : Context α) (l₁ l₂ : LC) :
    LC.den ctx (l₁ ++ l₂) = LC.den ctx l₁ + LC.den ctx l₂ := by
  induction l₁ with
  | nil => simp [LC.den, AddCommMonoid.zero_add]
  | cons r t ih =>
    obtain ⟨m, k⟩ := r
    simp only [List.cons_append, LC.den, ih, AddCommMonoid.add_assoc]

theorem LC.den_neg [Ring α] (ctx : Context α) (l : LC) : LC.den ctx l.neg = -LC.den ctx l := by
  induction l with
  | nil => simp [LC.neg, LC.den, AddCommGroup.neg_zero]
  | cons r t ih =>
    obtain ⟨m, k⟩ := r
    simp only [LC.neg, List.map_cons, LC.den] at ih ⊢
    rw [ih, IntModule.neg_zsmul, AddCommGroup.neg_add]

theorem LC.den_split [Ring α] (ctx : Context α) (l : LC) (m : Nat) :
    LC.den ctx l =
      LC.coeff l m • monDen ctx m + LC.den ctx (l.filter fun r => r.1 != m) := by
  induction l with
  | nil => simp [LC.den, LC.coeff, IntModule.zero_zsmul, AddCommMonoid.add_zero]
  | cons r t ih =>
    obtain ⟨m', k⟩ := r
    by_cases hm : m' = m
    · subst hm
      simp only [List.filter_cons, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, LC.den,
        LC.coeff]
      rw [ih, IntModule.add_zsmul, AddCommMonoid.add_assoc]
    · have hne : (m' != m) = true := by simpa using hm
      simp only [List.filter_cons, hne, ↓reduceIte, LC.den, LC.coeff, hm, Int.zero_add]
      rw [ih, AddCommMonoid.add_left_comm]

/-- A linear combination all of whose coefficients vanish denotes `0`. -/
theorem LC.den_eq_zero [Ring α] (ctx : Context α) (l : LC) (h : ∀ q, LC.coeff l q = 0) :
    LC.den ctx l = 0 := by
  generalize hn : l.length = n
  induction n using Nat.strongRecOn generalizing l with
  | _ n ih =>
    match l, hn with
    | [], _ => rfl
    | (m, k) :: t, hn =>
      rw [LC.den_split ctx _ m, h m, IntModule.zero_zsmul, AddCommMonoid.zero_add]
      refine ih _ ?_ _ (fun q => ?_) rfl
      · subst hn
        simp only [List.filter_cons, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
          List.length_cons]
        exact Nat.lt_succ_of_le (List.length_filter_le _ _)
      · rw [LC.coeff_filter, h q]; split <;> rfl

/-- Equal coefficients give equal denotations, in every ring. -/
theorem PolyEq.den [Ring α] {o a b : LC} (h : PolyEq o a b) (ctx : Context α) :
    LC.den ctx o = LC.den ctx a - LC.den ctx b := by
  have hz : LC.den ctx (o ++ (a.neg ++ b)) = 0 := by
    refine LC.den_eq_zero ctx _ fun q => ?_
    rw [LC.coeff_append, LC.coeff_append, LC.coeff_neg, h q]; omega
  rw [LC.den_append, LC.den_append, LC.den_neg] at hz
  rw [AddCommGroup.sub_eq_add_neg]
  have h2 := congrArg (· + (LC.den ctx a + -LC.den ctx b)) hz
  simp only [AddCommMonoid.zero_add] at h2
  rw [← h2, AddCommMonoid.add_assoc]
  have h3 : -LC.den ctx a + LC.den ctx b + (LC.den ctx a + -LC.den ctx b) = 0 := by
    rw [AddCommMonoid.add_comm (-LC.den ctx a), AddCommMonoid.add_assoc,
      ← AddCommMonoid.add_assoc (-LC.den ctx a), AddCommGroup.neg_add_cancel,
      AddCommMonoid.zero_add, AddCommGroup.add_neg_cancel]
  rw [h3, AddCommMonoid.add_zero]

/-! ## 3. The records of a byte stream -/

theorem polyOf_den [Ring α] (ctx : Context α) (count n : Nat) :
    (polyOf count n).denote ctx = LC.den ctx (lcOf count n) := by
  match count with
  | 0 => exact Ring.intCast_zero
  | 1 =>
    unfold polyOf
    show _ = _ • (monOf 4 (recMonWord (headRec n))).denote ctx + (0 : α)
    cases h : Nat.beq (slotPow (recMonWord (headRec n))) 0
    · show _ • _ + Int.cast (0 : Int) = _
      rw [Ring.intCast_zero]
    · have hm : monOf 4 (recMonWord (headRec n)) = .unit := by unfold monOf; rw [h]; rfl
      rw [hm]
      show Int.cast _ = _ • (1 : α) + 0
      rw [Ring.zsmul_eq_intCast_mul, Semiring.mul_one, AddCommMonoid.add_zero]
  | c + 2 =>
    show _ • _ + (polyOf (c + 1) (tailRecs n)).denote ctx = _ • _ + LC.den ctx _
    rw [polyOf_den ctx (c + 1)]

/-- The kernel-fast denotation of a byte stream is the denotation of its records. -/
theorem denoteK_eq_den [Ring α] (ctx : Context α) (count n : Nat) :
    denoteK ctx count n = LC.den ctx (lcOf count n) := by
  rw [denoteK_eq, polyOf_den]

end PolyDenote
