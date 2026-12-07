module

public import LeanQbe.T.Examples.FiatCrypto.Core.Expr

/-!
# Associational Representation over Expression Trees (`FiatCrypto.Core.Assoc`)

Faithful port of Fiat-Crypto `Core.v` `Associational` (`Core.v:29-638`) over nonnegative
`Nat` weights and ideal-integer expression trees `E`, with exact `Int` evaluation `Assoc.eval`
and modular reduction, squaring, deduplication, carry, and borrow proofs (`<= std3`, no Mathlib).
-/

set_option autoImplicit false

@[expose] public section

namespace LeanQbe.T.Examples.FiatCrypto.Core.Assoc

open LeanQbe.T.Examples.FiatCrypto.Core

/-- Value of an associational polynomial `p : List (Nat × E)` under input valuation `ρ`. -/
def eval (ρ : Nat → Nat) : List (Nat × E) → Int
  | [] => 0
  | (w, e) :: rest => (w : Int) * e.eval ρ + eval ρ rest

/-- Constant associational reduction list value (e.g. `[(1, 19)] ↦ 19`). -/
def evalC : List (Nat × Nat) → Nat
  | [] => 0
  | (w, v) :: rest => w * v + evalC rest

/-- Lift a constant reduction list to an `E`-valued associational list. -/
def constPoly (c : List (Nat × Nat)) : List (Nat × E) :=
  c.map fun (w, v) => (w, E.const v)

@[simp] theorem eval_nil (ρ : Nat → Nat) : eval ρ [] = 0 := rfl

@[simp] theorem eval_cons (ρ : Nat → Nat) (t : Nat × E) (p : List (Nat × E)) :
    eval ρ (t :: p) = (t.1 : Int) * t.2.eval ρ + eval ρ p := rfl

theorem eval_app (ρ : Nat → Nat) (p q : List (Nat × E)) :
    eval ρ (p ++ q) = eval ρ p + eval ρ q := by
  induction p with
  | nil => simp
  | cons t ps ih => simp [ih, Int.add_assoc]

theorem eval_rev (ρ : Nat → Nat) (p : List (Nat × E)) :
    eval ρ p.reverse = eval ρ p := by
  induction p with
  | nil => simp
  | cons t ps ih => simp [eval_app, ih, Int.add_comm]

theorem eval_constPoly (ρ : Nat → Nat) (c : List (Nat × Nat)) :
    eval ρ (constPoly c) = (evalC c : Int) := by
  induction c with
  | nil => rfl
  | cons t cs ih =>
    rcases t with ⟨w, v⟩
    simp only [constPoly, List.map_cons, eval_cons, E.eval, evalC] at ih ⊢
    rw [ih]
    push_cast
    rfl

theorem eval_map_mul (ρ : Nat → Nat) (a : Nat) (x : E) (p : List (Nat × E)) :
    eval ρ (p.map fun t => (a * t.1, E.mkMul x t.2)) = (a : Int) * x.eval ρ * eval ρ p := by
  induction p with
  | nil => simp
  | cons t ps ih =>
    simp only [List.map_cons, eval_cons, E.eval_mkMul, ih]
    push_cast
    grind

theorem eval_map_mul_right (ρ : Nat → Nat) (a : Nat) (x : E) (p : List (Nat × E)) :
    eval ρ (p.map fun t => (t.1 * a, E.mkMul t.2 x)) = (a : Int) * x.eval ρ * eval ρ p := by
  induction p with
  | nil => simp
  | cons t ps ih =>
    simp only [List.map_cons, eval_cons, E.eval_mkMul, ih]
    push_cast
    grind

/-- Associational polynomial multiplication using algebra-preserving `E.mkMul`. -/
def mul (p q : List (Nat × E)) : List (Nat × E) :=
  p.flatMap fun t => q.map fun t' => (t.1 * t'.1, E.mkMul t.2 t'.2)

theorem eval_mul (ρ : Nat → Nat) (p q : List (Nat × E)) :
    eval ρ (mul p q) = eval ρ p * eval ρ q := by
  induction p with
  | nil => simp [mul]
  | cons t ps ih =>
    simp only [mul, List.flatMap_cons] at ih ⊢
    rw [eval_app, eval_map_mul, ih, eval_cons]
    grind

/-- Associational squaring reusing off-diagonal cross terms (`2 * t * t'`). -/
def square : List (Nat × E) → List (Nat × E)
  | [] => []
  | t :: ts =>
    let twoT := E.mkMul (E.const 2) t.2
    ((t.1 * t.1, E.mkMul t.2 t.2) ::
      ts.map fun t' => (t.1 * t'.1, E.mkMul twoT t'.2)) ++ square ts

theorem eval_square (ρ : Nat → Nat) (p : List (Nat × E)) :
    eval ρ (square p) = eval ρ p * eval ρ p := by
  induction p with
  | nil => simp [square]
  | cons t ps ih =>
    simp only [square, eval_app, eval_cons, eval_map_mul, E.eval_mkMul, E.eval, ih]
    push_cast
    grind

/-! ## Partition & Splitting -/

/-- Split a list into `(matching, non-matching)` preserving relative order. -/
def part {α : Type} (f : α → Bool) : List α → List α × List α
  | [] => ([], [])
  | x :: xs =>
    let (ys, ns) := part f xs
    if f x then (x :: ys, ns) else (ys, x :: ns)

theorem eval_part (ρ : Nat → Nat) (f : Nat × E → Bool) (p : List (Nat × E)) :
    eval ρ (part f p).2 + eval ρ (part f p).1 = eval ρ p := by
  induction p with
  | nil => simp [part]
  | cons t ps ih =>
    simp only [part]
    split <;> simp only [eval_cons] <;> omega

/-- Split `p` into `(lo, hi)` where `hi` holds terms whose weight is divisible by `s`,
with those weights divided by `s`. -/
def split (s : Nat) (p : List (Nat × E)) : List (Nat × E) × List (Nat × E) :=
  let (hi, lo) := part (fun t => t.1 % s == 0) p
  (lo, hi.map fun t => (t.1 / s, t.2))

theorem eval_snd_split (ρ : Nat → Nat) (s : Nat) (p : List (Nat × E)) :
    (s : Int) * eval ρ (split s p).2 = eval ρ (part (fun t => t.1 % s == 0) p).1 := by
  induction p with
  | nil => simp [split, part]
  | cons t ps ih =>
    simp only [split, part] at ih ⊢
    by_cases hmod : t.1 % s = 0
    · simp only [beq_iff_eq, hmod, ↓reduceIte, List.map_cons, eval_cons]
      have hdiv : s * (t.1 / s) = t.1 := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hmod)
      have hdivI : (s : Int) * ((t.1 / s : Nat) : Int) = (t.1 : Int) := by exact_mod_cast hdiv
      rw [Int.mul_add, ih, ← Int.mul_assoc, hdivI]
    · simp only [beq_iff_eq, hmod, ↓reduceIte]
      exact ih

theorem eval_split (ρ : Nat → Nat) (s : Nat) (p : List (Nat × E)) :
    eval ρ (split s p).1 + (s : Int) * eval ρ (split s p).2 = eval ρ p := by
  rw [eval_snd_split]
  exact eval_part ρ (fun t => t.1 % s == 0) p

/-! ## Modular Reduction -/

theorem reduction_rule' (b s c : Int) : (s * b) % (s - c) = (c * b) % (s - c) := by
  have h : s * b = c * b + b * (s - c) := by grind
  rw [h, Int.add_mul_emod_self_right]

theorem reduction_rule (a b s c : Int) : (a + s * b) % (s - c) = (a + c * b) % (s - c) := by
  have h : a + s * b = (a + c * b) + b * (s - c) := by grind
  rw [h, Int.add_mul_emod_self_right]

/-- Single-step reduction modulo `s - evalC c`. -/
def reduce (s : Nat) (c : List (Nat × Nat)) (p : List (Nat × E)) : List (Nat × E) :=
  let (lo, hi) := split s p
  lo ++ mul (constPoly c) hi

theorem eval_reduce (ρ : Nat → Nat) (s : Nat) (c : List (Nat × Nat)) (p : List (Nat × E))
    (_hs : s ≠ 0) :
    eval ρ (reduce s c p) % ((s : Int) - (evalC c : Int)) =
      eval ρ p % ((s : Int) - (evalC c : Int)) := by
  simp only [reduce, eval_app, eval_mul, eval_constPoly]
  rw [← reduction_rule, eval_split]

theorem eval_reduce_adjusted (ρ : Nat → Nat) (s w : Nat) (c c' : List (Nat × Nat))
    (p : List (Nat × E)) (_hs : s ≠ 0) (hw_mod : w % s = 0)
    (hc' : evalC c' = (w / s) * evalC c) :
    eval ρ (reduce w c' p) % ((s : Int) - (evalC c : Int)) =
      eval ρ p % ((s : Int) - (evalC c : Int)) := by
  simp only [reduce, eval_app, eval_mul, eval_constPoly, hc']
  have hws : s * (w / s) = w := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hw_mod)
  have hwsI : (s : Int) * ((w / s : Nat) : Int) = (w : Int) := by exact_mod_cast hws
  have h1 : eval ρ (split w p).1 + (((w / s) * evalC c : Nat) : Int) * eval ρ (split w p).2 =
      eval ρ (split w p).1 + (evalC c : Int) * (((w / s : Nat) : Int) * eval ρ (split w p).2) := by
    push_cast; grind
  rw [h1, ← reduction_rule, ← Int.mul_assoc, hwsI, eval_split]

/-- Reduce at most `n` times, stopping early when `split s p` has empty high list. -/
def repeat_reduce : Nat → Nat → List (Nat × Nat) → List (Nat × E) → List (Nat × E)
  | 0, _, _, p => p
  | n + 1, s, c, p =>
    let (lo, hi) := split s p
    if hi.isEmpty then p
    else repeat_reduce n s c (lo ++ mul (constPoly c) hi)

theorem eval_repeat_reduce (ρ : Nat → Nat) (n s : Nat) (c : List (Nat × Nat))
    (p : List (Nat × E)) (hs : s ≠ 0) :
    eval ρ (repeat_reduce n s c p) % ((s : Int) - (evalC c : Int)) =
      eval ρ p % ((s : Int) - (evalC c : Int)) := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    simp only [repeat_reduce]
    split
    · rfl
    · rw [ih]
      exact eval_reduce ρ s c p hs

/-! ## Single-Weight Split & Reduce -/

/-- Split out terms of exact weight `w`, dividing their weights by `fw`. -/
def split_one (w fw : Nat) (p : List (Nat × E)) : List (Nat × E) × List (Nat × E) :=
  let (hi, lo) := part (fun t => t.1 == w) p
  (lo, hi.map fun t => (t.1 / fw, t.2))

theorem eval_split_one (ρ : Nat → Nat) (w fw : Nat) (p : List (Nat × E))
    (hw_fw : w % fw = 0) :
    eval ρ (split_one w fw p).1 + (fw : Int) * eval ρ (split_one w fw p).2 = eval ρ p := by
  have hdiv : fw * (w / fw) = w := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hw_fw)
  have hdivI : (fw : Int) * ((w / fw : Nat) : Int) = (w : Int) := by exact_mod_cast hdiv
  induction p with
  | nil => simp [split_one, part]
  | cons t ps ih =>
    simp only [split_one, part] at ih ⊢
    by_cases htw : t.1 = w
    · simp only [beq_iff_eq, htw, ↓reduceIte, List.map_cons, eval_cons]
      rw [Int.mul_add, ← Int.mul_assoc, hdivI, ← ih]
      omega
    · simp only [beq_iff_eq, htw, ↓reduceIte, eval_cons]
      omega

/-- Reduce terms of exact weight `w` using factor `fw` (`fw % s = 0`). -/
def reduce_one (s w fw : Nat) (c : List (Nat × Nat)) (p : List (Nat × E)) : List (Nat × E) :=
  let (lo, hi) := split_one w fw p
  lo ++ mul hi (constPoly (c.map fun t => (t.1, t.2 * (fw / s))))

private theorem evalC_map_mul_snd (x : Nat) (c : List (Nat × Nat)) :
    evalC (c.map fun t => (t.1, t.2 * x)) = x * evalC c := by
  induction c with
  | nil => simp [evalC]
  | cons t cs ih =>
    rcases t with ⟨w, v⟩
    simp only [List.map_cons, evalC, ih]
    grind

theorem eval_reduce_one (ρ : Nat → Nat) (s w fw : Nat) (c : List (Nat × Nat))
    (p : List (Nat × E)) (hw_fw : w % fw = 0) (hfw_s : fw % s = 0) :
    eval ρ (reduce_one s w fw c p) % ((s : Int) - (evalC c : Int)) =
      eval ρ p % ((s : Int) - (evalC c : Int)) := by
  have hfs : s * (fw / s) = fw := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hfw_s)
  have hfsI : (s : Int) * ((fw / s : Nat) : Int) = (fw : Int) := by exact_mod_cast hfs
  simp only [reduce_one, eval_app, eval_mul, eval_constPoly, evalC_map_mul_snd]
  have h1 : eval ρ (split_one w fw p).1 +
      eval ρ (split_one w fw p).2 * ((fw / s * evalC c : Nat) : Int) =
      eval ρ (split_one w fw p).1 +
      (evalC c : Int) * (((fw / s : Nat) : Int) * eval ρ (split_one w fw p).2) := by
    push_cast; grind
  rw [h1, ← reduction_rule, ← Int.mul_assoc, hfsI, eval_split_one ρ w fw p hw_fw]

/-! ## Pre-Scaled Reduced Squaring (`Core.v:306-520`) -/

def divWeights (s : Nat) (p : List (Nat × E)) : List (Nat × E) :=
  p.map fun t => (t.1 / s, t.2)

private theorem eval_divWeights (ρ : Nat → Nat) (s : Nat) (p : List (Nat × E))
    (hmod : ∀ t ∈ p, t.1 % s = 0) :
    (s : Int) * eval ρ (divWeights s p) = eval ρ p := by
  induction p with
  | nil => simp [divWeights]
  | cons t ps ih =>
    simp only [divWeights, List.map_cons, eval_cons] at ih ⊢
    have ht : t.1 % s = 0 := hmod t (List.Mem.head ps)
    have hps : ∀ u ∈ ps, u.1 % s = 0 := fun u hu => hmod u (List.Mem.tail t hu)
    have hdiv : s * (t.1 / s) = t.1 := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero ht)
    have hdivI : (s : Int) * ((t.1 / s : Nat) : Int) = (t.1 : Int) := by exact_mod_cast hdiv
    rw [Int.mul_add, ← Int.mul_assoc, hdivI, ih hps]

private theorem mul_mem_mod {s : Nat} {p q : List (Nat × E)}
    (h : ∀ a ∈ p, ∀ b ∈ q, (a.1 * b.1) % s = 0) :
    ∀ t ∈ mul p q, t.1 % s = 0 := by
  intro t ht
  simp only [mul, List.mem_flatMap, List.mem_map] at ht
  rcases ht with ⟨a, ha, b, hb, rfl⟩
  exact h a ha b hb

/-- Pre-bind `(t, t*c, (t*c)*2, t*2)` for pre-scaled reduced squaring (`Core.v:306`). -/
def letBindForReduceSquare (c : List (Nat × Nat)) (p : List (Nat × E)) :
    List ((Nat × E) × List (Nat × E) × List (Nat × E) × List (Nat × E)) :=
  let cP := constPoly c
  let two := [(1, E.const 2)]
  p.map fun t =>
    let cT := mul [t] cP
    let twoCT := mul cT two
    let twoT := mul [t] two
    (t, cT, twoCT, twoT)

def reduceSquareAux (s : Nat) :
    List ((Nat × E) × List (Nat × E) × List (Nat × E) × List (Nat × E)) → List (Nat × E)
  | [] => []
  | (t, cT, twoCT, twoT) :: ts =>
    let diag :=
      if (t.1 * t.1) % s == 0 then divWeights s (mul [t] cT)
      else mul [t] [t]
    let cross := ts.flatMap fun (t', _, twoCT', twoT') =>
      if (t.1 * t'.1) % s == 0 then
        divWeights s (if t'.1 ≤ t.1 then mul [t'] twoCT else mul [t] twoCT')
      else
        if t'.1 ≤ t.1 then mul [t'] twoT else mul [t] twoT'
    diag ++ cross ++ reduceSquareAux s ts

/-- Pre-scaled reduced squaring (`Core.v:309-332`), matching `fiat_25519_carry_square`. -/
def reduce_square (s : Nat) (c : List (Nat × Nat)) (p : List (Nat × E)) : List (Nat × E) :=
  reduceSquareAux s (letBindForReduceSquare c p)

private theorem eval_cross_step (ρ : Nat → Nat) (s : Nat) (c : List (Nat × Nat))
    (t : Nat × E) (ps : List (Nat × E)) :
    let cP := constPoly c
    let two := [(1, E.const 2)]
    let twoCT := mul (mul [t] cP) two
    let twoT := mul [t] two
    eval ρ ((letBindForReduceSquare c ps).flatMap fun (t', _, twoCT', twoT') =>
      if (t.1 * t'.1) % s == 0 then
        divWeights s (if t'.1 ≤ t.1 then mul [t'] twoCT else mul [t] twoCT')
      else
        if t'.1 ≤ t.1 then mul [t'] twoT else mul [t] twoT') % ((s : Int) - (evalC c : Int)) =
      (2 * ((t.1 : Int) * t.2.eval ρ) * eval ρ ps) % ((s : Int) - (evalC c : Int)) := by
  dsimp only
  induction ps with
  | nil => simp [letBindForReduceSquare]
  | cons t' rest ih =>
    simp only [letBindForReduceSquare, List.map_cons, List.flatMap_cons, eval_app] at ih ⊢
    rw [Int.add_emod, ih, eval_cons]
    have hmul_eq : 2 * ((t.1 : Int) * t.2.eval ρ) * ((t'.1 : Int) * t'.2.eval ρ + eval ρ rest) =
        2 * ((t.1 : Int) * t.2.eval ρ) * ((t'.1 : Int) * t'.2.eval ρ) +
        2 * ((t.1 : Int) * t.2.eval ρ) * eval ρ rest := by grind
    rw [hmul_eq, Int.add_emod (2 * _ * (_ * _))]
    congr 1
    congr 1
    by_cases hmod : (t.1 * t'.1) % s = 0
    · simp only [beq_iff_eq, hmod, ↓reduceIte]
      have hdiv : s * ((t.1 * t'.1) / s) = t.1 * t'.1 :=
        Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hmod)
      have hdivI : (s : Int) * (((t.1 * t'.1) / s : Nat) : Int) = (t.1 : Int) * (t'.1 : Int) := by
        exact_mod_cast hdiv
      have hterm : ∀ (p0 : List (Nat × E)),
          (∀ u ∈ p0, u.1 % s = 0) →
          eval ρ p0 = (t.1 : Int) * (t'.1 : Int) * (evalC c : Int) * 2 * t.2.eval ρ * t'.2.eval ρ →
          eval ρ (divWeights s p0) % ((s : Int) - (evalC c : Int)) =
            (2 * ((t.1 : Int) * t.2.eval ρ) * ((t'.1 : Int) * t'.2.eval ρ)) %
              ((s : Int) - (evalC c : Int)) := by
        intro p0 hp0 hev
        have hdw := eval_divWeights ρ s p0 hp0
        rw [hev] at hdw
        by_cases hs0 : s = 0
        · subst hs0
          simp only [Nat.mod_zero, Nat.mul_eq_zero] at hmod
          have h0 : (t.1 : Int) * (t'.1 : Int) = 0 := by rcases hmod with h | h <;> simp [h]
          have hdiv0 : eval ρ (divWeights 0 p0) = 0 := by
            clear hp0 hev hdw
            induction p0 with
            | nil => rfl
            | cons u us ihu =>
              simp only [divWeights, List.map_cons, eval_cons, Nat.div_zero, Int.natCast_zero,
                Int.zero_mul, Int.zero_add] at ihu ⊢
              exact ihu
          rw [hdiv0]
          have hr : 2 * ((t.1 : Int) * t.2.eval ρ) * ((t'.1 : Int) * t'.2.eval ρ) = 0 := by
            have : (t.1 : Int) * t.2.eval ρ * ((t'.1 : Int) * t'.2.eval ρ) =
                ((t.1 : Int) * (t'.1 : Int)) * (t.2.eval ρ * t'.2.eval ρ) := by grind
            grind
          rw [hr]
        · have hsI : (s : Int) ≠ 0 := by omega
          have hq : eval ρ (divWeights s p0) =
              (evalC c : Int) * (((t.1 * t'.1) / s : Nat) : Int) * 2 *
                t.2.eval ρ * t'.2.eval ρ := by
            apply Int.eq_of_mul_eq_mul_left hsI
            rw [hdw]
            have : (s : Int) * ((evalC c : Int) * (((t.1 * t'.1) / s : Nat) : Int) * 2 *
                t.2.eval ρ * t'.2.eval ρ) =
                ((s : Int) * (((t.1 * t'.1) / s : Nat) : Int)) * (evalC c : Int) * 2 *
                t.2.eval ρ * t'.2.eval ρ := by grind
            rw [this, hdivI]
          rw [hq]
          have hL :
              (evalC c : Int) * (((t.1 * t'.1) / s : Nat) : Int) * 2 *
                t.2.eval ρ * t'.2.eval ρ =
              (evalC c : Int) * ((((t.1 * t'.1) / s : Nat) : Int) * 2 *
                t.2.eval ρ * t'.2.eval ρ) := by
            grind
          have hR : 2 * ((t.1 : Int) * t.2.eval ρ) * ((t'.1 : Int) * t'.2.eval ρ) =
              (s : Int) * ((((t.1 * t'.1) / s : Nat) : Int) * 2 * t.2.eval ρ * t'.2.eval ρ) := by
            have : (s : Int) * ((((t.1 * t'.1) / s : Nat) : Int) * 2 *
                t.2.eval ρ * t'.2.eval ρ) =
                ((s : Int) * (((t.1 * t'.1) / s : Nat) : Int)) *
                  (2 * t.2.eval ρ * t'.2.eval ρ) := by
              grind
            rw [this, hdivI]; grind
          rw [hL, hR, reduction_rule']
      split
      · refine hterm _ ?_ ?_
        · intro u hu
          simp only [mul, constPoly, List.mem_flatMap, List.mem_map, List.mem_singleton] at hu
          rcases hu with ⟨a, ha, b, ⟨d, ⟨e1, he1, f1, _, rfl⟩, g1, hg1, rfl⟩, rfl⟩
          rw [ha, he1, hg1]
          have hdvd : s ∣ t.1 * t'.1 := Nat.dvd_of_mod_eq_zero hmod
          have : t'.1 * (t.1 * f1.1 * 1) = (t.1 * t'.1) * f1.1 := by grind
          rw [this]
          exact Nat.mod_eq_zero_of_dvd (Nat.dvd_trans hdvd (Nat.dvd_mul_right _ _))
        · simp only [eval_mul, eval_cons, eval_nil, eval_constPoly, E.eval, Int.add_zero]
          grind
      · refine hterm _ ?_ ?_
        · intro u hu
          simp only [mul, constPoly, List.mem_flatMap, List.mem_map, List.mem_singleton] at hu
          rcases hu with ⟨a, ha, b, ⟨d, ⟨e1, he1, f1, _, rfl⟩, g1, hg1, rfl⟩, rfl⟩
          rw [ha, he1, hg1]
          have hdvd : s ∣ t.1 * t'.1 := Nat.dvd_of_mod_eq_zero hmod
          have : t.1 * (t'.1 * f1.1 * 1) = (t.1 * t'.1) * f1.1 := by grind
          rw [this]
          exact Nat.mod_eq_zero_of_dvd (Nat.dvd_trans hdvd (Nat.dvd_mul_right _ _))
        · simp only [eval_mul, eval_cons, eval_nil, eval_constPoly, E.eval, Int.add_zero]
          grind
    · simp only [beq_iff_eq, hmod, ↓reduceIte]
      split <;> (simp only [eval_mul, eval_cons, eval_nil, E.eval, Int.add_zero]; congr 1; grind)

theorem eval_reduce_square (ρ : Nat → Nat) (s : Nat) (c : List (Nat × Nat))
    (p : List (Nat × E)) (_hs : s ≠ 0) :
    eval ρ (reduce_square s c p) % ((s : Int) - (evalC c : Int)) =
      (eval ρ p * eval ρ p) % ((s : Int) - (evalC c : Int)) := by
  unfold reduce_square
  induction p with
  | nil => simp [letBindForReduceSquare, reduceSquareAux]
  | cons t ps ih =>
    have hcons : letBindForReduceSquare c (t :: ps) =
        (t, mul [t] (constPoly c), mul (mul [t] (constPoly c)) [(1, E.const 2)],
         mul [t] [(1, E.const 2)]) :: letBindForReduceSquare c ps := rfl
    rw [hcons]
    simp only [reduceSquareAux, eval_app]
    have hstep := eval_cross_step ρ s c t ps
    have hdiag :
        eval ρ (if (t.1 * t.1) % s == 0
          then divWeights s (mul [t] (mul [t] (constPoly c)))
          else mul [t] [t]) % ((s : Int) - (evalC c : Int)) =
        (((t.1 : Int) * t.2.eval ρ) * ((t.1 : Int) * t.2.eval ρ)) %
          ((s : Int) - (evalC c : Int)) := by
      by_cases hmod : (t.1 * t.1) % s = 0
      · simp only [beq_iff_eq, hmod, ↓reduceIte]
        have hm : ∀ u ∈ mul [t] (mul [t] (constPoly c)), u.1 % s = 0 := by
          intro u hu
          simp only [mul, constPoly, List.mem_flatMap, List.mem_map, List.mem_singleton] at hu
          rcases hu with ⟨a, ha, b, ⟨d, hd, f1, _, rfl⟩, rfl⟩
          rw [ha, hd]
          have hdvd : s ∣ t.1 * t.1 := Nat.dvd_of_mod_eq_zero hmod
          have : t.1 * (t.1 * f1.1) = (t.1 * t.1) * f1.1 := by grind
          rw [this]
          exact Nat.mod_eq_zero_of_dvd (Nat.dvd_trans hdvd (Nat.dvd_mul_right _ _))
        have hdw := eval_divWeights ρ s _ hm
        simp only [eval_mul, eval_cons, eval_nil, eval_constPoly, Int.add_zero] at hdw
        have hdiv : s * ((t.1 * t.1) / s) = t.1 * t.1 :=
          Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hmod)
        have hdivI : (s : Int) * (((t.1 * t.1) / s : Nat) : Int) = (t.1 : Int) * (t.1 : Int) := by
          exact_mod_cast hdiv
        have hsI : (s : Int) ≠ 0 := by omega
        have hq : eval ρ (divWeights s (mul [t] (mul [t] (constPoly c)))) =
            (evalC c : Int) * ((((t.1 * t.1) / s : Nat) : Int) * (t.2.eval ρ * t.2.eval ρ)) := by
          apply Int.eq_of_mul_eq_mul_left hsI
          rw [hdw]
          have : (s : Int) * ((evalC c : Int) * ((((t.1 * t.1) / s : Nat) : Int) *
              (t.2.eval ρ * t.2.eval ρ))) =
              ((s : Int) * (((t.1 * t.1) / s : Nat) : Int)) * (evalC c : Int) *
              (t.2.eval ρ * t.2.eval ρ) := by grind
          rw [this, hdivI]; grind
        rw [hq]
        have hR : ((t.1 : Int) * t.2.eval ρ) * ((t.1 : Int) * t.2.eval ρ) =
            (s : Int) * ((((t.1 * t.1) / s : Nat) : Int) * (t.2.eval ρ * t.2.eval ρ)) := by
          have : (s : Int) * ((((t.1 * t.1) / s : Nat) : Int) * (t.2.eval ρ * t.2.eval ρ)) =
              ((s : Int) * (((t.1 * t.1) / s : Nat) : Int)) * (t.2.eval ρ * t.2.eval ρ) := by
            grind
          rw [this, hdivI]; grind
        rw [hR, reduction_rule']
      · simp only [beq_iff_eq, hmod, ↓reduceIte, eval_mul, eval_cons, eval_nil, Int.add_zero]
    dsimp only at hstep
    rw [Int.add_emod, Int.add_emod (eval ρ _), hdiag, hstep, ih]
    simp only [← Int.add_emod]
    congr 1
    rw [eval_cons]
    grind

/-! ## Deduplicating Weights (`Core.v:531-581`) -/

/-- Sum all coefficients in `p` whose weight equals `d`. -/
def valueAtWeight (p : List (Nat × E)) (d : Nat) : E :=
  (p.filter fun t => t.1 == d).foldr (fun t acc => E.mkAdd t.2 acc) (E.const 0)

theorem eval_valueAtWeight (ρ : Nat → Nat) (p : List (Nat × E)) (d : Nat) :
    (d : Int) * (valueAtWeight p d).eval ρ = eval ρ (p.filter fun t => t.1 == d) := by
  induction p with
  | nil => simp [valueAtWeight, E.eval]
  | cons t ps ih =>
    simp only [valueAtWeight, List.filter_cons] at ih ⊢
    by_cases h : t.1 = d
    · simp only [beq_iff_eq, h, ↓reduceIte, List.foldr_cons, E.eval_mkAdd, eval_cons]
      rw [Int.mul_add, ih]
    · simp only [beq_iff_eq, h, ↓reduceIte]
      exact ih

def dedupNats : List Nat → List Nat
  | [] => []
  | x :: xs =>
    let rest := dedupNats xs
    if rest.contains x then rest else x :: rest

/-- Combine terms with identical weights into single summed terms. -/
def dedupWeights (p : List (Nat × E)) : List (Nat × E) :=
  (dedupNats (p.map Prod.fst)).map fun d => (d, valueAtWeight p d)

/-! ## Carry & Borrow (`Core.v:583-637`) -/

/-- Non-recursive 7-step binary-search base-2 logarithm for `n < 2^128` (zero recursion depth). -/
def natLog2Fast (n : Nat) : Nat :=
  let p1 := if 2 ^ 64 ≤ n then (n / 2 ^ 64, 64) else (n, 0)
  let p2 := if 2 ^ 32 ≤ p1.1 then (p1.1 / 2 ^ 32, p1.2 + 32) else p1
  let p3 := if 2 ^ 16 ≤ p2.1 then (p2.1 / 2 ^ 16, p2.2 + 16) else p2
  let p4 := if 2 ^ 8  ≤ p3.1 then (p3.1 / 2 ^ 8,  p3.2 + 8)  else p3
  let p5 := if 2 ^ 4  ≤ p4.1 then (p4.1 / 2 ^ 4,  p4.2 + 4)  else p4
  let p6 := if 2 ^ 2  ≤ p5.1 then (p5.1 / 2 ^ 2,  p5.2 + 2)  else p5
  if 2 ≤ p6.1 then p6.2 + 1 else p6.2

/-- Split a term of weight `w` by radix `fw = 2^k` into `(w * fw, shr v k)` and `(w, low v k)`. -/
def carryterm (w fw : Nat) (t : Nat × E) : List (Nat × E) :=
  if t.1 == w then
    let k := natLog2Fast fw
    if 2 ^ k == fw then
      [(w * fw, E.shr t.2 k), (w, E.low t.2 k)]
    else [t]
  else [t]

theorem eval_carryterm (ρ : Nat → Nat) (w fw : Nat) (t : Nat × E) :
    eval ρ (carryterm w fw t) = eval ρ [t] := by
  simp only [carryterm]
  by_cases hw : t.1 = w
  · simp only [beq_iff_eq, hw, ↓reduceIte]
    by_cases hpow : 2 ^ natLog2Fast fw = fw
    · simp only [hpow, ↓reduceIte, eval_cons, eval_nil, Int.add_zero]
      have hdm := E.eval_shr_add_low ρ t.2 (natLog2Fast fw)
      rw [hpow] at hdm
      push_cast
      rw [Int.mul_assoc, ← Int.mul_add, hdm, hw]
    · simp only [hpow, ↓reduceIte]
  · simp only [beq_iff_eq, hw, ↓reduceIte]

/-- Carry all terms of weight `w` by radix `fw`. -/
def carry (w fw : Nat) (p : List (Nat × E)) : List (Nat × E) :=
  p.flatMap (carryterm w fw)

theorem eval_carry (ρ : Nat → Nat) (w fw : Nat) (p : List (Nat × E))
    (_hfw : fw ≠ 0) (_hw : w ≠ 0) :
    eval ρ (carry w fw p) = eval ρ p := by
  induction p with
  | nil => simp [carry]
  | cons t ps ih =>
    simp only [carry, List.flatMap_cons] at ih ⊢
    rw [eval_app, eval_carryterm, ih, eval_cons, eval_cons, eval_nil, Int.add_zero]

/-- Borrow a term of weight `w` down by factor `fw` (`w % fw = 0`). -/
def borrowterm (w fw : Nat) (t : Nat × E) : List (Nat × E) :=
  if t.1 == w then [(w / fw, E.mkMul t.2 (E.const fw))] else [t]

theorem eval_borrowterm (ρ : Nat → Nat) (w fw : Nat) (t : Nat × E) (hw_fw : w % fw = 0) :
    eval ρ (borrowterm w fw t) = eval ρ [t] := by
  simp only [borrowterm]
  by_cases hw : t.1 = w
  · simp only [beq_iff_eq, hw, ↓reduceIte, eval_cons, eval_nil, Int.add_zero, E.eval_mkMul, E.eval]
    have hdiv : (w / fw) * fw = w := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hw_fw)
    have hdivI : ((w / fw : Nat) : Int) * (fw : Int) = (w : Int) := by exact_mod_cast hdiv
    grind
  · simp only [beq_iff_eq, hw, ↓reduceIte]

/-- Borrow all terms of weight `w` down by factor `fw` (`w % fw = 0`). -/
def borrow (w fw : Nat) (p : List (Nat × E)) : List (Nat × E) :=
  p.flatMap (borrowterm w fw)

theorem eval_borrow (ρ : Nat → Nat) (w fw : Nat) (p : List (Nat × E)) (hw_fw : w % fw = 0) :
    eval ρ (borrow w fw p) = eval ρ p := by
  induction p with
  | nil => simp [borrow]
  | cons t ps ih =>
    simp only [borrow, List.flatMap_cons] at ih ⊢
    rw [eval_app, eval_borrowterm ρ w fw t hw_fw, ih, eval_cons, eval_cons, eval_nil, Int.add_zero]

end LeanQbe.T.Examples.FiatCrypto.Core.Assoc
