/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Init.Data.Rat.Basic
public import Init.Data.Rat.Lemmas
import Init.Grind

/-!
# `NumOpt.Spec.RatKit`: Zero-Mathlib `Rat` Vector, Sum, Clamping, and Soft-Thresholding Toolkit

Pure `Init`-only (`<= std3`, zero Mathlib, `0/17` firewall) algebraic helpers over `Rat` for
verified numeric optimization (`BWEN`, `ELITIST_L12`, `GROUP_SGL_L2`, IEEE-754 `binary64` rounding,
Fenchel duality, Gap-Safe screening, and finite-precision convergence bounds).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Spec

/-! ## 1. Scalar `Rat` Order, Square, Division, and Absolute Value Lemmas -/

@[expose] public def ratSq (x : Rat) : Rat := x * x

@[expose] public def ratPosPart (x : Rat) : Rat := if 0 ≤ x then x else 0

@[expose] public def ratNegPart (x : Rat) : Rat := if x ≤ 0 then -x else 0

@[expose] public def ratClamp (lo hi x : Rat) : Rat :=
  if x < lo then lo else if hi < x then hi else x

@[expose] public def ratSoftAsym (lamPos lamNeg v : Rat) : Rat :=
  if lamPos < v then v - lamPos
  else if v < -lamNeg then v + lamNeg
  else 0

@[expose] public def ratSoft (lam v : Rat) : Rat :=
  ratSoftAsym lam lam v

public section

theorem ratSq_nonneg (x : Rat) : 0 ≤ ratSq x := by
  unfold ratSq
  rcases Rat.le_total (a := 0) (b := x) with h | h
  · exact Rat.mul_nonneg h h
  · have hneg : 0 ≤ -x := by grind
    have hm := Rat.mul_nonneg hneg hneg
    have heq : (-x) * (-x) = x * x := by grind
    rwa [heq] at hm

theorem ratSq_eq_zero_iff (x : Rat) : ratSq x = 0 ↔ x = 0 := by
  unfold ratSq
  constructor
  · intro h
    by_cases hx : x = 0
    · exact hx
    · have : (x * x) / x = 0 / x := congrArg (· / x) h
      have h1 : (x * x) / x = x := by grind
      have h2 : (0 : Rat) / x = 0 := by grind
      grind
  · intro h; subst h; grind

theorem rat_mul_pos {a b : Rat} (ha : 0 < a) (hb : 0 < b) : 0 < a * b := by
  have hnn : 0 ≤ a * b := Rat.mul_nonneg (Rat.le_of_lt ha) (Rat.le_of_lt hb)
  have hne : a * b ≠ 0 := by
    intro h
    have : (a * b) / a = 0 / a := congrArg (· / a) h
    have h1 : (a * b) / a = b := by grind
    have h2 : (0 : Rat) / a = 0 := by grind
    grind
  grind

theorem rat_div_nonneg {a b : Rat} (ha : 0 ≤ a) (hb : 0 < b) : 0 ≤ a / b := by
  have hinv : 0 ≤ b⁻¹ := by
    rcases Rat.le_total (a := 0) (b := b⁻¹) with h | h
    · exact h
    · have hm := Rat.mul_le_mul_of_nonneg_left h (Rat.le_of_lt hb)
      have h1 : b * b⁻¹ = 1 := by grind
      have h2 : b * 0 = 0 := by grind
      grind
  rw [Rat.div_def]
  exact Rat.mul_nonneg ha hinv

theorem rat_div_pos {a b : Rat} (ha : 0 < a) (hb : 0 < b) : 0 < a / b := by
  have hnn := rat_div_nonneg (Rat.le_of_lt ha) hb
  have hne : a / b ≠ 0 := by
    intro h
    have : (a / b) * b = 0 * b := congrArg (· * b) h
    have h1 : (a / b) * b = a := by grind
    have h2 : (0 : Rat) * b = 0 := by grind
    grind
  grind

theorem rat_div_le_iff {a b c : Rat} (hb : 0 < b) : a / b ≤ c ↔ a ≤ c * b := by
  constructor
  · intro h
    have hm := Rat.mul_le_mul_of_nonneg_right h (Rat.le_of_lt hb)
    have heq : a / b * b = a := by grind
    rwa [heq] at hm
  · intro h
    have hinv : 0 < 1 / b := rat_div_pos (by decide) hb
    have hm := Rat.mul_le_mul_of_nonneg_right h (Rat.le_of_lt hinv)
    have h1 : a * (1 / b) = a / b := by grind
    have h2 : c * b * (1 / b) = c := by grind
    rw [h1, h2] at hm
    exact hm

theorem rat_le_div_iff {a b c : Rat} (hb : 0 < b) : c ≤ a / b ↔ c * b ≤ a := by
  constructor
  · intro h
    have hm := Rat.mul_le_mul_of_nonneg_right h (Rat.le_of_lt hb)
    have heq : a / b * b = a := by grind
    rwa [heq] at hm
  · intro h
    have hinv : 0 < 1 / b := rat_div_pos (by decide) hb
    have hm := Rat.mul_le_mul_of_nonneg_right h (Rat.le_of_lt hinv)
    have h1 : c * b * (1 / b) = c := by grind
    have h2 : a * (1 / b) = a / b := by grind
    rw [h1, h2] at hm
    exact hm

theorem rat_div_le_div_of_nonneg_right {a b c : Rat} (hab : a ≤ b) (hc : 0 < c) :
    a / c ≤ b / c := by
  rw [rat_div_le_iff hc]
  have heq : b / c * c = b := by grind
  rw [heq]; exact hab

theorem rat_one_div_le_one_div {a b : Rat} (ha : 0 < a) (hab : a ≤ b) :
    1 / b ≤ 1 / a := by
  have hb : 0 < b := by grind
  rw [rat_div_le_iff hb]
  have h := (rat_le_div_iff ha).2 (by grind : 1 * a ≤ b)
  have heq : (1 / a) * b = b / a := by grind
  rw [heq]; exact h

theorem rat_one_div_lt_one_div {a b : Rat} (ha : 0 < a) (hab : a < b) :
    1 / b < 1 / a := by
  have hle := rat_one_div_le_one_div ha (Rat.le_of_lt hab)
  have hne : 1 / b ≠ 1 / a := by
    intro heq
    have hb : 0 < b := by grind
    have h1 : (1 / b) * (a * b) = (1 / a) * (a * b) := congrArg (· * (a * b)) heq
    have ha1 : (1 / b) * (a * b) = a := by grind
    have hb1 : (1 / a) * (a * b) = b := by grind
    grind
  grind

theorem rat_abs_eq (x : Rat) : x.abs = if 0 ≤ x then x else -x := by
  unfold Rat.abs
  by_cases h : x < 0
  · have h1 : ¬(0 ≤ x) := by grind
    simp [h1]
  · have h1 : 0 ≤ x := by grind
    simp [h1]

theorem rat_abs_nonneg (x : Rat) : 0 ≤ x.abs := by
  rw [rat_abs_eq]; split <;> grind

theorem rat_le_abs (x : Rat) : x ≤ x.abs := by
  rw [rat_abs_eq]; split <;> grind

theorem rat_neg_le_abs (x : Rat) : -x ≤ x.abs := by
  rw [rat_abs_eq]; split <;> grind

theorem rat_abs_le_iff {x b : Rat} : x.abs ≤ b ↔ -b ≤ x ∧ x ≤ b := by
  rw [rat_abs_eq]; split <;> grind

theorem rat_abs_neg (x : Rat) : (-x).abs = x.abs := by
  rw [rat_abs_eq, rat_abs_eq]; split <;> split <;> grind

theorem rat_abs_add_le (x y : Rat) : (x + y).abs ≤ x.abs + y.abs := by
  rw [rat_abs_le_iff]
  have hx1 := rat_le_abs x; have hx2 := rat_neg_le_abs x
  have hy1 := rat_le_abs y; have hy2 := rat_neg_le_abs y
  grind

theorem rat_abs_sub_abs_le (x y : Rat) : (x.abs - y.abs).abs ≤ (x - y).abs := by
  rw [rat_abs_le_iff]
  have h1 := rat_abs_add_le (x - y) y
  have h2 := rat_abs_add_le (y - x) x
  have he1 : x - y + y = x := by grind
  have he2 : y - x + x = y := by grind
  have hneg : (y - x).abs = (x - y).abs := by
    have : y - x = -(x - y) := by grind
    rw [this, rat_abs_neg]
  rw [he1] at h1; rw [he2, hneg] at h2
  grind

theorem rat_abs_mul (x y : Rat) : (x * y).abs = x.abs * y.abs := by
  rw [rat_abs_eq, rat_abs_eq, rat_abs_eq]
  by_cases hx : 0 ≤ x <;> by_cases hy : 0 ≤ y
  · have hxy : 0 ≤ x * y := Rat.mul_nonneg hx hy
    simp [hx, hy, hxy]
  · have hny : 0 ≤ -y := by grind
    have hxy : x * y ≤ 0 := by
      have hm := Rat.mul_nonneg hx hny
      have : x * (-y) = -(x * y) := by grind
      grind
    by_cases h0 : 0 ≤ x * y
    · have : x * y = 0 := by grind
      simp [hx, hy, h0]; grind
    · simp [hx, hy, h0]; grind
  · have hnx : 0 ≤ -x := by grind
    have hxy : x * y ≤ 0 := by
      have hm := Rat.mul_nonneg hnx hy
      have : (-x) * y = -(x * y) := by grind
      grind
    by_cases h0 : 0 ≤ x * y
    · have : x * y = 0 := by grind
      simp [hx, hy, h0]; grind
    · simp [hx, hy, h0]; grind
  · have hnx : 0 ≤ -x := by grind
    have hny : 0 ≤ -y := by grind
    have hxy : 0 ≤ x * y := by
      have hm := Rat.mul_nonneg hnx hny
      have : (-x) * (-y) = x * y := by grind
      rwa [this] at hm
    simp [hx, hy, hxy]; grind

theorem rat_abs_sq (x : Rat) : ratSq x.abs = ratSq x := by
  unfold ratSq; rw [← rat_abs_mul, rat_abs_eq]
  have h := ratSq_nonneg x
  unfold ratSq at h; simp [h]

theorem rat_two_mul_le_sq_add_sq (a b : Rat) : 2 * a * b ≤ ratSq a + ratSq b := by
  have h := ratSq_nonneg (a - b)
  unfold ratSq at h ⊢; grind

theorem rat_sq_add_le_two_mul (a b : Rat) : ratSq (a + b) ≤ 2 * ratSq a + 2 * ratSq b := by
  have h := ratSq_nonneg (a - b)
  unfold ratSq at h ⊢; grind

theorem rat_sq_le_sq_of_abs_le {a b : Rat} (h : a.abs ≤ b.abs) : ratSq a ≤ ratSq b := by
  rw [← rat_abs_sq a, ← rat_abs_sq b]; unfold ratSq
  have ha := rat_abs_nonneg a; have hb := rat_abs_nonneg b
  have h1 := Rat.mul_le_mul_of_nonneg_left h ha
  have h2 := Rat.mul_le_mul_of_nonneg_right h hb
  grind

theorem rat_posPart_sub_negPart (x : Rat) : ratPosPart x - ratNegPart x = x := by
  unfold ratPosPart ratNegPart; split <;> split <;> grind

theorem rat_posPart_add_negPart (x : Rat) : ratPosPart x + ratNegPart x = x.abs := by
  unfold ratPosPart ratNegPart; rw [rat_abs_eq]; split <;> split <;> grind

theorem rat_posPart_nonneg (x : Rat) : 0 ≤ ratPosPart x := by
  unfold ratPosPart; split <;> grind

theorem rat_negPart_nonneg (x : Rat) : 0 ≤ ratNegPart x := by
  unfold ratNegPart; split <;> grind

theorem ratClamp_mem {lo hi x : Rat} (h : lo ≤ hi) :
    lo ≤ ratClamp lo hi x ∧ ratClamp lo hi x ≤ hi := by
  unfold ratClamp
  by_cases h1 : x < lo
  · simp [h1]; grind
  · by_cases h2 : hi < x
    · simp [h1, h2]; grind
    · simp [h1, h2]; grind

theorem ratClamp_eq_self {lo hi x : Rat} (hlo : lo ≤ x) (hhi : x ≤ hi) :
    ratClamp lo hi x = x := by
  unfold ratClamp
  have h1 : ¬(x < lo) := by grind
  have h2 : ¬(hi < x) := by grind
  simp [h1, h2]

theorem ratClamp_nonexpansive {lo hi x y : Rat} (h : lo ≤ hi) :
    (ratClamp lo hi x - ratClamp lo hi y).abs ≤ (x - y).abs := by
  unfold ratClamp
  by_cases hx1 : x < lo <;> by_cases hx2 : hi < x <;>
    by_cases hy1 : y < lo <;> by_cases hy2 : hi < y <;>
    simp only [hx1, hx2, hy1, hy2, ↓reduceIte, rat_abs_eq] <;>
    (split <;> try split) <;> grind

/-! ## 2. Finite-Index `Rat` Sums, Vectors, Inner Products, and Cauchy–Schwarz -/

public abbrev RVec (n : Nat) := Fin n → Rat

@[expose] public def finSum {n : Nat} (f : Fin n → Rat) : Rat :=
  (List.finRange n).foldl (fun acc i => acc + f i) 0

@[expose] public def setCoord {n : Nat} (v : RVec n) (j : Fin n) (val : Rat) : RVec n :=
  fun i => if i = j then val else v i

@[expose] public def vecAdd {n : Nat} (u v : RVec n) : RVec n := fun i => u i + v i

@[expose] public def vecSub {n : Nat} (u v : RVec n) : RVec n := fun i => u i - v i

@[expose] public def vecScale {n : Nat} (a : Rat) (u : RVec n) : RVec n := fun i => a * u i

@[expose] public def dot {n : Nat} (u v : RVec n) : Rat := finSum fun i => u i * v i

@[expose] public def normSq {n : Nat} (u : RVec n) : Rat := finSum fun i => ratSq (u i)

@[expose] public def l1Norm {n : Nat} (u : RVec n) : Rat := finSum fun i => (u i).abs

private theorem foldl_add_shift {α : Type} (l : List α) (f : α → Rat) (init : Rat) :
    l.foldl (fun acc x => acc + f x) init = init + l.foldl (fun acc x => acc + f x) 0 := by
  induction l generalizing init with
  | nil => grind
  | cons a t ih =>
    simp only [List.foldl_cons]
    rw [ih (init + f a), ih (0 + f a)]
    grind

private theorem foldl_add_congr {α : Type} (l : List α) (f g : α → Rat)
    (h : ∀ x ∈ l, f x = g x) :
    l.foldl (fun acc x => acc + f x) 0 = l.foldl (fun acc x => acc + g x) 0 := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.foldl_cons]
    rw [foldl_add_shift t f, foldl_add_shift t g, h a List.mem_cons_self,
      ih (fun x hx => h x (List.mem_cons_of_mem a hx))]

private theorem foldl_add_le {α : Type} (l : List α) (f g : α → Rat)
    (h : ∀ x ∈ l, f x ≤ g x) :
    l.foldl (fun acc x => acc + f x) 0 ≤ l.foldl (fun acc x => acc + g x) 0 := by
  induction l with
  | nil => exact Rat.le_refl
  | cons a t ih =>
    simp only [List.foldl_cons]
    rw [foldl_add_shift t f, foldl_add_shift t g]
    have ha := h a List.mem_cons_self
    have ht := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
    grind

private theorem foldl_add_add {α : Type} (l : List α) (f g : α → Rat) :
    l.foldl (fun acc x => acc + (f x + g x)) 0 =
      l.foldl (fun acc x => acc + f x) 0 + l.foldl (fun acc x => acc + g x) 0 := by
  induction l with
  | nil => simp only [List.foldl_nil]; grind
  | cons a t ih =>
    simp only [List.foldl_cons]
    rw [foldl_add_shift t (fun x => f x + g x), foldl_add_shift t f, foldl_add_shift t g, ih]
    grind

private theorem foldl_add_mul_left {α : Type} (l : List α) (c : Rat) (f : α → Rat) :
    l.foldl (fun acc x => acc + c * f x) 0 = c * l.foldl (fun acc x => acc + f x) 0 := by
  induction l with
  | nil => grind
  | cons a t ih =>
    simp only [List.foldl_cons]
    rw [foldl_add_shift t (fun x => c * f x), foldl_add_shift t f, ih]
    grind

private theorem foldl_add_zero {α : Type} (l : List α) :
    l.foldl (fun acc (_ : α) => acc + (0 : Rat)) 0 = 0 := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [List.foldl_cons]; rw [foldl_add_shift, ih]; grind

private theorem foldl_add_const {α : Type} (l : List α) (c : Rat) :
    l.foldl (fun acc (_ : α) => acc + c) 0 = (l.length : Rat) * c := by
  induction l with
  | nil => simp only [List.foldl_nil, List.length_nil]; change (0 : Rat) = (0 : Rat) * c; grind
  | cons a t ih =>
    simp only [List.foldl_cons, List.length_cons]
    rw [foldl_add_shift, ih]
    have hc : ((t.length + 1 : Nat) : Rat) = (t.length : Rat) + 1 := by
      simp [Rat.natCast_add]
    rw [hc]; grind

private theorem foldl_add_ite_eq {α : Type} [DecidableEq α] (l : List α) (j : α)
    (hnodup : l.Nodup) (v : Rat) :
    l.foldl (fun acc x => acc + if x = j then v else 0) 0 = if j ∈ l then v else 0 := by
  induction l with
  | nil => simp only [List.foldl_nil]; grind
  | cons a t ih =>
    simp only [List.foldl_cons, List.mem_cons]
    rw [foldl_add_shift]
    have hcons := List.nodup_cons.mp hnodup
    rw [ih hcons.2]
    by_cases haj : a = j
    · subst haj
      have hnt : a ∉ t := hcons.1
      simp only [↓reduceIte, hnt]; grind
    · have hne : j ≠ a := fun h => haj h.symm
      simp only [haj, hne, ↓reduceIte, false_or]; grind

public theorem finSum_congr {n : Nat} {f g : Fin n → Rat} (h : ∀ i, f i = g i) :
    finSum f = finSum g :=
  foldl_add_congr (List.finRange n) f g (fun x _ => h x)

public theorem finSum_le {n : Nat} {f g : Fin n → Rat} (h : ∀ i, f i ≤ g i) :
    finSum f ≤ finSum g :=
  foldl_add_le (List.finRange n) f g (fun x _ => h x)

public theorem finSum_nonneg {n : Nat} {f : Fin n → Rat} (h : ∀ i, 0 ≤ f i) :
    0 ≤ finSum f := by
  have hz : finSum (fun (_ : Fin n) => (0 : Rat)) = 0 := foldl_add_zero (List.finRange n)
  rw [← hz]; exact finSum_le h

public theorem finSum_add {n : Nat} (f g : Fin n → Rat) :
    finSum (fun i => f i + g i) = finSum f + finSum g :=
  foldl_add_add (List.finRange n) f g

public theorem finSum_mul_left {n : Nat} (c : Rat) (f : Fin n → Rat) :
    finSum (fun i => c * f i) = c * finSum f :=
  foldl_add_mul_left (List.finRange n) c f

public theorem finSum_sub {n : Nat} (f g : Fin n → Rat) :
    finSum (fun i => f i - g i) = finSum f - finSum g := by
  have h1 : finSum (fun i => f i - g i) = finSum (fun i => f i + (-1) * g i) :=
    finSum_congr fun i => by grind
  rw [h1, finSum_add, finSum_mul_left]
  grind

public theorem finSum_zero {n : Nat} : finSum (fun (_ : Fin n) => (0 : Rat)) = 0 :=
  foldl_add_zero (List.finRange n)

public theorem finSum_const {n : Nat} (c : Rat) :
    finSum (fun (_ : Fin n) => c) = (n : Rat) * c := by
  unfold finSum; rw [foldl_add_const, List.length_finRange]

public theorem finSum_ite_eq {n : Nat} (j : Fin n) (v : Rat) :
    finSum (fun i => if i = j then v else 0) = v := by
  unfold finSum
  rw [foldl_add_ite_eq (List.finRange n) j (List.nodup_finRange n) v]
  simp [List.mem_finRange]

public theorem finSum_setCoord_diff {n : Nat} (f : Rat → Rat) (v : RVec n) (j : Fin n) (val : Rat) :
    finSum (fun i => f (setCoord v j val i)) - finSum (fun i => f (v i)) =
      f val - f (v j) := by
  rw [← finSum_sub]
  have hc : finSum (fun i => f (setCoord v j val i) - f (v i)) =
      finSum (fun i => if i = j then f val - f (v j) else 0) :=
    finSum_congr fun i => by
      unfold setCoord
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij]; grind
  rw [hc, finSum_ite_eq]

public theorem finSum_le_of_nonneg_single {n : Nat} {f : Fin n → Rat} (h : ∀ i, 0 ≤ f i)
    (j : Fin n) : f j ≤ finSum f := by
  have hs := finSum_ite_eq j (f j)
  rw [← hs]
  exact finSum_le fun i => by
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, h i]

public theorem normSq_nonneg {n : Nat} (u : RVec n) : 0 ≤ normSq u :=
  finSum_nonneg fun i => ratSq_nonneg (u i)

public theorem dot_comm {n : Nat} (u v : RVec n) : dot u v = dot v u :=
  finSum_congr fun i => by grind

public theorem dot_self {n : Nat} (u : RVec n) : dot u u = normSq u :=
  finSum_congr fun _ => rfl

/-- Exact Cauchy–Schwarz inequality over `Rat` (`(uᵀv)² ≤ ‖u‖₂² · ‖v‖₂²`), zero Mathlib. -/
public theorem cauchy_schwarz_sq {n : Nat} (u v : RVec n) :
    ratSq (dot u v) ≤ normSq u * normSq v := by
  by_cases hu : normSq u = 0
  · have hzero : ∀ i : Fin n, u i = 0 := by
      intro i
      have hle : ratSq (u i) ≤ normSq u :=
        finSum_le_of_nonneg_single (fun k => ratSq_nonneg (u k)) i
      have hnn := ratSq_nonneg (u i)
      have h0 : ratSq (u i) = 0 := by grind
      exact (ratSq_eq_zero_iff (u i)).mp h0
    have hdot : dot u v = 0 := by
      unfold dot
      rw [finSum_congr (g := fun _ => (0 : Rat)) (fun i => by rw [hzero i]; grind), finSum_zero]
    rw [hdot, hu]; unfold ratSq; grind
  · have hupos : 0 < normSq u := by
      have hnn := normSq_nonneg u; grind
    let t : Rat := dot u v / normSq u
    have hnn : 0 ≤ normSq (vecSub v (vecScale t u)) := normSq_nonneg _
    have hexp : normSq (vecSub v (vecScale t u)) =
        normSq v - 2 * t * dot u v + ratSq t * normSq u := by
      unfold normSq dot vecSub vecScale ratSq
      have h1 : finSum (fun i => (v i - t * u i) * (v i - t * u i)) =
          finSum (fun i => v i * v i + ((-2 * t) * (u i * v i) + (t * t) * (u i * u i))) :=
        finSum_congr fun i => by grind
      rw [h1, finSum_add, finSum_add, finSum_mul_left, finSum_mul_left]
      grind
    rw [hexp] at hnn
    have hmul := Rat.mul_le_mul_of_nonneg_right hnn (Rat.le_of_lt hupos)
    have ht : t * normSq u = dot u v := by dsimp only [t]; grind
    have hsq : ratSq t * normSq u * normSq u = ratSq (dot u v) := by
      unfold ratSq
      calc t * t * normSq u * normSq u = (t * normSq u) * (t * normSq u) := by grind
        _ = dot u v * dot u v := by rw [ht]
    have hlin : 2 * t * dot u v * normSq u = 2 * ratSq (dot u v) := by
      unfold ratSq
      calc 2 * t * dot u v * normSq u = 2 * (t * normSq u) * dot u v := by grind
        _ = 2 * (dot u v * dot u v) := by rw [ht]; grind
    have h0 : 0 * normSq u = 0 := by grind
    rw [h0] at hmul
    have hdist : (normSq v - 2 * t * dot u v + ratSq t * normSq u) * normSq u =
        normSq v * normSq u - 2 * t * dot u v * normSq u +
          ratSq t * normSq u * normSq u := by grind
    rw [hdist, hlin, hsq] at hmul
    grind

public theorem finSum_sq_le_n_mul_sum_sq {n : Nat} (u : RVec n) :
    ratSq (finSum u) ≤ (n : Rat) * normSq u := by
  have hcs := cauchy_schwarz_sq (fun (_ : Fin n) => (1 : Rat)) u
  have hd : dot (fun (_ : Fin n) => (1 : Rat)) u = finSum u :=
    finSum_congr fun i => by grind
  have hn : normSq (fun (_ : Fin n) => (1 : Rat)) = (n : Rat) := by
    unfold normSq ratSq
    have h1 : finSum (fun (_ : Fin n) => (1 : Rat) * 1) = finSum (fun _ => (1 : Rat)) :=
      finSum_congr fun _ => by grind
    rw [h1, finSum_const]; grind
  rw [hd, hn] at hcs; exact hcs

public theorem finSum_abs_le_l1 {n : Nat} (u : RVec n) : (finSum u).abs ≤ l1Norm u := by
  rw [rat_abs_le_iff]
  constructor
  · have h : -l1Norm u = finSum (fun i => -(u i).abs) := by
      unfold l1Norm
      have h1 : finSum (fun i => -(u i).abs) = finSum (fun i => (-1) * (u i).abs) :=
        finSum_congr fun i => by grind
      rw [h1, finSum_mul_left]; grind
    rw [h]
    exact finSum_le fun i => by have := rat_neg_le_abs (u i); grind
  · exact finSum_le fun i => rat_le_abs (u i)

public theorem normSq_le_l1Norm_sq {n : Nat} (u : RVec n) : normSq u ≤ ratSq (l1Norm u) := by
  have hstep : ∀ i : Fin n, ratSq (u i) ≤ (u i).abs * l1Norm u := by
    intro i
    rw [← rat_abs_sq (u i)]; unfold ratSq
    have hle : (u i).abs ≤ l1Norm u :=
      finSum_le_of_nonneg_single (fun k => rat_abs_nonneg (u k)) i
    exact Rat.mul_le_mul_of_nonneg_left hle (rat_abs_nonneg (u i))
  have hs := finSum_le hstep
  have hr : finSum (fun i => (u i).abs * l1Norm u) = ratSq (l1Norm u) := by
    have h1 : finSum (fun i => (u i).abs * l1Norm u) = finSum (fun i => l1Norm u * (u i).abs) :=
      finSum_congr fun i => by grind
    rw [h1, finSum_mul_left]; rfl
  rw [hr] at hs; exact hs

public theorem finSum_swap {m n : Nat} (f : Fin m → Fin n → Rat) :
    finSum (fun i => finSum (fun j => f i j)) = finSum (fun j => finSum (fun i => f i j)) := by
  have aux : ∀ (l : List (Fin m)),
      l.foldl (fun acc i => acc + finSum (fun j => f i j)) 0 =
        finSum (fun j => l.foldl (fun acc i => acc + f i j) 0) := by
    intro l
    induction l with
    | nil => simp only [List.foldl_nil]; grind [finSum_zero]
    | cons a t ih =>
      simp only [List.foldl_cons]
      rw [foldl_add_shift, ih]
      have h2 : finSum (fun j => t.foldl (fun acc i => acc + f i j) (0 + f a j)) =
          finSum (fun j => f a j + t.foldl (fun acc i => acc + f i j) 0) :=
        finSum_congr fun j => by rw [foldl_add_shift]; grind
      rw [h2, finSum_add]; grind
  exact aux (List.finRange m)

/-! ## 6. Rational Powers, Square Order Reflection, Monotone `Fin` Chains, & `rat_positivity` -/

@[expose] public def ratPow (q : Rat) : Nat → Rat
  | 0 => 1
  | k + 1 => q * ratPow q k

public theorem ratPow_zero (q : Rat) : ratPow q 0 = 1 := rfl
public theorem ratPow_succ (q : Rat) (k : Nat) : ratPow q (k + 1) = q * ratPow q k := rfl

public theorem ratPow_nonneg {q : Rat} (hq : 0 ≤ q) : ∀ k, 0 ≤ ratPow q k
  | 0 => by unfold ratPow; decide
  | k + 1 => Rat.mul_nonneg hq (ratPow_nonneg hq k)

public theorem ratPow_pos {q : Rat} (hq : 0 < q) : ∀ k, 0 < ratPow q k
  | 0 => by unfold ratPow; decide
  | k + 1 => rat_mul_pos hq (ratPow_pos hq k)

public theorem ratPow_le_one {q : Rat} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) : ∀ k, ratPow q k ≤ 1
  | 0 => by unfold ratPow; decide
  | k + 1 => by
    unfold ratPow
    have ih := ratPow_le_one hq0 hq1 k
    have hnn := ratPow_nonneg hq0 k
    have hm := Rat.mul_le_mul_of_nonneg_left ih hq0
    grind

public theorem ratPow_antitone {q : Rat} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (k : Nat) :
    ratPow q (k + 1) ≤ ratPow q k := by
  rw [ratPow_succ]
  have hnn := ratPow_nonneg hq0 k
  have hm := Rat.mul_le_mul_of_nonneg_right hq1 hnn
  have h1 : 1 * ratPow q k = ratPow q k := by grind
  rwa [h1] at hm

/-- Order reflection for squares of nonnegative rationals: `0 ≤ a`, `0 ≤ b`, `a² ≤ b² → a ≤ b`. -/
public theorem rat_le_of_sq_le {a b : Rat} (_ha : 0 ≤ a) (hb : 0 ≤ b)
    (hsq : ratSq a ≤ ratSq b) : a ≤ b := by
  by_cases hle : a ≤ b
  · exact hle
  · exfalso
    have hpos := rat_mul_pos (by grind : 0 < a - b) (by grind : 0 < a + b)
    unfold ratSq at hsq; grind

/-- Absolute-value square bound: `0 ≤ b` and `a² ≤ b²` imply `|a| ≤ b`. -/
public theorem rat_abs_le_of_sq_le {a b : Rat} (hb : 0 ≤ b)
    (hsq : ratSq a ≤ ratSq b) : a.abs ≤ b := by
  apply rat_le_of_sq_le (rat_abs_nonneg a) hb
  rwa [rat_abs_sq]

public theorem dot_vecSub_left {n : Nat} (u v w : RVec n) :
    dot (vecSub u v) w = dot u w - dot v w := by
  unfold dot vecSub
  rw [← finSum_sub]
  exact finSum_congr fun i => by grind

/-- Monotone chain along `Fin (m + 1) → Nat` from adjacent-step monotonicity. -/
public theorem fin_mono_of_adj {m : Nat} (f : Fin (m + 1) → Nat)
    (hstep : ∀ i : Fin m, f i.castSucc ≤ f i.succ)
    {a b : Fin (m + 1)} (hab : a.val ≤ b.val) : f a ≤ f b := by
  have aux : ∀ d : Nat, ∀ i : Nat, (hi : i + d < m + 1) →
      f ⟨i, by omega⟩ ≤ f ⟨i + d, hi⟩ := by
    intro d; induction d with
    | zero => intro i _; exact Nat.le_refl _
    | succ d ih =>
      intro i hi
      exact Nat.le_trans (ih i (by omega)) (hstep ⟨i + d, by omega⟩)
  have h := aux (b.val - a.val) a.val (by omega)
  have hba : a.val + (b.val - a.val) = b.val := by omega
  simpa [hba] using h

/-- Zero-Mathlib `Rat` nonnegativity / positivity closer for `Spec/*`. -/
macro "rat_positivity" : tactic =>
  `(tactic| repeat first
    | assumption | exact Rat.le_refl | exact ratSq_nonneg _ | exact rat_abs_nonneg _
    | exact Rat.natCast_nonneg | exact normSq_nonneg _
    | apply Rat.mul_nonneg | apply rat_mul_pos | apply rat_div_nonneg | apply rat_div_pos
    | apply Rat.add_nonneg | apply ratPow_nonneg | apply ratPow_pos | decide)

end

end LeanQbe.T.Examples.NumOpt.Spec
