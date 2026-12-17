/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Spec.ArchimedeanLifts
public import LeanQbe.T.Examples.NumOpt.Interval.Float64Rat
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Spec.Spectral.RashomonUq`: Tier-0 `EBIC_γ`, Boltzmann PIPs, & Global Rashomon Tail Mass

Pure Tier-0 (`Init`-only, `0` Mathlib, `<= std3`) exact theory over every `[OrderedExpLogField R]`
for Stage-2 Certify-Don't-Verify `#10` (`RUQ1`):

1. **`OrderedExpLogField R extends ArchimedeanField R`**: minimal algebraic interface for real
   `lnR` and `expR` with outward rational polynomial brackets (`atanhPolyR 13`, `altExpPolyR 14/15`)
   plus derived identities (`lnR_one`, `lnR_div`, `lnR_pow2Z`, `lnR_choose_eq_sum`, `expR_zero`,
   `expR_neg`, `expR_neg_ln2`, `expR_neg_nat_mul_ln2`, `expR_mono`, `expR_le_one_of_nonneg`).
2. **Exact `RUQ1` Deduplication, `ShortlexLt`, & Replicate-Duplication Invariance**:
   - Canonical sorted compound set `csetOf` (replicate-invariant by construction),
   - Strict shortlex order `ShortlexLt` (transitive & irreflexive ⇒ pairwise-distinct `cset`s),
   - Exact uniqueness of strictly sorted lists with equal membership.
3. **`EBIC_γ`, Boltzmann Simplex, & Marginal Compound PIPs (`bwen_ruq_certified_R`)**:
   - Exact deduplication & min-RSS representative witness,
   - Certified `EBIC_γ` optimality within `tie_tol` (unambiguous winner when `tie_tol = 0`),
   - Exact Boltzmann simplex `∑ w = 1`, `0 ≤ w_lo m ≤ w m ≤ w_hi m ≤ 1`,
   - Exact marginal Compound PIPs `0 ≤ pip_lo c ≤ pip c ≤ pip_hi c ≤ 1` & `∑ pip = E[K]`.
4. **Global Unseen-Rashomon Tail-Mass Coverage (`rashomon_global_tail_mass_bound_R` &
   `rashomon_l0c1_pool_tail_mass_bound_R`)**: links `L0C1`'s Top-`M` pool dominance floor
   `P(β_unseen) ≥ P_{M-1} - tol` to the exact total omitted Boltzmann mass
   `Z_unseen / (Z_pool + Z_unseen) ≤ tail_hi ≤ 1`!
5. **Exact `RUP1` / `RUQ1` / `RUQ1_OUT` Wire Constants & Decoders** matching
   `Src/c0/bwen_rashomon_uq_checker.h`.
-/

set_option autoImplicit false

universe u

namespace LeanQbe.T.Examples.NumOpt.Spec.Spectral.RashomonUq

open LeanQbe.T
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Spec.ArchimedeanField

/-! ### Private Algebraic & Order Helpers for `Nat`, `Rat`, and `[ArchimedeanField R]` -/

private local instance : Std.Associative (α := Nat) (· + ·) := ⟨Nat.add_assoc⟩
private local instance : Std.Commutative (α := Nat) (· + ·) := ⟨Nat.add_comm⟩
private local instance : Std.Associative (α := Nat) (· * ·) := ⟨Nat.mul_assoc⟩
private local instance : Std.Commutative (α := Nat) (· * ·) := ⟨Nat.mul_comm⟩
private local instance : Std.Associative (α := Rat) (· + ·) := ⟨Rat.add_assoc⟩
private local instance : Std.Commutative (α := Rat) (· + ·) := ⟨Rat.add_comm⟩
private local instance : Std.Associative (α := Rat) (· * ·) := ⟨Rat.mul_assoc⟩
private local instance : Std.Commutative (α := Rat) (· * ·) := ⟨Rat.mul_comm⟩
private local instance {R : Type u} [ArchimedeanField R] :
    Std.Associative (α := R) (· + ·) := ⟨add_assoc⟩
private local instance {R : Type u} [ArchimedeanField R] :
    Std.Commutative (α := R) (· + ·) := ⟨add_comm⟩
private local instance {R : Type u} [ArchimedeanField R] :
    Std.Associative (α := R) (· * ·) := ⟨mul_assoc⟩
private local instance {R : Type u} [ArchimedeanField R] :
    Std.Commutative (α := R) (· * ·) := ⟨mul_comm⟩

private theorem nat_sub_eq_succ {n k : Nat} (h : k + 1 ≤ n) : n - k = (n - (k + 1)) + 1 := by
  apply Nat.add_right_cancel (m := k)
  rw [Nat.sub_add_cancel (Nat.le_trans (Nat.le_succ k) h), Nat.add_assoc, Nat.add_comm 1 k,
    Nat.sub_add_cancel h]

private theorem r_not_le_of_lt {a b : Rat} (h : a < b) : ¬(b ≤ a) := Rat.not_le.mpr h

private theorem r_sub_le_swap {a b c : Rat} (h : a - b ≤ c) : a - c ≤ b := by
  have h1 : a - b + b ≤ c + b := Rat.add_le_add_right.mpr h
  rw [Rat.sub_eq_add_neg, Rat.add_assoc, Rat.neg_add_cancel, Rat.add_zero] at h1
  have h2 : a + -c ≤ c + b + -c := Rat.add_le_add_right.mpr h1
  rwa [Rat.add_comm c b, Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero,
    ← Rat.sub_eq_add_neg] at h2

private theorem r_two_mul_half : (2 : Rat) * (1 / 2) = 1 := by
  rw [Rat.div_def, Rat.one_mul, Rat.mul_inv_cancel 2 (by decide)]

private theorem r_div_le_div_nat {a b c d : Nat} (hb : 0 < b) (hd : 0 < d)
    (h : a * d ≤ c * b) : (a : Rat) / (b : Rat) ≤ (c : Rat) / (d : Rat) := by
  have hbR : (0 : Rat) < (b : Rat) := Rat.natCast_pos.mpr hb
  have hdR : (0 : Rat) < (d : Rat) := Rat.natCast_pos.mpr hd
  rw [rat_div_le_iff hbR]
  have h1 : (c : Rat) / (d : Rat) * (b : Rat) = ((c : Rat) * (b : Rat)) / (d : Rat) := by
    rw [Rat.div_def, Rat.div_def]; ac_rfl
  rw [h1, rat_le_div_iff hdR, ← Rat.natCast_mul, ← Rat.natCast_mul]
  exact Rat.natCast_le_natCast.mpr h

section ArchHelpers
variable {R : Type u} [ArchimedeanField R]

private theorem arch_neg_zero : -(0 : R) = 0 := by
  have h := neg_add_cancel (0 : R)
  rwa [add_zero] at h

private theorem arch_sub_zero (a : R) : a - 0 = a := by
  rw [sub_eq_add_neg, arch_neg_zero, add_zero]

private theorem arch_neg_neg (a : R) : -(-a) = a := by
  have h : -(-a) + -a = a + -a := by rw [neg_add_cancel, add_comm, neg_add_cancel]
  have h2 := congrArg (· + a) h
  rwa [add_assoc, neg_add_cancel, add_zero, add_assoc, neg_add_cancel, add_zero] at h2

private theorem arch_neg_add (a b : R) : -(a + b) = -a + -b := by
  have h : -(a + b) + (a + b) = (-a + -b) + (a + b) := by
    rw [neg_add_cancel, show (-a + -b) + (a + b) = (-a + a) + (-b + b) by ac_rfl,
      neg_add_cancel, neg_add_cancel, add_zero]
  have h2 := congrArg (· + -(a + b)) h
  rwa [add_assoc, add_neg_cancel, add_zero, add_assoc, add_neg_cancel, add_zero] at h2

private theorem arch_neg_mul_neg (a b : R) : (-a) * (-b) = a * b := by
  rw [neg_mul, mul_neg, arch_neg_neg]

private theorem arch_mul_sub (a b c : R) : a * (b - c) = a * b - a * c := by
  rw [sub_eq_add_neg, left_distrib, mul_neg, ← sub_eq_add_neg]

private theorem arch_ne_of_pos {a : R} (ha : 0 < a) : a ≠ 0 :=
  fun h => (lt_iff_le_not_le.mp ha).2 (h ▸ le_refl (0 : R))

private theorem arch_not_le_of_lt {a b : R} (h : a < b) : ¬(b ≤ a) :=
  (lt_iff_le_not_le.mp h).2

private theorem arch_lt_of_not_le {a b : R} (h : ¬(b ≤ a)) : a < b :=
  lt_iff_le_not_le.mpr ⟨(le_total a b).resolve_right h, h⟩

private theorem arch_add_le {a b c d : R} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  le_trans (add_le_add_right h1 c) (add_le_add_left h2 b)

private theorem arch_sub_nonneg {a b : R} (h : a ≤ b) : 0 ≤ b - a := by
  have h1 := add_le_add_right h (-a)
  rwa [add_neg_cancel, ← sub_eq_add_neg] at h1

private theorem arch_neg_le_neg {a b : R} (h : a ≤ b) : -b ≤ -a := by
  have h1 := add_le_add_right (add_le_add_left h (-b)) (-a)
  rwa [add_assoc (-b) a (-a), add_neg_cancel, add_zero, neg_add_cancel, zero_add] at h1

private theorem arch_pos_of_pos_nn {a b : R} (ha : 0 < a) (hb : 0 ≤ b) : 0 < a + b := by
  have hle : a ≤ a + b := by have := add_le_add_left hb a; rwa [add_zero] at this
  exact lt_iff_le_not_le.mpr ⟨le_trans (le_of_lt ha) hle,
    fun h => (lt_iff_le_not_le.mp ha).2 (le_trans hle h)⟩

private theorem arch_sub_le_sub_right {a b : R} (h : a ≤ b) (c : R) : a - c ≤ b - c := by
  rw [sub_eq_add_neg, sub_eq_add_neg]; exact add_le_add_right h (-c)

end ArchHelpers

/-! ## 1. Natural Powers, Factorials, Taylor Polynomials, & `OrderedExpLogField` -/

/-- Non-recursive natural power `a^k` in any `[ArchimedeanField R]`. -/
@[expose] public def powR {R : Type u} [ArchimedeanField R] (a : R) (k : Nat) : R :=
  (List.range k).foldl (fun acc _ => acc * a) (ofRat 1)

/-- Non-recursive natural factorial `n!`. -/
@[expose] public def natFact (n : Nat) : Nat :=
  (List.range n).foldl (fun acc i => acc * (i + 1)) 1

/-- Binomial coefficient `C(n, k)` (non-recursive closed form, zero `pub .eq_def`). -/
@[expose] public def natChoose (n k : Nat) : Nat :=
  if k ≤ n then natFact n / (natFact k * natFact (n - k)) else 0

/-- Odd `2 * atanh` Taylor polynomial `2 * ∑_{j=0}^{⌊(deg+1)/2⌋-1} u^(2j+1) / (2j+1)`. -/
@[expose] public def atanhPolyR {R : Type u} [ArchimedeanField R] (deg : Nat) (u : R) : R :=
  ofRat 2 *
    (List.range ((deg + 1) / 2)).foldl
      (fun acc j => acc + powR u (2 * j + 1) / ofRat ((2 * j + 1 : Nat) : Rat)) 0

/-- Alternating `exp(-r)` Taylor polynomial `∑_{i=0}^{deg} (-1)^i r^i / i!`. -/
@[expose] public def altExpPolyR {R : Type u} [ArchimedeanField R] (deg : Nat) (r : R) : R :=
  (List.range (deg + 1)).foldl
    (fun acc i =>
      let term := powR r i / ofRat (natFact i : Rat)
      if i % 2 = 0 then acc + term else acc - term) 0

/-- Minimal, axiom-free algebraic interface for real `ln` and `exp` over any `[ArchimedeanField R]`
(instantiated by Mathlib `ℝ` or constructive `CReal`). -/
public class OrderedExpLogField (R : Type u) extends ArchimedeanField R where
  lnR : R → R
  expR : R → R
  lnR_mono : ∀ {a b : R}, 0 < a → a ≤ b → lnR a ≤ lnR b
  lnR_mul : ∀ {a b : R}, 0 < a → 0 < b → lnR (a * b) = lnR a + lnR b
  lnR_two_bounds :
    ofRat (6931471805599452 / 10000000000000000) ≤ lnR (ofRat 2) ∧
    lnR (ofRat 2) ≤ ofRat (6931471805599454 / 10000000000000000)
  lnR_atanh_bracket :
    ∀ {m u : R}, ofRat (7 / 10) ≤ m → m ≤ ofRat (15 / 10) →
      u = (m - ofRat 1) / (m + ofRat 1) →
      absR (lnR m - atanhPolyR 13 u) ≤
        ofRat 2 * powR (absR u) 15 / (ofRat 15 * (ofRat 1 - sqR u))
  expR_pos : ∀ x : R, 0 < expR x
  expR_add : ∀ x y : R, expR (x + y) = expR x * expR y
  expR_lnR : ∀ {x : R}, 0 < x → expR (lnR x) = x
  expR_neg_taylor_bracket :
    ∀ {r : R}, 0 ≤ r → r ≤ ofRat (7 / 10) →
      altExpPolyR 15 r ≤ expR (-r) ∧ expR (-r) ≤ altExpPolyR 14 r

export OrderedExpLogField (lnR expR)

public section

theorem powR_zero {R : Type u} [ArchimedeanField R] (a : R) : powR a 0 = ofRat 1 := rfl

theorem powR_succ {R : Type u} [ArchimedeanField R] (a : R) (k : Nat) :
    powR a (k + 1) = powR a k * a := by
  unfold powR; rw [List.range_succ, List.foldl_append]; rfl

theorem powR_one {R : Type u} [ArchimedeanField R] (a : R) : powR a 1 = a := by
  rw [powR_succ, powR_zero, one_mul]

theorem powR_add {R : Type u} [ArchimedeanField R] (a : R) (m n : Nat) :
    powR a (m + n) = powR a m * powR a n := by
  induction n with
  | zero => rw [Nat.add_zero, powR_zero, mul_one]
  | succ n ih => rw [← Nat.add_assoc, powR_succ, powR_succ, ih, mul_assoc]

theorem powR_nonneg {R : Type u} [ArchimedeanField R] {a : R} (ha : 0 ≤ a) :
    ∀ k : Nat, 0 ≤ powR a k
  | 0 => le_of_lt zero_lt_one
  | k + 1 => by rw [powR_succ]; exact mul_nonneg (powR_nonneg ha k) ha

theorem powR_pos {R : Type u} [ArchimedeanField R] {a : R} (ha : 0 < a) :
    ∀ k : Nat, 0 < powR a k
  | 0 => zero_lt_one
  | k + 1 => by rw [powR_succ]; exact mul_pos (powR_pos ha k) ha

theorem powR_le_powR {R : Type u} [ArchimedeanField R] {a b : R}
    (ha : 0 ≤ a) (hab : a ≤ b) : ∀ k : Nat, powR a k ≤ powR b k
  | 0 => le_refl _
  | k + 1 => by
    rw [powR_succ, powR_succ]
    have hb : 0 ≤ b := le_trans ha hab
    exact le_trans (mul_le_mul_of_nonneg_right (powR_le_powR ha hab k) ha)
      (mul_le_mul_of_nonneg_left hab (powR_nonneg hb k))

theorem powR_neg_odd {R : Type u} [ArchimedeanField R] (a : R) :
    ∀ j : Nat, powR (-a) (2 * j + 1) = -powR a (2 * j + 1)
  | 0 => by rw [powR_one, powR_one]
  | j + 1 => by
    have h1 : 2 * (j + 1) + 1 = (2 * j + 1) + 1 + 1 := by rw [Nat.mul_add, Nat.mul_one]
    rw [h1, powR_succ (-a) ((2 * j + 1) + 1), powR_succ (-a) (2 * j + 1),
      powR_succ a ((2 * j + 1) + 1), powR_succ a (2 * j + 1), powR_neg_odd a j,
      arch_neg_mul_neg, mul_neg]

theorem ofRat_pow2Nat {R : Type u} [ArchimedeanField R] :
    ∀ k : Nat, ofRat (R := R) (pow2Nat k) = powR (ofRat 2) k
  | 0 => rfl
  | k + 1 => by
    change ofRat (2 * pow2Nat k) = powR (ofRat 2) (k + 1)
    rw [ofRat_mul, ofRat_pow2Nat k, powR_succ, mul_comm]

theorem natFact_zero : natFact 0 = 1 := rfl

theorem natFact_succ (n : Nat) : natFact (n + 1) = natFact n * (n + 1) := by
  unfold natFact; rw [List.range_succ, List.foldl_append]; rfl

theorem natFact_pos : ∀ n : Nat, 0 < natFact n
  | 0 => by decide
  | n + 1 => by rw [natFact_succ]; exact Nat.mul_pos (natFact_pos n) (Nat.succ_pos n)

private def chooseRec : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => chooseRec n k + chooseRec n (k + 1)

private theorem chooseRec_eq_zero_of_lt : ∀ a b : Nat, a < b → chooseRec a b = 0 := by
  intro a; induction a with
  | zero => intro b hb; cases b with | zero => exact absurd hb (Nat.not_lt_zero _) | succ _ => rfl
  | succ a iha =>
    intro b hb; cases b with
    | zero => exact absurd hb (Nat.not_lt_zero _)
    | succ b =>
      change chooseRec a b + chooseRec a (b + 1) = 0
      rw [iha b (Nat.lt_of_succ_lt_succ hb),
        iha (b + 1) (Nat.lt_succ_of_lt (Nat.lt_of_succ_lt_succ hb))]

private theorem chooseRec_mul_fact : ∀ n k : Nat, k ≤ n →
    chooseRec n k * (natFact k * natFact (n - k)) = natFact n := by
  intro n
  induction n with
  | zero =>
    intro k hk
    have : k = 0 := Nat.le_zero.mp hk
    subst this; rfl
  | succ n ih =>
    intro k hk
    cases k with
    | zero =>
      simp only [Nat.sub_zero, natFact_zero, Nat.one_mul]
      change 1 * natFact (n + 1) = natFact (n + 1)
      exact Nat.one_mul _
    | succ k =>
      by_cases hkn : k + 1 ≤ n
      · change (chooseRec n k + chooseRec n (k + 1)) *
          (natFact (k + 1) * natFact (n + 1 - (k + 1))) = natFact (n + 1)
        have hkn' : k ≤ n := Nat.le_trans (Nat.le_succ k) hkn
        have h1 := ih k hkn'
        have h2 := ih (k + 1) hkn
        have hsub1 : n - k = (n - (k + 1)) + 1 := nat_sub_eq_succ hkn
        have hsub2 : n + 1 - (k + 1) = n - k := Nat.succ_sub_succ n k
        rw [hsub2, Nat.add_mul, natFact_succ k, natFact_succ n]
        have ht1 : chooseRec n k * (natFact k * (k + 1) * natFact (n - k)) =
            natFact n * (k + 1) := by
          have : chooseRec n k * (natFact k * (k + 1) * natFact (n - k)) =
              chooseRec n k * (natFact k * natFact (n - k)) * (k + 1) := by ac_rfl
          rw [this, h1]
        have ht2 : chooseRec n (k + 1) * (natFact k * (k + 1) * natFact (n - k)) =
            natFact n * (n - k) := by
          rw [hsub1, natFact_succ (n - (k + 1)), ← hsub1, ← natFact_succ k]
          have : chooseRec n (k + 1) * (natFact (k + 1) * (natFact (n - (k + 1)) * (n - k))) =
              chooseRec n (k + 1) * (natFact (k + 1) * natFact (n - (k + 1))) * (n - k) := by
            ac_rfl
          rw [this, h2]
        rw [ht1, ht2, ← Nat.mul_add]
        congr 1
        rw [Nat.add_comm (k + 1), ← Nat.add_assoc, Nat.sub_add_cancel hkn', Nat.add_comm]
      · have heq : k = n :=
          Nat.le_antisymm (Nat.le_of_succ_le_succ hk) (Nat.le_of_lt_succ (Nat.lt_of_not_ge hkn))
        rw [heq]
        have hdiag : ∀ m, chooseRec m m = 1 := by
          intro m; induction m with
          | zero => rfl
          | succ m ihm =>
            change chooseRec m m + chooseRec m (m + 1) = 1
            rw [ihm, chooseRec_eq_zero_of_lt m (m + 1) (Nat.lt_succ_self m)]
        change (chooseRec n n + chooseRec n (n + 1)) *
          (natFact (n + 1) * natFact (n + 1 - (n + 1))) = natFact (n + 1)
        rw [hdiag n, chooseRec_eq_zero_of_lt n (n + 1) (Nat.lt_succ_self n), Nat.sub_self,
          natFact_zero, Nat.add_zero, Nat.mul_one, Nat.one_mul]

private theorem natChoose_eq_chooseRec (n k : Nat) : natChoose n k = chooseRec n k := by
  unfold natChoose
  by_cases hk : k ≤ n
  · simp only [hk, ↓reduceIte]
    have hpos : 0 < natFact k * natFact (n - k) := Nat.mul_pos (natFact_pos k) (natFact_pos (n - k))
    rw [← chooseRec_mul_fact n k hk, Nat.mul_div_cancel _ hpos]
  · simp only [hk, ↓reduceIte]
    exact (chooseRec_eq_zero_of_lt n k (Nat.lt_of_not_ge hk)).symm

private theorem chooseRec_zero (n : Nat) : chooseRec n 0 = 1 := by cases n <;> rfl

theorem natChoose_zero (n : Nat) : natChoose n 0 = 1 := by
  rw [natChoose_eq_chooseRec, chooseRec_zero]

theorem natChoose_pos : ∀ n k : Nat, k ≤ n → 0 < natChoose n k := by
  intro n k hk
  rw [natChoose_eq_chooseRec]
  induction n generalizing k with
  | zero =>
    have : k = 0 := Nat.le_zero.mp hk
    subst this; exact Nat.zero_lt_one
  | succ n ih =>
    cases k with
    | zero => exact Nat.zero_lt_one
    | succ k =>
      change 0 < chooseRec n k + chooseRec n (k + 1)
      exact Nat.lt_of_lt_of_le (ih k (Nat.le_of_succ_le_succ hk)) (Nat.le_add_right _ _)

theorem natChoose_mul_succ (n k : Nat) :
    natChoose n (k + 1) * (k + 1) = natChoose n k * (n - k) := by
  rw [natChoose_eq_chooseRec, natChoose_eq_chooseRec]
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => rfl
    | succ k =>
      have h0 : chooseRec 0 (k + 1) = 0 := rfl
      have h1 : chooseRec 0 (k + 2) = 0 := rfl
      rw [h0, h1]; simp
  | succ n ih =>
    cases k with
    | zero =>
      change (chooseRec n 0 + chooseRec n 1) * 1 = chooseRec (n + 1) 0 * (n + 1 - 0)
      have h1 : chooseRec n 1 * 1 = chooseRec n 0 * (n - 0) := ih 0
      have h0 : chooseRec n 0 = 1 := chooseRec_zero n
      have h0' : chooseRec (n + 1) 0 = 1 := chooseRec_zero (n + 1)
      rw [h0, Nat.mul_one, Nat.one_mul, Nat.sub_zero] at h1
      rw [h0, h0', h1, Nat.mul_one, Nat.one_mul, Nat.sub_zero, Nat.add_comm]
    | succ k =>
      change (chooseRec n (k + 1) + chooseRec n (k + 2)) * (k + 2) =
        (chooseRec n k + chooseRec n (k + 1)) * (n + 1 - (k + 1))
      have h1 := ih k
      have h2 := ih (k + 1)
      by_cases hkn : k + 1 ≤ n
      · have heq : n + 1 - (k + 1) = n - k := Nat.succ_sub_succ n k
        have heq2 : n - (k + 1) + 1 = n - k := (nat_sub_eq_succ hkn).symm
        rw [heq, Nat.add_mul, h2, Nat.mul_succ, h1, Nat.add_mul, ← heq2]
        simp only [Nat.mul_add, Nat.mul_one]; ac_rfl
      · have hgt : n < k + 1 := Nat.lt_of_not_ge hkn
        rw [chooseRec_eq_zero_of_lt n (k + 1) hgt,
          chooseRec_eq_zero_of_lt n (k + 2) (Nat.lt_succ_of_lt hgt),
          Nat.sub_eq_zero_of_le (Nat.succ_le_of_lt hgt)]
        simp

theorem atanhPolyR_neg {R : Type u} [ArchimedeanField R] (deg : Nat) (u : R) :
    atanhPolyR deg (-u) = -atanhPolyR deg u := by
  unfold atanhPolyR
  suffices h : ∀ m : Nat,
      (List.range m).foldl
        (fun acc j => acc + powR (-u) (2 * j + 1) / ofRat ((2 * j + 1 : Nat) : Rat)) 0 =
      -(List.range m).foldl
        (fun acc j => acc + powR u (2 * j + 1) / ofRat ((2 * j + 1 : Nat) : Rat)) 0 by
    rw [h, mul_neg]
  intro m
  induction m with
  | zero => simp only [List.range_zero, List.foldl_nil]; exact arch_neg_zero.symm
  | succ m ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    rw [ih, powR_neg_odd]
    have hden : ofRat (R := R) ((2 * m + 1 : Nat) : Rat) ≠ 0 :=
      arch_ne_of_pos (ofRat_pos (Rat.natCast_pos.mpr (Nat.succ_pos _)))
    have hnegDiv : (-powR u (2 * m + 1)) / ofRat ((2 * m + 1 : Nat) : Rat) =
        -(powR u (2 * m + 1) / ofRat ((2 * m + 1 : Nat) : Rat)) := by
      apply mul_right_cancel hden
      rw [div_mul_cancel hden, neg_mul, div_mul_cancel hden]
    rw [hnegDiv]; exact (arch_neg_add _ _).symm

/-! ## 2. Derived Exponential & Logarithm Laws Over `[OrderedExpLogField R]` -/

variable {R : Type u} [OrderedExpLogField R]

theorem lnR_one : lnR (ofRat (R := R) 1) = 0 := by
  have h := OrderedExpLogField.lnR_mul (R := R) zero_lt_one zero_lt_one
  rw [one_mul] at h
  have h2 := congrArg (· + -lnR (ofRat (R := R) 1)) h
  rw [add_neg_cancel, add_assoc, add_neg_cancel, add_zero] at h2
  exact h2.symm

theorem lnR_div {a b : R} (ha : 0 < a) (hb : 0 < b) :
    lnR (a / b) = lnR a - lnR b := by
  have hne : b ≠ 0 := arch_ne_of_pos hb
  have hpos : 0 < a / b := div_pos ha hb
  have h := OrderedExpLogField.lnR_mul hpos hb
  rw [div_mul_cancel hne] at h
  have h2 := congrArg (· + -lnR b) h
  rw [add_assoc, add_neg_cancel, add_zero, ← sub_eq_add_neg] at h2
  exact h2.symm

theorem lnR_pow {a : R} (ha : 0 < a) : ∀ k : Nat, lnR (powR a k) = ofRat (k : Rat) * lnR a
  | 0 => by rw [powR_zero, lnR_one, show ((0 : Nat) : Rat) = 0 from rfl, ofRat_zero, zero_mul]
  | k + 1 => by
    rw [powR_succ, OrderedExpLogField.lnR_mul (powR_pos ha k) ha, lnR_pow ha k,
      Rat.natCast_add, ofRat_add, right_distrib, show ((1 : Nat) : Rat) = 1 from rfl, one_mul]

theorem lnR_pow2Z (e : Int) : lnR (ofRat (R := R) (pow2Z e)) = ofRat (e : Rat) * lnR (ofRat 2) := by
  unfold pow2Z
  by_cases he : 0 ≤ e
  · simp only [he, ↓reduceIte]
    rw [ofRat_pow2Nat, lnR_pow (ofRat_two_pos (R := R))]
    have hcast : ((e.toNat : Nat) : Rat) = (e : Rat) := by
      rw [← Rat.intCast_natCast, Int.toNat_of_nonneg he]
    rw [hcast]
  · simp only [he, ↓reduceIte]
    have hpos : (0 : Rat) < pow2Nat (-e).toNat := pow2Nat_pos _
    have hne : pow2Nat (-e).toNat ≠ 0 := fun hz => r_not_le_of_lt hpos (hz ▸ Rat.le_refl)
    rw [ofRat_div 1 (pow2Nat (-e).toNat) hne,
      lnR_div (zero_lt_one (R := R)) (ofRat_pos hpos), lnR_one,
      ofRat_pow2Nat, lnR_pow (ofRat_two_pos (R := R))]
    have hneg_nn : 0 ≤ -e := Int.neg_nonneg_of_nonpos (Int.le_of_lt (Int.not_le.mp he))
    have hcast : (((-e).toNat : Nat) : Rat) = -(e : Rat) := by
      rw [← Rat.intCast_natCast, ← Rat.intCast_neg, Int.toNat_of_nonneg hneg_nn]
    rw [hcast, ofRat_neg, sub_eq_add_neg, zero_add, neg_mul, arch_neg_neg]

/-- Exact factorial-free log-binomial identity:
`ln(C(n, k)) = ∑_{t=0}^{k-1} (ln(n - t) - ln(t + 1))` for all `k ≤ n` (`<= std3`). -/
theorem lnR_choose_eq_sum (n : Nat) :
    ∀ k : Nat, k ≤ n →
      lnR (ofRat (R := R) (natChoose n k : Rat)) =
        (List.range k).foldl
          (fun acc t => acc + (lnR (ofRat ((n - t : Nat) : Rat)) -
                               lnR (ofRat ((t + 1 : Nat) : Rat)))) 0
  | 0, _ => by
    simp only [List.range_zero, List.foldl_nil, natChoose_zero]
    rw [show ((1 : Nat) : Rat) = 1 from rfl, lnR_one]
  | k + 1, hk => by
    have hk' : k ≤ n := Nat.le_trans (Nat.le_succ k) hk
    rw [List.range_succ, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    rw [← lnR_choose_eq_sum n k hk']
    have hrec : natChoose n (k + 1) * (k + 1) = natChoose n k * (n - k) :=
      natChoose_mul_succ n k
    have hc1 : 0 < natChoose n (k + 1) := natChoose_pos n (k + 1) hk
    have hc0 : 0 < natChoose n k := natChoose_pos n k hk'
    have hp1 : (0 : R) < ofRat (natChoose n (k + 1) : Rat) :=
      ofRat_pos (Rat.natCast_pos.mpr hc1)
    have hp0 : (0 : R) < ofRat (natChoose n k : Rat) :=
      ofRat_pos (Rat.natCast_pos.mpr hc0)
    have hpk : (0 : R) < ofRat ((k + 1 : Nat) : Rat) :=
      ofRat_pos (Rat.natCast_pos.mpr (Nat.succ_pos k))
    have hpnk : (0 : R) < ofRat ((n - k : Nat) : Rat) :=
      ofRat_pos (Rat.natCast_pos.mpr (Nat.sub_pos_of_lt hk))
    have hmulR : ofRat (R := R) (natChoose n (k + 1) : Rat) * ofRat ((k + 1 : Nat) : Rat) =
        ofRat (natChoose n k : Rat) * ofRat ((n - k : Nat) : Rat) := by
      rw [← ofRat_mul, ← ofRat_mul, ← Rat.natCast_mul, ← Rat.natCast_mul, hrec]
    have hln := congrArg (lnR (R := R)) hmulR
    rw [OrderedExpLogField.lnR_mul hp1 hpk, OrderedExpLogField.lnR_mul hp0 hpnk] at hln
    have h2 := congrArg (· + -lnR (ofRat (R := R) ((k + 1 : Nat) : Rat))) hln
    rw [add_assoc, add_neg_cancel, add_zero] at h2
    rw [sub_eq_add_neg, ← add_assoc]
    exact h2

theorem expR_zero : expR (0 : R) = ofRat 1 := by
  have h := OrderedExpLogField.expR_add (0 : R) 0
  rw [zero_add] at h
  have hne : expR (0 : R) ≠ 0 := arch_ne_of_pos (OrderedExpLogField.expR_pos (0 : R))
  exact mul_right_cancel hne (by rw [one_mul]; exact h.symm)

theorem expR_neg (x : R) : expR (-x) * expR x = ofRat 1 := by
  rw [← OrderedExpLogField.expR_add, neg_add_cancel, expR_zero]

theorem expR_neg_ln2 : expR (-lnR (ofRat (R := R) 2)) = ofRat (1 / 2) := by
  have h2 := OrderedExpLogField.expR_lnR (ofRat_two_pos (R := R))
  have hmul := expR_neg (lnR (ofRat (R := R) 2))
  rw [h2] at hmul
  have h2ne : ofRat (R := R) 2 ≠ 0 := arch_ne_of_pos (ofRat_two_pos (R := R))
  apply mul_right_cancel h2ne
  rw [hmul, ← ofRat_mul, Rat.mul_comm (1 / 2) 2, r_two_mul_half]

theorem expR_neg_nat_mul_ln2 :
    ∀ k : Nat, expR (-(ofRat (k : Rat) * lnR (ofRat (R := R) 2))) = ofRat (pow2Z (-(k : Int)))
  | 0 => by
    rw [show ((0 : Nat) : Rat) = 0 from rfl, ofRat_zero, zero_mul, arch_neg_zero, expR_zero]; rfl
  | k + 1 => by
    rw [Rat.natCast_add, ofRat_add, right_distrib,
      show ((1 : Nat) : Rat) = 1 from rfl, one_mul, arch_neg_add,
      OrderedExpLogField.expR_add, expR_neg_nat_mul_ln2 k, expR_neg_ln2, ← ofRat_mul]
    congr 1
    rw [Int.natCast_add, Int.neg_add, pow2Z_add, show -((1 : Nat) : Int) = -1 from rfl,
      pow2Z_neg_one]

private theorem altExpPolyR_14_le_one {r : R} (hr0 : 0 ≤ r) (hr1 : r ≤ ofRat (7 / 10)) :
    altExpPolyR 14 r ≤ ofRat 1 := by
  have hpair : ∀ k : Nat,
      powR r (2 * k + 2) / ofRat (natFact (2 * k + 2) : Rat) ≤
        powR r (2 * k + 1) / ofRat (natFact (2 * k + 1) : Rat) := fun k => by
    have hf1 : (0 : R) < ofRat (natFact (2 * k + 1) : Rat) :=
      ofRat_pos (Rat.natCast_pos.mpr (natFact_pos _))
    have hf2 : (0 : R) < ofRat (natFact (2 * k + 2) : Rat) :=
      ofRat_pos (Rat.natCast_pos.mpr (natFact_pos _))
    rw [div_le_iff hf2]
    have hfac : natFact (2 * k + 2) = natFact (2 * k + 1) * (2 * k + 2) := natFact_succ _
    have hden : ofRat (R := R) (natFact (2 * k + 1) : Rat) ≠ 0 := arch_ne_of_pos hf1
    have hmulEq :
        powR r (2 * k + 1) / ofRat (natFact (2 * k + 1) : Rat) *
          ofRat (natFact (2 * k + 2) : Rat) =
        powR r (2 * k + 1) * ofRat ((2 * k + 2 : Nat) : Rat) := by
      rw [hfac, Rat.natCast_mul, ofRat_mul, ← mul_assoc, div_mul_cancel hden]
    rw [hmulEq, powR_succ]
    have hrle : r ≤ ofRat ((2 * k + 2 : Nat) : Rat) :=
      le_trans hr1 (ofRat_le (by
        have h2 : ((2 : Nat) : Rat) ≤ ((2 * k + 2 : Nat) : Rat) :=
          Rat.natCast_le_natCast.mpr (Nat.le_add_left 2 (2 * k))
        have h7 : (7 : Rat) / 10 ≤ 2 := by
          rw [rat_div_le_iff (by decide : (0 : Rat) < 10),
            show (7 : Rat) = ((7 : Nat) : Rat) from rfl,
            show (2 : Rat) = ((2 : Nat) : Rat) from rfl,
            show (10 : Rat) = ((10 : Nat) : Rat) from rfl, ← Rat.natCast_mul]
          exact Rat.natCast_le_natCast.mpr (by decide)
        exact Rat.le_trans h7 h2))
    exact mul_le_mul_of_nonneg_left hrle (powR_nonneg hr0 (2 * k + 1))
  have hstep : ∀ m : Nat,
      (List.range (2 * m + 1)).foldl
        (fun acc i =>
          let term := powR r i / ofRat (natFact i : Rat)
          if i % 2 = 0 then acc + term else acc - term) 0 ≤ ofRat 1 := by
    intro m
    induction m with
    | zero =>
      simp only [Nat.mul_zero, Nat.zero_add, List.range_succ, List.range_zero, List.nil_append,
        List.foldl_cons, List.foldl_nil, Nat.zero_mod, ↓reduceIte, powR_zero, natFact_zero]
      have h1 : ofRat (R := R) 1 / ofRat ((1 : Nat) : Rat) = ofRat 1 := by
        rw [show ((1 : Nat) : Rat) = 1 from rfl, ← ofRat_div 1 1 (by decide),
          Rat.div_def, Rat.mul_inv_cancel 1 (by decide)]
      rw [h1, zero_add]; exact le_refl _
    | succ m ih =>
      have heq : 2 * (m + 1) + 1 = (2 * m + 1) + 1 + 1 := by rw [Nat.mul_add, Nat.mul_one]
      rw [heq, List.range_succ, List.foldl_append, List.range_succ, List.foldl_append]
      simp only [List.foldl_cons, List.foldl_nil]
      have hodd : (2 * m + 1) % 2 ≠ 0 := by rw [Nat.mul_add_mod]; decide
      have hev : (2 * m + 1 + 1) % 2 = 0 := by
        rw [show 2 * m + 1 + 1 = 2 * (m + 1) by rw [Nat.mul_add, Nat.mul_one], Nat.mul_mod_right]
      simp only [hodd, hev, ↓reduceIte]
      have hp := hpair m
      have h2m2 : 2 * m + 1 + 1 = 2 * m + 2 := Nat.add_assoc (2 * m) 1 1
      rw [h2m2]
      have hdiff : powR r (2 * m + 2) / ofRat (natFact (2 * m + 2) : Rat) -
          powR r (2 * m + 1) / ofRat (natFact (2 * m + 1) : Rat) ≤ 0 := by
        have h1 := add_le_add_right hp (-(powR r (2 * m + 1) / ofRat (natFact (2 * m + 1) : Rat)))
        rwa [add_neg_cancel, ← sub_eq_add_neg] at h1
      have hsum := arch_add_le ih hdiff
      rw [add_zero] at hsum
      rw [sub_eq_add_neg] at hsum ⊢
      rwa [show (List.range (2 * m + 1)).foldl
            (fun acc i =>
              let term := powR r i / ofRat (natFact i : Rat)
              if i % 2 = 0 then acc + term else acc - term) 0 +
            -(powR r (2 * m + 1) / ofRat (natFact (2 * m + 1) : Rat)) +
            powR r (2 * m + 2) / ofRat (natFact (2 * m + 2) : Rat) =
          (List.range (2 * m + 1)).foldl
            (fun acc i =>
              let term := powR r i / ofRat (natFact i : Rat)
              if i % 2 = 0 then acc + term else acc - term) 0 +
            (powR r (2 * m + 2) / ofRat (natFact (2 * m + 2) : Rat) +
              -(powR r (2 * m + 1) / ofRat (natFact (2 * m + 1) : Rat))) by ac_rfl]
  exact hstep 7

theorem expR_le_one_of_nonneg {x : R} (hx : 0 ≤ x) : expR (-x) ≤ ofRat 1 := by
  rcases ArchimedeanField.archimedean (ofRat 2 * x) with ⟨N, hN⟩
  have h1 : ∀ k : Nat, ∀ y : R, 0 ≤ y → ofRat 2 * y ≤ ofRat (k : Rat) → expR (-y) ≤ ofRat 1 := by
    intro k
    induction k with
    | zero =>
      intro y hy0 hyk
      have hy : y = 0 := by
        have h2 := ofRat_two_pos (R := R)
        have hle0 : ofRat 2 * y ≤ 0 := by
          rw [show ((0 : Nat) : Rat) = 0 from rfl, ofRat_zero] at hyk; exact hyk
        by_cases hne : y = 0
        · exact hne
        · exfalso
          have hpos : (0 : R) < y :=
            lt_iff_le_not_le.mpr ⟨hy0, fun h => hne (le_antisymm h hy0)⟩
          exact arch_not_le_of_lt (mul_pos h2 hpos) hle0
      rw [hy, arch_neg_zero, expR_zero]; exact le_refl _
    | succ k ih =>
      intro y hy0 hyk
      have hhalf_le7 : (1 : Rat) / 2 ≤ 7 / 10 :=
        r_div_le_div_nat (a := 1) (b := 2) (c := 7) (d := 10) (by decide) (by decide) (by decide)
      have hhalf_nn : (0 : Rat) ≤ 1 / 2 :=
        rat_div_nonneg (by decide) (by decide : (0 : Rat) < 2)
      by_cases hsm : y ≤ ofRat (1 / 2)
      · exact le_trans
          (OrderedExpLogField.expR_neg_taylor_bracket hy0
            (le_trans hsm (ofRat_le hhalf_le7))).2
          (altExpPolyR_14_le_one hy0 (le_trans hsm (ofRat_le hhalf_le7)))
      · have hy' : 0 ≤ y - ofRat (1 / 2) := arch_sub_nonneg (le_of_lt (arch_lt_of_not_le hsm))
        have hyk' : ofRat 2 * (y - ofRat (1 / 2)) ≤ ofRat (k : Rat) := by
          rw [Rat.natCast_add, ofRat_add, show ((1 : Nat) : Rat) = 1 from rfl] at hyk
          have h2h : ofRat (R := R) 2 * ofRat (1 / 2) = ofRat 1 := by
            rw [← ofRat_mul, r_two_mul_half]
          have hsub : ofRat (R := R) 2 * (y - ofRat (1 / 2)) = ofRat 2 * y - ofRat 1 := by
            rw [sub_eq_add_neg, left_distrib, mul_neg, h2h, ← sub_eq_add_neg]
          rw [hsub, sub_eq_add_neg]
          have hsub' := add_le_add_right hyk (-ofRat (R := R) 1)
          rwa [add_assoc, add_neg_cancel, add_zero] at hsub'
        have hih := ih (y - ofRat (1 / 2)) hy' hyk'
        have hhalf : expR (-ofRat (R := R) (1 / 2)) ≤ ofRat 1 :=
          le_trans
            (OrderedExpLogField.expR_neg_taylor_bracket (ofRat_nonneg hhalf_nn)
              (ofRat_le hhalf_le7)).2
            (altExpPolyR_14_le_one (ofRat_nonneg hhalf_nn) (ofRat_le hhalf_le7))
        have hsplit : -y = -(y - ofRat (1 / 2)) + -ofRat (1 / 2) := by
          rw [sub_eq_add_neg, arch_neg_add, arch_neg_neg, add_assoc, add_neg_cancel, add_zero]
        rw [hsplit, OrderedExpLogField.expR_add]
        have hpos := le_of_lt (OrderedExpLogField.expR_pos (-ofRat (R := R) (1 / 2)))
        have hm := mul_le_mul_of_nonneg_right hih hpos
        rw [one_mul] at hm
        exact le_trans hm hhalf
  exact h1 N x hx (le_of_lt hN)

theorem expR_mono {a b : R} (hab : a ≤ b) : expR a ≤ expR b := by
  have hle := expR_le_one_of_nonneg (arch_sub_nonneg hab)
  have hmul := mul_le_mul_of_nonneg_left hle (le_of_lt (OrderedExpLogField.expR_pos b))
  have hba : b + -(b - a) = a := by
    rw [sub_eq_add_neg, arch_neg_add, arch_neg_neg, ← add_assoc, add_neg_cancel, zero_add]
  rw [mul_one, ← OrderedExpLogField.expR_add, hba] at hmul
  exact hmul

theorem expR_neg_anti {a b : R} (hab : a ≤ b) : expR (-b) ≤ expR (-a) :=
  expR_mono (arch_neg_le_neg hab)

/-! ## 3. Canonical Compound Sets, Strict Shortlex Order, & `RUQ1` Specs -/

/-- Strictly increasing list of natural numbers (`l[0] < l[1] < ...`). -/
@[expose] public def StrictlySorted (l : List Nat) : Prop :=
  l.Pairwise (· < ·)

/-- Strict shortlex order on compound sets: shorter length first, then first differing index `<`. -/
@[expose] public def ShortlexLt (a b : List Nat) : Prop :=
  a.length < b.length ∨
  (a.length = b.length ∧
    ∃ t : Nat, t < a.length ∧
      (∀ i : Nat, i < t → a.getD i 0 = b.getD i 0) ∧
      a.getD t 0 < b.getD t 0)

theorem shortlexLt_irrefl (a : List Nat) : ¬ ShortlexLt a a := by
  rintro (hlt | ⟨_, t, _, _, hlt⟩)
  · exact Nat.lt_irrefl _ hlt
  · exact Nat.lt_irrefl _ hlt

theorem shortlexLt_trans {a b c : List Nat} (hab : ShortlexLt a b) (hbc : ShortlexLt b c) :
    ShortlexLt a c := by
  rcases hab with hlab | ⟨hlab, t1, ht1, heq1, hlt1⟩
  · rcases hbc with hlbc | ⟨hlbc, _⟩
    · exact Or.inl (Nat.lt_trans hlab hlbc)
    · exact Or.inl (hlbc ▸ hlab)
  · rcases hbc with hlbc | ⟨hlbc, t2, ht2, heq2, hlt2⟩
    · exact Or.inl (hlab ▸ hlbc)
    · refine Or.inr ⟨hlab.trans hlbc, ?_⟩
      by_cases h12 : t1 < t2
      · refine ⟨t1, ht1, fun i hi => (heq1 i hi).trans (heq2 i (Nat.lt_trans hi h12)), ?_⟩
        rw [← heq2 t1 h12]; exact hlt1
      · by_cases h21 : t2 < t1
        · refine ⟨t2, hlab.symm ▸ ht2,
            fun i hi => (heq1 i (Nat.lt_trans hi h21)).trans (heq2 i hi), ?_⟩
          rw [heq1 t2 h21]; exact hlt2
        · have heqt : t1 = t2 := Nat.le_antisymm (Nat.le_of_not_lt h21) (Nat.le_of_not_lt h12)
          subst heqt
          exact ⟨t1, ht1, fun i hi => (heq1 i hi).trans (heq2 i hi), Nat.lt_trans hlt1 hlt2⟩

/-- Adjacent strict shortlex order implies pairwise distinctness across the entire table! -/
theorem shortlex_adj_pairwise_ne {M : Nat} (f : Nat → List Nat)
    (hadj : ∀ m : Nat, m + 1 < M → ShortlexLt (f m) (f (m + 1))) :
    ∀ a b : Nat, a < b → b < M → ShortlexLt (f a) (f b) := by
  intro a b hab hb
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hab)
  induction d with
  | zero => exact hadj a (by simpa using hb)
  | succ d ih =>
    have h1 := ih (Nat.lt_of_lt_of_le (Nat.lt_succ_self a) (Nat.le_add_right _ _))
      (Nat.lt_of_succ_lt hb)
    have h2 := hadj (a + 1 + d) hb
    exact shortlexLt_trans h1 h2

/-- Canonical strictly-sorted deduplicated compound set for feature support `supp`. -/
@[expose] public def csetOf {p : Nat} (nComps : Nat) (compId : Fin p → Nat)
    (supp : List Nat) : List Nat :=
  (List.range nComps).filter fun c =>
    supp.any fun j => if hj : j < p then compId ⟨j, hj⟩ == c else false

theorem mem_csetOf_iff {p : Nat} {nComps : Nat} {compId : Fin p → Nat}
    {supp : List Nat} {c : Nat} :
    c ∈ csetOf nComps compId supp ↔
      c < nComps ∧ ∃ j ∈ supp, ∃ hj : j < p, compId ⟨j, hj⟩ = c := by
  unfold csetOf
  simp only [List.mem_filter, List.mem_range, List.any_eq_true]
  constructor
  · rintro ⟨hc, j, hjMem, hcond⟩
    refine ⟨hc, j, hjMem, ?_⟩
    split at hcond
    · rename_i hj; exact ⟨hj, beq_iff_eq.mp hcond⟩
    · cases hcond
  · rintro ⟨hc, j, hjMem, hj, heq⟩
    exact ⟨hc, j, hjMem, by simp [hj, heq]⟩

theorem csetOf_strictlySorted {p : Nat} (nComps : Nat) (compId : Fin p → Nat)
    (supp : List Nat) : StrictlySorted (csetOf nComps compId supp) := by
  unfold StrictlySorted csetOf
  exact List.Pairwise.filter _ (List.pairwise_lt_range)

theorem strictlySorted_eq_of_mem_iff :
    ∀ {a b : List Nat}, StrictlySorted a → StrictlySorted b →
      (∀ x, x ∈ a ↔ x ∈ b) → a = b
  | [], [], _, _, _ => rfl
  | [], y :: _, _, _, h => by
    have := (h y).mpr List.mem_cons_self; cases this
  | x :: _, [], _, _, h => by
    have := (h x).mp List.mem_cons_self; cases this
  | x :: xs, y :: ys, hxa, hyb, hmem => by
    have hx := List.pairwise_cons.mp hxa
    have hy := List.pairwise_cons.mp hyb
    have hxy : x = y := by
      have h1 := (hmem x).mp List.mem_cons_self
      have h2 := (hmem y).mpr List.mem_cons_self
      simp only [List.mem_cons] at h1 h2
      rcases h1 with rfl | h1
      · rfl
      · rcases h2 with rfl | h2
        · rfl
        · exact absurd (Nat.lt_trans (hy.1 x h1) (hx.1 y h2)) (Nat.lt_irrefl _)
    subst hxy
    congr 1
    refine strictlySorted_eq_of_mem_iff hx.2 hy.2 fun z => ?_
    have hz := hmem z
    simp only [List.mem_cons] at hz
    constructor
    · intro hzx
      exact (hz.mp (Or.inr hzx)).resolve_left (Nat.ne_of_gt (hx.1 z hzx))
    · intro hzy
      exact (hz.mpr (Or.inr hzy)).resolve_left (Nat.ne_of_gt (hy.1 z hzy))

/-- **Exact `csetOf` Characterization (`<= std3`):** Any strictly-sorted `< nComps` list `cs`
containing the exact same compound IDs as `supp` equals `csetOf nComps compId supp`! -/
theorem eq_csetOf_of_strictlySorted_mem {p : Nat} {nComps : Nat} {compId : Fin p → Nat}
    {supp cs : List Nat}
    (hsort : StrictlySorted cs) (hbnd : ∀ c ∈ cs, c < nComps)
    (hsub : ∀ j ∈ supp, ∃ hj : j < p, compId ⟨j, hj⟩ ∈ cs)
    (hsup : ∀ c ∈ cs, ∃ j ∈ supp, ∃ hj : j < p, compId ⟨j, hj⟩ = c) :
    cs = csetOf nComps compId supp := by
  refine strictlySorted_eq_of_mem_iff hsort (csetOf_strictlySorted nComps compId supp) fun c => ?_
  rw [mem_csetOf_iff]
  constructor
  · intro hc; exact ⟨hbnd c hc, hsup c hc⟩
  · rintro ⟨_, j, hjMem, hj, rfl⟩
    obtain ⟨hj', hmem⟩ := hsub j hjMem
    exact hmem

/-- **Replicate-Duplication Invariance of `csetOf` (`<= std3`):**
Replacing or adding any replicate feature `j'` with `compId j' = compId j` produces the
IDENTICAL canonical compound set `csetOf`! -/
theorem csetOf_replicate_invariant {p : Nat} (nComps : Nat) (compId : Fin p → Nat)
    {s1 s2 : List Nat}
    (h12 : ∀ j ∈ s1, ∃ hj : j < p, ∃ j' ∈ s2, ∃ hj' : j' < p, compId ⟨j', hj'⟩ = compId ⟨j, hj⟩)
    (h21 : ∀ j ∈ s2, ∃ hj : j < p, ∃ j' ∈ s1, ∃ hj' : j' < p, compId ⟨j', hj'⟩ = compId ⟨j, hj⟩) :
    csetOf nComps compId s1 = csetOf nComps compId s2 := by
  refine strictlySorted_eq_of_mem_iff
    (csetOf_strictlySorted nComps compId s1) (csetOf_strictlySorted nComps compId s2) fun c => ?_
  rw [mem_csetOf_iff, mem_csetOf_iff]
  constructor
  · rintro ⟨hc, j, hjMem, hj, rfl⟩
    obtain ⟨hj1, j', hj'Mem, hj', heq⟩ := h12 j hjMem
    exact ⟨hc, j', hj'Mem, hj', heq⟩
  · rintro ⟨hc, j, hjMem, hj, rfl⟩
    obtain ⟨hj1, j', hj'Mem, hj', heq⟩ := h21 j hjMem
    exact ⟨hc, j', hj'Mem, hj', heq⟩

/-- Raw input Rashomon pool specification decoded from `RUP1`. -/
public structure RuqPoolSpec where
  nRaw : Nat
  p : Nat
  nComps : Nat
  nPool : Nat
  kCap : Nat
  flags : BitVec 64
  nEff : Rat
  gamma : Rat
  unseenRssLo : Rat
  kMinUnseen : Nat
  compId : Fin p → Nat
  rss : Fin nPool → Rat
  supp : Fin nPool → List Nat

/-- Deduplicated Rashomon certificate specification decoded from `RUQ1`. -/
public structure RuqCertSpec (P : RuqPoolSpec) where
  mDedup : Nat
  hmPos : 0 < mDedup
  bestIdx : Fin mDedup
  tieTol : Rat
  mapIdx : Fin P.nPool → Fin mDedup
  repIdx : Fin mDedup → Fin P.nPool
  rss : Fin mDedup → Rat
  cset : Fin mDedup → List Nat

/-- Certified interval output specification decoded from `work`. -/
public structure RuqOutSpec (P : RuqPoolSpec) (C : RuqCertSpec P) where
  eRef : Rat
  zLo : Rat
  zHi : Rat
  tailHi : Rat
  ebicLo : Fin C.mDedup → Rat
  ebicHi : Fin C.mDedup → Rat
  wLo : Fin C.mDedup → Rat
  wHi : Fin C.mDedup → Rat
  pipLo : Fin P.nComps → Rat
  pipHi : Fin P.nComps → Rat

/-! ## 4. Exact `EBIC_γ`, Boltzmann Simplex, Compound PIPs, & Tail-Mass Theorems -/

/-- Exact real `EBIC_γ(rss, k)` in any `[OrderedExpLogField R]`:
`n_eff * ln(rss / n_raw) + k * ln(n_eff) + 2 * γ * ln(C(n_comps, k))`. -/
@[expose] public def ebicR {R : Type u} [OrderedExpLogField R]
    (nRaw : Nat) (nEff : Rat) (nComps : Nat) (gamma : Rat) (rss : Rat) (k : Nat) : R :=
  ofRat nEff * lnR (ofRat rss / ofRat (nRaw : Rat)) +
  ofRat (k : Rat) * lnR (ofRat nEff) +
  ofRat (2 * gamma) * lnR (ofRat (natChoose nComps k : Rat))

/-- Shifted unnormalized Boltzmann score `exp(-0.5 * (EBIC_m - eRef))`. -/
@[expose] public def boltzmannUnnormR {R : Type u} [OrderedExpLogField R]
    (P : RuqPoolSpec) (C : RuqCertSpec P) (eRef : R) (m : Fin C.mDedup) : R :=
  expR (-(ofRat (1 / 2) *
    (ebicR P.nRaw P.nEff P.nComps P.gamma (C.rss m) (C.cset m).length - eRef)))

/-- Shifted Boltzmann partition function `Z(eRef) = ∑_m exp(-0.5 * (EBIC_m - eRef))`. -/
@[expose] public def boltzmannZR {R : Type u} [OrderedExpLogField R]
    (P : RuqPoolSpec) (C : RuqCertSpec P) (eRef : R) : R :=
  finSumR (boltzmannUnnormR P C eRef)

/-- Exact shift-invariant Boltzmann posterior simplex weights `w_m = u_m(0) / Z(0)`. -/
@[expose] public def boltzmannWeightsR {R : Type u} [OrderedExpLogField R]
    (P : RuqPoolSpec) (C : RuqCertSpec P) (m : Fin C.mDedup) : R :=
  boltzmannUnnormR P C (0 : R) m / boltzmannZR P C (0 : R)

/-- Exact marginal Compound Posterior Inclusion Probability `PIP_c = ∑_{c ∈ cset_m} w_m`. -/
@[expose] public def compoundPipR {R : Type u} [OrderedExpLogField R]
    (P : RuqPoolSpec) (C : RuqCertSpec P) (c : Fin P.nComps) : R :=
  finSumR fun m : Fin C.mDedup =>
    if c.val ∈ C.cset m then boltzmannWeightsR P C m else 0

private theorem pos_of_pos_le {a b : R} (ha : 0 < a) (hab : a ≤ b) : 0 < b :=
  lt_iff_le_not_le.mpr ⟨le_trans (le_of_lt ha) hab, fun hle =>
    (lt_iff_le_not_le.mp ha).2 (le_trans hab hle)⟩

/-- Shift invariance of Boltzmann weights: shifting every `EBIC_m` by ANY `eRef : R` leaves
`boltzmannUnnormR P C eRef m / boltzmannZR P C eRef` identically equal to `boltzmannWeightsR`! -/
theorem boltzmannWeightsR_shift_eq (P : RuqPoolSpec) (C : RuqCertSpec P) (eRef : R)
    (m : Fin C.mDedup) :
    boltzmannUnnormR (R := R) P C eRef m / boltzmannZR (R := R) P C eRef =
      boltzmannWeightsR (R := R) P C m := by
  let sc : R := expR (ofRat (1 / 2) * eRef)
  have hscPos : 0 < sc := OrderedExpLogField.expR_pos _
  have hu : ∀ j : Fin C.mDedup,
      boltzmannUnnormR (R := R) P C eRef j = sc * boltzmannUnnormR (R := R) P C (0 : R) j :=
    fun j => by
      unfold boltzmannUnnormR
      rw [← OrderedExpLogField.expR_add]
      congr 1
      rw [arch_sub_zero, arch_mul_sub, sub_eq_add_neg, arch_neg_add, arch_neg_neg, add_comm]
  have hZ : boltzmannZR (R := R) P C eRef = sc * boltzmannZR (R := R) P C (0 : R) := by
    unfold boltzmannZR
    rw [finSumR_congr hu, finSumR_mul_left]
  have hZ0Pos : (0 : R) < boltzmannZR (R := R) P C (0 : R) := by
    let m0 : Fin C.mDedup := ⟨0, C.hmPos⟩
    have h1 := finSumR_le_of_nonneg_single (f := boltzmannUnnormR (R := R) P C (0 : R))
      (fun j => le_of_lt (OrderedExpLogField.expR_pos _)) m0
    exact pos_of_pos_le (OrderedExpLogField.expR_pos _) h1
  have hZ0Ne : boltzmannZR (R := R) P C (0 : R) ≠ 0 :=
    fun h => (lt_iff_le_not_le.mp hZ0Pos).2 (by rw [h]; exact le_refl (0 : R))
  have hZeNe : boltzmannZR (R := R) P C eRef ≠ 0 := by
    rw [hZ]; intro h; rcases mul_eq_zero_iff.mp h with h1 | h2
    · exact (lt_iff_le_not_le.mp hscPos).2 (by rw [h1]; exact le_refl (0 : R))
    · exact hZ0Ne h2
  unfold boltzmannWeightsR
  apply mul_right_cancel hZeNe
  rw [div_mul_cancel hZeNe, hu m, hZ]
  have hstep :
      boltzmannUnnormR (R := R) P C (0 : R) m / boltzmannZR (R := R) P C (0 : R) *
        (sc * boltzmannZR (R := R) P C (0 : R)) =
      sc * (boltzmannUnnormR (R := R) P C (0 : R) m / boltzmannZR (R := R) P C (0 : R) *
        boltzmannZR (R := R) P C (0 : R)) := by
    rw [mul_comm sc, ← mul_assoc, mul_comm (_ * boltzmannZR (R := R) P C (0 : R))]
  rw [hstep, div_mul_cancel hZ0Ne]

/-- Exact sum of Boltzmann simplex weights equals `1` (`<= std3`). -/
theorem boltzmannWeightsR_sum_one (P : RuqPoolSpec) (C : RuqCertSpec P) :
    finSumR (boltzmannWeightsR (R := R) P C) = ofRat 1 := by
  have hZ0Pos : (0 : R) < boltzmannZR (R := R) P C (0 : R) := by
    let m0 : Fin C.mDedup := ⟨0, C.hmPos⟩
    have h1 := finSumR_le_of_nonneg_single (f := boltzmannUnnormR (R := R) P C (0 : R))
      (fun j => le_of_lt (OrderedExpLogField.expR_pos _)) m0
    exact pos_of_pos_le (OrderedExpLogField.expR_pos _) h1
  have hZ0Ne : boltzmannZR (R := R) P C (0 : R) ≠ 0 :=
    fun h => (lt_iff_le_not_le.mp hZ0Pos).2 (by rw [h]; exact le_refl (0 : R))
  apply mul_right_cancel hZ0Ne
  rw [one_mul, mul_comm, ← finSumR_mul_left]
  refine (finSumR_congr fun m => ?_).trans rfl
  unfold boltzmannWeightsR
  rw [mul_comm, div_mul_cancel hZ0Ne]

/-- Every Boltzmann weight lies in `(0, 1]` (`<= std3`). -/
theorem boltzmannWeightsR_bounds (P : RuqPoolSpec) (C : RuqCertSpec P) (m : Fin C.mDedup) :
    (0 : R) < boltzmannWeightsR (R := R) P C m ∧ boltzmannWeightsR (R := R) P C m ≤ ofRat 1 := by
  have huPos : (0 : R) < boltzmannUnnormR (R := R) P C (0 : R) m := OrderedExpLogField.expR_pos _
  have huLeZ : boltzmannUnnormR (R := R) P C (0 : R) m ≤ boltzmannZR (R := R) P C (0 : R) :=
    finSumR_le_of_nonneg_single (f := boltzmannUnnormR (R := R) P C (0 : R))
      (fun j => le_of_lt (OrderedExpLogField.expR_pos _)) m
  have hZPos : (0 : R) < boltzmannZR (R := R) P C (0 : R) := pos_of_pos_le huPos huLeZ
  unfold boltzmannWeightsR
  exact ⟨div_pos huPos hZPos, (div_le_iff hZPos).mpr (by rw [one_mul]; exact huLeZ)⟩

/-- Exact marginalization identity: `∑_c PIP_c = ∑_m w_m * |cset_m| = E[K]` (`<= std3`)! -/
theorem compoundPipR_sum_eq_expected_k (P : RuqPoolSpec) (C : RuqCertSpec P)
    (hValid : ∀ m : Fin C.mDedup, StrictlySorted (C.cset m) ∧ ∀ c ∈ C.cset m, c < P.nComps) :
    finSumR (compoundPipR (R := R) P C) =
      finSumR (fun m : Fin C.mDedup =>
        boltzmannWeightsR (R := R) P C m * ofRat ((C.cset m).length : Rat)) := by
  unfold compoundPipR
  rw [finSumR_swap]
  refine finSumR_congr fun m => ?_
  have hnodup : (C.cset m).Nodup := List.Pairwise.imp (fun h => Nat.ne_of_lt h) (hValid m).1
  have hsub : ∀ c ∈ C.cset m, c < P.nComps := (hValid m).2
  have hcount : ∀ (l : List Nat), l.Nodup → (∀ c ∈ l, c < P.nComps) →
      finSumR (fun c : Fin P.nComps => if c.val ∈ l then boltzmannWeightsR (R := R) P C m else 0) =
        boltzmannWeightsR (R := R) P C m * ofRat (l.length : Rat) := by
    intro l
    induction l with
    | nil =>
      intro _ _
      simp only [List.not_mem_nil, ↓reduceIte, List.length_nil, finSumR_zero]
      rw [show ((0 : Nat) : Rat) = 0 from rfl, ofRat_zero, mul_zero]
    | cons a t ih =>
      intro hnd hlt
      have hc := List.nodup_cons.mp hnd
      have haLt : a < P.nComps := hlt a List.mem_cons_self
      let aFin : Fin P.nComps := ⟨a, haLt⟩
      have hsplit : ∀ c : Fin P.nComps,
          (if c.val ∈ a :: t then boltzmannWeightsR (R := R) P C m else 0) =
          (if c = aFin then boltzmannWeightsR (R := R) P C m else 0) +
          (if c.val ∈ t then boltzmannWeightsR (R := R) P C m else 0) := fun c => by
        by_cases hca : c = aFin
        · subst hca
          have hnot : a ∉ t := hc.1
          simp only [aFin, List.mem_cons_self, ↓reduceIte, hnot, add_zero]
        · have hne : c.val ≠ a := fun hv => hca (Fin.ext hv)
          simp only [hca, List.mem_cons, hne, false_or, ↓reduceIte, zero_add]
      rw [finSumR_congr hsplit, finSumR_add, finSumR_ite_eq,
        ih hc.2 (fun c hct => hlt c (List.mem_cons_of_mem a hct)),
        List.length_cons, Rat.natCast_add, ofRat_add, show ((1 : Nat) : Rat) = 1 from rfl,
        left_distrib, mul_one, add_comm]
  exact hcount (C.cset m) hnodup hsub

/-- Every marginal Compound PIP lies in `[0, 1]` (`<= std3`). -/
theorem compoundPipR_bounds (P : RuqPoolSpec) (C : RuqCertSpec P) (c : Fin P.nComps) :
    (0 : R) ≤ compoundPipR (R := R) P C c ∧ compoundPipR (R := R) P C c ≤ ofRat 1 := by
  unfold compoundPipR
  refine ⟨finSumR_nonneg fun m => ?_, ?_⟩
  · split
    · exact le_of_lt (boltzmannWeightsR_bounds (R := R) P C m).1
    · exact le_refl 0
  · rw [← boltzmannWeightsR_sum_one (R := R) P C]
    refine finSumR_le fun m => ?_
    split
    · exact le_refl _
    · exact le_of_lt (boltzmannWeightsR_bounds (R := R) P C m).1

/-- Certified Stage-2 mathematical witness predicate established by `bwen_ruq_check_bytes`. -/
@[expose] public def RuqCheckWitness (P : RuqPoolSpec) (C : RuqCertSpec P)
    (O : RuqOutSpec P C) : Prop :=
  1 ≤ P.nRaw ∧ 1 ≤ P.p ∧ 1 ≤ P.nComps ∧ 1 ≤ P.nPool ∧
  P.kCap ≤ P.nComps ∧ P.kCap ≤ P.p ∧
  2 ≤ P.nEff ∧ 0 ≤ P.gamma ∧ 0 ≤ C.tieTol ∧
  (∀ j : Fin P.p, P.compId j < P.nComps) ∧
  (∀ a : Fin P.nPool, 0 < P.rss a ∧ (P.supp a).length ≤ P.kCap) ∧
  (∀ m : Fin C.mDedup,
    0 < C.rss m ∧ (C.cset m).length ≤ P.kCap ∧
    StrictlySorted (C.cset m) ∧ (∀ c ∈ C.cset m, c < P.nComps)) ∧
  (∀ m : Nat, (hm : m + 1 < C.mDedup) →
    ShortlexLt (C.cset ⟨m, Nat.lt_of_succ_lt hm⟩) (C.cset ⟨m + 1, hm⟩)) ∧
  (∀ a : Fin P.nPool,
    csetOf P.nComps P.compId (P.supp a) = C.cset (C.mapIdx a) ∧
    C.rss (C.mapIdx a) ≤ P.rss a) ∧
  (∀ m : Fin C.mDedup,
    C.mapIdx (C.repIdx m) = m ∧ C.rss m = P.rss (C.repIdx m)) ∧
  0 < O.zLo ∧ O.zLo ≤ O.zHi ∧
  (∀ m : Fin C.mDedup,
    O.eRef ≤ O.ebicLo m ∧ O.ebicLo m ≤ O.ebicHi m ∧
    (m ≠ C.bestIdx → O.ebicHi C.bestIdx ≤ O.ebicLo m + C.tieTol) ∧
    0 ≤ O.wLo m ∧ O.wLo m ≤ 1 ∧ 0 ≤ O.wHi m ∧ O.wHi m ≤ 1) ∧
  (∀ c : Fin P.nComps, 0 ≤ O.pipLo c ∧ O.pipLo c ≤ 1 ∧ 0 ≤ O.pipHi c ∧ O.pipHi c ≤ 1) ∧
  0 ≤ O.tailHi ∧ O.tailHi ≤ 1 ∧
  (∀ {R : Type u} [OrderedExpLogField R],
    (∀ m : Fin C.mDedup,
      ofRat (O.ebicLo m) ≤
        ebicR (R := R) P.nRaw P.nEff P.nComps P.gamma (C.rss m) (C.cset m).length ∧
      ebicR (R := R) P.nRaw P.nEff P.nComps P.gamma (C.rss m) (C.cset m).length ≤
        ofRat (O.ebicHi m)) ∧
    ofRat O.zLo ≤ boltzmannZR (R := R) P C (ofRat O.eRef) ∧
    boltzmannZR (R := R) P C (ofRat O.eRef) ≤ ofRat O.zHi ∧
    (∀ m : Fin C.mDedup,
      ofRat (O.wLo m) ≤ boltzmannWeightsR (R := R) P C m ∧
      boltzmannWeightsR (R := R) P C m ≤ ofRat (O.wHi m)) ∧
    (∀ c : Fin P.nComps,
      ofRat (O.pipLo c) ≤ compoundPipR (R := R) P C c ∧
      compoundPipR (R := R) P C c ≤ ofRat (O.pipHi c)) ∧
    ((P.flags &&& 1#64) != 0#64 →
      0 < P.unseenRssLo ∧ P.kMinUnseen ≤ P.kCap ∧
      let zUnseenBound : R :=
        (List.range (P.kCap + 1)).foldl
          (fun acc k =>
            if P.kMinUnseen ≤ k then
              acc + ofRat (natChoose P.nComps k : Rat) *
                expR (-(ofRat (1 / 2) *
                  (ebicR (R := R) P.nRaw P.nEff P.nComps P.gamma P.unseenRssLo k -
                    ofRat O.eRef)))
            else acc) 0
      zUnseenBound / (boltzmannZR (R := R) P C (ofRat O.eRef) + zUnseenBound) ≤
        ofRat O.tailHi))

/-- **Headline Tier-0 Theorem 1 (`bwen_ruq_certified_R`, `<= std3`):**
For EVERY `[OrderedExpLogField R]` (`ℝ`, `CReal`), any `RuqCheckWitness P C O` simultaneously
certifies:
1. Exact compound-set deduplication, pairwise distinctness, & min-RSS representability;
2. Certified `EBIC_γ` optimality within `tie_tol` (unambiguous winner when `tie_tol = 0`);
3. Exact Boltzmann simplex weights `∑ w = 1`, `0 ≤ w_lo m ≤ w m ≤ w_hi m ≤ 1`;
4. Exact marginal Compound PIPs `0 ≤ pip_lo c ≤ pip c ≤ pip_hi c ≤ 1` & exact `∑ pip = E[K]`. -/
public theorem bwen_ruq_certified_R {R : Type u} [OrderedExpLogField R]
    (P : RuqPoolSpec) (C : RuqCertSpec P) (O : RuqOutSpec P C)
    (hOk : RuqCheckWitness.{u} P C O) :
    -- 1. Exact compound-set deduplication, distinctness, & min-RSS representative:
    ((∀ a : Fin P.nPool, ∃ m : Fin C.mDedup,
        csetOf P.nComps P.compId (P.supp a) = C.cset m ∧ C.rss m ≤ P.rss a) ∧
     (∀ m : Fin C.mDedup, ∃ a : Fin P.nPool,
        csetOf P.nComps P.compId (P.supp a) = C.cset m ∧ C.rss m = P.rss a) ∧
     (∀ m1 m2 : Fin C.mDedup, m1 ≠ m2 → C.cset m1 ≠ C.cset m2)) ∧
    -- 2. Certified EBIC_γ optimality within tie_tol:
    (∀ m : Fin C.mDedup,
      ebicR (R := R) P.nRaw P.nEff P.nComps P.gamma (C.rss C.bestIdx) (C.cset C.bestIdx).length ≤
        ebicR (R := R) P.nRaw P.nEff P.nComps P.gamma (C.rss m) (C.cset m).length +
          ofRat C.tieTol) ∧
    -- 3. Exact Boltzmann simplex weights enclosed in [w_lo, w_hi] ⊆ [0, 1]:
    (let w := boltzmannWeightsR (R := R) P C
     finSumR w = ofRat 1 ∧
     ∀ m : Fin C.mDedup,
       0 ≤ w m ∧ ofRat (O.wLo m) ≤ w m ∧ w m ≤ ofRat (O.wHi m) ∧ w m ≤ ofRat 1) ∧
    -- 4. Exact marginal Compound PIPs enclosed in [pip_lo, pip_hi] ⊆ [0, 1] & exact E[K]:
    (let pip := compoundPipR (R := R) P C
     (∀ c : Fin P.nComps,
       0 ≤ pip c ∧ ofRat (O.pipLo c) ≤ pip c ∧ pip c ≤ ofRat (O.pipHi c) ∧ pip c ≤ ofRat 1) ∧
     finSumR pip =
       finSumR (fun m : Fin C.mDedup =>
         boltzmannWeightsR P C m * ofRat ((C.cset m).length : Rat))) := by
  rcases hOk with ⟨_, _, _, _, _, _, _, _, htol0, _, _, hCset, hShort, hMap, hRep,
    _, _, hMOut, _, _, _, hReal⟩
  obtain ⟨hEbicR, _, _, hWR, hPipR, _⟩ := hReal (R := R)
  refine ⟨⟨fun a => ⟨C.mapIdx a, hMap a⟩, fun m => ⟨C.repIdx m, ?_, (hRep m).2⟩, ?_⟩,
    fun m => ?_, ⟨boltzmannWeightsR_sum_one P C, fun m => ?_⟩,
    ⟨fun c => ?_, compoundPipR_sum_eq_expected_k P C (fun m => ⟨(hCset m).2.2.1, (hCset m).2.2.2⟩)⟩⟩
  · have hm := (hMap (C.repIdx m)).1
    rwa [(hRep m).1] at hm
  · intro m1 m2 hne heq
    have hlt := shortlex_adj_pairwise_ne (M := C.mDedup)
      (fun i => if hi : i < C.mDedup then C.cset ⟨i, hi⟩ else [])
      (fun i hi => by
        simp only [hi, Nat.lt_of_succ_lt hi, ↓reduceDIte]
        exact hShort i hi)
    by_cases h12 : m1.val < m2.val
    · have h := hlt m1.val m2.val h12 m2.isLt
      simp only [m1.isLt, m2.isLt, ↓reduceDIte] at h
      rw [heq] at h; exact shortlexLt_irrefl _ h
    · have h21 : m2.val < m1.val :=
        Nat.lt_of_le_of_ne (Nat.le_of_not_lt h12) (fun hv => hne (Fin.ext hv.symm))
      have h := hlt m2.val m1.val h21 m1.isLt
      simp only [m1.isLt, m2.isLt, ↓reduceDIte] at h
      rw [heq] at h; exact shortlexLt_irrefl _ h
  · by_cases hmb : m = C.bestIdx
    · subst hmb
      have h1 := add_le_add_left (ofRat_nonneg (R := R) htol0)
        (ebicR (R := R) P.nRaw P.nEff P.nComps P.gamma (C.rss C.bestIdx) (C.cset C.bestIdx).length)
      rwa [add_zero] at h1
    · have h1 := (hEbicR C.bestIdx).2
      have h2 := (hEbicR m).1
      have h3 : ofRat (R := R) (O.ebicHi C.bestIdx) ≤
          ofRat (O.ebicLo m) + ofRat C.tieTol := by
        rw [← ofRat_add]; exact ofRat_le ((hMOut m).2.2.1 hmb)
      exact le_trans h1 (le_trans h3 (add_le_add_right h2 _))
  · exact ⟨le_of_lt (boltzmannWeightsR_bounds P C m).1, (hWR m).1, (hWR m).2,
      (boltzmannWeightsR_bounds P C m).2⟩
  · exact ⟨(compoundPipR_bounds P C c).1, (hPipR c).1, (hPipR c).2,
      (compoundPipR_bounds P C c).2⟩

private theorem ratio_mono_of_le {a A Z : R} (ha0 : 0 ≤ a) (haA : a ≤ A) (hZ : 0 < Z) :
    a / (Z + a) ≤ A / (Z + A) := by
  have hZa : 0 < Z + a := arch_pos_of_pos_nn hZ ha0
  have hZA : 0 < Z + A := arch_pos_of_pos_nn hZ (le_trans ha0 haA)
  rw [div_le_iff hZa]
  have hmul : A / (Z + A) * (Z + a) * (Z + A) = A * (Z + a) := by
    have hne : Z + A ≠ 0 := arch_ne_of_pos hZA
    rw [show A / (Z + A) * (Z + a) * (Z + A) = (A / (Z + A) * (Z + A)) * (Z + a) by ac_rfl,
      div_mul_cancel hne]
  have hle : a * (Z + A) ≤ A * (Z + a) := by
    rw [left_distrib, left_distrib, mul_comm a A]
    exact add_le_add_right (mul_le_mul_of_nonneg_right haA (le_of_lt hZ)) (A * a)
  rw [← hmul] at hle
  by_cases hres : a ≤ A / (Z + A) * (Z + a)
  · exact hres
  · exfalso
    exact arch_not_le_of_lt (mul_lt_mul_of_pos_right (arch_lt_of_not_le hres) hZA) hle

private theorem foldl_range_leR (n : Nat) (f g : Nat → R) (h : ∀ k < n, f k ≤ g k) :
    (List.range n).foldl (fun acc k => acc + f k) 0 ≤
      (List.range n).foldl (fun acc k => acc + g k) 0 := by
  induction n with
  | zero => exact le_refl 0
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    exact arch_add_le (ih (fun k hk => h k (Nat.lt_succ_of_lt hk))) (h n (Nat.lt_succ_self n))

/-- **Headline Tier-0 Theorem 2 (`rashomon_global_tail_mass_bound_R`, `<= std3`):**
For EVERY `[OrderedExpLogField R]` and ANY finite family of unseen candidate models `0 .. nU - 1`
with sizes `uCard u ∈ [P.kMinUnseen, P.kCap]`, at most `C(P.nComps, k)` unseen models of each
size `k`, and certified RSS floor `P.unseenRssLo ≤ uRss u`, the EXACT total omitted Boltzmann
probability mass `Z_unseen / (Z_pool + Z_unseen)` (unshifted, across ALL unseen supports!) is
upper-bounded by `O.tailHi ≤ 1`! -/
public theorem rashomon_global_tail_mass_bound_R {R : Type u} [OrderedExpLogField R]
    (P : RuqPoolSpec) (C : RuqCertSpec P) (O : RuqOutSpec P C)
    (hOk : RuqCheckWitness.{u} P C O)
    (hTailFlag : (P.flags &&& 1#64) != 0#64)
    {nU : Nat} (uRss : Fin nU → Rat) (uCard : Fin nU → Nat)
    (hRange : ∀ u : Fin nU, P.kMinUnseen ≤ uCard u ∧ uCard u ≤ P.kCap)
    (hRssFloor : ∀ u : Fin nU, P.unseenRssLo ≤ uRss u)
    (hCount : ∀ k : Nat, P.kMinUnseen ≤ k → k ≤ P.kCap →
      ((List.finRange nU).filter (fun u => uCard u == k)).length ≤ natChoose P.nComps k) :
    let zPool : R := boltzmannZR (R := R) P C (0 : R)
    let zUnseen : R := finSumR fun u : Fin nU =>
      expR (-(ofRat (1 / 2) * ebicR P.nRaw P.nEff P.nComps P.gamma (uRss u) (uCard u)))
    0 ≤ zUnseen / (zPool + zUnseen) ∧
    zUnseen / (zPool + zUnseen) ≤ ofRat O.tailHi ∧
    ofRat (R := R) O.tailHi ≤ ofRat 1 := by
  rcases hOk with ⟨hnRaw, _, _, _, _, _, hnEff, _, _, _, _, _, _, _, _, _, _, _, _,
    _, hTailLe1, hReal⟩
  obtain ⟨_, _, _, _, _, hTailW⟩ := hReal (R := R)
  obtain ⟨hUnPos, _, hBoundDiv⟩ := hTailW hTailFlag
  let sc : R := expR (ofRat (1 / 2) * ofRat O.eRef)
  have hscPos : 0 < sc := OrderedExpLogField.expR_pos _
  let zPool0 : R := boltzmannZR (R := R) P C (0 : R)
  let zPoolE : R := boltzmannZR (R := R) P C (ofRat O.eRef)
  let zUn0 : R := finSumR fun u : Fin nU =>
    expR (-(ofRat (1 / 2) * ebicR (R := R) P.nRaw P.nEff P.nComps P.gamma (uRss u) (uCard u)))
  let zUnE : R := finSumR fun u : Fin nU =>
    expR (-(ofRat (1 / 2) *
      (ebicR (R := R) P.nRaw P.nEff P.nComps P.gamma (uRss u) (uCard u) - ofRat O.eRef)))
  have hZpEq : zPoolE = sc * zPool0 := by
    dsimp only [zPoolE, zPool0, boltzmannZR]
    rw [← finSumR_mul_left]
    refine finSumR_congr fun m => ?_
    dsimp only [boltzmannUnnormR, sc]
    rw [← OrderedExpLogField.expR_add]; congr 1
    rw [arch_sub_zero, arch_mul_sub, sub_eq_add_neg, arch_neg_add, arch_neg_neg, add_comm]
  have hZuEq : zUnE = sc * zUn0 := by
    dsimp only [zUnE, zUn0]
    rw [← finSumR_mul_left]
    refine finSumR_congr fun u => ?_
    dsimp only [sc]
    rw [← OrderedExpLogField.expR_add]; congr 1
    rw [arch_mul_sub, sub_eq_add_neg, arch_neg_add, arch_neg_neg, add_comm]
  have hZp0Pos : 0 < zPool0 := by
    let m0 : Fin C.mDedup := ⟨0, C.hmPos⟩
    have h1 := finSumR_le_of_nonneg_single (f := boltzmannUnnormR (R := R) P C (0 : R))
      (fun j => le_of_lt (OrderedExpLogField.expR_pos _)) m0
    have h2 : (0 : R) < boltzmannUnnormR (R := R) P C (0 : R) m0 := OrderedExpLogField.expR_pos _
    exact lt_iff_le_not_le.mpr ⟨le_trans (le_of_lt h2) h1, fun hle =>
      (lt_iff_le_not_le.mp h2).2 (le_trans h1 hle)⟩
  have hZu0NN : 0 ≤ zUn0 := finSumR_nonneg fun _ => le_of_lt (OrderedExpLogField.expR_pos _)
  have hShiftRatio : zUn0 / (zPool0 + zUn0) = zUnE / (zPoolE + zUnE) := by
    have hd0Pos : 0 < zPool0 + zUn0 := by
      have h1 := add_le_add_left hZu0NN zPool0
      rw [add_zero] at h1
      exact lt_iff_le_not_le.mpr ⟨le_trans (le_of_lt hZp0Pos) h1, fun hle =>
        (lt_iff_le_not_le.mp hZp0Pos).2 (le_trans h1 hle)⟩
    have hd0 : zPool0 + zUn0 ≠ 0 :=
      fun h => (lt_iff_le_not_le.mp hd0Pos).2 (by rw [h]; exact le_refl (0 : R))
    have hde : zPoolE + zUnE ≠ 0 := by
      rw [hZpEq, hZuEq, ← left_distrib]
      intro h; rcases mul_eq_zero_iff.mp h with h1 | h2
      · exact (lt_iff_le_not_le.mp hscPos).2 (by rw [h1]; exact le_refl (0 : R))
      · exact hd0 h2
    apply mul_right_cancel hde
    rw [div_mul_cancel hde, hZpEq, hZuEq, ← left_distrib]
    have hassoc : zUn0 / (zPool0 + zUn0) * (sc * (zPool0 + zUn0)) =
        sc * (zUn0 / (zPool0 + zUn0) * (zPool0 + zUn0)) := by
      rw [mul_comm sc, ← mul_assoc, mul_comm (zUn0 / (zPool0 + zUn0) * (zPool0 + zUn0))]
    rw [hassoc, div_mul_cancel hd0]
  -- Bound each unseen model's shifted weight by the floor at its cardinality k = uCard u
  let floorW (k : Nat) : R :=
    expR (-(ofRat (1 / 2) *
      (ebicR (R := R) P.nRaw P.nEff P.nComps P.gamma P.unseenRssLo k - ofRat O.eRef)))
  have hEach : ∀ u : Fin nU,
      expR (-(ofRat (1 / 2) *
        (ebicR (R := R) P.nRaw P.nEff P.nComps P.gamma (uRss u) (uCard u) - ofRat O.eRef))) ≤
        floorW (uCard u) := fun u => by
    apply expR_neg_anti
    have hhalf : (0 : R) ≤ ofRat (1 / 2) :=
      ofRat_nonneg (rat_div_nonneg (by decide) (by decide : (0 : Rat) < 2))
    apply mul_le_mul_of_nonneg_left _ hhalf
    have hnrPos : (0 : R) < ofRat (P.nRaw : Rat) := ofRat_pos (Rat.natCast_pos.mpr hnRaw)
    have hurPos : (0 : R) < ofRat P.unseenRssLo := ofRat_pos hUnPos
    have hdivLe : ofRat (R := R) P.unseenRssLo / ofRat (P.nRaw : Rat) ≤
        ofRat (uRss u) / ofRat (P.nRaw : Rat) := by
      have hne : ofRat (R := R) (P.nRaw : Rat) ≠ 0 := arch_ne_of_pos hnrPos
      rw [div_le_iff hnrPos, div_mul_cancel hne]
      exact ofRat_le (hRssFloor u)
    have hln := OrderedExpLogField.lnR_mono (div_pos hurPos hnrPos) hdivLe
    have hmul := mul_le_mul_of_nonneg_left hln
      (ofRat_nonneg (Rat.le_trans (by decide : (0 : Rat) ≤ 2) hnEff))
    unfold ebicR
    exact arch_sub_le_sub_right (add_le_add_right (add_le_add_right hmul _) _) _
  -- Group `zUnE` by cardinality `k ∈ [0, kCap]`
  have hGroup : zUnE ≤
      (List.range (P.kCap + 1)).foldl
        (fun acc k =>
          if P.kMinUnseen ≤ k then
            acc + ofRat (natChoose P.nComps k : Rat) * floorW k
          else acc) 0 := by
    have hpart : zUnE ≤ finSumR (fun u : Fin nU => floorW (uCard u)) := finSumR_le hEach
    have hswap : finSumR (fun u : Fin nU => floorW (uCard u)) =
        (List.range (P.kCap + 1)).foldl
          (fun acc k => acc + finSumR fun u : Fin nU => if uCard u = k then floorW k else 0) 0 := by
      have aux : ∀ (m : Nat) (f : Nat → Fin nU → R),
          (List.range m).foldl (fun acc k => acc + finSumR (f k)) 0 =
            finSumR (fun u => (List.range m).foldl (fun acc k => acc + f k u) 0) := by
        intro m f
        induction m with
        | zero => simp [finSumR_zero]
        | succ m ih =>
          rw [List.range_succ, List.foldl_append, ih]
          simp only [List.foldl_cons, List.foldl_nil]
          rw [← finSumR_add]
          refine finSumR_congr fun u => ?_
          rw [List.foldl_append]; rfl
      rw [aux]
      refine finSumR_congr fun u => ?_
      have huLe : uCard u < P.kCap + 1 := Nat.lt_succ_of_le (hRange u).2
      have hit : ∀ (m : Nat) (k0 : Nat) (v : R),
          (List.range m).foldl (fun acc k => acc + if k0 = k then v else 0) 0 =
            if k0 < m then v else 0 := by
        intro m k0 v
        induction m with
        | zero => simp
        | succ m ih =>
          rw [List.range_succ, List.foldl_append]
          simp only [List.foldl_cons, List.foldl_nil, ih]
          by_cases hlt : k0 < m
          · have hne : k0 ≠ m := Nat.ne_of_lt hlt
            have hlt1 : k0 < m + 1 := Nat.lt_succ_of_lt hlt
            simp only [hlt, hne, hlt1, ↓reduceIte, add_zero]
          · by_cases heq : k0 = m
            · subst heq
              have hlt1 : k0 < k0 + 1 := Nat.lt_succ_self k0
              simp only [hlt, hlt1, ↓reduceIte, zero_add]
            · have hlt1 : ¬(k0 < m + 1) :=
                fun h => heq (Nat.le_antisymm (Nat.le_of_lt_succ h) (Nat.le_of_not_lt hlt))
              simp only [hlt, heq, hlt1, ↓reduceIte, add_zero]
      have hcongr : ∀ m : Nat,
          (List.range m).foldl (fun acc k => acc + if uCard u = k then floorW k else 0) 0 =
          (List.range m).foldl
            (fun acc k => acc + if uCard u = k then floorW (uCard u) else 0) 0 := by
        intro m
        induction m with
        | zero => rfl
        | succ m ih =>
          rw [List.range_succ, List.foldl_append, List.foldl_append]
          simp only [List.foldl_cons, List.foldl_nil, ih]
          by_cases h : uCard u = m
          · rw [h]
          · simp only [h, ↓reduceIte]
      rw [hcongr, hit (P.kCap + 1) (uCard u) (floorW (uCard u))]
      simp only [huLe, ↓reduceIte]
    have hterm : ∀ k < P.kCap + 1,
        finSumR (fun u : Fin nU => if uCard u = k then floorW k else 0) ≤
          if P.kMinUnseen ≤ k then ofRat (natChoose P.nComps k : Rat) * floorW k else 0 := by
      intro k hk
      by_cases hkm : P.kMinUnseen ≤ k
      · simp only [hkm, ↓reduceIte]
        have hcnt : ∀ (l : List (Fin nU)) (v : R),
            l.foldl (fun acc u => acc + if uCard u = k then v else 0) 0 =
              ofRat ((l.filter (fun u => uCard u == k)).length : Rat) * v := by
          intro l v
          induction l with
          | nil =>
            simp only [List.foldl_nil, List.filter_nil, List.length_nil]
            rw [show ((0 : Nat) : Rat) = 0 from rfl, ofRat_zero, zero_mul]
          | cons a t ih =>
            simp only [List.foldl_cons, List.filter_cons]
            have hshift : ∀ (xs : List (Fin nU)) (init : R),
                xs.foldl (fun acc u => acc + if uCard u = k then v else 0) init =
                  init + xs.foldl (fun acc u => acc + if uCard u = k then v else 0) 0 := by
              intro xs
              induction xs with
              | nil => intro init; simp only [List.foldl_nil, add_zero]
              | cons b ys ihy =>
                intro init; simp only [List.foldl_cons]
                rw [ihy (init + _), ihy (0 + _), zero_add, add_assoc]
            rw [hshift, ih]
            by_cases ha : uCard a = k
            · simp only [ha, beq_self_eq_true, ↓reduceIte, List.length_cons,
                Rat.natCast_add, ofRat_add, show ((1 : Nat) : Rat) = 1 from rfl]
              rw [zero_add, right_distrib, one_mul, add_comm]
            · have hbf : (uCard a == k) = false := beq_eq_false_iff_ne.mpr ha
              simp only [ha, hbf, Bool.false_eq_true, ↓reduceIte, add_zero, zero_add]
        unfold finSumR
        rw [hcnt (List.finRange nU) (floorW k)]
        exact mul_le_mul_of_nonneg_right
          (ofRat_le (Rat.natCast_le_natCast.mpr (hCount k hkm (Nat.le_of_lt_succ hk))))
          (le_of_lt (OrderedExpLogField.expR_pos _))
      · simp only [hkm, ↓reduceIte]
        have hz : ∀ u : Fin nU, (if uCard u = k then floorW k else 0) = 0 := fun u => by
          have hne : uCard u ≠ k := fun heq => hkm (heq ▸ (hRange u).1)
          simp [hne]
        rw [finSumR_congr hz, finSumR_zero]; exact le_refl 0
    have hfoldEq :
        (List.range (P.kCap + 1)).foldl
          (fun acc k =>
            if P.kMinUnseen ≤ k then
              acc + ofRat (natChoose P.nComps k : Rat) * floorW k
            else acc) 0 =
        (List.range (P.kCap + 1)).foldl
          (fun acc k =>
            acc + if P.kMinUnseen ≤ k then
              ofRat (natChoose P.nComps k : Rat) * floorW k else 0) 0 := by
      have aux : ∀ m : Nat,
          (List.range m).foldl
            (fun acc k =>
              if P.kMinUnseen ≤ k then
                acc + ofRat (natChoose P.nComps k : Rat) * floorW k
              else acc) 0 =
          (List.range m).foldl
            (fun acc k =>
              acc + if P.kMinUnseen ≤ k then
                ofRat (natChoose P.nComps k : Rat) * floorW k else 0) 0 := by
        intro m
        induction m with
        | zero => rfl
        | succ m ih =>
          rw [List.range_succ, List.foldl_append, List.foldl_append]
          simp only [List.foldl_cons, List.foldl_nil, ih]
          by_cases hkm : P.kMinUnseen ≤ m <;> simp [hkm, add_zero]
      exact aux (P.kCap + 1)
    rw [hfoldEq]
    exact le_trans (le_trans hpart (hswap ▸ le_refl _)) (foldl_range_leR _ _ _ hterm)
  have hZpEPos : 0 < zPoolE := by rw [hZpEq]; exact mul_pos hscPos hZp0Pos
  have hZuENN : 0 ≤ zUnE := by rw [hZuEq]; exact mul_nonneg (le_of_lt hscPos) hZu0NN
  have hd0Pos : 0 < zPool0 + zUn0 := by
    have h1 := add_le_add_left hZu0NN zPool0
    rw [add_zero] at h1
    exact lt_iff_le_not_le.mpr ⟨le_trans (le_of_lt hZp0Pos) h1, fun hle =>
      (lt_iff_le_not_le.mp hZp0Pos).2 (le_trans h1 hle)⟩
  refine ⟨div_nonneg hZu0NN hd0Pos, ?_, ofRat_le hTailLe1⟩
  rw [hShiftRatio]
  exact le_trans (ratio_mono_of_le hZuENN hGroup hZpEPos) hBoundDiv

/-- **Headline Tier-0 Theorem 3 (`rashomon_l0c1_pool_tail_mass_bound_R`, `<= std3`):**
Direct bridge from Stage-2 `L0C1`'s Top-`M` pool dominance floor (`P_unseen ≥ pLast - tol`,
with `unseenRssLo ≤ 2 * (pLast - tol)`) into the global unseen-Rashomon Boltzmann tail mass! -/
public theorem rashomon_l0c1_pool_tail_mass_bound_R {R : Type u} [OrderedExpLogField R]
    (P : RuqPoolSpec) (C : RuqCertSpec P) (O : RuqOutSpec P C)
    (hOk : RuqCheckWitness.{u} P C O)
    (hTailFlag : (P.flags &&& 1#64) != 0#64)
    {pLast tol : Rat} (hFloor : P.unseenRssLo ≤ 2 * (pLast - tol))
    {nU : Nat} (uObj : Fin nU → Rat) (uCard : Fin nU → Nat)
    (hRange : ∀ u : Fin nU, P.kMinUnseen ≤ uCard u ∧ uCard u ≤ P.kCap)
    (hDom : ∀ u : Fin nU, pLast - uObj u ≤ tol)
    (hCount : ∀ k : Nat, P.kMinUnseen ≤ k → k ≤ P.kCap →
      ((List.finRange nU).filter (fun u => uCard u == k)).length ≤ natChoose P.nComps k) :
    let zPool : R := boltzmannZR (R := R) P C (0 : R)
    let zUnseen : R := finSumR fun u : Fin nU =>
      expR (-(ofRat (1 / 2) * ebicR P.nRaw P.nEff P.nComps P.gamma (2 * uObj u) (uCard u)))
    0 ≤ zUnseen / (zPool + zUnseen) ∧
    zUnseen / (zPool + zUnseen) ≤ ofRat O.tailHi ∧
    ofRat (R := R) O.tailHi ≤ ofRat 1 :=
  rashomon_global_tail_mass_bound_R P C O hOk hTailFlag
    (fun u => 2 * uObj u) uCard hRange
    (fun u => Rat.le_trans hFloor
      (Rat.mul_le_mul_of_nonneg_left (r_sub_le_swap (hDom u)) (by decide : (0 : Rat) ≤ 2))) hCount

/-! ## 5. Exact `RUP1` / `RUQ1` / `RUQ1_OUT` Wire Constants & Decoders -/

@[expose] public def ruqPoolMagic : BitVec 64 := 0x31505552#64
@[expose] public def ruqCertMagic : BitVec 64 := 0x31515552#64
@[expose] public def ruqWireVer : BitVec 64 := 1#64
@[expose] public def ruqPoolHdrWords : Nat := 12
@[expose] public def ruqPoolHdrBytes : Nat := 96
@[expose] public def ruqCertHdrWords : Nat := 8
@[expose] public def ruqCertHdrBytes : Nat := 64
@[expose] public def ruqOutHdrWords : Nat := 8
@[expose] public def ruqOutHdrBytes : Nat := 64
@[expose] public def ruqMaxNRaw : Nat := 1048576
@[expose] public def ruqMaxComps : Nat := 65536
@[expose] public def ruqMaxPool : Nat := 4096
@[expose] public def ruqMaxK : Nat := 63
@[expose] public def ruqFlagTailBound : BitVec 64 := 1#64
@[expose] public def ruqLn2LoBits : BitVec 64 := 0x3FE62E42FEFA39EE#64
@[expose] public def ruqLn2HiBits : BitVec 64 := 0x3FE62E42FEFA39F1#64
@[expose] public def ruqMinNormBits : BitVec 64 := 0x0010000000000000#64
@[expose] public def ruqPow2_54Bits : BitVec 64 := 0x4350000000000000#64
@[expose] public def ruqSqrt2Mant : BitVec 64 := 0x0006A09E667F3BCD#64

@[expose] public def ruqPoolBytesSize (p nPool kCap : Nat) : Nat :=
  (ruqPoolHdrWords + p + nPool * (2 + kCap)) * 8

@[expose] public def ruqCertBytesSize (nPool mDedup kCap : Nat) : Nat :=
  (ruqCertHdrWords + nPool + mDedup * (3 + kCap)) * 8

@[expose] public def ruqWorkBytesSize (mDedup nComps : Nat) : Nat :=
  (ruqOutHdrWords + 4 * mDedup + 2 * nComps + 4) * 8

/-- Exact `RUP1` wire decoder matching `bwen_ruq_check_bytes` + `ruq_check_dedup` (`<= std3`). -/
@[expose] public def decodeRuqPoolWords (pws : List (BitVec 64)) : Option RuqPoolSpec :=
  if pws.length < ruqPoolHdrWords then none
  else
    let magic := pws.getD 0 0#64
    let ver := pws.getD 1 0#64
    let nRaw := (pws.getD 2 0#64).toNat
    let p := (pws.getD 3 0#64).toNat
    let nComps := (pws.getD 4 0#64).toNat
    let nPool := (pws.getD 5 0#64).toNat
    let kCap := (pws.getD 6 0#64).toNat
    let flags := pws.getD 7 0#64
    let nEffBit := pws.getD 8 0#64
    let gammaBit := pws.getD 9 0#64
    let unseenBit := pws.getD 10 0#64
    let kMin := (pws.getD 11 0#64).toNat
    let hdrOk :=
      magic == ruqPoolMagic && ver == ruqWireVer &&
      1 ≤ nRaw && nRaw ≤ ruqMaxNRaw &&
      1 ≤ p && p ≤ ruqMaxComps &&
      1 ≤ nComps && nComps ≤ ruqMaxComps &&
      1 ≤ nPool && nPool ≤ ruqMaxPool &&
      kCap ≤ ruqMaxK && kCap ≤ nComps && kCap ≤ p &&
      (flags &&& ~~~ruqFlagTailBound) == 0#64 &&
      f64IsFinite nEffBit && (2 : Rat) ≤ f64ValRat nEffBit &&
      f64IsFinite gammaBit && (0 : Rat) ≤ f64ValRat gammaBit &&
      (if (flags &&& ruqFlagTailBound) != 0#64 then
        f64IsFinite unseenBit && (0 : Rat) < f64ValRat unseenBit && kMin ≤ kCap
       else unseenBit == 0#64 && kMin == 0) &&
      pws.length * 8 == ruqPoolBytesSize p nPool kCap
    if !hdrOk then none
    else
      let cidOff := ruqPoolHdrWords
      let prssOff := cidOff + p
      let pkOff := prssOff + nPool
      let psuppOff := pkOff + nPool
      let cidOk := (List.range p).all fun j => (pws.getD (cidOff + j) 0#64).toNat < nComps
      let poolOk := (List.range nPool).all fun a =>
        let rBit := pws.getD (prssOff + a) 0#64
        let ka := (pws.getD (pkOff + a) 0#64).toNat
        f64IsFinite rBit && (0 : Rat) < f64ValRat rBit && ka ≤ kCap &&
        (List.range ka).all fun i => (pws.getD (psuppOff + a * kCap + i) 0#64).toNat < p
      if !(cidOk && poolOk) then none
      else
        some
          { nRaw := nRaw
            p := p
            nComps := nComps
            nPool := nPool
            kCap := kCap
            flags := flags
            nEff := f64ValRat nEffBit
            gamma := f64ValRat gammaBit
            unseenRssLo := f64ValRat unseenBit
            kMinUnseen := kMin
            compId := fun j => (pws.getD (cidOff + j.val) 0#64).toNat
            rss := fun a => f64ValRat (pws.getD (prssOff + a.val) 0#64)
            supp := fun a =>
              let ka := (pws.getD (pkOff + a.val) 0#64).toNat
              (List.range ka).map fun i => (pws.getD (psuppOff + a.val * kCap + i) 0#64).toNat }

/-- Exact `RUQ1` certificate decoder matching `bwen_ruq_check_bytes` + `ruq_check_dedup`. -/
@[expose] public def decodeRuqCertWords (P : RuqPoolSpec) (cws : List (BitVec 64)) :
    Option (RuqCertSpec P) :=
  if cws.length < ruqCertHdrWords then none
  else
    let magic := cws.getD 0 0#64
    let ver := cws.getD 1 0#64
    let mDedup := (cws.getD 2 0#64).toNat
    let bestIdx := (cws.getD 3 0#64).toNat
    let tolBit := cws.getD 4 0#64
    let fl := cws.getD 5 0#64
    let res := cws.getD 6 0#64
    let tot := (cws.getD 7 0#64).toNat
    if hOk :
        magic = ruqCertMagic ∧ ver = ruqWireVer ∧
        1 ≤ mDedup ∧ mDedup ≤ P.nPool ∧ bestIdx < mDedup ∧
        f64IsFinite tolBit = true ∧ (0 : Rat) ≤ f64ValRat tolBit ∧
        fl = 0#64 ∧ res = 0#64 ∧
        cws.length * 8 = ruqCertBytesSize P.nPool mDedup P.kCap ∧
        tot = cws.length * 8 then
      let mapOff := ruqCertHdrWords
      let repOff := mapOff + P.nPool
      let drssOff := repOff + mDedup
      let dkOff := drssOff + mDedup
      let dcsetOff := dkOff + mDedup
      if hPay :
          (∀ a : Fin P.nPool, (cws.getD (mapOff + a.val) 0#64).toNat < mDedup) ∧
          (∀ m : Fin mDedup,
            (cws.getD (repOff + m.val) 0#64).toNat < P.nPool ∧
            f64IsFinite (cws.getD (drssOff + m.val) 0#64) = true ∧
            (0 : Rat) < f64ValRat (cws.getD (drssOff + m.val) 0#64) ∧
            (cws.getD (dkOff + m.val) 0#64).toNat ≤ P.kCap) then
        some
          { mDedup := mDedup
            hmPos := Nat.lt_of_lt_of_le Nat.zero_lt_one hOk.2.2.1
            bestIdx := ⟨bestIdx, hOk.2.2.2.2.1⟩
            tieTol := f64ValRat tolBit
            mapIdx := fun a => ⟨(cws.getD (mapOff + a.val) 0#64).toNat, hPay.1 a⟩
            repIdx := fun m => ⟨(cws.getD (repOff + m.val) 0#64).toNat, (hPay.2 m).1⟩
            rss := fun m => f64ValRat (cws.getD (drssOff + m.val) 0#64)
            cset := fun m =>
              let km := (cws.getD (dkOff + m.val) 0#64).toNat
              (List.range km).map fun t => (cws.getD (dcsetOff + m.val * P.kCap + t) 0#64).toNat }
      else none
    else none

/-- Exact `RUQ1_OUT` work-buffer decoder (`8 + 4*M' + 2*nComps` words). -/
@[expose] public def decodeRuqOutWords (P : RuqPoolSpec) (C : RuqCertSpec P)
    (wws : List (BitVec 64)) : Option (RuqOutSpec P C) :=
  let need := ruqOutHdrWords + 4 * C.mDedup + 2 * P.nComps
  if wws.length < need then none
  else
    let eloOff := ruqOutHdrWords
    let ehiOff := eloOff + C.mDedup
    let wloOff := ehiOff + C.mDedup
    let whiOff := wloOff + C.mDedup
    let ploOff := whiOff + C.mDedup
    let phiOff := ploOff + P.nComps
    let finOk :=
      wws.getD 0 0#64 == 1#64 && wws.getD 1 0#64 == 0#64 &&
      wws.getD 2 0#64 == BitVec.ofNat 64 C.mDedup &&
      wws.getD 3 0#64 == BitVec.ofNat 64 C.bestIdx.val &&
      f64IsFinite (wws.getD 4 0#64) && f64IsFinite (wws.getD 5 0#64) &&
      f64IsFinite (wws.getD 6 0#64) && f64IsFinite (wws.getD 7 0#64) &&
      (List.range C.mDedup).all (fun m =>
        f64IsFinite (wws.getD (eloOff + m) 0#64) &&
        f64IsFinite (wws.getD (ehiOff + m) 0#64) &&
        f64IsFinite (wws.getD (wloOff + m) 0#64) &&
        f64IsFinite (wws.getD (whiOff + m) 0#64)) &&
      (List.range P.nComps).all (fun c =>
        f64IsFinite (wws.getD (ploOff + c) 0#64) &&
        f64IsFinite (wws.getD (phiOff + c) 0#64))
    if !finOk then none
    else
      some
        { eRef := f64ValRat (wws.getD 4 0#64)
          zLo := f64ValRat (wws.getD 5 0#64)
          zHi := f64ValRat (wws.getD 6 0#64)
          tailHi := f64ValRat (wws.getD 7 0#64)
          ebicLo := fun m => f64ValRat (wws.getD (eloOff + m.val) 0#64)
          ebicHi := fun m => f64ValRat (wws.getD (ehiOff + m.val) 0#64)
          wLo := fun m => f64ValRat (wws.getD (wloOff + m.val) 0#64)
          wHi := fun m => f64ValRat (wws.getD (whiOff + m.val) 0#64)
          pipLo := fun c => f64ValRat (wws.getD (ploOff + c.val) 0#64)
          pipHi := fun c => f64ValRat (wws.getD (phiOff + c.val) 0#64) }

/-! ## 6. Exact Binary64 Constant Bounds for `iv_ln_f64` & `iv_exp_neg_f64` -/

theorem f64ValRat_ruqLn2Lo :
    f64ValRat ruqLn2LoBits =
      ((6243314768165358 : Nat) : Rat) / ((9007199254740992 : Nat) : Rat) := by
  have hs : f64Sign ruqLn2LoBits = false := by decide
  have he : f64Exp ruqLn2LoBits = 1022 := by decide
  have hm : f64Mant ruqLn2LoBits = 1739715140794862 := by decide
  unfold f64ValRat f64MagRat
  rw [hs, he, hm]
  simp only [Bool.false_eq_true, ↓reduceIte]
  change ((2 ^ 52 + 1739715140794862 : Nat) : Rat) * pow2Z (-53) = _
  rw [show (-53 : Int) = -((53 : Nat) : Int) from rfl, pow2Z_neg, pow2Z_ofNat, pow2Nat_eq_natCast]
  have h1 : (2 ^ 52 + 1739715140794862 : Nat) = 6243314768165358 := by decide
  have h2 : (2 ^ 53 : Nat) = 9007199254740992 := by decide
  rw [h1, h2, Rat.div_def, Rat.div_def, Rat.one_mul]

theorem f64ValRat_ruqLn2Hi :
    f64ValRat ruqLn2HiBits =
      ((6243314768165361 : Nat) : Rat) / ((9007199254740992 : Nat) : Rat) := by
  have hs : f64Sign ruqLn2HiBits = false := by decide
  have he : f64Exp ruqLn2HiBits = 1022 := by decide
  have hm : f64Mant ruqLn2HiBits = 1739715140794865 := by decide
  unfold f64ValRat f64MagRat
  rw [hs, he, hm]
  simp only [Bool.false_eq_true, ↓reduceIte]
  change ((2 ^ 52 + 1739715140794865 : Nat) : Rat) * pow2Z (-53) = _
  rw [show (-53 : Int) = -((53 : Nat) : Int) from rfl, pow2Z_neg, pow2Z_ofNat, pow2Nat_eq_natCast]
  have h1 : (2 ^ 52 + 1739715140794865 : Nat) = 6243314768165361 := by decide
  have h2 : (2 ^ 53 : Nat) = 9007199254740992 := by decide
  rw [h1, h2, Rat.div_def, Rat.div_def, Rat.one_mul]

theorem ruqLn2Lo_le_lnR_two :
    ofRat (R := R) (f64ValRat ruqLn2LoBits) ≤ lnR (ofRat 2) :=
  le_trans (ofRat_le (by
      rw [f64ValRat_ruqLn2Lo]
      exact r_div_le_div_nat (a := 6243314768165358) (b := 9007199254740992)
        (c := 6931471805599452) (d := 10000000000000000) (by decide) (by decide) (by decide)))
    (OrderedExpLogField.lnR_two_bounds (R := R)).1

theorem lnR_two_le_ruqLn2Hi :
    lnR (ofRat (R := R) 2) ≤ ofRat (f64ValRat ruqLn2HiBits) :=
  le_trans (OrderedExpLogField.lnR_two_bounds (R := R)).2
    (ofRat_le (by
      rw [f64ValRat_ruqLn2Hi]
      exact r_div_le_div_nat (a := 6931471805599454) (b := 10000000000000000)
        (c := 6243314768165361) (d := 9007199254740992) (by decide) (by decide) (by decide)))

theorem f64ValRat_ruqMinNorm : f64ValRat ruqMinNormBits = pow2Z (-1022) := by
  have hs : f64Sign ruqMinNormBits = false := by decide
  have he : f64Exp ruqMinNormBits = 1 := by decide
  have hm : f64Mant ruqMinNormBits = 0 := by decide
  unfold f64ValRat f64MagRat
  rw [hs, he, hm]
  simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
  rw [← pow2Nat_eq_natCast 52, ← pow2Z_ofNat 52, ← pow2Z_add]
  rfl

theorem f64ValRat_ruqPow2_54 : f64ValRat ruqPow2_54Bits = pow2Z 54 := by
  have hs : f64Sign ruqPow2_54Bits = false := by decide
  have he : f64Exp ruqPow2_54Bits = 1077 := by decide
  have hm : f64Mant ruqPow2_54Bits = 0 := by decide
  unfold f64ValRat f64MagRat
  rw [hs, he, hm]
  simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
  rw [← pow2Nat_eq_natCast 52, ← pow2Z_ofNat 52, ← pow2Z_add]
  rfl

theorem expR_neg_709_le_minNorm {x : R} (hx : ofRat (709 : Rat) ≤ x) :
    expR (-x) ≤ ofRat (f64ValRat ruqMinNormBits) := by
  rw [f64ValRat_ruqMinNorm]
  have h1022 : ofRat (R := R) ((1022 : Nat) : Rat) * lnR (ofRat 2) ≤ ofRat (709 : Rat) := by
    have hmul := mul_le_mul_of_nonneg_left (lnR_two_le_ruqLn2Hi (R := R))
      (ofRat_nonneg (by decide : (0 : Rat) ≤ ((1022 : Nat) : Rat)))
    refine le_trans hmul ?_
    rw [← ofRat_mul]
    exact ofRat_le (by
      rw [f64ValRat_ruqLn2Hi, Rat.div_def, ← Rat.mul_assoc, ← Rat.div_def,
        rat_div_le_iff (by decide : (0 : Rat) < ((9007199254740992 : Nat) : Rat)),
        ← Rat.natCast_mul, show (709 : Rat) = ((709 : Nat) : Rat) from rfl, ← Rat.natCast_mul]
      exact Rat.natCast_le_natCast.mpr (by decide))
  have hle : ofRat (R := R) ((1022 : Nat) : Rat) * lnR (ofRat 2) ≤ x := le_trans h1022 hx
  have hexp := expR_neg_anti hle
  rwa [expR_neg_nat_mul_ln2 (R := R) 1022] at hexp

end

#assert_std3 lnR_one
#assert_std3 lnR_div
#assert_std3 lnR_pow2Z
#assert_std3 lnR_choose_eq_sum
#assert_std3 expR_zero
#assert_std3 expR_neg
#assert_std3 expR_neg_ln2
#assert_std3 expR_neg_nat_mul_ln2
#assert_std3 expR_mono
#assert_std3 shortlex_adj_pairwise_ne
#assert_std3 eq_csetOf_of_strictlySorted_mem
#assert_std3 csetOf_replicate_invariant
#assert_std3 boltzmannWeightsR_shift_eq
#assert_std3 boltzmannWeightsR_sum_one
#assert_std3 boltzmannWeightsR_bounds
#assert_std3 compoundPipR_sum_eq_expected_k
#assert_std3 compoundPipR_bounds
#assert_std3 bwen_ruq_certified_R
#assert_std3 rashomon_global_tail_mass_bound_R
#assert_std3 rashomon_l0c1_pool_tail_mass_bound_R
#assert_std3 ruqLn2Lo_le_lnR_two
#assert_std3 lnR_two_le_ruqLn2Hi
#assert_std3 expR_neg_709_le_minNorm

end LeanQbe.T.Examples.NumOpt.Spec.Spectral.RashomonUq
