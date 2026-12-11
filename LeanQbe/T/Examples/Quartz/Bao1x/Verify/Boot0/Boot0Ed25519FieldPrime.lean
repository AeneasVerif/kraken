/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Crypto.Ed25519.Spec

/-!
# Kernel-Checked Primality of `p25519 = 2^255 - 19` & Prime Field `F_{p25519}`
(`LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0Ed25519FieldPrime`)

Strictly `<= std3` (`[propext, Classical.choice, Quot.sound]`), zero-`sorry`, zero-`native_decide`,
zero-`bv_decide`, Init-only primality proof of `p25519 = 2^255 - 19` and prime-field corollaries:

1. **`p25519_prime` (`IsPrime p25519`):** Proved via Morrison's `N + 1` theorem on
   `p25519 + 1 = 2 * (2^127 - 3) * (2^127 + 3)` using the Pell unit `(3, 2) ∈ (Z/pZ)[√2]` and a
   10-step Pocklington certificate for the two 95-bit prime factors.
2. **Prime-field `F_{p25519}` corollaries:** `feMul_cancel_left`, `feMul_cancel_right`,
   `feMul_eq_zero_iff`, exact Fermat inversion (`feMul_feInv`, `feInv_ne_zero`), and Euler-criterion
   non-squareness of the Ed25519 curve constant `edD` (`edD_nonsquare`).
-/

set_option autoImplicit false
set_option exponentiation.threshold 550

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0

open LeanQbe.T.Examples.Crypto.Ed25519

public section

/-! ## 1. Kernel-Checked Primality of `p25519` & Prime Field `F_{p25519}` -/

/-- Elementary primality predicate (Init-only, zero Mathlib dependency). -/
@[expose] def IsPrime (n : Nat) : Prop :=
  2 ≤ n ∧ ∀ d : Nat, d ∣ n → d = 1 ∨ d = n

private theorem isPrime_of_no_small_dvd {n : Nat} (h2 : 2 ≤ n)
    (hNo : ∀ d, 2 ≤ d → d * d ≤ n → ¬ (d ∣ n)) : IsPrime n := by
  refine ⟨h2, fun d hd => ?_⟩
  rcases hd with ⟨k, hk⟩
  by_cases hd0 : d = 0; · subst hd0; simp at hk; omega
  by_cases hd1 : d = 1; · exact Or.inl hd1
  by_cases hk1 : k = 1; · right; rw [hk, hk1, Nat.mul_one]
  · exfalso
    have hk0 : k ≠ 0 := by intro h0; subst h0; simp at hk; omega
    by_cases hle : d ≤ k
    · exact hNo d (by omega) (by rw [hk]; exact Nat.mul_le_mul_left d hle) ⟨k, hk⟩
    · exact hNo k (by omega) (by rw [hk]; exact Nat.mul_le_mul_right k (by omega : k ≤ d))
        ⟨d, by rw [hk, Nat.mul_comm]⟩

private theorem small_prime_check (n bound : Nat) (h2 : 2 ≤ n) (hb : n < bound * bound)
    (hAll : (List.range bound).all (fun d => d < 2 || n % d != 0) = true) : IsPrime n := by
  apply isPrime_of_no_small_dvd h2
  intro d hd2 hsq hdvd
  have hlt : d < bound := Classical.byContradiction fun hge => by
    have : bound * bound ≤ d * d := Nat.mul_le_mul (by omega) (by omega); omega
  have hB := List.all_eq_true.mp hAll d (List.mem_range.mpr hlt)
  simp only [Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at hB
  rcases hB with hB | hB
  · omega
  · exact hB (Nat.mod_eq_zero_of_dvd hdvd)

private theorem exists_prime_dvd {n : Nat} (h2 : 2 ≤ n) : ∃ p, IsPrime p ∧ p ∣ n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hp : IsPrime n
    · exact ⟨n, hp, Nat.dvd_refl n⟩
    · have hEx : ∃ d, d ∣ n ∧ d ≠ 1 ∧ d ≠ n := Classical.byContradiction fun hAll => by
        apply hp; refine ⟨h2, fun d hd => Classical.byContradiction fun hne => ?_⟩
        exact hAll ⟨d, hd, fun h1 => hne (Or.inl h1), fun h2 => hne (Or.inr h2)⟩
      rcases hEx with ⟨d, hd, hd1, hdn⟩
      have hdPos : 0 < d := Nat.pos_of_dvd_of_pos hd (by omega)
      have hdLt : d < n := Nat.lt_of_le_of_ne (Nat.le_of_dvd (by omega) hd) hdn
      obtain ⟨p, hpP, hpD⟩ := ih d hdLt (by omega)
      exact ⟨p, hpP, Nat.dvd_trans hpD hd⟩

private theorem exists_prime_dvd_le_sqrt {n : Nat} (h2 : 2 ≤ n) (hNot : ¬ IsPrime n) :
    ∃ r, IsPrime r ∧ r ∣ n ∧ r * r ≤ n := by
  have hEx : ∃ d, 2 ≤ d ∧ d * d ≤ n ∧ d ∣ n := Classical.byContradiction fun hNo =>
    hNot (isPrime_of_no_small_dvd h2 fun d hd2 hsq hdvd => hNo ⟨d, hd2, hsq, hdvd⟩)
  rcases hEx with ⟨d, hd2, hsq, hdvd⟩
  obtain ⟨r, hrP, hrD⟩ := exists_prime_dvd hd2
  have hrLe : r ≤ d := Nat.le_of_dvd (by omega) hrD
  exact ⟨r, hrP, Nat.dvd_trans hrD hdvd, Nat.le_trans (Nat.mul_le_mul hrLe hrLe) hsq⟩

private theorem prime_coprime_of_not_dvd {p a : Nat} (hp : IsPrime p) (hnd : ¬ (p ∣ a)) :
    Nat.Coprime p a := by
  unfold Nat.Coprime
  rcases hp.2 (Nat.gcd p a) (Nat.gcd_dvd_left p a) with h1 | hEq
  · exact h1
  · exfalso; apply hnd; rw [← hEq]; exact Nat.gcd_dvd_right p a

private theorem prime_coprime_of_ne {p q : Nat} (hp : IsPrime p) (hq : IsPrime q) (hne : p ≠ q) :
    Nat.Coprime p q :=
  prime_coprime_of_not_dvd hp fun h => by
    rcases hq.2 _ h with h1 | hEq
    · have := hp.1; omega
    · exact hne hEq

theorem prime_dvd_mul {p a b : Nat} (hp : IsPrime p) (h : p ∣ a * b) : p ∣ a ∨ p ∣ b := by
  by_cases ha : p ∣ a
  · exact Or.inl ha
  · exact Or.inr ((prime_coprime_of_not_dvd hp ha).dvd_of_dvd_mul_left h)

private theorem dvd_prime_pow_cases {q e d : Nat} (hq : IsPrime q) (h : d ∣ q ^ e) :
    ∃ j ≤ e, d = q ^ j := by
  induction e generalizing d with
  | zero => rw [Nat.pow_zero] at h; exact ⟨0, Nat.le_refl 0, Nat.eq_one_of_dvd_one h⟩
  | succ e ih =>
    by_cases hqd : q ∣ d
    · rcases hqd with ⟨d', rfl⟩
      rw [Nat.pow_succ, Nat.mul_comm (q ^ e) q] at h
      have hqPos : 0 < q := by have := hq.1; omega
      have h' : d' ∣ q ^ e := (Nat.mul_dvd_mul_iff_left hqPos).mp h
      obtain ⟨j, hj, rfl⟩ := ih h'
      exact ⟨j + 1, Nat.succ_le_succ hj, by rw [Nat.pow_succ, Nat.mul_comm]⟩
    · have hcop := (prime_coprime_of_not_dvd hq hqd).pow_left (e + 1)
      have h1 : d = 1 := by have := Nat.gcd_eq_right h; rw [Nat.Coprime] at hcop; omega
      exact ⟨0, Nat.zero_le _, h1⟩

private def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binom n k + binom n (k + 1)

private theorem binom_gt_zero {n k : Nat} (h : n < k) : binom n k = 0 := by
  induction n generalizing k with
  | zero => cases k with | zero => omega | succ k => rfl
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k => simp only [binom, ih (by omega : n < k), ih (by omega : n < k + 1), Nat.add_zero]

private theorem binom_self (n : Nat) : binom n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [binom, ih, binom_gt_zero (by omega : n < n + 1), Nat.add_zero]

private theorem binom_mul_eq (n k : Nat) :
    (k + 1) * binom (n + 1) (k + 1) = (n + 1) * binom n k := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => rfl
    | succ k => simp only [binom, Nat.zero_add, Nat.mul_zero]
  | succ n ih =>
    cases k with
    | zero =>
      have h1 : ∀ m, binom m 1 = m := by
        intro m; induction m with | zero => rfl | succ m ihm => simp [binom, ihm]; omega
      simp [binom, h1]; omega
    | succ k =>
      have hA := ih k; have hB := ih (k + 1)
      change (k + 2) * (binom (n + 1) (k + 1) + binom (n + 1) (k + 2)) =
        (n + 2) * (binom n k + binom n (k + 1))
      have hC : binom (n + 1) (k + 1) = binom n k + binom n (k + 1) := rfl
      grind

private theorem prime_dvd_binom {p k : Nat} (hp : IsPrime p) (hk1 : 1 ≤ k) (hkp : k < p) :
    p ∣ binom p k := by
  cases p with
  | zero => have := hp.1; omega
  | succ p' =>
    cases k with
    | zero => omega
    | succ k' =>
      have hdvd : (p' + 1) ∣ (k' + 1) * binom (p' + 1) (k' + 1) := ⟨binom p' k', binom_mul_eq p' k'⟩
      have hnd : ¬ ((p' + 1) ∣ (k' + 1)) := fun h => by have := Nat.le_of_dvd (by omega) h; omega
      exact (prime_coprime_of_not_dvd hp hnd).dvd_of_dvd_mul_left hdvd

/-! ### Quadratic Ring `Z[√2]`, Unified Frobenius, Pocklington, & Morrison `N + 1` -/

private def z2Add (a b : Int × Int) : Int × Int := (a.1 + b.1, a.2 + b.2)
private def z2Sc (c : Int) (a : Int × Int) : Int × Int := (c * a.1, c * a.2)
private def z2Mul (a b : Int × Int) : Int × Int :=
  (a.1 * b.1 + 2 * a.2 * b.2, a.1 * b.2 + a.2 * b.1)
private def z2Pow (a : Int × Int) : Nat → Int × Int
  | 0 => (1, 0)
  | n + 1 => z2Mul a (z2Pow a n)
private def z2Cong (r : Nat) (a b : Int × Int) : Prop :=
  a.1 % (r : Int) = b.1 % (r : Int) ∧ a.2 % (r : Int) = b.2 % (r : Int)

private theorem z2Mul_comm (a b : Int × Int) : z2Mul a b = z2Mul b a := by
  rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩; unfold z2Mul; congr 1 <;> grind
private theorem z2Mul_assoc (a b c : Int × Int) : z2Mul (z2Mul a b) c = z2Mul a (z2Mul b c) := by
  rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩; rcases c with ⟨c1, c2⟩
  unfold z2Mul; congr 1 <;> grind
private theorem z2Mul_one_left (a : Int × Int) : z2Mul (1, 0) a = a := by
  rcases a with ⟨a1, a2⟩; unfold z2Mul; congr 1 <;> grind
private theorem z2Mul_add_right (u v w : Int × Int) :
    z2Mul u (z2Add v w) = z2Add (z2Mul u v) (z2Mul u w) := by
  rcases u with ⟨u1, u2⟩; rcases v with ⟨v1, v2⟩; rcases w with ⟨w1, w2⟩
  unfold z2Mul z2Add; congr 1 <;> grind
private theorem z2Mul_sc (c : Int) (u v : Int × Int) :
    z2Mul u (z2Sc c v) = z2Sc c (z2Mul u v) := by
  rcases u with ⟨u1, u2⟩; rcases v with ⟨v1, v2⟩; unfold z2Mul z2Sc; congr 1 <;> grind

private theorem z2Pow_add (a : Int × Int) (m n : Nat) :
    z2Pow a (m + n) = z2Mul (z2Pow a m) (z2Pow a n) := by
  induction m with
  | zero => rw [Nat.zero_add, z2Pow, z2Mul_one_left]
  | succ m ih => rw [Nat.succ_add, z2Pow, z2Pow, ih, z2Mul_assoc]

private theorem z2Pow_mul (a : Int × Int) (m n : Nat) :
    z2Pow a (m * n) = z2Pow (z2Pow a m) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.mul_succ, z2Pow_add, z2Pow, ih, z2Mul_comm]

private theorem z2Pow_nat (k : Nat) : ∀ n, z2Pow ((k : Int), 0) n = (((k ^ n : Nat) : Int), 0)
  | 0 => rfl
  | n + 1 => by
    rw [z2Pow, z2Pow_nat k n]; unfold z2Mul; dsimp only; congr 1
    · rw [Nat.pow_succ', Int.natCast_mul]; grind
    · omega

private theorem z2Cong_add {r : Nat} {a a' b b' : Int × Int}
    (ha : z2Cong r a a') (hb : z2Cong r b b') : z2Cong r (z2Add a b) (z2Add a' b') :=
  ⟨by unfold z2Add; dsimp only; rw [Int.add_emod, ha.1, hb.1, ← Int.add_emod],
   by unfold z2Add; dsimp only; rw [Int.add_emod, ha.2, hb.2, ← Int.add_emod]⟩

private theorem z2Cong_mul {r : Nat} {a a' b b' : Int × Int}
    (ha : z2Cong r a a') (hb : z2Cong r b b') : z2Cong r (z2Mul a b) (z2Mul a' b') := by
  rcases ha with ⟨ha1, ha2⟩; rcases hb with ⟨hb1, hb2⟩
  unfold z2Cong z2Mul; dsimp only; constructor
  · rw [Int.add_emod, Int.mul_emod a.1, Int.mul_emod (2 * a.2), Int.mul_emod 2 a.2,
        ha1, ha2, hb1, hb2, ← Int.mul_emod 2 a'.2, ← Int.mul_emod (2 * a'.2),
        ← Int.mul_emod a'.1, ← Int.add_emod]
  · rw [Int.add_emod, Int.mul_emod a.1, Int.mul_emod a.2, ha1, ha2, hb1, hb2,
        ← Int.mul_emod a'.1, ← Int.mul_emod a'.2, ← Int.add_emod]

private theorem z2Cong_pow {r : Nat} {a b : Int × Int} (h : z2Cong r a b) (n : Nat) :
    z2Cong r (z2Pow a n) (z2Pow b n) := by
  induction n with | zero => exact ⟨rfl, rfl⟩ | succ n ih => exact z2Cong_mul h ih

private def z2BinomTerm (a b : Int × Int) (n m : Nat) : Int × Int :=
  z2Sc (binom n m) (z2Mul (z2Pow a (n - m)) (z2Pow b m))

private def z2BinomSum (a b : Int × Int) (n : Nat) : Nat → Int × Int
  | 0 => (0, 0)
  | m + 1 => z2Add (z2BinomSum a b n m) (z2BinomTerm a b n m)

private theorem z2Pow_add_binom (a b : Int × Int) (n : Nat) :
    z2Pow (z2Add a b) n = z2BinomSum a b n (n + 1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [z2Pow, ih, z2Mul_comm, z2Mul_add_right, z2Mul_comm _ a, z2Mul_comm _ b]
    have hD : ∀ m ≤ n + 1,
        z2Add (z2Mul a (z2BinomSum a b n m)) (z2Mul b (z2BinomSum a b n m)) =
          z2Add (z2BinomSum a b (n + 1) m)
            (if m = 0 then (0, 0)
             else z2Sc (binom n (m - 1)) (z2Mul (z2Pow a (n + 1 - m)) (z2Pow b m))) := by
      intro m hm; induction m with
      | zero => simp only [↓reduceIte, z2BinomSum, z2Add, z2Mul]; congr 1 <;> omega
      | succ m ihm =>
        have h1 := ihm (by omega)
        dsimp only [z2BinomSum]
        rw [z2Mul_add_right, z2Mul_add_right]
        have hRearr : ∀ u v w t : Int × Int, z2Add (z2Add u v) (z2Add w t) =
            z2Add (z2Add u w) (z2Add v t) := by
          intro ⟨u1, u2⟩ ⟨v1, v2⟩ ⟨w1, w2⟩ ⟨t1, t2⟩; unfold z2Add; congr 1 <;> omega
        rw [hRearr, h1]
        cases m with
        | zero =>
          simp only [↓reduceIte, Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, Nat.sub_self,
            Nat.sub_zero, binom, z2BinomTerm, z2BinomSum, z2Pow]
          have h0 : ∀ v : Int × Int, z2Add (0, 0) v = v := fun ⟨_, _⟩ => by
            unfold z2Add; congr 1 <;> omega
          have hS1 : ∀ v : Int × Int, z2Sc ((1 : Nat) : Int) v = v := fun ⟨_, _⟩ => by
            unfold z2Sc; congr 1 <;> omega
          rw [h0, h0, hS1, hS1, hS1, z2Mul_comm (z2Pow a n) (1, 0), z2Mul_one_left,
              show n + 1 - 1 = n by omega, z2Mul_comm b (1, 0), z2Mul_one_left,
              z2Mul_comm (z2Pow a n) b, z2Mul_comm (z2Mul a (z2Pow a n)) (1, 0), z2Mul_one_left, h0]
        | succ m =>
          simp only [Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ↓reduceIte,
            Nat.add_sub_cancel]
          have hTa : z2Mul a (z2BinomTerm a b n (m + 1)) =
              z2Sc (binom n (m + 1)) (z2Mul (z2Pow a (n - m)) (z2Pow b (m + 1))) := by
            dsimp only [z2BinomTerm]
            rw [z2Mul_sc, ← z2Mul_assoc, ← z2Pow, Nat.succ_eq_add_one,
                show n - (m + 1) + 1 = n - m by omega]
          have hTb : z2Mul b (z2BinomTerm a b n (m + 1)) =
              z2Sc (binom n (m + 1)) (z2Mul (z2Pow a (n - (m + 1))) (z2Pow b (m + 2))) := by
            dsimp only [z2BinomTerm]
            rw [z2Mul_sc, ← z2Mul_assoc, z2Mul_comm b (z2Pow a _), z2Mul_assoc, ← z2Pow]
          have hScAdd : ∀ c1 c2 : Nat, ∀ v : Int × Int,
              z2Add (z2Sc c1 v) (z2Sc c2 v) = z2Sc ((c1 + c2 : Nat) : Int) v := by
            intro c1 c2 ⟨v1, v2⟩; unfold z2Add z2Sc; rw [Int.natCast_add]; congr 1 <;> grind
          have hAssocA : ∀ u v w t : Int × Int, z2Add (z2Add u v) (z2Add w t) =
              z2Add (z2Add u (z2Add v w)) t := by
            intro ⟨u1, u2⟩ ⟨v1, v2⟩ ⟨w1, w2⟩ ⟨t1, t2⟩; unfold z2Add; congr 1 <;> omega
          rw [hTa, hTb, hAssocA, show n + 1 - (m + 1) = n - m by omega, hScAdd,
              show n + 1 - (m + 2) = n - (m + 1) by omega]
          simp only [z2BinomTerm, binom, show n + 1 - (m + 1) = n - m by omega]
    have hF := hD (n + 1) (Nat.le_refl _)
    simp only [Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel,
      Nat.sub_self, binom_self] at hF
    rw [hF]; simp only [z2BinomSum, z2BinomTerm, binom_self, Nat.sub_self]

private theorem z2Pow_add_cong_prime {r : Nat} (hr : IsPrime r) (a b : Int × Int) :
    z2Cong r (z2Pow (z2Add a b) r) (z2Add (z2Pow a r) (z2Pow b r)) := by
  rw [z2Pow_add_binom]; dsimp only [z2BinomSum]
  have hMid : ∀ m, 1 ≤ m → m ≤ r → z2Cong r (z2BinomSum a b r m) (z2Pow a r) := by
    intro m hm1 hmr; induction m with
    | zero => omega
    | succ m ih =>
      cases m with
      | zero =>
        dsimp only [z2BinomSum, z2BinomTerm, z2Add, z2Sc, z2Pow]
        rw [Nat.sub_zero, z2Mul_comm _ (1, 0), z2Mul_one_left]
        exact ⟨by simp [binom], by simp [binom]⟩
      | succ m =>
        have hPrev := ih (by omega) (by omega)
        dsimp only [z2BinomSum]
        rcases prime_dvd_binom hr (by omega : 1 ≤ m + 1) (by omega : m + 1 < r) with ⟨c, hc⟩
        have hZero : z2Cong r (z2BinomTerm a b r (m + 1)) (0, 0) := by
          dsimp only [z2BinomTerm]; rw [hc]; unfold z2Cong z2Sc; dsimp only; rw [Int.natCast_mul]
          exact ⟨by rw [Int.mul_assoc]; exact Int.mul_emod_right _ _,
                 by rw [Int.mul_assoc]; exact Int.mul_emod_right _ _⟩
        have hS := z2Cong_add hPrev hZero
        exact ⟨hS.1.trans (by simp [z2Add]), hS.2.trans (by simp [z2Add])⟩
  have hLast : z2BinomTerm a b r r = z2Pow b r := by
    dsimp only [z2BinomTerm]; rw [binom_self, Nat.sub_self, z2Pow, z2Mul_one_left]
    unfold z2Sc; cases z2Pow b r; simp
  rw [hLast]
  exact z2Cong_add (hMid r (by have := hr.1; omega) (Nat.le_refl r)) ⟨rfl, rfl⟩

private theorem fermat_pow_p {p : Nat} (hp : IsPrime p) (a : Nat) : a ^ p % p = a % p := by
  induction a with
  | zero => rw [Nat.zero_pow (by have := hp.1; omega)]
  | succ a ih =>
    have h := (z2Pow_add_cong_prime hp (a, 0) (1, 0)).1
    have hA : z2Add ((a : Int), 0) (1, 0) = (((a + 1 : Nat) : Int), 0) := by
      unfold z2Add; rw [Int.natCast_add]; rfl
    have h1p : z2Pow (1, 0) p = (((1 : Nat) : Int), 0) := by
      have := z2Pow_nat 1 p; rw [Nat.one_pow] at this; exact this
    rw [hA, z2Pow_nat, z2Pow_nat, h1p] at h
    unfold z2Add at h; dsimp only at h
    rw [← Int.natCast_add, ← Int.natCast_emod, ← Int.natCast_emod] at h
    have hNat := Int.ofNat.inj h
    rw [hNat, Nat.add_mod, ih, ← Nat.add_mod]

private theorem mod_add_cancel {x y r : Nat} (hr : 0 < r)
    (h : (x + y) % r = x % r) : y % r = 0 := by
  have hx := Nat.mod_lt x hr; have hy := Nat.mod_lt y hr
  rw [Nat.add_mod] at h
  by_cases hlt : x % r + y % r < r
  · rw [Nat.mod_eq_of_lt hlt] at h; omega
  · have hEq : (x % r + y % r) % r = (x % r + y % r) - r := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [hEq] at h; omega

private theorem mod_add_one_eq_one {x r : Nat} (hr : 2 ≤ r) (h : (x + 1) % r = 1) : x % r = 0 := by
  apply mod_add_cancel (x := 1) (by omega)
  rw [Nat.add_comm, h, Nat.mod_eq_of_lt (by omega)]

theorem prime_mul_cancel_left {p a b c : Nat} (hp : IsPrime p) (ha : ¬ (p ∣ a))
    (h : (a * b) % p = (a * c) % p) : b % p = c % p := by
  have hpPos : 0 < p := by have := hp.1; omega
  have hSub : ∀ x y : Nat, x < p → y < p → x ≤ y → (a * x) % p = (a * y) % p → x = y := by
    intro x y hx hy hle hxy
    have hDvd : p ∣ a * (y - x) := by
      have h2 : a * y = a * x + a * (y - x) := by rw [← Nat.mul_add, Nat.add_sub_of_le hle]
      rw [h2] at hxy
      exact Nat.dvd_of_mod_eq_zero (mod_add_cancel hpPos hxy.symm)
    rcases (prime_coprime_of_not_dvd hp ha).dvd_of_dvd_mul_left hDvd with ⟨k, hk⟩
    cases k with
    | zero => simp at hk; omega
    | succ k => have : p ≤ p * (k + 1) := Nat.le_mul_of_pos_right p (by omega); omega
  have hM : (a * (b % p)) % p = (a * (c % p)) % p := by
    rw [Nat.mul_mod a (b % p), Nat.mod_mod, ← Nat.mul_mod, h,
        Nat.mul_mod a (c % p), Nat.mod_mod, ← Nat.mul_mod]
  by_cases hle : b % p ≤ c % p
  · exact hSub _ _ (Nat.mod_lt b hpPos) (Nat.mod_lt c hpPos) hle hM
  · exact (hSub _ _ (Nat.mod_lt c hpPos) (Nat.mod_lt b hpPos) (by omega) hM.symm).symm

theorem fermat_little {p a : Nat} (hp : IsPrime p) (ha : ¬ (p ∣ a)) : a ^ (p - 1) % p = 1 := by
  have h1 : (a * a ^ (p - 1)) % p = (a * 1) % p := by
    rw [Nat.mul_one, ← Nat.pow_succ', Nat.succ_eq_add_one,
        show p - 1 + 1 = p by have := hp.1; omega]
    exact fermat_pow_p hp a
  have h2 := prime_mul_cancel_left hp ha h1
  rwa [Nat.mod_eq_of_lt (by have := hp.1; omega : 1 < p)] at h2

private theorem order_gcd_nat {r a : Nat} (hr : IsPrime r) :
    ∀ m n, a ^ m % r = 1 → a ^ n % r = 1 → a ^ (Nat.gcd m n) % r = 1 := by
  have hSub : ∀ x y, y ≤ x → a ^ x % r = 1 → a ^ y % r = 1 → a ^ (x - y) % r = 1 := by
    intro x y hle hx hy
    have hnd : ¬ (r ∣ a ^ y) := fun h => by
      have := Nat.mod_eq_zero_of_dvd h; rw [hy] at this; exact absurd this (by decide)
    have h1 : (a ^ y * a ^ (x - y)) % r = (a ^ y * 1) % r := by
      rw [← Nat.pow_add, Nat.add_sub_of_le hle, hx, Nat.mul_one, hy]
    have h2 := prime_mul_cancel_left hr hnd h1
    rwa [Nat.mod_eq_of_lt (by have := hr.1; omega : 1 < r)] at h2
  suffices ∀ s m n, m + n = s → a ^ m % r = 1 → a ^ n % r = 1 → a ^ (Nat.gcd m n) % r = 1 from
    fun m n hm hn => this (m + n) m n rfl hm hn
  intro s; induction s using Nat.strongRecOn with
  | ind s ih =>
    intro m n hsum hm hn
    cases n with
    | zero => simpa using hm
    | succ n' =>
      by_cases hle : n' + 1 ≤ m
      · have hG : Nat.gcd m (n' + 1) = Nat.gcd (m - (n' + 1)) (n' + 1) := by
          conv => lhs; rw [show m = (m - (n' + 1)) + (n' + 1) by omega, Nat.gcd_add_self_left]
        rw [hG]; exact ih (m - (n' + 1) + (n' + 1)) (by omega) _ _ rfl (hSub _ _ hle hm hn) hn
      · cases m with
        | zero => simpa using hn
        | succ m' =>
          rw [Nat.gcd_comm]
          have hG : Nat.gcd (n' + 1) (m' + 1) = Nat.gcd (n' + 1 - (m' + 1)) (m' + 1) := by
            conv => lhs; rw [show n' + 1 = (n' + 1 - (m' + 1)) + (m' + 1) by omega,
              Nat.gcd_add_self_left]
          rw [hG]; exact ih _ (by omega) _ _ rfl (hSub _ _ (by omega) hn hm) hm

private def powModF (N : Nat) : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, acc => acc % N
  | f + 1, base, e, acc =>
    if e = 0 then acc % N
    else powModF N f ((base * base) % N) (e / 2)
      (if e % 2 = 1 then (acc * base) % N else acc)

private theorem powModF_eq (N : Nat) : ∀ f base e acc, e < 2 ^ f →
    powModF N f base e acc = (acc * base ^ e) % N
  | 0, base, e, acc, he => by
    have h0 : e = 0 := by omega
    subst h0; simp [powModF]
  | f + 1, base, e, acc, he => by
    unfold powModF
    by_cases h0 : e = 0
    · subst h0; simp
    · simp only [h0, ↓reduceIte]
      rw [powModF_eq N f _ _ _ (by rw [Nat.pow_succ] at he; omega)]
      rcases Nat.mod_two_eq_zero_or_one e with hm | hm
      · simp only [hm, Nat.zero_ne_one, ↓reduceIte]
        rw [Nat.mul_mod acc ((base * base % N) ^ (e / 2)), ← Nat.pow_mod, ← Nat.mul_mod,
            ← Nat.pow_two, ← Nat.pow_mul, show 2 * (e / 2) = e by omega]
      · simp only [hm, ↓reduceIte]
        rw [Nat.mul_mod (acc * base % N) ((base * base % N) ^ (e / 2)), Nat.mod_mod,
            ← Nat.pow_mod, ← Nat.mul_mod, ← Nat.pow_two, ← Nat.pow_mul, Nat.mul_assoc,
            ← Nat.pow_succ', Nat.succ_eq_add_one, show 2 * (e / 2) + 1 = e by omega]

private theorem prime_pow_dvd_of_order_div {N r a q e g inv : Nat}
    (hr : IsPrime r) (hq : IsPrime q) (hrN : r ∣ N) (hqe : q ^ e ∣ N - 1) (hg : g ∣ N - 1)
    (hag : a ^ g % r = 1)
    (hInv : ((a ^ ((N - 1) / q) % N + N - 1) * inv) % N = 1) : q ^ e ∣ g := by
  cases e with
  | zero => exact Nat.one_dvd g
  | succ e' =>
    have hqPos : 0 < q := by have := hq.1; omega
    obtain ⟨j, hj, hgd⟩ := dvd_prime_pow_cases hq (Nat.gcd_dvd_right g (q ^ (e' + 1)))
    by_cases hEq : j = e' + 1
    · rw [← hEq, ← hgd]; exact Nat.gcd_dvd_left g (q ^ (e' + 1))
    · exfalso
      rcases hqe with ⟨M, hM⟩
      have hDivQ : (N - 1) / q = q ^ e' * M := by
        rw [hM, Nat.pow_succ, Nat.mul_right_comm, Nat.mul_div_cancel _ hqPos]
      rcases (hgd ▸ Nat.gcd_dvd_left g (q ^ (e' + 1))) with ⟨g', hg'⟩
      have hCopG : ¬ (q ∣ g') := fun ⟨g'', hg''⟩ => by
        have hP1 : q ^ (j + 1) ∣ g := ⟨g'', by rw [hg', hg'', Nat.pow_succ]; grind⟩
        have hP2 : q ^ (j + 1) ∣ q ^ (e' + 1) :=
          ⟨q ^ (e' - j), by rw [← Nat.pow_add, show j + 1 + (e' - j) = e' + 1 by omega]⟩
        have hLe := Nat.le_of_dvd (Nat.pow_pos hqPos) (hgd ▸ Nat.dvd_gcd hP1 hP2)
        have hLt : q ^ j < q ^ (j + 1) := by
          rw [Nat.pow_succ]; have := hq.1; have hp := Nat.pow_pos hqPos (n := j)
          calc q ^ j = q ^ j * 1 := (Nat.mul_one _).symm
            _ < q ^ j * q := Nat.mul_lt_mul_of_pos_left (by omega) hp
        omega
      have hg'Dvd : g' ∣ q ^ (e' + 1 - j) * M := (Nat.mul_dvd_mul_iff_left (Nat.pow_pos hqPos)).mp
        (by rw [← Nat.mul_assoc, ← Nat.pow_add, show j + (e' + 1 - j) = e' + 1 by omega,
                ← hM, ← hg']; exact hg)
      have hg'M : g' ∣ M :=
        ((prime_coprime_of_not_dvd hq hCopG).symm.pow_right _).dvd_of_dvd_mul_left hg'Dvd
      have hgDvdDiv : g ∣ (N - 1) / q := by
        rw [hDivQ, hg']
        exact Nat.mul_dvd_mul
          ⟨q ^ (e' - j), by rw [← Nat.pow_add, show j + (e' - j) = e' by omega]⟩ hg'M
      rcases hgDvdDiv with ⟨k, hk⟩
      have hOne : a ^ ((N - 1) / q) % r = 1 := by
        rw [hk, Nat.pow_mul, Nat.pow_mod, hag, Nat.one_pow,
            Nat.mod_eq_of_lt (by have := hr.1; omega)]
      have h1Mod : ((a ^ ((N - 1) / q) % N + N - 1) * inv) % r = 1 := by
        rw [← Nat.mod_mod_of_dvd _ hrN, hInv, Nat.mod_eq_of_lt (by have := hr.1; omega)]
      have h0Mod : (a ^ ((N - 1) / q) % N + N - 1) % r = 0 := by
        have hNPos : 1 ≤ N := by
          rcases hrN with ⟨k, rfl⟩; cases k with
          | zero => simp at hInv
          | succ k =>
            have hr2 := hr.1
            calc 1 ≤ r * 1 := by omega
              _ ≤ r * (k + 1) := Nat.mul_le_mul_left r (by omega)
        have hModEq : ((a ^ ((N - 1) / q) % N + N - 1) + 1) % r = 1 := by
          rw [show (a ^ ((N - 1) / q) % N + N - 1) + 1 = a ^ ((N - 1) / q) % N + N by omega,
              Nat.add_mod, Nat.mod_mod_of_dvd _ hrN, hOne, Nat.mod_eq_zero_of_dvd hrN,
              Nat.add_zero, Nat.mod_eq_of_lt (by have := hr.1; omega)]
        exact mod_add_one_eq_one hr.1 hModEq
      rw [Nat.mul_mod, h0Mod, Nat.zero_mul, Nat.zero_mod] at h1Mod
      exact absurd h1Mod (by decide)

private theorem pocklington_step {N r a f q e inv : Nat}
    (hN2 : 2 ≤ N) (hr : IsPrime r) (hrN : r ∣ N) (hq : IsPrime q)
    (hDiv : (N - 1) % (q ^ e) = 0) (hF : N - 1 < 2 ^ f)
    (hPow1 : powModF N f a (N - 1) 1 = 1)
    (hInv : ((powModF N f a ((N - 1) / q) 1 + N - 1) * inv) % N = 1) :
    q ^ e ∣ r - 1 := by
  have ha1 : a ^ (N - 1) % r = 1 := by
    have h := powModF_eq N f a (N - 1) 1 hF
    rw [hPow1, Nat.one_mul] at h
    have h2 := congrArg (· % r) h
    rw [Nat.mod_mod_of_dvd _ hrN, Nat.mod_eq_of_lt (by have := hr.1; omega)] at h2
    exact h2.symm
  have hnd : ¬ (r ∣ a) := fun h => by
    have hdPow : r ∣ a ^ (N - 1) := by
      cases hM : N - 1 with
      | zero => omega
      | succ k =>
        rw [Nat.pow_succ']; rcases h with ⟨c, rfl⟩
        exact ⟨c * (r * c) ^ k, by rw [Nat.mul_assoc]⟩
    have : a ^ (N - 1) % r = 0 := Nat.mod_eq_zero_of_dvd hdPow
    rw [ha1] at this; exact absurd this (by decide)
  have hg1 := order_gcd_nat hr (N - 1) (r - 1) ha1 (fermat_little hr hnd)
  rw [powModF_eq N f a ((N - 1) / q) 1 (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hF),
      Nat.one_mul] at hInv
  exact Nat.dvd_trans (prime_pow_dvd_of_order_div hr hq hrN (Nat.dvd_of_mod_eq_zero hDiv)
    (Nat.gcd_dvd_left _ _) hg1 hInv) (Nat.gcd_dvd_right _ _)

private theorem pocklington1 {N q a inv f : Nat}
    (hN2 : 2 ≤ N) (hq : IsPrime q) (hDiv : (N - 1) % q = 0) (hSq : N < q * q) (hF : N - 1 < 2 ^ f)
    (hPow1 : powModF N f a (N - 1) 1 = 1)
    (hInv : ((powModF N f a ((N - 1) / q) 1 + N - 1) * inv) % N = 1) : IsPrime N :=
  Classical.byContradiction fun hNot => by
    obtain ⟨r, hrP, hrN, hrSq⟩ := exists_prime_dvd_le_sqrt hN2 hNot
    have hqR : q ∣ r - 1 := by
      simpa using pocklington_step (e := 1) hN2 hrP hrN hq (by simpa using hDiv) hF hPow1 hInv
    have hLe := Nat.le_of_dvd (by have := hrP.1; omega) hqR
    have : q * q ≤ r * r := Nat.mul_le_mul (by omega) (by omega); omega

private theorem pocklington2 {N q1 e1 q2 e2 a inv1 inv2 f : Nat}
    (hN2 : 2 ≤ N) (hq1 : IsPrime q1) (hq2 : IsPrime q2) (hne : q1 ≠ q2)
    (hD1 : (N - 1) % (q1 ^ e1) = 0) (hD2 : (N - 1) % (q2 ^ e2) = 0)
    (hSq : N < (q1 ^ e1 * q2 ^ e2) * (q1 ^ e1 * q2 ^ e2)) (hF : N - 1 < 2 ^ f)
    (hPow1 : powModF N f a (N - 1) 1 = 1)
    (hI1 : ((powModF N f a ((N - 1) / q1) 1 + N - 1) * inv1) % N = 1)
    (hI2 : ((powModF N f a ((N - 1) / q2) 1 + N - 1) * inv2) % N = 1) : IsPrime N :=
  Classical.byContradiction fun hNot => by
    obtain ⟨r, hrP, hrN, hrSq⟩ := exists_prime_dvd_le_sqrt hN2 hNot
    have d1 := pocklington_step hN2 hrP hrN hq1 hD1 hF hPow1 hI1
    have d2 := pocklington_step hN2 hrP hrN hq2 hD2 hF hPow1 hI2
    have hCop := ((prime_coprime_of_ne hq1 hq2 hne).pow_left e1).pow_right e2
    have hLe := Nat.le_of_dvd (by have := hrP.1; omega) (hCop.mul_dvd_of_dvd_of_dvd d1 d2)
    have : (q1 ^ e1 * q2 ^ e2) * (q1 ^ e1 * q2 ^ e2) ≤ r * r := Nat.mul_le_mul (by omega) (by omega)
    omega

private theorem pocklington4 {N q1 q2 q3 q4 a i1 i2 i3 i4 f : Nat}
    (hN2 : 2 ≤ N) (hq1 : IsPrime q1) (hq2 : IsPrime q2) (hq3 : IsPrime q3) (hq4 : IsPrime q4)
    (hne : q1 ≠ q2 ∧ q1 ≠ q3 ∧ q1 ≠ q4 ∧ q2 ≠ q3 ∧ q2 ≠ q4 ∧ q3 ≠ q4)
    (hD1 : (N - 1) % q1 = 0) (hD2 : (N - 1) % q2 = 0)
    (hD3 : (N - 1) % q3 = 0) (hD4 : (N - 1) % q4 = 0)
    (hSq : N < (q1 * q2 * q3 * q4) * (q1 * q2 * q3 * q4)) (hF : N - 1 < 2 ^ f)
    (hPow1 : powModF N f a (N - 1) 1 = 1)
    (hI1 : ((powModF N f a ((N - 1) / q1) 1 + N - 1) * i1) % N = 1)
    (hI2 : ((powModF N f a ((N - 1) / q2) 1 + N - 1) * i2) % N = 1)
    (hI3 : ((powModF N f a ((N - 1) / q3) 1 + N - 1) * i3) % N = 1)
    (hI4 : ((powModF N f a ((N - 1) / q4) 1 + N - 1) * i4) % N = 1) : IsPrime N :=
  Classical.byContradiction fun hNot => by
    obtain ⟨r, hrP, hrN, hrSq⟩ := exists_prime_dvd_le_sqrt hN2 hNot
    have d1 : q1 ∣ r - 1 := by
      simpa using pocklington_step (e := 1) hN2 hrP hrN hq1 (by simpa using hD1) hF hPow1 hI1
    have d2 : q2 ∣ r - 1 := by
      simpa using pocklington_step (e := 1) hN2 hrP hrN hq2 (by simpa using hD2) hF hPow1 hI2
    have d3 : q3 ∣ r - 1 := by
      simpa using pocklington_step (e := 1) hN2 hrP hrN hq3 (by simpa using hD3) hF hPow1 hI3
    have d4 : q4 ∣ r - 1 := by
      simpa using pocklington_step (e := 1) hN2 hrP hrN hq4 (by simpa using hD4) hF hPow1 hI4
    have c12 := prime_coprime_of_ne hq1 hq2 hne.1
    have c123 := (prime_coprime_of_ne hq1 hq3 hne.2.1).mul_left
      (prime_coprime_of_ne hq2 hq3 hne.2.2.2.1)
    have c1234 := ((prime_coprime_of_ne hq1 hq4 hne.2.2.1).mul_left
      (prime_coprime_of_ne hq2 hq4 hne.2.2.2.2.1)).mul_left
      (prime_coprime_of_ne hq3 hq4 hne.2.2.2.2.2)
    have hProd := c1234.mul_dvd_of_dvd_of_dvd
      (c123.mul_dvd_of_dvd_of_dvd (c12.mul_dvd_of_dvd_of_dvd d1 d2) d3) d4
    have hLe := Nat.le_of_dvd (by have := hrP.1; omega) hProd
    have : (q1 * q2 * q3 * q4) * (q1 * q2 * q3 * q4) ≤ r * r := Nat.mul_le_mul (by omega) (by omega)
    omega

private theorem z2Pow_pell_inv (n : Nat) : z2Mul (z2Pow (3, 2) n) (z2Pow (3, -2) n) = (1, 0) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [z2Pow, z2Pow, show z2Mul (z2Mul (3, 2) (z2Pow (3, 2) n)) (z2Mul (3, -2) (z2Pow (3, -2) n)) =
      z2Mul (z2Mul (3, 2) (3, -2)) (z2Mul (z2Pow (3, 2) n) (z2Pow (3, -2) n)) by
        rw [z2Mul_assoc, ← z2Mul_assoc (z2Pow (3, 2) n), z2Mul_comm (z2Pow (3, 2) n) (3, -2),
            z2Mul_assoc, ← z2Mul_assoc]]
    rw [ih]; rfl

private theorem z2Pow_pell_frob {r : Nat} (hr : IsPrime r) (hOdd : r % 2 = 1) :
    z2Cong r (z2Pow (3, 2) (r - 1)) (1, 0) ∨ z2Cong r (z2Pow (3, 2) (r + 1)) (1, 0) := by
  have hP2Even : ∀ k : Nat, z2Pow (0, 2) (2 * k) = (((2 ^ (3 * k) : Nat) : Int), 0) := by
    intro k; induction k with
    | zero => rfl
    | succ k ih =>
      rw [show 2 * (k + 1) = 2 + 2 * k by omega, z2Pow_add, ih]
      change z2Mul (8, 0) (((2 ^ (3 * k) : Nat) : Int), 0) = _
      unfold z2Mul; dsimp only; congr 1
      · rw [show 3 * (k + 1) = 3 + 3 * k by omega, Nat.pow_add, Int.natCast_mul]; grind
      · omega
  have hP2Odd : ∀ k : Nat, z2Pow (0, 2) (2 * k + 1) = (0, ((2 ^ (3 * k + 1) : Nat) : Int)) := by
    intro k; rw [show 2 * k + 1 = 1 + 2 * k by omega, z2Pow_add, hP2Even k]
    change z2Mul (0, 2) (((2 ^ (3 * k) : Nat) : Int), 0) = _
    unfold z2Mul; dsimp only; congr 1
    · omega
    · rw [Nat.pow_succ', Int.natCast_mul]; grind
  have hFrob : z2Cong r (z2Pow (3, 2) r) (3, 2 * ((2 ^ ((r - 1) / 2) : Nat) : Int)) := by
    have h0 := z2Pow_add_cong_prime hr (((3 : Nat) : Int), 0) (0, 2)
    change z2Cong r (z2Pow (3, 2) r) (z2Add (z2Pow (((3 : Nat) : Int), 0) r) (z2Pow (0, 2) r)) at h0
    rw [z2Pow_nat 3 r, show r = 2 * ((r - 1) / 2) + 1 by omega, hP2Odd ((r - 1) / 2),
        show 2 * ((r - 1) / 2) + 1 = r by omega] at h0
    unfold z2Add at h0; dsimp only at h0; refine ⟨?_, ?_⟩
    · rw [h0.1, Int.add_zero, ← Int.natCast_emod, fermat_pow_p hr 3, Int.natCast_emod]; rfl
    · rw [h0.2, Int.zero_add,
          show 3 * ((r - 1) / 2) + 1 = r + (r - 1) / 2 by omega, Nat.pow_add,
          ← Int.natCast_emod, Nat.mul_mod, fermat_pow_p hr 2, ← Nat.mul_mod,
          Int.natCast_emod, Int.natCast_mul]; rfl
  have hnd2 : ¬ (r ∣ 2) := fun h => by have := Nat.le_of_dvd (by decide) h; have := hr.1; omega
  have hSq1 : (2 ^ ((r - 1) / 2) * 2 ^ ((r - 1) / 2)) % r = 1 := by
    rw [← Nat.pow_add, show (r - 1) / 2 + (r - 1) / 2 = r - 1 by omega]; exact fermat_little hr hnd2
  have hProd0 : r ∣ (2 ^ ((r - 1) / 2) - 1) * (2 ^ ((r - 1) / 2) + 1) := by
    have hPos : 1 ≤ 2 ^ ((r - 1) / 2) := Nat.one_le_two_pow
    have hDiff : (2 ^ ((r - 1) / 2) - 1) * (2 ^ ((r - 1) / 2) + 1) + 1 =
        2 ^ ((r - 1) / 2) * 2 ^ ((r - 1) / 2) := by
      let x := 2 ^ ((r - 1) / 2)
      have h1 : (x - 1) * (x + 1) + (x + 1) = x * (x + 1) := by
        rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hPos]
      have h2 : x * (x + 1) = x * x + x := by rw [Nat.mul_add, Nat.mul_one]
      change (x - 1) * (x + 1) + 1 = x * x
      omega
    apply Nat.dvd_of_mod_eq_zero
    exact mod_add_one_eq_one hr.1 (by rw [hDiff, hSq1])
  rcases prime_dvd_mul hr hProd0 with ⟨k, hk⟩ | ⟨k, hk⟩
  · left
    have hPos : 1 ≤ 2 ^ ((r - 1) / 2) := Nat.one_le_two_pow
    have hE1 : ((2 ^ ((r - 1) / 2) : Nat) : Int) % r = 1 % r := by
      have hEq : 2 ^ ((r - 1) / 2) = 1 + k * r := by rw [Nat.mul_comm k r]; omega
      rw [hEq, Int.natCast_add, Int.natCast_mul, Int.add_mul_emod_self_right]; rfl
    have hFr1 : z2Cong r (z2Pow (3, 2) r) (3, 2) :=
      ⟨hFrob.1, hFrob.2.trans (by rw [Int.mul_emod, hE1, ← Int.mul_emod, Int.mul_one])⟩
    have hMul := z2Cong_mul hFr1 (⟨rfl, rfl⟩ : z2Cong r (3, -2) (3, -2))
    have hStep : z2Mul (z2Pow (3, 2) r) (3, -2) = z2Pow (3, 2) (r - 1) := by
      have hrE : r = (r - 1) + 1 := by have := hr.1; omega
      conv => lhs; rw [hrE]
      rw [z2Pow_add, z2Pow, z2Pow, z2Mul_comm (3, 2) (1, 0), z2Mul_one_left,
          z2Mul_assoc, show z2Mul (3, 2) (3, -2) = (1, 0) from rfl, z2Mul_comm, z2Mul_one_left]
    rw [hStep] at hMul; exact hMul
  · right
    have hEm1 : ((2 ^ ((r - 1) / 2) : Nat) : Int) % r = (-1 : Int) % r := by
      have hEq : ((2 ^ ((r - 1) / 2) : Nat) : Int) = -1 + (k : Int) * r := by
        have hkI : ((2 ^ ((r - 1) / 2) : Nat) : Int) + 1 = (r : Int) * (k : Int) := by
          rw [← Int.natCast_mul, ← hk]; rw [Int.natCast_add]; rfl
        grind
      rw [hEq, Int.add_mul_emod_self_right]
    have hFrM : z2Cong r (z2Pow (3, 2) r) (3, -2) :=
      ⟨hFrob.1, hFrob.2.trans (by rw [Int.mul_emod, hEm1, ← Int.mul_emod]; rfl)⟩
    exact z2Cong_mul (⟨rfl, rfl⟩ : z2Cong r (3, 2) (3, 2)) hFrM

private theorem z2Order_gcd {r : Nat} :
    ∀ m n, z2Cong r (z2Pow (3, 2) m) (1, 0) → z2Cong r (z2Pow (3, 2) n) (1, 0) →
      z2Cong r (z2Pow (3, 2) (Nat.gcd m n)) (1, 0) := by
  have hSub : ∀ a b, b ≤ a → z2Cong r (z2Pow (3, 2) a) (1, 0) →
      z2Cong r (z2Pow (3, 2) b) (1, 0) → z2Cong r (z2Pow (3, 2) (a - b)) (1, 0) := by
    intro a b hle ha hb
    have h1 := z2Cong_mul hb (⟨rfl, rfl⟩ : z2Cong r (z2Pow (3, -2) b) (z2Pow (3, -2) b))
    rw [z2Pow_pell_inv, z2Mul_one_left] at h1
    have h2 := z2Cong_mul ha ⟨h1.1.symm, h1.2.symm⟩
    rw [show a = (a - b) + b by omega, z2Pow_add, z2Mul_assoc, z2Pow_pell_inv,
        z2Mul_comm _ (1, 0), z2Mul_one_left, z2Mul_one_left] at h2
    exact h2
  suffices ∀ s m n, m + n = s → z2Cong r (z2Pow (3, 2) m) (1, 0) →
      z2Cong r (z2Pow (3, 2) n) (1, 0) → z2Cong r (z2Pow (3, 2) (Nat.gcd m n)) (1, 0) from
    fun m n hm hn => this (m + n) m n rfl hm hn
  intro s; induction s using Nat.strongRecOn with
  | ind s ih =>
    intro m n hsum hm hn
    cases n with
    | zero => simpa using hm
    | succ n' =>
      by_cases hle : n' + 1 ≤ m
      · have hG : Nat.gcd m (n' + 1) = Nat.gcd (m - (n' + 1)) (n' + 1) := by
          conv => lhs; rw [show m = (m - (n' + 1)) + (n' + 1) by omega, Nat.gcd_add_self_left]
        rw [hG]; exact ih _ (by omega) _ _ rfl (hSub _ _ hle hm hn) hn
      · cases m with
        | zero => simpa using hn
        | succ m' =>
          rw [Nat.gcd_comm]
          have hG : Nat.gcd (n' + 1) (m' + 1) = Nat.gcd (n' + 1 - (m' + 1)) (m' + 1) := by
            conv => lhs; rw [show n' + 1 = (n' + 1 - (m' + 1)) + (m' + 1) by omega,
              Nat.gcd_add_self_left]
          rw [hG]; exact ih _ (by omega) _ _ rfl (hSub _ _ (by omega) hn hm) hm

private def rMul (N : Nat) (a b : Nat × Nat) : Nat × Nat :=
  ((a.1 * b.1 + 2 * a.2 * b.2) % N, (a.1 * b.2 + a.2 * b.1) % N)

private def rPowF (N : Nat) : Nat → Nat × Nat → Nat → Nat × Nat → Nat × Nat
  | 0, _, _, acc => (acc.1 % N, acc.2 % N)
  | f + 1, base, e, acc =>
    if e = 0 then (acc.1 % N, acc.2 % N)
    else rPowF N f (rMul N base base) (e / 2) (if e % 2 = 1 then rMul N acc base else acc)

private theorem rPowF_cong (N : Nat) : ∀ f base e acc, e < 2 ^ f →
    z2Cong N ((rPowF N f base e acc).1, (rPowF N f base e acc).2)
      (z2Mul (acc.1, acc.2) (z2Pow (base.1, base.2) e))
  | 0, base, e, acc, he => by
    have h0 : e = 0 := by omega
    subst h0; unfold rPowF z2Pow z2Cong z2Mul; dsimp only
    exact ⟨by simp [Int.natCast_emod], by simp [Int.natCast_emod]⟩
  | f + 1, base, e, acc, he => by
    unfold rPowF
    by_cases h0 : e = 0
    · subst h0; simp only [↓reduceIte, z2Pow, z2Cong, z2Mul]
      exact ⟨by simp [Int.natCast_emod], by simp [Int.natCast_emod]⟩
    · simp only [h0, ↓reduceIte]
      have hMulCong : ∀ u v : Nat × Nat,
          z2Cong N ((rMul N u v).1, (rMul N u v).2) (z2Mul (u.1, u.2) (v.1, v.2)) := by
        intro u v; unfold rMul z2Cong z2Mul; dsimp only
        rw [Int.natCast_emod, Int.natCast_emod, Int.emod_emod, Int.emod_emod]
        exact ⟨by simp only [Int.natCast_add, Int.natCast_mul, Int.mul_assoc]; rfl,
               by simp only [Int.natCast_add, Int.natCast_mul]⟩
      have hBase : z2Cong N ((rMul N base base).1, (rMul N base base).2)
          (z2Pow (base.1, base.2) 2) := by
        have h1 := hMulCong base base
        have h2 : z2Pow (base.1, base.2) 2 = z2Mul (base.1, base.2) (base.1, base.2) := by
          rw [z2Pow, z2Pow, z2Pow, z2Mul_comm _ (1, 0), z2Mul_one_left]
        rwa [h2]
      have hPow2 := z2Cong_pow hBase (e / 2); rw [← z2Pow_mul] at hPow2
      have hdiv : e / 2 < 2 ^ f := by rw [Nat.pow_succ] at he; omega
      rcases Nat.mod_two_eq_zero_or_one e with hm | hm
      · simp only [hm, Nat.zero_ne_one, ↓reduceIte]
        have ih := rPowF_cong N f (rMul N base base) (e / 2) acc hdiv
        have hM := z2Cong_mul (⟨rfl, rfl⟩ : z2Cong N (acc.1, acc.2) (acc.1, acc.2)) hPow2
        rw [show 2 * (e / 2) = e by omega] at hM; exact ⟨ih.1.trans hM.1, ih.2.trans hM.2⟩
      · simp only [hm, ↓reduceIte]
        have ih := rPowF_cong N f (rMul N base base) (e / 2) (rMul N acc base) hdiv
        have hM := z2Cong_mul (hMulCong acc base) hPow2
        rw [z2Mul_assoc, ← z2Pow, Nat.succ_eq_add_one, show 2 * (e / 2) + 1 = e by omega] at hM
        exact ⟨ih.1.trans hM.1, ih.2.trans hM.2⟩

private theorem morrison2 {N q1 q2 inv1 inv2 f : Nat}
    (hN2 : 2 ≤ N) (hOddN : N % 2 = 1) (hq1 : IsPrime q1) (hq2 : IsPrime q2) (hne : q1 ≠ q2)
    (hD1 : (N + 1) % q1 = 0) (hD2 : (N + 1) % q2 = 0)
    (hSq : N < (q1 * q2 - 1) * (q1 * q2 - 1)) (hF : N + 1 < 2 ^ f)
    (hFull : rPowF N f (3, 2) (N + 1) (1, 0) = (1, 0))
    (hI1 : ((rPowF N f (3, 2) ((N + 1) / q1) (1, 0)).2 * inv1) % N = 1)
    (hI2 : ((rPowF N f (3, 2) ((N + 1) / q2) (1, 0)).2 * inv2) % N = 1) : IsPrime N :=
  Classical.byContradiction fun hNot => by
    obtain ⟨r, hrP, hrN, hrSq⟩ := exists_prime_dvd_le_sqrt hN2 hNot
    have hrOdd : r % 2 = 1 := by
      rcases hrN with ⟨k, hk⟩
      rcases Nat.mod_two_eq_zero_or_one r with h0 | h1
      · exfalso; have : N % 2 = 0 := by rw [hk, Nat.mul_mod, h0]; simp
        omega
      · exact h1
    have z2Cong_of_dvd : ∀ {a b : Int × Int}, z2Cong N a b → z2Cong r a b := fun h => by
      rcases hrN with ⟨k, hk⟩
      have hDvd : (r : Int) ∣ (N : Int) := ⟨k, by rw [hk, Int.natCast_mul]⟩
      exact ⟨by rw [← Int.emod_emod_of_dvd _ hDvd, h.1, Int.emod_emod_of_dvd _ hDvd],
             by rw [← Int.emod_emod_of_dvd _ hDvd, h.2, Int.emod_emod_of_dvd _ hDvd]⟩
    have hFullZ : z2Cong r (z2Pow (3, 2) (N + 1)) (1, 0) := by
      have h := z2Cong_of_dvd (rPowF_cong N f (3, 2) (N + 1) (1, 0) hF)
      rw [hFull] at h
      change z2Cong r (1, 0) (z2Mul (1, 0) (z2Pow (3, 2) (N + 1))) at h
      rw [z2Mul_one_left] at h; exact ⟨h.1.symm, h.2.symm⟩
    have hQDiv : ∀ {q inv m}, IsPrime q → (N + 1) % q = 0 →
        ((rPowF N f (3, 2) ((N + 1) / q) (1, 0)).2 * inv) % N = 1 →
        z2Cong r (z2Pow (3, 2) m) (1, 0) → q ∣ Nat.gcd (N + 1) m := fun {q inv m} hq hDq hIq hm =>
      Classical.byContradiction fun hnd => by
        have hg := z2Order_gcd (N + 1) m hFullZ hm
        have hN1 : q * ((N + 1) / q) = N + 1 := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hDq)
        have hGDiv : Nat.gcd (N + 1) m ∣ (N + 1) / q := by
          have h1 : Nat.gcd (N + 1) m ∣ q * ((N + 1) / q) := hN1.symm ▸ Nat.gcd_dvd_left (N + 1) m
          exact (prime_coprime_of_not_dvd hq hnd).symm.dvd_of_dvd_mul_left h1
        rcases hGDiv with ⟨k, hk⟩
        have hOne : z2Cong r (z2Pow (3, 2) ((N + 1) / q)) (1, 0) := by
          rw [hk, z2Pow_mul]
          have hp := z2Cong_pow hg k
          have h1k : ∀ j, z2Pow (1, 0) j = (1, 0) := by
            intro j; induction j with | zero => rfl | succ j ih => rw [z2Pow, ih, z2Mul_one_left]
          rwa [h1k k] at hp
        have hStep := z2Cong_of_dvd (rPowF_cong N f (3, 2) ((N + 1) / q) (1, 0)
          (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hF))
        change z2Cong r _ (z2Mul (1, 0) (z2Pow (3, 2) ((N + 1) / q))) at hStep
        rw [z2Mul_one_left] at hStep
        have hv0Nat : (rPowF N f (3, 2) ((N + 1) / q) (1, 0)).2 % r = 0 := by
          have hv0 : ((rPowF N f (3, 2) ((N + 1) / q) (1, 0)).2 : Int) % r = 0 := by
            rw [hStep.2, hOne.2, Int.zero_emod]
          rw [← Int.natCast_emod] at hv0; exact Int.ofNat.inj hv0
        have h1r : ((rPowF N f (3, 2) ((N + 1) / q) (1, 0)).2 * inv) % r = 1 := by
          rw [← Nat.mod_mod_of_dvd _ hrN, hIq, Nat.mod_eq_of_lt (by have := hrP.1; omega)]
        rw [Nat.mul_mod, hv0Nat, Nat.zero_mul, Nat.zero_mod] at h1r
        exact absurd h1r (by decide)
    have hCop12 := prime_coprime_of_ne hq1 hq2 hne
    rcases z2Pow_pell_frob hrP hrOdd with hRm1 | hRp1
    · have hProd := Nat.dvd_trans
        (hCop12.mul_dvd_of_dvd_of_dvd (hQDiv hq1 hD1 hI1 hRm1) (hQDiv hq2 hD2 hI2 hRm1))
        (Nat.gcd_dvd_right _ _)
      have hLe := Nat.le_of_dvd (by have := hrP.1; omega) hProd
      have : (q1 * q2 - 1) * (q1 * q2 - 1) ≤ r * r := Nat.mul_le_mul (by omega) (by omega); omega
    · have hProd := Nat.dvd_trans
        (hCop12.mul_dvd_of_dvd_of_dvd (hQDiv hq1 hD1 hI1 hRp1) (hQDiv hq2 hD2 hI2 hRp1))
        (Nat.gcd_dvd_right _ _)
      have hLe := Nat.le_of_dvd (by omega) hProd
      have : (q1 * q2 - 1) * (q1 * q2 - 1) ≤ r * r := Nat.mul_le_mul (by omega) (by omega); omega

private theorem prime_2 : IsPrime 2 :=
  small_prime_check 2 2 (by decide) (by decide) (by decide)
private theorem prime_3 : IsPrime 3 :=
  small_prime_check 3 2 (by decide) (by decide) (by decide)
private theorem prime_7 : IsPrime 7 :=
  small_prime_check 7 3 (by decide) (by decide) (by decide)
private theorem prime_701 : IsPrime 701 :=
  small_prime_check 701 27 (by decide) (by decide) (by decide)
private theorem prime_1151 : IsPrime 1151 :=
  small_prime_check 1151 34 (by decide) (by decide) (by decide)

private theorem prime_9401369 : IsPrime 9401369 :=
  pocklington2 (e1 := 3) (e2 := 1) (a := 3) (inv1 := 4700684) (inv2 := 7964303) (f := 32)
    (by decide) prime_2 prime_1151 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime_75210953 : IsPrime 75210953 :=
  pocklington1 (a := 2) (inv := 17106805) (f := 32) (by decide) prime_9401369
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private theorem prime_34101398199731 : IsPrime 34101398199731 :=
  pocklington1 (a := 2) (inv := 30510154282086) (f := 64) (by decide) prime_75210953
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private theorem prime_q1_25519 : IsPrime 31927947500766558008599290859 :=
  pocklington4 (a := 2)
    (i1 := 15963973750383279004299645429) (i2 := 18564530570065097938096283366)
    (i3 := 15587983257603502176821071414) (i4 := 19023956407532874146935824613) (f := 100)
    (by decide) prime_2 prime_3 prime_7 prime_34101398199731 (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem prime_27462377 : IsPrime 27462377 :=
  pocklington2 (e1 := 3) (e2 := 1) (a := 3) (inv1 := 13731188) (inv2 := 6983968) (f := 32)
    (by decide) prime_2 prime_701 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime_1208344589 : IsPrime 1208344589 :=
  pocklington1 (a := 2) (inv := 577234453) (f := 32) (by decide) prime_27462377
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private theorem prime_364920065879 : IsPrime 364920065879 :=
  pocklington1 (a := 2) (inv := 143003430966) (f := 64) (by decide) prime_1208344589
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private theorem prime_2919360527033 : IsPrime 2919360527033 :=
  pocklington1 (a := 2) (inv := 2553009402072) (f := 64) (by decide) prime_364920065879
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private theorem prime_676707770166249401 : IsPrime 676707770166249401 :=
  pocklington1 (a := 2) (inv := 53609685229544985) (f := 64) (by decide) prime_2919360527033
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private theorem prime_q2_25519 : IsPrime 35408198551781170063534027037 :=
  pocklington1 (a := 2) (inv := 35257999248493077095465339145) (f := 100)
    (by decide) prime_676707770166249401 (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)

/-- **Kernel-Verified Primality of `p25519 = 2^255 - 19` (`<= std3`, zero axioms):**
Proved via Morrison's `N + 1` theorem on `p25519 + 1 = 2 * (2^127 - 3) * (2^127 + 3)` using the
Pell unit `(3, 2) ∈ (Z/pZ)[√2]` and a 10-step Pocklington certificate. -/
theorem p25519_prime : IsPrime p25519 :=
  morrison2
    (inv1 := 53520464916371352658674932345034019963770469211366464133460837230231038650769)
    (inv2 := 5888267574355552256387279234866100958328983832592558126222623309424552283948)
    (f := 256)
    (by decide) (by decide) prime_q1_25519 prime_q2_25519 (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-! ### Prime Field `F_{p25519}` Corollaries (`feMul_feInv`, Cancellation, `edD_nonsquare`) -/

theorem feMul_cancel_left {a b c : Nat} (ha : a % p25519 ≠ 0)
    (h : (a * b) % p25519 = (a * c) % p25519) : b % p25519 = c % p25519 :=
  prime_mul_cancel_left p25519_prime (fun hd => ha (Nat.mod_eq_zero_of_dvd hd)) h

theorem feMul_cancel_right {a b c : Nat} (hc : c % p25519 ≠ 0)
    (h : (a * c) % p25519 = (b * c) % p25519) : a % p25519 = b % p25519 :=
  feMul_cancel_left hc (by rw [Nat.mul_comm c a, Nat.mul_comm c b]; exact h)

theorem feMul_eq_zero_iff {a b : Nat} :
    (a * b) % p25519 = 0 ↔ a % p25519 = 0 ∨ b % p25519 = 0 := by
  constructor
  · intro h
    rcases prime_dvd_mul p25519_prime (Nat.dvd_of_mod_eq_zero h) with ha | hb
    · exact Or.inl (Nat.mod_eq_zero_of_dvd ha)
    · exact Or.inr (Nat.mod_eq_zero_of_dvd hb)
  · rintro (ha | hb)
    · rw [Nat.mul_mod, ha, Nat.zero_mul, Nat.zero_mod]
    · rw [Nat.mul_mod, hb, Nat.mul_zero, Nat.zero_mod]

/-- Exact Fermat inversion law: `z * feInv z ≡ 1 (mod p25519)` whenever `z % p25519 ≠ 0`. -/
theorem feMul_feInv {z : Nat} (hz : z % p25519 ≠ 0) : (z * feInv z) % p25519 = 1 := by
  rw [feInv_eq_pow, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.pow_succ', Nat.succ_eq_add_one,
      show p25519 - 2 + 1 = p25519 - 1 by decide]
  exact fermat_little p25519_prime (fun hd => hz (Nat.mod_eq_zero_of_dvd hd))

theorem feInv_ne_zero {z : Nat} (hz : z % p25519 ≠ 0) : feInv z % p25519 ≠ 0 := fun h0 => by
  have h1 := feMul_feInv hz
  rw [Nat.mul_mod, h0, Nat.mul_zero, Nat.zero_mod] at h1; exact absurd h1 (by decide)

/-- Non-squareness of the Ed25519 curve constant `edD` in `F_{p25519}` (`edD` has Legendre
symbol `-1`, proved via Euler's criterion + `p25519_prime`). -/
theorem edD_nonsquare (s : Nat) : (s * s) % p25519 ≠ edD := fun hEq => by
  have hdNe0 : edD % p25519 ≠ 0 := by decide
  have hsNe0 : s % p25519 ≠ 0 := fun h0 => by
    rw [Nat.mul_mod, h0, Nat.zero_mul, Nat.zero_mod] at hEq; exact hdNe0 (by rw [← hEq]; rfl)
  have hPowS : edD ^ ((p25519 - 1) / 2) % p25519 = 1 := by
    rw [← hEq, ← Nat.pow_mod, ← Nat.pow_two, ← Nat.pow_mul,
        show 2 * ((p25519 - 1) / 2) = p25519 - 1 by decide]
    exact fermat_little p25519_prime (fun hd => hsNe0 (Nat.mod_eq_zero_of_dvd hd))
  have hEuler : powModF p25519 256 edD ((p25519 - 1) / 2) 1 = p25519 - 1 := by decide +kernel
  rw [powModF_eq p25519 256 edD ((p25519 - 1) / 2) 1 (by decide), Nat.one_mul, hPowS] at hEuler
  exact absurd hEuler (by decide)

end

/-! ## 2. Axiom Purity Guards (`<= std3`) -/

/-- info: 'LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.p25519_prime'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms p25519_prime

/-- info: 'LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.feMul_feInv'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms feMul_feInv

/-- info: 'LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.edD_nonsquare'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms edD_nonsquare

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0
