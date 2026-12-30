/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0Ed25519FieldPrime
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.P256SafeGcdMath
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P384.P384Math

/-!
# Shared Prime-Field & Modular-Inverse Toolkit (`BioCrypto.PrimeFieldKit`)

Pure mathematical prime-field toolkit (`<= std3`, zero `sorry`, zero Kraken imports) parameterized
over ANY prime `(p : Nat) (hp : Boot0.IsPrime p)` with **strictly zero `Nat.gcd` / `Int.gcd`
calls on concrete primes** (preventing `WellFounded.fix` kernel replay hangs in `audit_axioms`):

1. **GCD-Free Bézout & Modular Inverse Core:** well-ordering Bézout identity (`bezout_of_prime`),
   modular inverse existence (`exists_modInv_of_prime`, `exists_modInv_of_mod_ne_zero`), and
   inverse uniqueness (`modInv_unique`).
2. **Euclid's Lemma, Nonzero Products, & Cancellation:** `prime_dvd_mul`, `prime_dvd_mul_iff`,
   `prime_dvd_pow`, `mul_mod_eq_zero_iff`, `mul_mod_ne_zero`, `pow_mod_ne_zero`,
   `int_mul_emod_ne_zero`, `mul_left_cancel_mod`, `mul_right_cancel_mod`,
   `int_mul_left_cancel_mod`, `int_mul_right_cancel_mod`.
3. **Fermat's Little Theorem & Canonical Inverse (`fermatInv p a := a^(p-2) % p`):**
   `fermat_little_mod`, `fermatInv_lt`, `mul_fermatInv_mod`, `fermatInv_mul_mod`,
   `fermatInv_eq_of_mul_mod_eq_one`, `int_mul_fermatInv_emod`.
4. **Polymorphic Coprimality Bridges:** `prime_coprime_of_not_dvd`, `prime_coprime_of_mod_ne_zero`,
   `prime_int_gcd_eq_one` (proved once over abstract `p` so concrete instantiations never unfold
   `Nat.gcd` or `Int.gcd`).
5. **Concrete Cryptographic Prime-Witness Instantiations:** one-liners reusing trunk primality
   certificates for `p256`, `n256`, and `p25519`, plus `fermatInv` bridges for `p384` and `n384`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.PrimeFieldKit

open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0 (IsPrime fermat_little p25519_prime)
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256
  (p256 n256 p256_isPrime n256_isPrime)
open LeanQbe.T.Examples.FiatCrypto.P384Ecc (p384 n384)
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P384 (scInv)
open LeanQbe.T.Examples.Crypto.Ed25519 (p25519)

@[expose] public section

/-! ## 1. Elementary Prime & Divisibility Helpers -/

theorem isPrime_pos {p : Nat} (hp : IsPrime p) : 0 < p := by
  have := hp.1
  omega

theorem isPrime_gt_one {p : Nat} (hp : IsPrime p) : 1 < p := by
  have := hp.1
  omega

theorem not_dvd_of_mod_ne_zero {p a : Nat} (h : a % p ≠ 0) : ¬ p ∣ a :=
  fun hd => h (Nat.mod_eq_zero_of_dvd hd)

theorem mod_ne_zero_of_not_dvd {p a : Nat} (h : ¬ p ∣ a) : a % p ≠ 0 :=
  fun hm => h (Nat.dvd_of_mod_eq_zero hm)

theorem not_dvd_of_pos_lt {p a : Nat} (ha0 : 0 < a) (hap : a < p) : ¬ p ∣ a := by
  intro hd
  have hle := Nat.le_of_dvd ha0 hd
  omega

private theorem nat_least_of_exists {P : Nat → Prop} (h : ∃ n, P n) :
    ∃ d, P d ∧ ∀ k < d, ¬ P k := by
  obtain ⟨n, hn⟩ := h
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hlt : ∃ k < n, P k
    · obtain ⟨k, hkn, hk⟩ := hlt
      exact ih k hkn hk
    · exact ⟨n, hn, fun k hkn hk => hlt ⟨k, hkn, hk⟩⟩

private theorem mod_eq_mul_inv_mod {p a inv b : Nat} (hinv : (a * inv) % p = 1) :
    b % p = ((a * b) % p * inv) % p := by
  rw [Nat.mod_mul_mod, Nat.mul_right_comm, ← Nat.mod_mul_mod, hinv, Nat.one_mul]

/-! ## 2. GCD-Free Bézout Identity & Modular Inverse Existence -/

/-- Minimal-positive-combination Bézout identity for any prime `p` and `¬ p ∣ a`
(zero `Nat.gcd` / `Int.gcd`). -/
theorem bezout_of_prime {p a : Nat} (hp : IsPrime p) (hnd : ¬ p ∣ a) :
    ∃ u v : Int, (a : Int) * u + (p : Int) * v = 1 := by
  let P : Nat → Prop :=
    fun d => 0 < d ∧ ∃ u v : Int, (a : Int) * u + (p : Int) * v = (d : Int)
  obtain ⟨d, ⟨hdPos, u, v, huv⟩, hmin⟩ :=
    nat_least_of_exists (P := P) ⟨p, isPrime_pos hp, 0, 1, by simp⟩
  have hdDvd : ∀ m : Nat,
      (∃ u' v' : Int, (a : Int) * u' + (p : Int) * v' = (m : Int)) → d ∣ m := by
    intro m ⟨u', v', hm⟩
    by_cases h0 : m % d = 0
    · exact Nat.dvd_of_mod_eq_zero h0
    · exfalso
      have hdm : ((d * (m / d) + m % d : Nat) : Int) = (m : Int) := by
        exact_mod_cast Nat.div_add_mod m d
      have hq : ((m % d : Nat) : Int) = (m : Int) - (d : Int) * ((m / d : Nat) : Int) := by
        rw [Int.natCast_add, Int.natCast_mul] at hdm
        omega
      have hcomb :
          (a : Int) * (u' - u * ((m / d : Nat) : Int)) +
            (p : Int) * (v' - v * ((m / d : Nat) : Int)) = ((m % d : Nat) : Int) := by
        rw [hq, ← hm, ← huv]
        grind
      exact hmin (m % d) (Nat.mod_lt m hdPos) ⟨Nat.pos_of_ne_zero h0, _, _, hcomb⟩
  have hdp : d ∣ p := hdDvd p ⟨0, 1, by simp⟩
  have hda : d ∣ a := hdDvd a ⟨1, 0, by simp⟩
  rcases hp.2 d hdp with h1 | heq
  · refine ⟨u, v, ?_⟩
    rw [huv, h1]
    rfl
  · exact absurd (heq ▸ hda) hnd

/-- Every `a` not divisible by prime `p` has a modular inverse `inv < p` with
`(a * inv) % p = 1`. -/
theorem exists_modInv_of_prime {p a : Nat} (hp : IsPrime p) (hnd : ¬ p ∣ a) :
    ∃ inv < p, (a * inv) % p = 1 := by
  obtain ⟨u, v, huv⟩ := bezout_of_prime hp hnd
  have hpPos : (0 : Int) < (p : Int) := by
    have := hp.1
    omega
  have hnonneg : 0 ≤ u % (p : Int) := Int.emod_nonneg u (Int.ne_of_gt hpPos)
  have hltI : u % (p : Int) < (p : Int) := Int.emod_lt_of_pos u hpPos
  let inv : Nat := (u % (p : Int)).toNat
  have hinvCast : (inv : Int) = u % (p : Int) := Int.toNat_of_nonneg hnonneg
  have hmod1 : ((a : Int) * (inv : Int)) % (p : Int) = 1 % (p : Int) := by
    rw [hinvCast, Int.mul_emod, Int.emod_emod, ← Int.mul_emod]
    have h1 := congrArg (· % (p : Int)) huv
    rwa [Int.add_mul_emod_self_left] at h1
  have hmodNat : (a * inv) % p = 1 % p :=
    Int.ofNat.inj <| by
      simpa only [Int.ofNat_eq_natCast, Int.natCast_emod, Int.natCast_mul, Int.natCast_one]
        using hmod1
  rw [Nat.mod_eq_of_lt (isPrime_gt_one hp)] at hmodNat
  exact ⟨inv, by omega, hmodNat⟩

/-- Modular inverse existence directly from `a % p ≠ 0`. -/
theorem exists_modInv_of_mod_ne_zero {p a : Nat} (hp : IsPrime p) (ha : a % p ≠ 0) :
    ∃ inv < p, (a * inv) % p = 1 :=
  exists_modInv_of_prime hp (not_dvd_of_mod_ne_zero ha)

/-! ## 3. Euclid's Lemma, Nonzero Products, & Modular Cancellation -/

/-- Euclid's lemma for `IsPrime p` (zero `Nat.gcd`). -/
theorem prime_dvd_mul {p a b : Nat} (hp : IsPrime p) (hd : p ∣ a * b) : p ∣ a ∨ p ∣ b := by
  by_cases ha : p ∣ a
  · exact Or.inl ha
  · right
    obtain ⟨inv, _, hinv⟩ := exists_modInv_of_prime hp ha
    apply Nat.dvd_of_mod_eq_zero
    rw [mod_eq_mul_inv_mod hinv, Nat.mod_eq_zero_of_dvd hd, Nat.zero_mul, Nat.zero_mod]

theorem prime_dvd_mul_iff {p a b : Nat} (hp : IsPrime p) : p ∣ a * b ↔ p ∣ a ∨ p ∣ b :=
  ⟨prime_dvd_mul hp, fun h => h.elim (fun ha => Nat.dvd_trans ha (Nat.dvd_mul_right a b))
    (fun hb => Nat.dvd_trans hb (Nat.dvd_mul_left b a))⟩

theorem prime_dvd_pow {p a : Nat} (hp : IsPrime p) : ∀ {k : Nat}, p ∣ a ^ k → p ∣ a
  | 0, h => by
    have := Nat.le_of_dvd Nat.zero_lt_one (by simpa using h)
    have := hp.1
    omega
  | k + 1, h =>
    (prime_dvd_mul hp (by rwa [Nat.pow_succ] at h)).elim (prime_dvd_pow hp) id

theorem mul_mod_eq_zero_iff {p a b : Nat} (hp : IsPrime p) :
    (a * b) % p = 0 ↔ a % p = 0 ∨ b % p = 0 := by
  constructor
  · intro h
    exact (prime_dvd_mul hp (Nat.dvd_of_mod_eq_zero h)).imp
      Nat.mod_eq_zero_of_dvd Nat.mod_eq_zero_of_dvd
  · rintro (ha | hb)
    · rw [Nat.mul_mod, ha, Nat.zero_mul, Nat.zero_mod]
    · rw [Nat.mul_mod, hb, Nat.mul_zero, Nat.zero_mod]

theorem mul_mod_ne_zero {p a b : Nat} (hp : IsPrime p)
    (ha : a % p ≠ 0) (hb : b % p ≠ 0) : (a * b) % p ≠ 0 :=
  fun h => ((mul_mod_eq_zero_iff hp).mp h).elim ha hb

theorem pow_mod_ne_zero {p a : Nat} (hp : IsPrime p) (ha : a % p ≠ 0) (k : Nat) :
    (a ^ k) % p ≠ 0 :=
  fun h => not_dvd_of_mod_ne_zero ha (prime_dvd_pow hp (Nat.dvd_of_mod_eq_zero h))

theorem int_mul_emod_ne_zero {p : Nat} {a b : Int} (hp : IsPrime p)
    (ha : a % (p : Int) ≠ 0) (hb : b % (p : Int) ≠ 0) :
    (a * b) % (p : Int) ≠ 0 := by
  have hpPos : (0 : Int) < (p : Int) := by
    have := hp.1
    omega
  let a' := (a % (p : Int)).toNat
  let b' := (b % (p : Int)).toNat
  have ha' : (a' : Int) = a % (p : Int) :=
    Int.toNat_of_nonneg (Int.emod_nonneg a (Int.ne_of_gt hpPos))
  have hb' : (b' : Int) = b % (p : Int) :=
    Int.toNat_of_nonneg (Int.emod_nonneg b (Int.ne_of_gt hpPos))
  have haLt : a' < p := by
    have := Int.emod_lt_of_pos a hpPos
    omega
  have hbLt : b' < p := by
    have := Int.emod_lt_of_pos b hpPos
    omega
  have haNe : a' % p ≠ 0 := by
    rw [Nat.mod_eq_of_lt haLt]
    omega
  have hbNe : b' % p ≠ 0 := by
    rw [Nat.mod_eq_of_lt hbLt]
    omega
  intro h0
  rw [Int.mul_emod, ← ha', ← hb', ← Int.natCast_mul, ← Int.natCast_emod] at h0
  exact mul_mod_ne_zero hp haNe hbNe (Int.ofNat.inj h0)

/-- Left cancellation modulo any prime `p`: `(a * b) % p = (a * c) % p → b % p = c % p`. -/
theorem mul_left_cancel_mod {p a b c : Nat} (hp : IsPrime p) (ha : a % p ≠ 0)
    (h : (a * b) % p = (a * c) % p) : b % p = c % p := by
  obtain ⟨inv, _, hinv⟩ := exists_modInv_of_mod_ne_zero hp ha
  rw [mod_eq_mul_inv_mod hinv, h, ← mod_eq_mul_inv_mod hinv]

/-- Right cancellation modulo any prime `p`: `(a * c) % p = (b * c) % p → a % p = b % p`. -/
theorem mul_right_cancel_mod {p a b c : Nat} (hp : IsPrime p) (hc : c % p ≠ 0)
    (h : (a * c) % p = (b * c) % p) : a % p = b % p :=
  mul_left_cancel_mod hp hc (by rwa [Nat.mul_comm c a, Nat.mul_comm c b])

/-- Integer left cancellation modulo any prime `p`. -/
theorem int_mul_left_cancel_mod {p : Nat} {a b c : Int} (hp : IsPrime p)
    (ha : a % (p : Int) ≠ 0)
    (h : (a * b) % (p : Int) = (a * c) % (p : Int)) :
    b % (p : Int) = c % (p : Int) := by
  have hsub : (a * (b - c)) % (p : Int) = 0 := by
    rw [Int.mul_sub, Int.sub_emod, h, Int.sub_self, Int.zero_emod]
  have hbc0 : (b - c) % (p : Int) = 0 :=
    Classical.byContradiction fun hne => int_mul_emod_ne_zero hp ha hne hsub
  exact Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr hbc0

/-- Integer right cancellation modulo any prime `p`. -/
theorem int_mul_right_cancel_mod {p : Nat} {a b c : Int} (hp : IsPrime p)
    (hc : c % (p : Int) ≠ 0)
    (h : (a * c) % (p : Int) = (b * c) % (p : Int)) :
    a % (p : Int) = b % (p : Int) :=
  int_mul_left_cancel_mod hp hc (by rwa [Int.mul_comm c a, Int.mul_comm c b])

/-- Uniqueness of modular inverses modulo any prime `p`. -/
theorem modInv_unique {p a x y : Nat} (hp : IsPrime p)
    (hx : (a * x) % p = 1) (hy : (a * y) % p = 1) : x % p = y % p := by
  have ha : a % p ≠ 0 := by
    intro h0
    rw [Nat.mul_mod, h0, Nat.zero_mul, Nat.zero_mod] at hx
    exact absurd hx (by decide)
  exact mul_left_cancel_mod hp ha (hx.trans hy.symm)

/-! ## 4. Fermat's Little Theorem & Canonical Prime-Field Inverse (`fermatInv`) -/

/-- Canonical Fermat modular inverse `a ^ (p - 2) mod p`. -/
def fermatInv (p a : Nat) : Nat := (a ^ (p - 2)) % p

theorem fermatInv_lt {p a : Nat} (hp : IsPrime p) : fermatInv p a < p :=
  Nat.mod_lt _ (isPrime_pos hp)

theorem fermat_little_mod {p a : Nat} (hp : IsPrime p) (ha : a % p ≠ 0) :
    (a ^ (p - 1)) % p = 1 :=
  fermat_little hp (not_dvd_of_mod_ne_zero ha)

/-- Exact Fermat inverse law `(a * fermatInv p a) % p = 1` for every `a % p ≠ 0`. -/
theorem mul_fermatInv_mod {p a : Nat} (hp : IsPrime p) (ha : a % p ≠ 0) :
    (a * fermatInv p a) % p = 1 := by
  unfold fermatInv
  rw [Nat.mul_mod_mod]
  have hpow : a * a ^ (p - 2) = a ^ (p - 1) := by
    have hp2 := hp.1
    rw [← Nat.pow_succ']
    congr 1
    omega
  rw [hpow]
  exact fermat_little_mod hp ha

/-- Commuted Fermat inverse law `(fermatInv p a * a) % p = 1` for every `a % p ≠ 0`. -/
theorem fermatInv_mul_mod {p a : Nat} (hp : IsPrime p) (ha : a % p ≠ 0) :
    (fermatInv p a * a) % p = 1 := by
  rw [Nat.mul_comm]
  exact mul_fermatInv_mod hp ha

/-- Any modular inverse `x` of `a` mod `p` agrees with `fermatInv p a` modulo `p`. -/
theorem fermatInv_eq_of_mul_mod_eq_one {p a x : Nat} (hp : IsPrime p)
    (hx : (a * x) % p = 1) : x % p = fermatInv p a := by
  have ha : a % p ≠ 0 := by
    intro h0
    rw [Nat.mul_mod, h0, Nat.zero_mul, Nat.zero_mod] at hx
    exact absurd hx (by decide)
  have h := modInv_unique hp hx (mul_fermatInv_mod hp ha)
  rwa [Nat.mod_eq_of_lt (fermatInv_lt hp)] at h

/-- Integer form of the Fermat inverse law `((a : Int) * fermatInv p a) % p = 1`. -/
theorem int_mul_fermatInv_emod {p a : Nat} (hp : IsPrime p) (ha : a % p ≠ 0) :
    ((a : Int) * (fermatInv p a : Int)) % (p : Int) = 1 := by
  have hI : (((a * fermatInv p a) % p : Nat) : Int) = (1 : Int) := by
    exact_mod_cast mul_fermatInv_mod hp ha
  simpa only [Int.natCast_emod, Int.natCast_mul] using hI

/-! ## 5. Polymorphic Coprimality Bridges (Abstract `p` Only) -/

/-- Polymorphic coprimality bridge for any prime `p` and `¬ p ∣ a` (never unfolds `Nat.gcd`
on concrete primes at call sites). -/
theorem prime_coprime_of_not_dvd {p a : Nat} (hp : IsPrime p) (hnd : ¬ p ∣ a) :
    Nat.Coprime p a := by
  obtain ⟨u, v, huv⟩ := bezout_of_prime hp hnd
  rw [Nat.coprime_iff_gcd_eq_one]
  have hgp : (Nat.gcd p a : Int) ∣ (p : Int) := Int.ofNat_dvd.mpr (Nat.gcd_dvd_left p a)
  have hga : (Nat.gcd p a : Int) ∣ (a : Int) := Int.ofNat_dvd.mpr (Nat.gcd_dvd_right p a)
  have hg1 : (Nat.gcd p a : Int) ∣ 1 := by
    rw [← huv]
    exact Int.dvd_add (Int.dvd_trans hga (Int.dvd_mul_right _ u))
      (Int.dvd_trans hgp (Int.dvd_mul_right _ v))
  exact Nat.eq_one_of_dvd_one (Int.ofNat_dvd.mp hg1)

theorem prime_coprime_of_mod_ne_zero {p a : Nat} (hp : IsPrime p) (ha : a % p ≠ 0) :
    Nat.Coprime p a :=
  prime_coprime_of_not_dvd hp (not_dvd_of_mod_ne_zero ha)

theorem prime_int_gcd_eq_one {p a : Nat} (hp : IsPrime p) (ha : a % p ≠ 0) :
    Int.gcd (p : Int) (a : Int) = 1 := by
  simpa only [Int.gcd_natCast_natCast] using prime_coprime_of_mod_ne_zero hp ha

/-! ## 6. Concrete Prime-Witness Instantiations (`p256`, `n256`, `p25519`, `p384`, `n384`) -/

/-- Re-exported kernel-verified primality witness for NIST P-256 field prime `p256`. -/
theorem p256_prime : IsPrime p256 := p256_isPrime

theorem p256_mul_mod_ne_zero {a b : Nat} (ha : a % p256 ≠ 0) (hb : b % p256 ≠ 0) :
    (a * b) % p256 ≠ 0 :=
  mul_mod_ne_zero p256_isPrime ha hb

theorem p256_mul_left_cancel_mod {a b c : Nat} (ha : a % p256 ≠ 0)
    (h : (a * b) % p256 = (a * c) % p256) : b % p256 = c % p256 :=
  mul_left_cancel_mod p256_isPrime ha h

theorem p256_mul_fpInv_mod {a : Nat} (ha : a % p256 ≠ 0) :
    (a * LeanQbe.T.Examples.FiatCrypto.P256Ecc.fpInv a) % p256 = 1 :=
  mul_fermatInv_mod p256_isPrime ha

theorem p256_coprime_of_mod_ne_zero {a : Nat} (ha : a % p256 ≠ 0) :
    Nat.Coprime p256 a :=
  prime_coprime_of_mod_ne_zero p256_isPrime ha

/-- Re-exported kernel-verified primality witness for NIST P-256 subgroup order `n256`. -/
theorem n256_prime : IsPrime n256 := n256_isPrime

theorem n256_mul_mod_ne_zero {a b : Nat} (ha : a % n256 ≠ 0) (hb : b % n256 ≠ 0) :
    (a * b) % n256 ≠ 0 :=
  mul_mod_ne_zero n256_isPrime ha hb

theorem n256_mul_left_cancel_mod {a b c : Nat} (ha : a % n256 ≠ 0)
    (h : (a * b) % n256 = (a * c) % n256) : b % n256 = c % n256 :=
  mul_left_cancel_mod n256_isPrime ha h

theorem n256_mul_fermatInv_mod {a : Nat} (ha : a % n256 ≠ 0) :
    (a * fermatInv n256 a) % n256 = 1 :=
  mul_fermatInv_mod n256_isPrime ha

theorem n256_coprime_of_mod_ne_zero {a : Nat} (ha : a % n256 ≠ 0) :
    Nat.Coprime n256 a :=
  prime_coprime_of_mod_ne_zero n256_isPrime ha

/-- Re-exported kernel-verified primality witness for Curve25519 field prime `p25519`. -/
theorem p25519_isPrime : IsPrime p25519 := p25519_prime

theorem p25519_mul_mod_ne_zero {a b : Nat} (ha : a % p25519 ≠ 0) (hb : b % p25519 ≠ 0) :
    (a * b) % p25519 ≠ 0 :=
  mul_mod_ne_zero p25519_prime ha hb

theorem p25519_mul_left_cancel_mod {a b c : Nat} (ha : a % p25519 ≠ 0)
    (h : (a * b) % p25519 = (a * c) % p25519) : b % p25519 = c % p25519 :=
  mul_left_cancel_mod p25519_prime ha h

theorem p25519_mul_fermatInv_mod {a : Nat} (ha : a % p25519 ≠ 0) :
    (a * fermatInv p25519 a) % p25519 = 1 :=
  mul_fermatInv_mod p25519_prime ha

theorem p25519_coprime_of_mod_ne_zero {a : Nat} (ha : a % p25519 ≠ 0) :
    Nat.Coprime p25519 a :=
  prime_coprime_of_mod_ne_zero p25519_prime ha

/-- P-384 `fpInv` definitionally equals `fermatInv p384`. -/
theorem p384_fpInv_eq_fermatInv (a : Nat) :
    LeanQbe.T.Examples.FiatCrypto.P384Ecc.fpInv a = fermatInv p384 a := rfl

/-- P-384 `scInv` definitionally equals `fermatInv n384`. -/
theorem n384_scInv_eq_fermatInv (a : Nat) :
    scInv a = fermatInv n384 a := rfl

theorem p384_mul_fpInv_mod (hp : IsPrime p384) {a : Nat} (ha : a % p384 ≠ 0) :
    (a * LeanQbe.T.Examples.FiatCrypto.P384Ecc.fpInv a) % p384 = 1 :=
  mul_fermatInv_mod hp ha

theorem n384_mul_scInv_mod (hn : IsPrime n384) {a : Nat} (ha : a % n384 ≠ 0) :
    (a * scInv a) % n384 = 1 :=
  mul_fermatInv_mod hn ha

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.PrimeFieldKit
