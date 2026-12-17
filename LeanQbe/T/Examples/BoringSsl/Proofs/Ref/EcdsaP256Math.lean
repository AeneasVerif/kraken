/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.FiatCrypto.Kit.SatLimbMath
public import LeanQbe.T.Examples.FiatCrypto.P256.P256AddSubMath
public import LeanQbe.T.Examples.FiatCrypto.P256Ecc.CurveMath
public import LeanQbe.T.Examples.FiatCrypto.P256Ecc.BoringSslProgram
public import LeanQbe.T.Examples.Crypto.Sha256.Spec
public import LeanQbe.T.Examples.Crypto.HmacHkdf.Spec
public import LeanQbe.T.Examples.BoringSsl.Ref.EcdsaP256
public import LeanQbe.T.Examples.BoringSsl.Spec.Ref.EcdsaP256
import LeanQbe.T.Logic.LimbGrindSyntax
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-!
# Pure Mathematical, DER Bijection, & RFC 6979 KAT Proofs (`Proofs.Ref.EcdsaP256`)

Zero-axiom (`<= std3`, `0` `sorry`, `0` `public section`, zero Mathlib) proofs for ECDSA-P256:
1. Self-contained primality (`NatPrime`), Fermat's Little Theorem (`flt_prime`), and Pocklington
   primality certificates proving `p256_prime`, `n256_prime`, `fpInv_mul_self`, `ordInv_mul_self`.
2. 4-limb CIOS Montgomery multiplication mod `n256` (`ordCondSub5_spec`, `ordReduceOnceLimbs_spec`,
   `ordAddLimbs_spec`, `ordCiosStep_spec`, `ordCiosStep_wide_spec`, `ordCiosMul_spec`).
3. 27-step Brian Smith Fermat addition chain (`ordInvChain_eq_ordInv`, `ordInvChain_mul_self`,
   `ordInvChain_zero`, `ordFromMont_ordMontInvChain`, `ordMontMul_inv_cancel`).
4. Inversion-free `ecdsaCmpXCoordMont_iff` and projective `jacAdd` invariance (`jacAdd_proj_equiv`).
5. Canonical ASN.1 DER `SEQUENCE { INTEGER r, INTEGER s }` bijection (`ecdsaDerDecodeSig_encode`,
   `ecdsaDerEncodeSig_decode`) and negative malleability rejections.
6. ECDSA algebraic verify-of-sign soundness (`ecdsa_sign_verify_scalar_eq`,
   `ecdsa_verify_of_sign_group_sound`) and RFC 6979 Appendix A.2.5 kernel KATs.
-/

set_option autoImplicit false
set_option exponentiation.threshold 512
set_option maxRecDepth 4096

namespace LeanQbe.T.Examples.BoringSsl.Ref

open LeanQbe.T.LimbGrind
open LeanQbe.T.Examples.FiatCrypto.Kit.SatLimbMath
open LeanQbe.T.Examples.FiatCrypto.P256.P256AddSubMath
open LeanQbe.T.Examples.FiatCrypto.P256Ecc
open LeanQbe.T.Examples.Crypto
open LeanQbe.T.Examples.BoringSsl.Spec

@[local fc_limb] private theorem evalSat_eq_evalRadix (xs : List Nat) :
    evalSat xs = evalRadix (2 ^ 64) xs := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => simp [evalSat, evalRadix, ih]

attribute [local fc_limb base] n256 n256R n256RInv p256

/-! ## 1. Self-Contained Primality, Fermat's Little Theorem, & Pocklington Certificates -/

/-- Primality predicate on `Nat` (`p ≥ 2` with only trivial divisors `1` and `p`). -/
@[expose] public def NatPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d, d ∣ p → d = 1 ∨ d = p

/-- Structurally-recursive base-16 modular exponentiation `a^e mod m` (65 steps covers `2^260`). -/
@[expose] public def powModFuel (a : Nat) : Nat → Nat → Nat → Nat
  | 0, _, m => 1 % m
  | fuel + 1, e, m =>
    if e = 0 then 1 % m
    else
      let h := powModFuel a fuel (e / 16) m
      let h2 := (h * h) % m
      let h4 := (h2 * h2) % m
      let h8 := (h4 * h4) % m
      let h16 := (h8 * h8) % m
      (h16 * (a ^ (e % 16) % m)) % m

/-- Fast modular exponentiation `a^e mod m` (supports `e < 16^65 = 2^260`, reduces in kernel). -/
@[expose] public def powMod (a e m : Nat) : Nat :=
  powModFuel a 65 e m

private theorem powModFuel_eq (a m : Nat) :
    ∀ fuel e, e < 16 ^ fuel → powModFuel a fuel e m = a ^ e % m
  | 0, e, h => by
    have he : e = 0 := by omega
    subst he; simp [powModFuel]
  | fuel + 1, e, h => by
    unfold powModFuel
    by_cases he0 : e = 0
    · subst he0; simp
    · simp only [he0, ↓reduceIte]
      have hdiv : e / 16 < 16 ^ fuel := by rw [Nat.pow_succ] at h; omega
      rw [powModFuel_eq a m fuel (e / 16) hdiv]
      have hsq : ∀ k, (a ^ k % m * (a ^ k % m)) % m = a ^ (2 * k) % m := fun k => by
        rw [← Nat.mul_mod, ← Nat.pow_add, ← Nat.two_mul]
      simp only [hsq]
      rw [← Nat.mul_mod, ← Nat.pow_add]
      congr 2; omega

public theorem powMod_eq {a e m : Nat} (he : e < 16 ^ 65) : powMod a e m = a ^ e % m :=
  powModFuel_eq a m 65 e he

public theorem natPrime_dvd_mul {p a b : Nat} (hp : NatPrime p) (hd : p ∣ a * b) :
    p ∣ a ∨ p ∣ b := by
  rcases hp.2 (Nat.gcd p a) (Nat.gcd_dvd_left p a) with h1 | h2
  · exact Or.inr ((Nat.coprime_iff_gcd_eq_one.mpr h1).dvd_of_dvd_mul_left hd)
  · exact Or.inl (h2 ▸ Nat.gcd_dvd_right p a)

public theorem natPrime_coprime_of_not_dvd {p a : Nat} (hp : NatPrime p) (hnd : ¬ p ∣ a) :
    Nat.Coprime p a := by
  rw [Nat.coprime_iff_gcd_eq_one]
  rcases hp.2 (Nat.gcd p a) (Nat.gcd_dvd_left p a) with h1 | h2
  · exact h1
  · exact absurd (h2 ▸ Nat.gcd_dvd_right p a) hnd

public theorem natPrime_coprime_of_ne {p q : Nat} (hp : NatPrime p) (hq : NatPrime q)
    (hne : p ≠ q) : Nat.Coprime p q :=
  natPrime_coprime_of_not_dvd hp fun hd => by
    rcases hq.2 p hd with h1 | h2
    · have := hp.1; omega
    · exact hne h2

private theorem exists_nontriv_dvd {n : Nat} (hn : 2 ≤ n) (hnp : ¬ NatPrime n) :
    ∃ d, d ∣ n ∧ d ≠ 1 ∧ d ≠ n :=
  Classical.byContradiction fun hall => hnp ⟨hn, fun d hd =>
    Classical.byContradiction fun hne =>
      hall ⟨d, hd, fun h => hne (Or.inl h), fun h => hne (Or.inr h)⟩⟩

private theorem exists_prime_dvd_aux : ∀ n, 2 ≤ n → ∃ p, NatPrime p ∧ p ∣ n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn
    by_cases hp : NatPrime n
    · exact ⟨n, hp, Nat.dvd_refl n⟩
    · obtain ⟨d, hdn, hd1, hdn_ne⟩ := exists_nontriv_dvd hn hp
      have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hdn (by omega)
      have hd_le : d ≤ n := Nat.le_of_dvd (by omega) hdn
      obtain ⟨p, hpp, hpd⟩ := ih d (by omega) (by omega)
      exact ⟨p, hpp, Nat.dvd_trans hpd hdn⟩

private theorem exists_prime_dvd_le_sqrt {n : Nat} (hn : 2 ≤ n) (hnp : ¬ NatPrime n) :
    ∃ r, NatPrime r ∧ r ∣ n ∧ r * r ≤ n := by
  obtain ⟨d, ⟨k, hk⟩, hd1, hdn⟩ := exists_nontriv_dvd hn hnp
  have hd_pos : 0 < d := by
    by_cases h0 : d = 0
    · subst h0; simp at hk; omega
    · omega
  have hk_ge2 : 2 ≤ k := by
    cases k with
    | zero => simp at hk; omega
    | succ k' =>
      cases k' with
      | zero => simp at hk; exact absurd hk.symm hdn
      | succ _ => omega
  have hd_ge2 : 2 ≤ d := by omega
  by_cases hle : d ≤ k
  · obtain ⟨r, hrp, hrd⟩ := exists_prime_dvd_aux d hd_ge2
    have hrle : r ≤ d := Nat.le_of_dvd hd_pos hrd
    refine ⟨r, hrp, Nat.dvd_trans hrd ⟨k, hk⟩, ?_⟩
    calc r * r ≤ d * d := Nat.mul_le_mul hrle hrle
      _ ≤ d * k := Nat.mul_le_mul_left d hle
      _ = n := hk.symm
  · obtain ⟨r, hrp, hrk⟩ := exists_prime_dvd_aux k hk_ge2
    have hrle : r ≤ k := Nat.le_of_dvd (by omega) hrk
    refine ⟨r, hrp, Nat.dvd_trans hrk ⟨d, by rw [hk, Nat.mul_comm]⟩, ?_⟩
    calc r * r ≤ k * k := Nat.mul_le_mul hrle hrle
      _ ≤ d * k := Nat.mul_le_mul_right k (by omega)
      _ = n := hk.symm

private def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

private def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose n k + choose n (k + 1)

private theorem choose_gt {n k : Nat} (h : n < k) : choose n k = 0 := by
  induction n generalizing k with
  | zero => cases k with | zero => omega | succ _ => rfl
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k => simp [choose, ih (by omega : n < k), ih (by omega : n < k + 1)]

private theorem choose_self (n : Nat) : choose n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [choose, ih, choose_gt (by omega : n < n + 1)]

private theorem fact_mul_choose : ∀ n k, k ≤ n → fact k * fact (n - k) * choose n k = fact n
  | 0, 0, _ => rfl
  | n + 1, 0, _ => by simp [fact, choose]
  | n + 1, k + 1, hk => by
    by_cases heq : k = n
    · subst heq; simp [choose_self, fact]
    · have hk1 : k ≤ n := by omega
      have hk2 : k + 1 ≤ n := by omega
      have ih1 := fact_mul_choose n k hk1
      have ih2 := fact_mul_choose n (k + 1) hk2
      have hsub : n + 1 - (k + 1) = n - k := by omega
      have hsub2 : n - k = (n - (k + 1)) + 1 := by omega
      rw [hsub, choose, Nat.mul_add]
      have t1 : fact (k + 1) * fact (n - k) * choose n k = (k + 1) * fact n := by
        rw [← ih1]; dsimp only [fact]; grind
      have t2 : fact (k + 1) * fact (n - k) * choose n (k + 1) = (n - k) * fact n := by
        rw [← ih2, hsub2]; dsimp only [fact]; grind
      rw [t1, t2, ← Nat.add_mul, show k + 1 + (n - k) = n + 1 by omega]; rfl

private theorem not_dvd_fact_of_lt {p : Nat} (hp : NatPrime p) :
    ∀ k, k < p → ¬ p ∣ fact k
  | 0, _, hd => by
    have h1 : p ≤ 1 := Nat.le_of_dvd (by decide) hd
    have := hp.1; omega
  | k + 1, hk, hd => by
    rcases natPrime_dvd_mul hp hd with h1 | h2
    · have := Nat.le_of_dvd (Nat.succ_pos k) h1; omega
    · exact not_dvd_fact_of_lt hp k (by omega) h2

private theorem dvd_fact_self (n : Nat) (hn : 1 ≤ n) : n ∣ fact n := by
  cases n with
  | zero => omega
  | succ k => exact ⟨fact k, rfl⟩

private theorem prime_dvd_choose {p k : Nat} (hp : NatPrime p) (h0 : 0 < k) (hlt : k < p) :
    p ∣ choose p k := by
  have hfc := fact_mul_choose p k (Nat.le_of_lt hlt)
  have hdp : p ∣ fact k * fact (p - k) * choose p k :=
    hfc ▸ dvd_fact_self p (by have := hp.1; omega)
  rcases natPrime_dvd_mul hp hdp with h1 | h2
  · rcases natPrime_dvd_mul hp h1 with h1a | h1b
    · exact absurd h1a (not_dvd_fact_of_lt hp k hlt)
    · exact absurd h1b (not_dvd_fact_of_lt hp (p - k) (by omega))
  · exact h2

private def sumRange (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => sumRange f n + f n

private theorem sumRange_add (f g : Nat → Nat) (n : Nat) :
    sumRange (fun i => f i + g i) n = sumRange f n + sumRange g n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumRange, ih]; omega

private theorem sumRange_dvd {p : Nat} (f : Nat → Nat) :
    ∀ n, (∀ i < n, p ∣ f i) → p ∣ sumRange f n
  | 0, _ => Nat.dvd_zero p
  | n + 1, hf => Nat.dvd_add (sumRange_dvd f n fun i hi => hf i (by omega)) (hf n (by omega))

private theorem sumRange_succ_zero (f : Nat → Nat) (L : Nat) :
    sumRange f (L + 1) = f 0 + sumRange (fun i => f (i + 1)) L := by
  induction L with
  | zero => simp [sumRange]
  | succ L ih =>
    change sumRange f (L + 1) + f (L + 1) = f 0 + (sumRange (fun i => f (i + 1)) L + f (L + 1))
    rw [ih]; omega

private theorem sumRange_mul_right (f : Nat → Nat) (c L : Nat) :
    sumRange f L * c = sumRange (fun i => f i * c) L := by
  induction L with
  | zero => simp [sumRange]
  | succ L ih => simp only [sumRange, Nat.add_mul, ih]

private theorem binomial_expand (a : Nat) :
    ∀ n, (a + 1) ^ n = sumRange (fun k => choose n k * a ^ k) (n + 1)
  | 0 => by simp [sumRange, choose]
  | n + 1 => by
    rw [Nat.pow_succ, binomial_expand a n, Nat.mul_add, Nat.mul_one]
    have hmul : sumRange (fun k => choose n k * a ^ k) (n + 1) * a =
        sumRange (fun k => choose n k * a ^ (k + 1)) (n + 1) := by
      rw [sumRange_mul_right]
      congr 1; funext k; rw [Nat.mul_assoc, ← Nat.pow_succ]
    have hrhs : sumRange (fun k => choose (n + 1) k * a ^ k) (n + 2) =
        1 + sumRange (fun k => choose n k * a ^ (k + 1) + choose n (k + 1) * a ^ (k + 1))
          (n + 1) := by
      rw [sumRange_succ_zero (fun k => choose (n + 1) k * a ^ k) (n + 1)]
      simp only [choose, Nat.pow_zero, Nat.mul_one, Nat.add_mul]
    have hsplit : sumRange (fun k => choose n k * a ^ k) (n + 1) =
        1 + sumRange (fun k => choose n (k + 1) * a ^ (k + 1)) (n + 1) := by
      rw [sumRange_succ_zero (fun k => choose n k * a ^ k) n]
      simp only [choose, Nat.pow_zero, Nat.mul_one, sumRange, choose_gt (by omega : n < n + 1),
        Nat.zero_mul, Nat.add_zero]
    rw [hrhs, sumRange_add, hmul, hsplit]; omega

private theorem freshman_dream {p : Nat} (hp : NatPrime p) (a : Nat) :
    (a + 1) ^ p % p = (a ^ p + 1) % p := by
  have hp1 : 1 ≤ p := by have := hp.1; omega
  rw [binomial_expand a p]
  have hdecomp : sumRange (fun k => choose p k * a ^ k) (p + 1) =
      1 + sumRange (fun k => choose p (k + 1) * a ^ (k + 1)) (p - 1) + a ^ p := by
    rw [sumRange, choose_self, Nat.one_mul]
    have hsz := sumRange_succ_zero (fun k => choose p k * a ^ k) (p - 1)
    rw [show p - 1 + 1 = p by omega] at hsz
    rw [hsz]; simp [choose]
  rw [hdecomp]
  have hdvd : p ∣ sumRange (fun k => choose p (k + 1) * a ^ (k + 1)) (p - 1) :=
    sumRange_dvd _ (p - 1) fun i hi =>
      Nat.dvd_mul_right_of_dvd (prime_dvd_choose hp (by omega) (by omega)) _
  obtain ⟨q, hq⟩ := hdvd
  rw [hq, show 1 + p * q + a ^ p = (a ^ p + 1) + p * q by omega, Nat.add_mul_mod_self_left]

/-- Fermat's Little Theorem (`a^p ≡ a (mod p)` for prime `p`). -/
public theorem fermat_pow_self {p : Nat} (hp : NatPrime p) (a : Nat) : a ^ p % p = a % p := by
  induction a with
  | zero =>
    have hp0 : p ≠ 0 := by have := hp.1; omega
    rw [Nat.zero_pow (Nat.pos_of_ne_zero hp0)]
  | succ a ih =>
    rw [freshman_dream hp a, Nat.add_mod, ih, ← Nat.add_mod]

/-- Fermat's Little Theorem (`a^(p - 1) ≡ 1 (mod p)` for prime `p` and `1 ≤ a < p`). -/
public theorem flt_prime {p a : Nat} (hp : NatPrime p) (h1 : 1 ≤ a) (hlt : a < p) :
    a ^ (p - 1) % p = 1 := by
  have hp2 := hp.1
  have hferm := fermat_pow_self hp a
  have hpow : a ^ p = a * a ^ (p - 1) := by
    have hp' : p = (p - 1) + 1 := by omega
    conv => lhs; rw [hp']
    rw [Nat.pow_succ, Nat.mul_comm]
  rw [hpow] at hferm
  have hmul : (a * (a ^ (p - 1) % p)) % p = a := by
    rw [Nat.mul_mod_mod, hferm, Nat.mod_eq_of_lt hlt]
  let r := a ^ (p - 1) % p
  have hrlt : r < p := Nat.mod_lt _ (by omega)
  have hrpos : 1 ≤ r := by
    by_cases h0 : r = 0
    · change (a * r) % p = a at hmul
      rw [h0, Nat.mul_zero, Nat.zero_mod] at hmul; omega
    · omega
  have hsub : p ∣ a * (r - 1) := by
    have heq : a * r = a * (r - 1) + a := by
      have : r = (r - 1) + 1 := by omega
      conv => lhs; rw [this]
      rw [Nat.mul_add, Nat.mul_one]
    have hmod : (a * (r - 1) + a) % p = a % p := by
      rw [← heq, hmul, Nat.mod_eq_of_lt hlt]
    have hmod0 : a * (r - 1) % p = 0 := by
      have h1' : (a * (r - 1) % p + a) % p = a := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, hmod, Nat.mod_eq_of_lt hlt]
      have hlt1 : a * (r - 1) % p < p := Nat.mod_lt _ (by omega)
      by_cases hge : a * (r - 1) % p + a < p
      · rw [Nat.mod_eq_of_lt hge] at h1'; omega
      · have hsubp : (a * (r - 1) % p + a) % p = a * (r - 1) % p + a - p := by
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        rw [hsubp] at h1'; omega
    exact Nat.dvd_of_mod_eq_zero hmod0
  rcases natPrime_dvd_mul hp hsub with hda | hdr
  · have := Nat.le_of_dvd (by omega) hda; omega
  · by_cases hz : r - 1 = 0
    · omega
    · have := Nat.le_of_dvd (by omega) hdr; omega

private theorem pow_mod_gcd {a r : Nat} (_hr : 2 ≤ r) :
    ∀ y x, a ^ x % r = 1 → a ^ y % r = 1 → a ^ (Nat.gcd x y) % r = 1 := by
  intro y
  induction y using Nat.strongRecOn with
  | ind y ih =>
    intro x hx hy
    by_cases hy0 : y = 0
    · subst hy0; simpa using hx
    · rw [Nat.gcd_comm, Nat.gcd_rec]
      have hxy : x % y < y := Nat.mod_lt x (Nat.pos_of_ne_zero hy0)
      have hrem : a ^ (x % y) % r = 1 := by
        have hdecomp : a ^ x % r = ((a ^ y % r) ^ (x / y) * (a ^ (x % y) % r)) % r := by
          have hdiv := Nat.div_add_mod x y
          conv => lhs; rw [← hdiv, Nat.pow_add, Nat.pow_mul]
          rw [Nat.mul_mod, Nat.pow_mod, Nat.mod_mul_mod]
        rw [hy, Nat.one_pow, Nat.one_mul, Nat.mod_mod] at hdecomp
        exact hdecomp.symm.trans hx
      rw [Nat.gcd_comm]
      exact ih (x % y) hxy y hy hrem

private theorem pocklington_prime_pow_dvd {n q e a v u w r : Nat}
    (hn : 2 ≤ n) (hn260 : n < 16 ^ 65) (hq : NatPrime q) (_he : 1 ≤ e) (hqe : q ^ e ∣ n - 1)
    (h1 : powMod a (n - 1) n = 1)
    (hv : powMod a ((n - 1) / q) n = v)
    (h2 : 1 ≤ v)
    (h3 : u * (v - 1) = w * n + 1)
    (hr : NatPrime r) (hrn : r ∣ n) : q ^ e ∣ r - 1 := by
  have hr2 := hr.1
  have hnm_lt : n - 1 < 16 ^ 65 := by omega
  have hqdiv_lt : (n - 1) / q < 16 ^ 65 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hnm_lt
  rw [powMod_eq hnm_lt] at h1
  rw [powMod_eq hqdiv_lt] at hv
  have ha_nm1 : a ^ (n - 1) % r = 1 := by
    have hmod := Nat.mod_mod_of_dvd (a ^ (n - 1)) hrn
    rw [h1, Nat.mod_eq_of_lt (by omega : 1 < r)] at hmod
    exact hmod.symm
  have ha_nd : ¬ r ∣ a := by
    intro hra
    have hda : r ∣ a ^ (n - 1) := by
      rw [show n - 1 = (n - 2) + 1 by omega, Nat.pow_succ]
      exact Nat.dvd_mul_left_of_dvd hra _
    rw [Nat.mod_eq_zero_of_dvd hda] at ha_nm1; omega
  have ha_rm1 : a ^ (r - 1) % r = 1 := by
    have hlt : a % r < r := Nat.mod_lt a (by omega)
    have hpos : 1 ≤ a % r := by
      by_cases hz : a % r = 0
      · exact absurd (Nat.dvd_of_mod_eq_zero hz) ha_nd
      · omega
    rw [Nat.pow_mod, flt_prime hr hpos hlt]
  let g := Nat.gcd (n - 1) (r - 1)
  have hag : a ^ g % r = 1 := pow_mod_gcd hr2 (r - 1) (n - 1) ha_nm1 ha_rm1
  have ha_notq : a ^ ((n - 1) / q) % r ≠ 1 := by
    intro heq
    have hvr : v % r = 1 := by rw [← hv]; exact (Nat.mod_mod_of_dvd _ hrn).trans heq
    have hrd : r ∣ v - 1 := by
      have hq := Nat.div_add_mod v r
      rw [hvr] at hq
      exact ⟨v / r, by omega⟩
    have hr1 : r ∣ u * (v - 1) := Nat.dvd_mul_left_of_dvd hrd u
    have hr2' : r ∣ w * n := Nat.dvd_mul_left_of_dvd hrn w
    have hr_one : r ∣ 1 := by
      obtain ⟨k1, hk1⟩ := hr1; obtain ⟨k2, hk2⟩ := hr2'
      rw [hk1, hk2] at h3
      exact ⟨k1 - k2, by rw [Nat.mul_sub]; omega⟩
    have := Nat.le_of_dvd (by decide) hr_one; omega
  have hqg : q ^ e ∣ g := by
    obtain ⟨k, hk⟩ := Nat.gcd_dvd_left (n - 1) (r - 1)
    by_cases hqk : q ∣ k
    · obtain ⟨k', hk'⟩ := hqk
      have hdiv : (n - 1) / q = g * k' := by
        have hqpos : 0 < q := by have := hq.1; omega
        have heq' : n - 1 = (g * k') * q := by
          rw [hk, hk']; dsimp only [g]; ac_rfl
        rw [heq', Nat.mul_div_cancel _ hqpos]
      exfalso
      apply ha_notq
      rw [hdiv, Nat.pow_mul, Nat.pow_mod, hag, Nat.one_pow, Nat.mod_eq_of_lt (by omega : 1 < r)]
    · have hcop : Nat.Coprime (q ^ e) k := (natPrime_coprime_of_not_dvd hq hqk).pow_left e
      rw [hk] at hqe
      exact hcop.dvd_of_dvd_mul_right hqe
  exact Nat.dvd_trans hqg (Nat.gcd_dvd_right (n - 1) (r - 1))

private theorem pocklington1 {n q e a v u w : Nat} (hn : 2 ≤ n) (hn260 : n < 16 ^ 65)
    (hq : NatPrime q) (he : 1 ≤ e)
    (hqe : (n - 1) % (q ^ e) = 0) (hsq : n < q ^ e * q ^ e)
    (h1 : powMod a (n - 1) n = 1)
    (hv : powMod a ((n - 1) / q) n = v)
    (h2 : 1 ≤ v) (h3 : u * (v - 1) = w * n + 1) : NatPrime n :=
  Classical.byContradiction fun hnp => by
    obtain ⟨r, hrp, hrn, hrr⟩ := exists_prime_dvd_le_sqrt hn hnp
    have hdvd := pocklington_prime_pow_dvd hn hn260 hq he (Nat.dvd_of_mod_eq_zero hqe)
      h1 hv h2 h3 hrp hrn
    have hr2 := hrp.1
    have hrle : q ^ e ≤ r - 1 := Nat.le_of_dvd (by omega) hdvd
    have hlt : q ^ e < r := by omega
    have hlt2 : q ^ e * q ^ e < r * r := Nat.mul_lt_mul_of_lt_of_lt hlt hlt
    exact Nat.not_lt.mpr hrr (Nat.lt_trans hsq hlt2)

private theorem pocklington2 {n q1 e1 q2 e2 a1 v1 u1 w1 a2 v2 u2 w2 : Nat}
    (hn : 2 ≤ n) (hn260 : n < 16 ^ 65)
    (hq1 : NatPrime q1) (hq2 : NatPrime q2) (hne : q1 ≠ q2) (he1 : 1 ≤ e1) (he2 : 1 ≤ e2)
    (h1d : (n - 1) % (q1 ^ e1) = 0) (h2d : (n - 1) % (q2 ^ e2) = 0)
    (hsq : n < (q1 ^ e1 * q2 ^ e2) * (q1 ^ e1 * q2 ^ e2))
    (h1a : powMod a1 (n - 1) n = 1) (h1v : powMod a1 ((n - 1) / q1) n = v1)
    (h1b : 1 ≤ v1) (h1c : u1 * (v1 - 1) = w1 * n + 1)
    (h2a : powMod a2 (n - 1) n = 1) (h2v : powMod a2 ((n - 1) / q2) n = v2)
    (h2b : 1 ≤ v2) (h2c : u2 * (v2 - 1) = w2 * n + 1) : NatPrime n :=
  Classical.byContradiction fun hnp => by
    obtain ⟨r, hrp, hrn, hrr⟩ := exists_prime_dvd_le_sqrt hn hnp
    have hd1 := pocklington_prime_pow_dvd hn hn260 hq1 he1 (Nat.dvd_of_mod_eq_zero h1d)
      h1a h1v h1b h1c hrp hrn
    have hd2 := pocklington_prime_pow_dvd hn hn260 hq2 he2 (Nat.dvd_of_mod_eq_zero h2d)
      h2a h2v h2b h2c hrp hrn
    have hcop : Nat.Coprime (q1 ^ e1) (q2 ^ e2) :=
      ((natPrime_coprime_of_ne hq1 hq2 hne).pow_left e1).pow_right e2
    have hd12 : q1 ^ e1 * q2 ^ e2 ∣ r - 1 := hcop.mul_dvd_of_dvd_of_dvd hd1 hd2
    have hlt : q1 ^ e1 * q2 ^ e2 < r := by
      have hr2 := hrp.1
      have := Nat.le_of_dvd (by omega) hd12; omega
    have hlt2 : (q1 ^ e1 * q2 ^ e2) * (q1 ^ e1 * q2 ^ e2) < r * r :=
      Nat.mul_lt_mul_of_lt_of_lt hlt hlt
    exact Nat.not_lt.mpr hrr (Nat.lt_trans hsq hlt2)

private def trialCheckFuel (n : Nat) : Nat → Nat → Bool
  | 0, d => decide (d * d > n)
  | fuel + 1, d =>
    if d * d > n then true
    else if n % d == 0 then false
    else trialCheckFuel n fuel (d + 1)

private theorem trialCheckFuel_sound {n : Nat} :
    ∀ fuel d, trialCheckFuel n fuel d = true → ∀ k, d ≤ k → k * k ≤ n → ¬ k ∣ n
  | 0, d, h, k, hdk, hkk, _ => by
    simp only [trialCheckFuel, decide_eq_true_eq] at h
    have := Nat.mul_le_mul hdk hdk; omega
  | fuel + 1, d, h, k, hdk, hkk, hkn => by
    unfold trialCheckFuel at h
    by_cases hgt : d * d > n
    · have := Nat.mul_le_mul hdk hdk; omega
    · simp only [hgt, ↓reduceIte] at h
      by_cases hmod : n % d = 0
      · simp [hmod] at h
      · simp only [beq_eq_false_iff_ne.mpr hmod] at h
        by_cases hkd : k = d
        · subst hkd; exact hmod (Nat.mod_eq_zero_of_dvd hkn)
        · exact trialCheckFuel_sound fuel (d + 1) h k (by omega) hkk hkn

private theorem prime_of_trial {n : Nat} (hn : 2 ≤ n) (h : trialCheckFuel n 25 2 = true) :
    NatPrime n :=
  Classical.byContradiction fun hnp => by
    obtain ⟨r, hrp, hrn, hrr⟩ := exists_prime_dvd_le_sqrt hn hnp
    exact trialCheckFuel_sound 25 2 h r hrp.1 hrr hrn

private theorem prime_3 : NatPrime 3 := prime_of_trial (by decide) (by decide)
private theorem prime_5 : NatPrime 5 := prime_of_trial (by decide) (by decide)
private theorem prime_17 : NatPrime 17 := prime_of_trial (by decide) (by decide)
private theorem prime_43 : NatPrime 43 := prime_of_trial (by decide) (by decide)
private theorem prime_151 : NatPrime 151 := prime_of_trial (by decide) (by decide)
private theorem prime_181 : NatPrime 181 := prime_of_trial (by decide) (by decide)
private theorem prime_197 : NatPrime 197 := prime_of_trial (by decide) (by decide)
private theorem prime_313 : NatPrime 313 := prime_of_trial (by decide) (by decide)
private theorem prime_337 : NatPrime 337 := prime_of_trial (by decide) (by decide)

private theorem prime_919 : NatPrime 919 :=
  pocklington2 (by decide) (by decide) prime_3 prime_17 (by decide) (e1 := 3) (e2 := 1)
    (a1 := 5) (v1 := 52) (u1 := 901) (w1 := 50)
    (a2 := 2) (v2 := 416) (u2 := 888) (w2 := 401)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem prime_1087 : NatPrime 1087 :=
  pocklington1 (by decide) (by decide) prime_181 (e := 1) (a := 2) (v := 64) (u := 1018) (w := 59)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem prime_1511 : NatPrime 1511 :=
  pocklington1 (by decide) (by decide) prime_151 (e := 1) (a := 2)
    (v := 1024) (u := 418) (w := 283)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem prime_3023 : NatPrime 3023 :=
  pocklington1 (by decide) (by decide) prime_1511 (e := 1) (a := 2) (v := 4) (u := 1008) (w := 1)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem prime_3677 : NatPrime 3677 :=
  pocklington1 (by decide) (by decide) prime_919 (e := 1) (a := 2) (v := 16) (u := 1716) (w := 7)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem prime_4349 : NatPrime 4349 :=
  pocklington1 (by decide) (by decide) prime_1087 (e := 1) (a := 2) (v := 16) (u := 290) (w := 1)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem prime_78283 : NatPrime 78283 :=
  pocklington1 (by decide) (by decide) prime_4349 (e := 1) (a := 2)
    (v := 27295) (u := 45308) (w := 15797)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem prime_104471 : NatPrime 104471 :=
  pocklington1 (by decide) (by decide) prime_337 (e := 1) (a := 2)
    (v := 41739) (u := 27776) (w := 11097)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem prime_155317 : NatPrime 155317 :=
  pocklington1 (by decide) (by decide) prime_43 (e := 2) (a := 2)
    (v := 23632) (u := 148074) (w := 22529)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem prime_704251 : NatPrime 704251 :=
  pocklington2 (by decide) (by decide) prime_313 prime_5 (by decide) (e1 := 1) (e2 := 3)
    (a1 := 2) (v1 := 148689) (u1 := 512127) (w1 := 108125)
    (a2 := 2) (v2 := 574807) (u2 := 306580) (w2 := 250229)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem prime_3969899 : NatPrime 3969899 :=
  pocklington1 (by decide) (by decide) prime_104471 (e := 1) (a := 2)
    (v := 2100184) (u := 2243650) (w := 1186951)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem prime_191039911 : NatPrime 191039911 :=
  pocklington1 (by decide) (by decide) prime_155317 (e := 1) (a := 2)
    (v := 76243073) (u := 69522358) (w := 27746025)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem prime_66417393611 : NatPrime 66417393611 :=
  pocklington2 (by decide) (by decide) prime_3677 prime_197 (by decide) (e1 := 1) (e2 := 1)
    (a1 := 2) (v1 := 66219752670) (u1 := 49445954925) (w1 := 49298816584)
    (a2 := 2) (v2 := 34676449721) (u2 := 51215684949) (w2 := 26739653989)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem prime_1002328039319 : NatPrime 1002328039319 :=
  pocklington1 (by decide) (by decide) prime_3969899 (e := 1) (a := 2)
    (v := 221842812587) (u := 718861591819) (w := 159103877307)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem prime_11290956913871 : NatPrime 11290956913871 :=
  pocklington1 (by decide) (by decide) prime_66417393611 (e := 1) (a := 2)
    (v := 11005834445932) (u := 4247528171144) (w := 4140268376953)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem prime_46076956964474543 : NatPrime 46076956964474543 :=
  pocklington2 (by decide) (by decide) prime_704251 prime_78283 (by decide) (e1 := 1) (e2 := 1)
    (a1 := 2) (v1 := 14924512230972257) (u1 := 14499061334772664) (w1 := 4696304454204081)
    (a2 := 2) (v2 := 26474877516403237) (u2 := 41560644167870315) (w2 := 23879896510863973)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem prime_208150935158385979 : NatPrime 208150935158385979 :=
  pocklington2 (by decide) (by decide) prime_191039911 prime_3023 (by decide) (e1 := 1) (e2 := 1)
    (a1 := 2) (v1 := 89709188498985666) (u1 := 133855595432530999) (w1 := 57689276452991746)
    (a2 := 2) (v2 := 178020065538317618) (u2 := 70005499209399486) (w2 := 59871859561029959)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem prime_2624747550333869278416773953 : NatPrime 2624747550333869278416773953 :=
  pocklington1 (by decide) (by decide) prime_208150935158385979 (e := 1) (a := 2)
    (v := 9274061155462587152010873)
    (u := 2035673288804527262494271578)
    (w := 7192675947259547095846255)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem prime_774023187263532362759620327192479577272145303 :
    NatPrime 774023187263532362759620327192479577272145303 :=
  pocklington2 (by decide) (by decide) prime_46076956964474543 prime_11290956913871 (by decide)
    (e1 := 1) (e2 := 1) (a1 := 2)
    (v1 := 239904036708680826588713273592995675716678834)
    (u1 := 632032488684931311808149900400938671518447982)
    (w1 := 195894836048269483691189999882415607806979835)
    (a2 := 2)
    (v2 := 62363334908586357327233683356375951471604756)
    (u2 := 320823578353898442153005187681585320549721256)
    (w2 := 25848874546239207388856993115695594837749793)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem prime_835945042244614951780389953367877943453916927241 :
    NatPrime 835945042244614951780389953367877943453916927241 :=
  pocklington1 (by decide) (by decide) prime_774023187263532362759620327192479577272145303
    (e := 1) (a := 2)
    (v := 759074791811550622595041579907670563367995104130)
    (u := 829816007257442285709994915664332448456883264405)
    (w := 753509359011803945872605034392251507628474740084)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Kernel-verified Pocklington primality certificate for NIST P-256 field prime `p256`. -/
public theorem p256_prime : NatPrime p256 :=
  pocklington1 (by decide) (by decide) prime_835945042244614951780389953367877943453916927241
    (e := 1) (a := 2)
    (v := 49835480456766173544607506164699712169824023691580347094409044481755491731278)
    (u := 35893950584104763925847036954507472337811148100266109799856099637894785463246)
    (w := 15448311581982382821756396509525202587693568224294205004967363464185155815691)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Kernel-verified Pocklington primality certificate for NIST P-256 subgroup order `n256`. -/
public theorem n256_prime : NatPrime n256 :=
  pocklington2 (by decide) (by decide) prime_2624747550333869278416773953 prime_1002328039319
    (by decide) (e1 := 1) (e2 := 1) (a1 := 2)
    (v1 := 87100853353288773503221377379439407917267979139877395891460378271501865302703)
    (u1 := 51921223869577043025896233410665706485550009771255122920941358412934482395187)
    (w1 := 39056061057604895623894328425221634065315908529882929548383616334901599789017)
    (a2 := 2)
    (v2 := 75826181402772799521319382390190118258099127975743022721581095372707945421081)
    (u2 := 9631013060085677371482002832704039550345574303883859918124457045788451041694)
    (w2 := 6306846593464998713267894978977654199470285288516574978017596443495004344351)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Multiplicative inverse law for Fermat inversion in `𝔽_{p256}`: `a^(p-2) * a ≡ 1 (mod p)`. -/
public theorem fpInv_mul_self {a : Nat} (h1 : 1 ≤ a) (hlt : a < p256) :
    fpMul (fpInv a) a = 1 := by
  unfold fpMul fpInv
  rw [Nat.mod_mul_mod, ← Nat.pow_succ, Nat.succ_eq_add_one,
    show p256 - 2 + 1 = p256 - 1 by decide]
  exact flt_prime p256_prime h1 hlt

/-- Multiplicative inverse law for Fermat inversion in `𝔽_{n256}`: `a^(n-2) * a ≡ 1 (mod n)`. -/
public theorem ordInv_mul_self {a : Nat} (h1 : 1 ≤ a) (hlt : a < n256) :
    ordMul (ordInv a) a = 1 := by
  unfold ordMul ordInv
  rw [Nat.mod_mul_mod, ← Nat.pow_succ, Nat.succ_eq_add_one,
    show n256 - 2 + 1 = n256 - 1 by decide]
  exact flt_prime n256_prime h1 hlt

public theorem fpInv_zero : fpInv 0 = 0 :=
  (fpInvChain_eq_fpInv 0).symm.trans (by decide : fpInvChain 0 = 0)

public theorem fpInv_one : fpInv 1 = 1 :=
  (fpInvChain_eq_fpInv 1).symm.trans (by decide : fpInvChain 1 = 1)

/-! ## 2. 4-Limb CIOS Montgomery Multiplication & Scalar Arithmetic Modulo `n256` -/

public theorem n256_pos : 0 < n256 := by decide
public theorem n256_lt_pow256 : n256 < 2 ^ 256 := by decide
public theorem n256_lt_p256 : n256 < p256 := by decide
public theorem p256_lt_two_n256 : p256 < 2 * n256 := by decide
public theorem pow256_lt_two_n256 : 2 ^ 256 < 2 * n256 := by decide
public theorem evalSat_n256Limbs : evalSat n256Limbs = n256 := by decide
public theorem evalSat_n256R2Limbs : evalSat n256R2Limbs = n256R2 := by decide
public theorem n256R_mod_eq : n256R % n256 = n256RMod := by decide
public theorem n256R2_mod_eq : (n256R * n256R) % n256 = n256R2 := by decide
public theorem n256R_mul_RInv_mod : (n256R * n256RInv) % n256 = 1 := by decide
public theorem n256_mul_montN0_mod : (n256 * n256MontN0) % 2 ^ 64 = 2 ^ 64 - 1 := by decide
public theorem n256R2_lt_n256 : n256R2 < n256 := by decide
public theorem n256RInv_lt_n256 : n256RInv < n256 := by decide
public theorem limbs64_n256Limbs : Limbs64 4 n256Limbs := by c0_limb
public theorem limbs64_n256R2Limbs : Limbs64 4 n256R2Limbs := by c0_limb

/-- Correctness of `ordCondSub5` (`ecdsa_ord_cond_sub5`) for all 5-limb values `< 2 * n256`. -/
public theorem ordCondSub5_spec {u : List Nat} (hu : Limbs64 5 u) (hlt2 : evalSat u < 2 * n256) :
    Limbs64 4 (ordCondSub5 u) ∧
    evalSat (ordCondSub5 u) = evalSat u % n256 ∧
    evalSat (ordCondSub5 u) < n256 := by
  obtain ⟨u0, u1, u2, u3, u4, rfl, hu0, hu1, hu2, hu3, hu4⟩ := limbs64_5_unpack hu
  dsimp only [ordCondSub5, limb, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.getD]
  have hu_lo : Limbs64 4 [u0, u1, u2, u3] := by c0_limb
  rcases hsub : sub4 [u0, u1, u2, u3] n256Limbs with ⟨d, w3⟩
  have hs := sub4_spec hu_lo limbs64_n256Limbs
  rw [hsub, evalSat_n256Limbs] at hs
  rcases hs with ⟨hd_limbs, hw3_le, hd_eq, _⟩
  rcases hsb4 : subBorrow64 w3 u4 0 with ⟨d4, w4⟩
  obtain ⟨hd4_lt, hw4_le, hd4_eq⟩ := subBorrow64_eq hsb4 hw3_le hu4 (by decide : 0 < 2 ^ 64)
  dsimp only at hd_limbs hw3_le hd_eq ⊢
  rw [select4_eq w4 hd_limbs hu_lo]
  have hu_split : evalSat [u0, u1, u2, u3, u4] = evalSat [u0, u1, u2, u3] + 2 ^ 256 * u4 := by
    c0_limb
  have ⟨hmod, hlt⟩ := condSub_ext_spec (evalSat_lt_pow hd_limbs) n256_lt_pow256 hlt2 hu_split
    hd_eq hd4_eq hd4_lt hw3_le hw4_le
  by_cases hw4_0 : w4 = 0 <;> simp only [hw4_0, ↓reduceIte] at hmod hlt ⊢
  · exact ⟨hd_limbs, hmod, hlt⟩
  · exact ⟨hu_lo, hmod, hlt⟩

/-- Correctness of `ordReduceOnceLimbs` (`ecdsa_ord_reduce_once`) for 4-limb values `< 2^256`. -/
public theorem ordReduceOnceLimbs_spec {a : List Nat} (ha : Limbs64 4 a) :
    Limbs64 4 (ordReduceOnceLimbs a) ∧
    evalSat (ordReduceOnceLimbs a) = evalSat a % n256 ∧
    evalSat (ordReduceOnceLimbs a) < n256 := by
  obtain ⟨a0, a1, a2, a3, rfl, ha0, ha1, ha2, ha3⟩ := limbs64_4_unpack ha
  dsimp only [ordReduceOnceLimbs, limb, List.getD, List.getElem?_cons_zero,
    List.getElem?_cons_succ, Option.getD]
  have hu5 : Limbs64 5 [a0, a1, a2, a3, 0] := by c0_limb
  have heq : evalSat [a0, a1, a2, a3, 0] = evalSat [a0, a1, a2, a3] := by c0_limb
  have hlt : evalSat [a0, a1, a2, a3, 0] < 2 * n256 := by
    rw [heq]; exact Nat.lt_trans (evalSat_lt_pow ha) pow256_lt_two_n256
  have ⟨hl, hm, hlt'⟩ := ordCondSub5_spec hu5 hlt
  rw [heq] at hm; exact ⟨hl, hm, hlt'⟩

/-- Correctness of `ordAddLimbs` (`ecdsa_ord_add`) for canonical inputs `< n256`. -/
public theorem ordAddLimbs_spec {a b : List Nat} (ha : Limbs64 4 a) (hb : Limbs64 4 b)
    (ha_lt : evalSat a < n256) (hb_lt : evalSat b < n256) :
    Limbs64 4 (ordAddLimbs a b) ∧
    evalSat (ordAddLimbs a b) = ordAdd (evalSat a) (evalSat b) ∧
    evalSat (ordAddLimbs a b) < n256 := by
  dsimp only [ordAddLimbs, ordAdd]
  rcases h_add : add4 a b with ⟨s, c⟩
  have hs_spec := add4_spec ha hb
  rw [h_add] at hs_spec
  rcases hs_spec with ⟨hs_limbs, hc_le, hs_eq⟩
  dsimp only at hs_limbs hc_le hs_eq
  obtain ⟨s0, s1, s2, s3, rfl, hs0, hs1, hs2, hs3⟩ := limbs64_4_unpack hs_limbs
  dsimp only [limb, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD]
  have hc_lt : c < 2 ^ 64 := by omega
  have hu5 : Limbs64 5 [s0, s1, s2, s3, c] := by c0_limb
  have hu5_eq : evalSat [s0, s1, s2, s3, c] = evalSat a + evalSat b := by c0_limb
  have hsum_lt : evalSat [s0, s1, s2, s3, c] < 2 * n256 := by rw [hu5_eq]; omega
  have ⟨hcl, hcm, hclt⟩ := ordCondSub5_spec hu5 hsum_lt
  rw [hu5_eq] at hcm; exact ⟨hcl, hcm, hclt⟩

private theorem cios_step_combine
    (W B N ai m a0 a1 a2 a3 a4 u0 u1 u2 u3 c1 u4 u5 q1 q2 q3 cm r3 ch : Nat)
    (e1 : u0 + W * (u1 + W * (u2 + W * (u3 + W * c1))) =
      B * ai + (a0 + W * (a1 + W * (a2 + W * a3))))
    (e2 : u4 + W * u5 = 0 + a4 + c1)
    (e3 : 0 + W * (q1 + W * (q2 + W * (q3 + W * cm))) =
      N * m + (u0 + W * (u1 + W * (u2 + W * u3))))
    (e4 : r3 + W * ch = 0 + u4 + cm) :
    W * (q1 + W * (q2 + W * (q3 + W * (r3 + W * (u5 + ch))))) =
      (a0 + W * (a1 + W * (a2 + W * (a3 + W * a4)))) + ai * B + m * N := by
  have hinner : r3 + W * (u5 + ch) = cm + a4 + c1 := by rw [Nat.mul_add]; omega
  have hW4 : W * (W * (W * (W * (r3 + W * (u5 + ch))))) =
      W * (W * (W * (W * cm))) + W * (W * (W * (W * a4))) + W * (W * (W * (W * c1))) := by
    rw [hinner]; simp only [Nat.mul_add]
  have hL : W * (q1 + W * (q2 + W * (q3 + W * (r3 + W * (u5 + ch))))) =
      (0 + W * (q1 + W * (q2 + W * (q3 + W * cm)))) +
        W * (W * (W * (W * a4))) + W * (W * (W * (W * c1))) := by
    simp only [Nat.mul_add, Nat.zero_add] at hW4 ⊢; omega
  have hU : (u0 + W * (u1 + W * (u2 + W * u3))) + W * (W * (W * (W * c1))) =
      u0 + W * (u1 + W * (u2 + W * (u3 + W * c1))) := by
    simp only [Nat.mul_add]; omega
  have hA : (a0 + W * (a1 + W * (a2 + W * a3))) + W * (W * (W * (W * a4))) =
      a0 + W * (a1 + W * (a2 + W * (a3 + W * a4))) := by
    simp only [Nat.mul_add]; omega
  rw [hL, e3]
  have hstep : N * m + (u0 + W * (u1 + W * (u2 + W * u3))) +
      W * (W * (W * (W * a4))) + W * (W * (W * (W * c1))) =
      N * m + ((u0 + W * (u1 + W * (u2 + W * u3))) + W * (W * (W * (W * c1)))) +
      W * (W * (W * (W * a4))) := by omega
  rw [hstep, hU, e1]
  have hcomm1 : B * ai = ai * B := Nat.mul_comm B ai
  have hcomm2 : N * m = m * N := Nat.mul_comm N m
  rw [hcomm1, hcomm2]; omega

private theorem cios_4steps_combine
    (W B x0 x1 x2 x3 v1 v2 v3 v4 n c0 c1 c2 c3 : Nat)
    (e1 : W * v1 = x0 * B + c0 * n)
    (e2 : W * v2 = v1 + x1 * B + c1 * n)
    (e3 : W * v3 = v2 + x2 * B + c2 * n)
    (e4 : W * v4 = v3 + x3 * B + c3 * n) :
    W * (W * (W * (W * v4))) =
      (x0 + W * (x1 + W * (x2 + W * x3))) * B +
      n * (c0 + W * (c1 + W * (c2 + W * c3))) := by
  have s3 : W * (W * v4) = v2 + (x2 + W * x3) * B + n * (c2 + W * c3) := by
    rw [e4, Nat.mul_add, Nat.mul_add, e3]; simp only [Nat.mul_add, Nat.add_mul]
    have a1 : W * (x3 * B) = W * x3 * B := by ac_rfl
    have a2 : c2 * n = n * c2 := by ac_rfl
    have a3 : W * (c3 * n) = n * (W * c3) := by ac_rfl
    rw [a1, a2, a3]; omega
  have s2 : W * (W * (W * v4)) =
      v1 + (x1 + W * (x2 + W * x3)) * B + n * (c1 + W * (c2 + W * c3)) := by
    rw [s3, Nat.mul_add, Nat.mul_add, e2]
    have a1 : W * ((x2 + W * x3) * B) = W * (x2 + W * x3) * B := by ac_rfl
    have a2 : c1 * n = n * c1 := by ac_rfl
    have a3 : W * (n * (c2 + W * c3)) = n * (W * (c2 + W * c3)) := by ac_rfl
    have a4 : (x1 + W * (x2 + W * x3)) * B = x1 * B + W * (x2 + W * x3) * B := Nat.add_mul _ _ _
    have a5 : n * (c1 + W * (c2 + W * c3)) = n * c1 + n * (W * (c2 + W * c3)) := Nat.mul_add _ _ _
    rw [a1, a2, a3, a4, a5]; omega
  rw [s2, Nat.mul_add, Nat.mul_add, e1]
  have a1 : W * ((x1 + W * (x2 + W * x3)) * B) = W * (x1 + W * (x2 + W * x3)) * B := by ac_rfl
  have a2 : c0 * n = n * c0 := by ac_rfl
  have a3 : W * (n * (c1 + W * (c2 + W * c3))) = n * (W * (c1 + W * (c2 + W * c3))) := by ac_rfl
  have a4 : (x0 + W * (x1 + W * (x2 + W * x3))) * B =
      x0 * B + W * (x1 + W * (x2 + W * x3)) * B := Nat.add_mul _ _ _
  have a5 : n * (c0 + W * (c1 + W * (c2 + W * c3))) =
      n * c0 + n * (W * (c1 + W * (c2 + W * c3))) := Nat.mul_add _ _ _
  rw [a1, a2, a3, a4, a5]; omega

/-- `5 -> 6`-limb multiply-accumulate specification (`ordAddMulLimb5`). -/
public theorem ordAddMulLimb5_spec {acc b : List Nat} {ai : Nat}
    (hacc : Limbs64 5 acc) (hai : ai < 2 ^ 64) (hb : Limbs64 4 b) :
    ∃ u0 u1 u2 u3 u4 u5,
      ordAddMulLimb5 acc ai b = [u0, u1, u2, u3, u4, u5] ∧
      u0 < 2 ^ 64 ∧ u1 < 2 ^ 64 ∧ u2 < 2 ^ 64 ∧ u3 < 2 ^ 64 ∧ u4 < 2 ^ 64 ∧ u5 ≤ 1 ∧
      evalSat [u0, u1, u2, u3, u4, u5] = evalSat acc + ai * evalSat b := by
  obtain ⟨a0, a1, a2, a3, a4, rfl, ha0, ha1, ha2, ha3, ha4⟩ := limbs64_5_unpack hacc
  obtain ⟨b0, b1, b2, b3, rfl, hb0, hb1, hb2, hb3⟩ := limbs64_4_unpack hb
  dsimp only [ordAddMulLimb5, limb, List.getD, List.getElem?_cons_zero,
    List.getElem?_cons_succ, Option.getD]
  have ⟨hr1_l, hr1_eq⟩ := mulRowAcc4_spec hb0 hb1 hb2 hb3 hai ha0 ha1 ha2 ha3
  obtain ⟨u0, u1, u2, u3, c1, hr1_def, hu0, hu1, hu2, hu3, hc1⟩ := limbs64_5_unpack hr1_l
  rw [hr1_def] at hr1_eq ⊢
  dsimp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD]
  rcases htop1 : addCarry64 0 a4 c1 with ⟨u4, u5⟩
  obtain ⟨hu4, hu5_le, htop1_eq⟩ := addCarry64_eq_le htop1 (Nat.zero_le 1) ha4 hc1
  dsimp only
  refine ⟨u0, u1, u2, u3, u4, u5, rfl, hu0, hu1, hu2, hu3, hu4, hu5_le, ?_⟩
  have heq : ∀ (W B : Nat),
      u0 + W * (u1 + W * (u2 + W * (u3 + W * c1))) =
        B * ai + (a0 + W * (a1 + W * (a2 + W * a3))) →
      u4 + W * u5 = 0 + a4 + c1 →
      u0 + W * (u1 + W * (u2 + W * (u3 + W * (u4 + W * u5)))) =
        (a0 + W * (a1 + W * (a2 + W * (a3 + W * a4)))) + ai * B := by
    intro W B e1 e2
    have h1 : u0 + W * (u1 + W * (u2 + W * (u3 + W * (0 + a4 + c1)))) =
        (u0 + W * (u1 + W * (u2 + W * (u3 + W * c1)))) + W * (W * (W * (W * a4))) := by
      simp only [Nat.zero_add, Nat.mul_add]; ac_rfl
    have h2 : a0 + W * (a1 + W * (a2 + W * (a3 + W * a4))) =
        (a0 + W * (a1 + W * (a2 + W * a3))) + W * (W * (W * (W * a4))) := by
      simp only [Nat.mul_add]; ac_rfl
    rw [e2, h1, h2, e1, Nat.mul_comm B ai]; ac_rfl
  simp only [evalSat, Nat.mul_zero, Nat.add_zero] at hr1_eq ⊢
  exact heq (2 ^ 64) (b0 + 2 ^ 64 * (b1 + 2 ^ 64 * (b2 + 2 ^ 64 * b3))) hr1_eq htop1_eq

private theorem ordMontStep6_eq (u0 u1 u2 u3 u4 u5 z0 q1 q2 q3 cm r3 ch : Nat)
    (hr : mulRowAcc4 0xf3b9cac2fc632551 0xbce6faada7179e84 0xffffffffffffffff
      0xffffffff00000000 ((u0 * n256MontN0) % 2 ^ 64) u0 u1 u2 u3 = [z0, q1, q2, q3, cm])
    (ht : addCarry64 0 u4 cm = (r3, ch)) :
    ordMontStep6 [u0, u1, u2, u3, u4, u5] = [q1, q2, q3, r3, u5 + ch] := by
  have h1 : ∀ row : List Nat, row = [z0, q1, q2, q3, cm] →
      (let p := addCarry64 0 u4 (limb row 4)
       [limb row 1, limb row 2, limb row 3, p.1, u5 + p.2]) = [q1, q2, q3, r3, u5 + ch] := by
    rintro _ rfl
    have h2 : ∀ p : Nat × Nat, p = (r3, ch) →
        [q1, q2, q3, p.1, u5 + p.2] = [q1, q2, q3, r3, u5 + ch] := by
      rintro _ rfl; rfl
    exact h2 _ ht
  exact h1 _ hr

/-- Single `6 -> 5`-limb Montgomery reduction step specification modulo `n256` (`ordMontStep6`). -/
public theorem ordMontStep6_spec {u0 u1 u2 u3 u4 u5 : Nat}
    (hu0 : u0 < 2 ^ 64) (hu1 : u1 < 2 ^ 64) (hu2 : u2 < 2 ^ 64) (hu3 : u3 < 2 ^ 64)
    (hu4 : u4 < 2 ^ 64) (hu5 : u5 ≤ 1) :
    Limbs64 5 (ordMontStep6 [u0, u1, u2, u3, u4, u5]) ∧
    ∃ m, m < 2 ^ 64 ∧
      2 ^ 64 * evalSat (ordMontStep6 [u0, u1, u2, u3, u4, u5]) =
        evalSat [u0, u1, u2, u3, u4, u5] + m * n256 := by
  have hm_lt : (u0 * n256MontN0) % 2 ^ 64 < 2 ^ 64 := Nat.mod_lt _ (by decide)
  have ⟨hr2_l, hr2_eq⟩ := mulRowAcc4_spec
    (by decide : 0xf3b9cac2fc632551 < 2 ^ 64) (by decide : 0xbce6faada7179e84 < 2 ^ 64)
    (by decide : 0xffffffffffffffff < 2 ^ 64) (by decide : 0xffffffff00000000 < 2 ^ 64)
    hm_lt hu0 hu1 hu2 hu3
  change evalSat _ = evalSat n256Limbs * ((u0 * n256MontN0) % 2 ^ 64) + _ at hr2_eq
  rw [evalSat_n256Limbs] at hr2_eq
  obtain ⟨z0, q1, q2, q3, cm, hr2_def, hz0, hq1, hq2, hq3, hcm⟩ := limbs64_5_unpack hr2_l
  rw [hr2_def] at hr2_eq
  rcases htop2 : addCarry64 0 u4 cm with ⟨r3, ch⟩
  obtain ⟨hr3, hch_le, htop2_eq⟩ := addCarry64_eq_le htop2 (Nat.zero_le 1) hu4 hcm
  rw [ordMontStep6_eq u0 u1 u2 u3 u4 u5 z0 q1 q2 q3 cm r3 ch hr2_def htop2]
  let m := (u0 * n256MontN0) % 2 ^ 64
  have hz0_zero : z0 = 0 := by
    have hmod_l : evalSat [z0, q1, q2, q3, cm] % 2 ^ 64 = z0 := by
      rw [evalSat_eq_evalRadix]; exact evalRadix_mod_base _ hz0
    have hmod_r : (n256 * m + evalSat [u0, u1, u2, u3]) % 2 ^ 64 = 0 := by
      dsimp only [evalSat]
      rw [← Nat.add_assoc (n256 * m) u0 _, Nat.add_mul_mod_self_left]
      have hm_eq : (n256 * m + u0) % 2 ^ 64 = 0 := by
        calc (n256 * ((u0 * n256MontN0) % 2 ^ 64) + u0) % 2 ^ 64
            = (n256 * (u0 * n256MontN0) + u0) % 2 ^ 64 := by
                rw [Nat.add_mod, Nat.mul_mod_mod, ← Nat.add_mod]
          _ = (((n256 * n256MontN0) % 2 ^ 64) * u0 + u0) % 2 ^ 64 := by
                rw [show n256 * (u0 * n256MontN0) = (n256 * n256MontN0) * u0 by ac_rfl,
                  Nat.add_mod, ← Nat.mod_mul_mod, ← Nat.add_mod]
          _ = ((2 ^ 64 - 1) * u0 + u0) % 2 ^ 64 := by rw [n256_mul_montN0_mod]
          _ = (2 ^ 64 * u0) % 2 ^ 64 := by
                congr 1; rw [Nat.sub_mul, Nat.one_mul]
                exact Nat.sub_add_cancel (Nat.le_mul_of_pos_left u0 (by decide))
          _ = 0 := Nat.mul_mod_right _ _
      exact hm_eq
    rw [← hmod_l, hr2_eq, hmod_r]
  have hu5ch : u5 + ch < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.add_le_add hu5 hch_le) (by decide)
  have hlimbs5 : Limbs64 5 [q1, q2, q3, r3, u5 + ch] :=
    ⟨rfl, by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl <;> assumption⟩
  refine ⟨hlimbs5, m, hm_lt, ?_⟩
  rw [hz0_zero] at hr2_eq
  have heq : ∀ (W N : Nat),
      0 + W * (q1 + W * (q2 + W * (q3 + W * cm))) =
        N * m + (u0 + W * (u1 + W * (u2 + W * u3))) →
      r3 + W * ch = 0 + u4 + cm →
      W * (q1 + W * (q2 + W * (q3 + W * (r3 + W * (u5 + ch))))) =
        (u0 + W * (u1 + W * (u2 + W * (u3 + W * (u4 + W * u5))))) + m * N := by
    intro W N e1 e2
    have hinner : r3 + W * (u5 + ch) = cm + (u4 + W * u5) := by
      have h' : r3 + W * ch = u4 + cm := by simpa using e2
      rw [Nat.mul_add, ← Nat.add_assoc, Nat.add_comm r3, Nat.add_assoc, h']; ac_rfl
    have h1 : W * (q1 + W * (q2 + W * (q3 + W * (cm + (u4 + W * u5))))) =
        (0 + W * (q1 + W * (q2 + W * (q3 + W * cm)))) +
          W * (W * (W * (W * (u4 + W * u5)))) := by
      simp only [Nat.zero_add, Nat.mul_add]; ac_rfl
    have h2 : u0 + W * (u1 + W * (u2 + W * (u3 + W * (u4 + W * u5)))) =
        (u0 + W * (u1 + W * (u2 + W * u3))) + W * (W * (W * (W * (u4 + W * u5)))) := by
      simp only [Nat.mul_add]; ac_rfl
    rw [hinner, h1, h2, e1, Nat.mul_comm N m]; ac_rfl
  simp only [evalSat, Nat.mul_zero, Nat.add_zero] at hr2_eq ⊢
  exact heq (2 ^ 64) n256 hr2_eq htop2_eq

/-- Single CIOS step invariant modulo `n256` (valid for arbitrary `b < 2^256`, tightening to
`< 2 * n256` whenever `acc < 2 * n256` and `b < n256`). -/
public theorem ordCiosStep_wide_spec {acc b : List Nat} {ai : Nat}
    (hacc : Limbs64 5 acc) (hacc_lt : evalSat acc < 2 ^ 256 + n256)
    (hai : ai < 2 ^ 64) (hb : Limbs64 4 b) :
    Limbs64 5 (ordCiosStep acc ai b) ∧
    evalSat (ordCiosStep acc ai b) < 2 ^ 256 + n256 ∧
    (evalSat acc < 2 * n256 → evalSat b < n256 → evalSat (ordCiosStep acc ai b) < 2 * n256) ∧
    ∃ m, m < 2 ^ 64 ∧
      2 ^ 64 * evalSat (ordCiosStep acc ai b) = evalSat acc + ai * evalSat b + m * n256 := by
  unfold ordCiosStep
  obtain ⟨u0, u1, u2, u3, u4, u5, hadd_def, hu0, hu1, hu2, hu3, hu4, hu5, hadd_eq⟩ :=
    ordAddMulLimb5_spec hacc hai hb
  rw [hadd_def]
  obtain ⟨hlimbs5, m, hm_lt, hstep_eq⟩ := ordMontStep6_spec hu0 hu1 hu2 hu3 hu4 hu5
  rw [hadd_eq] at hstep_eq
  have hwide : evalSat (ordMontStep6 [u0, u1, u2, u3, u4, u5]) < 2 ^ 256 + n256 := by
    have hb_lt256 : evalSat b < 2 ^ 256 := evalSat_lt_pow hb
    have hmul1 : ai * evalSat b ≤ (2 ^ 64 - 1) * (2 ^ 256 - 1) :=
      Nat.mul_le_mul (Nat.le_pred_of_lt hai) (Nat.le_pred_of_lt hb_lt256)
    have hmul2 : m * n256 ≤ (2 ^ 64 - 1) * n256 :=
      Nat.mul_le_mul_right n256 (Nat.le_pred_of_lt hm_lt)
    have htot : 2 ^ 64 * evalSat (ordMontStep6 [u0, u1, u2, u3, u4, u5]) <
        2 ^ 64 * (2 ^ 256 + n256) := by
      rw [hstep_eq]
      have hcap : (2 ^ 256 + n256) + (2 ^ 64 - 1) * (2 ^ 256 - 1) + (2 ^ 64 - 1) * n256 ≤
          2 ^ 64 * (2 ^ 256 + n256) := by decide
      exact Nat.lt_of_lt_of_le
        (Nat.add_lt_add_of_lt_of_le (Nat.add_lt_add_of_lt_of_le hacc_lt hmul1) hmul2) hcap
    exact Nat.lt_of_mul_lt_mul_left htot
  have htight : evalSat acc < 2 * n256 → evalSat b < n256 →
      evalSat (ordMontStep6 [u0, u1, u2, u3, u4, u5]) < 2 * n256 := by
    intro ha2n hbn
    have hmul1 : ai * evalSat b ≤ (2 ^ 64 - 1) * n256 :=
      Nat.mul_le_mul (Nat.le_pred_of_lt hai) (Nat.le_of_lt hbn)
    have hmul2 : m * n256 ≤ (2 ^ 64 - 1) * n256 :=
      Nat.mul_le_mul_right n256 (Nat.le_pred_of_lt hm_lt)
    have htot : 2 ^ 64 * evalSat (ordMontStep6 [u0, u1, u2, u3, u4, u5]) <
        2 ^ 64 * (2 * n256) := by
      rw [hstep_eq]
      have hcap : 2 * n256 + (2 ^ 64 - 1) * n256 + (2 ^ 64 - 1) * n256 = 2 ^ 64 * (2 * n256) := by
        decide
      rw [← hcap]
      exact Nat.add_lt_add_of_lt_of_le (Nat.add_lt_add_of_lt_of_le ha2n hmul1) hmul2
    exact Nat.lt_of_mul_lt_mul_left htot
  exact ⟨hlimbs5, hwide, htight, m, hm_lt, hstep_eq⟩

/-- Headline CIOS Montgomery multiplication theorem mod `n256`:
for all 4-limb `a < 2^256` and `b < n256`, `ordCiosMul a b` produces canonical `< n256`
satisfying `R * out ≡ a * b (mod n256)` and `out = ordMontMul a b`. -/
public theorem ordCiosMul_spec {a b : List Nat} (ha : Limbs64 4 a) (hb : Limbs64 4 b)
    (hb_lt : evalSat b < n256) :
    Limbs64 4 (ordCiosMul a b) ∧
    (n256R * evalSat (ordCiosMul a b)) % n256 = (evalSat a * evalSat b) % n256 ∧
    evalSat (ordCiosMul a b) = ordMontMul (evalSat a) (evalSat b) ∧
    evalSat (ordCiosMul a b) < n256 := by
  obtain ⟨a0, a1, a2, a3, rfl, ha0, ha1, ha2, ha3⟩ := limbs64_4_unpack ha
  have hdef : ordCiosMul [a0, a1, a2, a3] b =
      ordCondSub5 (ordCiosStep (ordCiosStep (ordCiosStep
        (ordCiosStep [0, 0, 0, 0, 0] a0 b) a1 b) a2 b) a3 b) := rfl
  rw [hdef]
  have ht0_l : Limbs64 5 [0, 0, 0, 0, 0] := by c0_limb
  have ht0_eq : evalSat [0, 0, 0, 0, 0] = 0 := by decide
  have ht0_2n : evalSat [0, 0, 0, 0, 0] < 2 * n256 := by
    rw [ht0_eq]; exact Nat.mul_pos (by decide) n256_pos
  have h2n_lt : 2 * n256 < 2 ^ 256 + n256 := by decide
  have ⟨ht1_l, _, ht1_t, m0, _, ht1_eq⟩ :=
    ordCiosStep_wide_spec ht0_l (Nat.lt_trans ht0_2n h2n_lt) ha0 hb
  have ht1_2n := ht1_t ht0_2n hb_lt
  generalize ordCiosStep [0, 0, 0, 0, 0] a0 b = t1 at ht1_l ht1_2n ht1_eq ⊢
  have ⟨ht2_l, _, ht2_t, m1, _, ht2_eq⟩ :=
    ordCiosStep_wide_spec ht1_l (Nat.lt_trans ht1_2n h2n_lt) ha1 hb
  have ht2_2n := ht2_t ht1_2n hb_lt
  generalize ordCiosStep t1 a1 b = t2 at ht2_l ht2_2n ht2_eq ⊢
  have ⟨ht3_l, _, ht3_t, m2, _, ht3_eq⟩ :=
    ordCiosStep_wide_spec ht2_l (Nat.lt_trans ht2_2n h2n_lt) ha2 hb
  have ht3_2n := ht3_t ht2_2n hb_lt
  generalize ordCiosStep t2 a2 b = t3 at ht3_l ht3_2n ht3_eq ⊢
  have ⟨ht4_l, _, ht4_t, m3, _, ht4_eq⟩ :=
    ordCiosStep_wide_spec ht3_l (Nat.lt_trans ht3_2n h2n_lt) ha3 hb
  have ht4_2n := ht4_t ht3_2n hb_lt
  generalize ordCiosStep t3 a3 b = t4 at ht4_l ht4_2n ht4_eq ⊢
  have ⟨hout_l, hout_mod, hout_lt⟩ := ordCondSub5_spec ht4_l ht4_2n
  generalize ordCondSub5 t4 = out at hout_l hout_mod hout_lt ⊢
  have h4steps :
      2 ^ 256 * evalSat t4 =
        evalSat [a0, a1, a2, a3] * evalSat b +
        n256 * (m0 + 2 ^ 64 * (m1 + 2 ^ 64 * (m2 + 2 ^ 64 * m3))) := by
    rw [ht0_eq, Nat.zero_add] at ht1_eq
    have hevA : evalSat [a0, a1, a2, a3] = a0 + 2 ^ 64 * (a1 + 2 ^ 64 * (a2 + 2 ^ 64 * a3)) := by
      simp [evalSat]
    have hp : (2 ^ 256 : Nat) * evalSat t4 =
        2 ^ 64 * (2 ^ 64 * (2 ^ 64 * (2 ^ 64 * evalSat t4))) := by
      rw [show (2 ^ 256 : Nat) = 2 ^ 64 * (2 ^ 64 * (2 ^ 64 * 2 ^ 64)) by decide]
      simp only [Nat.mul_assoc]
    rw [hevA, hp]
    exact cios_4steps_combine (2 ^ 64) (evalSat b) a0 a1 a2 a3 (evalSat t1) (evalSat t2)
      (evalSat t3) (evalSat t4) n256 m0 m1 m2 m3 ht1_eq ht2_eq ht3_eq ht4_eq
  have hmont_mod : (n256R * evalSat out) % n256 =
      (evalSat [a0, a1, a2, a3] * evalSat b) % n256 := by
    change (2 ^ 256 * evalSat out) % n256 = _
    rw [hout_mod, mul_mod_idemp_r, h4steps, Nat.add_mul_mod_self_left]
  have hval : evalSat out = ordMontMul (evalSat [a0, a1, a2, a3]) (evalSat b) := by
    unfold ordMontMul
    have hmul := congrArg (fun x => (x * n256RInv) % n256) hmont_mod
    rw [Nat.mod_mul_mod, Nat.mod_mul_mod] at hmul
    have hlhs : (n256R * evalSat out * n256RInv) % n256 = evalSat out := by
      rw [show n256R * evalSat out * n256RInv = evalSat out * (n256R * n256RInv) by ac_rfl,
        ← Nat.mul_mod_mod, n256R_mul_RInv_mod, Nat.mul_one, Nat.mod_eq_of_lt hout_lt]
    rw [hlhs] at hmul
    exact hmul
  exact ⟨hout_l, hmont_mod, hval, hout_lt⟩

/-! ## 3. 27-Step Brian Smith Fermat Addition Chain (`n256 - 2`) & Montgomery Isomorphism -/

public theorem ordFromMont_lt (a : Nat) : ordFromMont a < n256 := Nat.mod_lt _ n256_pos
public theorem ordToMont_lt (a : Nat) : ordToMont a < n256 := Nat.mod_lt _ n256_pos
public theorem ordMontMul_lt (a b : Nat) : ordMontMul a b < n256 := Nat.mod_lt _ n256_pos

public theorem ordFromMont_toMont (a : Nat) : ordFromMont (ordToMont a) = a % n256 := by
  unfold ordFromMont ordToMont
  rw [Nat.mod_mul_mod, Nat.mul_assoc, ← Nat.mul_mod_mod, n256R_mul_RInv_mod, Nat.mul_one]

public theorem ordToMont_fromMont (a : Nat) : ordToMont (ordFromMont a) = a % n256 := by
  unfold ordToMont ordFromMont
  rw [Nat.mod_mul_mod, Nat.mul_assoc, Nat.mul_comm n256RInv n256R, ← Nat.mul_mod_mod,
    n256R_mul_RInv_mod, Nat.mul_one]

public theorem ordMontMul_R2 (a : Nat) : ordMontMul a n256R2 = ordToMont a := by
  unfold ordMontMul ordToMont
  calc (a * n256R2 * n256RInv) % n256
      = (a * ((n256R * n256R) % n256) * n256RInv) % n256 := by rw [n256R2_mod_eq]
    _ = ((a * ((n256R * n256R) % n256)) % n256 * n256RInv) % n256 := by rw [Nat.mod_mul_mod]
    _ = ((a * (n256R * n256R)) % n256 * n256RInv) % n256 := by rw [Nat.mul_mod_mod]
    _ = (a * (n256R * n256R) * n256RInv) % n256 := by rw [Nat.mod_mul_mod]
    _ = (a * n256R * (n256R * n256RInv)) % n256 := by rw [← Nat.mul_assoc a, Nat.mul_assoc]
    _ = (a * n256R * ((n256R * n256RInv) % n256)) % n256 := by rw [Nat.mul_mod_mod]
    _ = (a * n256R) % n256 := by rw [n256R_mul_RInv_mod, Nat.mul_one]

public theorem ordMontMul_one (a : Nat) : ordMontMul a 1 = ordFromMont a := by
  unfold ordMontMul ordFromMont; simp

public theorem ordFromMont_montMul (a b : Nat) :
    ordFromMont (ordMontMul a b) = ordMul (ordFromMont a) (ordFromMont b) := by
  unfold ordFromMont ordMontMul ordMul
  rw [Nat.mod_mul_mod,
    show a * b * n256RInv * n256RInv = (a * n256RInv) * (b * n256RInv) by ac_rfl,
    Nat.mul_mod]

public theorem ordFromMont_montSqr (a : Nat) :
    ordFromMont (ordMontSqr a) = ordSqr (ordFromMont a) :=
  ordFromMont_montMul a a

public theorem ordFromMont_montSqrN (a : Nat) :
    ∀ k, ordFromMont (ordMontSqrN a k) = ordSqrN (ordFromMont a) k
  | 0 => by
    simp only [ordMontSqrN, ordSqrN, ordFromMont, Nat.mod_mul_mod, Nat.mod_mod]
  | k + 1 => by
    simp only [ordMontSqrN, ordSqrN]
    rw [ordFromMont_montSqrN _ k, ordFromMont_montSqr]

private def kOrdInvTblExps : Array Nat :=
  #[0x1, 0x2, 0x3, 0x5, 0x7, 0xa, 0xf, 0x15, 0x2a, 0x2f, 0x3f, 0xff, 0xffff, 0xffffffff]

private theorem ordMul_pow (a e1 e2 : Nat) :
    ordMul (a ^ e1 % n256) (a ^ e2 % n256) = a ^ (e1 + e2) % n256 := by
  unfold ordMul; rw [Nat.mod_mul_mod, Nat.mul_mod_mod, ← Nat.pow_add]

private theorem ordSqr_pow (a e : Nat) :
    ordSqr (a ^ e % n256) = a ^ (2 * e) % n256 := by
  simpa [ordSqr, ordMul, Nat.two_mul] using ordMul_pow a e e

private theorem ordSqrN_pow (a : Nat) :
    ∀ k e, ordSqrN (a ^ e % n256) k = a ^ (2 ^ k * e) % n256
  | 0, e => by simp [ordSqrN]
  | k + 1, e => by
    simp only [ordSqrN]
    rw [ordSqr_pow, ordSqrN_pow a k (2 * e)]
    congr 2; rw [Nat.pow_succ, Nat.mul_assoc]

private theorem foldl_ordInv_pow (a : Nat) (tbl : Array Nat)
    (htbl : ∀ i < 14, tbl.getD i 0 = a ^ (kOrdInvTblExps.getD i 0) % n256) :
    ∀ (steps : List (Nat × Nat)), (∀ p ∈ steps, p.2 < 14) → ∀ e,
      steps.foldl (fun acc (sh, idx) => ordMul (ordSqrN acc sh) (tbl.getD idx 0))
        (a ^ e % n256) =
      a ^ (steps.foldl (fun acc (sh, idx) => 2 ^ sh * acc + kOrdInvTblExps.getD idx 0) e) % n256
  | [], _, _ => rfl
  | (sh, idx) :: rest, hs, e => by
    have hidx : idx < 14 := hs (sh, idx) (List.mem_cons_self)
    simp only [List.foldl_cons]
    rw [htbl idx hidx, ordSqrN_pow, ordMul_pow]
    exact foldl_ordInv_pow a tbl htbl rest (fun p hp => hs p (List.mem_cons_of_mem _ hp)) _

private theorem ordSqrN_mul_pow (a : Nat) {e1 k e2 e3 : Nat} (he : 2 ^ k * e1 + e2 = e3) :
    ordMul (ordSqrN (a ^ e1 % n256) k) (a ^ e2 % n256) = a ^ e3 % n256 := by
  rw [ordSqrN_pow, ordMul_pow, he]

/-- Exactness of the 27-step Brian Smith Fermat addition chain (`ordInvChain a = a^(n256-2) mod n`).
-/
public theorem ordInvChain_eq_ordInv (a : Nat) : ordInvChain a = ordInv a := by
  unfold ordInvChain ordChainEval ordInv
  extract_lets t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 tbl acc0
  have h0 : a % n256 = a ^ 0x1 % n256 := by simp
  have h1 : t1 = a ^ 0x2 % n256 := by dsimp only [t1]; rw [h0]; exact ordSqr_pow a 0x1
  have h2 : t2 = a ^ 0x3 % n256 := by dsimp only [t2]; rw [h0, h1]; exact ordMul_pow a 0x1 0x2
  have h3 : t3 = a ^ 0x5 % n256 := by dsimp only [t3]; rw [h2, h1]; exact ordMul_pow a 0x3 0x2
  have h4 : t4 = a ^ 0x7 % n256 := by dsimp only [t4]; rw [h3, h1]; exact ordMul_pow a 0x5 0x2
  have h5 : t5 = a ^ 0xa % n256 := by dsimp only [t5]; rw [h3]; exact ordSqr_pow a 0x5
  have h6 : t6 = a ^ 0xf % n256 := by dsimp only [t6]; rw [h5, h3]; exact ordMul_pow a 0xa 0x5
  have h7 : t7 = a ^ 0x15 % n256 := by
    dsimp only [t7]; rw [h5, h0, ordSqr_pow, ordMul_pow]
  have h8 : t8 = a ^ 0x2a % n256 := by dsimp only [t8]; rw [h7]; exact ordSqr_pow a 0x15
  have h9 : t9 = a ^ 0x2f % n256 := by dsimp only [t9]; rw [h8, h3]; exact ordMul_pow a 0x2a 0x5
  have h10 : t10 = a ^ 0x3f % n256 := by dsimp only [t10]; rw [h8, h7]; exact ordMul_pow a 0x2a 0x15
  have h11 : t11 = a ^ 0xff % n256 := by
    dsimp only [t11]; rw [h10, h2]
    exact ordSqrN_mul_pow a (e1 := 0x3f) (k := 2) (e2 := 0x3) (e3 := 0xff) (by decide)
  have h12 : t12 = a ^ 0xffff % n256 := by
    dsimp only [t12]; rw [h11]
    exact ordSqrN_mul_pow a (e1 := 0xff) (k := 8) (e2 := 0xff) (e3 := 0xffff) (by decide)
  have h13 : t13 = a ^ 0xffffffff % n256 := by
    dsimp only [t13]; rw [h12]
    exact ordSqrN_mul_pow a (e1 := 0xffff) (k := 16) (e2 := 0xffff) (e3 := 0xffffffff) (by decide)
  have hacc0 : acc0 = a ^ 0xffffffff00000000ffffffff % n256 := by
    dsimp only [acc0]; rw [h13]
    exact ordSqrN_mul_pow a (e1 := 0xffffffff) (k := 64) (e2 := 0xffffffff)
      (e3 := 0xffffffff00000000ffffffff) (by decide)
  clear_value t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 acc0
  have htbl : ∀ i < 14, tbl.getD i 0 = a ^ (kOrdInvTblExps.getD i 0) % n256 := by
    intro i hi
    match i with
    | 0 => exact h0 | 1 => exact h1 | 2 => exact h2 | 3 => exact h3
    | 4 => exact h4 | 5 => exact h5 | 6 => exact h6 | 7 => exact h7
    | 8 => exact h8 | 9 => exact h9 | 10 => exact h10 | 11 => exact h11
    | 12 => rw [show kOrdInvTblExps.getD 12 0 = 0xffff from rfl]; exact h12
    | 13 => rw [show kOrdInvTblExps.getD 13 0 = 0xffffffff from rfl]; exact h13
  have hsteps : ∀ p ∈ kOrdInvChain, p.2 < 14 := by decide
  rw [hacc0, foldl_ordInv_pow a tbl htbl kOrdInvChain hsteps 0xffffffff00000000ffffffff]
  have hexp : kOrdInvChain.foldl
      (fun acc (sh, idx) => 2 ^ sh * acc + kOrdInvTblExps.getD idx 0)
      0xffffffff00000000ffffffff = n256 - 2 := by decide
  rw [hexp]

/-- Brian Smith chain multiplicative inverse property: `ordInvChain a * a ≡ 1 (mod n256)`. -/
public theorem ordInvChain_mul_self {a : Nat} (h1 : 1 ≤ a) (hlt : a < n256) :
    ordMul (ordInvChain a) a = 1 := by
  rw [ordInvChain_eq_ordInv]; exact ordInv_mul_self h1 hlt

private theorem ordSqrN_zero : ∀ k, ordSqrN 0 k = 0
  | 0 => Nat.zero_mod _
  | k + 1 => by simp only [ordSqrN, ordSqr, Nat.zero_mul, Nat.zero_mod]; exact ordSqrN_zero k

public theorem ordInvChain_zero : ordInvChain 0 = 0 := by
  unfold ordInvChain ordChainEval
  extract_lets t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 tbl acc0
  have h0 : 0 % n256 = 0 := Nat.zero_mod _
  have h1 : t1 = 0 := by dsimp only [t1]; rw [h0]; decide
  have h2 : t2 = 0 := by dsimp only [t2]; rw [h0, h1]; decide
  have h3 : t3 = 0 := by dsimp only [t3]; rw [h2, h1]; decide
  have h4 : t4 = 0 := by dsimp only [t4]; rw [h3, h1]; decide
  have h5 : t5 = 0 := by dsimp only [t5]; rw [h3]; decide
  have h6 : t6 = 0 := by dsimp only [t6]; rw [h5, h3]; decide
  have h7 : t7 = 0 := by dsimp only [t7]; rw [h5, h0]; decide
  have h8 : t8 = 0 := by dsimp only [t8]; rw [h7]; decide
  have h9 : t9 = 0 := by dsimp only [t9]; rw [h8, h3]; decide
  have h10 : t10 = 0 := by dsimp only [t10]; rw [h8, h7]; decide
  have h11 : t11 = 0 := by dsimp only [t11]; rw [h10, h2, ordSqrN_zero]; decide
  have h12 : t12 = 0 := by dsimp only [t12]; rw [h11, ordSqrN_zero]; decide
  have h13 : t13 = 0 := by dsimp only [t13]; rw [h12, ordSqrN_zero]; decide
  have ha0 : acc0 = 0 := by dsimp only [acc0]; rw [h13, ordSqrN_zero]; decide
  clear_value t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 acc0
  have hfold : ∀ (steps : List (Nat × Nat)),
      steps.foldl (fun acc (sh, idx) => ordMul (ordSqrN acc sh) (tbl.getD idx 0)) 0 = 0 := by
    intro steps; induction steps with
    | nil => rfl
    | cons p rest ih =>
      simp only [List.foldl_cons, ordSqrN_zero, ordMul, Nat.zero_mul, Nat.zero_mod]; exact ih
  rw [ha0]; exact hfold kOrdInvChain

public theorem ordInv_zero : ordInv 0 = 0 :=
  (ordInvChain_eq_ordInv 0).symm.trans ordInvChain_zero

private theorem ordChainEval_hom (f : Nat → Nat)
    (m1 m2 : Nat → Nat → Nat) (s1 s2 : Nat → Nat) (sn1 sn2 : Nat → Nat → Nat)
    (hm : ∀ x y, f (m1 x y) = m2 (f x) (f y))
    (hs : ∀ x, f (s1 x) = s2 (f x))
    (hsn : ∀ x k, f (sn1 x k) = sn2 (f x) k) (t0 : Nat) :
    f (ordChainEval m1 s1 sn1 t0) = ordChainEval m2 s2 sn2 (f t0) := by
  have hfold : ∀ (steps : List (Nat × Nat)) (tbl1 tbl2 : Array Nat),
      (∀ i < 14, f (tbl1.getD i 0) = tbl2.getD i 0) →
      (∀ p ∈ steps, p.2 < 14) → ∀ acc,
      f (steps.foldl (fun acc (sh, idx) => m1 (sn1 acc sh) (tbl1.getD idx 0)) acc) =
      steps.foldl (fun acc (sh, idx) => m2 (sn2 acc sh) (tbl2.getD idx 0)) (f acc) := by
    intro steps tbl1 tbl2 htb hst
    induction steps with
    | nil => intro _; rfl
    | cons p rest ih =>
      intro acc
      simp only [List.foldl_cons]
      rw [ih (fun q hq => hst q (List.mem_cons_of_mem _ hq)), hm, hsn,
        htb p.2 (hst p List.mem_cons_self)]
  unfold ordChainEval
  have h1 : ∀ a b, m1 a b = m1 a b := fun _ _ => rfl
  -- Pull `f` past the 13 `let` bindings cleanly using `hfold`
  let a1 := s1 t0; let a2 := m1 t0 a1; let a3 := m1 a2 a1; let a4 := m1 a3 a1
  let a5 := s1 a3; let a6 := m1 a5 a3; let a7 := m1 (s1 a5) t0; let a8 := s1 a7
  let a9 := m1 a8 a3; let a10 := m1 a8 a7; let a11 := m1 (sn1 a10 2) a2
  let a12 := m1 (sn1 a11 8) a11; let a13 := m1 (sn1 a12 16) a12
  let b1 := s2 (f t0); let b2 := m2 (f t0) b1; let b3 := m2 b2 b1; let b4 := m2 b3 b1
  let b5 := s2 b3; let b6 := m2 b5 b3; let b7 := m2 (s2 b5) (f t0); let b8 := s2 b7
  let b9 := m2 b8 b3; let b10 := m2 b8 b7; let b11 := m2 (sn2 b10 2) b2
  let b12 := m2 (sn2 b11 8) b11; let b13 := m2 (sn2 b12 16) b12
  have e1 : f a1 = b1 := hs t0
  have e2 : f a2 = b2 := by dsimp only [a2, b2]; rw [hm, e1]
  have e3 : f a3 = b3 := by dsimp only [a3, b3]; rw [hm, e2, e1]
  have e4 : f a4 = b4 := by dsimp only [a4, b4]; rw [hm, e3, e1]
  have e5 : f a5 = b5 := by dsimp only [a5, b5]; rw [hs, e3]
  have e6 : f a6 = b6 := by dsimp only [a6, b6]; rw [hm, e5, e3]
  have e7 : f a7 = b7 := by dsimp only [a7, b7]; rw [hm, hs, e5]
  have e8 : f a8 = b8 := by dsimp only [a8, b8]; rw [hs, e7]
  have e9 : f a9 = b9 := by dsimp only [a9, b9]; rw [hm, e8, e3]
  have e10 : f a10 = b10 := by dsimp only [a10, b10]; rw [hm, e8, e7]
  have e11 : f a11 = b11 := by dsimp only [a11, b11]; rw [hm, hsn, e10, e2]
  have e12 : f a12 = b12 := by dsimp only [a12, b12]; rw [hm, hsn, e11]
  have e13 : f a13 = b13 := by dsimp only [a13, b13]; rw [hm, hsn, e12]
  have eacc : f (m1 (sn1 a13 64) a13) = m2 (sn2 b13 64) b13 := by rw [hm, hsn, e13]
  have htb : ∀ i < 14,
      f ((#[t0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13]).getD i 0) =
      (#[f t0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13]).getD i 0 := by
    intro i hi
    match i with
    | 0 => rfl | 1 => exact e1 | 2 => exact e2 | 3 => exact e3 | 4 => exact e4
    | 5 => exact e5 | 6 => exact e6 | 7 => exact e7 | 8 => exact e8 | 9 => exact e9
    | 10 => exact e10 | 11 => exact e11 | 12 => exact e12 | 13 => exact e13
  exact (hfold kOrdInvChain _ _ htb (by decide) _).trans (by rw [eacc])

/-- Montgomery-domain isomorphism for the 27-step Brian Smith addition chain. -/
public theorem ordFromMont_ordMontInvChain_eq_ordInvChain (a : Nat) :
    ordFromMont (ordMontInvChain a) = ordInvChain (ordFromMont a) := by
  unfold ordMontInvChain ordInvChain
  rw [ordChainEval_hom ordFromMont ordMontMul ordMul ordMontSqr ordSqr ordMontSqrN ordSqrN
    ordFromMont_montMul ordFromMont_montSqr ordFromMont_montSqrN (a % n256)]
  congr 1
  simp only [ordFromMont, Nat.mod_mul_mod, Nat.mod_mod]

private theorem ordInv_mul_dist (a b : Nat) :
    ordInv (a * b) = ordMul (ordInv a) (ordInv b) := by
  unfold ordInv ordMul
  rw [Nat.mul_pow, Nat.mul_mod]

private theorem ordInv_lt (x : Nat) : ordInv x < n256 := Nat.mod_lt _ n256_pos

private theorem ordInv_mod_eq (x : Nat) : ordInv (x % n256) = ordInv x :=
  (Nat.pow_mod x (n256 - 2) n256).symm

private theorem ordInv_eq_of_mul_one {x y : Nat} (hx1 : 1 ≤ x) (hxn : x < n256)
    (hxy : (y * x) % n256 = 1) : ordInv x = y % n256 := by
  have hinv := ordInv_mul_self hx1 hxn
  unfold ordMul at hinv
  have hmul := congrArg (fun t => (t * y) % n256) hinv
  rw [Nat.mod_mul_mod, Nat.one_mul, Nat.mul_assoc, Nat.mul_comm x y,
    ← Nat.mul_mod_mod, hxy, Nat.mul_one, Nat.mod_eq_of_lt (ordInv_lt x)] at hmul
  exact hmul

/-- Key BoringSSL identity (`ecdsa.cc.inc:165-166`):
`ordFromMont (ordMontInvChain a) = ordToMont (ordInv a)` for ALL `a : Nat`. -/
public theorem ordFromMont_ordMontInvChain (a : Nat) :
    ordFromMont (ordMontInvChain a) = ordToMont (ordInv a) := by
  rw [ordFromMont_ordMontInvChain_eq_ordInvChain, ordInvChain_eq_ordInv]
  have hRinvPow : ordInv n256RInv = n256R % n256 :=
    ordInv_eq_of_mul_one (by decide) n256RInv_lt_n256 n256R_mul_RInv_mod
  unfold ordFromMont ordToMont
  rw [ordInv_mod_eq, ordInv_mul_dist, hRinvPow]
  unfold ordMul
  rw [Nat.mul_mod_mod]

/-- Direct cancellation: `ordMontMul x (ordFromMont (ordMontInvChain s)) = ordMul x (ordInv s)`. -/
public theorem ordMontMul_inv_cancel (x s : Nat) :
    ordMontMul x (ordFromMont (ordMontInvChain s)) = ordMul x (ordInv s) := by
  rw [ordFromMont_ordMontInvChain]
  unfold ordMontMul ordToMont ordMul
  have hrearr : ∀ u, x * (u * n256R) * n256RInv = x * u * (n256R * n256RInv) := fun u => by
    rw [← Nat.mul_assoc x u n256R, Nat.mul_assoc (x * u) n256R n256RInv]
  calc (x * ((ordInv s * n256R) % n256) * n256RInv) % n256
      = ((x * ((ordInv s * n256R) % n256)) % n256 * n256RInv) % n256 := by rw [Nat.mod_mul_mod]
    _ = ((x * (ordInv s * n256R)) % n256 * n256RInv) % n256 := by rw [Nat.mul_mod_mod]
    _ = (x * (ordInv s * n256R) * n256RInv) % n256 := by rw [Nat.mod_mul_mod]
    _ = (x * ordInv s * (n256R * n256RInv)) % n256 := by rw [hrearr]
    _ = (x * ordInv s * ((n256R * n256RInv) % n256)) % n256 := by rw [Nat.mul_mod_mod]
    _ = (x * ordInv s) % n256 := by rw [n256R_mul_RInv_mod, Nat.mul_one]


#assert_std3 p256_prime
#assert_std3 n256_prime
#assert_std3 fpInv_mul_self
#assert_std3 ordInv_mul_self
#assert_std3 ordCondSub5_spec
#assert_std3 ordReduceOnceLimbs_spec
#assert_std3 ordAddLimbs_spec
#assert_std3 ordAddMulLimb5_spec
#assert_std3 ordMontStep6_spec
#assert_std3 ordCiosStep_wide_spec
#assert_std3 ordCiosMul_spec
#assert_std3 ordInvChain_eq_ordInv
#assert_std3 ordInvChain_mul_self
#assert_std3 ordInvChain_zero
#assert_std3 ordFromMont_ordMontInvChain
#assert_std3 ordMontMul_inv_cancel

end LeanQbe.T.Examples.BoringSsl.Ref
