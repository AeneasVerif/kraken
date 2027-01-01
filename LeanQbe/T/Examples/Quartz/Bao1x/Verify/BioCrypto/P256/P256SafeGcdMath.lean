/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.P256FieldMath
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.SafeGcdConvergence

/-!
# NIST P-256 600-Step SafeGCD (`divstep2`), `sg_update_de` & Direct `ZZ⁻¹` (`P256SafeGcdMath`)

Zero-hypothesis (`<= std3`, zero `sorry`, zero Kraken TCB types) formal proofs for Layer 3
(`P256_BIO_INVARIANTS.md` §3) and §2.5 of the Baochip-1x BIO NIST P-256 firmware:
1. Kernel-checked Pocklington primality certificates for both `p256` and `n256`
   (`p256_isPrime`, `n256_isPrime`, reusing `Boot0.IsPrime` and `Boot0.fermat_little`).
2. Unconditional 600-step SafeGCD `divstep2` convergence (`divstep2_600_converges_of_coprime`,
   `divstep2_600_converges_p256`, `divstep2_600_converges_n256`) for every odd modulus `M < 2^256`
   using the symmetric 15-facet convex polygon norm (`(27/20)^600 / 2^256 > 13.6`).
3. Exact two-fold `sg_update_de` range & congruence bounds (`sgUpdateDe2Fold_spec`,
   `sgUpdateDeP_spec`, `sgUpdateDeN_spec`): proves `Q0 ∈ [-2^30, 2^30 - 1]`,
   `Q1 ∈ {-1, 0, +1}`, `Q2 = 0` identically, `out ∈ [0, 2^256)`, and `out ≡ u*d + v*e (mod M)`.
4. `sg_limb0` exact congruence mod `2^32` (`sgLimb0_mod_pow32`) and batch Bézout invariant
   (`safegcd_batch_invariant_step`).
5. Exact firmware SafeGCD constants (`constE0SgPZz = 2⁻³⁴⁴ mod p256`,
   `constE0SgN = 2⁻³⁴⁴ mod n256`, `constE0NR2 = 2⁻⁶⁰⁰ * R² mod n256`), direct `ZZ⁻¹` inversion
   plus single-`fe_mul` affine `x` (`safegcd_600_direct_zz_inv`), and exact algebraic equivalence
   for all three ECDSA scalar-`s` pipelines (`4-core`, `3-core`, `1-core`).
-/

set_option autoImplicit false
set_option exponentiation.threshold 600
set_option maxRecDepth 4096

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256

open LeanQbe.T.Examples.FiatCrypto.P256Ecc
open LeanQbe.T.LimbGrind
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Concurrency
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto

/-! ## 1. Pocklington Primality Certificates for `p256` and `n256` -/

private noncomputable def powModFuel (a : Nat) : Nat → Nat → Nat → Nat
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

private noncomputable def powMod (a e m : Nat) : Nat := powModFuel a 65 e m

private theorem powModFuel_eq (a m : Nat) :
    ∀ fuel e, e < 16 ^ fuel → powModFuel a fuel e m = a ^ e % m
  | 0, e, h => by
    have he : e = 0 := by omega
    subst he
    simp [powModFuel]
  | fuel + 1, e, h => by
    unfold powModFuel
    by_cases he0 : e = 0
    · subst he0
      simp
    · simp only [he0, ↓reduceIte]
      have hdiv : e / 16 < 16 ^ fuel := by
        rw [Nat.pow_succ] at h
        omega
      rw [powModFuel_eq a m fuel (e / 16) hdiv]
      have hsq : ∀ k, (a ^ k % m * (a ^ k % m)) % m = a ^ (2 * k) % m := fun k => by
        rw [← Nat.mul_mod, ← Nat.pow_add, ← Nat.two_mul]
      simp only [hsq]
      rw [← Nat.mul_mod, ← Nat.pow_add]
      congr 2
      omega

private theorem powMod_eq {a e m : Nat} (he : e < 16 ^ 65) : powMod a e m = a ^ e % m :=
  powModFuel_eq a m 65 e he

private theorem isPrime_dvd_mul {p a b : Nat} (hp : IsPrime p) (hd : p ∣ a * b) :
    p ∣ a ∨ p ∣ b := by
  rcases hp.2 (Nat.gcd p a) (Nat.gcd_dvd_left p a) with h1 | h2
  · exact Or.inr ((Nat.coprime_iff_gcd_eq_one.mpr h1).dvd_of_dvd_mul_left hd)
  · exact Or.inl (h2 ▸ Nat.gcd_dvd_right p a)

private theorem isPrime_coprime_of_ne {p q : Nat} (hp : IsPrime p) (hq : IsPrime q) (hne : p ≠ q) :
    Nat.Coprime p q := by
  rw [Nat.coprime_iff_gcd_eq_one]
  rcases hp.2 (Nat.gcd p q) (Nat.gcd_dvd_left p q) with h1 | h2
  · exact h1
  · rcases hq.2 p (h2 ▸ Nat.gcd_dvd_right p q) with h1 | h3
    · have := hp.1
      omega
    · exact absurd h3 hne

private theorem exists_prime_dvd_le_sqrt {n : Nat} (hn : 2 ≤ n) (hnp : ¬ IsPrime n) :
    ∃ r, IsPrime r ∧ r ∣ n ∧ r * r ≤ n := by
  have hex : ∀ m, 2 ≤ m → ∃ p, IsPrime p ∧ p ∣ m := by
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih =>
      intro hm
      by_cases hpm : IsPrime m
      · exact ⟨m, hpm, Nat.dvd_refl m⟩
      · have hnt : ∃ d, d ∣ m ∧ d ≠ 1 ∧ d ≠ m :=
          Classical.byContradiction fun h => hpm ⟨hm, fun d hd =>
            Classical.byContradiction fun hne =>
              h ⟨d, hd, fun h1 => hne (Or.inl h1), fun h2 => hne (Or.inr h2)⟩⟩
        obtain ⟨d, hdm, hd1, hdm_ne⟩ := hnt
        have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hdm (by omega)
        have hd_le : d ≤ m := Nat.le_of_dvd (by omega) hdm
        obtain ⟨p, hpp, hpd⟩ := ih d (by omega) (by omega)
        exact ⟨p, hpp, Nat.dvd_trans hpd hdm⟩
  have hnt : ∃ d, d ∣ n ∧ d ≠ 1 ∧ d ≠ n :=
    Classical.byContradiction fun h => hnp ⟨hn, fun d hd =>
      Classical.byContradiction fun hne =>
        h ⟨d, hd, fun h1 => hne (Or.inl h1), fun h2 => hne (Or.inr h2)⟩⟩
  obtain ⟨d, ⟨k, hk⟩, hd1, hdn⟩ := hnt
  have hd_pos : 0 < d := by
    by_cases h0 : d = 0
    · subst h0
      simp at hk
      omega
    · omega
  have hk_ge2 : 2 ≤ k := by
    cases k with
    | zero =>
      simp at hk
      omega
    | succ k' =>
      cases k' with
      | zero =>
        simp at hk
        exact absurd hk.symm hdn
      | succ _ => omega
  by_cases hle : d ≤ k
  · obtain ⟨r, hrp, hrd⟩ := hex d (by omega)
    have hrle : r ≤ d := Nat.le_of_dvd hd_pos hrd
    exact ⟨r, hrp, Nat.dvd_trans hrd ⟨k, hk⟩,
      hk ▸ Nat.le_trans (Nat.mul_le_mul hrle hrle) (Nat.mul_le_mul_left d hle)⟩
  · obtain ⟨r, hrp, hrk⟩ := hex k hk_ge2
    have hrle : r ≤ k := Nat.le_of_dvd (by omega) hrk
    exact ⟨r, hrp, Nat.dvd_trans hrk ⟨d, by rw [hk, Nat.mul_comm]⟩,
      hk ▸ Nat.le_trans (Nat.mul_le_mul hrle hrle) (Nat.mul_le_mul_right k (by omega))⟩

private theorem prime_mul_cancel {r x y z : Nat} (hr : IsPrime r) (hx : ¬ r ∣ x)
    (h : (x * y) % r = (x * z) % r) : y % r = z % r := by
  have hpos : 0 < r := Nat.lt_of_lt_of_le (by decide) hr.1
  have hsub : ∀ a b, a < r → b < r → b ≤ a → (x * a) % r = (x * b) % r → a = b := by
    intro a b ha hb hba hEq
    have hmul : x * (a - b) % r = 0 := by
      have h1 : (x * b + x * (a - b)) % r = (x * b) % r := by
        rw [← Nat.mul_add, Nat.add_sub_of_le hba, hEq]
      have h2 := Nat.add_mod (x * b) (x * (a - b)) r
      rw [h1] at h2
      have h3 : x * b % r < r := Nat.mod_lt _ hpos
      have h4 : x * (a - b) % r < r := Nat.mod_lt _ hpos
      by_cases hlt : x * b % r + x * (a - b) % r < r
      · rw [Nat.mod_eq_of_lt hlt] at h2
        omega
      · have hsub := Nat.mod_eq_sub_mod (a := x * b % r + x * (a - b) % r) (b := r) (by omega)
        have hlt2 := Nat.mod_eq_of_lt (a := x * b % r + x * (a - b) % r - r) (b := r) (by omega)
        rw [hsub, hlt2] at h2
        omega
    rcases isPrime_dvd_mul hr (Nat.dvd_of_mod_eq_zero hmul) with h1 | h2
    · exact absurd h1 hx
    · have : a - b = 0 := by
        by_cases h0 : a - b = 0
        · exact h0
        · have := Nat.le_of_dvd (by omega) h2
          omega
      omega
  have hM : (x * (y % r)) % r = (x * (z % r)) % r := by
    rw [Nat.mul_mod x (y % r), Nat.mod_mod, ← Nat.mul_mod, h,
      Nat.mul_mod x (z % r), Nat.mod_mod, ← Nat.mul_mod]
  by_cases hle : z % r ≤ y % r
  · exact hsub _ _ (Nat.mod_lt y hpos) (Nat.mod_lt z hpos) hle hM
  · exact (hsub _ _ (Nat.mod_lt z hpos) (Nat.mod_lt y hpos) (by omega) hM.symm).symm

private theorem order_gcd_mod {r a : Nat} (hr : IsPrime r) :
    ∀ m n, a ^ m % r = 1 → a ^ n % r = 1 → a ^ Nat.gcd m n % r = 1 := by
  have hsub : ∀ x y, y ≤ x → a ^ x % r = 1 → a ^ y % r = 1 → a ^ (x - y) % r = 1 := by
    intro x y hle hx hy
    have hnd : ¬ r ∣ a ^ y := fun hd => by
      have := Nat.mod_eq_zero_of_dvd hd
      rw [hy] at this
      exact absurd this (by decide)
    have h1 : (a ^ y * a ^ (x - y)) % r = (a ^ y * 1) % r := by
      rw [← Nat.pow_add, Nat.add_sub_of_le hle, hx, Nat.mul_one, hy]
    have h2 := prime_mul_cancel hr hnd h1
    rwa [Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (by decide) hr.1 : 1 < r)] at h2
  suffices ∀ s m n, m + n = s → a ^ m % r = 1 → a ^ n % r = 1 → a ^ Nat.gcd m n % r = 1 from
    fun m n hm hn => this (m + n) m n rfl hm hn
  intro s
  induction s using Nat.strongRecOn with
  | ind s ih =>
    intro m n hsum hm hn
    cases n with
    | zero => simpa using hm
    | succ n' =>
      by_cases hle : n' + 1 ≤ m
      · have hG : Nat.gcd m (n' + 1) = Nat.gcd (m - (n' + 1)) (n' + 1) := by
          conv =>
            lhs
            rw [show m = (m - (n' + 1)) + (n' + 1) by omega, Nat.gcd_add_self_left]
        rw [hG]
        exact ih _ (by omega) _ _ rfl (hsub _ _ hle hm hn) hn
      · cases m with
        | zero => simpa using hn
        | succ m' =>
          rw [Nat.gcd_comm]
          have hG : Nat.gcd (n' + 1) (m' + 1) = Nat.gcd (n' + 1 - (m' + 1)) (m' + 1) := by
            conv =>
              lhs
              rw [show n' + 1 = (n' + 1 - (m' + 1)) + (m' + 1) by omega, Nat.gcd_add_self_left]
          rw [hG]
          exact ih _ (by omega) _ _ rfl (hsub _ _ (by omega) hn hm) hm

private theorem pocklington_dvd_pred {n r q e a v u w : Nat}
    (hn : 2 ≤ n) (hr : IsPrime r) (hrn : r ∣ n) (hq : IsPrime q) (he : 1 ≤ e)
    (hqe_dvd : (n - 1) % (q ^ e) = 0) (hbound : n - 1 < 16 ^ 65)
    (hpow1 : powMod a (n - 1) n = 1)
    (hv_eq : powMod a ((n - 1) / q) n = v)
    (hv1 : 1 ≤ v) (hbez : (v - 1) * u = w * n + 1) :
    q ^ e ∣ r - 1 := by
  have hr2 := hr.1
  have h1 : a ^ (n - 1) % r = 1 := by
    have h1n : a ^ (n - 1) % n = 1 := by
      rw [← powMod_eq hbound]
      exact hpow1
    rcases hrn with ⟨c, rfl⟩
    have hmod := Nat.mod_mul_right_mod (a ^ (r * c - 1)) r c
    rw [h1n, Nat.mod_eq_of_lt (by omega : 1 < r)] at hmod
    exact hmod.symm
  have hnd_a : ¬ r ∣ a := fun hda => by
    have hdpow : r ∣ a ^ (n - 1) := by
      cases hn1 : n - 1 with
      | zero => omega
      | succ k =>
        rw [Nat.pow_succ]
        exact Nat.dvd_mul_left_of_dvd hda _
    have := Nat.mod_eq_zero_of_dvd hdpow
    rw [h1] at this
    exact absurd this (by decide)
  have hflt : a ^ (r - 1) % r = 1 := fermat_little hr hnd_a
  have hgcd1 : a ^ Nat.gcd (n - 1) (r - 1) % r = 1 :=
    order_gcd_mod hr (n - 1) (r - 1) h1 hflt
  have hne1 : a ^ ((n - 1) / q) % r ≠ 1 := by
    have hv_mod : a ^ ((n - 1) / q) % r = v % r := by
      have hvn : a ^ ((n - 1) / q) % n = v := by
        rw [← powMod_eq (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hbound)]
        exact hv_eq
      rcases hrn with ⟨c, rfl⟩
      have hmod := Nat.mod_mul_right_mod (a ^ ((r * c - 1) / q)) r c
      rw [hvn] at hmod
      exact hmod.symm
    rw [hv_mod]
    intro hv1_r
    have hdvd_v1 : r ∣ v - 1 := by
      have : (v - 1) % r = 0 := by
        have hdm := Nat.div_add_mod v r
        rw [hv1_r] at hdm
        have : v - 1 = r * (v / r) := by omega
        rw [this, Nat.mul_mod_right]
      exact Nat.dvd_of_mod_eq_zero this
    have hdvd_lhs : r ∣ (v - 1) * u := Nat.dvd_mul_right_of_dvd hdvd_v1 u
    rw [hbez] at hdvd_lhs
    have hdvd_wn : r ∣ w * n := Nat.dvd_mul_left_of_dvd hrn w
    have hdvd_1 : r ∣ 1 := (Nat.dvd_add_right hdvd_wn).mp hdvd_lhs
    have := Nat.le_of_dvd (by decide) hdvd_1
    omega
  have hqe_dvd_n1 : q ^ e ∣ n - 1 := Nat.dvd_of_mod_eq_zero hqe_dvd
  have hdvd_g : q ^ e ∣ Nat.gcd (n - 1) (r - 1) :=
    Classical.byContradiction fun hnd => by
      have hg_dvd_n1 : Nat.gcd (n - 1) (r - 1) ∣ n - 1 := Nat.gcd_dvd_left _ _
      have hfactor : Nat.gcd (n - 1) (r - 1) ∣ (n - 1) / q := by
        rcases hqe_dvd_n1 with ⟨t, ht⟩
        have hg_dvd_div : ∀ d, d ∣ q ^ e * t → ¬ q ^ e ∣ d → d ∣ q ^ (e - 1) * t := by
          intro d hd hnd_d
          rcases hd with ⟨s, hs⟩
          have hq_dvd_s : q ∣ s := Classical.byContradiction fun hqs => by
            have hcop : Nat.Coprime (q ^ e) s := by
              have h1c : Nat.Coprime q s := by
                rw [Nat.coprime_iff_gcd_eq_one]
                rcases hq.2 (Nat.gcd q s) (Nat.gcd_dvd_left q s) with h1' | h2'
                · exact h1'
                · exact absurd (h2' ▸ Nat.gcd_dvd_right q s) hqs
              exact h1c.pow_left e
            have hd_qe : q ^ e ∣ d := by
              have : q ^ e ∣ d * s := ⟨t, by rw [← hs]⟩
              exact hcop.dvd_of_dvd_mul_right this
            exact hnd_d hd_qe
          rcases hq_dvd_s with ⟨s', rfl⟩
          have hqe_eq : q ^ e = q * q ^ (e - 1) := by
            cases e with
            | zero => omega
            | succ e' => simp [Nat.pow_succ, Nat.mul_comm]
          rw [hqe_eq, Nat.mul_assoc] at hs
          have h1' : q * (d * s') = q * (q ^ (e - 1) * t) := by
            calc q * (d * s') = d * (q * s') := by ac_rfl
              _ = q * (q ^ (e - 1) * t) := hs.symm
          have hq_pos : 0 < q := Nat.lt_of_lt_of_le (by decide) hq.1
          have h2' := Nat.eq_of_mul_eq_mul_left hq_pos h1'
          exact ⟨s', h2'.symm⟩
        have hd1 := hg_dvd_div _ (ht ▸ hg_dvd_n1) hnd
        have hdiv_eq : (n - 1) / q = q ^ (e - 1) * t := by
          have hqe_eq : q ^ e = q * q ^ (e - 1) := by
            cases e with
            | zero => omega
            | succ e' => simp [Nat.pow_succ, Nat.mul_comm]
          have hq_pos : 0 < q := Nat.lt_of_lt_of_le (by decide) hq.1
          rw [ht, hqe_eq, Nat.mul_assoc, Nat.mul_div_right _ hq_pos]
        rw [hdiv_eq]
        exact hd1
      rcases hfactor with ⟨k, hk⟩
      have hpow_1 : a ^ ((n - 1) / q) % r = 1 := by
        rw [hk, Nat.pow_mul, Nat.pow_mod, hgcd1, Nat.one_pow, Nat.mod_eq_of_lt (by omega)]
      exact hne1 hpow_1
  exact Nat.dvd_trans hdvd_g (Nat.gcd_dvd_right _ _)

private theorem pocklington1 {n q e a v u w : Nat}
    (hn : 2 ≤ n) (hb : n - 1 < 16 ^ 65) (hq : IsPrime q) (he : 1 ≤ e)
    (hdvd : (n - 1) % (q ^ e) = 0) (hsq : n < (q ^ e) * (q ^ e))
    (hpow : powMod a (n - 1) n = 1) (hv : powMod a ((n - 1) / q) n = v)
    (hv1 : 1 ≤ v) (hbez : (v - 1) * u = w * n + 1) : IsPrime n :=
  Classical.byContradiction fun hnp => by
    obtain ⟨r, hrp, hrn, hrr⟩ := exists_prime_dvd_le_sqrt hn hnp
    have hd := pocklington_dvd_pred hn hrp hrn hq he hdvd hb hpow hv hv1 hbez
    have hlt : q ^ e < r := by
      have hr2 := hrp.1
      have := Nat.le_of_dvd (by omega) hd
      omega
    exact Nat.not_lt.mpr hrr (Nat.lt_trans hsq (Nat.mul_lt_mul_of_lt_of_lt hlt hlt))

private theorem pocklington2 {n q1 q2 e1 e2 a1 v1 u1 w1 a2 v2 u2 w2 : Nat}
    (hn : 2 ≤ n) (hb : n - 1 < 16 ^ 65) (hq1 : IsPrime q1) (hq2 : IsPrime q2) (hne : q1 ≠ q2)
    (he1 : 1 ≤ e1) (he2 : 1 ≤ e2)
    (hdvd1 : (n - 1) % (q1 ^ e1) = 0) (hdvd2 : (n - 1) % (q2 ^ e2) = 0)
    (hsq : n < (q1 ^ e1 * q2 ^ e2) * (q1 ^ e1 * q2 ^ e2))
    (hpow1 : powMod a1 (n - 1) n = 1) (hv1 : powMod a1 ((n - 1) / q1) n = v1)
    (hv1_ge : 1 ≤ v1) (hbez1 : (v1 - 1) * u1 = w1 * n + 1)
    (hpow2 : powMod a2 (n - 1) n = 1) (hv2 : powMod a2 ((n - 1) / q2) n = v2)
    (hv2_ge : 1 ≤ v2) (hbez2 : (v2 - 1) * u2 = w2 * n + 1) : IsPrime n :=
  Classical.byContradiction fun hnp => by
    obtain ⟨r, hrp, hrn, hrr⟩ := exists_prime_dvd_le_sqrt hn hnp
    have hd1 := pocklington_dvd_pred hn hrp hrn hq1 he1 hdvd1 hb hpow1 hv1 hv1_ge hbez1
    have hd2 := pocklington_dvd_pred hn hrp hrn hq2 he2 hdvd2 hb hpow2 hv2 hv2_ge hbez2
    have hcop : Nat.Coprime (q1 ^ e1) (q2 ^ e2) :=
      ((isPrime_coprime_of_ne hq1 hq2 hne).pow_left e1).pow_right e2
    have hd12 : q1 ^ e1 * q2 ^ e2 ∣ r - 1 := hcop.mul_dvd_of_dvd_of_dvd hd1 hd2
    have hlt : q1 ^ e1 * q2 ^ e2 < r := by
      have hr2 := hrp.1
      have := Nat.le_of_dvd (by omega) hd12
      omega
    exact Nat.not_lt.mpr hrr (Nat.lt_trans hsq (Nat.mul_lt_mul_of_lt_of_lt hlt hlt))

private noncomputable def trialCheckFuel (n : Nat) : Nat → Nat → Bool
  | 0, d => decide (d * d > n)
  | fuel + 1, d =>
    if d * d > n then true
    else if n % d == 0 then false
    else trialCheckFuel n fuel (d + 1)

private theorem trialCheckFuel_sound {n : Nat} :
    ∀ fuel d, trialCheckFuel n fuel d = true → ∀ k, d ≤ k → k * k ≤ n → ¬ k ∣ n
  | 0, d, h, k, hdk, hkk, _ => by
    simp only [trialCheckFuel, decide_eq_true_eq] at h
    have := Nat.mul_le_mul hdk hdk
    omega
  | fuel + 1, d, h, k, hdk, hkk, hkn => by
    unfold trialCheckFuel at h
    by_cases hgt : d * d > n
    · have := Nat.mul_le_mul hdk hdk
      omega
    · simp only [hgt, ↓reduceIte] at h
      by_cases hmod : n % d = 0
      · simp [hmod] at h
      · simp only [beq_eq_false_iff_ne.mpr hmod] at h
        by_cases hkd : k = d
        · subst hkd
          exact hmod (Nat.mod_eq_zero_of_dvd hkn)
        · exact trialCheckFuel_sound fuel (d + 1) h k (by omega) hkk hkn

private theorem prime_of_trial {n : Nat} (hn : 2 ≤ n) (h : trialCheckFuel n 25 2 = true) :
    IsPrime n :=
  Classical.byContradiction fun hnp => by
    obtain ⟨r, hrp, hrn, hrr⟩ := exists_prime_dvd_le_sqrt hn hnp
    exact trialCheckFuel_sound 25 2 h r hrp.1 hrr hrn

private theorem prime_3 : IsPrime 3 := prime_of_trial (by decide) (by decide)
private theorem prime_5 : IsPrime 5 := prime_of_trial (by decide) (by decide)
private theorem prime_17 : IsPrime 17 := prime_of_trial (by decide) (by decide)
private theorem prime_43 : IsPrime 43 := prime_of_trial (by decide) (by decide)
private theorem prime_151 : IsPrime 151 := prime_of_trial (by decide) (by decide)
private theorem prime_181 : IsPrime 181 := prime_of_trial (by decide) (by decide)
private theorem prime_197 : IsPrime 197 := prime_of_trial (by decide) (by decide)
private theorem prime_313 : IsPrime 313 := prime_of_trial (by decide) (by decide)
private theorem prime_337 : IsPrime 337 := prime_of_trial (by decide) (by decide)

private theorem prime_919 : IsPrime 919 :=
  pocklington2 (by decide) (by decide) prime_3 prime_17 (by decide) (e1 := 3) (e2 := 1)
    (a1 := 5) (v1 := 52) (u1 := 901) (w1 := 50)
    (a2 := 2) (v2 := 416) (u2 := 888) (w2 := 401)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem prime_1087 : IsPrime 1087 :=
  pocklington1 (by decide) (by decide) prime_181 (e := 1) (a := 2) (v := 64) (u := 1018) (w := 59)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem prime_1511 : IsPrime 1511 :=
  pocklington1 (by decide) (by decide) prime_151 (e := 1) (a := 2)
    (v := 1024) (u := 418) (w := 283)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem prime_3023 : IsPrime 3023 :=
  pocklington1 (by decide) (by decide) prime_1511 (e := 1) (a := 2) (v := 4) (u := 1008) (w := 1)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem prime_3677 : IsPrime 3677 :=
  pocklington1 (by decide) (by decide) prime_919 (e := 1) (a := 2) (v := 16) (u := 1716) (w := 7)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem prime_4349 : IsPrime 4349 :=
  pocklington1 (by decide) (by decide) prime_1087 (e := 1) (a := 2) (v := 16) (u := 290) (w := 1)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem prime_78283 : IsPrime 78283 :=
  pocklington1 (by decide) (by decide) prime_4349 (e := 1) (a := 2)
    (v := 27295) (u := 45308) (w := 15797)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem prime_104471 : IsPrime 104471 :=
  pocklington1 (by decide) (by decide) prime_337 (e := 1) (a := 2)
    (v := 41739) (u := 27776) (w := 11097)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem prime_155317 : IsPrime 155317 :=
  pocklington1 (by decide) (by decide) prime_43 (e := 2) (a := 2)
    (v := 23632) (u := 148074) (w := 22529)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem prime_704251 : IsPrime 704251 :=
  pocklington2 (by decide) (by decide) prime_313 prime_5 (by decide) (e1 := 1) (e2 := 3)
    (a1 := 2) (v1 := 148689) (u1 := 512127) (w1 := 108125)
    (a2 := 2) (v2 := 574807) (u2 := 306580) (w2 := 250229)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem prime_3969899 : IsPrime 3969899 :=
  pocklington1 (by decide) (by decide) prime_104471 (e := 1) (a := 2)
    (v := 2100184) (u := 2243650) (w := 1186951)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem prime_191039911 : IsPrime 191039911 :=
  pocklington1 (by decide) (by decide) prime_155317 (e := 1) (a := 2)
    (v := 76243073) (u := 69522358) (w := 27746025)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem prime_66417393611 : IsPrime 66417393611 :=
  pocklington2 (by decide) (by decide) prime_3677 prime_197 (by decide) (e1 := 1) (e2 := 1)
    (a1 := 2) (v1 := 66219752670) (u1 := 49445954925) (w1 := 49298816584)
    (a2 := 2) (v2 := 34676449721) (u2 := 51215684949) (w2 := 26739653989)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem prime_1002328039319 : IsPrime 1002328039319 :=
  pocklington1 (by decide) (by decide) prime_3969899 (e := 1) (a := 2)
    (v := 221842812587) (u := 718861591819) (w := 159103877307)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem prime_11290956913871 : IsPrime 11290956913871 :=
  pocklington1 (by decide) (by decide) prime_66417393611 (e := 1) (a := 2)
    (v := 11005834445932) (u := 4247528171144) (w := 4140268376953)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem prime_46076956964474543 : IsPrime 46076956964474543 :=
  pocklington2 (by decide) (by decide) prime_704251 prime_78283 (by decide) (e1 := 1) (e2 := 1)
    (a1 := 2) (v1 := 14924512230972257) (u1 := 14499061334772664) (w1 := 4696304454204081)
    (a2 := 2) (v2 := 26474877516403237) (u2 := 41560644167870315) (w2 := 23879896510863973)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem prime_208150935158385979 : IsPrime 208150935158385979 :=
  pocklington2 (by decide) (by decide) prime_191039911 prime_3023 (by decide) (e1 := 1) (e2 := 1)
    (a1 := 2) (v1 := 89709188498985666) (u1 := 133855595432530999) (w1 := 57689276452991746)
    (a2 := 2) (v2 := 178020065538317618) (u2 := 70005499209399486) (w2 := 59871859561029959)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem prime_2624747550333869278416773953 : IsPrime 2624747550333869278416773953 :=
  pocklington1 (by decide) (by decide) prime_208150935158385979 (e := 1) (a := 2)
    (v := 9274061155462587152010873)
    (u := 2035673288804527262494271578)
    (w := 7192675947259547095846255)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem prime_774023187263532362759620327192479577272145303 :
    IsPrime 774023187263532362759620327192479577272145303 :=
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
    IsPrime 835945042244614951780389953367877943453916927241 :=
  pocklington1 (by decide) (by decide) prime_774023187263532362759620327192479577272145303
    (e := 1) (a := 2)
    (v := 759074791811550622595041579907670563367995104130)
    (u := 829816007257442285709994915664332448456883264405)
    (w := 753509359011803945872605034392251507628474740084)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

@[expose] public section

/-- Kernel-verified Pocklington primality certificate for NIST P-256 prime `p256`. -/
theorem p256_isPrime : IsPrime p256 :=
  pocklington1 (by decide) (by decide) prime_835945042244614951780389953367877943453916927241
    (e := 1) (a := 2)
    (v := 49835480456766173544607506164699712169824023691580347094409044481755491731278)
    (u := 35893950584104763925847036954507472337811148100266109799856099637894785463246)
    (w := 15448311581982382821756396509525202587693568224294205004967363464185155815691)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Kernel-verified Pocklington primality certificate for NIST P-256 subgroup order `n256`. -/
theorem n256_isPrime : IsPrime n256 :=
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

end

/-! ## 2. Unconditional 600-Step `divstep2` Convergence for All Odd Moduli `M < 2^256` -/

private noncomputable def rP : Int := 20
private noncomputable def rQ : Int := 27

private noncomputable def facets : List (Int × Int) :=
  [(106, -923), (244, -991), (332, -1000), (418, -955), (465, -902),
   (569, -724), (621, -589), (658, -432), (681, -245), (605, 156),
   (582, 247), (507, 396), (407, 539), (266, 678), (166, 754)]

private noncomputable def iabs (x : Int) : Int := if x < 0 then -x else x

private theorem mulL {a b c : Int} (h : a ≤ b) (hc : 0 ≤ c) : c * a ≤ c * b :=
  Int.mul_le_mul_of_nonneg_left h hc

private theorem mulR {a b c : Int} (h : a ≤ b) (hc : 0 ≤ c) : a * c ≤ b * c :=
  Int.mul_le_mul_of_nonneg_right h hc

private theorem pow_pos {a : Int} (ha : 0 < a) : ∀ n : Nat, 0 < a ^ n
  | 0 => by simp
  | n + 1 => Int.pow_succ .. ▸ Int.mul_pos (pow_pos ha n) ha

private theorem pow_nonneg {a : Int} (ha : 0 ≤ a) : ∀ n : Nat, 0 ≤ a ^ n
  | 0 => by simp
  | n + 1 => Int.pow_succ .. ▸ Int.mul_nonneg (pow_nonneg ha n) ha

private theorem pow_le {a b : Int} (ha : 0 ≤ a) (hab : a ≤ b) : ∀ n : Nat, a ^ n ≤ b ^ n
  | 0 => by simp
  | n + 1 => by
    rw [Int.pow_succ, Int.pow_succ]
    exact Int.mul_le_mul (pow_le ha hab n) hab ha (pow_nonneg (by omega) n)

private theorem pow_split {a : Int} {n k : Nat} (h : k ≤ n) :
    a ^ n = a ^ (n - k) * a ^ k := by
  rw [← Int.pow_add, Nat.sub_add_cancel h]

private theorem rQ_nn (n : Nat) : 0 ≤ rQ ^ n := pow_nonneg (by decide) n
private theorem rP_nn (n : Nat) : 0 ≤ rP ^ n := pow_nonneg (by decide) n
private theorem two_pos (n : Nat) : (0 : Int) < 2 ^ n := pow_pos (by omega) n
private theorem two_nn (n : Nat) : (0 : Int) ≤ 2 ^ n := pow_nonneg (by omega) n

private theorem iabs_mul_nn {c : Int} (hc : 0 ≤ c) (x : Int) : iabs (c * x) = c * iabs x := by
  unfold iabs
  by_cases hx : x < 0
  · by_cases hc0 : c = 0
    · subst hc0
      simp
    · have := Int.mul_neg_of_pos_of_neg (by omega : 0 < c) hx
      grind
  · have := Int.mul_nonneg hc (by omega : 0 ≤ x)
    grind

private noncomputable def phi1Aux : List (Int × Int) → Int → Int → Int
  | [], _, _ => 0
  | (a, b) :: rest, x, y => max (iabs (a * x + b * y)) (phi1Aux rest x y)

private noncomputable def phi1 (x y : Int) : Int := phi1Aux facets x y

private theorem phi1Aux_nn : ∀ (fs : List (Int × Int)) (x y : Int), 0 ≤ phi1Aux fs x y
  | [], _, _ => Int.le_refl 0
  | (_, _) :: _, _, _ => Int.le_trans (by grind [iabs]) (Int.le_max_left _ _)

private theorem phi1_nn (x y : Int) : 0 ≤ phi1 x y := phi1Aux_nn facets x y

private theorem phi1Aux_le_iff : ∀ (fs : List (Int × Int)) (x y B : Int),
    phi1Aux fs x y ≤ B ↔ 0 ≤ B ∧ ∀ ab ∈ fs, iabs (ab.1 * x + ab.2 * y) ≤ B
  | [], _, _, B => by simp [phi1Aux]
  | (a, b) :: rest, x, y, B => by
    simp only [phi1Aux, List.mem_cons, forall_eq_or_imp, Int.max_le, phi1Aux_le_iff rest x y B]
    grind

private theorem mem_le_phi1Aux {fs : List (Int × Int)} {ab : Int × Int}
    (h : ab ∈ fs) (x y : Int) : iabs (ab.1 * x + ab.2 * y) ≤ phi1Aux fs x y :=
  ((phi1Aux_le_iff fs x y _).mp (Int.le_refl _)).2 ab h

private theorem phi1_add (x1 y1 x2 y2 : Int) :
    phi1 (x1 + x2) (y1 + y2) ≤ phi1 x1 y1 + phi1 x2 y2 := by
  unfold phi1
  rw [phi1Aux_le_iff]
  refine ⟨Int.add_nonneg (phi1Aux_nn _ _ _) (phi1Aux_nn _ _ _), fun ab hab => ?_⟩
  have := mem_le_phi1Aux hab x1 y1
  have := mem_le_phi1Aux hab x2 y2
  grind [iabs]

private theorem phi1Aux_scale {c : Int} (hc : 0 ≤ c) :
    ∀ (fs : List (Int × Int)) (x y : Int), phi1Aux fs (c * x) (c * y) = c * phi1Aux fs x y
  | [], _, _ => by simp [phi1Aux]
  | (a, b) :: rest, x, y => by
    simp only [phi1Aux, phi1Aux_scale hc rest x y,
      show a * (c * x) + b * (c * y) = c * (a * x + b * y) by grind, iabs_mul_nn hc]
    by_cases hle : iabs (a * x + b * y) ≤ phi1Aux rest x y
    · simp [Int.max_eq_right hle, Int.max_eq_right (mulL hle hc)]
    · have hge : phi1Aux rest x y ≤ iabs (a * x + b * y) := by omega
      simp [Int.max_eq_left hge, Int.max_eq_left (mulL hge hc)]

private theorem phi1_scale {c : Int} (hc : 0 ≤ c) (x y : Int) :
    phi1 (c * x) (c * y) = c * phi1 x y :=
  phi1Aux_scale hc facets x y

private theorem phi1_convex_max {u v : Int} (hu : 0 ≤ u) (hv : 0 ≤ v) (hpos : 0 < u + v)
    {x1 y1 x2 y2 x y B : Int}
    (hx : (u + v) * x = u * x1 + v * x2) (hy : (u + v) * y = u * y1 + v * y2)
    (h1 : phi1 x1 y1 ≤ B) (h2 : phi1 x2 y2 ≤ B) : phi1 x y ≤ B := by
  refine Int.le_of_mul_le_mul_left ?_ hpos
  have := phi1_add (u * x1) (u * y1) (v * x2) (v * y2)
  have := mulL h1 hu
  have := mulL h2 hv
  rw [← phi1_scale (by omega), hx, hy]
  rw [phi1_scale hu, phi1_scale hv] at *
  grind

private noncomputable def getSF (i : Nat) : Int × Int :=
  let p := facets.getD (i % 15) (0, 0)
  if i < 15 then p else (-p.1, -p.2)

private theorem getSF_le (i : Nat) (x y : Int) :
    iabs ((getSF i).1 * x + (getSF i).2 * y) ≤ phi1 x y := by
  have hlt : i % 15 < facets.length := Nat.mod_lt i (by decide)
  have hmem : facets.getD (i % 15) (0, 0) ∈ facets := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
    exact List.getElem_mem hlt
  have hm := mem_le_phi1Aux hmem x y
  unfold getSF phi1
  dsimp only
  split
  · exact hm
  · grind [iabs]

private noncomputable def checkVecAt (idx : Nat) (u v S : Int) : Bool :=
  let (a1, b1) := getSF idx
  let (a2, b2) := getSF ((idx + 1) % 30)
  let det := a1 * b2 - a2 * b1
  let w1 := u * b2 - a2 * v
  let w2 := a1 * v - u * b1
  decide (0 < det) && decide (0 ≤ w1) && decide (0 ≤ w2) && decide (w1 + w2 ≤ det * S)

private noncomputable def checkMatAux (D S m00 m01 m10 m11 : Int) :
    List (Int × Int) → List Nat → Bool
  | [], [] => true
  | (a, b) :: fs, i :: is =>
    checkVecAt i (D * (a * m00 + b * m10)) (D * (a * m01 + b * m11)) S &&
    checkMatAux D S m00 m01 m10 m11 fs is
  | _, _ => false

private theorem checkVecAt_sound {idx : Nat} {u v S : Int} (h : checkVecAt idx u v S = true)
    (x y : Int) : iabs (u * x + v * y) ≤ S * phi1 x y := by
  unfold checkVecAt at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨hdet, hw1⟩, hw2⟩, hsum⟩
  let a1 := (getSF idx).1
  let b1 := (getSF idx).2
  let a2 := (getSF ((idx + 1) % 30)).1
  let b2 := (getSF ((idx + 1) % 30)).2
  let det := a1 * b2 - a2 * b1
  let w1 := u * b2 - a2 * v
  let w2 := a1 * v - u * b1
  refine Int.le_of_mul_le_mul_left ?_ hdet
  have hcomb : det * iabs (u * x + v * y) =
      iabs (w1 * (a1 * x + b1 * y) + w2 * (a2 * x + b2 * y)) := by
    rw [← iabs_mul_nn (Int.le_of_lt hdet)]
    congr 1
    grind
  have h1 := iabs_mul_nn hw1 (a1 * x + b1 * y)
  have h2 := iabs_mul_nn hw2 (a2 * x + b2 * y)
  have := mulL (getSF_le idx x y) hw1
  have := mulL (getSF_le ((idx + 1) % 30) x y) hw2
  have := mulR hsum (phi1_nn x y)
  grind [iabs]

private theorem checkMatAux_sound {D S m00 m01 m10 m11 : Int} :
    ∀ {fs : List (Int × Int)} {idxs : List Nat},
      checkMatAux D S m00 m01 m10 m11 fs idxs = true →
      ∀ ab ∈ fs, ∀ x y : Int,
        iabs (D * (ab.1 * m00 + ab.2 * m10) * x + D * (ab.1 * m01 + ab.2 * m11) * y) ≤
          S * phi1 x y
  | [], [], _, _, h, _, _ => nomatch h
  | [], _ :: _, h, _, _, _, _ => by simp [checkMatAux] at h
  | _ :: _, [], h, _, _, _, _ => by simp [checkMatAux] at h
  | (a, b) :: fs, i :: is, h, ab, hab, x, y => by
    simp only [checkMatAux, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hab with rfl | hmem
    · exact checkVecAt_sound h.1 x y
    · exact checkMatAux_sound h.2 ab hmem x y

private theorem matBound (idxs : List Nat) {D S : Int} (m00 m01 m10 m11 : Int)
    (hD : 0 ≤ D := by decide) (h : checkMatAux D S m00 m01 m10 m11 facets idxs = true := by rfl)
    {x y x' y' : Int} (hx : x' = m00 * x + m01 * y := by omega)
    (hy : y' = m10 * x + m11 * y := by omega) :
    D * phi1 x' y' ≤ S * phi1 x y := by
  rw [hx, hy, ← phi1_scale hD]
  have hall := checkMatAux_sound h
  unfold phi1
  rw [phi1Aux_le_iff]
  refine ⟨Int.le_trans (by grind [iabs]) (hall (106, -923) (by simp [facets]) x y),
    fun ⟨a, b⟩ hab => ?_⟩
  rw [show a * (D * (m00 * x + m01 * y)) + b * (D * (m10 * x + m11 * y)) =
    D * (a * m00 + b * m10) * x + D * (a * m01 + b * m11) * y by grind]
  exact hall (a, b) hab x y

private theorem lb_x (x y : Int) : 634 * iabs x ≤ phi1 x y := by
  have h := checkVecAt_sound (idx := 8) (u := 634) (v := 0) (S := 1) rfl x y
  rwa [Int.zero_mul, Int.add_zero, Int.one_mul, iabs_mul_nn (by omega)] at h

private theorem lb_y (x y : Int) : 857 * iabs y ≤ phi1 x y := by
  have h := checkVecAt_sound (idx := 14) (u := 0) (v := 857) (S := 1) rfl x y
  rwa [Int.zero_mul, Int.zero_add, Int.one_mul, iabs_mul_nn (by omega)] at h

private theorem swap_contract (m : Nat) (hm : 1 ≤ m) (c : Int)
    (hc : c = 1 ∨ c = (2 : Int) ^ (m + 1) - 1) (X Y : Int) :
    rQ ^ (2 * m + 1) * phi1 ((2 : Int) ^ (m + 1) * Y) (c * Y - (2 : Int) ^ m * X) ≤
      (2 : Int) ^ (2 * m + 1) * rP ^ (2 * m + 1) * phi1 X Y := by
  match m with
  | 0 => omega
  | 1 =>
    rcases hc with rfl | rfl
    · exact matBound [8, 8, 8, 9, 10, 11, 12, 12, 14, 15, 15, 16, 18, 19, 21] 0 4 (-2) 1
    · exact matBound [5, 5, 6, 7, 7, 8, 10, 12, 13, 14, 15, 16, 17, 18, 18] 0 4 (-2) 3
  | 2 =>
    rcases hc with rfl | rfl
    · exact matBound [8, 8, 9, 10, 10, 11, 12, 13, 14, 15, 15, 17, 19, 20, 21] 0 8 (-4) 1
    · exact matBound [4, 5, 5, 6, 6, 8, 9, 11, 13, 14, 15, 15, 16, 17, 18] 0 8 (-4) 7
  | 3 =>
    rcases hc with rfl | rfl
    · exact matBound [8, 9, 10, 10, 11, 12, 12, 13, 14, 15, 15, 17, 19, 21, 22] 0 16 (-8) 1
    · exact matBound [4, 4, 5, 5, 6, 8, 8, 11, 13, 14, 15, 15, 16, 17, 17] 0 16 (-8) 15
  | k + 4 =>
    have hpow2 : (2 : Int) ^ (k + 4 + 1) = 2 * (2 : Int) ^ (k + 4) := by grind [Int.pow_succ]
    have h2m := two_pos (k + 4)
    have hc0 : 0 ≤ c := by rcases hc with rfl | rfl <;> omega
    have hc1 : c ≤ (2 : Int) ^ (k + 4 + 1) := by rcases hc with rfl | rfl <;> omega
    have hconv : phi1 ((2 : Int) ^ (k + 4 + 1) * Y) (c * Y - (2 : Int) ^ (k + 4) * X) ≤
        (2 : Int) ^ (k + 4) * max (phi1 (2 * Y) (-X)) (phi1 (2 * Y) (2 * Y - X)) := by
      refine phi1_convex_max (u := (2 : Int) ^ (k + 4 + 1) - c) (v := c)
        (by omega) hc0 (by omega)
        (x1 := (2 : Int) ^ (k + 4) * (2 * Y)) (y1 := (2 : Int) ^ (k + 4) * (-X))
        (x2 := (2 : Int) ^ (k + 4) * (2 * Y)) (y2 := (2 : Int) ^ (k + 4) * (2 * Y - X))
        (by grind) (by grind) ?_ ?_ <;> rw [phi1_scale (by omega)]
      · exact mulL (Int.le_max_left _ _) (by omega)
      · exact mulL (Int.le_max_right _ _) (by omega)
    have hmax : rQ ^ 9 * max (phi1 (2 * Y) (-X)) (phi1 (2 * Y) (2 * Y - X)) ≤
        2 ^ 5 * rP ^ 9 * phi1 X Y := by
      have : rQ ^ 9 * phi1 (2 * Y) (-X) ≤ 2 ^ 5 * rP ^ 9 * phi1 X Y :=
        matBound [8, 10, 10, 11, 11, 12, 12, 13, 14, 15, 15, 17, 19, 21, 22] 0 2 (-1) 0
      have : rQ ^ 9 * phi1 (2 * Y) (2 * Y - X) ≤ 2 ^ 5 * rP ^ 9 * phi1 X Y :=
        matBound [4, 4, 4, 5, 5, 7, 8, 11, 13, 14, 15, 15, 16, 17, 17] 0 2 (-1) 2
      grind
    have hQk : (0 : Int) ≤ (rQ ^ 2) ^ k := pow_nonneg (by decide) k
    have hQsplit : rQ ^ (2 * (k + 4) + 1) = (rQ ^ 2) ^ k * rQ ^ 9 := by
      rw [show 2 * (k + 4) + 1 = 2 * k + 9 by omega, Int.pow_add, Int.pow_mul]
    have hPsplit : (2 : Int) ^ (2 * (k + 4) + 1) * rP ^ (2 * (k + 4) + 1) =
        (2 : Int) ^ (k + 4) * (2 * rP ^ 2) ^ k * (2 ^ 5 * rP ^ 9) := by
      rw [show 2 * (k + 4) + 1 = (k + 4) + k + 5 by omega, Int.pow_add 2, Int.pow_add 2,
        show (k + 4) + k + 5 = 2 * k + 9 by omega, Int.pow_add rP, Int.pow_mul, Int.mul_pow]
      grind
    have := mulL hconv (Int.mul_nonneg hQk (rQ_nn 9))
    have := mulL hmax (Int.mul_nonneg (two_nn (k + 4)) hQk)
    have := mulR (pow_le (a := rQ ^ 2) (b := 2 * rP ^ 2) (by decide) (by decide) k)
      (Int.mul_nonneg (two_nn (k + 4)) (Int.mul_nonneg (by decide : (0 : Int) ≤ 2 ^ 5 * rP ^ 9)
        (phi1_nn X Y)))
    rw [hQsplit, hPsplit]
    grind

private def DivstepBound (k : Nat) (B0 d f g : Int) : Prop :=
  (∃ m : Nat, m ≤ k ∧ d = 2 * m + 1 ∧
    rQ ^ (k - m) * phi1 f ((2 : Int) ^ m * g) ≤ rP ^ (k - m) * B0) ∨
  (∃ n : Nat, 1 ≤ n ∧ d = 1 - 2 * n ∧
    rQ ^ (k + n) * phi1 ((2 : Int) ^ n * f) g ≤ (2 : Int) ^ n * rP ^ (k + n) * B0 ∧
    rQ ^ (k + n) * phi1 ((2 : Int) ^ n * f) (g + ((2 : Int) ^ n - 1) * f) ≤
      (2 : Int) ^ n * rP ^ (k + n) * B0)

private theorem swap_succ_branch {k m : Nat} {B0 f g y' c : Int}
    (hm : 1 ≤ m) (hle : m ≤ k) (hc : c = 1 ∨ c = (2 : Int) ^ (m + 1) - 1)
    (hy : (2 : Int) ^ (m + 1) * y' = c * ((2 : Int) ^ m * g) - (2 : Int) ^ m * f)
    (hphi : rQ ^ (k - m) * phi1 f ((2 : Int) ^ m * g) ≤ rP ^ (k - m) * B0) :
    rQ ^ (k + 1 + m) * phi1 ((2 : Int) ^ m * g) y' ≤ (2 : Int) ^ m * rP ^ (k + 1 + m) * B0 := by
  have hcon := swap_contract m hm c hc f ((2 : Int) ^ m * g)
  refine Int.le_of_mul_le_mul_left ?_ (two_pos (m + 1))
  rw [show k + 1 + m = (k - m) + (2 * m + 1) by omega, Int.pow_add rQ, Int.pow_add rP]
  have hsc := phi1_scale (two_nn (m + 1)) ((2 : Int) ^ m * g) y'
  rw [hy] at hsc
  have h1 := mulL hcon (rQ_nn (k - m))
  have h2 := mulL hphi (Int.mul_nonneg (two_nn (2 * m + 1)) (rP_nn (2 * m + 1)))
  have hpow : (2 : Int) ^ (2 * m + 1) = (2 : Int) ^ (m + 1) * (2 : Int) ^ m := by
    rw [show 2 * m + 1 = (m + 1) + m by omega, Int.pow_add]
  rw [hsc, hpow] at h1
  rw [hpow] at h2
  grind

private theorem neg_convex_branch {A B X X' g f y v N : Int}
    (hA : 0 ≤ A) (hN : 2 ≤ N) (hv0 : 0 ≤ v) (hv1 : v ≤ N - 1)
    (hX : 2 * X' = X) (hy : 2 * y = g + v * f)
    (h0 : A * phi1 X g ≤ B) (h1 : A * phi1 X (g + (N - 1) * f) ≤ B) :
    2 * (A * phi1 X' y) ≤ B := by
  have hle : phi1 X (g + v * f) ≤ max (phi1 X g) (phi1 X (g + (N - 1) * f)) :=
    phi1_convex_max (u := N - 1 - v) (v := v) (by omega) hv0 (by omega)
      (by grind) (by grind) (Int.le_max_left _ _) (Int.le_max_right _ _)
  have hsc := phi1_scale (c := 2) (by omega) X' y
  rw [hX, hy] at hsc
  have hA1 := mulL hle hA
  rw [hsc] at hA1
  grind

private theorem divstep2_step_bound {k : Nat} {B0 d f g : Int} (hf : f % 2 = 1)
    (hb : DivstepBound k B0 d f g) :
    let (d', f', g') := divstep2Spec d f g
    DivstepBound (k + 1) B0 d' f' g' := by
  unfold divstep2Spec
  rcases hb with ⟨m, hm, hd, hphi⟩ | ⟨n, hn, hd, hphi0, hphi1⟩
  · have hpos : 0 < d := by omega
    by_cases hg : g % 2 = 1
    · simp only [hpos, hg, and_self, ↓reduceIte]
      have h2g : 2 * ((g - f) / 2) = g - f := by omega
      cases m with
      | zero =>
        left
        refine ⟨0, Nat.zero_le _, by omega, ?_⟩
        simp only [Nat.sub_zero, Int.pow_zero, Int.one_mul] at hphi ⊢
        have hlin : rQ * phi1 (2 * g) (g - f) ≤ 2 * rP * phi1 f g :=
          matBound [6, 7, 8, 8, 8, 10, 11, 12, 14, 14, 15, 16, 17, 19, 19] 0 2 (-1) 1
        refine Int.le_of_mul_le_mul_left ?_ (by omega : (0 : Int) < 2)
        have hsc := phi1_scale (c := 2) (by omega) g ((g - f) / 2)
        rw [h2g] at hsc
        have h1 := mulL hlin (rQ_nn k)
        rw [hsc] at h1
        have := mulL hphi (by decide : (0 : Int) ≤ 2 * rP)
        rw [Int.pow_succ, Int.pow_succ]
        grind
      | succ m' =>
        right
        exact ⟨m' + 1, by omega, by omega,
          swap_succ_branch (by omega) hm (Or.inl rfl) (by grind [Int.pow_succ]) hphi,
          swap_succ_branch (by omega) hm (Or.inr rfl) (by grind [Int.pow_succ]) hphi⟩
    · simp only [hg, and_false, ↓reduceIte]
      rw [show g % 2 = 0 by omega, Int.zero_mul, Int.add_zero]
      left
      refine ⟨m + 1, by omega, by omega, ?_⟩
      rw [show k + 1 - (m + 1) = k - m by omega,
        show (2 : Int) ^ (m + 1) * (g / 2) = (2 : Int) ^ m * g by
          have : 2 * (g / 2) = g := by omega
          grind [Int.pow_succ]]
      exact hphi
  · rw [ite_eq_right (show ¬ (0 < d ∧ g % 2 = 1) by omega)]
    have h2g : 2 * ((g + g % 2 * f) / 2) = g + g % 2 * f := by
      rcases (by omega : g % 2 = 0 ∨ g % 2 = 1) with h | h <;> rw [h] <;> omega
    match n with
    | 0 => omega
    | 1 =>
      left
      refine ⟨0, Nat.zero_le _, by omega, ?_⟩
      simp only [Nat.sub_zero, Int.pow_zero, Int.one_mul]
      refine Int.le_of_mul_le_mul_left ?_ (by omega : (0 : Int) < 2)
      have hstep := neg_convex_branch (N := 2) (v := g % 2)
        (rQ_nn (k + 1)) (by omega) (by omega) (by omega) rfl h2g hphi0 hphi1
      rw [Int.pow_one] at hstep
      grind
    | n1 + 2 =>
      let N : Int := (2 : Int) ^ (n1 + 2)
      have hpow2 : N = 2 * (2 : Int) ^ (n1 + 1) := by grind [Int.pow_succ]
      have hN : (2 : Int) ≤ N := by
        have := two_pos (n1 + 1)
        omega
      have hstep (y v : Int) (hv0 : 0 ≤ v) (hv1 : v ≤ N - 1) (hy : 2 * y = g + v * f) :
          rQ ^ (k + 1 + (n1 + 1)) * phi1 ((2 : Int) ^ (n1 + 1) * f) y ≤
            (2 : Int) ^ (n1 + 1) * rP ^ (k + 1 + (n1 + 1)) * B0 := by
        rw [show k + 1 + (n1 + 1) = k + (n1 + 2) by omega]
        refine Int.le_of_mul_le_mul_left ?_ (by omega : (0 : Int) < 2)
        rw [show 2 * ((2 : Int) ^ (n1 + 1) * rP ^ (k + (n1 + 2)) * B0) =
          N * rP ^ (k + (n1 + 2)) * B0 by grind]
        exact neg_convex_branch (rQ_nn (k + (n1 + 2))) hN hv0 hv1 (by grind) hy hphi0 hphi1
      exact Or.inr ⟨n1 + 1, by omega, by omega,
        hstep _ (g % 2) (by omega) (by omega) h2g,
        hstep _ (N - 2 + g % 2) (by omega) (by omega) (by grind)⟩

private theorem divstep2_iter_bound (k : Nat) (B0 d0 f0 g0 : Int)
    (hf0 : f0 % 2 = 1) (hb0 : DivstepBound 0 B0 d0 f0 g0) :
    let (dk, fk, gk, _) := divstep2Iter k d0 f0 g0
    DivstepBound k B0 dk fk gk := by
  induction k with
  | zero => exact hb0
  | succ k ih =>
    have hinv := divstep2_iter_invariant k d0 f0 g0 hf0
    rcases hiter : divstep2Iter k d0 f0 g0 with ⟨dk, fk, gk, _⟩
    rw [hiter] at ih hinv
    simp only [divstep2Iter, hiter]
    exact divstep2_step_bound hinv.1 ih

private theorem pow600_bound :
    (11 : Int) ^ 8 * (rP ^ 600 * (2 : Int) ^ 256) ≤ 10 ^ 8 * rQ ^ 600 := by
  have h75 : (11 : Int) * (rP ^ 75 * (2 : Int) ^ 32) ≤ 10 * rQ ^ 75 := by
    unfold rP rQ
    decide
  have h := pow_le (Int.mul_nonneg (by omega) (Int.mul_nonneg (rP_nn 75) (two_nn 32))) h75 8
  rwa [Int.mul_pow, Int.mul_pow, Int.mul_pow, ← Int.pow_mul, ← Int.pow_mul, ← Int.pow_mul] at h

private theorem final_bound_600 {M : Nat} (hM_lt : (M : Int) < (2 : Int) ^ 256)
    (n k : Nat) (hn : n = 600 + k) (C : Int)
    (hc : (946 * rP ^ k) * 10 ^ 8 ≤ 11 ^ 8 * (C * rQ ^ k)) :
    rP ^ n * (946 * (M : Int)) < C * rQ ^ n := by
  have hrPk : 0 < rP ^ k := pow_pos (by decide) k
  have hpos : (0 : Int) < (11 : Int) ^ 8 * rP ^ 600 * (946 * rP ^ k) :=
    Int.mul_pos (Int.mul_pos (by omega) (pow_pos (by decide) 600)) (by omega)
  have := Int.mul_lt_mul_of_pos_left hM_lt hpos
  have := mulL pow600_bound (by omega : (0 : Int) ≤ 946 * rP ^ k)
  have := mulR hc (rQ_nn 600)
  rw [hn, Int.pow_add rP, Int.pow_add rQ]
  exact Int.lt_of_mul_lt_mul_left (a := (11 : Int) ^ 8) (by grind) (by omega)

private theorem lb_scale {c w u x y : Int} (hc : 0 ≤ c) (hw : 0 ≤ w) (hu : 1 ≤ iabs u)
    (hlb : c * iabs (w * u) ≤ phi1 x y) : c * w ≤ phi1 x y := by
  rw [iabs_mul_nn hw] at hlb
  have h1 := mulL hu hw
  rw [Int.mul_one] at h1
  exact Int.le_trans (mulL h1 hc) hlb

private theorem gcd_prime_mod_eq_one {p z : Nat} (hp : IsPrime p) (hz : z % p ≠ 0) :
    Int.gcd (p : Int) ((z % p : Nat) : Int) = 1 := by
  simp only [Int.gcd, Int.natAbs_natCast]
  rcases hp.2 _ (Nat.gcd_dvd_left p (z % p)) with h1 | hpeq
  · exact h1
  · have hdvd := Nat.gcd_dvd_right p (z % p)
    rw [hpeq] at hdvd
    exact absurd (Nat.le_of_dvd (Nat.pos_of_ne_zero hz) hdvd)
      (Nat.not_le_of_lt (Nat.mod_lt z (Nat.lt_of_lt_of_le (by decide : 0 < 2) hp.1)))

@[expose] public section

/-- Number of `divstep2` iterations used by all Baochip-1x BIO P-256 SafeGCD inversions
(`20` batches × `30` divsteps = `600`). -/
def safeGcdSteps600 : Nat := 600

/-- **Unconditional 600-Step SafeGCD Convergence (All Odd Moduli `M < 2^256`):**
For any odd modulus `M < 2^256` and any `0 < g < M` coprime to `M`, 600 iterations of
`divstep2Spec` from `(d0=1, f0=M, g0=g)` terminate with `fk ∈ {-1, 1}` and `gk = 0`. -/
theorem divstep2_600_converges_of_coprime {M g : Nat}
    (hM_odd : M % 2 = 1) (hM_lt : M < 2 ^ 256)
    (hg_lt : g < M) (hcop : Int.gcd (M : Int) (g : Int) = 1) :
    ∀ dk fk gk mat,
      divstep2Iter safeGcdSteps600 1 (M : Int) (g : Int) = (dk, fk, gk, mat) →
      (fk = 1 ∨ fk = -1) ∧ gk = 0 := by
  intro dk fk gk mat hiter
  have hM_pos : 0 < M := by omega
  have hM_int_lt : (M : Int) < (2 : Int) ^ 256 := by exact_mod_cast hM_lt
  have hM_nn : (0 : Int) ≤ (M : Int) := Int.natCast_nonneg M
  have hM_odd_i : (M : Int) % 2 = 1 := by omega
  have hinit : phi1 (M : Int) (g : Int) ≤ 946 * (M : Int) := by
    have hscale (y : Int) (hy : phi1 1 y ≤ 946) :
        phi1 (M : Int) ((M : Int) * y) ≤ 946 * (M : Int) := by
      have h := phi1_scale hM_nn 1 y
      rw [Int.mul_one] at h
      rw [h, Int.mul_comm 946]
      exact mulL hy hM_nn
    refine phi1_convex_max (u := (M : Int) - (g : Int)) (v := (g : Int))
      (by omega) (by omega) (by omega)
      (x1 := (M : Int)) (y1 := 0) (x2 := (M : Int)) (y2 := (M : Int))
      (by grind) (by grind) (by simpa using hscale 0 (by decide))
      (by simpa using hscale 1 (by decide))
  have hb0 : DivstepBound 0 (946 * (M : Int)) 1 (M : Int) (g : Int) :=
    Or.inl ⟨0, Nat.le_refl 0, rfl, by simpa using hinit⟩
  have ⟨hbound, hinv, hgcd⟩ :
      DivstepBound safeGcdSteps600 (946 * (M : Int)) dk fk gk ∧
      fk % 2 = 1 ∧
      Int.gcd fk gk = Int.gcd (M : Int) (g : Int) := by
    generalize safeGcdSteps600 = N at hiter ⊢
    have h1 := divstep2_iter_bound N (946 * (M : Int)) 1 (M : Int) (g : Int) hM_odd_i hb0
    have h2 := divstep2_iter_invariant N 1 (M : Int) (g : Int) hM_odd_i
    have h3 := divstep2_iter_gcd N 1 (M : Int) (g : Int) hM_odd_i
    rw [hiter] at h1 h2 h3
    exact ⟨h1, h2.1, h3⟩
  have hgk0 : gk = 0 := Classical.byContradiction fun hne => by
    dsimp only [safeGcdSteps600] at hbound
    rcases hbound with ⟨m, hm, _, hphi⟩ | ⟨n, hn, _, hphi0, _⟩
    · have hlb := lb_scale (by omega) (two_nn m) (by grind [iabs]) (lb_y fk ((2 : Int) ^ m * gk))
      have hQP := pow_le (a := rQ) (b := 2 * rP) (by decide) (by decide) m
      rw [Int.mul_pow] at hQP
      have := mulL hQP (Int.mul_nonneg (by omega : (0 : Int) ≤ 857) (rQ_nn (600 - m)))
      have := mulL (mulL hlb (rQ_nn (600 - m))) (rP_nn m)
      have := mulL hphi (rP_nn m)
      have h600 : 857 * rQ ^ 600 ≤ rP ^ 600 * (946 * (M : Int)) := by
        rw [pow_split hm, pow_split hm]
        grind
      have := final_bound_600 hM_int_lt 600 0 rfl 857 (by decide)
      omega
    · have hlb := lb_scale (by omega) (two_nn n) (by grind [iabs]) (lb_x ((2 : Int) ^ n * fk) gk)
      have hstep1 : 634 * rQ ^ (600 + n) ≤ rP ^ (600 + n) * (946 * (M : Int)) := by
        refine Int.le_of_mul_le_mul_left ?_ (two_pos n)
        have := mulL hlb (rQ_nn (600 + n))
        grind
      have := mulR (pow_le (a := rP) (b := rQ) (by decide) (by decide) (n - 1))
        (Int.mul_nonneg (by omega : (0 : Int) ≤ 634) (rQ_nn 601))
      rw [pow_split (by omega : n - 1 ≤ 600 + n), pow_split (by omega : n - 1 ≤ 600 + n),
        show 600 + n - (n - 1) = 601 by omega] at hstep1
      have h601 : 634 * rQ ^ 601 ≤ rP ^ 601 * (946 * (M : Int)) :=
        Int.le_of_mul_le_mul_left (a := rP ^ (n - 1)) (by grind) (pow_pos (by decide) (n - 1))
      have := final_bound_600 hM_int_lt 601 1 rfl 634 (by decide)
      omega
  refine ⟨?_, hgk0⟩
  rw [hgk0, Int.gcd_zero_right, hcop] at hgcd
  omega

/-- **Headline Theorem:** Unconditional 600-step SafeGCD convergence modulo `p256`. -/
theorem divstep2_600_converges_p256 (z : Nat) (hz : z % p256 ≠ 0) :
    ∀ dk fk gk mat,
      divstep2Iter safeGcdSteps600 1 (p256 : Int) ((z % p256 : Nat) : Int) = (dk, fk, gk, mat) →
      (fk = 1 ∨ fk = -1) ∧ gk = 0 :=
  divstep2_600_converges_of_coprime p256_odd p256_lt_pow256
    (Nat.mod_lt z p256_pos) (gcd_prime_mod_eq_one p256_isPrime hz)

/-- **Headline Theorem:** Unconditional 600-step SafeGCD convergence modulo `n256`. -/
theorem divstep2_600_converges_n256 (z : Nat) (hz : z % n256 ≠ 0) :
    ∀ dk fk gk mat,
      divstep2Iter safeGcdSteps600 1 (n256 : Int) ((z % n256 : Nat) : Int) = (dk, fk, gk, mat) →
      (fk = 1 ∨ fk = -1) ∧ gk = 0 :=
  divstep2_600_converges_of_coprime n256_odd n256_lt_pow256
    (Nat.mod_lt z n256_pos) (gcd_prime_mod_eq_one n256_isPrime hz)

/-! ## 3. Two-Fold `sg_update_de` Exact Range Bounds & `sg_limb0` Congruence (§3.2, §3.4) -/

/-- Exact two-fold `sg_update_de` (`sg_update_de_p` with `K = p256Delta`, `sg_update_de_n` with
`K = kN`): decomposes `S = L + Q0*2^256`, folds `S1 = L + Q0*K = L1 + Q1*2^256`, then
folds `S2 = L1 + Q1*K`. -/
def sgUpdateDe2Fold (K : Nat) (u v : Int) (d e : Nat) : Int :=
  let s : Int := u * (d : Int) + v * (e : Int)
  let l0 : Int := s.emod (2 ^ 256 : Int)
  let q0 : Int := s.ediv (2 ^ 256 : Int)
  let s1 : Int := l0 + q0 * (K : Int)
  let l1 : Int := s1.emod (2 ^ 256 : Int)
  let q1 : Int := s1.ediv (2 ^ 256 : Int)
  l1 + q1 * (K : Int)

/-- **Exact Two-Fold `sg_update_de` Range & Congruence Theorem (`P256_BIO_INVARIANTS.md` §3.4):**
For any modulus `M` with `M + K = 2^256` and `0 < K < 2^224`, `d, e ∈ [0, 2^256)`, and
`|u| + |v| ≤ 2^30`:
- `Q0 ∈ [-2^30, 2^30 - 1]`,
- `Q1 ∈ {-1, 0, +1}`,
- `Q2 = 0` identically (`0 ≤ out < 2^256`), and
- `out ≡ u * d + v * e (mod M)`. -/
theorem sgUpdateDe2Fold_spec {M K : Nat} (hMK : M + K = 2 ^ 256)
    (hK0 : 0 < K) (hK : K < 2 ^ 224)
    {u v : Int} {d e : Nat} (hd : d < 2 ^ 256) (he : e < 2 ^ 256)
    (huv : u.natAbs + v.natAbs ≤ 2 ^ 30) :
    let s : Int := u * (d : Int) + v * (e : Int)
    let q0 : Int := s.ediv (2 ^ 256 : Int)
    let s1 : Int := s.emod (2 ^ 256 : Int) + q0 * (K : Int)
    let q1 : Int := s1.ediv (2 ^ 256 : Int)
    (-(2 ^ 30 : Int) ≤ q0 ∧ q0 < (2 ^ 30 : Int)) ∧
    (-1 ≤ q1 ∧ q1 ≤ 1) ∧
    (0 ≤ sgUpdateDe2Fold K u v d e ∧ sgUpdateDe2Fold K u v d e < (2 ^ 256 : Int)) ∧
    sgUpdateDe2Fold K u v d e % (M : Int) = s % (M : Int) := by
  dsimp only [sgUpdateDe2Fold]
  let s : Int := u * (d : Int) + v * (e : Int)
  let l0 : Int := s.emod (2 ^ 256 : Int)
  let q0 : Int := s.ediv (2 ^ 256 : Int)
  let s1 : Int := l0 + q0 * (K : Int)
  let l1 : Int := s1.emod (2 ^ 256 : Int)
  let q1 : Int := s1.ediv (2 ^ 256 : Int)
  have hs_abs : -(2 ^ 30 : Int) * ((2 ^ 256 : Int) - 1) ≤ s ∧
      s ≤ (2 ^ 30 : Int) * ((2 ^ 256 : Int) - 1) := by
    have h1 := Nat.mul_le_mul_left u.natAbs (Nat.le_sub_one_of_lt hd)
    have h2 := Nat.mul_le_mul_left v.natAbs (Nat.le_sub_one_of_lt he)
    have h3 := Nat.mul_le_mul_right (2 ^ 256 - 1) huv
    have hu_eq : (u * (d : Int)).natAbs = u.natAbs * d := Int.natAbs_mul u d
    have hv_eq : (v * (e : Int)).natAbs = v.natAbs * e := Int.natAbs_mul v e
    have hsum : (u * (d : Int)).natAbs + (v * (e : Int)).natAbs ≤ 2 ^ 30 * (2 ^ 256 - 1) := by
      rw [hu_eq, hv_eq]
      rw [Nat.add_mul] at h3
      exact Nat.le_trans (Nat.add_le_add h1 h2) h3
    have hsumI : ((u * (d : Int)).natAbs : Int) + ((v * (e : Int)).natAbs : Int) ≤
        (2 ^ 30 : Int) * ((2 ^ 256 : Int) - 1) := by
      have h1 : (((u * (d : Int)).natAbs + (v * (e : Int)).natAbs : Nat) : Int) ≤
          ((2 ^ 30 * (2 ^ 256 - 1) : Nat) : Int) := Int.ofNat_le.mpr hsum
      have h2 : ((2 ^ 30 * (2 ^ 256 - 1) : Nat) : Int) =
          (2 ^ 30 : Int) * ((2 ^ 256 : Int) - 1) := by
        decide
      rw [h2, Int.natCast_add] at h1
      exact h1
    have hab1 : -((u * (d : Int)).natAbs : Int) ≤ u * (d : Int) ∧
        u * (d : Int) ≤ ((u * (d : Int)).natAbs : Int) := by omega
    have hab2 : -((v * (e : Int)).natAbs : Int) ≤ v * (e : Int) ∧
        v * (e : Int) ≤ ((v * (e : Int)).natAbs : Int) := by omega
    omega
  have hl0_rng : 0 ≤ l0 ∧ l0 < (2 ^ 256 : Int) :=
    ⟨Int.emod_nonneg s (by decide), Int.emod_lt_of_pos s (by decide)⟩
  have hs_split : (2 ^ 256 : Int) * q0 + l0 = s := Int.mul_ediv_add_emod s (2 ^ 256 : Int)
  have hq0_rng : -(2 ^ 30 : Int) ≤ q0 ∧ q0 < (2 ^ 30 : Int) := by omega
  have hq0K : -(2 ^ 254 : Int) < q0 * (K : Int) ∧ q0 * (K : Int) < (2 ^ 254 : Int) := by
    have hK_le : (K : Int) ≤ (2 ^ 224 : Int) - 1 := by omega
    have hK_nn : (0 : Int) ≤ (K : Int) := by omega
    have hq_lo : -(2 ^ 30 : Int) * ((2 ^ 224 : Int) - 1) ≤ q0 * (K : Int) := by
      have h1 := mulR hq0_rng.1 hK_nn
      have h2 := Int.mul_le_mul_of_nonpos_left (by decide : -(2 ^ 30 : Int) ≤ 0) hK_le
      exact Int.le_trans h2 h1
    have hq_hi : q0 * (K : Int) ≤ ((2 ^ 30 : Int) - 1) * ((2 ^ 224 : Int) - 1) := by
      have h1 := mulR (show q0 ≤ (2 ^ 30 : Int) - 1 by omega) hK_nn
      have h2 := mulL hK_le (by decide : (0 : Int) ≤ (2 ^ 30 : Int) - 1)
      exact Int.le_trans h1 h2
    have hlo_c : -(2 ^ 254 : Int) < -(2 ^ 30 : Int) * ((2 ^ 224 : Int) - 1) := by decide
    have hhi_c : ((2 ^ 30 : Int) - 1) * ((2 ^ 224 : Int) - 1) < (2 ^ 254 : Int) := by decide
    omega
  have hs1_rng : -(2 ^ 254 : Int) < s1 ∧ s1 < 5 * (2 ^ 254 : Int) := by omega
  have hl1_rng : 0 ≤ l1 ∧ l1 < (2 ^ 256 : Int) :=
    ⟨Int.emod_nonneg s1 (by decide), Int.emod_lt_of_pos s1 (by decide)⟩
  have hs1_split : (2 ^ 256 : Int) * q1 + l1 = s1 := Int.mul_ediv_add_emod s1 (2 ^ 256 : Int)
  have hq1_rng : -1 ≤ q1 ∧ q1 ≤ 1 := by omega
  have hs2_rng : 0 ≤ l1 + q1 * (K : Int) ∧ l1 + q1 * (K : Int) < (2 ^ 256 : Int) := by
    rcases (by omega : q1 = -1 ∨ q1 = 0 ∨ q1 = 1) with hq | hq | hq
    · rw [hq] at hs1_split ⊢
      omega
    · rw [hq] at hs1_split ⊢
      omega
    · rw [hq] at hs1_split ⊢
      omega
  have hmod : (l1 + q1 * (K : Int)) % (M : Int) = s % (M : Int) := by
    have hMK_i : (2 ^ 256 : Int) - (K : Int) = (M : Int) := by omega
    have hdiff : s - (l1 + q1 * (K : Int)) = (q0 + q1) * (M : Int) := by
      have h1 : s - s1 = q0 * (M : Int) := by
        have : s - s1 = q0 * ((2 ^ 256 : Int) - (K : Int)) := by grind
        rw [this, hMK_i]
      have h2 : s1 - (l1 + q1 * (K : Int)) = q1 * (M : Int) := by
        have : s1 - (l1 + q1 * (K : Int)) = q1 * ((2 ^ 256 : Int) - (K : Int)) := by grind
        rw [this, hMK_i]
      grind
    have hrew : s = (l1 + q1 * (K : Int)) + (q0 + q1) * (M : Int) := by omega
    conv =>
      rhs
      rw [hrew]
    rw [Int.add_mul_emod_self_right]
  exact ⟨hq0_rng, hq1_rng, hs2_rng, hmod⟩

theorem sgUpdateDeP_spec {u v : Int} {d e : Nat} (hd : d < 2 ^ 256) (he : e < 2 ^ 256)
    (huv : u.natAbs + v.natAbs ≤ 2 ^ 30) :
    0 ≤ sgUpdateDe2Fold p256Delta u v d e ∧
    sgUpdateDe2Fold p256Delta u v d e < (2 ^ 256 : Int) ∧
    sgUpdateDe2Fold p256Delta u v d e % (p256 : Int) =
      (u * (d : Int) + v * (e : Int)) % (p256 : Int) := by
  have h := sgUpdateDe2Fold_spec p256_add_delta (by decide : 0 < p256Delta) p256Delta_lt_pow224
    hd he huv
  exact ⟨h.2.2.1.1, h.2.2.1.2, h.2.2.2⟩

theorem sgUpdateDeN_spec {u v : Int} {d e : Nat} (hd : d < 2 ^ 256) (he : e < 2 ^ 256)
    (huv : u.natAbs + v.natAbs ≤ 2 ^ 30) :
    0 ≤ sgUpdateDe2Fold kN u v d e ∧
    sgUpdateDe2Fold kN u v d e < (2 ^ 256 : Int) ∧
    sgUpdateDe2Fold kN u v d e % (n256 : Int) = (u * (d : Int) + v * (e : Int)) % (n256 : Int) := by
  have h := sgUpdateDe2Fold_spec n256_add_kN kN_pos kN_lt_pow224 hd he huv
  exact ⟨h.2.2.1.1, h.2.2.1.2, h.2.2.2⟩

/-- **`sg_limb0` Exact Congruence mod `2^32` (`p256_multi_common.inc:1665-1692`):**
When `2^30 ∣ (s0 * f + s1 * g)`, the low 32 bits of `(s0 * f + s1 * g) / 2^30` depend only on
the low 64 bits (limbs 0 and 1) of `f` and `g`. -/
theorem sgLimb0_mod_pow32 (s0 s1 f g : Int) (hdvd : (2 ^ 30 : Int) ∣ s0 * f + s1 * g) :
    ((s0 * f + s1 * g).ediv (2 ^ 30 : Int)).emod (2 ^ 32 : Int) =
      ((s0 * f.emod (2 ^ 64 : Int) + s1 * g.emod (2 ^ 64 : Int)).ediv (2 ^ 30 : Int)).emod
        (2 ^ 32 : Int) := by
  have hf := Int.mul_ediv_add_emod f (2 ^ 64 : Int)
  have hg := Int.mul_ediv_add_emod g (2 ^ 64 : Int)
  have h64 : (2 ^ 64 : Int) = (2 ^ 30 : Int) * (2 ^ 34 : Int) := by decide
  have h34 : (2 ^ 34 : Int) = (2 ^ 32 : Int) * 4 := by decide
  let q := s0 * f.ediv (2 ^ 64 : Int) + s1 * g.ediv (2 ^ 64 : Int)
  let lo := s0 * f.emod (2 ^ 64 : Int) + s1 * g.emod (2 ^ 64 : Int)
  have hsplit : s0 * f + s1 * g = lo + (2 ^ 30 : Int) * (q * (2 ^ 34 : Int)) := by
    have h1 : s0 * f + s1 * g = lo + (2 ^ 64 : Int) * q := by
      dsimp only [q, lo]
      change s0 * f + s1 * g =
        s0 * (f % 2 ^ 64) + s1 * (g % 2 ^ 64) + 2 ^ 64 * (s0 * (f / 2 ^ 64) + s1 * (g / 2 ^ 64))
      grind
    rw [h1, h64]
    grind
  rcases hdvd with ⟨k, hk⟩
  have hlo_div : lo = (2 ^ 30 : Int) * (k - q * (2 ^ 34 : Int)) := by grind
  have h1 : (s0 * f + s1 * g).ediv (2 ^ 30 : Int) = k := by
    rw [hk]
    exact Int.mul_ediv_cancel_left k (by decide : (2 ^ 30 : Int) ≠ 0)
  have h2 : lo.ediv (2 ^ 30 : Int) = k - q * (2 ^ 34 : Int) := by
    rw [hlo_div]
    exact Int.mul_ediv_cancel_left _ (by decide : (2 ^ 30 : Int) ≠ 0)
  rw [h1, h2]
  have hrew : k = (k - q * (2 ^ 34 : Int)) + (q * 4) * (2 ^ 32 : Int) := by
    rw [h34]
    grind
  conv =>
    lhs
    rw [hrew]
  exact Int.add_mul_emod_self_right _ _ _

/-- Batch Bézout scaling invariant step for `sgUpdateDe2Fold` (`M + K = 2^256`). -/
theorem safegcd_batch_invariant_step {M K : Nat} (hMK : M + K = 2 ^ 256)
    (hK0 : 0 < K) (hK : K < 2 ^ 224)
    (u v f g f' z e0 : Int) (d e : Nat) (s k : Nat)
    (hd : d < 2 ^ 256) (he : e < 2 ^ 256) (huv : u.natAbs + v.natAbs ≤ 2 ^ 30)
    (hdz : ((d : Int) * z) % (M : Int) = ((2 ^ s : Int) * e0 * f) % (M : Int))
    (hez : ((e : Int) * z) % (M : Int) = ((2 ^ s : Int) * e0 * g) % (M : Int))
    (hfg : (2 ^ k : Int) * f' = u * f + v * g) :
    (sgUpdateDe2Fold K u v d e * z) % (M : Int) =
      ((2 ^ (s + k) : Int) * e0 * f') % (M : Int) := by
  have hmod := (sgUpdateDe2Fold_spec hMK hK0 hK hd he huv).2.2.2
  rw [Int.mul_emod, hmod, ← Int.mul_emod, Int.add_mul,
    Int.mul_assoc, Int.mul_assoc, Int.add_emod, Int.mul_emod u, Int.mul_emod v,
    hdz, hez, ← Int.mul_emod u, ← Int.mul_emod v, ← Int.add_emod]
  congr 1
  rw [Int.pow_add]
  grind

/-! ## 4. Firmware SafeGCD Constants, Direct `ZZ⁻¹` & ECDSA Scalar `s` Identities (§2.5) -/

/-- Firmware `const_e0_sg_p_zz` (`2⁻³⁴⁴ mod p256`, `p256_multi_tables.inc:13`). -/
def constE0SgPZz : Nat :=
  0xfffffdff00000500fffffc000000010000000400fffffb0000000500000001ff

/-- Firmware `const_e0_sg_n` / `const_e0_n_r` (`2⁻³⁴⁴ mod n256`, `p256_multi_tables.inc:20`). -/
def constE0SgN : Nat :=
  0xf12b97d14b91868ffab3d0d1c6ddfaaa0cd14506b198f2a481f6a99bd3cc96fd

/-- Firmware `const_e0_n_r2` (`2⁻⁶⁰⁰ * R² mod n256`, `p256_1core_tables.inc:45`). -/
def constE0NR2 : Nat :=
  0x74d2e4cc5cf5c621a3c688ded10c5bede21db2185a802ab51598af7d27e83f73

theorem constE0SgPZz_spec :
    constE0SgPZz < p256 ∧ (2 ^ 344 * constE0SgPZz) % p256 = 1 := by
  refine ⟨by decide, ?_⟩
  rw [show (344 : Nat) = 256 + 88 from rfl, Nat.pow_add, Nat.mul_assoc,
    Nat.mul_mod, show 2 ^ 256 % p256 = p256Delta by decide]
  decide

theorem constE0SgN_spec :
    constE0SgN < n256 ∧ (2 ^ 344 * constE0SgN) % n256 = 1 := by
  refine ⟨by decide, ?_⟩
  rw [show (344 : Nat) = 256 + 88 from rfl, Nat.pow_add, Nat.mul_assoc,
    Nat.mul_mod, show 2 ^ 256 % n256 = kN by decide]
  decide

theorem constE0NR2_spec :
    constE0NR2 < n256 ∧ (2 ^ 600 * constE0NR2) % n256 = n256R2 := by
  refine ⟨by decide, ?_⟩
  rw [show (600 : Nat) = 256 + 256 + 88 from rfl, Nat.pow_add, Nat.pow_add, Nat.mul_assoc,
    Nat.mul_mod, n256R2_mod_eq]
  decide

private theorem mul_mod_l (a b m : Nat) : (a % m * b) % m = (a * b) % m := by
  rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]

private theorem mul_mod_r (a b m : Nat) : (a * (b % m)) % m = (a * b) % m := by
  rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]

private theorem int_emod_mul_l (a b m : Int) : (a.emod m * b) % m = (a * b) % m := by
  change ((a % m) * b) % m = (a * b) % m
  rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod]

/-- General 600-step SafeGCD modular scaling identity for any odd modulus `M`. -/
theorem divstep2_600_mod_identity {M g e0 target : Nat}
    (hM_odd : M % 2 = 1) (hscale : (2 ^ safeGcdSteps600 * e0) % M = target % M)
    {dk fk gk : Int} {mat : DivstepMat}
    (hiter : divstep2Iter safeGcdSteps600 1 (M : Int) (g : Int) = (dk, fk, gk, mat))
    (hfk : fk = 1 ∨ fk = -1) :
    (fk * mat.v * (e0 : Int) * (g : Int)) % (M : Int) = (target : Int) % (M : Int) := by
  generalize safeGcdSteps600 = N at hscale hiter ⊢
  have hinv := divstep2_iter_invariant N 1 (M : Int) (g : Int) (by omega)
  rw [hiter] at hinv
  have happ : mat.u * (M : Int) + mat.v * (g : Int) = (2 ^ N : Int) * fk := by
    have := hinv.2.2
    simp only [DivstepMat.apply, Prod.mk.injEq] at this
    exact this.1
  have hfk2 : fk * fk = 1 := by rcases hfk with rfl | rfl <;> rfl
  have hscaleI : ((2 ^ N : Int) * (e0 : Int)) % (M : Int) = (target : Int) % (M : Int) := by
    exact_mod_cast hscale
  have hmul : fk * mat.v * (e0 : Int) * (g : Int) + fk * mat.u * (e0 : Int) * (M : Int) =
      (2 ^ N : Int) * (e0 : Int) := by
    calc fk * mat.v * (e0 : Int) * (g : Int) + fk * mat.u * (e0 : Int) * (M : Int)
        = fk * (e0 : Int) * (mat.u * (M : Int) + mat.v * (g : Int)) := by grind
      _ = fk * (e0 : Int) * ((2 ^ N : Int) * fk) := by rw [happ]
      _ = (fk * fk) * ((2 ^ N : Int) * (e0 : Int)) := by grind
      _ = (2 ^ N : Int) * (e0 : Int) := by rw [hfk2, Int.one_mul]
  rw [← Int.add_mul_emod_self_right _ (fk * mat.u * (e0 : Int)) (M : Int), hmul, hscaleI]

/-- **Headline Theorem (Direct `ZZ⁻¹` Mod `p256` & Single-`fe_mul` Affine `x`, §2.5):**
Running 600-step SafeGCD on `ZZ_mont = toMont ZZ` with `e0 = constE0SgPZz = 2⁻³⁴⁴ mod p256`
unconditionally converges (`fk ∈ {-1, 1}, gk = 0`) and yields normal-domain `dOut = ZZ⁻¹ mod p256`
directly, so ONE single `montMul (toMont X) dOut` computes affine `x = X * ZZ⁻¹ mod p256`. -/
theorem safegcd_600_direct_zz_inv (X ZZ : Nat) (hZZ : ZZ % p256 ≠ 0) :
    ∀ dk fk gk mat,
      divstep2Iter safeGcdSteps600 1 (p256 : Int) ((toMont ZZ : Nat) : Int) = (dk, fk, gk, mat) →
      let dOut : Nat := ((fk * mat.v * (constE0SgPZz : Int)).emod (p256 : Int)).toNat
      (fk = 1 ∨ fk = -1) ∧ gk = 0 ∧
      dOut < p256 ∧
      (ZZ * dOut) % p256 = 1 ∧
      montMul (toMont X) dOut = (X * dOut) % p256 := by
  intro dk fk gk mat hiter
  have hZZm_nz : toMont ZZ % p256 ≠ 0 := by
    intro h0
    unfold toMont at h0
    rw [Nat.mod_mod] at h0
    have hmul : (ZZ * p256R * p256RInv) % p256 = 0 := by
      rw [Nat.mul_mod, h0, Nat.zero_mul, Nat.zero_mod]
    rw [Nat.mul_assoc, Nat.mul_mod, p256R_mul_RInv, Nat.mul_one, Nat.mod_mod] at hmul
    exact hZZ hmul
  have htm_mod : toMont ZZ % p256 = toMont ZZ := Nat.mod_eq_of_lt (Nat.mod_lt _ p256_pos)
  have hconv := divstep2_600_converges_p256 (toMont ZZ) hZZm_nz dk fk gk mat
    (htm_mod.symm ▸ hiter)
  have hscale : (2 ^ safeGcdSteps600 * constE0SgPZz) % p256 = p256R % p256 := by
    unfold safeGcdSteps600 p256R
    rw [show (600 : Nat) = 256 + 344 from rfl, Nat.pow_add, Nat.mul_assoc,
      Nat.mul_mod, constE0SgPZz_spec.2, Nat.mul_one, Nat.mod_mod]
  have hid := divstep2_600_mod_identity p256_odd hscale hiter hconv.1
  let dOut : Nat := ((fk * mat.v * (constE0SgPZz : Int)).emod (p256 : Int)).toNat
  have hd_nn : 0 ≤ (fk * mat.v * (constE0SgPZz : Int)).emod (p256 : Int) :=
    Int.emod_nonneg _ (by decide)
  have hd_ltI : (fk * mat.v * (constE0SgPZz : Int)).emod (p256 : Int) < (p256 : Int) :=
    Int.emod_lt_of_pos _ (by decide)
  have hd_cast : (dOut : Int) = (fk * mat.v * (constE0SgPZz : Int)).emod (p256 : Int) :=
    Int.toNat_of_nonneg hd_nn
  have hd_lt : dOut < p256 := by omega
  have hinv_mont : (p256R * (ZZ * dOut % p256)) % p256 = p256R % p256 := by
    have hI : ((dOut : Int) * ((toMont ZZ : Nat) : Int)) % (p256 : Int) =
        (p256R : Int) % (p256 : Int) := by
      rw [hd_cast, int_emod_mul_l]
      exact hid
    have hN : (dOut * toMont ZZ) % p256 = p256R % p256 := by exact_mod_cast hI
    rw [mul_mod_r]
    have hrew : (p256R * (ZZ * dOut)) % p256 = (dOut * toMont ZZ) % p256 := by
      unfold toMont
      rw [mul_mod_r]
      congr 1
      rw [Nat.mul_comm dOut, Nat.mul_assoc ZZ p256R dOut, Nat.mul_comm p256R dOut,
        Nat.mul_comm p256R (ZZ * dOut), Nat.mul_assoc ZZ dOut p256R]
    rw [hrew, hN]
  have hzz_inv : (ZZ * dOut) % p256 = 1 := by
    have hcancel := mont_cancel_mod hinv_mont p256R_mul_RInv (Nat.mod_lt _ p256_pos)
    simpa [p256R_mul_RInv] using hcancel
  have haff : montMul (toMont X) dOut = (X * dOut) % p256 := by
    unfold montMul LeanQbe.T.Examples.FiatCrypto.P256.P256AddSubMath.p256MontMul toMont
    rw [Nat.mul_assoc (X * p256R % p256), mul_mod_l, ← Nat.mul_assoc,
      show X * p256R * dOut * p256RInv = (X * dOut) * (p256R * p256RInv) by
        rw [Nat.mul_right_comm X p256R dOut, Nat.mul_assoc],
      Nat.mul_mod, p256R_mul_RInv, Nat.mul_one, Nat.mod_mod]
  exact ⟨hconv.1, hconv.2, hd_lt, hzz_inv, haff⟩

/-- **Headline Theorem (ECDSA 4-Core & 3-Core Scalar-`s` Pipeline Mod `n256`, §2.5):**
Running 600-step SafeGCD on `k` (`1 ≤ k < n256`) with `constE0SgN = 2⁻³⁴⁴ mod n256` yields
`kInvM = k⁻¹ * R mod n256`, and BOTH the 4-core C2 and 3-core C2 pipelines produce exact
`s = ((z + r * d) * k⁻¹) mod n256`. -/
theorem safegcd_600_ecdsa_s_multicore (k z r d : Nat) (hk : 0 < k) (hk_lt : k < n256) :
    ∀ dk fk gk mat,
      divstep2Iter safeGcdSteps600 1 (n256 : Int) (k : Int) = (dk, fk, gk, mat) →
      let kInvM : Nat := ((fk * mat.v * (constE0SgN : Int)).emod (n256 : Int)).toNat
      let dM := ordMontMul d n256R2
      let s4c := (ordMontMul z kInvM + ordMontMul r (ordMontMul dM kInvM)) % n256
      let s3c := ordMontMul ((z + ordMontMul r dM) % n256) kInvM
      (fk = 1 ∨ fk = -1) ∧ gk = 0 ∧
      (k * ordFromMont kInvM) % n256 = 1 ∧
      s4c = ((z + r * d) * ordFromMont kInvM) % n256 ∧
      s3c = ((z + r * d) * ordFromMont kInvM) % n256 := by
  intro dk fk gk mat hiter
  have hk_nz : k % n256 ≠ 0 := by
    rw [Nat.mod_eq_of_lt hk_lt]
    omega
  have hconv := divstep2_600_converges_n256 k hk_nz dk fk gk mat
    ((Nat.mod_eq_of_lt hk_lt).symm ▸ hiter)
  have hscale : (2 ^ safeGcdSteps600 * constE0SgN) % n256 = 2 ^ 256 % n256 := by
    unfold safeGcdSteps600
    rw [show (600 : Nat) = 256 + 344 from rfl, Nat.pow_add, Nat.mul_assoc,
      Nat.mul_mod, constE0SgN_spec.2, Nat.mul_one, Nat.mod_mod]
  have hid := divstep2_600_mod_identity n256_odd hscale hiter hconv.1
  let kInvM : Nat := ((fk * mat.v * (constE0SgN : Int)).emod (n256 : Int)).toNat
  have hk_nn : 0 ≤ (fk * mat.v * (constE0SgN : Int)).emod (n256 : Int) :=
    Int.emod_nonneg _ (by decide)
  have hk_cast : (kInvM : Int) = (fk * mat.v * (constE0SgN : Int)).emod (n256 : Int) :=
    Int.toNat_of_nonneg hk_nn
  have hkm_eq : (k * kInvM) % n256 = 2 ^ 256 % n256 := by
    have hI : ((kInvM : Int) * (k : Int)) % (n256 : Int) = (2 ^ 256 : Int) % (n256 : Int) := by
      rw [hk_cast, int_emod_mul_l]
      exact hid
    have hN : (kInvM * k) % n256 = 2 ^ 256 % n256 := by exact_mod_cast hI
    rwa [Nat.mul_comm] at hN
  have hkinv : (k * ordFromMont kInvM) % n256 = 1 := by
    unfold ordFromMont
    rw [mul_mod_r, ← Nat.mul_assoc, ← mul_mod_l (k * kInvM), hkm_eq, mul_mod_l, n256R_mul_RInv_mod]
  have hdM : ordMontMul d n256R2 = ordToMont d := by
    unfold ordMontMul ordToMont
    rw [← n256R2_mod_eq, ← mul_mod_l (d * _), mul_mod_r d, mul_mod_l,
      show d * (2 ^ 256 * 2 ^ 256) * n256RInv = (d * 2 ^ 256) * (2 ^ 256 * n256RInv) by
        rw [← Nat.mul_assoc d, Nat.mul_assoc (d * 2 ^ 256)],
      Nat.mul_mod, n256R_mul_RInv_mod, Nat.mul_one, Nat.mod_mod]
  have h4c : (ordMontMul z kInvM + ordMontMul r (ordMontMul (ordMontMul d n256R2) kInvM)) % n256 =
      ((z + r * d) * ordFromMont kInvM) % n256 := by
    rw [hdM]
    unfold ordMontMul ordToMont ordFromMont
    have ht1 : (z * kInvM * n256RInv) % n256 = (z * (kInvM * n256RInv % n256)) % n256 := by
      rw [mul_mod_r, Nat.mul_assoc]
    have ht2 : (r * (d * 2 ^ 256 % n256 * kInvM * n256RInv % n256) * n256RInv) % n256 =
        (r * d * (kInvM * n256RInv % n256)) % n256 := by
      have h_in : (d * 2 ^ 256 % n256 * kInvM * n256RInv) % n256 =
          (d * 2 ^ 256 * kInvM * n256RInv) % n256 := by
        rw [Nat.mul_assoc (d * 2 ^ 256 % n256), mul_mod_l, ← Nat.mul_assoc]
      rw [h_in, mul_mod_r (r * d), ← mul_mod_l (r * _), mul_mod_r r, mul_mod_l,
        show r * (d * 2 ^ 256 * kInvM * n256RInv) * n256RInv =
          (r * d * (kInvM * n256RInv)) * (2 ^ 256 * n256RInv) by
          generalize (2 ^ 256 : Nat) = R
          generalize n256RInv = RI
          ac_rfl,
        Nat.mul_mod, n256R_mul_RInv_mod, Nat.mul_one, Nat.mod_mod]
    rw [Nat.add_mod, ht1, ht2, Nat.mod_mod, Nat.mod_mod, ← Nat.add_mod, ← Nat.add_mul]
  have h3c : ordMontMul ((z + ordMontMul r (ordMontMul d n256R2)) % n256) kInvM =
      ((z + r * d) * ordFromMont kInvM) % n256 := by
    rw [hdM]
    unfold ordMontMul ordToMont ordFromMont
    have hrd : (r * (d * 2 ^ 256 % n256) * n256RInv) % n256 = (r * d) % n256 := by
      rw [← mul_mod_l (r * _), mul_mod_r r, mul_mod_l,
        show r * (d * 2 ^ 256) * n256RInv = (r * d) * (2 ^ 256 * n256RInv) by
          rw [← Nat.mul_assoc r d, Nat.mul_assoc (r * d)],
        Nat.mul_mod, n256R_mul_RInv_mod, Nat.mul_one, Nat.mod_mod]
    rw [hrd, Nat.add_mod_mod, ← mul_mod_l (_ * kInvM), mul_mod_l (z + r * d), mul_mod_l,
      mul_mod_r (z + r * d), Nat.mul_assoc]
  exact ⟨hconv.1, hconv.2, hkinv, h4c, h3c⟩

/-- **Headline Theorem (ECDSA 1-Core `xyzz_ecdsa` Scalar-`s` Pipeline Mod `n256`, §2.5):**
Running 600-step SafeGCD on `k` with `constE0NR2 = 2⁻⁶⁰⁰ * R² mod n256` yields
`kInvR2 = k⁻¹ * R² mod n256`; combining with `U = ((z + r * d) * R⁻¹) mod n256` via one
`ordMontMul` yields exact `s = ((z + r * d) * k⁻¹) mod n256`. -/
theorem safegcd_600_ecdsa_s_1core (k z r d : Nat) (hk : 0 < k) (hk_lt : k < n256) :
    ∀ dk fk gk mat,
      divstep2Iter safeGcdSteps600 1 (n256 : Int) (k : Int) = (dk, fk, gk, mat) →
      let kInvR2 : Nat := ((fk * mat.v * (constE0NR2 : Int)).emod (n256 : Int)).toNat
      let kInv : Nat := ordFromMont (ordFromMont kInvR2)
      let u := ((z + r * d) * n256RInv) % n256
      (fk = 1 ∨ fk = -1) ∧ gk = 0 ∧
      (k * kInv) % n256 = 1 ∧
      ordMontMul kInvR2 u = ((z + r * d) * kInv) % n256 := by
  intro dk fk gk mat hiter
  have hk_nz : k % n256 ≠ 0 := by
    rw [Nat.mod_eq_of_lt hk_lt]
    omega
  have hconv := divstep2_600_converges_n256 k hk_nz dk fk gk mat
    ((Nat.mod_eq_of_lt hk_lt).symm ▸ hiter)
  have hscale : (2 ^ safeGcdSteps600 * constE0NR2) % n256 = n256R2 % n256 := by
    unfold safeGcdSteps600
    rw [constE0NR2_spec.2, Nat.mod_eq_of_lt n256R2_lt]
  have hid := divstep2_600_mod_identity n256_odd hscale hiter hconv.1
  let kInvR2 : Nat := ((fk * mat.v * (constE0NR2 : Int)).emod (n256 : Int)).toNat
  have hk_nn : 0 ≤ (fk * mat.v * (constE0NR2 : Int)).emod (n256 : Int) :=
    Int.emod_nonneg _ (by decide)
  have hk_cast : (kInvR2 : Int) = (fk * mat.v * (constE0NR2 : Int)).emod (n256 : Int) :=
    Int.toNat_of_nonneg hk_nn
  have hkr2_eq : (k * kInvR2) % n256 = (2 ^ 256 * 2 ^ 256) % n256 := by
    have hI : ((kInvR2 : Int) * (k : Int)) % (n256 : Int) = (n256R2 : Int) % (n256 : Int) := by
      rw [hk_cast, int_emod_mul_l]
      exact hid
    have hN : (kInvR2 * k) % n256 = n256R2 % n256 := by exact_mod_cast hI
    rw [Nat.mul_comm, hN, ← n256R2_mod_eq, Nat.mod_mod]
  have hkinv : (k * ordFromMont (ordFromMont kInvR2)) % n256 = 1 := by
    unfold ordFromMont
    rw [mul_mod_r k, ← mul_mod_r k (_ * n256RInv), mul_mod_l (kInvR2 * n256RInv), mul_mod_r k,
      show k * (kInvR2 * n256RInv * n256RInv) = (k * kInvR2) * (n256RInv * n256RInv) by
        rw [Nat.mul_assoc kInvR2, ← Nat.mul_assoc k kInvR2],
      ← mul_mod_l (k * kInvR2), hkr2_eq, mul_mod_l,
      show 2 ^ 256 * 2 ^ 256 * (n256RInv * n256RInv) =
        (2 ^ 256 * n256RInv) * (2 ^ 256 * n256RInv) by
        rw [Nat.mul_assoc (2 ^ 256), Nat.mul_left_comm (2 ^ 256) n256RInv, ← Nat.mul_assoc],
      Nat.mul_mod, n256R_mul_RInv_mod, Nat.mul_one, Nat.mod_eq_of_lt (by decide : 1 < n256)]
  have hs : ordMontMul kInvR2 (((z + r * d) * n256RInv) % n256) =
      ((z + r * d) * ordFromMont (ordFromMont kInvR2)) % n256 := by
    unfold ordMontMul ordFromMont
    rw [← mul_mod_l (kInvR2 * _), mul_mod_r kInvR2, mul_mod_l,
      mul_mod_r (z + r * d), ← mul_mod_r (z + r * d) (_ * n256RInv),
      mul_mod_l (kInvR2 * n256RInv), mul_mod_r (z + r * d)]
    congr 1
    rw [Nat.mul_comm kInvR2 ((z + r * d) * n256RInv), Nat.mul_assoc (z + r * d),
      Nat.mul_assoc (z + r * d), Nat.mul_comm n256RInv kInvR2, Nat.mul_assoc kInvR2]
  exact ⟨hconv.1, hconv.2, hkinv, hs⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256
