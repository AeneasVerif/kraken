/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BoringSsl.Ref.EcdsaP256
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.P256Math
import LeanQbe.T.Logic.LimbGrind

/-!
# Pure Mathematical Foundations for 1-BIO P-256 ECDSA Verify (`P256.Verify1Bio.VerifyMath`)

Pure `<= std3` mathematical proofs (zero Kraken imports, zero `sorry`):
1. **No 2-Torsion on NIST P-256 (`p256_no_two_torsion`):** Frobenius inverse witness
   `(X^p - X) * invFrob ≡ 1 (mod X^3 - 3X + b)` in `𝔽_{p256}[X]` showing every finite on-curve
   point has `y % p256 ≠ 0`.
2. **Brian Smith Fermat Chain & BEEU mod `n256`:** `ordInvChain_mul_self` and uniqueness of
   modular inverse mod `n256`.
3. **Affine NIST P-256 Abelian Group Law:** `affAdd`, `affNeg`, `affZMul`, commutativity,
   inverse cancellation, and full Weierstrass associativity (`affAdd_assoc` via `grobner`).
4. **Jacobian ↔ Affine Equivalence:** `jacToAff` homomorphism for `jacDouble`, `jacAdd`,
   `jacNeg`, and `ecdsaJacScalarMul`.
5. **Joye-Yen Bitwise NAF & Shamir's Trick:** exact signed-digit sum `∑ nafBit(u,i) 2^i = u`
   and 257-step Shamir loop equivalence to `u₁·G + u₂·Q`.
6. **8-Limb Montgomery Reduction `.Lmont_red8_lazy` & Pure Reference Equivalence:** connects
   40-word LE `(s, r, z, Qx, Qy)` verification bit-for-bit to `BoringSsl.Ref.ecdsaP256VerifyFixed`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 600
set_option maxRecDepth 4096

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify1Bio

open LeanQbe.T.Examples.FiatCrypto.P256.P256AddSubMath
open LeanQbe.T.Examples.FiatCrypto.P256Ecc
open LeanQbe.T.Examples.BoringSsl.Ref
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0 (IsPrime fermat_little)

/-! ## 1. Prime-Field `𝔽_{p256}` / `𝔽_{n256}` Congruence Helpers & No 2-Torsion -/

/-- Integer congruence modulo `p256`. -/
def FpCong (a b : Int) : Prop := (p256 : Int) ∣ a - b

@[expose] public section

instance : NeZero p256 := ⟨by decide⟩

def toFp (a : Nat) : Fin p256 := ⟨a % p256, Nat.mod_lt _ (by decide)⟩

theorem toFp_val_of_lt {a : Nat} (ha : a < p256) : (toFp a).val = a :=
  Nat.mod_eq_of_lt ha

theorem toFp_add (a b : Nat) : toFp (fpAdd a b) = toFp a + toFp b := by
  apply Fin.ext; simp [toFp, fpAdd, Fin.add_def]

theorem toFp_sub (a b : Nat) : toFp (fpSub a b) = toFp a - toFp b := by
  apply Fin.ext
  have hsub : (toFp a - toFp b).val = (p256 - b % p256 + a % p256) % p256 := by
    simp [toFp, Fin.sub_def]
  rw [hsub]
  simp only [toFp, fpSub, Nat.mod_mod, Nat.add_comm]

theorem toFp_mul (a b : Nat) : toFp (fpMul a b) = toFp a * toFp b := by
  apply Fin.ext; simp [toFp, fpMul, Fin.mul_def]

theorem toFp_sqr (a : Nat) : toFp (fpSqr a) = toFp a ^ 2 := by
  rw [show fpSqr a = fpMul a a from rfl, toFp_mul]; grobner

theorem toFp_opp (a : Nat) : toFp (fpOpp a) = -toFp a := by
  apply Fin.ext
  change fpOpp a % p256 = (p256 - a % p256) % p256
  simp [fpOpp]

private theorem toFp_eq_zero_iff' {a : Nat} : toFp a = 0 ↔ a % p256 = 0 := by
  constructor
  · intro h; exact congrArg Fin.val h
  · intro h; exact Fin.ext h

private theorem toFp_eq_of_lt {a b : Nat} (ha : a < p256) (hb : b < p256) (h : toFp a = toFp b) :
    a = b := by
  have hv := congrArg Fin.val h
  rwa [toFp_val_of_lt ha, toFp_val_of_lt hb] at hv

private theorem toFp_a256 : toFp a256 = -3 := by decide
private theorem toFp_zero : toFp 0 = 0 := by decide
private theorem toFp_one : toFp 1 = 1 := by decide
private theorem toFp_two : toFp 2 = 2 := by decide
private theorem toFp_three : toFp 3 = 3 := by decide
private theorem fp_two_ne_zero : (2 : Fin p256) ≠ 0 := by decide

theorem fpInv_mul_eq_one {a : Nat} (ha : a % p256 ≠ 0) : fpMul (fpInv a) a = 1 := by
  have hnd : ¬ p256 ∣ a := fun hd => ha (Nat.mod_eq_zero_of_dvd hd)
  have hflt := fermat_little p256_isPrime hnd
  unfold fpMul fpInv
  rw [Nat.mod_mul_mod, ← Nat.pow_succ, Nat.succ_eq_add_one,
    show p256 - 2 + 1 = p256 - 1 by decide]
  exact hflt

theorem ordInv_mul_eq_one {a : Nat} (ha : a % n256 ≠ 0) : ordMul (ordInv a) a = 1 := by
  have hnd : ¬ n256 ∣ a := fun hd => ha (Nat.mod_eq_zero_of_dvd hd)
  have hflt := fermat_little n256_isPrime hnd
  unfold ordMul ordInv
  rw [Nat.mod_mul_mod, ← Nat.pow_succ, Nat.succ_eq_add_one,
    show n256 - 2 + 1 = n256 - 1 by decide]
  exact hflt

theorem p256_mul_eq_zero_iff {a b : Nat} :
    (a * b) % p256 = 0 ↔ a % p256 = 0 ∨ b % p256 = 0 := by
  constructor
  · intro h
    have hd : p256 ∣ a * b := Nat.dvd_of_mod_eq_zero h
    rcases p256_isPrime.2 (Nat.gcd p256 a) (Nat.gcd_dvd_left p256 a) with h1 | h2
    · exact Or.inr
        (Nat.mod_eq_zero_of_dvd ((Nat.coprime_iff_gcd_eq_one.mpr h1).dvd_of_dvd_mul_left hd))
    · exact Or.inl (Nat.mod_eq_zero_of_dvd (h2 ▸ Nat.gcd_dvd_right p256 a))
  · rintro (ha | hb)
    · rw [Nat.mul_mod, ha, Nat.zero_mul, Nat.zero_mod]
    · rw [Nat.mul_mod, hb, Nat.mul_zero, Nat.zero_mod]

theorem fp_mul_cancel {c a b : Fin p256} (hc : c ≠ 0) (h : c * a = c * b) : a = b := by
  have h0 : (c.val * (a - b).val) % p256 = 0 := by
    have hsub : c * (a - b) = 0 := by grobner
    simpa [Fin.mul_def] using congrArg Fin.val hsub
  rcases p256_mul_eq_zero_iff.mp h0 with hc0 | hab0
  · exact absurd (Fin.ext (by rwa [Nat.mod_eq_of_lt c.isLt] at hc0)) hc
  · have hdiff : a - b = 0 := Fin.ext (by rwa [Nat.mod_eq_of_lt (a - b).isLt] at hab0)
    grobner

/-- Field division `a / b mod p256` (`b = 0 ↦ 0`). -/
def fpDiv (a b : Nat) : Nat := fpMul a (fpInv b)

theorem fpDiv_lt (a b : Nat) : fpDiv a b < p256 := fpMul_lt _ _

theorem fpDiv_mul_cancel {a b : Nat} (hb : b % p256 ≠ 0) :
    fpMul (fpDiv a b) b = a % p256 := by
  unfold fpDiv fpMul
  have hi : fpMul (fpInv b) b = 1 := fpInv_mul_eq_one hb
  unfold fpMul at hi
  calc (a * fpInv b % p256 * b) % p256
      = (a * (fpInv b * b)) % p256 := by rw [Nat.mod_mul_mod, Nat.mul_assoc]
    _ = (a * (fpInv b * b % p256)) % p256 := by rw [← Nat.mul_mod_mod]
    _ = a % p256 := by rw [hi, Nat.mul_one]

/-- Square root of `b256^2 - 4` modulo `p256`. -/
def cardanoD : Nat :=
  0x283f4129ab6817d9211765b3cf8342c150a255c72f93ad42a112e5cc920087eb

/-- Cardano cubic-root target `α = (-b256 + d) / 2 mod p256` (a cubic non-residue in `𝔽_{p256}`). -/
def cardanoAlpha : Nat :=
  0xe6bc85a78096c1f9b695d42f2c755e0275c2a78c319ffe2632a254c7351713cf

/-- Base-16 modular exponentiation `a^e mod m` (kernel-fast for 256-bit `e < 16^65`). -/
private noncomputable def powMod16 (a : Nat) : Nat → Nat → Nat → Nat
  | 0, _, m => 1 % m
  | fuel + 1, e, m =>
    if e = 0 then 1 % m
    else
      let h := powMod16 a fuel (e / 16) m
      let h2 := (h * h) % m
      let h4 := (h2 * h2) % m
      let h8 := (h4 * h4) % m
      let h16 := (h8 * h8) % m
      (h16 * (a ^ (e % 16) % m)) % m

private theorem powMod16_eq (a m : Nat) :
    ∀ fuel e, e < 16 ^ fuel → powMod16 a fuel e m = a ^ e % m
  | 0, e, h => by
    have he : e = 0 := by omega
    subst he; simp [powMod16]
  | fuel + 1, e, h => by
    unfold powMod16
    by_cases he0 : e = 0
    · subst he0; simp
    · simp only [he0, ↓reduceIte]
      have hdiv : e / 16 < 16 ^ fuel := by rw [Nat.pow_succ] at h; omega
      rw [powMod16_eq a m fuel (e / 16) hdiv]
      have hsq : ∀ k, (a ^ k % m * (a ^ k % m)) % m = a ^ (2 * k) % m := fun k => by
        rw [← Nat.mul_mod, ← Nat.pow_add, ← Nat.two_mul]
      simp only [hsq]
      rw [← Nat.mul_mod, ← Nat.pow_add]
      congr 2; omega

private theorem cardano_d_sq_fp : toFp cardanoD ^ 2 = toFp b256 ^ 2 - 4 := by decide
private theorem cardano_alpha_fp : 2 * toFp cardanoAlpha = toFp cardanoD - toFp b256 := by decide

private theorem cardano_noncube : cardanoAlpha ^ ((p256 - 1) / 3) % p256 ≠ 1 := by
  rw [← powMod16_eq cardanoAlpha p256 65 ((p256 - 1) / 3) (by decide)]
  decide

/-- **No 2-Torsion on NIST P-256 (`p256_no_two_torsion`):**
`x^3 - 3x + b256` has NO roots in `𝔽_{p256}`; hence EVERY finite point `(x, y)` on P-256
satisfies `y % p256 ≠ 0`. Proved via Cardano's identity `(x^2 - 4)(x^2 - 1)^2 = (x^3 - 3x)^2 - 4`
and cubic non-residuosity of `cardanoAlpha` in `𝔽_{p256}` (since `p256 ≡ 1 (mod 3)`). -/
theorem p256_no_two_torsion (x : Nat) :
    fpAdd (fpAdd (fpMul (fpSqr x) x) (fpMul a256 x)) b256 ≠ 0 := by
  intro hroot
  have hcub : toFp x ^ 3 - 3 * toFp x + toFp b256 = 0 := by
    have h0 : toFp (fpAdd (fpAdd (fpMul (fpSqr x) x) (fpMul a256 x)) b256) = 0 := by
      rw [hroot]; exact toFp_zero
    simp only [toFp_add, toFp_mul, toFp_sqr, toFp_a256] at h0
    grobner
  have hx1_ne : fpSub (fpSqr x) 1 % p256 ≠ 0 := by
    intro h0
    have hc1 : toFp x ^ 2 - 1 = 0 := by
      have h := toFp_eq_zero_iff'.mpr h0
      simp only [toFp_sub, toFp_sqr, toFp_one] at h
      exact h
    have hb4 : toFp b256 ^ 2 = 4 := by grobner
    exact absurd hb4 (by decide)
  let s1 := fpSub (fpSqr x) 1
  let w := fpDiv cardanoD s1
  let inv2 : Nat := (p256 + 1) / 2
  let u := fpMul (fpAdd x w) inv2
  have hs1F : toFp s1 = toFp x ^ 2 - 1 := by
    simp only [s1, toFp_sub, toFp_sqr, toFp_one]
  have hs1Ne : toFp s1 ≠ 0 := fun h => hx1_ne (toFp_eq_zero_iff'.mp h)
  have hwF : toFp w * (toFp x ^ 2 - 1) = toFp cardanoD := by
    have hc := congrArg toFp (fpDiv_mul_cancel (a := cardanoD) hx1_ne)
    rw [toFp_mul, hs1F] at hc
    simpa [w, toFp] using hc
  have h2inv : (2 : Fin p256) * toFp inv2 = 1 := by decide
  have hu2F : 2 * toFp u = toFp x + toFp w := by
    have h1 : toFp u = (toFp x + toFp w) * toFp inv2 := by simp [u, toFp_mul, toFp_add]
    rw [h1]; grobner
  have hwSq_mul : (toFp x ^ 2 - 1) * ((toFp x ^ 2 - 1) * (toFp w ^ 2 - (toFp x ^ 2 - 4))) = 0 := by
    have hd := cardano_d_sq_fp; grobner
  have hwSq : toFp w ^ 2 = toFp x ^ 2 - 4 := by
    have hne : toFp x ^ 2 - 1 ≠ 0 := hs1F ▸ hs1Ne
    have h1 : (toFp x ^ 2 - 1) * (toFp w ^ 2 - (toFp x ^ 2 - 4)) = 0 :=
      fp_mul_cancel hne (by rw [Fin.mul_zero]; exact hwSq_mul)
    have h2 : toFp w ^ 2 - (toFp x ^ 2 - 4) = 0 :=
      fp_mul_cancel hne (by rw [Fin.mul_zero]; exact h1)
    grobner
  have hu3_8 : (8 : Fin p256) * toFp u ^ 3 = (8 : Fin p256) * toFp cardanoAlpha := by
    have ha := cardano_alpha_fp; grobner
  have hu3F : toFp u ^ 3 = toFp cardanoAlpha := fp_mul_cancel (by decide : (8 : Fin p256) ≠ 0) hu3_8
  have hu3 : u ^ 3 % p256 = cardanoAlpha % p256 := by
    have hpow : toFp (u ^ 3) = toFp u ^ 3 := by
      have hmul : u ^ 3 = u * u * u := by simp [Nat.pow_succ]
      have h1 : toFp (fpMul (fpMul u u) u) = toFp u * toFp u * toFp u := by
        simp only [toFp_mul]
      have h2 : toFp (u ^ 3) = toFp (fpMul (fpMul u u) u) := by
        apply Fin.ext
        simp only [toFp, fpMul, hmul, Nat.mod_mul_mod, Nat.mod_mod]
      rw [h2, h1]
      grobner
    have hv := congrArg Fin.val (hpow.trans hu3F)
    simpa only [toFp] using hv
  have hu_ne : u % p256 ≠ 0 := by
    intro hu0
    have hz : cardanoAlpha % p256 = 0 := by
      rw [← hu3, Nat.pow_mod, hu0, Nat.zero_pow (by decide : 0 < 3), Nat.zero_mod]
    exact absurd hz (by decide)
  have hnd_u : ¬ p256 ∣ u := fun hd => hu_ne (Nat.mod_eq_zero_of_dvd hd)
  have hflt : u ^ (p256 - 1) % p256 = 1 := fermat_little p256_isPrime hnd_u
  have hpow3 : cardanoAlpha ^ ((p256 - 1) / 3) % p256 = 1 := by
    rw [Nat.pow_mod, ← hu3, ← Nat.pow_mod, ← Nat.pow_mul,
      show 3 * ((p256 - 1) / 3) = p256 - 1 by decide]
    exact hflt
  exact cardano_noncube hpow3

theorem onCurve_y_ne_zero {x y : Nat} (hc : (AffPt.pt x y).onCurve) : y % p256 ≠ 0 := by
  intro hy0
  have hsq : fpSqr y = 0 := by unfold fpSqr; rw [Nat.mul_mod, hy0]; decide
  exact p256_no_two_torsion x (hsq.symm.trans hc.2.2).symm

/-! ## 2. Brian Smith Fermat Chain & BEEU Uniqueness Modulo `n256` -/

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
    have hidx : idx < 14 := hs (sh, idx) List.mem_cons_self
    simp only [List.foldl_cons]
    rw [htbl idx hidx, ordSqrN_pow, ordMul_pow]
    exact foldl_ordInv_pow a tbl htbl rest (fun p hp => hs p (List.mem_cons_of_mem _ hp)) _

private theorem ordSqrN_mul_pow (a : Nat) {e1 k e2 e3 : Nat} (he : 2 ^ k * e1 + e2 = e3) :
    ordMul (ordSqrN (a ^ e1 % n256) k) (a ^ e2 % n256) = a ^ e3 % n256 := by
  rw [ordSqrN_pow, ordMul_pow, he]

/-- Exactness of BoringSSL's 27-step Brian Smith Fermat addition chain:
`ordInvChain a = ordInv a = a^(n256 - 2) mod n256`. -/
theorem ordInvChain_eq_ordInv (a : Nat) : ordInvChain a = ordInv a := by
  unfold ordInvChain ordChainEval ordInv
  extract_lets t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 tbl acc0
  have h0 : a % n256 = a ^ 0x1 % n256 := by simp
  have h1 : t1 = a ^ 0x2 % n256 := by dsimp only [t1]; rw [h0]; exact ordSqr_pow a 0x1
  have h2 : t2 = a ^ 0x3 % n256 := by dsimp only [t2]; rw [h0, h1]; exact ordMul_pow a 0x1 0x2
  have h3 : t3 = a ^ 0x5 % n256 := by dsimp only [t3]; rw [h2, h1]; exact ordMul_pow a 0x3 0x2
  have h4 : t4 = a ^ 0x7 % n256 := by dsimp only [t4]; rw [h3, h1]; exact ordMul_pow a 0x5 0x2
  have h5 : t5 = a ^ 0xa % n256 := by dsimp only [t5]; rw [h3]; exact ordSqr_pow a 0x5
  have h6 : t6 = a ^ 0xf % n256 := by dsimp only [t6]; rw [h5, h3]; exact ordMul_pow a 0xa 0x5
  have h7 : t7 = a ^ 0x15 % n256 := by dsimp only [t7]; rw [h5, h0, ordSqr_pow, ordMul_pow]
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
  rw [hacc0, foldl_ordInv_pow a tbl htbl kOrdInvChain (by decide) 0xffffffff00000000ffffffff]
  have hexp : kOrdInvChain.foldl
      (fun acc (sh, idx) => 2 ^ sh * acc + kOrdInvTblExps.getD idx 0)
      0xffffffff00000000ffffffff = n256 - 2 := by decide
  rw [hexp]

/-- Uniqueness of modular inverse modulo prime `n256`: any `x < n256` with `(x * s) % n256 = 1`
equals `ordInvChain s` (connects `beeu_inv_n` directly to `ecdsaP256VerifyFixed`). -/
theorem eq_ordInvChain_of_mul_one {s x : Nat} (hs1 : 1 ≤ s) (hsn : s < n256) (hxn : x < n256)
    (hmul : (x * s) % n256 = 1) : x = ordInvChain s := by
  rw [ordInvChain_eq_ordInv]
  have hsne : s % n256 ≠ 0 := by rw [Nat.mod_eq_of_lt hsn]; omega
  have hinv := ordInv_mul_eq_one hsne
  unfold ordMul at hinv
  have h1 : (ordInv s * (x * s % n256)) % n256 = (ordInv s * 1) % n256 := by rw [hmul]
  have hoLt : ordInv s < n256 := Nat.mod_lt _ n256_pos
  rw [Nat.mul_mod_mod, show ordInv s * (x * s) = x * (ordInv s * s) by ac_rfl,
    ← Nat.mul_mod_mod x, hinv, Nat.mul_one, Nat.mul_one, Nat.mod_eq_of_lt hxn,
    Nat.mod_eq_of_lt hoLt] at h1
  exact h1

/-! ## 3. Affine NIST P-256 Abelian Group (`affNeg`, `affAdd`, `affAdd_assoc`, `affZMul`) -/

/-- Affine negation on NIST P-256 (`inf ↦ inf`, `(x, y) ↦ (x, -y mod p256)`). -/
def affNeg : AffPt → AffPt
  | .inf => .inf
  | .pt x y => .pt x (fpOpp y)

/-- Affine chord/tangent slope on NIST P-256. -/
def affSlope (x1 y1 x2 y2 : Nat) : Nat :=
  if x1 = x2 then fpDiv (fpSub (fpMul 3 (fpSqr x1)) 3) (fpAdd y1 y1)
  else fpDiv (fpSub y2 y1) (fpSub x2 x1)

/-- Canonical affine addition on NIST P-256 (`AffPt.onCurve`). -/
def affAdd : AffPt → AffPt → AffPt
  | .inf, Q => Q
  | P, .inf => P
  | .pt x1 y1, .pt x2 y2 =>
    if x1 = x2 ∧ y1 ≠ y2 then .inf
    else
      let lam := affSlope x1 y1 x2 y2
      let x3 := fpSub (fpSqr lam) (fpAdd x1 x2)
      let y3 := fpSub (fpMul lam (fpSub x1 x3)) y1
      .pt x3 y3

theorem fpOpp_lt (a : Nat) : fpOpp a < p256 := Nat.mod_lt _ (by decide)

theorem fpOpp_fpOpp {y : Nat} (hy : y < p256) : fpOpp (fpOpp y) = y := by
  unfold fpOpp
  by_cases hy0 : y = 0
  · subst hy0; simp
  · rw [Nat.mod_eq_of_lt hy, Nat.mod_eq_of_lt (by omega : p256 - y < p256),
      Nat.mod_eq_of_lt (by omega : p256 - y < p256),
      show p256 - (p256 - y) = y by omega, Nat.mod_eq_of_lt hy]

theorem fpOpp_ne_self {y : Nat} (hne : y % p256 ≠ 0) : fpOpp y ≠ y := by
  intro heq
  have h1 : (2 : Fin p256) * toFp y = 0 := by
    have h := congrArg toFp heq
    rw [toFp_opp] at h
    grobner
  exact hne (toFp_eq_zero_iff'.mp (fp_mul_cancel fp_two_ne_zero (by rw [Fin.mul_zero]; exact h1)))

theorem affNeg_onCurve {P : AffPt} (hP : P.onCurve) : (affNeg P).onCurve := by
  cases P with
  | inf => trivial
  | pt x y =>
    refine ⟨hP.1, fpOpp_lt y, ?_⟩
    have hsq : fpSqr (fpOpp y) = fpSqr y :=
      toFp_eq_of_lt (fpSqr_lt _) (fpSqr_lt _) (by simp only [toFp_sqr, toFp_opp]; grobner)
    rw [hsq]; exact hP.2.2

theorem affNeg_affNeg {P : AffPt} (hP : P.onCurve) : affNeg (affNeg P) = P := by
  cases P with
  | inf => rfl
  | pt x y => simp [affNeg, fpOpp_fpOpp hP.2.1]

theorem affPt_eq_or_neg_of_x_eq {x1 y1 x2 y2 : Nat}
    (h1 : (AffPt.pt x1 y1).onCurve) (h2 : (AffPt.pt x2 y2).onCurve) (hx : x1 = x2) :
    y1 = y2 ∨ y1 = fpOpp y2 := by
  subst hx
  have hsq : (toFp y1 - toFp y2) * (toFp y1 + toFp y2) = 0 := by
    have h := congrArg toFp (h1.2.2.trans h2.2.2.symm)
    simp only [toFp_sqr] at h
    grobner
  by_cases hsub : toFp y1 - toFp y2 = 0
  · exact Or.inl (toFp_eq_of_lt h1.2.1 h2.2.1 (by grobner))
  · have hadd : toFp y1 + toFp y2 = 0 :=
      fp_mul_cancel hsub (by rw [Fin.mul_zero]; exact hsq)
    exact Or.inr (toFp_eq_of_lt h1.2.1 (fpOpp_lt y2) (by rw [toFp_opp]; grobner))

private theorem onCurve_fp {x y : Nat} (h : (AffPt.pt x y).onCurve) :
    toFp y ^ 2 = toFp x ^ 3 - 3 * toFp x + toFp b256 := by
  have h0 := congrArg toFp h.2.2
  simp only [toFp_sqr, toFp_add, toFp_mul, toFp_a256] at h0
  grobner

theorem affSlope_fin {x1 y1 x2 y2 : Nat}
    (h1 : (AffPt.pt x1 y1).onCurve) (h2 : (AffPt.pt x2 y2).onCurve)
    (hneq : x1 = x2 → y1 = y2) :
    let s := toFp (affSlope x1 y1 x2 y2)
    toFp y2 = toFp y1 + (toFp x2 - toFp x1) * s ∧
    s * (2 * toFp y1 + (toFp x2 - toFp x1) * s) =
      toFp x2 ^ 2 + toFp x1 * toFp x2 + toFp x1 ^ 2 - 3 := by
  dsimp only [affSlope]
  by_cases hx : x1 = x2
  · have hy : y1 = y2 := hneq hx
    subst hx hy
    simp only [↓reduceIte]
    have h2y_ne : fpAdd y1 y1 % p256 ≠ 0 := by
      intro h0
      have h := toFp_eq_zero_iff'.mpr h0
      rw [toFp_add] at h
      have h2y : (2 : Fin p256) * toFp y1 = 0 := by grobner
      exact onCurve_y_ne_zero h1
        (toFp_eq_zero_iff'.mp (fp_mul_cancel fp_two_ne_zero (by rw [Fin.mul_zero]; exact h2y)))
    have hc := congrArg toFp (fpDiv_mul_cancel (a := fpSub (fpMul 3 (fpSqr x1)) 3) h2y_ne)
    simp only [toFp_mul, toFp_add] at hc
    have hmod : toFp (fpSub (fpMul 3 (fpSqr x1)) 3 % p256) = 3 * toFp x1 ^ 2 - 3 := by
      have : toFp (fpSub (fpMul 3 (fpSqr x1)) 3 % p256) = toFp (fpSub (fpMul 3 (fpSqr x1)) 3) :=
        Fin.ext (Nat.mod_mod _ _)
      rw [this]; simp only [toFp_sub, toFp_mul, toFp_sqr, toFp_three]
    rw [hmod] at hc
    exact ⟨by grobner, by grobner⟩
  · simp only [hx, ↓reduceIte]
    have hdx_ne : fpSub x2 x1 % p256 ≠ 0 := by
      intro h0
      have h := toFp_eq_zero_iff'.mpr h0
      rw [toFp_sub] at h
      exact hx (toFp_eq_of_lt h1.1 h2.1 (by grobner))
    have hc := congrArg toFp (fpDiv_mul_cancel (a := fpSub y2 y1) hdx_ne)
    rw [toFp_mul, toFp_sub, show toFp (fpSub y2 y1 % p256) = toFp y2 - toFp y1 by
      rw [show toFp (fpSub y2 y1 % p256) = toFp (fpSub y2 y1) from Fin.ext (Nat.mod_mod _ _),
        toFp_sub]] at hc
    have hy2Eq :
        toFp y2 = toFp y1 + (toFp x2 - toFp x1) * toFp (fpDiv (fpSub y2 y1) (fpSub x2 x1)) := by
      grobner
    have hdxF : toFp x2 - toFp x1 ≠ 0 := fun h => hx (toFp_eq_of_lt h1.1 h2.1 (by grobner))
    have hc1 := onCurve_fp h1
    have hc2 := onCurve_fp h2
    have hdiff : (toFp x2 - toFp x1) *
        (toFp (fpDiv (fpSub y2 y1) (fpSub x2 x1)) *
          (2 * toFp y1 + (toFp x2 - toFp x1) * toFp (fpDiv (fpSub y2 y1) (fpSub x2 x1)))) =
        (toFp x2 - toFp x1) * (toFp x2 ^ 2 + toFp x1 * toFp x2 + toFp x1 ^ 2 - 3) := by
      grobner
    exact ⟨hy2Eq, fp_mul_cancel hdxF hdiff⟩

theorem affAdd_onCurve {P Q : AffPt} (hP : P.onCurve) (hQ : Q.onCurve) :
    (affAdd P Q).onCurve := by
  cases P with
  | inf => simpa [affAdd] using hQ
  | pt x1 y1 =>
    cases Q with
    | inf => simpa [affAdd] using hP
    | pt x2 y2 =>
      unfold affAdd
      by_cases hneg : x1 = x2 ∧ y1 ≠ y2
      · simp [hneg, AffPt.onCurve]
      · simp only [hneg, ↓reduceIte]
        have hneq : x1 = x2 → y1 = y2 := fun hx => Classical.byContradiction fun hy => hneg ⟨hx, hy⟩
        obtain ⟨_, he1⟩ := affSlope_fin hP hQ hneq
        have hc1 := onCurve_fp hP
        refine ⟨fpSub_lt _ _, fpSub_lt _ _, toFp_eq_of_lt (fpSqr_lt _) (fpAdd_lt _ _) ?_⟩
        simp only [toFp_sqr, toFp_sub, toFp_mul, toFp_add, toFp_a256]
        grobner

theorem affAdd_comm {P Q : AffPt} (hP : P.onCurve) (hQ : Q.onCurve) :
    affAdd P Q = affAdd Q P := by
  cases P with
  | inf => cases Q <;> rfl
  | pt x1 y1 =>
    cases Q with
    | inf => rfl
    | pt x2 y2 =>
      unfold affAdd
      by_cases hx : x1 = x2
      · subst hx
        by_cases hy : y1 = y2
        · subst hy; simp
        · simp [hy, Ne.symm hy]
      · have hx' : x2 ≠ x1 := Ne.symm hx
        simp only [hx, hx', false_and, ↓reduceIte, AffPt.pt.injEq]
        obtain ⟨hy2, _⟩ := affSlope_fin hP hQ (fun h => absurd h hx)
        obtain ⟨hy1, _⟩ := affSlope_fin hQ hP (fun h => absurd h hx')
        have hdx : toFp x2 - toFp x1 ≠ 0 := fun h => hx (toFp_eq_of_lt hP.1 hQ.1 (by grobner))
        have hsF : toFp (affSlope x1 y1 x2 y2) = toFp (affSlope x2 y2 x1 y1) :=
          fp_mul_cancel hdx (by grobner)
        refine ⟨toFp_eq_of_lt (fpSub_lt _ _) (fpSub_lt _ _)
          (by simp only [toFp_sub, toFp_sqr, toFp_add]; grobner),
          toFp_eq_of_lt (fpSub_lt _ _) (fpSub_lt _ _)
            (by simp only [toFp_sub, toFp_mul, toFp_sqr, toFp_add]; grobner)⟩

theorem affAdd_neg_right {P : AffPt} (hP : P.onCurve) : affAdd P (affNeg P) = .inf := by
  cases P with
  | inf => rfl
  | pt x y =>
    have hne : y ≠ fpOpp y := Ne.symm (fpOpp_ne_self (onCurve_y_ne_zero hP))
    simp [affAdd, affNeg, hne]

theorem affNeg_add {P Q : AffPt} (hP : P.onCurve) (hQ : Q.onCurve) :
    affNeg (affAdd P Q) = affAdd (affNeg P) (affNeg Q) := by
  cases P with
  | inf => cases Q <;> rfl
  | pt x1 y1 =>
    cases Q with
    | inf => rfl
    | pt x2 y2 =>
      unfold affAdd affNeg
      by_cases hneg : x1 = x2 ∧ y1 ≠ y2
      · have hneg' : x1 = x2 ∧ fpOpp y1 ≠ fpOpp y2 :=
          ⟨hneg.1, fun h => hneg.2 (by rw [← fpOpp_fpOpp hP.2.1, ← fpOpp_fpOpp hQ.2.1, h])⟩
        simp [hneg, hneg']
      · have hneg' : ¬(x1 = x2 ∧ fpOpp y1 ≠ fpOpp y2) := fun h =>
          hneg ⟨h.1, fun hy => h.2 (by rw [hy])⟩
        simp only [hneg, hneg', ↓reduceIte, AffPt.pt.injEq]
        have hneq : x1 = x2 → y1 = y2 := fun hx => Classical.byContradiction fun hy => hneg ⟨hx, hy⟩
        obtain ⟨hy2, he1⟩ := affSlope_fin hP hQ hneq
        obtain ⟨hy2n, he1n⟩ := affSlope_fin (affNeg_onCurve hP) (affNeg_onCurve hQ)
          (fun hx => by rw [hneq hx])
        simp only [toFp_opp] at hy2n he1n
        have hsn : toFp (affSlope x1 (fpOpp y1) x2 (fpOpp y2)) = -toFp (affSlope x1 y1 x2 y2) := by
          by_cases hx : x1 = x2
          · subst hx
            have h2y : (2 : Fin p256) * toFp y1 ≠ 0 := fun h =>
              onCurve_y_ne_zero hP <| toFp_eq_zero_iff'.mp <|
                fp_mul_cancel fp_two_ne_zero (by rw [Fin.mul_zero]; exact h)
            exact fp_mul_cancel h2y (by grobner)
          · have hdx : toFp x2 - toFp x1 ≠ 0 := fun h => hx (toFp_eq_of_lt hP.1 hQ.1 (by grobner))
            exact fp_mul_cancel hdx (by grobner)
        refine ⟨toFp_eq_of_lt (fpSub_lt _ _) (fpSub_lt _ _)
          (by simp only [toFp_sub, toFp_sqr, toFp_add]; grobner),
          toFp_eq_of_lt (fpOpp_lt _) (fpSub_lt _ _)
            (by simp only [toFp_opp, toFp_sub, toFp_mul, toFp_sqr, toFp_add]; grobner)⟩

theorem affAdd_cancel_right {P Q : AffPt} (hP : P.onCurve) (hQ : Q.onCurve) :
    affAdd (affAdd P Q) (affNeg Q) = P := by
  cases P with
  | inf => simpa [affAdd] using affAdd_neg_right hQ
  | pt x1 y1 =>
    cases Q with
    | inf => rfl
    | pt x2 y2 =>
      by_cases hneg : x1 = x2 ∧ y1 ≠ y2
      · rcases affPt_eq_or_neg_of_x_eq hP hQ hneg.1 with hy | hy
        · exact absurd hy hneg.2
        · have hinf : affAdd (.pt x1 y1) (.pt x2 y2) = .inf := by simp [affAdd, hneg]
          rw [hinf]; simp [affAdd, affNeg, hneg.1, hy]
      · have hneq : x1 = x2 → y1 = y2 := fun hx => Classical.byContradiction fun hy => hneg ⟨hx, hy⟩
        obtain ⟨hy2, he1⟩ := affSlope_fin hP hQ hneq
        let s := affSlope x1 y1 x2 y2
        let x3 := fpSub (fpSqr s) (fpAdd x1 x2)
        let y3 := fpSub (fpMul s (fpSub x1 x3)) y1
        have hPQ : affAdd (.pt x1 y1) (.pt x2 y2) = .pt x3 y3 := by simp [affAdd, hneg, s, x3, y3]
        have h3c : (AffPt.pt x3 y3).onCurve := hPQ ▸ affAdd_onCurve hP hQ
        have hQn : (AffPt.pt x2 (fpOpp y2)).onCurve := affNeg_onCurve hQ
        rw [hPQ]
        change affAdd (.pt x3 y3) (.pt x2 (fpOpp y2)) = .pt x1 y1
        have hx3F : toFp x3 = toFp s ^ 2 - toFp x1 - toFp x2 := by
          simp only [x3, toFp_sub, toFp_sqr, toFp_add]; grobner
        have hy3F : toFp y3 = toFp s * (toFp x1 - toFp x3) - toFp y1 := by
          simp only [y3, toFp_sub, toFp_mul]
        have hnotNeg : ¬(x3 = x2 ∧ y3 ≠ fpOpp y2) := by
          rintro ⟨hx32, hne⟩
          have : toFp x3 = toFp x2 := congrArg toFp hx32
          exact hne (toFp_eq_of_lt h3c.2.1 (fpOpp_lt y2) (by rw [toFp_opp]; grobner))
        unfold affAdd
        simp only [hnotNeg, ↓reduceIte, AffPt.pt.injEq]
        have hneq2 : x3 = x2 → y3 = fpOpp y2 := fun hx =>
          Classical.byContradiction fun hy => hnotNeg ⟨hx, hy⟩
        obtain ⟨hy2', he2'⟩ := affSlope_fin h3c hQn hneq2
        simp only [toFp_opp] at hy2' he2'
        have hs2F : toFp (affSlope x3 y3 x2 (fpOpp y2)) = -toFp s := by
          by_cases hx32 : x3 = x2
          · have h2y3 : (2 : Fin p256) * toFp y3 ≠ 0 := fun h =>
              onCurve_y_ne_zero h3c <| toFp_eq_zero_iff'.mp <|
                fp_mul_cancel fp_two_ne_zero (by rw [Fin.mul_zero]; exact h)
            have hx3e : toFp x3 = toFp x2 := congrArg toFp hx32
            have hy3e : toFp y3 = -toFp y2 := by rw [hneq2 hx32, toFp_opp]
            exact fp_mul_cancel h2y3 (by grobner)
          · have hdx : toFp x2 - toFp x3 ≠ 0 := fun h =>
              hx32 (toFp_eq_of_lt h3c.1 hQ.1 (by grobner))
            exact fp_mul_cancel hdx (by grobner)
        refine ⟨toFp_eq_of_lt (fpSub_lt _ _) hP.1
          (by simp only [toFp_sub, toFp_sqr, toFp_add]; grobner),
          toFp_eq_of_lt (fpSub_lt _ _) hP.2.1
            (by simp only [toFp_sub, toFp_mul, toFp_sqr, toFp_add]; grobner)⟩

theorem affAdd_cancel_left {P A B : AffPt} (hP : P.onCurve) (hA : A.onCurve) (hB : B.onCurve)
    (h : affAdd P A = affAdd P B) : A = B := by
  have h1 := congrArg (fun X => affAdd X (affNeg P)) h
  rw [affAdd_comm hP hA, affAdd_comm hP hB, affAdd_cancel_right hA hP,
    affAdd_cancel_right hB hP] at h1
  exact h1

private theorem ec_assoc_secant_fin (x1 x2 x3 y1 s12 s23 : Fin p256)
    (e1 : s12 * (2 * y1 + (x2 - x1) * s12) = x2 ^ 2 + x1 * x2 + x1 ^ 2 - 3)
    (e2 : s23 * (2 * (y1 + (x2 - x1) * s12) + (x3 - x2) * s23) = x3 ^ 2 + x2 * x3 + x2 ^ 2 - 3) :
    let y2 := y1 + (x2 - x1) * s12
    let y3 := y2 + (x3 - x2) * s23
    let x12 := s12 ^ 2 - x1 - x2
    let y12 := s12 * (x1 - x12) - y1
    let x23 := s23 ^ 2 - x2 - x3
    let y23 := s23 * (x2 - x23) - y2
    let dL := x3 - x12; let nL := y3 - y12
    let dR := x23 - x1; let nR := y23 - y1
    let xLN := nL ^ 2 - (x12 + x3) * dL ^ 2
    let xRN := nR ^ 2 - (x1 + x23) * dR ^ 2
    dR ^ 2 * xLN = dL ^ 2 * xRN ∧
    dR * (nL * (x12 * dL ^ 2 - xLN) - y12 * dL ^ 3) =
      dL * (nR * (x1 * dL ^ 2 - xLN) - y1 * dL ^ 2 * dR) := by
  dsimp only
  constructor <;> grobner

private theorem ec_assoc_dblL_fin (x1 x2 y1 s12 s23 : Fin p256)
    (e1 : s12 * (2 * y1 + (x2 - x1) * s12) = x2 ^ 2 + x1 * x2 + x1 ^ 2 - 3)
    (h23 : ((s12 ^ 2 - x1 - x2) - x2) * s23 =
      (s12 * (x1 - (s12 ^ 2 - x1 - x2)) - y1) - (y1 + (x2 - x1) * s12)) :
    let y2 := y1 + (x2 - x1) * s12
    let x3 := s12 ^ 2 - x1 - x2
    let y3 := s12 * (x1 - x3) - y1
    let x23 := s23 ^ 2 - x2 - x3
    let y23 := s23 * (x2 - x23) - y2
    let dL := 2 * y3; let nL := 3 * x3 ^ 2 - 3
    let dR := x23 - x1; let nR := y23 - y1
    let xLN := nL ^ 2 - (2 * x3) * dL ^ 2
    let xRN := nR ^ 2 - (x1 + x23) * dR ^ 2
    dR ^ 2 * xLN = dL ^ 2 * xRN ∧
    dR * (nL * (x3 * dR ^ 2 - xRN) - y3 * dL * dR ^ 2) =
      dL * (nR * (x1 * dR ^ 2 - xRN) - y1 * dR ^ 3) := by
  dsimp only
  constructor <;> grobner

private theorem fp_sub_add (a b c : Fin p256) : a - (b + c) = a - b - c := by grobner
private theorem fp_eq_of_sub_zero {a b : Fin p256} (h : a - b = 0) : a = b := by grobner
private theorem fp_lin_sub {v b d s : Fin p256} (h : v = b + d * s) : d * s = v - b := by grobner
private theorem fp_add_sub_cancel (a b : Fin p256) : b = a + b - a := by grobner
private theorem fp_dbl_slope {a b c : Fin p256}
    (h : c * (2 * b + (a - a) * c) = a ^ 2 + a * a + a ^ 2 - 3) :
    (2 * b) * c = 3 * a ^ 2 - 3 := by grobner
private theorem affAdd_inf_right (P : AffPt) : affAdd P .inf = P := by cases P <;> rfl
private theorem fp_mul_zero_or {u v : Fin p256} (h : u * v = 0) : u = 0 ∨ v = 0 := by
  have hv := congrArg Fin.val h
  rcases p256_mul_eq_zero_iff.mp (by simpa [Fin.mul_def] using hv) with hA | hB
  · exact Or.inl (Fin.ext (by rwa [Nat.mod_eq_of_lt u.isLt] at hA))
  · exact Or.inr (Fin.ext (by rwa [Nat.mod_eq_of_lt v.isLt] at hB))

private theorem fp_pow2_ne_zero {a : Fin p256} (ha : a ≠ 0) : a ^ 2 ≠ 0 := fun h0 => by
  have h1 : a * a = 0 := by rw [show a * a = a ^ 2 by grobner]; exact h0
  rcases fp_mul_zero_or h1 with h | h <;> exact ha h

private theorem fp_pow3_ne_zero {a : Fin p256} (ha : a ≠ 0) : a ^ 3 ≠ 0 := fun h0 => by
  have h1 : a * (a * a) = 0 := by rw [show a * (a * a) = a ^ 3 by grobner]; exact h0
  rcases fp_mul_zero_or h1 with h | h
  · exact ha h
  · rcases fp_mul_zero_or h with h2 | h2 <;> exact ha h2

private theorem fp_mul_ne_zero {a b : Fin p256} (ha : a ≠ 0) (hb : b ≠ 0) : a * b ≠ 0 :=
  fun h => (fp_mul_zero_or h).elim ha hb

private theorem fin_alg_dblL_x (dL dR tL tR nL nR a3 a1 u23 : Fin p256)
    (htL : dL * tL = nL) (htR : dR * tR = nR)
    (hG : dR ^ 2 * (nL ^ 2 - 2 * a3 * dL ^ 2) =
      dL ^ 2 * (nR ^ 2 - (a1 + u23) * dR ^ 2)) :
    (dL * dR) ^ 2 * (tL ^ 2 - a3 - a3) = (dL * dR) ^ 2 * (tR ^ 2 - a1 - u23) := by
  grobner

private theorem fin_alg_dblL_y (dL dR tL tR nL nR a3 b3 a1 b1 u23 : Fin p256)
    (htL : dL * tL = nL) (htR : dR * tR = nR)
    (hG : dR * (nL * (a3 * dR ^ 2 - (nR ^ 2 - (a1 + u23) * dR ^ 2)) - b3 * dL * dR ^ 2) =
      dL * (nR * (a1 * dR ^ 2 - (nR ^ 2 - (a1 + u23) * dR ^ 2)) - b1 * dR ^ 3)) :
    (dL * dR ^ 3) * (tL * (a3 - (tR ^ 2 - a1 - u23)) - b3) =
      (dL * dR ^ 3) * (tR * (a1 - (tR ^ 2 - a1 - u23)) - b1) := by
  grobner

private theorem fin_alg_secant_x (dL dR sL sR nL nR x12 x3 x1 x23 : Fin p256)
    (hsL : dL * sL = nL) (hsR : dR * sR = nR)
    (hG : dR ^ 2 * (nL ^ 2 - (x12 + x3) * dL ^ 2) =
      dL ^ 2 * (nR ^ 2 - (x1 + x23) * dR ^ 2)) :
    (dL * dR) ^ 2 * (sL ^ 2 - x12 - x3) = (dL * dR) ^ 2 * (sR ^ 2 - x1 - x23) := by
  grobner

private theorem fin_alg_secant_y (dL dR sL sR nL nR x12 y12 x3 x1 y1 : Fin p256)
    (hsL : dL * sL = nL) (hsR : dR * sR = nR)
    (hG : dR * (nL * (x12 * dL ^ 2 - (nL ^ 2 - (x12 + x3) * dL ^ 2)) - y12 * dL ^ 3) =
      dL * (nR * (x1 * dL ^ 2 - (nL ^ 2 - (x12 + x3) * dL ^ 2)) - y1 * dL ^ 2 * dR)) :
    (dL ^ 3 * dR) * (sL * (x12 - (sL ^ 2 - x12 - x3)) - y12) =
      (dL ^ 3 * dR) * (sR * (x1 - (sL ^ 2 - x12 - x3)) - y1) := by
  grobner

private theorem affAdd_pt_eq_of_fin {a1 b1 a2 b2 c1 d1 c2 d2 : Nat}
    (hneL : ¬(a1 = a2 ∧ b1 ≠ b2)) (hneR : ¬(c1 = c2 ∧ d1 ≠ d2))
    (hxF : toFp (affSlope a1 b1 a2 b2) ^ 2 - toFp a1 - toFp a2 =
      toFp (affSlope c1 d1 c2 d2) ^ 2 - toFp c1 - toFp c2)
    (hyF : toFp (affSlope a1 b1 a2 b2) *
        (toFp a1 - (toFp (affSlope a1 b1 a2 b2) ^ 2 - toFp a1 - toFp a2)) - toFp b1 =
      toFp (affSlope c1 d1 c2 d2) *
        (toFp c1 - (toFp (affSlope c1 d1 c2 d2) ^ 2 - toFp c1 - toFp c2)) - toFp d1) :
    affAdd (.pt a1 b1) (.pt a2 b2) = affAdd (.pt c1 d1) (.pt c2 d2) := by
  let sL := affSlope a1 b1 a2 b2
  let sR := affSlope c1 d1 c2 d2
  unfold affAdd
  simp only [hneL, hneR, ↓reduceIte, AffPt.pt.injEq]
  have hxOut : fpSub (fpSqr sL) (fpAdd a1 a2) = fpSub (fpSqr sR) (fpAdd c1 c2) := by
    have h1 : toFp (fpSub (fpSqr sL) (fpAdd a1 a2)) = toFp (fpSub (fpSqr sR) (fpAdd c1 c2)) := by
      simp only [toFp_sub, toFp_sqr, toFp_add, fp_sub_add]; exact hxF
    have hv := congrArg Fin.val h1
    rwa [toFp_val_of_lt (fpSub_lt _ _), toFp_val_of_lt (fpSub_lt _ _)] at hv
  refine ⟨hxOut, ?_⟩
  have h1 : toFp (fpSub (fpMul sL (fpSub a1 (fpSub (fpSqr sL) (fpAdd a1 a2)))) b1) =
      toFp (fpSub (fpMul sR (fpSub c1 (fpSub (fpSqr sR) (fpAdd c1 c2)))) d1) := by
    simp only [toFp_sub, toFp_mul, toFp_sqr, toFp_add, fp_sub_add]; exact hyF
  have hv := congrArg Fin.val h1
  rwa [toFp_val_of_lt (fpSub_lt _ _), toFp_val_of_lt (fpSub_lt _ _)] at hv

private theorem affAdd_assoc_dblL {a1 b1 a2 b2 a3 b3 : Nat}
    (h1 : (AffPt.pt a1 b1).onCurve) (h2 : (AffPt.pt a2 b2).onCurve)
    (h3 : (AffPt.pt a3 b3).onCurve)
    (hEq3 : affAdd (.pt a1 b1) (.pt a2 b2) = .pt a3 b3)
    (h23nz : affAdd (.pt a2 b2) (.pt a3 b3) ≠ .inf)
    (hRnz : affAdd (.pt a1 b1) (affAdd (.pt a2 b2) (.pt a3 b3)) ≠ .inf) :
    affAdd (affAdd (.pt a1 b1) (.pt a2 b2)) (.pt a3 b3) =
      affAdd (.pt a1 b1) (affAdd (.pt a2 b2) (.pt a3 b3)) := by
  have h23c := affAdd_onCurve h2 h3
  have hne12' : ¬(a1 = a2 ∧ b1 ≠ b2) := fun h => by simp [affAdd, h] at hEq3
  have hne23' : ¬(a2 = a3 ∧ b2 ≠ b3) := fun h => h23nz (by simp [affAdd, h])
  have hNotEqP1 : affAdd (.pt a2 b2) (.pt a3 b3) ≠ .pt a1 b1 := by
    intro hEq1
    have hR1 : AffPt.pt a3 b3 = affAdd (.pt a1 b1) (affNeg (.pt a2 b2)) := by
      have h := congrArg (fun X => affAdd X (affNeg (.pt a2 b2))) hEq1
      rwa [affAdd_comm h2 h3, affAdd_cancel_right h3 h2] at h
    rw [hR1] at hEq3
    have hQeq := affAdd_cancel_left h1 h2 (affNeg_onCurve h2) hEq3
    injection hQeq with _ hy
    exact Ne.symm (fpOpp_ne_self (onCurve_y_ne_zero h2)) hy
  let t12 := affSlope a1 b1 a2 b2
  let t23 := affSlope a2 b2 a3 b3
  let u23 := fpSub (fpSqr t23) (fpAdd a2 a3)
  let v23 := fpSub (fpMul t23 (fpSub a2 u23)) b2
  have hQReq' : affAdd (.pt a2 b2) (.pt a3 b3) = .pt u23 v23 := by
    simp [affAdd, hne23', t23, u23, v23]
  rw [hEq3]
  rw [hQReq'] at h23c hRnz hNotEqP1 ⊢
  have hneR' : ¬(a1 = u23 ∧ b1 ≠ v23) := fun h => hRnz (by simp [affAdd, h])
  have ha1u : a1 ≠ u23 := fun hx => by
    have hy : b1 = v23 := Classical.byContradiction fun hne => hneR' ⟨hx, hne⟩
    exact hNotEqP1 (by rw [hx, hy])
  have ha3E : a3 = fpSub (fpSqr t12) (fpAdd a1 a2) ∧ b3 = fpSub (fpMul t12 (fpSub a1 a3)) b1 := by
    have h := hEq3; simp only [affAdd, hne12', ↓reduceIte, AffPt.pt.injEq] at h
    exact ⟨h.1.symm, by rw [← h.1]; exact h.2.symm⟩
  have hft12 := affSlope_fin h1 h2 (fun hx => Classical.byContradiction fun hy => hne12' ⟨hx, hy⟩)
  have hft23 := affSlope_fin h2 h3 (fun hx => Classical.byContradiction fun hy => hne23' ⟨hx, hy⟩)
  have hftL := affSlope_fin h3 h3 (fun _ => rfl)
  have hftR := affSlope_fin h1 h23c (fun hx => absurd hx ha1u)
  let tL := affSlope a3 b3 a3 b3
  let tR := affSlope a1 b1 u23 v23
  have ha3F : toFp a3 = toFp t12 ^ 2 - toFp a1 - toFp a2 := by
    rw [ha3E.1]; simp only [toFp_sub, toFp_sqr, toFp_add, fp_sub_add]
  have hb3F : toFp b3 = toFp t12 * (toFp a1 - toFp a3) - toFp b1 := by
    rw [ha3E.2]; simp only [toFp_sub, toFp_mul]
  have hu23F : toFp u23 = toFp t23 ^ 2 - toFp a2 - toFp a3 := by
    simp only [u23, toFp_sub, toFp_sqr, toFp_add, fp_sub_add]
  have hv23F : toFp v23 = toFp t23 * (toFp a2 - toFp u23) - toFp b2 := by
    simp only [v23, toFp_sub, toFp_mul]
  have h23Eq : ((toFp t12 ^ 2 - toFp a1 - toFp a2) - toFp a2) * toFp t23 =
      (toFp t12 * (toFp a1 - (toFp t12 ^ 2 - toFp a1 - toFp a2)) - toFp b1) -
      (toFp b1 + (toFp a2 - toFp a1) * toFp t12) := by
    rw [← ha3F, ← hb3F, ← hft12.1, hft23.1]
    exact fp_add_sub_cancel (toFp b2) ((toFp a3 - toFp a2) * toFp t23)
  obtain ⟨hxG, hyG⟩ := ec_assoc_dblL_fin (toFp a1) (toFp a2) (toFp b1) (toFp t12) (toFp t23)
    hft12.2 h23Eq
  rw [← ha3F, ← hb3F, ← hft12.1, ← hu23F, ← hv23F] at hxG hyG
  have hdL_ne : (2 * toFp b3 : Fin p256) ≠ 0 := fun h0 => by
    have hv := congrArg Fin.val h0
    have h2b : (2 * b3) % p256 = 0 := by
      have : (2 * toFp b3 : Fin p256).val = (2 * b3) % p256 := by
        change ((2 % p256) * (b3 % p256)) % p256 = (2 * b3) % p256
        rw [← Nat.mul_mod]
      rwa [← this]
    rcases p256_mul_eq_zero_iff.mp h2b with h20 | hb0
    · exact absurd h20 (by decide)
    · exact onCurve_y_ne_zero h3 hb0
  have hdR_ne : toFp u23 - toFp a1 ≠ 0 := fun h0 => ha1u (by
    have hv := congrArg Fin.val (fp_eq_of_sub_zero h0)
    rw [toFp_val_of_lt h23c.1, toFp_val_of_lt h1.1] at hv
    exact hv.symm)
  have htL_eq : (2 * toFp b3) * toFp tL = 3 * toFp a3 ^ 2 - 3 := fp_dbl_slope hftL.2
  have htR_eq : (toFp u23 - toFp a1) * toFp tR = toFp v23 - toFp b1 := fp_lin_sub hftR.1
  have hXeq : toFp tL ^ 2 - toFp a3 - toFp a3 = toFp tR ^ 2 - toFp a1 - toFp u23 :=
    fp_mul_cancel (fp_pow2_ne_zero (fp_mul_ne_zero hdL_ne hdR_ne))
      (fin_alg_dblL_x _ _ _ _ _ _ _ _ _ htL_eq htR_eq hxG)
  have hYeq : toFp tL * (toFp a3 - (toFp tL ^ 2 - toFp a3 - toFp a3)) - toFp b3 =
      toFp tR * (toFp a1 - (toFp tR ^ 2 - toFp a1 - toFp u23)) - toFp b1 := by
    rw [hXeq]
    exact fp_mul_cancel (fp_mul_ne_zero hdL_ne (fp_pow3_ne_zero hdR_ne))
      (fin_alg_dblL_y _ _ _ _ _ _ _ _ _ _ _ htL_eq htR_eq hyG)
  exact affAdd_pt_eq_of_fin (by simp) hneR' hXeq hYeq

private theorem affAdd_assoc_secant {x1 y1 x2 y2 x3 y3 x12 y12 x23 y23 : Nat}
    (hP : (AffPt.pt x1 y1).onCurve) (hQ : (AffPt.pt x2 y2).onCurve)
    (hR : (AffPt.pt x3 y3).onCurve) (hPQc : (AffPt.pt x12 y12).onCurve)
    (hQRc : (AffPt.pt x23 y23).onCurve)
    (hne12 : ¬(x1 = x2 ∧ y1 ≠ y2)) (hne23 : ¬(x2 = x3 ∧ y2 ≠ y3))
    (hx12 : x12 = fpSub (fpSqr (affSlope x1 y1 x2 y2)) (fpAdd x1 x2))
    (hy12 : y12 = fpSub (fpMul (affSlope x1 y1 x2 y2) (fpSub x1 x12)) y1)
    (hx23 : x23 = fpSub (fpSqr (affSlope x2 y2 x3 y3)) (fpAdd x2 x3))
    (hy23 : y23 = fpSub (fpMul (affSlope x2 y2 x3 y3) (fpSub x2 x23)) y2)
    (hxL : x12 ≠ x3) (hxR : x1 ≠ x23) :
    affAdd (.pt x12 y12) (.pt x3 y3) = affAdd (.pt x1 y1) (.pt x23 y23) := by
  let s12 := affSlope x1 y1 x2 y2
  let s23 := affSlope x2 y2 x3 y3
  let sL := affSlope x12 y12 x3 y3
  let sR := affSlope x1 y1 x23 y23
  have hf12 := affSlope_fin hP hQ (fun hx => Classical.byContradiction fun hy => hne12 ⟨hx, hy⟩)
  have hf23 := affSlope_fin hQ hR (fun hx => Classical.byContradiction fun hy => hne23 ⟨hx, hy⟩)
  have hfL := affSlope_fin hPQc hR (fun hx => absurd hx hxL)
  have hfR := affSlope_fin hP hQRc (fun hx => absurd hx hxR)
  have hx12F : toFp x12 = toFp s12 ^ 2 - toFp x1 - toFp x2 := by
    rw [hx12]; simp only [toFp_sub, toFp_sqr, toFp_add, fp_sub_add]; rfl
  have hy12F : toFp y12 = toFp s12 * (toFp x1 - toFp x12) - toFp y1 := by
    rw [hy12]; simp only [toFp_sub, toFp_mul]; rfl
  have hx23F : toFp x23 = toFp s23 ^ 2 - toFp x2 - toFp x3 := by
    rw [hx23]; simp only [toFp_sub, toFp_sqr, toFp_add, fp_sub_add]; rfl
  have hy23F : toFp y23 = toFp s23 * (toFp x2 - toFp x23) - toFp y2 := by
    rw [hy23]; simp only [toFp_sub, toFp_mul]; rfl
  have hdL_ne : toFp x3 - toFp x12 ≠ 0 := fun h0 => hxL (by
    have hv := congrArg Fin.val (fp_eq_of_sub_zero h0)
    rw [toFp_val_of_lt hR.1, toFp_val_of_lt hPQc.1] at hv
    exact hv.symm)
  have hdR_ne : toFp x23 - toFp x1 ≠ 0 := fun h0 => hxR (by
    have hv := congrArg Fin.val (fp_eq_of_sub_zero h0)
    rw [toFp_val_of_lt hQRc.1, toFp_val_of_lt hP.1] at hv
    exact hv.symm)
  have hsL_eq : (toFp x3 - toFp x12) * toFp sL = toFp y3 - toFp y12 := fp_lin_sub hfL.1
  have hsR_eq : (toFp x23 - toFp x1) * toFp sR = toFp y23 - toFp y1 := fp_lin_sub hfR.1
  have he2' : toFp s23 * (2 * (toFp y1 + (toFp x2 - toFp x1) * toFp s12) +
      (toFp x3 - toFp x2) * toFp s23) =
      toFp x3 ^ 2 + toFp x2 * toFp x3 + toFp x2 ^ 2 - 3 := by
    rw [← hf12.1]; exact hf23.2
  obtain ⟨hxG, hyG⟩ := ec_assoc_secant_fin (toFp x1) (toFp x2) (toFp x3) (toFp y1)
    (toFp s12) (toFp s23) hf12.2 he2'
  rw [← hf12.1, ← hf23.1, ← hx12F, ← hy12F, ← hx23F, ← hy23F] at hxG hyG
  have hXeq : toFp sL ^ 2 - toFp x12 - toFp x3 = toFp sR ^ 2 - toFp x1 - toFp x23 :=
    fp_mul_cancel (fp_pow2_ne_zero (fp_mul_ne_zero hdL_ne hdR_ne))
      (fin_alg_secant_x _ _ _ _ _ _ _ _ _ _ hsL_eq hsR_eq hxG)
  have hYeq : toFp sL * (toFp x12 - (toFp sL ^ 2 - toFp x12 - toFp x3)) - toFp y12 =
      toFp sR * (toFp x1 - (toFp sR ^ 2 - toFp x1 - toFp x23)) - toFp y1 := by
    rw [← hXeq]
    exact fp_mul_cancel (fp_mul_ne_zero (fp_pow3_ne_zero hdL_ne) hdR_ne)
      (fin_alg_secant_y _ _ _ _ _ _ _ _ _ _ _ hsL_eq hsR_eq hyG)
  exact affAdd_pt_eq_of_fin (fun h => hxL h.1) (fun h => hxR h.1) hXeq hYeq

/-- **Weierstrass Elliptic Curve Associativity on NIST P-256 (`affAdd_assoc`):**
Unconditional associative group law for all on-curve points `P, Q, R` (`<= std3`, zero axioms). -/
theorem affAdd_assoc {P Q R : AffPt} (hP : P.onCurve) (hQ : Q.onCurve) (hR : R.onCurve) :
    affAdd (affAdd P Q) R = affAdd P (affAdd Q R) := by
  cases P with
  | inf => rfl
  | pt x1 y1 =>
    cases Q with
    | inf => rfl
    | pt x2 y2 =>
      cases R with
      | inf => rw [affAdd_inf_right, affAdd_inf_right]
      | pt x3 y3 =>
        have hPQc := affAdd_onCurve hP hQ
        have hQRc := affAdd_onCurve hQ hR
        by_cases hPQ_inf : affAdd (.pt x1 y1) (.pt x2 y2) = .inf
        · have hQneg : AffPt.pt x2 y2 = affNeg (.pt x1 y1) :=
            affAdd_cancel_left hP hQ (affNeg_onCurve hP)
              (hPQ_inf.trans (affAdd_neg_right hP).symm)
          rw [hPQ_inf, hQneg, affAdd_comm (affNeg_onCurve hP) hR]
          change AffPt.pt x3 y3 = affAdd (.pt x1 y1) (affAdd (.pt x3 y3) (affNeg (.pt x1 y1)))
          rw [affAdd_comm hP (affAdd_onCurve hR (affNeg_onCurve hP))]
          have hPP : AffPt.pt x1 y1 = affNeg (affNeg (.pt x1 y1)) := (affNeg_affNeg hP).symm
          conv => rhs; arg 2; rw [hPP]
          exact (affAdd_cancel_right hR (affNeg_onCurve hP)).symm
        · by_cases hQR_inf : affAdd (.pt x2 y2) (.pt x3 y3) = .inf
          · have hRneg : AffPt.pt x3 y3 = affNeg (.pt x2 y2) :=
              affAdd_cancel_left hQ hR (affNeg_onCurve hQ)
                (hQR_inf.trans (affAdd_neg_right hQ).symm)
            rw [hQR_inf, hRneg, affAdd_cancel_right hP hQ]; rfl
          · by_cases hPR : AffPt.pt x1 y1 = .pt x3 y3
            · rw [← hPR, affAdd_comm hPQc hP, affAdd_comm hQ hP]
            · by_cases hL_inf : affAdd (affAdd (.pt x1 y1) (.pt x2 y2)) (.pt x3 y3) = .inf
              · have hRn : AffPt.pt x3 y3 = affNeg (affAdd (.pt x1 y1) (.pt x2 y2)) :=
                  affAdd_cancel_left hPQc hR (affNeg_onCurve hPQc)
                    (hL_inf.trans (affAdd_neg_right hPQc).symm)
                rw [hL_inf, hRn, affNeg_add hP hQ,
                  affAdd_comm hQ (affAdd_onCurve (affNeg_onCurve hP) (affNeg_onCurve hQ))]
                have hQQ : AffPt.pt x2 y2 = affNeg (affNeg (.pt x2 y2)) := (affNeg_affNeg hQ).symm
                conv => rhs; arg 2; arg 2; rw [hQQ]
                rw [affAdd_cancel_right (affNeg_onCurve hP) (affNeg_onCurve hQ),
                  affAdd_neg_right hP]
              · by_cases hR_inf : affAdd (.pt x1 y1) (affAdd (.pt x2 y2) (.pt x3 y3)) = .inf
                · have hPn : AffPt.pt x1 y1 = affNeg (affAdd (.pt x2 y2) (.pt x3 y3)) := by
                    rw [affAdd_comm hP hQRc] at hR_inf
                    exact affAdd_cancel_left hQRc hP (affNeg_onCurve hQRc)
                      (hR_inf.trans (affAdd_neg_right hQRc).symm)
                  rw [hR_inf, hPn, affNeg_add hQ hR,
                    affAdd_comm (affNeg_onCurve hQ) (affNeg_onCurve hR)]
                  have hQQ : AffPt.pt x2 y2 = affNeg (affNeg (.pt x2 y2)) := (affNeg_affNeg hQ).symm
                  conv => lhs; arg 1; arg 2; rw [hQQ]
                  rw [affAdd_cancel_right (affNeg_onCurve hR) (affNeg_onCurve hQ),
                    affAdd_comm (affNeg_onCurve hR) hR, affAdd_neg_right hR]
                · have hne12 : ¬(x1 = x2 ∧ y1 ≠ y2) := fun h => hPQ_inf (by simp [affAdd, h])
                  have hne23 : ¬(x2 = x3 ∧ y2 ≠ y3) := fun h => hQR_inf (by simp [affAdd, h])
                  let s12 := affSlope x1 y1 x2 y2
                  let x12 := fpSub (fpSqr s12) (fpAdd x1 x2)
                  let y12 := fpSub (fpMul s12 (fpSub x1 x12)) y1
                  let s23 := affSlope x2 y2 x3 y3
                  let x23 := fpSub (fpSqr s23) (fpAdd x2 x3)
                  let y23 := fpSub (fpMul s23 (fpSub x2 x23)) y2
                  have hPQeq : affAdd (.pt x1 y1) (.pt x2 y2) = .pt x12 y12 := by
                    simp [affAdd, hne12, s12, x12, y12]
                  have hQReq : affAdd (.pt x2 y2) (.pt x3 y3) = .pt x23 y23 := by
                    simp [affAdd, hne23, s23, x23, y23]
                  rw [hPQeq] at hPQc hL_inf ⊢
                  rw [hQReq] at hQRc hR_inf ⊢
                  have hneL : ¬(x12 = x3 ∧ y12 ≠ y3) := fun h => hL_inf (by simp [affAdd, h])
                  have hneR : ¬(x1 = x23 ∧ y1 ≠ y23) := fun h => hR_inf (by simp [affAdd, h])
                  by_cases hxL : x12 = x3
                  · have hyL : y12 = y3 := Classical.byContradiction fun h => hneL ⟨hxL, h⟩
                    have hRes := affAdd_assoc_dblL hP hQ hR (by rw [hPQeq, hxL, hyL]) hQR_inf
                      (by rw [hQReq]; exact hR_inf)
                    rwa [hPQeq, hQReq] at hRes
                  · by_cases hxR : x1 = x23
                    · have hyR : y1 = y23 := Classical.byContradiction fun h => hneR ⟨hxR, h⟩
                      have hRes := affAdd_assoc_dblL hR hQ hP
                        (by rw [affAdd_comm hR hQ, hQReq, hxR, hyR])
                        (by rw [affAdd_comm hQ hP]; exact hPQ_inf)
                        (by rw [affAdd_comm hQ hP, hPQeq, affAdd_comm hR hPQc]; exact hL_inf)
                      rw [affAdd_comm hR hQ, hQReq, affAdd_comm hQ hP, hPQeq,
                        affAdd_comm hQRc hP, affAdd_comm hR hPQc] at hRes
                      exact hRes.symm
                    · exact affAdd_assoc_secant hP hQ hR hPQc hQRc hne12 hne23 rfl rfl rfl rfl
                        hxL hxR

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify1Bio
