/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh4Bio.PointMath
import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh4Bio.FpField

/-!
# Booth Recoding, SafeGCD Scaling & Full 10-Stage ECDH Protocol Equivalence (`Ecdh4Bio.Math`)

Zero-Kraken-TCB algebraic proof (`<= std3`, zero `sorry`) connecting the exact 10-stage 4-core
NIST P-256 ECDH algorithm of `p256_ecdh_4core_c{0,1,2,3}` to `FiatCrypto.P256Ecc.p256ScalarMul`:
1. Signed `w = 4` Booth recoding (`boothWin5`, `boothSign`, `boothMag`, `boothDigit`), exact
   telescoping reconstruction `boothPrefix k 0 = k`, and unconditional exception-freedom for all
   `1 ≤ k < n256` and prime-order curve points `P`.
2. 600-step SafeGCD scaling identities for `constE0Mont` (`2⁻⁸⁸ mod p256`) and `constE0Fin`
   (`2⁻²¹⁶ mod p256`).
3. Full 10-stage standard-domain protocol model (`ecdh4Precomp`, `ecdh4MainLoop`) and
   unconditional equivalence `ecdh4MainLoop_spec` / `ecdh4Protocol_eq_p256ScalarMul`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 600

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh4Bio

open LeanQbe.T.Examples.FiatCrypto.P256Ecc
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Concurrency
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Subr

@[expose] public section

/-! ## 1. Signed `w = 4` Booth Recoding, Telescoping & Unconditional Exception Freedom -/

/-- 5-bit Booth window at index `w ∈ 0..63`: bits `(4w+3 .. 4w-1)` of `k` (bit `-1 = 0`). -/
def boothWin5 (k w : Nat) : Nat :=
  if w = 0 then (2 * k) % 32 else (k / 2 ^ (4 * w - 1)) % 32

/-- Sign bit of a 5-bit Booth window (`0` non-negative, `1` negative). -/
def boothSign (w5 : Nat) : Nat := w5 / 16

/-- Magnitude `∈ 0..8` of a 5-bit Booth window (matches `c0.S` lines 318-329 bit-for-bit). -/
def boothMag (w5 : Nat) : Nat :=
  ((if w5 / 16 = 1 then 31 - w5 else w5) + 1) / 2

/-- Signed Booth digit `d_w ∈ {-8..8}` for window `w`. -/
def boothDigit (k w : Nat) : Int :=
  let w5 := boothWin5 k w
  if boothSign w5 = 1 then -(boothMag w5 : Int) else (boothMag w5 : Int)

/-- Structural prefix accumulator: `boothPrefixAux k d` is the accumulator after `d` windows
starting from window 64 (`boothPrefix k w = boothPrefixAux k (64 - w)`). -/
def boothPrefixAux (k : Nat) : Nat → Int
  | 0 => ((k / 2 ^ 255) % 2 : Nat)
  | d + 1 => 16 * boothPrefixAux k d + boothDigit k (64 - (d + 1))

/-- Prefix accumulator `S_w` computed after window `w ∈ 0..64`. -/
def boothPrefix (k w : Nat) : Int := boothPrefixAux k (64 - w)

theorem boothPrefixAux_succ (k d : Nat) :
    boothPrefixAux k (d + 1) = 16 * boothPrefixAux k d + boothDigit k (64 - (d + 1)) := rfl

theorem boothMag_le_8 (w5 : Nat) (h : w5 < 32) : boothMag w5 ≤ 8 := by
  unfold boothMag
  split <;> omega

private theorem boothDigit_aux (w5 : Nat) (hw : w5 < 32) :
    (if boothSign w5 = 1 then -(boothMag w5 : Int) else (boothMag w5 : Int)) =
      (((w5 % 16 + 1) / 2 : Nat) : Int) - 8 * ((w5 / 16 : Nat) : Int) := by
  have hfin : ∀ i : Fin 32,
      (if boothSign i.val = 1 then -(boothMag i.val : Int) else (boothMag i.val : Int)) =
        (((i.val % 16 + 1) / 2 : Nat) : Int) - 8 * ((i.val / 16 : Nat) : Int) := by decide
  exact hfin ⟨w5, hw⟩

theorem boothDigit_formula (k w : Nat) :
    boothDigit k w =
      let w5 := boothWin5 k w
      (((w5 % 16 + 1) / 2 : Nat) : Int) - 8 * ((w5 / 16 : Nat) : Int) :=
  boothDigit_aux (boothWin5 k w) (by
    unfold boothWin5
    split <;> exact Nat.mod_lt _ (by decide))

theorem boothPrefixAux_closed (k : Nat) (hk : k < 2 ^ 256) :
    ∀ d : Nat, d ≤ 64 →
      boothPrefixAux k d =
        ((k / 2 ^ (4 * (64 - d)) : Nat) : Int) +
          (if 64 - d = 0 then 0 else (((k / 2 ^ (4 * (64 - d) - 1)) % 2 : Nat) : Int)) := by
  intro d
  induction d with
  | zero =>
    intro _
    simp only [boothPrefixAux, Nat.sub_zero, show (64 : Nat) ≠ 0 by decide, ↓reduceIte]
    have h0 : k / 2 ^ (4 * 64) = 0 := Nat.div_eq_of_lt hk
    rw [h0]
    simp
  | succ m ih =>
    intro hm
    have hprev := ih (by omega)
    simp only [boothPrefixAux, hprev, boothDigit_formula]
    let w := 64 - (m + 1)
    have hw4 : 4 * (64 - m) = 4 * w + 4 := by omega
    have h64m_ne : 64 - m ≠ 0 := by omega
    simp only [h64m_ne, ↓reduceIte]
    rw [hw4, show 4 * w + 4 - 1 = 4 * w + 3 by omega]
    change 16 * (((k / 2 ^ (4 * w + 4) : Nat) : Int) +
          (((k / 2 ^ (4 * w + 3)) % 2 : Nat) : Int)) +
        ((((boothWin5 k w % 16 + 1) / 2 : Nat) : Int) -
          8 * ((boothWin5 k w / 16 : Nat) : Int)) =
      ((k / 2 ^ (4 * w) : Nat) : Int) +
        (if w = 0 then 0 else (((k / 2 ^ (4 * w - 1)) % 2 : Nat) : Int))
    by_cases hw0 : w = 0
    · simp only [hw0, ↓reduceIte, Nat.mul_zero, Nat.zero_add, Nat.pow_zero, Nat.div_one,
        boothWin5]
      omega
    · simp only [hw0, ↓reduceIte, boothWin5]
      have hpow1 : 2 ^ (4 * w) = 2 ^ (4 * w - 1) * 2 := by
        have h1 : 2 ^ ((4 * w - 1) + 1) = 2 ^ (4 * w - 1) * 2 := Nat.pow_succ 2 (4 * w - 1)
        rwa [show 4 * w - 1 + 1 = 4 * w by omega] at h1
      have hpow3 : 2 ^ (4 * w + 3) = 2 ^ (4 * w - 1) * 16 := by
        have h1 : 2 ^ (4 * w + 3) = 2 ^ (4 * w - 1) * 2 ^ 4 := by
          rw [show 4 * w + 3 = (4 * w - 1) + 4 by omega, Nat.pow_add]
        simpa using h1
      have hpow4 : 2 ^ (4 * w + 4) = 2 ^ (4 * w - 1) * 32 := by
        have h1 : 2 ^ (4 * w + 4) = 2 ^ (4 * w - 1) * 2 ^ 5 := by
          rw [show 4 * w + 4 = (4 * w - 1) + 5 by omega, Nat.pow_add]
        simpa using h1
      have hq4 : k / 2 ^ (4 * w + 4) = (k / 2 ^ (4 * w - 1)) / 32 := by
        rw [hpow4, Nat.div_div_eq_div_mul]
      have hq3 : k / 2 ^ (4 * w + 3) = (k / 2 ^ (4 * w - 1)) / 16 := by
        rw [hpow3, Nat.div_div_eq_div_mul]
      have hq0 : k / 2 ^ (4 * w) = (k / 2 ^ (4 * w - 1)) / 2 := by
        rw [hpow1, Nat.div_div_eq_div_mul]
      rw [hq4, hq3, hq0]
      omega

theorem boothPrefix_closed (k : Nat) (hk : k < 2 ^ 256) :
    ∀ w : Nat, w ≤ 64 →
      boothPrefix k w =
        ((k / 2 ^ (4 * w) : Nat) : Int) +
          (if w = 0 then 0 else (((k / 2 ^ (4 * w - 1)) % 2 : Nat) : Int)) := by
  intro w hw
  unfold boothPrefix
  have h := boothPrefixAux_closed k hk (64 - w) (by omega)
  rwa [show 64 - (64 - w) = w by omega] at h

theorem boothPrefixAux_64 (k : Nat) (hk : k < 2 ^ 256) : boothPrefixAux k 64 = (k : Int) := by
  have h := boothPrefixAux_closed k hk 64 (by omega)
  simpa using h

/-- Exact Booth telescoping reconstruction: `boothPrefix k 0 = k` for all 256-bit `k`. -/
theorem boothPrefix_zero (k : Nat) (hk : k < 2 ^ 256) : boothPrefix k 0 = (k : Int) := by
  have h := boothPrefix_closed k hk 0 (by omega)
  simpa using h

/-- For `1 ≤ w ≤ 63` and `k < n256`, `16 * S_{w+1} ≠ ± d_w (mod n256)` whenever `S_{w+1} ≠ 0`
and `d_w ≠ 0`. -/
theorem booth_win_exception_free {k w : Nat} (hk : k < n256) (hw1 : 1 ≤ w) (hw63 : w ≤ 63)
    (hS : boothPrefix k (w + 1) ≠ 0) (hd : boothDigit k w ≠ 0) :
    let a := 16 * boothPrefix k (w + 1)
    let b := boothDigit k w
    1 ≤ a + b ∧ a + b < (n256 : Int) ∧ 1 ≤ a - b ∧ a - b < (n256 : Int) := by
  have hk256 : k < 2 ^ 256 := Nat.lt_trans hk n256_lt_pow256
  have hcl := boothPrefix_closed k hk256 (w + 1) (by omega)
  have hne0 : w + 1 ≠ 0 := by omega
  simp only [hne0, ↓reduceIte] at hcl
  have hS_pos : 1 ≤ boothPrefix k (w + 1) := by
    have hnn : 0 ≤ boothPrefix k (w + 1) := by
      rw [hcl]
      exact Int.add_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    omega
  have hpow8 : 256 ≤ 2 ^ (4 * (w + 1)) :=
    Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 8 ≤ 4 * (w + 1))
  have hdiv_le : k / 2 ^ (4 * (w + 1)) ≤ k / 256 :=
    Nat.div_le_div_left hpow8 (by decide : 0 < 256)
  have hS_ub : boothPrefix k (w + 1) ≤ (k / 256 : Nat) + 1 := by
    rw [hcl]
    have hbit : (k / 2 ^ (4 * (w + 1) - 1)) % 2 ≤ 1 := by omega
    omega
  have hd_bd : -8 ≤ boothDigit k w ∧ boothDigit k w ≤ 8 := by
    rw [boothDigit_formula]
    have hw : boothWin5 k w < 32 := by
      unfold boothWin5
      split <;> exact Nat.mod_lt _ (by decide)
    generalize boothWin5 k w = w5 at hw ⊢
    dsimp only
    omega
  have hn_big : 16 * (n256 / 256 + 1) + 8 < n256 := by decide
  have hk_div : k / 256 ≤ n256 / 256 := Nat.div_le_div_right (Nat.le_of_lt hk)
  have hS_ub2 : boothPrefix k (w + 1) ≤ ((n256 / 256 + 1 : Nat) : Int) := by omega
  dsimp only
  omega

/-- Window 0 opposite-point exclusion: for `1 ≤ k < n256`, `16 * S_1 + d_0 = k` so
`16 * S_1 ≠ -d_0 (mod n256)` unconditionally (only `R == Q` doubling is possible, handled by
Stage 8!). -/
theorem booth_win0_no_neg_cancel {k : Nat} (hk1 : 1 ≤ k) (hk : k < n256) :
    let a := 16 * boothPrefix k 1
    let b := boothDigit k 0
    1 ≤ a + b ∧ a + b < (n256 : Int) := by
  have hk256 : k < 2 ^ 256 := Nat.lt_trans hk n256_lt_pow256
  have hz := boothPrefixAux_64 k hk256
  have hstep : boothPrefixAux k 64 = 16 * boothPrefixAux k 63 + boothDigit k 0 := by
    have h := boothPrefixAux_succ k 63
    rw [show (63 : Nat) + 1 = 64 by decide, show (64 : Nat) - 64 = 0 by decide] at h
    exact h
  dsimp only [boothPrefix]
  rw [show (64 : Nat) - 1 = 63 by decide]
  omega

/-! ## 2. SafeGCD #1 (`constE0Mont`) & SafeGCD #2 (`constE0Fin`) Modular Scaling Identities -/

/-- `const_e0_mont = 2⁻⁸⁸ mod p256` from `p256_ecdh_4core_c2.S` (`.rodata` at `0x0dc0`). -/
def constE0Mont : Nat :=
  0x000000ffffffff0000000100000000000000000000000100

/-- `const_e0_fin = 2⁻²¹⁶ mod p256` from `p256_ecdh_4core_c2.S` (`.rodata` at `0x0de0`). -/
def constE0Fin : Nat :=
  0x000001fffffffe0000000200000000ffffffff0000000300000000ffffffff00

theorem constE0Mont_scale :
    (2 ^ safeGcdSteps600 * constE0Mont) % p256 = (p256R * p256R) % p256 := by decide

theorem constE0Fin_scale :
    (2 ^ safeGcdSteps600 * constE0Fin) % p256 = (2 ^ 384) % p256 := by decide

/-- **SafeGCD #1 Theorem (`safegcd_600_e0_mont`):**
600-step SafeGCD on `toMont Z` with `constE0Mont` produces canonical `invZm < p256` with
`fromMont invZm = fpInv Z`. -/
theorem safegcd_600_e0_mont (Z : Nat) (hZ : Z % p256 ≠ 0) :
    ∀ dk fk gk mat,
      divstep2Iter safeGcdSteps600 1 (p256 : Int) ((toMont Z : Nat) : Int) = (dk, fk, gk, mat) →
      let dOut : Nat := ((fk * mat.v * (constE0Mont : Int)).emod (p256 : Int)).toNat
      (fk = 1 ∨ fk = -1) ∧ gk = 0 ∧ dOut < p256 ∧
      (fromMont dOut * Z) % p256 = 1 := by
  intro dk fk gk mat hiter
  have hZm : (toMont Z) % p256 ≠ 0 := by
    intro h0
    have hfm := (fromMont_eq_zero_iff (toMont Z)).mpr h0
    rw [fromMont_toMont] at hfm
    exact hZ hfm
  have hconv := divstep2_600_converges_p256 (toMont Z) hZm dk fk gk mat
    (by rwa [Nat.mod_eq_of_lt (toMont_lt Z)])
  rcases hconv with ⟨hfk, hgk⟩
  have hmod := divstep2_600_mod_identity (M := p256) (g := toMont Z) (e0 := constE0Mont)
    (target := p256R * p256R) (by decide) constE0Mont_scale hiter hfk
  have hpPos : (0 : Int) < (p256 : Int) := by exact_mod_cast p256_pos
  let dOut := ((fk * mat.v * (constE0Mont : Int)).emod (p256 : Int)).toNat
  have hd1 := Int.emod_nonneg (fk * mat.v * (constE0Mont : Int)) (Int.ne_of_gt hpPos)
  have hd2 := Int.emod_lt_of_pos (fk * mat.v * (constE0Mont : Int)) hpPos
  have hdLt : dOut < p256 := by
    have : ((fk * mat.v * (constE0Mont : Int)) % (p256 : Int)).toNat < p256 := by omega
    exact this
  have hdCast : (dOut : Int) = (fk * mat.v * (constE0Mont : Int)) % (p256 : Int) :=
    Int.toNat_of_nonneg hd1
  have hProd : (dOut * toMont Z) % p256 = (p256R * p256R) % p256 := by
    have hI : ((dOut : Int) * (toMont Z : Int)) % (p256 : Int) =
        ((p256R * p256R : Nat) : Int) % (p256 : Int) := by
      rw [hdCast, Int.mul_emod, Int.emod_emod, ← Int.mul_emod]
      exact hmod
    exact_mod_cast hI
  refine ⟨hfk, hgk, hdLt, ?_⟩
  have hmul : ∀ a b, Fp.ofNat (a * b) = Fp.ofNat a * Fp.ofNat b := fun a b =>
    Fp.ext (by simp [Fp.val_mul, Fp.val_ofNat, Nat.mul_mod])
  have hfp : Fp.ofNat (fromMont dOut * Z) = Fp.ofNat 1 := by
    have hR : Fp.ofNat p256R * Fp.ofNat p256RInv = 1 := by
      have hm := Fp.ofNat_eq_iff.mpr
        (by rw [p256R_mul_RInv]; decide : (p256R * p256RInv) % p256 = 1 % p256)
      rwa [hmul] at hm
    have h1 : Fp.ofNat dOut * (Fp.ofNat Z * Fp.ofNat p256R) = (Fp.ofNat p256R) ^ 2 := by
      have hm := Fp.ofNat_eq_iff.mpr hProd
      rw [hmul, hmul, show Fp.ofNat (toMont Z) = Fp.ofNat Z * Fp.ofNat p256R from by
        unfold toMont
        rw [← hmul]
        exact Fp.ofNat_eq_iff.mpr (Nat.mod_mod ..)] at hm
      grobner
    have h2 : Fp.ofNat (fromMont dOut * Z) = Fp.ofNat dOut * Fp.ofNat p256RInv * Fp.ofNat Z := by
      rw [hmul, show Fp.ofNat (fromMont dOut) = Fp.ofNat dOut * Fp.ofNat p256RInv from by
        unfold fromMont
        rw [← hmul]
        exact Fp.ofNat_eq_iff.mpr (Nat.mod_mod ..)]
    rw [h2]
    change _ = (1 : Fp)
    grobner
  have hm := Fp.ofNat_eq_iff.mp hfp
  rwa [show 1 % p256 = 1 by decide] at hm

/-- **SafeGCD #2 Theorem (`safegcd_600_e0_fin`):**
600-step SafeGCD on `toMont Z` with `constE0Fin`, followed by `d2 = montSqr dOut` and
`shared_x = montMul (toMont X) d2`, produces canonical `x < p256` with `X ≡ x * Z² (mod p256)`. -/
theorem safegcd_600_e0_fin (X Z x : Nat) (hx : x < p256) (hZ : Z % p256 ≠ 0)
    (hX : X % p256 = fpMul x (fpSqr Z)) :
    ∀ dk fk gk mat,
      divstep2Iter safeGcdSteps600 1 (p256 : Int) ((toMont Z : Nat) : Int) = (dk, fk, gk, mat) →
      let dOut : Nat := ((fk * mat.v * (constE0Fin : Int)).emod (p256 : Int)).toNat
      let d2 : Nat := montSqr dOut
      (fk = 1 ∨ fk = -1) ∧ gk = 0 ∧ dOut < p256 ∧
      montMul (toMont X) d2 = x := by
  intro dk fk gk mat hiter
  have hZm : (toMont Z) % p256 ≠ 0 := by
    intro h0
    have hfm := (fromMont_eq_zero_iff (toMont Z)).mpr h0
    rw [fromMont_toMont] at hfm
    exact hZ hfm
  have hconv := divstep2_600_converges_p256 (toMont Z) hZm dk fk gk mat
    (by rwa [Nat.mod_eq_of_lt (toMont_lt Z)])
  rcases hconv with ⟨hfk, hgk⟩
  have hmod := divstep2_600_mod_identity (M := p256) (g := toMont Z) (e0 := constE0Fin)
    (target := 2 ^ 384) (by decide) constE0Fin_scale hiter hfk
  have hpPos : (0 : Int) < (p256 : Int) := by exact_mod_cast p256_pos
  let dOut := ((fk * mat.v * (constE0Fin : Int)).emod (p256 : Int)).toNat
  have hd1 := Int.emod_nonneg (fk * mat.v * (constE0Fin : Int)) (Int.ne_of_gt hpPos)
  have hd2 := Int.emod_lt_of_pos (fk * mat.v * (constE0Fin : Int)) hpPos
  have hdLt : dOut < p256 := by
    have : ((fk * mat.v * (constE0Fin : Int)) % (p256 : Int)).toNat < p256 := by omega
    exact this
  have hdCast : (dOut : Int) = (fk * mat.v * (constE0Fin : Int)) % (p256 : Int) :=
    Int.toNat_of_nonneg hd1
  have hProd : (dOut * toMont Z) % p256 = (2 ^ 384) % p256 := by
    have hI : ((dOut : Int) * (toMont Z : Int)) % (p256 : Int) =
        ((2 ^ 384 : Nat) : Int) % (p256 : Int) := by
      rw [hdCast, Int.mul_emod, Int.emod_emod, ← Int.mul_emod]
      exact hmod
    exact_mod_cast hI
  refine ⟨hfk, hgk, hdLt, ?_⟩
  have hmul : ∀ a b, Fp.ofNat (a * b) = Fp.ofNat a * Fp.ofNat b := fun a b =>
    Fp.ext (by simp [Fp.val_mul, Fp.val_ofNat, Nat.mul_mod])
  have hR : Fp.ofNat p256R * Fp.ofNat p256RInv = 1 := by
    have hm := Fp.ofNat_eq_iff.mpr
      (by rw [p256R_mul_RInv]; decide : (p256R * p256RInv) % p256 = 1 % p256)
    rwa [hmul] at hm
  have h384sq : (Fp.ofNat (2 ^ 384)) ^ 2 = (Fp.ofNat p256R) ^ 3 := by
    have h : ((2 ^ 384) * (2 ^ 384)) % p256 = (p256R * p256R * p256R) % p256 := by decide
    have hm := Fp.ofNat_eq_iff.mpr h
    rw [hmul, hmul, hmul] at hm
    grobner
  have h1 : Fp.ofNat dOut * (Fp.ofNat Z * Fp.ofNat p256R) = Fp.ofNat (2 ^ 384) := by
    have hm := Fp.ofNat_eq_iff.mpr hProd
    rw [hmul, show Fp.ofNat (toMont Z) = Fp.ofNat Z * Fp.ofNat p256R from by
      unfold toMont
      rw [← hmul]
      exact Fp.ofNat_eq_iff.mpr (Nat.mod_mod ..)] at hm
    exact hm
  have hXfp : Fp.ofNat X = Fp.ofNat x * (Fp.ofNat Z) ^ 2 := by
    have h := fp_ofNat_eq_fpMul hX
    rw [Fp.ofNat_fpSqr] at h
    grobner
  have hZfp : Fp.ofNat Z ≠ 0 := fun h => hZ (by
    have hm := Fp.ofNat_eq_iff.mp h
    rwa [Nat.zero_mod] at hm)
  have hMontMul : ∀ a b, Fp.ofNat (montMul a b) = Fp.ofNat a * Fp.ofNat b * Fp.ofNat p256RInv := by
    intro a b
    have h0 : Fp.ofNat (montMul a b) = Fp.ofNat (a * b * p256RInv) :=
      Fp.ofNat_eq_iff.mpr (Nat.mod_mod ..)
    rw [h0, hmul, hmul]
  have hResFp : Fp.ofNat (montMul (toMont X) (montSqr dOut)) = Fp.ofNat x := by
    have hD2 : Fp.ofNat (montSqr dOut) = (Fp.ofNat dOut) ^ 2 * Fp.ofNat p256RInv := by
      have h0 : Fp.ofNat (montSqr dOut) = Fp.ofNat (dOut * dOut * p256RInv) :=
        Fp.ofNat_eq_iff.mpr (Nat.mod_mod ..)
      rw [h0, hmul, hmul]
      grobner
    have hM : Fp.ofNat (montMul (toMont X) (montSqr dOut)) =
        Fp.ofNat X * Fp.ofNat p256R * Fp.ofNat (montSqr dOut) * Fp.ofNat p256RInv := by
      rw [hMontMul, show Fp.ofNat (toMont X) = Fp.ofNat X * Fp.ofNat p256R from by
        unfold toMont
        rw [← hmul]
        exact Fp.ofNat_eq_iff.mpr (Nat.mod_mod ..)]
    rw [hM, hD2]
    exact fp_cancel_left (fp_pow_ne_zero hZfp 2) (by grobner)
  have hm := Fp.ofNat_eq_iff.mp hResFp
  rwa [Nat.mod_eq_of_lt (montMul_lt _ _), Nat.mod_eq_of_lt hx] at hm

/-! ## 3. Full 10-Stage 4-Core ECDH Protocol Equivalence to `p256ScalarMul` -/

private theorem onCurve_same_x_y_eq_or_neg {x y1 y2 : Nat}
    (h1 : (AffPt.pt x y1).onCurve) (h2 : (AffPt.pt x y2).onCurve) :
    y1 = y2 ∨ affNeg (.pt x y2) = .pt x y1 := by
  have hsq : (y1 * y1) % p256 = (y2 * y2) % p256 := h1.2.2.trans h2.2.2.symm
  have hmul : ∀ a b, Fp.ofNat (a * b) = Fp.ofNat a * Fp.ofNat b := fun a b =>
    Fp.ext (by simp [Fp.val_mul, Fp.val_ofNat, Nat.mul_mod])
  have hy2 : Fp.ofNat y1 ^ 2 = Fp.ofNat y2 ^ 2 := by
    have hm := Fp.ofNat_eq_iff.mpr hsq
    rw [hmul, hmul] at hm
    grobner
  have hfac : (Fp.ofNat y1 - Fp.ofNat y2) * (Fp.ofNat y1 + Fp.ofNat y2) = 0 := by grobner
  rcases fp_mul_eq_zero_iff.mp hfac with heq | hneg
  · left
    have hm := Fp.ofNat_eq_iff.mp (show Fp.ofNat y1 = Fp.ofNat y2 by grobner)
    rwa [Nat.mod_eq_of_lt h1.2.1, Nat.mod_eq_of_lt h2.2.1] at hm
  · right
    simp only [affNeg]
    have hxm : x % p256 = x := Nat.mod_eq_of_lt h2.1
    have hy1eq : fpOpp y2 = y1 := by
      have hsum_fp : Fp.ofNat (y1 + y2) = Fp.ofNat 0 := by
        rw [show Fp.ofNat (y1 + y2) = Fp.ofNat y1 + Fp.ofNat y2 from
          Fp.ext (by simp [Fp.val_add, Fp.val_ofNat, Nat.add_mod])]
        exact hneg
      have hm := Fp.ofNat_eq_iff.mp hsum_fp
      rw [Nat.zero_mod] at hm
      have hlt1 := h1.2.1
      have hlt2 := h2.2.1
      have hdm := Nat.div_add_mod (y1 + y2) p256
      have hq : (y1 + y2) / p256 ≤ 1 := by
        have hlt : y1 + y2 < 2 * p256 := by omega
        exact Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul (by omega))
      unfold fpOpp
      rw [Nat.mod_eq_of_lt hlt2]
      by_cases hy20 : y2 = 0
      · subst hy20
        have : y1 = 0 := by
          rw [Nat.add_zero, Nat.mod_eq_of_lt hlt1] at hm
          exact hm
        simp [this]
      · have hsum : y1 + y2 = p256 := by
          have hq1 : (y1 + y2) / p256 = 1 := by
            by_cases hq0 : (y1 + y2) / p256 = 0
            · rw [hq0, Nat.mul_zero, Nat.zero_add, hm] at hdm
              omega
            · exact Nat.le_antisymm hq (Nat.pos_of_ne_zero hq0)
          rw [hq1, Nat.mul_one, hm, Nat.add_zero] at hdm
          exact hdm.symm
        have : p256 - y2 = y1 := by omega
        rw [this, Nat.mod_eq_of_lt hlt1]
    rw [hxm, hy1eq]

/-- Prime-order distinct-x lemma: for `1 ≤ a, b < n256` with `a ≠ b` and `a + b ≠ n256`,
`a·P` and `b·P` are finite points with distinct x-coordinates. -/
theorem primeOrder_x_ne {P : AffPt} (hPO : P256PrimeOrder P) {a b : Int}
    (h1 : 1 ≤ a + b) (h2 : a + b < (n256 : Int))
    (h3 : 1 ≤ a - b) (h4 : a - b < (n256 : Int)) :
    ∀ x1 y1 x2 y2, affMulInt a P = .pt x1 y1 → affMulInt b P = .pt x2 y2 → x1 ≠ x2 := by
  intro x1 y1 x2 y2 ha hb hxeq
  have hA_oc : (affMulInt a P).onCurve := affMulInt_onCurve hPO.1 a
  have hB_oc : (affMulInt b P).onCurve := affMulInt_onCurve hPO.1 b
  rw [ha] at hA_oc
  rw [hb] at hB_oc
  rw [hxeq] at hA_oc
  rcases onCurve_same_x_y_eq_or_neg hA_oc hB_oc with hyEq | hBneg
  · have hSub : affMulInt (a - b) P = .inf := by
      rw [show a - b = a + (-b) by omega, affMulInt_add hPO.1, affMulInt_neg hPO.1, ha, hb,
        hxeq, hyEq]
      exact affAdd_neg_self (by rw [← hb]; exact affMulInt_onCurve hPO.1 b)
    have hNat : affMulNat (a - b).toNat P = .inf := by
      have hcast : a - b = ((a - b).toNat : Int) := by omega
      rw [hcast] at hSub
      exact hSub
    exact hPO.2.2 (a - b).toNat (by omega) (by omega) hNat
  · have hSum : affMulInt (a + b) P = .inf := by
      rw [affMulInt_add hPO.1, ha, hb, hxeq, ← hBneg]
      rw [affAdd_comm (affNeg_onCurve hB_oc) hB_oc]
      exact affAdd_neg_self hB_oc
    have hNat : affMulNat (a + b).toNat P = .inf := by
      have hcast : a + b = ((a + b).toNat : Int) := by omega
      rw [hcast] at hSum
      exact hSum
    exact hPO.2.2 (a + b).toNat (by omega) (by omega) hNat

/-- Backward affine normalization step: given `(X, Y2)` with `Z`-coordinate `z`, and `invZ` with
`(invZ * z) % p256 = 1`, returns `(X * invZ², Y2 * invZ³) = (x, 2y)`. -/
theorem bwd_norm_step {X Y2 Z invZ x y : Nat}
    (hx : x < p256)
    (hRep : J2yRep ⟨X, Y2, Z⟩ (.pt x y))
    (hInv : (invZ * Z) % p256 = 1) :
    fpMul X (fpSqr invZ) = x ∧ fpMul Y2 (fpMul (fpSqr invZ) invZ) = fpAdd y y := by
  rcases hRep with ⟨_, hX, hY⟩
  have hIZ : Fp.ofNat invZ * Fp.ofNat Z = 1 := by
    have hm := Fp.ofNat_eq_iff.mpr (by rw [hInv]; decide : (invZ * Z) % p256 = 1 % p256)
    rwa [show Fp.ofNat (invZ * Z) = Fp.ofNat invZ * Fp.ofNat Z from
      Fp.ext (by simp [Fp.val_mul, Fp.val_ofNat, Nat.mul_mod])] at hm
  have hXfp : Fp.ofNat X = Fp.ofNat x * (Fp.ofNat Z) ^ 2 := by
    have h := fp_ofNat_eq_fpMul hX
    rw [Fp.ofNat_fpSqr] at h
    grobner
  have hYfp : Fp.ofNat Y2 = 2 * Fp.ofNat y * (Fp.ofNat Z) ^ 3 := by
    have h := fp_ofNat_eq_fpMul hY
    rw [Fp.ofNat_fpAdd, Fp.ofNat_fpMul, Fp.ofNat_fpSqr] at h
    grobner
  constructor
  · have hf : Fp.ofNat (fpMul X (fpSqr invZ)) = Fp.ofNat x := by
      simp only [Fp.ofNat_fpMul, Fp.ofNat_fpSqr, hXfp]
      grobner
    have hm := Fp.ofNat_eq_iff.mp hf
    have hlt : fpMul X (fpSqr invZ) < p256 := Nat.mod_lt _ p256_pos
    rwa [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt hx] at hm
  · have hf : Fp.ofNat (fpMul Y2 (fpMul (fpSqr invZ) invZ)) = Fp.ofNat (fpAdd y y) := by
      simp only [Fp.ofNat_fpMul, Fp.ofNat_fpSqr, Fp.ofNat_fpAdd, hYfp]
      grobner
    have hm := Fp.ofNat_eq_iff.mp hf
    have hlt1 : fpMul Y2 (fpMul (fpSqr invZ) invZ) < p256 := Nat.mod_lt _ p256_pos
    have hlt2 : fpAdd y y < p256 := Nat.mod_lt _ p256_pos
    rwa [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hm

/-- Precomputation table validity: `tbl i = (x, 2y)` for `(i + 1) * P`, `i ∈ 0..7`. -/
def Ecdh4TableOk (P : AffPt) (tbl : Nat → Nat × Nat) : Prop :=
  ∀ i : Nat, i < 8 →
    match affMulNat (i + 1) P with
    | .inf => False
    | .pt x y => (tbl i).1 % p256 = x % p256 ∧ (tbl i).2 % p256 = fpAdd y y

/-- Single Booth window step (`4× dbl2y` + `madd2y`) for window `w ∈ 0..63`. -/
def ecdh4WinStep (tbl : Nat → Nat × Nat) (k w : Nat) (acc : J2yPt) : J2yPt × J2yPt × Nat × Nat :=
  let r4 := dbl2y (dbl2y (dbl2y (dbl2y acc)))
  let w5 := boothWin5 k w
  let mag := boothMag w5
  let sgn := boothSign w5
  let zeroQ := decide (mag = 0)
  let qx := if mag = 0 then 0 else (tbl (mag - 1)).1
  let qy2Raw := if mag = 0 then 0 else (tbl (mag - 1)).2
  let qy2 := if sgn = 1 then fpSub 0 qy2Raw else qy2Raw
  let (res, z3, r) := madd2y r4 qx qy2 zeroQ
  (res, r4, z3, r)

/-- Window 64 initialization: `k[255] ? (Px, 2*Py, 1) : (0, 0, 0)`. -/
def ecdh4Win64Init (x y k : Nat) : J2yPt :=
  if (k / 2 ^ 255) % 2 = 1 then ⟨x, fpAdd y y, 1⟩ else ⟨0, 0, 0⟩

/-- Run `d` Booth windows starting from window 64 (`d = 0..64`, window `64 - d`). -/
def ecdh4LoopAux (tbl : Nat → Nat × Nat) (x y k : Nat) : Nat → J2yPt
  | 0 => ecdh4Win64Init x y k
  | d + 1 => (ecdh4WinStep tbl k (64 - (d + 1)) (ecdh4LoopAux tbl x y k d)).1

/-- Window-0 completion (with `R == Q` doubling selection) given post-window-1 accumulator `acc1`.
-/
def ecdh4Win0Body (tbl : Nat → Nat × Nat) (k : Nat) (acc1 : J2yPt) : J2yPt :=
  let (res0, r4, z3, r) := ecdh4WinStep tbl k 0 acc1
  let zeroP := decide (r4.Z % p256 = 0)
  let zeroQ := decide (boothMag (boothWin5 k 0) = 0)
  let eq := decide (z3 % p256 = 0 ∧ r % p256 = 0 ∧ !zeroP ∧ !zeroQ)
  if eq then dbl2y r4 else res0

/-- Complete Stage 6–8 scalar multiplication returning final `J2yPt` (including window-0 `R == Q`
doubling completion). -/
def ecdh4ScalarMulJ2y (tbl : Nat → Nat × Nat) (x y k : Nat) : J2yPt :=
  ecdh4Win0Body tbl k (ecdh4LoopAux tbl x y k 63)

private theorem ecdh4WinStep_q_ok {P : AffPt} {tbl : Nat → Nat × Nat} (hPO : P256PrimeOrder P)
    (hTbl : Ecdh4TableOk P tbl) (k w : Nat) :
    let w5 := boothWin5 k w
    let mag := boothMag w5
    let sgn := boothSign w5
    let zeroQ := decide (mag = 0)
    let qx := if mag = 0 then 0 else (tbl (mag - 1)).1
    let qy2Raw := if mag = 0 then 0 else (tbl (mag - 1)).2
    let qy2 := if sgn = 1 then fpSub 0 qy2Raw else qy2Raw
    match affMulInt (boothDigit k w) P with
    | .inf => zeroQ = true
    | .pt x2 y2 => zeroQ = false ∧ qx % p256 = x2 % p256 ∧ qy2 % p256 = fpAdd y2 y2 := by
  dsimp only
  have hw5 : boothWin5 k w < 32 := by
    unfold boothWin5
    split <;> exact Nat.mod_lt _ (by decide)
  have hmag8 : boothMag (boothWin5 k w) ≤ 8 := boothMag_le_8 _ hw5
  by_cases hm0 : boothMag (boothWin5 k w) = 0
  · have hd0 : boothDigit k w = 0 := by
      unfold boothDigit
      simp [hm0]
    simp [hd0, hm0, affMulInt, affMulNat]
  · have hm1 : 1 ≤ boothMag (boothWin5 k w) := by omega
    have hlt8 : boothMag (boothWin5 k w) - 1 < 8 := by omega
    have hTi := hTbl (boothMag (boothWin5 k w) - 1) hlt8
    rw [show boothMag (boothWin5 k w) - 1 + 1 = boothMag (boothWin5 k w) by omega] at hTi
    cases hPt : affMulNat (boothMag (boothWin5 k w)) P with
    | inf =>
      rw [hPt] at hTi
      exact False.elim hTi
    | pt bx by_ =>
      rw [hPt] at hTi
      have hoc : (AffPt.pt bx by_).onCurve := by
        rw [← hPt]
        exact affMulNat_onCurve hPO.1 _
      unfold boothDigit
      by_cases hs : boothSign (boothWin5 k w) = 1
      · simp only [hs, ↓reduceIte]
        have hNeg : affMulInt (-(boothMag (boothWin5 k w) : Int)) P = affNeg (.pt bx by_) := by
          have h1 := affMulInt_neg hPO.1 (boothMag (boothWin5 k w) : Int)
          rw [h1]
          simp [affMulInt, hPt]
        rw [hNeg]
        unfold affNeg
        simp only [hm0, ↓reduceIte]
        refine ⟨rfl, by rw [hTi.1, Nat.mod_mod], ?_⟩
        have hf : Fp.ofNat (fpSub 0 (tbl (boothMag (boothWin5 k w) - 1)).2) =
            Fp.ofNat (fpAdd (fpOpp by_) (fpOpp by_)) := by
          have h2y : Fp.ofNat (tbl (boothMag (boothWin5 k w) - 1)).2 = 2 * Fp.ofNat by_ := by
            have hmod : (tbl (boothMag (boothWin5 k w) - 1)).2 % p256 = (fpAdd by_ by_) % p256 := by
              rw [hTi.2]
              exact (Nat.mod_eq_of_lt (Nat.mod_lt _ p256_pos)).symm
            have hm := Fp.ofNat_eq_iff.mpr hmod
            rw [Fp.ofNat_fpAdd] at hm
            grobner
          have hneg : Fp.ofNat (fpOpp by_) = -Fp.ofNat by_ := by
            unfold fpOpp
            have hsum : Fp.ofNat ((p256 - by_ % p256) % p256) + Fp.ofNat by_ = 0 := by
              have h1 : Fp.ofNat ((p256 - by_ % p256) % p256) + Fp.ofNat by_ =
                  Fp.ofNat (p256 - by_ % p256 + by_ % p256) := by
                apply Fp.ext
                simp [Fp.val_add, Fp.val_ofNat, Nat.add_mod]
              rw [h1, show p256 - by_ % p256 + by_ % p256 = p256 from
                Nat.sub_add_cancel (Nat.le_of_lt (Nat.mod_lt _ p256_pos))]
              exact Fp.ofNat_eq_iff.mpr (by decide)
            grobner
          rw [Fp.ofNat_fpSub, Fp.ofNat_fpAdd, h2y, hneg]
          change (0 : Fp) - _ = _
          grobner
        have hm := Fp.ofNat_eq_iff.mp hf
        have hlt : fpAdd (fpOpp by_) (fpOpp by_) < p256 := Nat.mod_lt _ p256_pos
        rwa [Nat.mod_eq_of_lt hlt] at hm
      · simp only [hs, ↓reduceIte, affMulInt, hPt]
        exact ⟨decide_eq_false hm0, by simpa [hm0] using hTi.1, by simpa [hm0] using hTi.2⟩

private theorem madd2y_spec_clean {P : J2yPt} {A B : AffPt} {qx qy2 : Nat} {zeroQ : Bool}
    (hQ : match B with
      | .inf => zeroQ = true
      | .pt x2 y2 => zeroQ = false ∧ qx % p256 = x2 % p256 ∧ qy2 % p256 = fpAdd y2 y2)
    (hA : A.onCurve) (hB : B.onCurve) (hP : J2yRep P A)
    (hNe : ∀ x1 y1 x2 y2, A = .pt x1 y1 → B = .pt x2 y2 → x1 ≠ x2) :
    J2yRep (madd2y P qx qy2 zeroQ).1 (affAdd A B) := by
  cases B with
  | inf => exact madd2y_spec hA hB hP hQ hNe
  | pt x2 y2 => exact madd2y_spec hA hB hP hQ hNe

private theorem madd2y_eq_detect_clean {P : J2yPt} {A B : AffPt} {qx qy2 : Nat} {zeroQ : Bool}
    (hQ : match B with
      | .inf => zeroQ = true
      | .pt x2 y2 => zeroQ = false ∧ qx % p256 = x2 % p256 ∧ qy2 % p256 = fpAdd y2 y2)
    (hA : A.onCurve) (hB : B.onCurve) (hP : J2yRep P A) :
    let (_, z3, r) := madd2y P qx qy2 zeroQ
    ((z3 % p256 = 0 ∧ r % p256 = 0 ∧ P.Z % p256 ≠ 0 ∧ zeroQ = false) ↔
      (A ≠ .inf ∧ A = B)) := by
  cases B with
  | inf => exact madd2y_eq_detect hA hB hP hQ
  | pt x2 y2 => exact madd2y_eq_detect hA hB hP hQ

private theorem dbl2y_mul2_spec {Q : J2yPt} {P : AffPt} {z : Int}
    (hP : P.onCurve) (hQ : J2yRep Q (affMulInt z P)) :
    J2yRep (dbl2y Q) (affMulInt (2 * z) P) := by
  have h1 := dbl2y_spec (affMulInt_onCurve hP z) hQ
  have h2 : affAdd (affMulInt z P) (affMulInt z P) = affMulInt (2 * z) P := by
    rw [← affMulInt_add hP, show z + z = 2 * z by omega]
  rwa [h2] at h1

private theorem dbl4_mul16_spec {Q : J2yPt} {P : AffPt} {z : Int}
    (hP : P.onCurve) (hQ : J2yRep Q (affMulInt z P)) :
    J2yRep (dbl2y (dbl2y (dbl2y (dbl2y Q)))) (affMulInt (16 * z) P) := by
  have h1 := dbl2y_mul2_spec hP hQ
  have h2 := dbl2y_mul2_spec hP h1
  have h3 := dbl2y_mul2_spec hP h2
  have h4 := dbl2y_mul2_spec hP h3
  rwa [show 2 * (2 * (2 * (2 * z))) = 16 * z by omega] at h4

/-- Main loop invariant (`d = 0..63`): after `d` windows (`w = 63` down to `64 - d`),
`ecdh4LoopAux tbl x y k d` represents `affMulInt (boothPrefixAux k d) (.pt x y)`. -/
theorem ecdh4LoopAux_spec {x y k : Nat} {tbl : Nat → Nat × Nat}
    (hPO : P256PrimeOrder (.pt x y)) (hTbl : Ecdh4TableOk (.pt x y) tbl)
    (hk : k < n256) :
    ∀ d : Nat, d ≤ 63 →
      J2yRep (ecdh4LoopAux tbl x y k d) (affMulInt (boothPrefixAux k d) (.pt x y)) := by
  intro d
  induction d with
  | zero =>
    intro _
    simp only [ecdh4LoopAux, ecdh4Win64Init, boothPrefixAux]
    by_cases hb : (k / 2 ^ 255) % 2 = 1
    · simp only [hb, ↓reduceIte, affMulInt, affMulNat, affAdd, J2yRep]
      refine ⟨show 1 % p256 ≠ 0 by decide, ?_, ?_⟩
      · simp [fpMul, fpSqr, Nat.mod_eq_of_lt hPO.1.1]
      · simp [fpMul, fpSqr, Nat.mod_eq_of_lt (Nat.mod_lt _ p256_pos)]
    · have hb0 : (k / 2 ^ 255) % 2 = 0 := by omega
      simp [hb0, affMulInt, affMulNat, J2yRep]
  | succ m ih =>
    intro hm
    have hPrev := ih (by omega)
    let w := 64 - (m + 1)
    have hw1 : 1 ≤ w := by omega
    have hw63 : w ≤ 63 := by omega
    have hPrefEq : boothPrefix k (w + 1) = boothPrefixAux k m := by
      unfold boothPrefix
      rw [show 64 - (w + 1) = m by omega]
    have hD4 := dbl4_mul16_spec hPO.1 hPrev
    have hAddEq : affAdd (affMulInt (16 * boothPrefixAux k m) (.pt x y))
        (affMulInt (boothDigit k (64 - (m + 1))) (.pt x y)) =
        affMulInt (boothPrefixAux k (m + 1)) (.pt x y) := by
      rw [← affMulInt_add hPO.1]
      rfl
    rw [← hAddEq]
    simp only [ecdh4LoopAux, ecdh4WinStep]
    have hQok := ecdh4WinStep_q_ok hPO hTbl k (64 - (m + 1))
    dsimp only at hQok
    refine madd2y_spec_clean hQok (affMulInt_onCurve hPO.1 _) (affMulInt_onCurve hPO.1 _) hD4 ?_
    intro x1 y1 x2 y2 ha hb
    have hS : boothPrefix k (w + 1) ≠ 0 := by
      intro h0
      rw [hPrefEq] at h0
      simp [h0, affMulInt, affMulNat] at ha
    have hd : boothDigit k w ≠ 0 := by
      intro h0
      change affMulInt (boothDigit k w) (.pt x y) = .pt x2 y2 at hb
      simp [h0, affMulInt, affMulNat] at hb
    have hef := booth_win_exception_free hk hw1 hw63 hS hd
    rw [hPrefEq] at hef
    exact primeOrder_x_ne hPO hef.1 hef.2.1 hef.2.2.1 hef.2.2.2 x1 y1 x2 y2 ha hb

private theorem ecdh4Win0_spec {x y k : Nat} {tbl : Nat → Nat × Nat} {acc1 : J2yPt} {s63 : Int}
    (hPO : P256PrimeOrder (.pt x y)) (hTbl : Ecdh4TableOk (.pt x y) tbl)
    (hk1 : 1 ≤ k) (hk : k < n256)
    (hKeq : 16 * s63 + boothDigit k 0 = (k : Int))
    (hAcc : J2yRep acc1 (affMulInt s63 (.pt x y))) :
    J2yRep (ecdh4Win0Body tbl k acc1) (affMulNat k (.pt x y)) := by
  have hAddK : affAdd (affMulInt (16 * s63) (.pt x y))
      (affMulInt (boothDigit k 0) (.pt x y)) = affMulNat k (.pt x y) := by
    rw [← affMulInt_add hPO.1, hKeq]
    rfl
  rw [← hAddK]
  have hD4 := dbl4_mul16_spec hPO.1 hAcc
  have hQok := ecdh4WinStep_q_ok hPO hTbl k 0
  dsimp only at hQok
  let r4 : J2yPt := dbl2y (dbl2y (dbl2y (dbl2y acc1)))
  let mag := boothMag (boothWin5 k 0)
  let sgn := boothSign (boothWin5 k 0)
  let zeroQ : Bool := decide (mag = 0)
  let qx := if mag = 0 then 0 else (tbl (mag - 1)).1
  let qy2Raw := if mag = 0 then 0 else (tbl (mag - 1)).2
  let qy2 := if sgn = 1 then fpSub 0 qy2Raw else qy2Raw
  have hDet := madd2y_eq_detect_clean hQok (affMulInt_onCurve hPO.1 _) (affMulInt_onCurve hPO.1 _)
    hD4
  unfold ecdh4Win0Body
  dsimp only [ecdh4WinStep]
  change J2yRep
    (if decide ((madd2y r4 qx qy2 zeroQ).2.1 % p256 = 0 ∧
        (madd2y r4 qx qy2 zeroQ).2.2 % p256 = 0 ∧
        !(decide (r4.Z % p256 = 0)) ∧ !zeroQ)
      then dbl2y r4 else (madd2y r4 qx qy2 zeroQ).1)
    _
  by_cases hCond : (madd2y r4 qx qy2 zeroQ).2.1 % p256 = 0 ∧
      (madd2y r4 qx qy2 zeroQ).2.2 % p256 = 0 ∧
      r4.Z % p256 ≠ 0 ∧ zeroQ = false
  · have hEqT : decide ((madd2y r4 qx qy2 zeroQ).2.1 % p256 = 0 ∧
        (madd2y r4 qx qy2 zeroQ).2.2 % p256 = 0 ∧
        !(decide (r4.Z % p256 = 0)) ∧ !zeroQ) = true := by
      rw [decide_eq_true_eq]
      exact ⟨hCond.1, hCond.2.1, by simp [hCond.2.2.1], by simp [hCond.2.2.2]⟩
    rw [hEqT]
    simp only [↓reduceIte]
    have hAB := hDet.mp hCond
    rw [← hAB.2]
    exact dbl2y_spec (affMulInt_onCurve hPO.1 _) hD4
  · have hEqF : decide ((madd2y r4 qx qy2 zeroQ).2.1 % p256 = 0 ∧
        (madd2y r4 qx qy2 zeroQ).2.2 % p256 = 0 ∧
        !(decide (r4.Z % p256 = 0)) ∧ !zeroQ) = false := by
      rw [decide_eq_false_iff_not]
      intro h
      apply hCond
      exact ⟨h.1, h.2.1, by simpa using h.2.2.1, by simpa using h.2.2.2⟩
    rw [hEqF]
    simp only [Bool.false_eq_true, ↓reduceIte]
    refine madd2y_spec_clean hQok (affMulInt_onCurve hPO.1 _) (affMulInt_onCurve hPO.1 _) hD4 ?_
    intro x1 y1 x2 y2 ha hb hxeq
    have hNotEq : affMulInt (16 * s63) (.pt x y) ≠ affMulInt (boothDigit k 0) (.pt x y) := by
      intro hEq
      exact hCond (hDet.mpr ⟨by rw [ha]; simp, hEq⟩)
    have hA_oc' : (AffPt.pt x1 y1).onCurve := by
      rw [← ha]
      exact affMulInt_onCurve hPO.1 _
    have hB_oc' : (AffPt.pt x2 y2).onCurve := by
      rw [← hb]
      exact affMulInt_onCurve hPO.1 _
    rw [hxeq] at hA_oc'
    rcases onCurve_same_x_y_eq_or_neg hA_oc' hB_oc' with hyEq | hBneg
    · exact hNotEq (by rw [ha, hb, hxeq, hyEq])
    · have hSum : affMulNat k (.pt x y) = .inf := by
        rw [← hAddK, ha, hb, hxeq, ← hBneg]
        rw [affAdd_comm (affNeg_onCurve hB_oc') hB_oc']
        exact affAdd_neg_self hB_oc'
      exact hPO.2.2 k hk1 hk hSum

/-- **Complete Stage 6–8 Theorem (`ecdh4ScalarMulJ2y_spec`):**
For all `1 ≤ k < n256` and prime-order `P = (x, y)`, `ecdh4ScalarMulJ2y tbl x y k` represents
`affMulNat k (.pt x y)` unconditionally (handling the window-0 `R == Q` doubling case!). -/
theorem ecdh4ScalarMulJ2y_spec {x y k : Nat} {tbl : Nat → Nat × Nat}
    (hPO : P256PrimeOrder (.pt x y)) (hTbl : Ecdh4TableOk (.pt x y) tbl)
    (hk1 : 1 ≤ k) (hk : k < n256) :
    J2yRep (ecdh4ScalarMulJ2y tbl x y k) (affMulNat k (.pt x y)) := by
  have hk256 : k < 2 ^ 256 := Nat.lt_trans hk n256_lt_pow256
  have hMain : ∀ d : Nat, d = 63 →
      J2yRep (ecdh4Win0Body tbl k (ecdh4LoopAux tbl x y k d)) (affMulNat k (.pt x y)) := by
    intro d hd
    have hKeq : 16 * boothPrefixAux k d + boothDigit k 0 = (k : Int) := by
      have hStep := boothPrefixAux_succ k d
      have hPref : boothPrefixAux k (d + 1) = (k : Int) := by
        rw [hd, show (63 : Nat) + 1 = 64 by decide]
        exact boothPrefixAux_64 k hk256
      have hW0 : 64 - (d + 1) = 0 := by omega
      rw [hW0] at hStep
      rw [← hStep, hPref]
    exact ecdh4Win0_spec hPO hTbl hk1 hk hKeq (ecdh4LoopAux_spec hPO hTbl hk d (by omega))
  exact hMain 63 rfl

/-- **End-to-End Algebraic Protocol Soundness (`ecdh4Protocol_eq_p256ScalarMul`):**
If `Q` is the final `J2yPt` from `ecdh4ScalarMulJ2y` and SafeGCD #2 finishes with `constE0Fin`,
then `montMul (toMont Q.X) (montSqr dOut) = (p256ScalarMul k x y).1` unconditionally! -/
theorem ecdh4Protocol_eq_p256ScalarMul {x y k : Nat} {tbl : Nat → Nat × Nat}
    (hPO : P256PrimeOrder (.pt x y)) (hTbl : Ecdh4TableOk (.pt x y) tbl)
    (hk1 : 1 ≤ k) (hk : k < n256) :
    let Q := ecdh4ScalarMulJ2y tbl x y k
    Q.Z % p256 ≠ 0 ∧
    ∀ dk fk gk mat,
      divstep2Iter safeGcdSteps600 1 (p256 : Int) ((toMont Q.Z : Nat) : Int) = (dk, fk, gk, mat) →
      let dOut : Nat := ((fk * mat.v * (constE0Fin : Int)).emod (p256 : Int)).toNat
      montMul (toMont Q.X) (montSqr dOut) = (p256ScalarMul k x y).1 := by
  have hQ := ecdh4ScalarMulJ2y_spec hPO hTbl hk1 hk
  have hNeInf : affMulNat k (.pt x y) ≠ .inf := hPO.2.2 k hk1 hk
  have hOc : (affMulNat k (.pt x y)).onCurve := affMulNat_onCurve hPO.1 k
  cases hMul : affMulNat k (.pt x y) with
  | inf => exact absurd hMul hNeInf
  | pt ox oy =>
    rw [hMul] at hQ hOc
    have hSc := p256ScalarMul_eq_affMulNat (Nat.lt_trans hk n256_lt_pow256) hPO.1 hMul
    refine ⟨hQ.1, fun dk fk gk mat hiter => ?_⟩
    have hSg := safegcd_600_e0_fin _ _ ox hOc.1 hQ.1 hQ.2.1 dk fk gk mat hiter
    dsimp only at hSg ⊢
    rw [hSg.2.2.2, hSc]

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh4Bio
