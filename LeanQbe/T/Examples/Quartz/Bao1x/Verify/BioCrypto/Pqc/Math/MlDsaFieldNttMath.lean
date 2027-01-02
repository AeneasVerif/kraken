/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.Math.MlKemNttMath

/-!
# FIPS 204 ML-DSA-{44, 65, 87} Field, NTT, & Kronecker CRT Math (`MlDsaFieldNttMath`)

Pure mathematical foundation (`<= std3`, `0` sorry, `0` Kraken TCB types) for Bao1x ML-DSA:
1. Parameterized FIPS 204 ML-DSA-{44, 65, 87} (`q = 8380417`, `n = 256`, `d = 13`, `ζ = 1753`).
2. Signed 32-bit Dilithium Montgomery reduction & ePrint 2026/1032 exact signed INTT recovery,
   Barrett `reduce32`, Shoup multiplication, and 64-bit / 32-bit Unsigned Plantard mod `8380417`.
3. Generic 8-layer complete 256-point negacyclic NTT/INTT exact round-trip and convolution
   theorems, instantiated for ML-DSA (`q = 8380417, ζ = 1753`) and `NTT-7681` (`p' = 7681, ζ = 62`).
4. Kronecker 32-bit packing (`FNT-257` `sh = 18` & `NTT-769` `sh = 21`), `FNT-257` L0..L2
   power-of-2 twiddles, exact small-prime `c·s₁`/`c·s₂` equivalence, and 2-prime CRT exactness
   for `c·t₀` and `c·(t₀ - s₂)`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.Math

open LeanQbe.T.Examples.BoringSsl.Ref.MlKem768

@[expose] public section

/-! ## 1. FIPS 204 ML-DSA-{44, 65, 87} Constants & Parameter Sets -/

def mldsaQ : Nat := 8380417
def mldsaN : Nat := 256
def mldsaD : Nat := 13
def mldsaZeta : Nat := 1753
def mldsaQInv32 : Nat := 58728449
def mldsaMontR : Nat := 4193792
def mldsaMontR2 : Nat := 2365951
def mldsaInv256 : Nat := 8347681
def mldsaInvPow32 : Nat := 8265825
def mldsaNegInvPow32 : Nat := 114592
def mldsaQInv64 : Nat := 1732267787797143553
def mldsaInvPow64 : Nat := 7593442

def ntt7681Q : Nat := 7681
def ntt7681Zeta : Nat := 62
def ntt7681Inv256 : Nat := 7651

/-- FIPS 204 Table 1 parameter set for ML-DSA (`q = 8380417`, `n = 256`, `d = 13`). -/
structure MlDsaParams where
  k : Nat
  l : Nat
  eta : Nat
  tau : Nat
  lam : Nat
  gamma1 : Nat
  gamma2 : Nat
  beta : Nat
  omega : Nat
  pkBytes : Nat
  skBytes : Nat
  sigBytes : Nat
  deriving DecidableEq, Repr

def mldsa44 : MlDsaParams :=
  ⟨4, 4, 2, 39, 128, 2 ^ 17, (mldsaQ - 1) / 88, 78, 80, 1312, 2560, 2420⟩

def mldsa65 : MlDsaParams :=
  ⟨6, 5, 4, 49, 192, 2 ^ 19, (mldsaQ - 1) / 32, 196, 55, 1952, 4032, 3309⟩

def mldsa87 : MlDsaParams :=
  ⟨8, 7, 2, 60, 256, 2 ^ 19, (mldsaQ - 1) / 32, 120, 75, 2592, 4896, 4627⟩

def MlDsaParams.cTildeBytes (p : MlDsaParams) : Nat := p.lam / 4
def MlDsaParams.w1Div (p : MlDsaParams) : Nat := (mldsaQ - 1) / (2 * p.gamma2)
def MlDsaParams.w1Max (p : MlDsaParams) : Nat := p.w1Div - 1

theorem mldsa_constants_spec :
    mldsaQ = 2 ^ 23 - 2 ^ 13 + 1 ∧ (mldsaQ * mldsaQInv32) % 2 ^ 32 = 1 ∧
    (2 ^ 32 * mldsaInvPow32) % mldsaQ = 1 ∧ (256 * mldsaInv256) % mldsaQ = 1 ∧
    (mldsaQ * mldsaQInv64) % 2 ^ 64 = 1 ∧ (2 ^ 64 * mldsaInvPow64) % mldsaQ = 1 ∧
    2 ^ 32 % mldsaQ = mldsaMontR ∧ 2 ^ 64 % mldsaQ = mldsaMontR2 := by decide

theorem mldsa44_spec :
    mldsa44.beta = mldsa44.tau * mldsa44.eta ∧ mldsa44.gamma2 = 95232 ∧
    mldsa44.w1Div = 44 ∧ mldsa44.w1Max = 43 ∧ mldsa44.cTildeBytes = 32 ∧
    2 * mldsa44.gamma2 * mldsa44.w1Div = mldsaQ - 1 := by decide

theorem mldsa65_spec :
    mldsa65.beta = mldsa65.tau * mldsa65.eta ∧ mldsa65.gamma2 = 261888 ∧
    mldsa65.w1Div = 16 ∧ mldsa65.w1Max = 15 ∧ mldsa65.cTildeBytes = 48 ∧
    2 * mldsa65.gamma2 * mldsa65.w1Div = mldsaQ - 1 := by decide

theorem mldsa87_spec :
    mldsa87.beta = mldsa87.tau * mldsa87.eta ∧ mldsa87.gamma2 = 261888 ∧
    mldsa87.w1Div = 16 ∧ mldsa87.w1Max = 15 ∧ mldsa87.cTildeBytes = 64 ∧
    2 * mldsa87.gamma2 * mldsa87.w1Div = mldsaQ - 1 := by decide

/-! ## 2. Centered Remainder, Montgomery, Barrett, Shoup, & Plantard mod `8380417` -/

/-- FIPS 204 §2.3 centered remainder `r mod^{±} m` in `(-(m-1)/2, m/2]` (for `m > 0`). -/
def modPm (r m : Int) : Int :=
  let x := r % m
  if x > m / 2 then x - m else x

theorem modPm_emod (r m : Int) (_hm : 0 < m) : modPm r m % m = r % m := by
  unfold modPm
  dsimp only
  split
  · rw [Int.sub_eq_add_neg, show -(m : Int) = m * (-1) by omega, Int.add_mul_emod_self_left,
      Int.emod_emod]
  · exact Int.emod_emod r m

theorem modPm_bounds (r m : Int) (hm : 0 < m) :
    -(m - 1) / 2 ≤ modPm r m ∧ modPm r m ≤ m / 2 ∧
    -m / 2 ≤ modPm r m ∧ 2 * modPm r m > -m ∧ 2 * modPm r m ≤ m := by
  unfold modPm
  dsimp only
  have h1 : 0 ≤ r % m := Int.emod_nonneg r (by omega)
  have h2 : r % m < m := Int.emod_lt_of_pos r hm
  split <;> omega

theorem modPm_eq_self (r m : Int) (hm : 0 < m) (hlo : -m < 2 * r) (hhi : 2 * r ≤ m) :
    modPm r m = r := by
  unfold modPm
  dsimp only
  by_cases hr : 0 ≤ r
  · have hlt : r < m := by omega
    rw [Int.emod_eq_of_lt hr hlt]
    split <;> omega
  · have hre : r % m = r + m := by
      have h1 : r = (r + m) + m * (-1) := by omega
      conv =>
        lhs
        rw [h1]
      rw [Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]
    rw [hre]
    split <;> omega

/-- Exact unique signed recovery theorem (used by ePrint 2026/1032 INTT & small-prime CRT):
if `r ≡ v (mod q)`, `|r| < q - B`, and `|v| ≤ B`, then `r = v`. -/
theorem signed_unique_recovery (q B r v : Int) (hq : 0 < q)
    (hcongr : r % q = v % q)
    (hr1 : -(q - B) < r) (hr2 : r < q - B)
    (hv1 : -B ≤ v) (hv2 : v ≤ B) : r = v := by
  have hsub : (r - v) % q = 0 := by
    rw [Int.sub_emod, hcongr, Int.sub_self, Int.zero_emod]
  have hdm := Int.mul_ediv_add_emod (r - v) q
  rw [hsub, Int.add_zero] at hdm
  by_cases hpos : (r - v) / q ≥ 1
  · have := Int.mul_le_mul_of_nonneg_left hpos (by omega : 0 ≤ q)
    omega
  · by_cases hneg : (r - v) / q ≤ -1
    · have := Int.mul_le_mul_of_nonneg_left hneg (by omega : 0 ≤ q)
      omega
    · rw [show (r - v) / q = 0 by omega, Int.mul_zero] at hdm
      omega

/-- Signed 32-bit wrap `s32(x) ∈ [-2^31, 2^31 - 1]` with `s32(x) ≡ x (mod 2^32)`. -/
def s32 (x : Int) : Int :=
  let u := x % 2 ^ 32
  if u ≥ 2 ^ 31 then u - 2 ^ 32 else u

theorem s32_bounds (x : Int) : -(2 ^ 31 : Int) ≤ s32 x ∧ s32 x < 2 ^ 31 := by
  unfold s32
  dsimp only
  have h1 : 0 ≤ x % (2 ^ 32 : Int) := Int.emod_nonneg x (by decide)
  have h2 : x % (2 ^ 32 : Int) < 2 ^ 32 := Int.emod_lt_of_pos x (by decide)
  split <;> omega

theorem s32_emod (x : Int) : s32 x % 2 ^ 32 = x % 2 ^ 32 := by
  unfold s32
  dsimp only
  split
  · rw [Int.sub_eq_add_neg, show -(2 ^ 32 : Int) = (2 ^ 32 : Int) * (-1) by decide,
      Int.add_mul_emod_self_left, Int.emod_emod]
  · exact Int.emod_emod x _

/-- Signed 32-bit Dilithium Montgomery reduction `(a - s32(a * QINV) * Q) / 2^32`. -/
def montReduce (a : Int) : Int :=
  (a - s32 (a * mldsaQInv32) * mldsaQ) / 2 ^ 32

/-- Signed Dilithium Montgomery multiplication `a * b * 2⁻³² mod q`. -/
def montMul (a b : Int) : Int := montReduce (a * b)

theorem montReduce_exact_div (a : Int) :
    montReduce a * 2 ^ 32 = a - s32 (a * mldsaQInv32) * mldsaQ := by
  unfold montReduce
  have hdiv : (a - s32 (a * mldsaQInv32) * mldsaQ) % 2 ^ 32 = 0 := by
    rw [Int.sub_emod, Int.mul_emod, s32_emod, ← Int.mul_emod, Int.mul_assoc,
      Int.mul_emod a, show ((mldsaQInv32 : Int) * (mldsaQ : Int)) % 2 ^ 32 = 1 by decide,
      Int.mul_one, Int.emod_emod, Int.sub_self, Int.zero_emod]
  have hdm := Int.mul_ediv_add_emod (a - s32 (a * mldsaQInv32) * mldsaQ) (2 ^ 32)
  rw [hdiv, Int.add_zero, Int.mul_comm] at hdm
  exact hdm

theorem montReduce_congr (a : Int) :
    (montReduce a * 2 ^ 32) % mldsaQ = a % mldsaQ ∧
    montReduce a % mldsaQ = (a * mldsaInvPow32) % mldsaQ := by
  have h1 : (montReduce a * 2 ^ 32) % mldsaQ = a % mldsaQ := by
    rw [montReduce_exact_div, Int.sub_eq_add_neg,
      show -(s32 (a * mldsaQInv32) * (mldsaQ : Int)) = (mldsaQ : Int) * (-s32 (a * mldsaQInv32)) by
        grind, Int.add_mul_emod_self_left]
  refine ⟨h1, ?_⟩
  have hinv : ((2 ^ 32 : Int) * (mldsaInvPow32 : Int)) % (mldsaQ : Int) = 1 := by decide
  have hl : (montReduce a * 2 ^ 32 * mldsaInvPow32) % mldsaQ = montReduce a % mldsaQ := by
    rw [Int.mul_assoc, Int.mul_emod, hinv, Int.mul_one, Int.emod_emod]
  rw [← hl, Int.mul_emod (montReduce a * 2 ^ 32), h1, ← Int.mul_emod]

theorem montReduce_abs_lt (a : Int) (ha1 : -(2 ^ 31 * (mldsaQ : Int)) < a)
    (ha2 : a < 2 ^ 31 * (mldsaQ : Int)) :
    -(mldsaQ : Int) < montReduce a ∧ montReduce a < mldsaQ := by
  have hdiv := montReduce_exact_div a
  have ht := s32_bounds (a * mldsaQInv32)
  dsimp only [mldsaQ] at hdiv ha1 ha2 ⊢
  omega

/-- ePrint 2026/1032 signed INTT final-layer recovery theorem:
for `|x| ≤ 256 * q` and `|fInv| ≤ q / 2`, `|montMul x fInv| < 0.75 * q < q - 245880`,
so exact recovery of `c·t₀` and `c·(t₀ - s₂)` (`|v| ≤ 245880`) requires ZERO `caddq`! -/
theorem eprint2026_1032_montMul_recovery (x fInv v : Int)
    (hx1 : -(256 * (mldsaQ : Int)) ≤ x) (hx2 : x ≤ 256 * (mldsaQ : Int))
    (hf1 : -((mldsaQ : Int) / 2) ≤ fInv) (hf2 : fInv ≤ (mldsaQ : Int) / 2)
    (hv1 : -245880 ≤ v) (hv2 : v ≤ 245880)
    (hcongr : montMul x fInv % mldsaQ = v % mldsaQ) :
    montMul x fInv = v := by
  have hprod : -(256 * (mldsaQ : Int) * ((mldsaQ : Int) / 2)) ≤ x * fInv ∧
      x * fInv ≤ 256 * (mldsaQ : Int) * ((mldsaQ : Int) / 2) := by
    have hax : x.natAbs ≤ 256 * mldsaQ := by omega
    have haf : fInv.natAbs ≤ mldsaQ / 2 := by omega
    have hmul : (x * fInv).natAbs ≤ (256 * mldsaQ) * (mldsaQ / 2) := by
      rw [Int.natAbs_mul]
      exact Nat.mul_le_mul hax haf
    dsimp only [mldsaQ] at hmul ⊢
    omega
  have hdiv := montReduce_exact_div (x * fInv)
  have ht := s32_bounds (x * fInv * mldsaQInv32)
  have hlt : -((mldsaQ : Int) - 245880) < montMul x fInv ∧
      montMul x fInv < (mldsaQ : Int) - 245880 := by
    unfold montMul
    dsimp only [mldsaQ] at hprod hdiv ⊢
    omega
  exact signed_unique_recovery mldsaQ 245880 (montMul x fInv) v (by decide) hcongr
    hlt.1 hlt.2 hv1 hv2

/-- Dilithium Barrett reduction `reduce32(a) = a - ⌊(a + 2^22) / 2^23⌋ * q`. -/
def barrettReduce32 (a : Int) : Int :=
  let t := (a + 2 ^ 22) / 2 ^ 23
  a - t * mldsaQ

theorem barrettReduce32_congr (a : Int) :
    barrettReduce32 a % mldsaQ = a % mldsaQ := by
  unfold barrettReduce32
  dsimp only
  rw [Int.sub_eq_add_neg,
    show -((a + 2 ^ 22) / 2 ^ 23 * (mldsaQ : Int)) = (mldsaQ : Int) * (-((a + 2 ^ 22) / 2 ^ 23)) by
      grind, Int.add_mul_emod_self_left]

theorem barrettReduce32_bounds (a : Int) (ha1 : -(2 ^ 31 : Int) ≤ a) (ha2 : a < 2 ^ 31) :
    -(6291200 : Int) ≤ barrettReduce32 a ∧ barrettReduce32 a ≤ 6291200 ∧
    -(mldsaQ : Int) < barrettReduce32 a ∧ barrettReduce32 a < mldsaQ := by
  unfold barrettReduce32 mldsaQ
  dsimp only
  omega

/-- Shoup modular multiplication `a * b - ⌊(a * b') / 2^32⌋ * q` (`b' = ⌊b * 2^32 / q⌋`). -/
def shoupMul (q a b bPrime : Nat) : Nat :=
  a * b - ((a * bPrime) / 2 ^ 32) * q

theorem shoupMul_exact (q a b : Nat) (hq : 0 < q) (ha : a < 2 ^ 32) :
    let bPrime := (b * 2 ^ 32) / q
    shoupMul q a b bPrime % q = (a * b) % q ∧ shoupMul q a b bPrime < 2 * q := by
  dsimp only [shoupMul]
  let bp := (b * 2 ^ 32) / q
  let qe := (a * bp) / 2 ^ 32
  have hbp_le : bp * q ≤ b * 2 ^ 32 := by
    rw [Nat.mul_comm]
    exact Nat.mul_div_le _ _
  have hbp_gt : b * 2 ^ 32 < (bp + 1) * q := by
    have hdm : q * bp + (b * 2 ^ 32) % q = b * 2 ^ 32 := Nat.div_add_mod (b * 2 ^ 32) q
    have hlt := Nat.mod_lt (b * 2 ^ 32) hq
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm bp q]
    omega
  have hq1 : qe * 2 ^ 32 ≤ a * bp := by
    rw [Nat.mul_comm]
    exact Nat.mul_div_le _ _
  have hq2 : a * bp < (qe + 1) * 2 ^ 32 := by
    have hdm := Nat.div_add_mod (a * bp) (2 ^ 32)
    have hlt := Nat.mod_lt (a * bp) (by decide : 0 < 2 ^ 32)
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm _ (2 ^ 32)]
    omega
  have hqest_le : qe * q ≤ a * b := by
    have h4 : qe * q * 2 ^ 32 ≤ a * b * 2 ^ 32 := by
      rw [show qe * q * 2 ^ 32 = qe * 2 ^ 32 * q by ac_rfl,
        show a * b * 2 ^ 32 = a * (b * 2 ^ 32) by ac_rfl]
      exact Nat.le_trans (Nat.mul_le_mul_right q hq1) (by
        rw [Nat.mul_assoc]
        exact Nat.mul_le_mul_left a hbp_le)
    exact Nat.le_of_mul_le_mul_right h4 (by decide : 0 < 2 ^ 32)
  have hqest_hi : a * b - qe * q < 2 * q := by
    have h2 : a * (b * 2 ^ 32) ≤ a * bp * q + a * q := by
      have hm := Nat.mul_le_mul_left a (Nat.le_of_lt hbp_gt)
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_add, ← Nat.mul_assoc a bp] at hm
      exact hm
    have h5 : a * b * 2 ^ 32 < (qe * q + 2 * q) * 2 ^ 32 := by
      have hrr : (qe * q + 2 * q) * 2 ^ 32 = (qe + 1) * 2 ^ 32 * q + 2 ^ 32 * q := by
        rw [Nat.add_mul, Nat.add_mul, Nat.one_mul, Nat.add_mul _ (2 ^ 32) q, Nat.add_assoc,
          show qe * q * 2 ^ 32 = qe * 2 ^ 32 * q by ac_rfl,
          show 2 * q * 2 ^ 32 = 2 ^ 32 * q + 2 ^ 32 * q by
            rw [Nat.two_mul, Nat.add_mul]
            ac_rfl]
      rw [show a * b * 2 ^ 32 = a * (b * 2 ^ 32) by ac_rfl, hrr]
      exact Nat.lt_of_le_of_lt h2
        (Nat.add_lt_add (Nat.mul_lt_mul_of_pos_right hq2 hq) (Nat.mul_lt_mul_of_pos_right ha hq))
    have h6 := Nat.lt_of_mul_lt_mul_right h5
    omega
  refine ⟨?_, hqest_hi⟩
  have hmod := Nat.add_mul_mod_self_right (a * b - qe * q) qe q
  rw [Nat.sub_add_cancel hqest_le] at hmod
  exact hmod.symm

/-- 64-bit Unsigned Plantard step for 23-bit `mldsaQ = 8380417`:
`((a * zu) mod 2^64 * q) / 2^64`. -/
def plantardU64 (q a zu : Nat) : Nat :=
  ((a * zu) % 2 ^ 64 * q) / 2 ^ 64

def makePlantardZu64 (q qInv64 z : Nat) : Nat :=
  let b := (q - (z * 2 ^ 64) % q) % q
  (b * qInv64) % 2 ^ 64

theorem plantardU64_lt (q a zu : Nat) (hq : 0 < q) : plantardU64 q a zu < q := by
  unfold plantardU64
  have hlt : (a * zu) % 2 ^ 64 < 2 ^ 64 := Nat.mod_lt _ (by decide)
  exact Nat.div_lt_of_lt_mul (Nat.mul_lt_mul_of_pos_right hlt hq)

theorem plantardU64_eq_mul_mod (q qInv64 rInv64 a z : Nat)
    (hq : 0 < q) (hinv : (q * qInv64) % 2 ^ 64 = 1) (hr : (2 ^ 64 * rInv64) % q = 1)
    (ha : a * (q - 1) < 2 ^ 64) :
    plantardU64 q a (makePlantardZu64 q qInv64 z) = (a * z) % q :=
  plantardU_radix_mul_mod (2 ^ 64) q qInv64 rInv64 a z (by decide) hq hinv hr ha

/-- ML-DSA `q = 8380417` 64-bit Unsigned Plantard exactness for ALL `a < 2^32`, plus 32-bit
Unsigned Plantard exactness for `a ≤ 512`. -/
theorem mldsa_plantardU64_exact (a z : Nat) (ha : a ≤ 2 ^ 32) :
    plantardU64 mldsaQ a (makePlantardZu64 mldsaQ mldsaQInv64 z) = (a * z) % mldsaQ ∧
    plantardU64 mldsaQ a (makePlantardZu64 mldsaQ mldsaQInv64 z) < mldsaQ :=
  ⟨plantardU64_eq_mul_mod mldsaQ mldsaQInv64 mldsaInvPow64 a z (by decide)
      mldsa_constants_spec.2.2.2.2.1 mldsa_constants_spec.2.2.2.2.2.1
      (by
        dsimp only [mldsaQ]
        omega),
   plantardU64_lt mldsaQ a _ (by decide)⟩

theorem mldsa_plantardU32_exact (a z : Nat) (ha : a ≤ 512) :
    plantardU mldsaQ a (makePlantardZu mldsaQ mldsaQInv32 z) = (a * z) % mldsaQ ∧
    plantardU mldsaQ a (makePlantardZu mldsaQ mldsaQInv32 z) < mldsaQ :=
  ⟨plantardU_eq_mul_mod mldsaQ mldsaQInv32 mldsaInvPow32 a z (by decide)
      mldsa_constants_spec.2.1 mldsa_constants_spec.2.2.1 (by
        dsimp only [mldsaQ]
        omega),
   plantardU_lt mldsaQ a _ (by decide)⟩

/-! ## 3. Generic 8-Layer Complete 256-Point Negacyclic NTT / INTT & Convolution -/

/-- 8-bit bit-reversal `BitRev_8(x)` (FIPS 204 §4.3). -/
def bitRev8 (x : Nat) : Nat :=
  let b0 := (x / 1) % 2
  let b1 := (x / 2) % 2
  let b2 := (x / 4) % 2
  let b3 := (x / 8) % 2
  let b4 := (x / 16) % 2
  let b5 := (x / 32) % 2
  let b6 := (x / 64) % 2
  let b7 := (x / 128) % 2
  b0 * 128 + b1 * 64 + b2 * 32 + b3 * 16 + b4 * 8 + b5 * 4 + b6 * 2 + b7

/-- On-the-fly L7 twiddle derivation identity (`ntt_compact`):
`bitRev8 (128 + k) = bitRev8 k + 1`, so `ζ^{bitRev8(128 + k)} = ζ^{bitRev8(k)} · ζ`. -/
theorem bitRev8_l7_derive (k : Nat) (hk : k < 128) : bitRev8 (128 + k) = bitRev8 k + 1 := by
  unfold bitRev8
  dsimp only
  omega

/-- Forward 8-layer NTT twiddle `ζ^{BitRev_8(i)} mod q`. -/
def ntt8RootQ (q ζ i : Nat) : Nat := powMod ζ (bitRev8 i) q

/-- Inverse 8-layer NTT twiddle `ζ^{512 - BitRev_8(i)} mod q`. -/
def invNtt8RootQ (q ζ i : Nat) : Nat := powMod ζ (512 - bitRev8 i) q

/-- Evaluation point root `ζ^{2·BitRev_8(i) + 1} mod q`. -/
def eval8RootQ (q ζ i : Nat) : Nat := powMod ζ (2 * bitRev8 i + 1) q

/-- Single Cooley-Tukey layer of 8-layer complete NTT modulo `q`. -/
def ntt8LayerQ (q ζ : Nat) (f : Poly) (step offset : Nat) : Poly :=
  ctLayerGen q (ntt8RootQ q ζ) f step offset

/-- Generic 8-layer complete forward NTT modulo `q` (FIPS 204 Algorithm 41). -/
def ntt8Q (q ζ : Nat) (f : Poly) : Poly :=
  let layers := [(1, 128), (2, 64), (4, 32), (8, 16), (16, 8), (32, 4), (64, 2), (128, 1)]
  layers.foldl (fun acc (step, off) => ntt8LayerQ q ζ acc step off) (f.map (· % q))

/-- Single Gentleman-Sande layer of 8-layer complete inverse NTT modulo `q`. -/
def invNtt8LayerQ (q ζ : Nat) (f : Poly) (step offset : Nat) : Poly :=
  gsLayerGen q (invNtt8RootQ q ζ) f step offset

/-- Generic 8-layer complete inverse NTT modulo `q` scaled by `inv256` (FIPS 204 Algorithm 42). -/
def invNtt8Q (q ζ inv256 : Nat) (f : Poly) : Poly :=
  let layers := [(128, 1), (64, 2), (32, 4), (16, 8), (8, 16), (4, 32), (2, 64), (1, 128)]
  let raw := layers.foldl (fun acc (step, off) => invNtt8LayerQ q ζ acc step off) (f.map (· % q))
  raw.map fun c => (c * inv256) % q

/-- Pointwise multiplication in 8-layer NTT domain modulo `q`. -/
def pointwiseMulQ (q : Nat) (f g : Poly) : Poly :=
  (List.range mldsaN).map fun i => (f.getD i 0 * g.getD i 0) % q

/-- FIPS 204 ML-DSA (`q = 8380417`) NTT, INTT, and pointwise product. -/
def mldsaNtt (f : Poly) : Poly := ntt8Q mldsaQ mldsaZeta f
def mldsaInvNtt (f : Poly) : Poly := invNtt8Q mldsaQ mldsaZeta mldsaInv256 f
def mldsaPointwiseMul (f g : Poly) : Poly := pointwiseMulQ mldsaQ f g

private theorem bitRev8_lt_256 (i : Nat) : bitRev8 i < 256 := by
  unfold bitRev8
  dsimp only
  omega

/-- FIPS 204 descending-index twiddle identity:
`bitRev8 (step + blk) + bitRev8 (2 * step - 1 - blk) = 256`, confirming that
`-ZETAS[2 * step - 1 - blk] ≡ ZETAS[step + blk]⁻¹ (mod q)` in Algorithm 42! -/
private theorem bitRev8_inv_pair_fin :
    ∀ (L : Fin 8) (blk : Fin 128),
      blk.val < 2 ^ L.val →
      bitRev8 (2 ^ L.val + blk.val) + bitRev8 (2 * 2 ^ L.val - 1 - blk.val) = 256 := by
  decide +kernel

private theorem mul_q_sub_one_mod (q x : Nat) (hq : 1 < q) (hx : x < q) :
    (x * (q - 1)) % q = (q - x) % q := by
  apply mod_eq_of_add_mod_zero q (x * (q - 1)) (q - x) x (by omega)
  · rw [Nat.mul_sub, Nat.mul_one, Nat.sub_add_cancel (Nat.le_mul_of_pos_right x (by omega)),
      Nat.mul_mod_left]
  · rw [Nat.sub_add_cancel (Nat.le_of_lt hx), Nat.mod_self]

theorem invNtt8RootQ_eq_neg_desc (q ζ L blk : Nat) (hq : 1 < q)
    (hneg : powMod ζ 256 q = q - 1) (_hper : powMod ζ 512 q = 1)
    (hL : L < 8) (hblk : blk < 2 ^ L) :
    invNtt8RootQ q ζ (2 ^ L + blk) =
      (q - ntt8RootQ q ζ (2 * 2 ^ L - 1 - blk) % q) % q := by
  have hsum := bitRev8_inv_pair_fin ⟨L, hL⟩ ⟨blk, by
    have hle : 2 ^ L ≤ 2 ^ 7 := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
    omega⟩ hblk
  dsimp only at hsum
  unfold invNtt8RootQ ntt8RootQ
  rw [show 512 - bitRev8 (2 ^ L + blk) = bitRev8 (2 * 2 ^ L - 1 - blk) + 256 by omega,
    powMod_add ζ _ 256 q hq, hneg, powMod_eq_mod_exp ζ _ q hq]
  have hx : ζ ^ bitRev8 (2 * 2 ^ L - 1 - blk) % q < q := Nat.mod_lt _ (by omega)
  rw [Nat.mod_eq_of_lt hx]
  exact mul_q_sub_one_mod q _ hq hx

theorem ntt8RootQ_mul_invNtt8RootQ (q ζ i : Nat) (hq : 1 < q) (hper : powMod ζ 512 q = 1) :
    (ntt8RootQ q ζ i * invNtt8RootQ q ζ i) % q = 1 := by
  unfold ntt8RootQ invNtt8RootQ
  rw [← powMod_add ζ _ _ q hq]
  have hlt := bitRev8_lt_256 i
  rw [show bitRev8 i + (512 - bitRev8 i) = 512 by omega, hper]

theorem ntt8LayerQ_length (q ζ : Nat) (f : Poly) (step offset : Nat) :
    (ntt8LayerQ q ζ f step offset).length = mldsaN :=
  ctLayerGen_length q _ f step offset

theorem invNtt8LayerQ_length (q ζ : Nat) (f : Poly) (step offset : Nat) :
    (invNtt8LayerQ q ζ f step offset).length = mldsaN :=
  gsLayerGen_length q _ f step offset

theorem ntt8Q_length (q ζ : Nat) (f : Poly) : (ntt8Q q ζ f).length = mldsaN := by
  simp [ntt8Q, ntt8LayerQ, ctLayerGen, mlkemN, mldsaN]

theorem invNtt8Q_length (q ζ inv256 : Nat) (f : Poly) :
    (invNtt8Q q ζ inv256 f).length = mldsaN := by
  simp [invNtt8Q, invNtt8LayerQ, gsLayerGen, mlkemN, mldsaN]

theorem pointwiseMulQ_length (q : Nat) (f g : Poly) : (pointwiseMulQ q f g).length = mldsaN := by
  simp [pointwiseMulQ]

private theorem getD_ntt8LayerQ (q ζ : Nat) (f : Poly) (step offset idx : Nat) (hi : idx < mldsaN) :
    (ntt8LayerQ q ζ f step offset).getD idx 0 =
      if idx % (2 * offset) < offset then
        (f.getD idx 0 + ntt8RootQ q ζ (step + idx / (2 * offset)) * f.getD (idx + offset) 0) % q
      else
        (f.getD (idx - offset) 0 + q -
          (ntt8RootQ q ζ (step + idx / (2 * offset)) * f.getD idx 0) % q) % q :=
  getD_ctLayerGen q (ntt8RootQ q ζ) f step offset idx hi

private theorem ntt8_layers_valid (q ζ : Nat) (hq : 1 < q) (hper : powMod ζ 512 q = 1) :
    ∀ p ∈ ([(1, 128), (2, 64), (4, 32), (8, 16), (16, 8), (32, 4), (64, 2), (128, 1)] :
      List (Nat × Nat)),
      0 < p.2 ∧ p.1 * (2 * p.2) = mlkemN ∧
      ∀ blk < p.1, (ntt8RootQ q ζ (p.1 + blk) * invNtt8RootQ q ζ (p.1 + blk)) % q = 1 := by
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨by decide, by decide, fun blk _ => ntt8RootQ_mul_invNtt8RootQ q ζ _ hq hper⟩

/-- Generic 8-layer complete NTT/INTT round-trip: `invNtt8Q (ntt8Q f) = f`. -/
theorem invNtt8Q_ntt8Q_roundtrip (q ζ inv256 : Nat) (f : Poly)
    (hq : 1 < q) (hper : powMod ζ 512 q = 1) (hinv : (256 * inv256) % q = 1)
    (hl : f.length = mldsaN) (hcan : ∀ i < mldsaN, f.getD i 0 < q) :
    invNtt8Q q ζ inv256 (ntt8Q q ζ f) = f := by
  have hfmod := map_mod_eq_self q f hl hcan
  have hntt_can : ∀ i < mlkemN, (ntt8Q q ζ f).getD i 0 < q := by
    intro i hi
    unfold ntt8Q ntt8LayerQ
    simp only [List.foldl_cons, List.foldl_nil]
    rw [getD_ctLayerGen _ _ _ _ _ _ hi]
    split <;> exact Nat.mod_lt _ (by omega)
  have hmap : (ntt8Q q ζ f).map (· % q) = ntt8Q q ζ f :=
    map_mod_eq_self q _ (ntt8Q_length _ _ _) hntt_can
  unfold invNtt8Q
  dsimp only
  rw [hmap]
  unfold ntt8Q
  dsimp only
  rw [hfmod]
  change ([(1, 128), (2, 64), (4, 32), (8, 16), (16, 8), (32, 4), (64, 2), (128, 1)].reverse.foldl
    (fun acc p => gsLayerGen q (invNtt8RootQ q ζ) acc p.1 p.2)
    ([(1, 128), (2, 64), (4, 32), (8, 16), (16, 8), (32, 4), (64, 2), (128, 1)].foldl
      (fun acc p => ctLayerGen q (ntt8RootQ q ζ) acc p.1 p.2) f)).map
    (fun c => (c * inv256) % q) = f
  rw [gsStack_ctStack q (ntt8RootQ q ζ) (invNtt8RootQ q ζ) _ f hq hl hcan
      (ntt8_layers_valid q ζ hq hper), map_scale_comp]
  have h256 : ∀ x, (x * (2 ^ 8 * inv256)) % q = x % q := fun x => by
    rw [Nat.mul_mod, show 2 ^ 8 * inv256 = 256 * inv256 from rfl, hinv, Nat.mul_one, Nat.mod_mod]
  simpa only [List.length_cons, List.length_nil, h256] using hfmod

/-- Generic 8-layer complete INTT/NTT round-trip: `ntt8Q (invNtt8Q f) = f`. -/
theorem ntt8Q_invNtt8Q_roundtrip (q ζ inv256 : Nat) (f : Poly)
    (hq : 1 < q) (hper : powMod ζ 512 q = 1) (hinv : (256 * inv256) % q = 1)
    (hl : f.length = mldsaN) (hcan : ∀ i < mldsaN, f.getD i 0 < q) :
    ntt8Q q ζ (invNtt8Q q ζ inv256 f) = f := by
  have hfmod := map_mod_eq_self q f hl hcan
  have hlayers := ntt8_layers_valid q ζ hq hper
  let ls : List (Nat × Nat) :=
    [(1, 128), (2, 64), (4, 32), (8, 16), (16, 8), (32, 4), (64, 2), (128, 1)]
  have hraw_len : (ls.reverse.foldl (fun acc p => gsLayerGen q (invNtt8RootQ q ζ) acc p.1 p.2)
      f).length = mlkemN := by
    simp [ls, gsLayerGen]
  unfold ntt8Q invNtt8Q
  dsimp only
  rw [hfmod]
  have hmod_idem : ∀ (g : Poly), (g.map fun c => (c * inv256) % q).map (· % q) =
      g.map fun c => (c * inv256) % q := fun g => by
    rw [List.map_map]
    exact List.map_congr_left fun _ _ => Nat.mod_mod _ _
  rw [hmod_idem]
  change ls.foldl (fun acc p => ctLayerGen q (ntt8RootQ q ζ) acc p.1 p.2)
    ((ls.reverse.foldl (fun acc p => gsLayerGen q (invNtt8RootQ q ζ) acc p.1 p.2) f).map
      fun c => (c * inv256) % q) = f
  rw [ctStack_scale q inv256 _ ls _ (by omega) hraw_len
      (fun x hx => ⟨(hlayers x hx).1, (hlayers x hx).2.1⟩),
    ctStack_gsStack q (ntt8RootQ q ζ) (invNtt8RootQ q ζ) ls f hq hl hcan hlayers, map_scale_comp]
  have h256 : ∀ x, (x * (2 ^ 8 * inv256)) % q = x % q := fun x => by
    rw [Nat.mul_mod, show 2 ^ 8 * inv256 = 256 * inv256 from rfl, hinv, Nat.mul_one, Nat.mod_mod]
  simpa only [ls, List.length_cons, List.length_nil, h256] using hfmod

private theorem ntt8_exp_id_fin :
    ∀ (L : Fin 8) (i : Fin 256),
      let step := 2 ^ L.val
      let m := 2 ^ (7 - L.val)
      (m * (2 * bitRev8 i.val + 1)) % 512 =
        (bitRev8 (step + i.val / (2 * m)) + 256 * ((i.val / m) % 2)) % 512 := by
  decide +kernel

private theorem eval8RootQ_pow_layer (q ζ : Nat) (hq : 1 < q)
    (hneg : powMod ζ 256 q = q - 1) (hper : powMod ζ 512 q = 1)
    (L i : Nat) (hL : L < 8) (hi : i < 256) :
    let step := 2 ^ L
    let m := 2 ^ (7 - L)
    let r := ntt8RootQ q ζ (step + i / (2 * m))
    powMod (eval8RootQ q ζ i) m q =
      if (i / m) % 2 = 0 then r % q else (q - r % q) % q := by
  dsimp only [eval8RootQ, ntt8RootQ]
  rw [← powMod_mul ζ (2 * bitRev8 i + 1) (2 ^ (7 - L)) q hq,
    Nat.mul_comm (2 * bitRev8 i + 1), powMod_mod_period ζ _ q 512 hq hper]
  have hexp := ntt8_exp_id_fin ⟨L, hL⟩ ⟨i, hi⟩
  dsimp only at hexp
  rw [hexp, ← powMod_mod_period ζ _ q 512 hq hper]
  have hpar : (i / 2 ^ (7 - L)) % 2 = 0 ∨ (i / 2 ^ (7 - L)) % 2 = 1 := by omega
  rcases hpar with h0 | h1
  · simp only [h0, Nat.mul_zero, Nat.add_zero, ↓reduceIte]
    rw [powMod_eq_mod_exp _ _ _ hq, Nat.mod_mod]
  · simp only [h1, Nat.mul_one, show ¬ ((1 : Nat) = 0) by omega, ↓reduceIte]
    rw [powMod_add ζ _ 256 q hq, hneg, powMod_eq_mod_exp ζ _ q hq]
    have hx : ζ ^ bitRev8 (2 ^ L + i / (2 * 2 ^ (7 - L))) % q < q := Nat.mod_lt _ (by omega)
    rw [Nat.mod_eq_of_lt hx]
    exact mul_q_sub_one_mod q _ hq hx

private noncomputable def evalRange (f : Poly) (base : Nat) : Nat → Int → Int
  | 0, _ => 0
  | m + 1, γ => evalRange f base m γ + (f.getD (base + m) 0 : Int) * γ ^ m

private theorem evalRange_add (f : Poly) (base m n : Nat) (γ : Int) :
    evalRange f base (m + n) γ = evalRange f base m γ + evalRange f (base + m) n γ * γ ^ m := by
  induction n with
  | zero => simp [evalRange]
  | succ n ih =>
    change evalRange f base ((m + n) + 1) γ = _
    simp only [evalRange, ih, Int.pow_add]
    have h0 : base + (m + n) = base + m + n := by omega
    rw [h0]
    grind

private theorem evalRange_lin_comb (q : Nat) (f g : Poly) (dstBase srcBase off m : Nat) (γ c : Int)
    (h : ∀ k < m, (g.getD (dstBase + k) 0 : Int) % (q : Int) =
      ((f.getD (srcBase + k) 0 : Int) + c * (f.getD (srcBase + off + k) 0 : Int)) % (q : Int)) :
    evalRange g dstBase m γ % (q : Int) =
      (evalRange f srcBase m γ + c * evalRange f (srcBase + off) m γ) % (q : Int) := by
  induction m with
  | zero => simp [evalRange]
  | succ m ih =>
    have hm := ih (fun k hk => h k (by omega))
    have he := h m (by omega)
    simp only [evalRange]
    rw [Int.add_emod, hm, Int.mul_emod, he, ← Int.mul_emod, ← Int.add_emod]
    congr 1
    grind

private theorem evalRange_ntt8LayerQ (q ζ : Nat) (f : Poly) (L i : Nat)
    (hq : 1 < q) (hneg : powMod ζ 256 q = q - 1) (hper : powMod ζ 512 q = 1)
    (hL : L < 8) (hi : i < 256) :
    let step := 2 ^ L
    let m := 2 ^ (7 - L)
    let γ : Int := (eval8RootQ q ζ i : Int)
    evalRange (ntt8LayerQ q ζ f step m) (i / m * m) m γ % (q : Int) =
      evalRange f (i / (2 * m) * (2 * m)) (2 * m) γ % (q : Int) := by
  dsimp only
  have hm_pos : 0 < 2 ^ (7 - L) := Nat.two_pow_pos _
  have hsz : 2 ^ L * (2 * 2 ^ (7 - L)) = mldsaN := by
    have h7 : L + (7 - L) = 7 := by omega
    calc 2 ^ L * (2 * 2 ^ (7 - L)) = 2 * (2 ^ L * 2 ^ (7 - L)) := by ac_rfl
    _ = 2 * 2 ^ (L + (7 - L)) := by rw [← Nat.pow_add]
    _ = mldsaN := by
      rw [h7]
      decide
  have hpow := eval8RootQ_pow_layer q ζ hq hneg hper L i hL hi
  dsimp only at hpow
  rw [powMod_eq_mod_exp _ _ _ hq] at hpow
  generalize 2 ^ (7 - L) = m at hm_pos hsz hpow ⊢
  generalize 2 ^ L = step at hsz hpow ⊢
  have hblk_lt : i / (2 * m) < step :=
    Nat.div_lt_of_lt_mul (by
      rw [Nat.mul_comm, hsz]
      exact hi)
  have hpbase_bound : i / (2 * m) * (2 * m) + 2 * m ≤ mldsaN := by
    have hle := Nat.mul_le_mul_right (2 * m) hblk_lt
    rw [hsz, Nat.succ_mul] at hle
    exact hle
  have hpow_int : ((eval8RootQ q ζ i : Int) ^ m) % (q : Int) =
      ((if i / m % 2 = 0 then ntt8RootQ q ζ (step + i / (2 * m)) % q
        else (q - ntt8RootQ q ζ (step + i / (2 * m)) % q) % q : Nat) : Int) := by
    rw [← Int.natCast_pow, ← Int.natCast_emod, hpow]
  have hdiv2 : i / (2 * m) = (i / m) / 2 := by rw [Nat.mul_comm, Nat.div_div_eq_div_mul]
  have hdm2 := Nat.div_add_mod (i / m) 2
  have hsplit := evalRange_add f (i / (2 * m) * (2 * m)) m m (eval8RootQ q ζ i : Int)
  rw [show m + m = 2 * m by omega] at hsplit
  have hcombine : ∀ (dst : Nat) (c : Int),
      ((eval8RootQ q ζ i : Int) ^ m) % (q : Int) = c % (q : Int) →
      (∀ k < m, ((ntt8LayerQ q ζ f step m).getD (dst + k) 0 : Int) % (q : Int) =
        ((f.getD (i / (2 * m) * (2 * m) + k) 0 : Int) +
          c * (f.getD (i / (2 * m) * (2 * m) + m + k) 0 : Int)) % (q : Int)) →
      evalRange (ntt8LayerQ q ζ f step m) dst m (eval8RootQ q ζ i : Int) % (q : Int) =
        evalRange f (i / (2 * m) * (2 * m)) (2 * m) (eval8RootQ q ζ i : Int) % (q : Int) := by
    intro dst c hc hpt
    have hlin := evalRange_lin_comb q f (ntt8LayerQ q ζ f step m) dst (i / (2 * m) * (2 * m)) m m
      (eval8RootQ q ζ i : Int) c hpt
    rw [hsplit, hlin, Int.add_emod, Int.mul_emod, ← hc, ← Int.mul_emod,
      Int.mul_comm ((eval8RootQ q ζ i : Int) ^ m), ← Int.add_emod]
  rcases (by omega : i / m % 2 = 0 ∨ i / m % 2 = 1) with h0 | h1
  · rw [show i / m * m = i / (2 * m) * (2 * m) by
      rw [show i / m = 2 * (i / (2 * m)) by omega]
      ac_rfl]
    simp only [h0, ↓reduceIte] at hpow_int
    refine hcombine _ (ntt8RootQ q ζ (step + i / (2 * m)) : Int)
      (by rw [hpow_int, Int.natCast_emod]) fun k hk => ?_
    rw [getD_ntt8LayerQ _ _ _ _ _ _ (by omega)]
    have hre : i / (2 * m) * (2 * m) + k = k + i / (2 * m) * (2 * m) := by omega
    have hd : (i / (2 * m) * (2 * m) + k) / (2 * m) = i / (2 * m) := by
      rw [hre, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt (by omega), Nat.zero_add]
    have hm' : (i / (2 * m) * (2 * m) + k) % (2 * m) = k := by
      rw [hre, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    simp only [hd, hm', hk, ↓reduceIte, Int.natCast_emod, Int.emod_emod, Int.natCast_add,
      Int.natCast_mul, show i / (2 * m) * (2 * m) + k + m = i / (2 * m) * (2 * m) + m + k by omega]
  · rw [show i / m * m = i / (2 * m) * (2 * m) + m by
      rw [show i / m = 2 * (i / (2 * m)) + 1 by omega]
      grind]
    simp only [h1, show ¬ ((1 : Nat) = 0) by omega, ↓reduceIte] at hpow_int
    have hpow_neg : ((eval8RootQ q ζ i : Int) ^ m) % (q : Int) =
        (-(ntt8RootQ q ζ (step + i / (2 * m)) : Int)) % (q : Int) := by
      have hsub := nat_sub_mod_int_eq q 0 (ntt8RootQ q ζ (step + i / (2 * m))) (by omega)
      simp only [Nat.zero_add, Int.natCast_zero, Int.zero_sub] at hsub
      rw [hpow_int, ← hsub, Int.natCast_emod, Int.emod_emod]
    refine hcombine _ (-(ntt8RootQ q ζ (step + i / (2 * m)) : Int)) hpow_neg fun k hk => ?_
    rw [getD_ntt8LayerQ _ _ _ _ _ _ (by omega)]
    have hre : i / (2 * m) * (2 * m) + m + k = (m + k) + i / (2 * m) * (2 * m) := by omega
    have hd : (i / (2 * m) * (2 * m) + m + k) / (2 * m) = i / (2 * m) := by
      rw [hre, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt (by omega), Nat.zero_add]
    have hm' : (i / (2 * m) * (2 * m) + m + k) % (2 * m) = m + k := by
      rw [hre, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    simp only [hd, hm', show ¬ (m + k < m) by omega, ↓reduceIte,
      show i / (2 * m) * (2 * m) + m + k - m = i / (2 * m) * (2 * m) + k by omega]
    rw [nat_sub_mod_int_eq q _ _ (by omega), Int.natCast_mul, Int.neg_mul, ← Int.sub_eq_add_neg]

private theorem ntt8Q_eval (q ζ : Nat) (f : Poly) (i : Nat)
    (hq : 1 < q) (hneg : powMod ζ 256 q = q - 1) (hper : powMod ζ 512 q = 1) (hi : i < 256) :
    ((ntt8Q q ζ f).getD i 0 : Int) % (q : Int) =
      evalRange f 0 256 (eval8RootQ q ζ i : Int) % (q : Int) := by
  unfold ntt8Q
  simp only [List.foldl_cons, List.foldl_nil]
  let f0 := f.map (· % q)
  let f1 := ntt8LayerQ q ζ f0 1 128
  let f2 := ntt8LayerQ q ζ f1 2 64
  let f3 := ntt8LayerQ q ζ f2 4 32
  let f4 := ntt8LayerQ q ζ f3 8 16
  let f5 := ntt8LayerQ q ζ f4 16 8
  let f6 := ntt8LayerQ q ζ f5 32 4
  let f7 := ntt8LayerQ q ζ f6 64 2
  let f8 := ntt8LayerQ q ζ f7 128 1
  have h7 := evalRange_ntt8LayerQ q ζ f7 7 i hq hneg hper (by decide) hi
  have h6 := evalRange_ntt8LayerQ q ζ f6 6 i hq hneg hper (by decide) hi
  have h5 := evalRange_ntt8LayerQ q ζ f5 5 i hq hneg hper (by decide) hi
  have h4 := evalRange_ntt8LayerQ q ζ f4 4 i hq hneg hper (by decide) hi
  have h3 := evalRange_ntt8LayerQ q ζ f3 3 i hq hneg hper (by decide) hi
  have h2 := evalRange_ntt8LayerQ q ζ f2 2 i hq hneg hper (by decide) hi
  have h1 := evalRange_ntt8LayerQ q ζ f1 1 i hq hneg hper (by decide) hi
  have h0 := evalRange_ntt8LayerQ q ζ f0 0 i hq hneg hper (by decide) hi
  have h0_div : i / 256 = 0 := Nat.div_eq_of_lt hi
  simp only [Nat.reduceSub, Nat.reducePow, Nat.reduceMul, Nat.div_one, Nat.mul_one,
    h0_div, Nat.zero_mul] at h7 h6 h5 h4 h3 h2 h1 h0
  have hm0 : ∀ m, evalRange f0 0 m (eval8RootQ q ζ i : Int) % (q : Int) =
      evalRange f 0 m (eval8RootQ q ζ i : Int) % (q : Int) := by
    intro m
    induction m with
    | zero => simp [evalRange]
    | succ m ih =>
      have hk : (f0.getD m 0 : Int) % (q : Int) = (f.getD m 0 : Int) % (q : Int) := by
        simp only [f0, List.getD_eq_getElem?_getD, List.getElem?_map]
        cases f[m]? <;> simp [Int.natCast_emod]
      simp only [evalRange, Nat.zero_add]
      rw [Int.add_emod, ih, Int.mul_emod, hk, ← Int.mul_emod, ← Int.add_emod]
  have hbase : evalRange f8 i 1 (eval8RootQ q ζ i : Int) = (f8.getD i 0 : Int) := by
    simp [evalRange]
  change (f8.getD i 0 : Int) % (q : Int) = _
  rw [← hbase, h7, h6, h5, h4, h3, h2, h1, h0, hm0 256]

private theorem evalRange_eq_sumRange (f : Poly) (m : Nat) (γ : Int) :
    evalRange f 0 m γ = sumRange m (fun k => (f.getD k 0 : Int) * γ ^ k) := by
  induction m with
  | zero => rfl
  | succ m ih => simp [evalRange, sumRange, ih]

/-- Generic 8-layer NTT Convolution Homomorphism (`ntt8Q (a * b) = ntt8Q a ∘ ntt8Q b`). -/
theorem ntt8Q_negacyclicMulQ (q ζ : Nat) (a b : Poly) (hq : 1 < q)
    (hneg : powMod ζ 256 q = q - 1) (hper : powMod ζ 512 q = 1) :
    ntt8Q q ζ (negacyclicMulQ q a b) = pointwiseMulQ q (ntt8Q q ζ a) (ntt8Q q ζ b) := by
  apply List.ext_getElem
  · rw [ntt8Q_length, pointwiseMulQ_length]
  · intro i hi1 _
    rw [ntt8Q_length] at hi1
    rw [getElem_eq_getD_256 _ (ntt8Q_length _ _ _),
      getElem_eq_getD_256 _ (pointwiseMulQ_length _ _ _)]
    have hpget : (pointwiseMulQ q (ntt8Q q ζ a) (ntt8Q q ζ b)).getD i 0 =
        ((ntt8Q q ζ a).getD i 0 * (ntt8Q q ζ b).getD i 0) % q := by
      unfold pointwiseMulQ
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi1]
      rfl
    rw [hpget]
    have hlhs_lt : (ntt8Q q ζ (negacyclicMulQ q a b)).getD i 0 < q := by
      unfold ntt8Q
      simp only [List.foldl_cons, List.foldl_nil]
      rw [getD_ntt8LayerQ _ _ _ _ _ _ hi1]
      split <;> exact Nat.mod_lt _ (by omega)
    apply nat_eq_of_int_emod_eq q _ _ hlhs_lt (Nat.mod_lt _ (by omega))
    let γ : Int := (eval8RootQ q ζ i : Int)
    have hγ256 : γ ^ 256 % (q : Int) = (-1 : Int) % (q : Int) := by
      have hp : powMod (eval8RootQ q ζ i) 256 q = q - 1 := by
        unfold eval8RootQ
        rw [← powMod_mul ζ (2 * bitRev8 i + 1) 256 q hq,
          powMod_mod_period ζ _ q 512 hq hper,
          show ((2 * bitRev8 i + 1) * 256) % 512 = 256 by omega]
        exact hneg
      rw [powMod_eq_mod_exp _ _ _ hq] at hp
      have h1 : γ ^ 256 % (q : Int) = ((q - 1 : Nat) : Int) := by
        dsimp only [γ]
        rw [← Int.natCast_pow, ← Int.natCast_emod, hp]
      have h2 : (-1 : Int) % (q : Int) = ((q - 1 : Nat) : Int) := by
        conv =>
          lhs
          rw [show (-1 : Int) = ((q - 1 : Nat) : Int) + (q : Int) * (-1) by omega]
        rw [Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]
      rw [h1, h2]
    have hnc := ntt8Q_eval q ζ (negacyclicMulQ q a b) i hq hneg hper hi1
    have hna := ntt8Q_eval q ζ a i hq hneg hper hi1
    have hnb := ntt8Q_eval q ζ b i hq hneg hper hi1
    rw [hnc, Int.natCast_emod, Int.emod_emod, Int.natCast_mul, Int.mul_emod, hna, hnb,
      ← Int.mul_emod, evalRange_eq_sumRange, evalRange_eq_sumRange, evalRange_eq_sumRange]
    have hprod : sumRange 256 (fun r => (a.getD r 0 : Int) * γ ^ r) *
        sumRange 256 (fun s => (b.getD s 0 : Int) * γ ^ s) =
        sumRange 256 (fun r => sumRange 256 (fun s =>
          (a.getD r 0 : Int) * (b.getD s 0 : Int) * γ ^ (r + s))) := by
      have hstep : ∀ r, sumRange 256 (fun s =>
          (a.getD r 0 : Int) * (b.getD s 0 : Int) * γ ^ (r + s)) =
          ((a.getD r 0 : Int) * γ ^ r) * sumRange 256 (fun s => (b.getD s 0 : Int) * γ ^ s) := by
        intro r
        rw [← sumRange_mul_left]
        exact sumRange_congr fun s _ => by
          rw [Int.pow_add]
          grind
      simp only [hstep, sumRange_mul_right]
    rw [hprod, sumRange_negacyclic_reindex 256]
    refine sumRange_mod_congr _ _ _ _ fun k hk => ?_
    rw [Int.mul_emod, negacyclicMulQ_coeff_int q a b (by omega) k hk, ← Int.mul_emod,
      Int.sub_mul, ← sumRange_mul_right, ← sumRange_mul_right, Int.sub_eq_add_neg, Int.add_emod]
    have hpos : sumRange (k + 1) (fun r => (a.getD r 0 : Int) * (b.getD (k - r) 0 : Int) * γ ^ k) =
        sumRange (k + 1) (fun r => (a.getD r 0 : Int) * (b.getD (k - r) 0 : Int) *
          γ ^ (r + (k - r))) :=
      sumRange_congr fun r hr => by rw [Nat.add_sub_of_le (by omega)]
    have hneg_eq : (-sumRange (256 - 1 - k) (fun j =>
        (a.getD (k + 1 + j) 0 : Int) * (b.getD (256 + k - (k + 1 + j)) 0 : Int) * γ ^ k)) %
        (q : Int) =
        sumRange (256 - 1 - k) (fun j =>
          (a.getD (k + 1 + j) 0 : Int) * (b.getD (256 + k - (k + 1 + j)) 0 : Int) *
            γ ^ (k + 1 + j + (256 + k - (k + 1 + j)))) % (q : Int) := by
      rw [← Int.neg_one_mul, ← sumRange_mul_left]
      refine sumRange_mod_congr _ _ _ _ fun j hj => ?_
      have hwrap : γ ^ (256 + k) % (q : Int) = (-(γ ^ k)) % (q : Int) := by
        rw [Int.pow_add, Int.mul_emod, hγ256, ← Int.mul_emod, Int.neg_one_mul]
      rw [show k + 1 + j + (256 + k - (k + 1 + j)) = 256 + k by omega,
        show -1 * ((a.getD (k + 1 + j) 0 : Int) * (b.getD (256 + k - (k + 1 + j)) 0 : Int) *
          γ ^ k) = (a.getD (k + 1 + j) 0 : Int) * (b.getD (256 + k - (k + 1 + j)) 0 : Int) *
          (-(γ ^ k)) by grind, Int.mul_emod, Int.mul_emod _ (γ ^ (256 + k)), hwrap]
    dsimp only [mlkemN]
    rw [hpos, hneg_eq, ← Int.add_emod]

/-- Generic 8-layer Negacyclic Convolution Theorem:
`invNtt8Q q ζ inv256 (pointwiseMulQ q (ntt8Q q ζ a) (ntt8Q q ζ b)) = negacyclicMulQ q a b`. -/
theorem invNtt8Q_pointwiseMulQ_ntt8Q (q ζ inv256 : Nat) (a b : Poly)
    (hq : 1 < q) (hneg : powMod ζ 256 q = q - 1) (hper : powMod ζ 512 q = 1)
    (hinv : (256 * inv256) % q = 1) :
    invNtt8Q q ζ inv256 (pointwiseMulQ q (ntt8Q q ζ a) (ntt8Q q ζ b)) = negacyclicMulQ q a b := by
  rw [← ntt8Q_negacyclicMulQ q ζ a b hq hneg hper]
  exact invNtt8Q_ntt8Q_roundtrip q ζ inv256 (negacyclicMulQ q a b) hq hper hinv
    (negacyclicMulQ_length q a b) (fun i hi => negacyclicMulQ_lt q a b (by omega) i hi)

/-- FIPS 204 ML-DSA (`q = 8380417`) exact NTT/INTT round-trip & convolution theorems. -/
theorem mldsa_invNtt_ntt (f : Poly) (hl : f.length = mldsaN)
    (hcan : ∀ i < mldsaN, f.getD i 0 < mldsaQ) : mldsaInvNtt (mldsaNtt f) = f :=
  invNtt8Q_ntt8Q_roundtrip mldsaQ mldsaZeta mldsaInv256 f (by decide) (by decide +kernel)
    (by decide) hl hcan

theorem mldsa_ntt_invNtt (f : Poly) (hl : f.length = mldsaN)
    (hcan : ∀ i < mldsaN, f.getD i 0 < mldsaQ) : mldsaNtt (mldsaInvNtt f) = f :=
  ntt8Q_invNtt8Q_roundtrip mldsaQ mldsaZeta mldsaInv256 f (by decide) (by decide +kernel)
    (by decide) hl hcan

theorem mldsa_invNtt_pointwiseMul_ntt (a b : Poly) :
    mldsaInvNtt (mldsaPointwiseMul (mldsaNtt a) (mldsaNtt b)) = negacyclicMulQ mldsaQ a b :=
  invNtt8Q_pointwiseMulQ_ntt8Q mldsaQ mldsaZeta mldsaInv256 a b (by decide) (by decide +kernel)
    (by decide +kernel) (by decide)

/-- Small-prime `NTT-7681` (`p' = 7681, ζ = 62`) exact convolution theorem. -/
theorem ntt7681_invNtt_pointwiseMul_ntt (a b : Poly) :
    invNtt8Q ntt7681Q ntt7681Zeta ntt7681Inv256
      (pointwiseMulQ ntt7681Q (ntt8Q ntt7681Q ntt7681Zeta a) (ntt8Q ntt7681Q ntt7681Zeta b)) =
      negacyclicMulQ ntt7681Q a b :=
  invNtt8Q_pointwiseMulQ_ntt8Q ntt7681Q ntt7681Zeta ntt7681Inv256 a b (by decide)
    (by decide +kernel) (by decide +kernel) (by decide)

/-! ## 4. Kronecker `FNT-257` & `NTT-769` Packing & Exact CRT Equivalence -/

/-- Exact integer negacyclic polynomial multiplication in `ℤ[X] / (X^256 + 1)`. -/
noncomputable def negacyclicMulZ (c s : List Int) : List Int :=
  (List.range mldsaN).map fun k =>
    sumRange (k + 1) (fun i => c.getD i 0 * s.getD (k - i) 0) -
    sumRange (mldsaN - 1 - k) (fun j => c.getD (k + 1 + j) 0 * s.getD (mldsaN + k - (k + 1 + j)) 0)

/-- Project an integer polynomial into canonical `ℤ_q` representation (`[0, q - 1]`). -/
def polyIntModQ (q : Nat) (p : List Int) : Poly :=
  p.map fun x => (x % (q : Int)).toNat

/-- `L₁ × L∞` exact coefficient bound for integer negacyclic multiplication:
if `∑_{i<256} |c[i]| ≤ τ` and `∀ j < 256, |s[j]| ≤ η`, then every coefficient of
`negacyclicMulZ c s` has absolute value `≤ τ * η`. -/
theorem negacyclicMulZ_abs_le (c s : List Int) (τ η : Nat)
    (hc : sumRange mldsaN (fun i => ((c.getD i 0).natAbs : Int)) ≤ (τ : Int))
    (hs : ∀ j < mldsaN, (s.getD j 0).natAbs ≤ η) (k : Nat) (hk : k < mldsaN) :
    -((τ * η : Nat) : Int) ≤ (negacyclicMulZ c s).getD k 0 ∧
    (negacyclicMulZ c s).getD k 0 ≤ ((τ * η : Nat) : Int) := by
  unfold negacyclicMulZ
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk]
  dsimp only [Option.map_some, Option.getD_some]
  have hsum_le : ∀ n (f g : Nat → Int), (∀ i < n, -g i ≤ f i ∧ f i ≤ g i) →
      -sumRange n g ≤ sumRange n f ∧ sumRange n f ≤ sumRange n g := by
    intro n f g h
    induction n with
    | zero => simp [sumRange]
    | succ n ih =>
      have h1 := ih (fun i hi => h i (by omega))
      have h2 := h n (by omega)
      simp only [sumRange]
      omega
  have hterm : ∀ i j, j < mldsaN →
      -(((c.getD i 0).natAbs : Int) * (η : Int)) ≤ c.getD i 0 * s.getD j 0 ∧
      c.getD i 0 * s.getD j 0 ≤ ((c.getD i 0).natAbs : Int) * (η : Int) := fun i j hj => by
    have hm : (c.getD i 0 * s.getD j 0).natAbs ≤ (c.getD i 0).natAbs * η := by
      rw [Int.natAbs_mul]
      exact Nat.mul_le_mul_left _ (hs j hj)
    omega
  have hpos := hsum_le (k + 1) _ (fun i => ((c.getD i 0).natAbs : Int) * (η : Int))
    (fun i hi => hterm i (k - i) (by
      dsimp only [mldsaN] at hk ⊢
      omega))
  have hneg := hsum_le (mldsaN - 1 - k) _
    (fun j => ((c.getD (k + 1 + j) 0).natAbs : Int) * (η : Int))
    (fun j hj => hterm (k + 1 + j) (mldsaN + k - (k + 1 + j)) (by
      dsimp only [mldsaN] at hk hj ⊢
      omega))
  have hsumk : (k + 1) + (mldsaN - 1 - k) = mldsaN := by
    dsimp only [mldsaN] at hk ⊢
    omega
  have hcomb : sumRange (k + 1) (fun i => ((c.getD i 0).natAbs : Int) * (η : Int)) +
      sumRange (mldsaN - 1 - k) (fun j => ((c.getD (k + 1 + j) 0).natAbs : Int) * (η : Int)) =
      sumRange mldsaN (fun i => ((c.getD i 0).natAbs : Int)) * (η : Int) := by
    rw [← sumRange_split (k + 1) (mldsaN - 1 - k)
        (fun i => ((c.getD i 0).natAbs : Int) * (η : Int)),
      hsumk, sumRange_mul_right]
  have hbound : sumRange mldsaN (fun i => ((c.getD i 0).natAbs : Int)) * (η : Int) ≤
      ((τ * η : Nat) : Int) := by
    rw [Int.natCast_mul]
    exact Int.mul_le_mul_of_nonneg_right hc (by omega)
  omega

/-- Reduction homomorphism: `negacyclicMulZ c s` reduced modulo `q` equals
`negacyclicMulQ q (polyIntModQ q c) (polyIntModQ q s)`. -/
theorem negacyclicMulZ_mod_eq_negacyclicMulQ (q : Nat) (c s : List Int) (hq : 0 < q)
    (k : Nat) (hk : k < mldsaN) :
    ((negacyclicMulQ q (polyIntModQ q c) (polyIntModQ q s)).getD k 0 : Int) =
      (negacyclicMulZ c s).getD k 0 % (q : Int) := by
  have hgetQ : ∀ (p : List Int) (i : Nat),
      (((polyIntModQ q p).getD i 0 : Nat) : Int) = p.getD i 0 % (q : Int) := by
    intro p i
    unfold polyIntModQ
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getD_eq_getElem?_getD]
    cases p[i]? with
    | none => simp
    | some v =>
      simp only [Option.map_some, Option.getD_some]
      exact Int.toNat_of_nonneg (Int.emod_nonneg v (by omega))
  have hlt := negacyclicMulQ_lt q (polyIntModQ q c) (polyIntModQ q s) hq k hk
  rw [← Int.emod_eq_of_lt
      (a := ((negacyclicMulQ q (polyIntModQ q c) (polyIntModQ q s)).getD k 0 : Int))
      (b := (q : Int)) (by omega) (by exact_mod_cast hlt),
    negacyclicMulQ_coeff_int q _ _ hq k hk]
  unfold negacyclicMulZ
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk]
  dsimp only [Option.map_some, Option.getD_some]
  rw [Int.sub_emod, Int.sub_emod (sumRange (k + 1) (fun i => c.getD i 0 * s.getD (k - i) 0))]
  apply congrArg (· % (q : Int))
  congr 1
  · refine sumRange_mod_congr _ _ _ _ fun i _ => ?_
    rw [hgetQ c i, hgetQ s (k - i), ← Int.mul_emod]
  · refine sumRange_mod_congr _ _ _ _ fun j _ => ?_
    rw [hgetQ c (k + 1 + j), show mlkemN = mldsaN from rfl,
      hgetQ s (mldsaN + k - (k + 1 + j)), ← Int.mul_emod]

/-- Single small-prime exactness theorem: if `2 * B < p'` and every exact integer coefficient
of `c · s` has `|(c · s)_k| ≤ B`, then centered reduction of `negacyclicMulQ p'` recovers
`negacyclicMulZ c s` EXACTLY (and therefore matches ML-DSA mod `8380417`)! -/
theorem smallPrime_negacyclic_exact (p' B : Nat) (c s : List Int)
    (hp : 0 < p') (hfit : 2 * B < p')
    (hbnd : ∀ k < mldsaN, -(B : Int) ≤ (negacyclicMulZ c s).getD k 0 ∧
      (negacyclicMulZ c s).getD k 0 ≤ (B : Int))
    (k : Nat) (hk : k < mldsaN) :
    modPm ((negacyclicMulQ p' (polyIntModQ p' c) (polyIntModQ p' s)).getD k 0 : Int) (p' : Int) =
      (negacyclicMulZ c s).getD k 0 ∧
    modPm ((negacyclicMulQ p' (polyIntModQ p' c) (polyIntModQ p' s)).getD k 0 : Int) (p' : Int) %
        (mldsaQ : Int) =
      ((negacyclicMulQ mldsaQ (polyIntModQ mldsaQ c) (polyIntModQ mldsaQ s)).getD k 0 : Int) := by
  have h1 := negacyclicMulZ_mod_eq_negacyclicMulQ p' c s hp k hk
  have h2 := negacyclicMulZ_mod_eq_negacyclicMulQ mldsaQ c s (by decide) k hk
  have hbk := hbnd k hk
  have hexact : modPm ((negacyclicMulQ p' (polyIntModQ p' c) (polyIntModQ p' s)).getD k 0 : Int)
      (p' : Int) = (negacyclicMulZ c s).getD k 0 := by
    rw [h1]
    unfold modPm
    rw [Int.emod_emod]
    exact modPm_eq_self ((negacyclicMulZ c s).getD k 0) (p' : Int) (by omega)
      (by omega) (by omega)
  exact ⟨hexact, by rw [hexact, h2]⟩

/-- Exact `FNT-257` L0..L2 signed power-of-2 twiddle theorem (`kronecker_ref.py`):
all 7 forward twiddles `ζ^{BitRev_7(m)} mod 257` (`m ∈ 1..7`) are exact signed powers of 2
`±2^k` (`-16, 64, 4, -8, 128, 2, -32`), enabling shift-only L0..L2 butterflies! -/
theorem fnt257_l02_pow2_twiddles :
    nttRootQ fnt257Q fnt257Zeta 1 = 241 ∧ nttRootQ fnt257Q fnt257Zeta 2 = 64 ∧
    nttRootQ fnt257Q fnt257Zeta 3 = 4 ∧ nttRootQ fnt257Q fnt257Zeta 4 = 249 ∧
    nttRootQ fnt257Q fnt257Zeta 5 = 128 ∧ nttRootQ fnt257Q fnt257Zeta 6 = 2 ∧
    nttRootQ fnt257Q fnt257Zeta 7 = 225 := by decide +kernel

/-- Kronecker 32-bit packing of a quadratic polynomial `a0 + a1·X` at bit shift `sh`:
`packKronecker sh a0 a1 = a0 + a1 * 2^sh`. -/
def packKronecker (sh a0 a1 : Nat) : Nat := a0 + a1 * 2 ^ sh

/-- Exact Kronecker 64-bit product unpacking (`mul` + `mulhu`, zero lane overlap):
when `a0 * b0 < 2^sh` and `a0 * b1 + a1 * b0 < 2^sh`, multiplying `packKronecker sh a0 a1`
by `packKronecker sh b0 b1` isolates `(p0, p1, p2) = (a0*b0, a0*b1 + a1*b0, a1*b1)` cleanly! -/
theorem kronecker_mul_unpack_exact (sh a0 a1 b0 b1 : Nat)
    (h0 : a0 * b0 < 2 ^ sh) (h1 : a0 * b1 + a1 * b0 < 2 ^ sh) :
    let prod := packKronecker sh a0 a1 * packKronecker sh b0 b1
    prod % 2 ^ sh = a0 * b0 ∧
    (prod / 2 ^ sh) % 2 ^ sh = a0 * b1 + a1 * b0 ∧
    prod / 2 ^ (2 * sh) = a1 * b1 := by
  dsimp only [packKronecker]
  have hpos : 0 < 2 ^ sh := Nat.two_pow_pos sh
  have hpos2 : 0 < 2 ^ (2 * sh) := Nat.two_pow_pos (2 * sh)
  have hpow2 : 2 ^ (2 * sh) = 2 ^ sh * 2 ^ sh := by
    rw [show 2 * sh = sh + sh by omega, Nat.pow_add]
  have hexp : (a0 + a1 * 2 ^ sh) * (b0 + b1 * 2 ^ sh) =
      a0 * b0 + (a0 * b1 + a1 * b0 + a1 * b1 * 2 ^ sh) * 2 ^ sh := by
    grind
  have hexp2 : (a0 + a1 * 2 ^ sh) * (b0 + b1 * 2 ^ sh) =
      (a0 * b0 + (a0 * b1 + a1 * b0) * 2 ^ sh) + (a1 * b1) * 2 ^ (2 * sh) := by
    rw [hpow2]
    grind
  have hlt2 : a0 * b0 + (a0 * b1 + a1 * b0) * 2 ^ sh < 2 ^ (2 * sh) := by
    rw [hpow2]
    have hm : (a0 * b1 + a1 * b0 + 1) * 2 ^ sh ≤ 2 ^ sh * 2 ^ sh := Nat.mul_le_mul_right _ h1
    rw [Nat.add_mul, Nat.one_mul] at hm
    omega
  refine ⟨?_, ?_, ?_⟩
  · rw [hexp, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h0]
  · rw [hexp, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt h0, Nat.zero_add,
      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h1]
  · rw [hexp2, Nat.add_mul_div_right _ _ hpos2, Nat.div_eq_of_lt hlt2, Nat.zero_add]

private theorem kronecker_basecase_gen (q qInv32 rInv sh a0 a1 b0 b1 γ : Nat)
    (hq : 0 < q) (hinv : (q * qInv32) % 2 ^ 32 = 1) (hr : (2 ^ 32 * rInv) % q = 1)
    (h0 : a0 * b0 < 2 ^ sh) (h1 : a0 * b1 + a1 * b0 < 2 ^ sh) (h2 : a1 * b1 * (q - 1) < 2 ^ 32) :
    let prod := packKronecker sh a0 a1 * packKronecker sh b0 b1
    (prod % 2 ^ sh +
      plantardU q (prod / 2 ^ (2 * sh)) (makePlantardZu q qInv32 γ)) % q =
      (baseCaseMulQ q a0 a1 b0 b1 γ).1 ∧
    ((prod / 2 ^ sh) % 2 ^ sh) % q = (baseCaseMulQ q a0 a1 b0 b1 γ).2 := by
  dsimp only [baseCaseMulQ]
  have hu := kronecker_mul_unpack_exact sh a0 a1 b0 b1 h0 h1
  dsimp only at hu
  rw [hu.1, hu.2.1, hu.2.2, plantardU_eq_mul_mod q qInv32 rInv (a1 * b1) γ hq hinv hr h2]
  exact ⟨by rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod], rfl⟩

/-- Concrete zero-overlap bounds for `FNT-257` (`sh = 18`) and `NTT-769` (`sh = 21`)
Kronecker basecase multiplication (zero `shamt == 20` BIO errata!). -/
theorem kronecker_fnt257_basecase_exact (a0 a1 b0 b1 γ : Nat)
    (ha0 : a0 < fnt257Q) (ha1 : a1 < fnt257Q) (hb0 : b0 < fnt257Q) (hb1 : b1 < fnt257Q) :
    let prod := packKronecker 18 a0 a1 * packKronecker 18 b0 b1
    let p0 := prod % 2 ^ 18
    let p1 := (prod / 2 ^ 18) % 2 ^ 18
    let p2 := prod / 2 ^ 36
    (p0 + plantardU fnt257Q p2 (makePlantardZu fnt257Q fnt257QInv32 γ)) % fnt257Q =
      (baseCaseMulQ fnt257Q a0 a1 b0 b1 γ).1 ∧
    p1 % fnt257Q = (baseCaseMulQ fnt257Q a0 a1 b0 b1 γ).2 := by
  have m00 := Nat.mul_le_mul (Nat.le_sub_one_of_lt ha0) (Nat.le_sub_one_of_lt hb0)
  have m01 := Nat.mul_le_mul (Nat.le_sub_one_of_lt ha0) (Nat.le_sub_one_of_lt hb1)
  have m10 := Nat.mul_le_mul (Nat.le_sub_one_of_lt ha1) (Nat.le_sub_one_of_lt hb0)
  have m11 := Nat.mul_le_mul (Nat.le_sub_one_of_lt ha1) (Nat.le_sub_one_of_lt hb1)
  dsimp only [fnt257Q] at m00 m01 m10 m11
  exact kronecker_basecase_gen fnt257Q fnt257QInv32 fnt257InvPow32 18 a0 a1 b0 b1 γ (by decide)
    fnt257QInv32_spec fnt257InvPow32_spec (by omega) (by omega) (by
      dsimp only [fnt257Q]
      omega)

theorem kronecker_ntt769_basecase_exact (a0 a1 b0 b1 γ : Nat)
    (ha0 : a0 < ntt769Q) (ha1 : a1 < ntt769Q) (hb0 : b0 < ntt769Q) (hb1 : b1 < ntt769Q) :
    let prod := packKronecker 21 a0 a1 * packKronecker 21 b0 b1
    let p0 := prod % 2 ^ 21
    let p1 := (prod / 2 ^ 21) % 2 ^ 21
    let p2 := prod / 2 ^ 42
    (p0 + plantardU ntt769Q p2 (makePlantardZu ntt769Q ntt769QInv32 γ)) % ntt769Q =
      (baseCaseMulQ ntt769Q a0 a1 b0 b1 γ).1 ∧
    p1 % ntt769Q = (baseCaseMulQ ntt769Q a0 a1 b0 b1 γ).2 := by
  have m00 := Nat.mul_le_mul (Nat.le_sub_one_of_lt ha0) (Nat.le_sub_one_of_lt hb0)
  have m01 := Nat.mul_le_mul (Nat.le_sub_one_of_lt ha0) (Nat.le_sub_one_of_lt hb1)
  have m10 := Nat.mul_le_mul (Nat.le_sub_one_of_lt ha1) (Nat.le_sub_one_of_lt hb0)
  have m11 := Nat.mul_le_mul (Nat.le_sub_one_of_lt ha1) (Nat.le_sub_one_of_lt hb1)
  dsimp only [ntt769Q] at m00 m01 m10 m11
  exact kronecker_basecase_gen ntt769Q ntt769QInv32 ntt769InvPow32 21 a0 a1 b0 b1 γ (by decide)
    ntt769QInv32_spec ntt769InvPow32_spec (by omega) (by omega) (by
      dsimp only [ntt769Q]
      omega)

/-- End-to-end Kronecker `FNT-257` exact equivalence for ML-DSA-44 (`β = 78`) and ML-DSA-87
(`β = 120`): recovers exact `c·s₁` / `c·s₂` and matches ML-DSA mod `8380417`. -/
theorem fnt257_cs_exact (c s : List Int) (τ η : Nat) (hbeta : τ * η ≤ 120)
    (hc : sumRange mldsaN (fun i => ((c.getD i 0).natAbs : Int)) ≤ (τ : Int))
    (hs : ∀ j < mldsaN, (s.getD j 0).natAbs ≤ η) (k : Nat) (hk : k < mldsaN) :
    let res := invNtt7Q fnt257Q fnt257Zeta fnt257Inv128
      (multiplyNTTs7Q fnt257Q fnt257Zeta
        (ntt7Q fnt257Q fnt257Zeta (polyIntModQ fnt257Q c))
        (ntt7Q fnt257Q fnt257Zeta (polyIntModQ fnt257Q s)))
    modPm (res.getD k 0 : Int) (fnt257Q : Int) = (negacyclicMulZ c s).getD k 0 ∧
    modPm (res.getD k 0 : Int) (fnt257Q : Int) % (mldsaQ : Int) =
      ((negacyclicMulQ mldsaQ (polyIntModQ mldsaQ c) (polyIntModQ mldsaQ s)).getD k 0 : Int) := by
  dsimp only
  rw [fnt257_invNtt_multiplyNTTs_ntt]
  exact smallPrime_negacyclic_exact fnt257Q (τ * η) c s (by decide)
    (by
      dsimp only [fnt257Q]
      omega)
    (fun j hj => negacyclicMulZ_abs_le c s τ η hc hs j hj) k hk

/-- End-to-end Kronecker `NTT-769` exact equivalence for ML-DSA-65 (`β = 196`):
recovers exact `c·s₁` / `c·s₂` and matches ML-DSA mod `8380417`. -/
theorem ntt769_cs_exact (c s : List Int) (τ η : Nat) (hbeta : τ * η ≤ 196)
    (hc : sumRange mldsaN (fun i => ((c.getD i 0).natAbs : Int)) ≤ (τ : Int))
    (hs : ∀ j < mldsaN, (s.getD j 0).natAbs ≤ η) (k : Nat) (hk : k < mldsaN) :
    let res := invNtt7Q ntt769Q ntt769Zeta ntt769Inv128
      (multiplyNTTs7Q ntt769Q ntt769Zeta
        (ntt7Q ntt769Q ntt769Zeta (polyIntModQ ntt769Q c))
        (ntt7Q ntt769Q ntt769Zeta (polyIntModQ ntt769Q s)))
    modPm (res.getD k 0 : Int) (ntt769Q : Int) = (negacyclicMulZ c s).getD k 0 ∧
    modPm (res.getD k 0 : Int) (ntt769Q : Int) % (mldsaQ : Int) =
      ((negacyclicMulQ mldsaQ (polyIntModQ mldsaQ c) (polyIntModQ mldsaQ s)).getD k 0 : Int) := by
  dsimp only
  rw [ntt769_invNtt_multiplyNTTs_ntt]
  exact smallPrime_negacyclic_exact ntt769Q (τ * η) c s (by decide)
    (by
      dsimp only [ntt769Q]
      omega)
    (fun j hj => negacyclicMulZ_abs_le c s τ η hc hs j hj) k hk

/-- Generic 2-prime Garner CRT reconstruction `r1 + p1 * (((r2 - r1) * inv1) % p2)` centered
into `(-(p1*p2-1)/2, (p1*p2)/2]`. -/
def crt2Reconstruct (p1 p2 inv1 : Nat) (r1 r2 : Nat) : Int :=
  let t := ((((r2 : Int) - (r1 : Int)) * (inv1 : Int)) % (p2 : Int))
  modPm ((r1 : Int) + (p1 : Int) * t) ((p1 * p2 : Nat) : Int)

theorem crt2Reconstruct_exact (p1 p2 inv1 : Nat) (v : Int)
    (hp1 : 0 < p1) (hp2 : 1 < p2) (hinv : (p1 * inv1) % p2 = 1)
    (hlo : -((p1 * p2 : Nat) : Int) < 2 * v) (hhi : 2 * v ≤ ((p1 * p2 : Nat) : Int)) :
    crt2Reconstruct p1 p2 inv1 (v % (p1 : Int)).toNat (v % (p2 : Int)).toNat = v := by
  unfold crt2Reconstruct
  dsimp only
  rw [Int.toNat_of_nonneg (Int.emod_nonneg v (by omega)),
    Int.toNat_of_nonneg (Int.emod_nonneg v (by omega))]
  have hinv_i : ((p1 : Int) * (inv1 : Int)) % (p2 : Int) = 1 % (p2 : Int) := by
    rw [← Int.natCast_mul, ← Int.natCast_emod, hinv]
    exact (Int.emod_eq_of_lt (by omega) (by omega)).symm
  let t : Int := ((v % (p2 : Int) - v % (p1 : Int)) * (inv1 : Int)) % (p2 : Int)
  let x : Int := v % (p1 : Int) + (p1 : Int) * t
  have h1 : (x - v) % (p1 : Int) = 0 := by
    rw [show x - v = (v % (p1 : Int) - v) + (p1 : Int) * t by omega,
      Int.add_mul_emod_self_left, Int.sub_emod, Int.emod_emod, Int.sub_self, Int.zero_emod]
  have h2 : (x - v) % (p2 : Int) = 0 := by
    dsimp only [x, t]
    rw [Int.sub_emod, Int.add_emod, Int.mul_emod (p1 : Int), Int.emod_emod, ← Int.mul_emod,
      ← Int.mul_assoc, Int.mul_comm (p1 : Int), Int.mul_assoc, Int.mul_emod (_ - _), hinv_i,
      ← Int.mul_emod, Int.mul_one, ← Int.add_emod, ← Int.sub_emod,
      show v % (p1 : Int) + (v % (p2 : Int) - v % (p1 : Int)) - v = v % (p2 : Int) - v by omega,
      Int.sub_emod, Int.emod_emod, Int.sub_self, Int.zero_emod]
  have hprod : (x - v) % ((p1 * p2 : Nat) : Int) = 0 := by
    have hdm1 := Int.mul_ediv_add_emod (x - v) (p1 : Int)
    rw [h1, Int.add_zero] at hdm1
    let q1 := (x - v) / (p1 : Int)
    have hq1_p2 : q1 % (p2 : Int) = 0 := by
      have hz : ((p1 : Int) * q1 * (inv1 : Int)) % (p2 : Int) = 0 := by
        rw [hdm1, Int.mul_emod, h2, Int.zero_mul, Int.zero_emod]
      rw [show (p1 : Int) * q1 * (inv1 : Int) = ((p1 : Int) * (inv1 : Int)) * q1 by grind,
        Int.mul_emod, hinv_i, ← Int.mul_emod, Int.one_mul] at hz
      exact hz
    have hdm2 := Int.mul_ediv_add_emod q1 (p2 : Int)
    rw [hq1_p2, Int.add_zero] at hdm2
    rw [show x - v = ((p1 * p2 : Nat) : Int) * (q1 / (p2 : Int)) by
      rw [Int.natCast_mul, Int.mul_assoc, hdm2, hdm1], Int.mul_emod_right]
  have heq_mod : x % ((p1 * p2 : Nat) : Int) = v % ((p1 * p2 : Nat) : Int) := by
    have hdm := Int.mul_ediv_add_emod (x - v) ((p1 * p2 : Nat) : Int)
    rw [hprod, Int.add_zero] at hdm
    rw [show x = v + ((p1 * p2 : Nat) : Int) * ((x - v) / ((p1 * p2 : Nat) : Int)) by omega,
      Int.add_mul_emod_self_left]
  change modPm x ((p1 * p2 : Nat) : Int) = v
  unfold modPm
  rw [heq_mod]
  exact modPm_eq_self v ((p1 * p2 : Nat) : Int) (by exact_mod_cast Nat.mul_pos hp1 (by omega))
    hlo hhi

private theorem crt2_negacyclic_exact (p1 p2 inv1 τ B : Nat) (c s : List Int)
    (hp1 : 0 < p1) (hp2 : 1 < p2) (hinv : (p1 * inv1) % p2 = 1) (hfit : 2 * (τ * B) < p1 * p2)
    (hc : sumRange mldsaN (fun i => ((c.getD i 0).natAbs : Int)) ≤ (τ : Int))
    (hs : ∀ j < mldsaN, (s.getD j 0).natAbs ≤ B) (k : Nat) (hk : k < mldsaN) :
    crt2Reconstruct p1 p2 inv1
      ((negacyclicMulQ p1 (polyIntModQ p1 c) (polyIntModQ p1 s)).getD k 0)
      ((negacyclicMulQ p2 (polyIntModQ p2 c) (polyIntModQ p2 s)).getD k 0) =
      (negacyclicMulZ c s).getD k 0 := by
  have h1 := negacyclicMulZ_mod_eq_negacyclicMulQ p1 c s hp1 k hk
  have h2 := negacyclicMulZ_mod_eq_negacyclicMulQ p2 c s (by omega) k hk
  have hb := negacyclicMulZ_abs_le c s τ B hc hs k hk
  rw [show (negacyclicMulQ p1 (polyIntModQ p1 c) (polyIntModQ p1 s)).getD k 0 =
        ((negacyclicMulZ c s).getD k 0 % (p1 : Int)).toNat by omega,
      show (negacyclicMulQ p2 (polyIntModQ p2 c) (polyIntModQ p2 s)).getD k 0 =
        ((negacyclicMulZ c s).getD k 0 % (p2 : Int)).toNat by omega]
  exact crt2Reconstruct_exact p1 p2 inv1 ((negacyclicMulZ c s).getD k 0) hp1 hp2 hinv
    (by omega) (by omega)

/-- Exact 2-prime CRT equivalence for `c·t₀` and `c·(t₀ - s₂)` across ALL ML-DSA-{44, 65, 87}:
using `(p₁, p₂) = (257, 3329)` (`p₁·p₂ = 855,553`, `inv₁ = 1943`), two 7-layer NTTs reconstruct
any negacyclic product with `τ · B ≤ 245,880 < 427,776` bit-exactly and match mod `8380417`. -/
theorem crt_257_3329_ct0_exact (c t0 : List Int) (τ B : Nat) (hbound : τ * B ≤ 245880)
    (hc : sumRange mldsaN (fun i => ((c.getD i 0).natAbs : Int)) ≤ (τ : Int))
    (ht : ∀ j < mldsaN, (t0.getD j 0).natAbs ≤ B) (k : Nat) (hk : k < mldsaN) :
    let r257 := invNtt7Q fnt257Q fnt257Zeta fnt257Inv128
      (multiplyNTTs7Q fnt257Q fnt257Zeta
        (ntt7Q fnt257Q fnt257Zeta (polyIntModQ fnt257Q c))
        (ntt7Q fnt257Q fnt257Zeta (polyIntModQ fnt257Q t0)))
    let r3329 := invNtt (multiplyNTTs (ntt (polyIntModQ mlkemQ c)) (ntt (polyIntModQ mlkemQ t0)))
    crt2Reconstruct fnt257Q mlkemQ 1943 (r257.getD k 0) (r3329.getD k 0) =
      (negacyclicMulZ c t0).getD k 0 ∧
    crt2Reconstruct fnt257Q mlkemQ 1943 (r257.getD k 0) (r3329.getD k 0) % (mldsaQ : Int) =
      ((negacyclicMulQ mldsaQ (polyIntModQ mldsaQ c) (polyIntModQ mldsaQ t0)).getD k 0 : Int) := by
  dsimp only
  rw [fnt257_invNtt_multiplyNTTs_ntt, mlkem_invNtt_multiplyNTTs_ntt, ← negacyclicMulQ_mlkem_eq]
  have hex := crt2_negacyclic_exact fnt257Q mlkemQ 1943 τ B c t0 (by decide) (by decide) (by decide)
    (by
      dsimp only [fnt257Q, mlkemQ]
      omega) hc ht k hk
  exact ⟨hex, by rw [hex, negacyclicMulZ_mod_eq_negacyclicMulQ mldsaQ c t0 (by decide) k hk]⟩

/-- 2-prime `FNT-257 × NTT-769` CRT exactness (`257 * 769 = 197,633`, `inv₁ = 386`) for any
exact negacyclic product bounded by `98,816`. -/
theorem crt_257_769_exact (c s : List Int) (τ B : Nat) (hbound : τ * B ≤ 98816)
    (hc : sumRange mldsaN (fun i => ((c.getD i 0).natAbs : Int)) ≤ (τ : Int))
    (hs : ∀ j < mldsaN, (s.getD j 0).natAbs ≤ B) (k : Nat) (hk : k < mldsaN) :
    let r257 := invNtt7Q fnt257Q fnt257Zeta fnt257Inv128
      (multiplyNTTs7Q fnt257Q fnt257Zeta
        (ntt7Q fnt257Q fnt257Zeta (polyIntModQ fnt257Q c))
        (ntt7Q fnt257Q fnt257Zeta (polyIntModQ fnt257Q s)))
    let r769 := invNtt7Q ntt769Q ntt769Zeta ntt769Inv128
      (multiplyNTTs7Q ntt769Q ntt769Zeta
        (ntt7Q ntt769Q ntt769Zeta (polyIntModQ ntt769Q c))
        (ntt7Q ntt769Q ntt769Zeta (polyIntModQ ntt769Q s)))
    crt2Reconstruct fnt257Q ntt769Q 386 (r257.getD k 0) (r769.getD k 0) =
      (negacyclicMulZ c s).getD k 0 := by
  dsimp only
  rw [fnt257_invNtt_multiplyNTTs_ntt, ntt769_invNtt_multiplyNTTs_ntt]
  exact crt2_negacyclic_exact fnt257Q ntt769Q 386 τ B c s (by decide) (by decide) (by decide)
    (by
      dsimp only [fnt257Q, ntt769Q]
      omega) hc hs k hk

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.Math
