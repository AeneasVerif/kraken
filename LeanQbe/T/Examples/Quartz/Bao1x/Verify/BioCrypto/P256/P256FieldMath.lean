/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.FiatCrypto.P256Ecc.CurveMath
public import LeanQbe.T.Logic.LimbGrind

/-!
# NIST P-256 `8×32` Lazy `[0, 2^256)` Montgomery Field & Modular-`n` Arithmetic (`P256FieldMath`)

Pure mathematical specification and formal proofs (`<= std3`, zero `sorry`, zero Kraken TCB types)
for Layer 1 of the Baochip-1x BIO NIST P-256 zero-overlay firmware (`P256_BIO_INVARIANTS.md` §1):
1. Field prime `p256 = 2^256 - 2^224 + 2^192 + 2^96 - 1`, lazy folding constant
   `p256Delta = 2^256 - p256`, subgroup order `n256`, `kN = 2^256 - n256`, 0-mul 128-bit
   Montgomery inverse `-p256⁻¹ mod 2^128 = 1 + 2^96`, and `8×32` little-endian limb encodings.
2. Lazy `[0, 2^256)` primitives (`feLazyAdd`, `feLazySub`, `feLazySub2u`) with exact top-limb
   overflow/underflow predictor bounds (`k ∈ {0,1,2}` / `{0..4}`) and mod-`p256` congruence.
3. 2×4-limb interleaved CIOS Montgomery multiplication (`feLazyMul`), exact Pass-1/Pass-2 maxima
   (`W_max`, `U_full_max < 2^256 + p256`), No-Double-Wrap Lemma, and cancellation via
   `LimbGrind.mont_cancel_mod`.
4. Constant-time `feCnegP` (`FAST_CNEG_P`) and `feFreeze` exact 8-limb bit-predicate equivalence
   `feFreezeGeP L ↔ evalRadix (2^32) L ≥ p256`.
5. 8-iteration 32-bit CIOS `feMulModN` / `feMacModN` modulo `n256`, plus `online_s` 16-mul sparse
   Barrett reduction with the exact 4-term error budget `0 ≤ T - q*n256 < 2.664*n256 < 3*n256`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 600

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256

open LeanQbe.T.Examples.FiatCrypto.P256Ecc
open LeanQbe.T.LimbGrind

@[expose] public section

/-! ## 1. NIST P-256 Field & Subgroup Constants (`8×32` Limbs) -/

export LeanQbe.T.Examples.FiatCrypto.P256Ecc
  (p256 p256R p256RMod p256R2 p256RInv a256 b256 n256 Gx Gy
   fpAdd fpSub fpOpp fpMul fpSqr montMul montSqr toMont fromMont)

/-- Lazy folding constant `Δ = 2^256 - p256 = 2^224 - 2^192 - 2^96 + 1`. -/
def p256Delta : Nat := 2 ^ 256 - p256

/-- `8×32` little-endian limbs of `p256`. -/
def p256Limbs32 : List Nat :=
  [0xffffffff, 0xffffffff, 0xffffffff, 0, 0, 0, 1, 0xffffffff]

/-- `8×32` little-endian limbs of `Δ = 2^256 - p256`. -/
def p256DeltaLimbs32 : List Nat :=
  [1, 0, 0, 0xffffffff, 0xffffffff, 0xffffffff, 0xfffffffe, 0]

/-- Low 128 bits of subgroup order `n256`. -/
def n256Lo4 : Nat := 0xbce6faada7179e84f3b9cac2fc632551

/-- Folding constant `K_N = 2^256 - n256 < 2^224`. -/
def kN : Nat := 2 ^ 256 - n256

/-- 32-bit Montgomery constant `-n256⁻¹ mod 2^32` (`n0_inv`). -/
def n256MontN0_32 : Nat := 0xee00bc4f

/-- Montgomery conversion factor `R^2 mod n256` (`const_R2_n`). -/
def n256R2 : Nat :=
  0x66e12d94f3d956202845b2392b6bec594699799c49bd6fa683244c95be79eea2

/-- Exact modular inverse `R⁻¹ mod n256 = (2^256)⁻¹ mod n256`. -/
def n256RInv : Nat :=
  0x60d066334905c1e907f8b6041e607725badef3e243566fafce1bc8f79c197c79

/-- `8×32` little-endian limbs of `n256` (`const_N`). -/
def n256Limbs32 : List Nat :=
  [0xfc632551, 0xf3b9cac2, 0xa7179e84, 0xbce6faad, 0xffffffff, 0xffffffff, 0, 0xffffffff]

/-- Canonical Montgomery multiplication modulo `n256`: `(a * b * R⁻¹) mod n256`. -/
def ordMontMul (a b : Nat) : Nat := (a * b * n256RInv) % n256

/-- Map standard scalar into Montgomery domain modulo `n256`: `(a * 2^256) mod n256`. -/
def ordToMont (a : Nat) : Nat := (a * 2 ^ 256) % n256

/-- Map Montgomery scalar back to standard domain modulo `n256`: `(a * R⁻¹) mod n256`. -/
def ordFromMont (a : Nat) : Nat := (a * n256RInv) % n256

theorem p256_formula : p256 = 2 ^ 256 - 2 ^ 224 + 2 ^ 192 + 2 ^ 96 - 1 := by decide
theorem p256Delta_formula : p256Delta = 2 ^ 224 - 2 ^ 192 - 2 ^ 96 + 1 := by decide
theorem p256Delta_eq_RMod : p256Delta = p256RMod := by decide
theorem p256Delta_lt_pow224 : p256Delta < 2 ^ 224 := by decide
theorem p256_add_delta : p256 + p256Delta = 2 ^ 256 := by decide
theorem p256_odd : p256 % 2 = 1 := by decide
theorem p256_lt_pow256 : p256 < 2 ^ 256 := by decide
theorem pow256_lt_two_p256 : 2 ^ 256 < 2 * p256 := by decide

theorem evalRadix_p256Limbs32 : evalRadix (2 ^ 32) p256Limbs32 = p256 := by decide
theorem radixBound_p256Limbs32 : RadixBound 8 (2 ^ 32) p256Limbs32 := by
  refine ⟨rfl, ?_⟩
  decide
theorem evalRadix_p256DeltaLimbs32 : evalRadix (2 ^ 32) p256DeltaLimbs32 = p256Delta := by decide
theorem radixBound_p256DeltaLimbs32 : RadixBound 8 (2 ^ 32) p256DeltaLimbs32 := by
  refine ⟨rfl, ?_⟩
  decide

theorem n256_pos : 0 < n256 := by decide
theorem n256_odd : n256 % 2 = 1 := by decide
theorem n256_lt_p256 : n256 < p256 := by decide
theorem n256_lt_pow256 : n256 < 2 ^ 256 := by decide
theorem pow256_lt_two_n256 : 2 ^ 256 < 2 * n256 := by decide
theorem kN_pos : 0 < kN := by decide
theorem kN_lt_pow224 : kN < 2 ^ 224 := by decide
theorem n256_add_kN : n256 + kN = 2 ^ 256 := by decide
theorem evalRadix_n256Limbs32 : evalRadix (2 ^ 32) n256Limbs32 = n256 := by decide
theorem n256MontN0_32_spec : (n256 * n256MontN0_32 + 1) % 2 ^ 32 = 0 := by decide
theorem n256R_mul_RInv_mod : (2 ^ 256 * n256RInv) % n256 = 1 := by decide
theorem n256R2_mod_eq : (2 ^ 256 * 2 ^ 256) % n256 = n256R2 := by decide
theorem n256R2_lt : n256R2 < n256 := by decide

/-- Zero-multiplication 4-limb Montgomery inverse: `-p256⁻¹ mod 2^128 = 1 + 2^96`. -/
theorem p256_negInv_mod128 : (p256 * (1 + 2 ^ 96) + 1) % 2 ^ 128 = 0 := by decide

/-- Signed limb identity for `.Llazy_fold_add_reg` / `.Llazy_fold_sub_reg`. -/
theorem p256Delta_signed_form (k : Int) :
    k * (p256Delta : Int) = k - k * (2 ^ 96 : Int) - k * (2 ^ 192 : Int) + k * (2 ^ 224 : Int) := by
  have h : (p256Delta : Int) = 1 - (2 ^ 96 : Int) - (2 ^ 192 : Int) + (2 ^ 224 : Int) := by decide
  rw [h]
  grind

/-! ## 2. Lazy `[0, 2^256)` Addition, Subtraction & Fused `r2 - H_cub - 2*u2` -/

/-- Exact fold multiplier `k = c + h ∈ {0, 1, 2}` for `fe_add` (`p256_lazy_red.inc:162-191`). -/
def feLazyAddK (x y : Nat) : Nat :=
  let s := x + y
  let u := s % 2 ^ 256
  let c := s / 2 ^ 256
  let h := if 2 ^ 32 ≤ u / 2 ^ 224 + c then 1 else 0
  c + h

/-- Lazy `[0, 2^256)` field addition (`FE_LAZY_ADD_2X` / `.Llazy_fold_add_reg`). -/
def feLazyAdd (x y : Nat) : Nat :=
  ((x + y) % 2 ^ 256 + feLazyAddK x y * p256Delta) % 2 ^ 256

theorem feLazyAdd_spec {x y : Nat} (hx : x < 2 ^ 256) (hy : y < 2 ^ 256) :
    feLazyAddK x y ≤ 2 ∧
    feLazyAdd x y < 2 ^ 256 ∧
    feLazyAdd x y + feLazyAddK x y * p256 = x + y ∧
    feLazyAdd x y % p256 = (x + y) % p256 := by
  have hdelta : p256Delta = 2 ^ 224 - 2 ^ 192 - 2 ^ 96 + 1 := p256Delta_formula
  have hp : p256 + p256Delta = 2 ^ 256 := p256_add_delta
  have hlt : feLazyAdd x y < 2 ^ 256 := Nat.mod_lt _ (by omega)
  have hk : feLazyAddK x y ≤ 2 := by grind [feLazyAddK]
  have heq : feLazyAdd x y + feLazyAddK x y * p256 = x + y := by
    unfold feLazyAdd feLazyAddK
    by_cases hc : x + y < 2 ^ 256
    · have hdiv : (x + y) / 2 ^ 256 = 0 := Nat.div_eq_of_lt hc
      have hmod : (x + y) % 2 ^ 256 = x + y := Nat.mod_eq_of_lt hc
      simp only [hdiv, hmod, Nat.add_zero]
      have hu7 : (x + y) / 2 ^ 224 < 2 ^ 32 := by omega
      simp only [show ¬ 2 ^ 32 ≤ (x + y) / 2 ^ 224 by omega, ↓reduceIte,
        Nat.zero_mul, Nat.add_zero, Nat.mod_eq_of_lt hc]
    · have hdiv : (x + y) / 2 ^ 256 = 1 := by omega
      have hmod : (x + y) % 2 ^ 256 = x + y - 2 ^ 256 := by omega
      simp only [hdiv, hmod]
      by_cases hh : 2 ^ 32 ≤ (x + y - 2 ^ 256) / 2 ^ 224 + 1
      · simp only [hh, ↓reduceIte]
        have hlo : 2 ^ 256 ≤ (x + y - 2 ^ 256) + 2 * p256Delta := by omega
        have hhi : (x + y - 2 ^ 256) + 2 * p256Delta < 2 * 2 ^ 256 := by omega
        have hm : ((x + y - 2 ^ 256) + 2 * p256Delta) % 2 ^ 256 =
            (x + y - 2 ^ 256) + 2 * p256Delta - 2 ^ 256 := by omega
        omega
      · simp only [hh, ↓reduceIte]
        have hhi : (x + y - 2 ^ 256) + p256Delta < 2 ^ 256 := by omega
        have hm : ((x + y - 2 ^ 256) + (1 + 0) * p256Delta) % 2 ^ 256 =
            (x + y - 2 ^ 256) + p256Delta := by
          rw [Nat.add_zero, Nat.one_mul, Nat.mod_eq_of_lt hhi]
        omega
  refine ⟨hk, hlt, heq, ?_⟩
  rw [← heq, Nat.add_mul_mod_self_right]

/-- Exact fold multiplier `k = b + z ∈ {0, 1, 2}` for `fe_sub` (`p256_lazy_red.inc:199-247`). -/
def feLazySubK (x y : Nat) : Nat :=
  let b := if x < y then 1 else 0
  let u := if x < y then x + 2 ^ 256 - y else x - y
  let z := if u / 2 ^ 224 < b then 1 else 0
  b + z

/-- Lazy `[0, 2^256)` field subtraction (`LAZY_SUB_REG` / `.Llazy_fold_sub_reg`). -/
def feLazySub (x y : Nat) : Nat :=
  let u := if x < y then x + 2 ^ 256 - y else x - y
  (u + 2 * 2 ^ 256 - feLazySubK x y * p256Delta) % 2 ^ 256

theorem feLazySub_spec {x y : Nat} (hx : x < 2 ^ 256) (hy : y < 2 ^ 256) :
    feLazySubK x y ≤ 2 ∧
    feLazySub x y < 2 ^ 256 ∧
    feLazySub x y + y = x + feLazySubK x y * p256 ∧
    (feLazySub x y : Int) % (p256 : Int) = ((x : Int) - (y : Int)) % (p256 : Int) := by
  have hdelta : p256Delta = 2 ^ 224 - 2 ^ 192 - 2 ^ 96 + 1 := p256Delta_formula
  have hp : p256 + p256Delta = 2 ^ 256 := p256_add_delta
  have hlt : feLazySub x y < 2 ^ 256 := Nat.mod_lt _ (by omega)
  have hk : feLazySubK x y ≤ 2 := by grind [feLazySubK]
  have heq : feLazySub x y + y = x + feLazySubK x y * p256 := by
    unfold feLazySub feLazySubK
    by_cases hxy : x < y
    · simp only [hxy, ↓reduceIte]
      by_cases hz : (x + 2 ^ 256 - y) / 2 ^ 224 < 1
      · simp only [hz, ↓reduceIte]
        have hlo : 2 ^ 256 ≤ (x + 2 ^ 256 - y) + 2 * 2 ^ 256 - 2 * p256Delta := by omega
        have hhi : (x + 2 ^ 256 - y) + 2 * 2 ^ 256 - 2 * p256Delta < 2 * 2 ^ 256 := by omega
        omega
      · simp only [hz, ↓reduceIte]
        have hlo : 2 * 2 ^ 256 ≤ (x + 2 ^ 256 - y) + 2 * 2 ^ 256 - p256Delta := by omega
        have hhi : (x + 2 ^ 256 - y) + 2 * 2 ^ 256 - p256Delta < 3 * 2 ^ 256 := by omega
        omega
    · simp only [hxy, ↓reduceIte, Nat.not_lt_zero, Nat.add_zero, Nat.zero_mul, Nat.sub_zero]
      omega
  refine ⟨hk, hlt, heq, ?_⟩
  have hz : (feLazySub x y : Int) =
      (x : Int) - (y : Int) + (feLazySubK x y : Int) * (p256 : Int) := by
    omega
  rw [hz, Int.add_mul_emod_self_right]

/-- Borrow count `b ∈ {0, 1, 2, 3}` for fused `fe_sub_2u` (`r2 - H_cub - 2*u2`). -/
def feLazySub2uB (r2 hcub u2 : Nat) : Nat :=
  let rhs := hcub + 2 * u2
  if rhs ≤ r2 then 0
  else if rhs ≤ r2 + 2 ^ 256 then 1
  else if rhs ≤ r2 + 2 * 2 ^ 256 then 2
  else 3

/-- Fold multiplier `k = b + z ∈ {0..4}` for fused `fe_sub_2u` (`p256_e14_core.inc:1158-1212`). -/
def feLazySub2uK (r2 hcub u2 : Nat) : Nat :=
  let b := feLazySub2uB r2 hcub u2
  let u := r2 + b * 2 ^ 256 - (hcub + 2 * u2)
  let z := if u / 2 ^ 224 < b then 1 else 0
  b + z

/-- Fused lazy subtraction `r2 - H_cub - 2*u2 mod p256` (`fe_sub_2u`). -/
def feLazySub2u (r2 hcub u2 : Nat) : Nat :=
  let b := feLazySub2uB r2 hcub u2
  let u := r2 + b * 2 ^ 256 - (hcub + 2 * u2)
  (u + 4 * 2 ^ 256 - feLazySub2uK r2 hcub u2 * p256Delta) % 2 ^ 256

theorem feLazySub2u_spec {r2 hcub u2 : Nat}
    (hr : r2 < 2 ^ 256) (hh : hcub < 2 ^ 256) (hu : u2 < 2 ^ 256) :
    feLazySub2uB r2 hcub u2 ≤ 3 ∧
    feLazySub2uK r2 hcub u2 ≤ 4 ∧
    feLazySub2u r2 hcub u2 < 2 ^ 256 ∧
    feLazySub2u r2 hcub u2 + hcub + 2 * u2 = r2 + feLazySub2uK r2 hcub u2 * p256 ∧
    (feLazySub2u r2 hcub u2 : Int) % (p256 : Int) =
      ((r2 : Int) - (hcub : Int) - 2 * (u2 : Int)) % (p256 : Int) := by
  have hdelta : p256Delta = 2 ^ 224 - 2 ^ 192 - 2 ^ 96 + 1 := p256Delta_formula
  have hp : p256 + p256Delta = 2 ^ 256 := p256_add_delta
  have hb : feLazySub2uB r2 hcub u2 ≤ 3 := by grind [feLazySub2uB]
  have hk : feLazySub2uK r2 hcub u2 ≤ 4 := by grind [feLazySub2uK]
  have hlt : feLazySub2u r2 hcub u2 < 2 ^ 256 := Nat.mod_lt _ (by omega)
  have hu_lt : r2 + feLazySub2uB r2 hcub u2 * 2 ^ 256 - (hcub + 2 * u2) < 2 ^ 256 ∧
      hcub + 2 * u2 ≤ r2 + feLazySub2uB r2 hcub u2 * 2 ^ 256 := by grind [feLazySub2uB]
  have heq : feLazySub2u r2 hcub u2 + hcub + 2 * u2 = r2 + feLazySub2uK r2 hcub u2 * p256 := by
    dsimp only [feLazySub2u, feLazySub2uK]
    generalize feLazySub2uB r2 hcub u2 = b at hb hu_lt ⊢
    rcases (by omega : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3) with rfl | rfl | rfl | rfl
    · simp only [Nat.zero_mul, Nat.add_zero, Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero]
      omega
    all_goals
      split <;> omega
  refine ⟨hb, hk, hlt, heq, ?_⟩
  have hz : (feLazySub2u r2 hcub u2 : Int) =
      (r2 : Int) - (hcub : Int) - 2 * (u2 : Int) +
        (feLazySub2uK r2 hcub u2 : Int) * (p256 : Int) := by
    omega
  rw [hz, Int.add_mul_emod_self_right]

/-! ## 3. `fe_mul` 2×4-Limb Interleaved CIOS, No-Double-Wrap Lemma & `mont_cancel_mod` -/

/-- Zero-multiplication 4-limb Montgomery quotient `Q = S * (1 + 2^96) mod 2^128`. -/
def montQ4 (s : Nat) : Nat := ((s % 2 ^ 128) * (1 + 2 ^ 96)) % 2 ^ 128

/-- Single 4-limb (128-bit) Montgomery reduction `(S + Q * p256) / 2^128`. -/
def montRed4 (s : Nat) : Nat := (s + montQ4 s * p256) / 2 ^ 128

/-- Pass 1 of 2×4-limb interleaved CIOS: `W = montRed4 (A_lo * B)`. -/
def feLazyMulPass1 (a b : Nat) : Nat := montRed4 ((a % 2 ^ 128) * b)

/-- Pass 2 of 2×4-limb interleaved CIOS: `U_full = montRed4 (W + A_hi * B)`. -/
def feLazyMulPass2 (a b : Nat) : Nat := montRed4 (feLazyMulPass1 a b + (a / 2 ^ 128) * b)

/-- Exact `fe_mul` (`E10_CIOS_COMPACT` / `C1C_2X_NOJ0` / `E14_MUL_SH_*`), single fold `k = c8`. -/
def feLazyMul (a b : Nat) : Nat :=
  let u := feLazyMulPass2 a b
  u % 2 ^ 256 + (u / 2 ^ 256) * p256Delta

/-- Exact Pass-1 maximum `W_max` from `P256_BIO_INVARIANTS.md` §1.2.4. -/
def feLazyMulWMax : Nat :=
  0x1ffffffff00000000fffffffffffffffe00000001fffffffefffffffffffffffd

/-- Exact Pass-2 maximum `U_full_max` from `P256_BIO_INVARIANTS.md` §1.2.4. -/
def feLazyMulUFullMax : Nat :=
  0x1ffffffff00000001000000000000000000000000fffffffffffffffffffffffc

/-- 0-mul 4-limb quotient formula: `q0 = s0, q1 = s1, q2 = s2, q3 = (s3 + s0) mod 2^32`. -/
theorem montQ4_limbs {s0 s1 s2 s3 : Nat}
    (h0 : s0 < 2 ^ 32) (h1 : s1 < 2 ^ 32) (h2 : s2 < 2 ^ 32) (h3 : s3 < 2 ^ 32) :
    montQ4 (evalRadix (2 ^ 32) [s0, s1, s2, s3]) =
      evalRadix (2 ^ 32) [s0, s1, s2, (s3 + s0) % 2 ^ 32] := by
  simp only [montQ4, evalRadix]
  have hlt : s0 + 2 ^ 32 * (s1 + 2 ^ 32 * (s2 + 2 ^ 32 * (s3 + 2 ^ 32 * 0))) < 2 ^ 128 := by omega
  rw [Nat.mod_eq_of_lt hlt]
  have hdiv : s3 + s0 = (s3 + s0) % 2 ^ 32 + 2 ^ 32 * ((s3 + s0) / 2 ^ 32) :=
    (Nat.mod_add_div (s3 + s0) (2 ^ 32)).symm
  have hrew : (s0 + 2 ^ 32 * (s1 + 2 ^ 32 * (s2 + 2 ^ 32 * (s3 + 2 ^ 32 * 0)))) * (1 + 2 ^ 96) =
      (s0 + 2 ^ 32 * (s1 + 2 ^ 32 * (s2 + 2 ^ 32 * ((s3 + s0) % 2 ^ 32 + 2 ^ 32 * 0)))) +
        2 ^ 128 * ((s3 + s0) / 2 ^ 32 + s1 + 2 ^ 32 * s2 + 2 ^ 64 * s3) := by
    grind
  rw [hrew, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]

/-- Exact 128-bit divisibility of `S + montQ4(S) * p256`. -/
theorem montRed4_exact (s : Nat) : 2 ^ 128 * montRed4 s = s + montQ4 s * p256 := by
  unfold montRed4 montQ4
  have hmod : (s + ((s % 2 ^ 128) * (1 + 2 ^ 96) % 2 ^ 128) * p256) % 2 ^ 128 = 0 := by
    have hinv : ((1 + 2 ^ 96) * p256 + 1) % 2 ^ 128 = 0 := by
      rw [Nat.mul_comm]
      exact p256_negInv_mod128
    have h1 : ((s % 2 ^ 128) * (1 + 2 ^ 96) % 2 ^ 128 * p256) % 2 ^ 128 =
        (s * ((1 + 2 ^ 96) * p256)) % 2 ^ 128 := by
      rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.mul_assoc,
        Nat.mul_mod (s % 2 ^ 128), Nat.mod_mod, ← Nat.mul_mod]
    rw [Nat.add_mod, h1, ← Nat.add_mod,
      show s + s * ((1 + 2 ^ 96) * p256) = s * ((1 + 2 ^ 96) * p256 + 1) by grind,
      Nat.mul_mod, hinv, Nat.mul_zero, Nat.zero_mod]
  have hdm := Nat.div_add_mod (s + ((s % 2 ^ 128) * (1 + 2 ^ 96) % 2 ^ 128) * p256) (2 ^ 128)
  rw [hmod, Nat.add_zero] at hdm
  exact hdm

theorem feLazyMulPass1_le_max {a b : Nat} (hb : b < 2 ^ 256) :
    feLazyMulPass1 a b ≤ feLazyMulWMax ∧ feLazyMulPass1 a b / 2 ^ 256 ≤ 1 := by
  unfold feLazyMulPass1 montRed4
  have hq : montQ4 ((a % 2 ^ 128) * b) ≤ 2 ^ 128 - 1 := by
    have := Nat.mod_lt ((a % 2 ^ 128 * b) % 2 ^ 128 * (1 + 2 ^ 96)) (by decide : 0 < 2 ^ 128)
    unfold montQ4
    omega
  have hmul : (a % 2 ^ 128) * b ≤ (2 ^ 128 - 1) * (2 ^ 256 - 1) :=
    Nat.mul_le_mul (by omega) (by omega)
  have hqp : montQ4 ((a % 2 ^ 128) * b) * p256 ≤ (2 ^ 128 - 1) * p256 :=
    Nat.mul_le_mul_right p256 hq
  have htop : ((2 ^ 128 - 1) * (2 ^ 256 - 1) + (2 ^ 128 - 1) * p256) / 2 ^ 128 =
      feLazyMulWMax := by decide
  have hle : ((a % 2 ^ 128) * b + montQ4 ((a % 2 ^ 128) * b) * p256) / 2 ^ 128 ≤
      feLazyMulWMax := by
    rw [← htop]
    exact Nat.div_le_div_right (Nat.add_le_add hmul hqp)
  refine ⟨hle, ?_⟩
  have hw2 : feLazyMulWMax < 2 * 2 ^ 256 := by decide
  omega

theorem feLazyMulPass2_le_max {a b : Nat} (ha : a < 2 ^ 256) (hb : b < 2 ^ 256) :
    feLazyMulPass2 a b ≤ feLazyMulUFullMax ∧
    feLazyMulPass2 a b < 2 ^ 256 + p256 ∧
    feLazyMulPass2 a b / 2 ^ 256 ≤ 1 := by
  have ⟨hw, _⟩ := feLazyMulPass1_le_max (a := a) hb
  unfold feLazyMulPass2 montRed4
  have hq : montQ4 (feLazyMulPass1 a b + (a / 2 ^ 128) * b) ≤ 2 ^ 128 - 1 := by
    have := Nat.mod_lt ((feLazyMulPass1 a b + a / 2 ^ 128 * b) % 2 ^ 128 * (1 + 2 ^ 96))
      (by decide : 0 < 2 ^ 128)
    unfold montQ4
    omega
  have hmul : (a / 2 ^ 128) * b ≤ (2 ^ 128 - 1) * (2 ^ 256 - 1) :=
    Nat.mul_le_mul (by omega) (by omega)
  have hqp : montQ4 (feLazyMulPass1 a b + (a / 2 ^ 128) * b) * p256 ≤ (2 ^ 128 - 1) * p256 :=
    Nat.mul_le_mul_right p256 hq
  have htop : (feLazyMulWMax + (2 ^ 128 - 1) * (2 ^ 256 - 1) + (2 ^ 128 - 1) * p256) / 2 ^ 128 =
      feLazyMulUFullMax := by decide
  have hle : (feLazyMulPass1 a b + (a / 2 ^ 128) * b +
      montQ4 (feLazyMulPass1 a b + (a / 2 ^ 128) * b) * p256) / 2 ^ 128 ≤ feLazyMulUFullMax := by
    rw [← htop]
    exact Nat.div_le_div_right (Nat.add_le_add (Nat.add_le_add hw hmul) hqp)
  have hbound : feLazyMulUFullMax < 2 ^ 256 + p256 := by decide
  have hbound2 : feLazyMulUFullMax < 2 * 2 ^ 256 := by decide
  exact ⟨hle, Nat.lt_of_le_of_lt hle hbound, by omega⟩

/-- **Headline Theorem (`fe_mul` 2×4-Limb CIOS + No-Double-Wrap + `LimbGrind.mont_cancel_mod`):**
For any lazy inputs `a, b ∈ [0, 2^256)`, the single-fold `k = c8 ∈ {0, 1}` produces an output
strictly in `[0, 2^256)` with zero double-wrap, congruent to `montMul a b = (a*b*R⁻¹) mod p256`. -/
theorem feLazyMul_spec {a b : Nat} (ha : a < 2 ^ 256) (hb : b < 2 ^ 256) :
    feLazyMul a b < 2 ^ 256 ∧ feLazyMul a b % p256 = montMul a b := by
  have ⟨_, hlt_p, hc8⟩ := feLazyMulPass2_le_max ha hb
  have hp : p256 + p256Delta = 2 ^ 256 := p256_add_delta
  have hout_lt : feLazyMul a b < 2 ^ 256 := by
    dsimp only [feLazyMul]
    have hdiv : feLazyMulPass2 a b =
        feLazyMulPass2 a b % 2 ^ 256 + 2 ^ 256 * (feLazyMulPass2 a b / 2 ^ 256) :=
      (Nat.mod_add_div (feLazyMulPass2 a b) (2 ^ 256)).symm
    rcases (by omega : feLazyMulPass2 a b / 2 ^ 256 = 0 ∨ feLazyMulPass2 a b / 2 ^ 256 = 1) with
      h0 | h1
    · rw [h0, Nat.zero_mul, Nat.add_zero]
      exact Nat.mod_lt _ (Nat.two_pow_pos 256)
    · rw [h1, Nat.one_mul]
      rw [h1, Nat.mul_one] at hdiv
      omega
  have hout_mod : feLazyMul a b % p256 = feLazyMulPass2 a b % p256 := by
    dsimp only [feLazyMul]
    have h1 : feLazyMulPass2 a b % 2 ^ 256 + (feLazyMulPass2 a b / 2 ^ 256) * p256Delta +
        (feLazyMulPass2 a b / 2 ^ 256) * p256 = feLazyMulPass2 a b := by
      have hmul : (feLazyMulPass2 a b / 2 ^ 256) * p256Delta +
          (feLazyMulPass2 a b / 2 ^ 256) * p256 =
          (feLazyMulPass2 a b / 2 ^ 256) * 2 ^ 256 := by
        rw [← Nat.mul_add, Nat.add_comm p256Delta, hp]
      omega
    conv =>
      rhs
      rw [← h1]
    rw [Nat.add_mul_mod_self_right]
  have hpass1 := montRed4_exact ((a % 2 ^ 128) * b)
  have hpass2 := montRed4_exact (feLazyMulPass1 a b + (a / 2 ^ 128) * b)
  change 2 ^ 128 * feLazyMulPass1 a b = _ at hpass1
  change 2 ^ 128 * feLazyMulPass2 a b = _ at hpass2
  have h256 : 2 ^ 256 * feLazyMulPass2 a b =
      a * b + (montQ4 ((a % 2 ^ 128) * b) +
        2 ^ 128 * montQ4 (feLazyMulPass1 a b + (a / 2 ^ 128) * b)) * p256 := by
    have ha_split : a = a % 2 ^ 128 + 2 ^ 128 * (a / 2 ^ 128) := (Nat.mod_add_div a (2 ^ 128)).symm
    have hpow : 2 ^ 256 = 2 ^ 128 * 2 ^ 128 := by decide
    have hmul := congrArg (2 ^ 128 * ·) hpass2
    grind
  have hcong : (p256R * (feLazyMulPass2 a b % p256)) % p256 = (a * b) % p256 := by
    unfold p256R
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, h256, Nat.add_mul_mod_self_right]
  have hcancel := mont_cancel_mod hcong p256R_mul_RInv (Nat.mod_lt _ p256_pos)
  refine ⟨hout_lt, ?_⟩
  rw [hout_mod, hcancel]
  rfl

/-! ## 4. Constant-Time `feCnegP` (`FAST_CNEG_P`) & Exact 8-Limb `feFreeze` Predicate -/

/-- Constant-time conditional negation modulo `p256` (`FAST_CNEG_P`, precondition `x < p256`). -/
def feCnegP (x : Nat) (neg : Bool) : Nat :=
  if neg then p256 - x else x

/-- Bitwise `~x + (p256 + 1 - 2^256)` algebraic identity for `FAST_CNEG_P`. -/
theorem feCnegP_bitwise_identity {x : Nat} (hx : x < p256) :
    ((2 ^ 256 - 1 - x) + (p256 + 1)) % 2 ^ 256 = p256 - x := by
  have hp := p256_lt_pow256
  omega

theorem feCnegP_spec {x : Nat} (hx : x < p256) (neg : Bool) :
    feCnegP x neg < 2 ^ 256 ∧
    (0 < x → 0 < feCnegP x neg ∧ feCnegP x neg < p256) ∧
    (feCnegP x neg : Int) % (p256 : Int) =
      (if neg then -(x : Int) else (x : Int)) % (p256 : Int) := by
  have hp := p256_lt_pow256
  cases neg
  · simp only [feCnegP, Bool.false_eq_true, ↓reduceIte]
    exact ⟨by omega, fun hpos => ⟨hpos, hx⟩, trivial⟩
  · simp only [feCnegP, ↓reduceIte]
    refine ⟨by omega, fun hpos => ⟨by omega, by omega⟩, ?_⟩
    have hz : ((p256 - x : Nat) : Int) = -(x : Int) + 1 * (p256 : Int) := by omega
    rw [hz, Int.add_mul_emod_self_right]

/-- Exact 8-limb `x ≥ p256` bit-predicate from `p256_lazy_red.inc:1399-1420`. -/
def feFreezeGeP (L : List Nat) : Prop :=
  let l0 := L.getD 0 0
  let l1 := L.getD 1 0
  let l2 := L.getD 2 0
  let l3 := L.getD 3 0
  let l4 := L.getD 4 0
  let l5 := L.getD 5 0
  let l6 := L.getD 6 0
  let l7 := L.getD 7 0
  l7 = 0xffffffff ∧
  l6 + (if (l0 = 0xffffffff ∧ l1 = 0xffffffff ∧ l2 = 0xffffffff) ∨
      l3 ≠ 0 ∨ l4 ≠ 0 ∨ l5 ≠ 0 then 1 else 0) ≥ 2

/-- **Exact `fe_freeze` Bit-Predicate Equivalence (`p256_lazy_red.inc:1399-1420`).** -/
theorem feFreezeGeP_iff {L : List Nat} (hL : RadixBound 8 (2 ^ 32) L) :
    feFreezeGeP L ↔ evalRadix (2 ^ 32) L ≥ p256 := by
  rcases hL with ⟨hlen, hbnd⟩
  rcases L with
    _ | ⟨l0, _ | ⟨l1, _ | ⟨l2, _ | ⟨l3, _ | ⟨l4, _ | ⟨l5, _ | ⟨l6, _ | ⟨l7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals try (simp at hlen)
  have h0 : l0 < 2 ^ 32 := hbnd l0 (by simp)
  have h1 : l1 < 2 ^ 32 := hbnd l1 (by simp)
  have h2 : l2 < 2 ^ 32 := hbnd l2 (by simp)
  have h3 : l3 < 2 ^ 32 := hbnd l3 (by simp)
  have h4 : l4 < 2 ^ 32 := hbnd l4 (by simp)
  have h5 : l5 < 2 ^ 32 := hbnd l5 (by simp)
  have h6 : l6 < 2 ^ 32 := hbnd l6 (by simp)
  have h7 : l7 < 2 ^ 32 := hbnd l7 (by simp)
  have hp : p256 = 0xffffffff + 2 ^ 32 * (0xffffffff + 2 ^ 32 * (0xffffffff +
      2 ^ 32 * (0 + 2 ^ 32 * (0 + 2 ^ 32 * (0 + 2 ^ 32 * (1 + 2 ^ 32 * 0xffffffff)))))) := by
    decide
  simp only [feFreezeGeP, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.getD, evalRadix, Nat.mul_zero, Nat.add_zero]
  rw [hp]
  by_cases hc : (l0 = 0xffffffff ∧ l1 = 0xffffffff ∧ l2 = 0xffffffff) ∨
      l3 ≠ 0 ∨ l4 ≠ 0 ∨ l5 ≠ 0
  · simp only [hc, ↓reduceIte]
    rcases hc with ⟨rfl, rfl, rfl⟩ | h3 | h4 | h5 <;> omega
  · simp only [hc, ↓reduceIte, Nat.add_zero]
    have hlo : l0 + 2 ^ 32 * (l1 + 2 ^ 32 * l2) <
        0xffffffff + 2 ^ 32 * (0xffffffff + 2 ^ 32 * 0xffffffff) := by
      by_cases e0 : l0 = 0xffffffff
      · by_cases e1 : l1 = 0xffffffff
        · have : l2 ≠ 0xffffffff := fun e2 => hc (Or.inl ⟨e0, e1, e2⟩)
          omega
        · omega
      · omega
    have h30 : l3 = 0 := Classical.byContradiction fun h => hc (Or.inr (Or.inl h))
    have h40 : l4 = 0 := Classical.byContradiction fun h => hc (Or.inr (Or.inr (Or.inl h)))
    have h50 : l5 = 0 := Classical.byContradiction fun h => hc (Or.inr (Or.inr (Or.inr h)))
    subst h30 h40 h50
    omega

/-- Canonicalization `fe_freeze`: single conditional fold `k = 𝟙[x ≥ p256]`. -/
def feFreeze (x : Nat) : Nat :=
  (x + (if p256 ≤ x then 1 else 0) * p256Delta) % 2 ^ 256

theorem feFreeze_spec {x : Nat} (hx : x < 2 ^ 256) :
    feFreeze x = x % p256 ∧ feFreeze x < p256 := by
  have hp := p256_add_delta
  have h2p := pow256_lt_two_p256
  unfold feFreeze
  by_cases hge : p256 ≤ x
  · simp only [hge, ↓reduceIte, Nat.one_mul]
    have heq : (x + p256Delta) % 2 ^ 256 = x - p256 := by omega
    rw [heq]
    have hlt : x - p256 < p256 := by omega
    exact ⟨by rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hlt], hlt⟩
  · simp only [hge, ↓reduceIte, Nat.zero_mul, Nat.add_zero, Nat.mod_eq_of_lt hx]
    exact ⟨(Nat.mod_eq_of_lt (by omega)).symm, by omega⟩

/-! ## 5. 8-Iteration 32-Bit CIOS Mod `n256` (`fe_mul_mod_n` / `fe_mac_mod_n`) -/

/-- Constant-time conditional subtraction modulo `n256` (`csub_n` / `csub_n0`). -/
def csubN (x : Nat) : Nat := if n256 ≤ x then x - n256 else x

theorem csubN_spec {x : Nat} (hx : x < 2 * n256) :
    csubN x = x % n256 ∧ csubN x < n256 := by
  unfold csubN
  by_cases hge : n256 ≤ x
  · simp only [hge, ↓reduceIte]
    have hlt : x - n256 < n256 := by omega
    exact ⟨by rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hlt], hlt⟩
  · simp only [hge, ↓reduceIte]
    exact ⟨(Nat.mod_eq_of_lt (by omega)).symm, by omega⟩

/-- Single 32-bit CIOS iteration modulo `n256`: `(T + ai * b + m * n256) / 2^32`. -/
def ciosStep32N (t ai b : Nat) : Nat :=
  let s := t + ai * b
  let m := ((s % 2 ^ 32) * n256MontN0_32) % 2 ^ 32
  (s + m * n256) / 2 ^ 32

/-- `k`-iteration 32-bit CIOS loop mod `n256` with initial accumulator `t` (`fe_mac_mod_n`). -/
def ciosLoop32N : Nat → Nat → Nat → Nat → Nat
  | 0, t, _, _ => t
  | k + 1, t, a, b => ciosLoop32N k (ciosStep32N t (a % 2 ^ 32) b) (a / 2 ^ 32) b

/-- 8-iteration 32-bit CIOS multiply-accumulate modulo `n256` (`fe_mac_mod_n`). -/
def feMacModN (a b z : Nat) : Nat :=
  csubN (ciosLoop32N 8 z a b)

/-- 8-iteration 32-bit CIOS multiplication modulo `n256` (`fe_mul_mod_n`). -/
def feMulModN (a b : Nat) : Nat :=
  feMacModN a b 0

theorem ciosStep32N_spec {t ai b : Nat} (ht : t < 2 * n256) (hai : ai < 2 ^ 32) (hb : b < n256) :
    ciosStep32N t ai b < 2 * n256 ∧
    (2 ^ 32 * ciosStep32N t ai b) % n256 = (t + ai * b) % n256 := by
  unfold ciosStep32N
  dsimp only
  let s := t + ai * b
  let m := ((s % 2 ^ 32) * n256MontN0_32) % 2 ^ 32
  have hm : m < 2 ^ 32 := Nat.mod_lt _ (by decide)
  have hdvd : (s + m * n256) % 2 ^ 32 = 0 := by
    have hinv : (n256MontN0_32 * n256 + 1) % 2 ^ 32 = 0 := by
      rw [Nat.mul_comm]
      exact n256MontN0_32_spec
    have h1 : (m * n256) % 2 ^ 32 = (s * (n256MontN0_32 * n256)) % 2 ^ 32 := by
      rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.mul_assoc,
        Nat.mul_mod (s % 2 ^ 32), Nat.mod_mod, ← Nat.mul_mod]
    rw [Nat.add_mod, h1, ← Nat.add_mod,
      show s + s * (n256MontN0_32 * n256) = s * (n256MontN0_32 * n256 + 1) by grind,
      Nat.mul_mod, hinv, Nat.mul_zero, Nat.zero_mod]
  have hexact : 2 ^ 32 * ((s + m * n256) / 2 ^ 32) = s + m * n256 := by
    have hdm := Nat.div_add_mod (s + m * n256) (2 ^ 32)
    rw [hdvd, Nat.add_zero] at hdm
    exact hdm
  have h1 : ai * b ≤ (2 ^ 32 - 1) * (n256 - 1) := Nat.mul_le_mul (by omega) (by omega)
  have h2 : m * n256 ≤ (2 ^ 32 - 1) * n256 := Nat.mul_le_mul_right n256 (by omega)
  have hlt : s + m * n256 < 2 ^ 32 * (2 * n256) := by
    have hn := n256_pos
    have hle : s + m * n256 ≤ (2 * n256 - 1) + (2 ^ 32 - 1) * (n256 - 1) + (2 ^ 32 - 1) * n256 :=
      Nat.add_le_add (Nat.add_le_add (by omega) h1) h2
    have hcmp : (2 * n256 - 1) + (2 ^ 32 - 1) * (n256 - 1) + (2 ^ 32 - 1) * n256 <
        2 ^ 32 * (2 * n256) := by
      have h1' : (2 ^ 32 - 1) * (n256 - 1) ≤ (2 ^ 32 - 1) * n256 := Nat.mul_le_mul_left _ (by omega)
      omega
    exact Nat.lt_of_le_of_lt hle hcmp
  refine ⟨?_, ?_⟩
  · change (s + m * n256) / 2 ^ 32 < 2 * n256
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos 32), Nat.mul_comm (2 * n256) (2 ^ 32)]
    exact hlt
  · change (2 ^ 32 * ((s + m * n256) / 2 ^ 32)) % n256 = s % n256
    rw [hexact, Nat.add_mul_mod_self_right]

private theorem ciosLoop32N_inv (k : Nat) :
    ∀ t a b, t < 2 * n256 → b < n256 →
      ciosLoop32N k t a b < 2 * n256 ∧
      (2 ^ (32 * k) * ciosLoop32N k t a b) % n256 = (t + (a % 2 ^ (32 * k)) * b) % n256 := by
  induction k with
  | zero =>
    intro t a b ht _
    simp only [ciosLoop32N, Nat.mul_zero, Nat.pow_zero, Nat.one_mul, Nat.mod_one, Nat.zero_mul,
      Nat.add_zero]
    exact ⟨ht, trivial⟩
  | succ k ih =>
    intro t a b ht hb
    have ⟨ht1, hm1⟩ := ciosStep32N_spec ht (Nat.mod_lt a (Nat.two_pow_pos 32)) hb
    have ⟨hk_lt, hk_mod⟩ := ih (ciosStep32N t (a % 2 ^ 32) b) (a / 2 ^ 32) b ht1 hb
    refine ⟨hk_lt, ?_⟩
    simp only [ciosLoop32N]
    have hpow : 2 ^ (32 * (k + 1)) = 2 ^ 32 * 2 ^ (32 * k) := by
      rw [Nat.mul_add, Nat.mul_one, Nat.pow_add, Nat.mul_comm]
    have hsplit : a % (2 ^ 32 * 2 ^ (32 * k)) = a % 2 ^ 32 + 2 ^ 32 * (a / 2 ^ 32 % 2 ^ (32 * k)) :=
      Nat.mod_mul
    calc (2 ^ (32 * (k + 1)) * ciosLoop32N k (ciosStep32N t (a % 2 ^ 32) b) (a / 2 ^ 32) b) % n256
        = (2 ^ 32 * (2 ^ (32 * k) * ciosLoop32N k (ciosStep32N t (a % 2 ^ 32) b) (a / 2 ^ 32) b)) %
            n256 := by rw [hpow, Nat.mul_assoc]
      _ = (2 ^ 32 * (ciosStep32N t (a % 2 ^ 32) b + a / 2 ^ 32 % 2 ^ (32 * k) * b)) % n256 := by
            rw [Nat.mul_mod (2 ^ 32), hk_mod, ← Nat.mul_mod]
      _ = (t + a % 2 ^ 32 * b + 2 ^ 32 * (a / 2 ^ 32 % 2 ^ (32 * k) * b)) % n256 := by
            rw [Nat.mul_add, Nat.add_mod, hm1, ← Nat.add_mod]
      _ = (t + a % 2 ^ (32 * (k + 1)) * b) % n256 := by
            rw [hpow, hsplit, Nat.add_mul, ← Nat.add_assoc, Nat.mul_assoc (2 ^ 32)]

/-- **Headline Theorem (`fe_mac_mod_n` / `fe_mul_mod_n` via `LimbGrind.mont_cancel_mod`):**
For `a, b < n256` and arbitrary `z < 2^256`, 8-step 32-bit CIOS + `csubN` yields exact canonical
`((z + a * b) * R⁻¹) mod n256`. -/
theorem feMacModN_spec {a b z : Nat} (ha : a < n256) (hb : b < n256) (hz : z < 2 ^ 256) :
    feMacModN a b z = ((z + a * b) * n256RInv) % n256 ∧ feMacModN a b z < n256 := by
  have hz2n : z < 2 * n256 := Nat.lt_trans hz pow256_lt_two_n256
  have ⟨hlt, hmod⟩ := ciosLoop32N_inv 8 z a b hz2n hb
  have ha_mod : a % 2 ^ 256 = a := Nat.mod_eq_of_lt (Nat.lt_trans ha n256_lt_pow256)
  rw [show 32 * 8 = 256 from rfl, ha_mod] at hmod
  have ⟨hcs_eq, hcs_lt⟩ := csubN_spec hlt
  have hcong : (2 ^ 256 * feMacModN a b z) % n256 = (z + a * b) % n256 := by
    unfold feMacModN
    rw [hcs_eq, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
    exact hmod
  exact ⟨mont_cancel_mod hcong n256R_mul_RInv_mod hcs_lt, hcs_lt⟩

theorem feMulModN_spec {a b : Nat} (ha : a < n256) (hb : b < n256) :
    feMulModN a b = ordMontMul a b ∧ feMulModN a b < n256 := by
  simpa [feMulModN, ordMontMul] using feMacModN_spec ha hb (by decide : 0 < 2 ^ 256)

/-! ## 6. `online_s` 16-Mul Sparse Barrett Reduction (`< 2.664 * n256 < 3 * n256`) -/

/-- Firmware `const_muN_lo4` low 128-bit Barrett constant (`p256_1core_tables.inc:32`). -/
def muNLo4 : Nat := 0x43190552df1a6c21012ffd85eedf9bfe

/-- Exact sparse Barrett reciprocal `μ_N = ⌊2^512 / n256⌋`. -/
def muN : Nat := 2 ^ 256 + 2 ^ 224 - 2 ^ 160 - 2 ^ 128 + muNLo4

theorem muN_eq_div : muN = 2 ^ 512 / n256 := by
  have h512 : 2 ^ 512 = 2 ^ 256 * 2 ^ 256 := by decide
  rw [h512]
  unfold muN muNLo4 n256
  omega

/-- Sparse quotient approximation of `online_s` (16 muls, `p256_1core_online_s.S:286-565`). -/
def onlineSBarrettQ (T : Nat) : Nat :=
  let H := T / 2 ^ 256
  let M := (H / 2 ^ 128) * muNLo4
  (H * (2 ^ 128 + 2 ^ 96 - 2 ^ 32 - 1) + M) / 2 ^ 128

/-- Exact `online_s` 16-mul sparse Barrett reduction with two `csubN` passes (`rem` in 9 limbs). -/
def onlineSBarrett (T : Nat) : Nat :=
  let q := onlineSBarrettQ T
  let rem := (T + 2 ^ 288 - (q * n256) % 2 ^ 288) % 2 ^ 288
  csubN (csubN rem)

/-- **Exact 4-Term Error Budget (`0 ≤ T - q*n256 < 2.664*n256 < 3*n256 < 2^288`).** -/
theorem onlineSBarrett_bounds {T : Nat} (hT : T < 2 ^ 512) :
    let q := onlineSBarrettQ T
    q * n256 ≤ T ∧
    1000 * (T - q * n256) < 2664 * n256 ∧
    T - q * n256 < 3 * n256 ∧
    3 * n256 < 2 ^ 288 := by
  dsimp only [onlineSBarrettQ]
  let H := T / 2 ^ 256
  let Hhi := H / 2 ^ 128
  let Hlo := H % 2 ^ 128
  let M := Hhi * muNLo4
  let S := H * (2 ^ 128 + 2 ^ 96 - 2 ^ 32 - 1) + M
  let q := S / 2 ^ 128
  have h512 : 2 ^ 512 = 2 ^ 256 * 2 ^ 256 := by decide
  have hH_lt : H < 2 ^ 256 := by
    rw [h512] at hT
    exact (Nat.div_lt_iff_lt_mul (by decide)).mpr (by omega)
  have hH_split : H = Hhi * 2 ^ 128 + Hlo := by
    rw [Nat.mul_comm]
    exact (Nat.div_add_mod H (2 ^ 128)).symm
  have hS_scale : S * 2 ^ 128 + Hlo * muNLo4 = H * muN := by
    have hmu : muN = (2 ^ 128 + 2 ^ 96 - 2 ^ 32 - 1) * 2 ^ 128 + muNLo4 := by
      unfold muN muNLo4
      decide
    rw [hmu]
    grind
  have h512_div : muN * n256 + 2 ^ 512 % n256 = 2 ^ 512 := by
    rw [muN_eq_div, Nat.mul_comm]
    exact Nat.div_add_mod (2 ^ 512) n256
  have hT_div := Nat.div_add_mod T (2 ^ 256)
  have hq_div := Nat.div_add_mod S (2 ^ 128)
  have hlo : q * n256 ≤ T := by
    have h1 : q * 2 ^ 256 ≤ H * muN := by
      have hqle : q * 2 ^ 128 ≤ S := by
        rw [Nat.mul_comm]
        exact Nat.mul_div_le S (2 ^ 128)
      have h2 := Nat.mul_le_mul_right (2 ^ 128) hqle
      have hpow : 2 ^ 128 * 2 ^ 128 = 2 ^ 256 := by decide
      rw [Nat.mul_assoc q (2 ^ 128) (2 ^ 128), hpow] at h2
      have hle2 : S * 2 ^ 128 ≤ H * muN := by
        rw [← hS_scale]
        exact Nat.le_add_right _ _
      exact Nat.le_trans h2 hle2
    have h2 := Nat.mul_le_mul_right n256 h1
    have h3 := Nat.mul_le_mul_left H (h512_div ▸ Nat.le_add_right (muN * n256) (2 ^ 512 % n256))
    have hHle : H * 2 ^ 256 ≤ T := by
      rw [Nat.mul_comm]
      exact Nat.mul_div_le T (2 ^ 256)
    have h4 := Nat.mul_le_mul_right (2 ^ 256) hHle
    have h5 : q * n256 * 2 ^ 256 ≤ T * 2 ^ 256 := by
      calc q * n256 * 2 ^ 256 = q * 2 ^ 256 * n256 := by rw [Nat.mul_right_comm]
        _ ≤ H * muN * n256 := h2
        _ = H * (muN * n256) := by rw [Nat.mul_assoc]
        _ ≤ H * 2 ^ 512 := h3
        _ = H * 2 ^ 256 * 2 ^ 256 := by rw [h512, ← Nat.mul_assoc]
        _ ≤ T * 2 ^ 256 := h4
    exact Nat.le_of_mul_le_mul_right h5 (Nat.two_pow_pos 256)
  have hid : 2 ^ 256 * (T - q * n256) =
      2 ^ 256 * (T % 2 ^ 256) + H * (2 ^ 512 % n256) +
        (Hlo * muNLo4 + (S % 2 ^ 128) * 2 ^ 128) * n256 := by
    have hsub : 2 ^ 256 * (T - q * n256) + 2 ^ 256 * (q * n256) = 2 ^ 256 * T := by
      rw [← Nat.mul_add, Nat.sub_add_cancel hlo]
    have hpow : 2 ^ 128 * 2 ^ 128 = 2 ^ 256 := by decide
    have hq_exp : q * 2 ^ 256 + (S % 2 ^ 128) * 2 ^ 128 = S * 2 ^ 128 := by
      have h1 := congrArg (· * 2 ^ 128) hq_div
      rw [Nat.add_mul, Nat.mul_comm (2 ^ 128) q, Nat.mul_assoc q (2 ^ 128) (2 ^ 128), hpow] at h1
      exact h1
    have hq_mu : (q * 2 ^ 256 + (Hlo * muNLo4 + (S % 2 ^ 128) * 2 ^ 128)) * n256 =
        H * (muN * n256) := by
      rw [← Nat.mul_assoc H muN n256, ← hS_scale]
      refine congrArg (· * n256) ?_
      calc q * 2 ^ 256 + (Hlo * muNLo4 + S % 2 ^ 128 * 2 ^ 128)
          = q * 2 ^ 256 + (S % 2 ^ 128 * 2 ^ 128 + Hlo * muNLo4) := by
            rw [Nat.add_comm (Hlo * muNLo4)]
        _ = (q * 2 ^ 256 + S % 2 ^ 128 * 2 ^ 128) + Hlo * muNLo4 := (Nat.add_assoc _ _ _).symm
        _ = S * 2 ^ 128 + Hlo * muNLo4 := congrArg (· + Hlo * muNLo4) hq_exp
    have h256T : 2 ^ 256 * T = 2 ^ 256 * (T % 2 ^ 256) + H * 2 ^ 512 := by
      have h1 := congrArg (2 ^ 256 * ·) hT_div
      rw [Nat.mul_add, ← Nat.mul_assoc, ← h512, Nat.mul_comm (2 ^ 512) H, Nat.add_comm] at h1
      exact h1.symm
    have hH512 : H * 2 ^ 512 = H * (muN * n256) + H * (2 ^ 512 % n256) := by
      conv =>
        lhs
        rw [← h512_div]
      rw [Nat.mul_add]
    have h256qn : 2 ^ 256 * (q * n256) = q * 2 ^ 256 * n256 := by
      rw [← Nat.mul_assoc, Nat.mul_comm (2 ^ 256) q]
    refine Nat.add_right_cancel (m := 2 ^ 256 * (q * n256)) ?_
    rw [hsub, h256T, hH512, ← hq_mu, Nat.add_mul, ← h256qn]
    generalize 2 ^ 256 * (T % 2 ^ 256) = a1
    generalize 2 ^ 256 * (q * n256) = a2
    generalize (Hlo * muNLo4 + S % 2 ^ 128 * 2 ^ 128) * n256 = a3
    generalize H * (2 ^ 512 % n256) = a4
    omega
  have hrem_n : 2 ^ 512 % n256 =
      0x66e12d94f3d956202845b2392b6bec594699799c49bd6fa683244c95be79eea2 := by
    rw [h512]
    exact n256R2_mod_eq
  have ht1 : 2 ^ 256 * (T % 2 ^ 256) ≤ 2 ^ 256 * (2 ^ 256 - 1) :=
    Nat.mul_le_mul_left _ (Nat.le_sub_one_of_lt (Nat.mod_lt T (by decide)))
  have ht2 : H * (2 ^ 512 % n256) ≤ (2 ^ 256 - 1) * (2 ^ 512 % n256) :=
    Nat.mul_le_mul_right _ (Nat.le_sub_one_of_lt hH_lt)
  have ht3 : Hlo * muNLo4 ≤ (2 ^ 128 - 1) * muNLo4 :=
    Nat.mul_le_mul_right _ (Nat.le_sub_one_of_lt (Nat.mod_lt H (by decide)))
  have ht4 : (S % 2 ^ 128) * 2 ^ 128 ≤ (2 ^ 128 - 1) * 2 ^ 128 :=
    Nat.mul_le_mul_right _ (Nat.le_sub_one_of_lt (Nat.mod_lt S (by decide)))
  have ht34 : (Hlo * muNLo4 + (S % 2 ^ 128) * 2 ^ 128) * n256 ≤
      ((2 ^ 128 - 1) * muNLo4 + (2 ^ 128 - 1) * 2 ^ 128) * n256 :=
    Nat.mul_le_mul_right n256 (Nat.add_le_add ht3 ht4)
  have hbudget : 1000 * (2 ^ 256 * (2 ^ 256 - 1) +
      (2 ^ 256 - 1) * 0x66e12d94f3d956202845b2392b6bec594699799c49bd6fa683244c95be79eea2 +
      ((2 ^ 128 - 1) * muNLo4 + (2 ^ 128 - 1) * 2 ^ 128) * n256) <
      2 ^ 256 * (2664 * n256) := by decide
  have h1000 : 1000 * (T - q * n256) < 2664 * n256 := by
    refine Nat.lt_of_mul_lt_mul_left (a := 2 ^ 256) ?_
    rw [← Nat.mul_assoc, Nat.mul_comm (2 ^ 256) 1000, Nat.mul_assoc, hid]
    rw [hrem_n] at ht2
    have hsum := Nat.add_le_add (Nat.add_le_add ht1 ht2) ht34
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 1000 hsum) hbudget
  have hlt3 : T - q * n256 < 3 * n256 :=
    Nat.lt_of_mul_lt_mul_left (a := 1000) (by
      rw [← Nat.mul_assoc]
      exact Nat.lt_trans h1000 (Nat.mul_lt_mul_of_pos_right (by decide : 2664 < 1000 * 3) n256_pos))
  exact ⟨hlo, h1000, hlt3, by decide⟩

/-- **Headline Theorem (`online_s` 16-Mul Sparse Barrett Exact Canonicalization):**
For any `T < 2^512`, `onlineSBarrett T = T % n256`. -/
theorem onlineSBarrett_correct {T : Nat} (hT : T < 2 ^ 512) :
    onlineSBarrett T = T % n256 ∧ onlineSBarrett T < n256 := by
  have ⟨hlo, _, hhi, h3n⟩ := onlineSBarrett_bounds hT
  unfold onlineSBarrett
  dsimp only
  generalize onlineSBarrettQ T = q at hlo hhi ⊢
  have hrem_eq : (T + 2 ^ 288 - (q * n256) % 2 ^ 288) % 2 ^ 288 = T - q * n256 := by
    have hlt288 : T - q * n256 < 2 ^ 288 := Nat.lt_trans hhi h3n
    have hd : T = (T - q * n256) + q * n256 := (Nat.sub_add_cancel hlo).symm
    have hqdiv := Nat.div_add_mod (q * n256) (2 ^ 288)
    have hrew : T + 2 ^ 288 - (q * n256) % 2 ^ 288 =
        (T - q * n256) + 2 ^ 288 * (q * n256 / 2 ^ 288 + 1) := by omega
    rw [hrew, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt288]
  have hmod : (T - q * n256) % n256 = T % n256 := by
    conv =>
      rhs
      rw [← Nat.sub_add_cancel hlo]
    rw [Nat.add_mul_mod_self_right]
  rw [hrem_eq]
  have h1 : csubN (T - q * n256) < 2 * n256 ∧ csubN (T - q * n256) % n256 = T % n256 := by
    unfold csubN
    by_cases hge : n256 ≤ T - q * n256
    · simp only [hge, ↓reduceIte]
      exact ⟨by omega, by rw [← hmod, Nat.mod_eq_sub_mod hge]⟩
    · simp only [hge, ↓reduceIte]
      exact ⟨by omega, hmod⟩
  have ⟨h2eq, h2lt⟩ := csubN_spec h1.1
  exact ⟨h2eq.trans h1.2, h2lt⟩

/-- ECDSA `online_s` input bound: `z + r * d < 2^512` for `z < 2^256` and `r, d < n256`. -/
theorem onlineSBarrett_ecdsa_zrd {z r d : Nat} (hz : z < 2 ^ 256) (hr : r < n256) (hd : d < n256) :
    onlineSBarrett (z + r * d) = (z + r * d) % n256 ∧ onlineSBarrett (z + r * d) < n256 := by
  apply onlineSBarrett_correct
  have hmul : r * d ≤ (n256 - 1) * (n256 - 1) := Nat.mul_le_mul (by omega) (by omega)
  have hmax : 2 ^ 256 + (n256 - 1) * (n256 - 1) ≤ 2 ^ 512 := by decide
  omega

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256
