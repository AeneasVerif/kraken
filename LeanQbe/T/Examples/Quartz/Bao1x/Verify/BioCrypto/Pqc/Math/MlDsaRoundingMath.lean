/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.Math.MlDsaFieldNttMath

/-!
# FIPS 204 ML-DSA Rounding, Hints, `d_hat` Folding, & Oblivious DZ Math (`MlDsaRoundingMath`)

Pure mathematical foundation (`<= std3`, `0` sorry, `0` Kraken TCB types) for Bao1x ML-DSA
rounding, hint verification, and Track-1/Track-2 signing soundness:
1. FIPS 204 Algorithms 35–38 (`Power2Round`, `Decompose`, `HighBits`, `LowBits`) exact
   decomposition, range bounds, and `r1 = 0` wrap asymmetry.
2. Pure algebraic (`omega`) equivalence of branchless firmware `decomposeFast44` (`γ₂ = 95232`)
   and `decomposeFast6587` (`γ₂ = 261888`) over all `8,380,417` residues.
3. FIPS 204 Algorithms 39–40 (`MakeHint`, `UseHint`), exact `UseHint(MakeHint(z, r), r) =
   HighBits(r + z)` recovery theorem, and sparse-hint verification (`applySparseHints`).
4. `d_hat = NTT(t₀ - s₂)` algebraic folding identity, exact integer `r₀`-norm equivalence,
   and exact BIO fast-`MakeHint` formula (`a0 > γ₂ ∨ a0 + γ₂ - w1_nz < 0`).
5. Oblivious fixed-`M` danger-zone buffer soundness (`D_r0`, `D_z`), ML-DSA-44 `|c·t₀| ≥ γ₂`
   suspect-check soundness, ML-DSA-65/87 unconditional `|c·t₀| < γ₂`, and exact danger-zone
   cardinality formulas.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.Math

open LeanQbe.T.Examples.BoringSsl.Ref.MlKem768

@[expose] public section

/-! ## 1. FIPS 204 `Power2Round`, `Decompose`, `HighBits`, & `LowBits` -/

/-- FIPS 204 Algorithm 35 (`Power2Round`): splits `r mod q` into `(r1, r0)` with
`r % q = r1 * 2^13 + r0` and `-2^12 < r0 ≤ 2^12`. -/
def power2Round (r : Int) : Int × Int :=
  let rc := r % mldsaQ
  let r0 := modPm rc (2 ^ mldsaD)
  ((rc - r0) / 2 ^ mldsaD, r0)

theorem power2Round_spec (r : Int) :
    let (r1, r0) := power2Round r
    r1 * 2 ^ mldsaD + r0 = r % mldsaQ ∧
    -4095 ≤ r0 ∧ r0 ≤ 4096 ∧
    0 ≤ r1 ∧ r1 ≤ 1023 ∧ r0.natAbs ≤ 4096 := by
  unfold power2Round mldsaD mldsaQ
  dsimp only
  rw [show ((8380417 : Nat) : Int) = 8380417 from rfl, show (2 ^ 13 : Int) = 8192 from rfl]
  have hrc1 : 0 ≤ r % 8380417 := Int.emod_nonneg r (by decide)
  have hrc2 : r % 8380417 < 8380417 := Int.emod_lt_of_pos r (by decide)
  have hmod := modPm_emod (r % 8380417) 8192 (by decide)
  have hbnd := modPm_bounds (r % 8380417) 8192 (by decide)
  have hdiv : (r % 8380417 - modPm (r % 8380417) 8192) % 8192 = 0 := by
    rw [Int.sub_emod, hmod, Int.sub_self, Int.zero_emod]
  have hdm := Int.mul_ediv_add_emod (r % 8380417 - modPm (r % 8380417) 8192) 8192
  rw [hdiv, Int.add_zero] at hdm
  omega

/-- FIPS 204 Algorithm 36 (`Decompose`): decomposes `r mod q` into `(r1, r0)` modulo `2 * γ₂`
with corner-case wrap `(r1, r0) = (0, r0 - 1)` when `rc - r0 = q - 1`. -/
def decompose (r : Int) (gamma2 : Nat) : Int × Int :=
  let rc := r % mldsaQ
  let twoG2 : Int := (2 * gamma2 : Nat)
  let r0 := modPm rc twoG2
  if rc - r0 == (mldsaQ - 1 : Int) then (0, r0 - 1)
  else ((rc - r0) / twoG2, r0)

/-- FIPS 204 Algorithm 37 (`HighBits`). -/
def highBits (r : Int) (gamma2 : Nat) : Int := (decompose r gamma2).1

/-- FIPS 204 Algorithm 38 (`LowBits`). -/
def lowBits (r : Int) (gamma2 : Nat) : Int := (decompose r gamma2).2

/-- Exact characterization of `decompose` for any valid `γ₂` (`0 < γ₂` and `2*γ₂ ∣ (q - 1)`):
1. `(r1 * (2 * γ₂) + r0) % q = r % q`
2. `-γ₂ ≤ r0 ≤ γ₂`, with strict `-γ₂ < r0` whenever `r1 ≠ 0`
3. `0 ≤ r1 < (q - 1) / (2 * γ₂)`. -/
theorem decompose_spec (r : Int) (gamma2 m : Nat) (hg : 0 < gamma2)
    (hm : 2 * gamma2 * m = mldsaQ - 1) :
    let (r1, r0) := decompose r gamma2
    (r1 * (2 * gamma2 : Nat) + r0) % mldsaQ = r % mldsaQ ∧
    -(gamma2 : Int) ≤ r0 ∧ r0 ≤ (gamma2 : Int) ∧
    (r1 ≠ 0 → -(gamma2 : Int) < r0) ∧
    0 ≤ r1 ∧ r1 < (m : Int) := by
  unfold decompose
  dsimp only
  have hm_pos : 0 < m := by
    cases m with
    | zero =>
      dsimp only [mldsaQ] at hm
      omega
    | succ _ => omega
  have hrc1 : 0 ≤ r % (mldsaQ : Int) := Int.emod_nonneg r (by decide)
  have hrc2 : r % (mldsaQ : Int) < (mldsaQ : Int) := Int.emod_lt_of_pos r (by decide)
  have h2g_pos : (0 : Int) < ((2 * gamma2 : Nat) : Int) := by omega
  have hmod := modPm_emod (r % (mldsaQ : Int)) ((2 * gamma2 : Nat) : Int) h2g_pos
  have hbnd := modPm_bounds (r % (mldsaQ : Int)) ((2 * gamma2 : Nat) : Int) h2g_pos
  have hdiv : (r % (mldsaQ : Int) - modPm (r % (mldsaQ : Int)) ((2 * gamma2 : Nat) : Int)) %
      ((2 * gamma2 : Nat) : Int) = 0 := by
    rw [Int.sub_emod, hmod, Int.sub_self, Int.zero_emod]
  have hdm := Int.mul_ediv_add_emod
    (r % (mldsaQ : Int) - modPm (r % (mldsaQ : Int)) ((2 * gamma2 : Nat) : Int))
    ((2 * gamma2 : Nat) : Int)
  rw [hdiv, Int.add_zero] at hdm
  split
  · rename_i hwrap
    simp only [beq_iff_eq] at hwrap
    have hrc_eq : r % (mldsaQ : Int) = (mldsaQ : Int) - 1 +
        modPm (r % (mldsaQ : Int)) ((2 * gamma2 : Nat) : Int) := by omega
    have hr0_le0 : modPm (r % (mldsaQ : Int)) ((2 * gamma2 : Nat) : Int) ≤ 0 := by omega
    have hr0_gt : -(gamma2 : Int) < modPm (r % (mldsaQ : Int)) ((2 * gamma2 : Nat) : Int) := by
      omega
    refine ⟨?_, by omega, by omega, fun h => absurd rfl h, by omega, by omega⟩
    rw [Int.zero_mul, Int.zero_add]
    have hre : modPm (r % (mldsaQ : Int)) ((2 * gamma2 : Nat) : Int) - 1 =
        r % (mldsaQ : Int) + (mldsaQ : Int) * (-1) := by omega
    rw [hre, Int.add_mul_emod_self_left, Int.emod_emod]
  · rename_i hnowrap
    simp only [beq_iff_eq] at hnowrap
    have hq_eq : (r % (mldsaQ : Int) - modPm (r % (mldsaQ : Int)) ((2 * gamma2 : Nat) : Int)) /
        ((2 * gamma2 : Nat) : Int) * ((2 * gamma2 : Nat) : Int) +
        modPm (r % (mldsaQ : Int)) ((2 * gamma2 : Nat) : Int) = r % (mldsaQ : Int) := by
      rw [Int.mul_comm]
      omega
    have hq_nonneg : 0 ≤ (r % (mldsaQ : Int) -
        modPm (r % (mldsaQ : Int)) ((2 * gamma2 : Nat) : Int)) / ((2 * gamma2 : Nat) : Int) := by
      have hsub_ge : -((2 * gamma2 : Nat) : Int) <
          r % (mldsaQ : Int) - modPm (r % (mldsaQ : Int)) ((2 * gamma2 : Nat) : Int) := by omega
      by_cases hneg : (r % (mldsaQ : Int) -
          modPm (r % (mldsaQ : Int)) ((2 * gamma2 : Nat) : Int)) / ((2 * gamma2 : Nat) : Int) ≤ -1
      · have h2 := Int.mul_le_mul_of_nonneg_left hneg (Int.le_of_lt h2g_pos)
        omega
      · omega
    have hq_lt : (r % (mldsaQ : Int) -
        modPm (r % (mldsaQ : Int)) ((2 * gamma2 : Nat) : Int)) / ((2 * gamma2 : Nat) : Int) <
        (m : Int) := by
      have hm_i : ((2 * gamma2 : Nat) : Int) * (m : Int) = (mldsaQ : Int) - 1 := by
        have h1 : ((2 * gamma2 * m : Nat) : Int) = ((mldsaQ - 1 : Nat) : Int) :=
          congrArg Int.ofNat hm
        rw [Int.natCast_mul] at h1
        have hq1 : 1 ≤ mldsaQ := by decide
        rw [Int.ofNat_sub hq1] at h1
        exact h1
      have hsub_lt : r % (mldsaQ : Int) -
          modPm (r % (mldsaQ : Int)) ((2 * gamma2 : Nat) : Int) < (mldsaQ : Int) - 1 := by
        have hle_max : r % (mldsaQ : Int) -
            modPm (r % (mldsaQ : Int)) ((2 * gamma2 : Nat) : Int) <
            (mldsaQ : Int) + (gamma2 : Int) := by omega
        by_cases hge : (mldsaQ : Int) - 1 ≤ r % (mldsaQ : Int) -
            modPm (r % (mldsaQ : Int)) ((2 * gamma2 : Nat) : Int)
        · have hgt : (mldsaQ : Int) - 1 < r % (mldsaQ : Int) -
              modPm (r % (mldsaQ : Int)) ((2 * gamma2 : Nat) : Int) := by omega
          have hq_gt : (m : Int) < (r % (mldsaQ : Int) -
              modPm (r % (mldsaQ : Int)) ((2 * gamma2 : Nat) : Int)) /
              ((2 * gamma2 : Nat) : Int) := by
            by_cases hle : (r % (mldsaQ : Int) -
                modPm (r % (mldsaQ : Int)) ((2 * gamma2 : Nat) : Int)) /
                ((2 * gamma2 : Nat) : Int) ≤ (m : Int)
            · have h2 := Int.mul_le_mul_of_nonneg_left hle (Int.le_of_lt h2g_pos)
              omega
            · omega
          have hm1 := Int.mul_le_mul_of_nonneg_left
            (show (m : Int) + 1 ≤ (r % (mldsaQ : Int) -
              modPm (r % (mldsaQ : Int)) ((2 * gamma2 : Nat) : Int)) /
              ((2 * gamma2 : Nat) : Int) by omega)
            (Int.le_of_lt h2g_pos)
          rw [Int.mul_add, Int.mul_one, hm_i] at hm1
          omega
        · omega
      by_cases hge : (m : Int) ≤ (r % (mldsaQ : Int) -
          modPm (r % (mldsaQ : Int)) ((2 * gamma2 : Nat) : Int)) / ((2 * gamma2 : Nat) : Int)
      · have h2 := Int.mul_le_mul_of_nonneg_left hge (Int.le_of_lt h2g_pos)
        omega
      · omega
    refine ⟨by rw [hq_eq, Int.emod_emod], by omega, by omega, fun _ => by omega, hq_nonneg, hq_lt⟩

/-- Uniqueness of `Decompose`: if `(r1, r0)` satisfies the exact FIPS 204 representation and
bounds (including `r1 ≠ 0 → -γ₂ < r0`), then `decompose r gamma2 = (r1, r0)`. -/
theorem decompose_unique (r : Int) (gamma2 m : Nat) (r1 r0 : Int)
    (hg : 0 < gamma2) (hm : 2 * gamma2 * m = mldsaQ - 1)
    (hcongr : (r1 * (2 * gamma2 : Nat) + r0) % mldsaQ = r % mldsaQ)
    (hr0_lo : -(gamma2 : Int) ≤ r0) (hr0_hi : r0 ≤ (gamma2 : Int))
    (hr0_strict : r1 ≠ 0 → -(gamma2 : Int) < r0)
    (hr1_lo : 0 ≤ r1) (hr1_hi : r1 < (m : Int)) :
    decompose r gamma2 = (r1, r0) := by
  have hs := decompose_spec r gamma2 m hg hm
  rcases hdec : decompose r gamma2 with ⟨d1, d0⟩
  rw [hdec] at hs
  dsimp only at hs
  have hm_i : ((2 * gamma2 : Nat) : Int) * (m : Int) = (mldsaQ : Int) - 1 := by
    have h1 : ((2 * gamma2 * m : Nat) : Int) = ((mldsaQ - 1 : Nat) : Int) := congrArg Int.ofNat hm
    rw [Int.natCast_mul, Int.ofNat_sub (by decide : 1 ≤ mldsaQ)] at h1
    exact h1
  have h2g : (0 : Int) < ((2 * gamma2 : Nat) : Int) := by omega
  have hval_bounds : ∀ (u1 u0 : Int), -(gamma2 : Int) ≤ u0 → u0 ≤ (gamma2 : Int) →
      (u1 ≠ 0 → -(gamma2 : Int) < u0) → 0 ≤ u1 → u1 < (m : Int) →
      -((gamma2 : Int)) ≤ u1 * ((2 * gamma2 : Nat) : Int) + u0 ∧
      u1 * ((2 * gamma2 : Nat) : Int) + u0 < (mldsaQ : Int) - (gamma2 : Int) := by
    intro u1 u0 hlo hhi hstr hu1_lo hu1_hi
    have hmul_lo : 0 ≤ u1 * ((2 * gamma2 : Nat) : Int) := Int.mul_nonneg hu1_lo (Int.le_of_lt h2g)
    have hmul_hi : u1 * ((2 * gamma2 : Nat) : Int) ≤
        ((m : Int) - 1) * ((2 * gamma2 : Nat) : Int) :=
      Int.mul_le_mul_of_nonneg_right (by omega) (Int.le_of_lt h2g)
    rw [Int.sub_mul, Int.one_mul, Int.mul_comm (m : Int), hm_i] at hmul_hi
    omega
  have hb1 := hval_bounds d1 d0 hs.2.1 hs.2.2.1 hs.2.2.2.1 hs.2.2.2.2.1 hs.2.2.2.2.2
  have hb2 := hval_bounds r1 r0 hr0_lo hr0_hi hr0_strict hr1_lo hr1_hi
  have heq_sum : d1 * ((2 * gamma2 : Nat) : Int) + d0 = r1 * ((2 * gamma2 : Nat) : Int) + r0 := by
    have hdiff_mod : ((d1 * ((2 * gamma2 : Nat) : Int) + d0) -
        (r1 * ((2 * gamma2 : Nat) : Int) + r0)) % (mldsaQ : Int) = 0 := by
      rw [Int.sub_emod, hs.1, hcongr, Int.sub_self, Int.zero_emod]
    have hdm := Int.mul_ediv_add_emod ((d1 * ((2 * gamma2 : Nat) : Int) + d0) -
      (r1 * ((2 * gamma2 : Nat) : Int) + r0)) (mldsaQ : Int)
    rw [hdiff_mod, Int.add_zero] at hdm
    have hlt : -(mldsaQ : Int) < (d1 * ((2 * gamma2 : Nat) : Int) + d0) -
        (r1 * ((2 * gamma2 : Nat) : Int) + r0) ∧
        (d1 * ((2 * gamma2 : Nat) : Int) + d0) -
        (r1 * ((2 * gamma2 : Nat) : Int) + r0) < (mldsaQ : Int) := by omega
    have hq0 : ((d1 * ((2 * gamma2 : Nat) : Int) + d0) -
        (r1 * ((2 * gamma2 : Nat) : Int) + r0)) / (mldsaQ : Int) = 0 := by
      by_cases hpos : ((d1 * ((2 * gamma2 : Nat) : Int) + d0) -
          (r1 * ((2 * gamma2 : Nat) : Int) + r0)) / (mldsaQ : Int) ≥ 1
      · have := Int.mul_le_mul_of_nonneg_left hpos (by decide : (0 : Int) ≤ (mldsaQ : Int))
        omega
      · by_cases hneg : ((d1 * ((2 * gamma2 : Nat) : Int) + d0) -
            (r1 * ((2 * gamma2 : Nat) : Int) + r0)) / (mldsaQ : Int) ≤ -1
        · have := Int.mul_le_mul_of_nonneg_left hneg (by decide : (0 : Int) ≤ (mldsaQ : Int))
          omega
        · omega
    rw [hq0, Int.mul_zero] at hdm
    omega
  have hd1_eq : d1 = r1 := by
    by_cases hgt : d1 > r1
    · have h1 : (d1 - r1) * ((2 * gamma2 : Nat) : Int) ≥ 1 * ((2 * gamma2 : Nat) : Int) :=
        Int.mul_le_mul_of_nonneg_right (by omega) (Int.le_of_lt h2g)
      have h2 : (d1 - r1) * ((2 * gamma2 : Nat) : Int) = r0 - d0 := by
        rw [Int.sub_mul]
        omega
      have hd0_str : -(gamma2 : Int) < d0 := hs.2.2.2.1 (by omega)
      omega
    · by_cases hlt : d1 < r1
      · have h1 : (r1 - d1) * ((2 * gamma2 : Nat) : Int) ≥ 1 * ((2 * gamma2 : Nat) : Int) :=
          Int.mul_le_mul_of_nonneg_right (by omega) (Int.le_of_lt h2g)
        have h2 : (r1 - d1) * ((2 * gamma2 : Nat) : Int) = d0 - r0 := by
          rw [Int.sub_mul]
          omega
        have hr0_str : -(gamma2 : Int) < r0 := hr0_strict (by omega)
        omega
      · omega
  subst hd1_eq
  have hd0_eq : d0 = r0 := by omega
  subst hd0_eq
  rfl

/-! ## 2. Exact Branchless Firmware `decomposeFast` Equivalence (`γ₂ = 95232` & `261888`) -/

/-- Branchless firmware `Decompose` for ML-DSA-44 (`γ₂ = 95232`, `m = 44`). -/
def decomposeFast44 (a : Int) : Int × Int :=
  let t := (a + 127) / 128
  let a1Raw := (t * 11275 + 2 ^ 23) / 2 ^ 24
  let a1 := if a1Raw > 43 then 0 else a1Raw
  let a0Raw := a - a1 * 190464
  let a0 := if a0Raw > 4190208 then a0Raw - mldsaQ else a0Raw
  (a1, a0)

/-- Branchless firmware `Decompose` for ML-DSA-65/87 (`γ₂ = 261888`, `m = 16`). -/
def decomposeFast6587 (a : Int) : Int × Int :=
  let t := (a + 127) / 128
  let a1 := ((t * 1025 + 2 ^ 21) / 2 ^ 22) % 16
  let a0Raw := a - a1 * 523776
  let a0 := if a0Raw > 4190208 then a0Raw - mldsaQ else a0Raw
  (a1, a0)

/-- Pure algebraic proof that `decomposeFast44` matches FIPS 204 `decompose` for ALL
`8,380,417` canonical residues `0 ≤ a < 8380417`! -/
theorem decomposeFast44_eq (a : Int) (ha1 : 0 ≤ a) (ha2 : a < mldsaQ) :
    decomposeFast44 a = decompose a mldsa44.gamma2 := by
  symm
  unfold decomposeFast44
  dsimp only [mldsa44, mldsaQ] at ha2 ⊢
  let t := (a + 127) / 128
  let a1Raw := (t * 11275 + 2 ^ 23) / 2 ^ 24
  have ht_rng : 0 ≤ t ∧ t ≤ 65472 := by
    dsimp only [t]
    omega
  have ha1_eq : a1Raw = (t + 743) / 1488 := by
    dsimp only [a1Raw]
    omega
  have ha1_rng : 0 ≤ a1Raw ∧ a1Raw ≤ 44 := by omega
  apply decompose_unique a 95232 44 _ _ (by decide) (by decide)
  · dsimp only [mldsaQ]
    rw [show ((8380417 : Nat) : Int) = 8380417 from rfl]
    split <;> split
    · rw [Int.zero_mul, Int.zero_add, Int.zero_mul, Int.sub_zero, Int.sub_eq_add_neg,
        show -(8380417 : Int) = 8380417 * (-1) by decide, Int.add_mul_emod_self_left]
    · rw [Int.zero_mul, Int.zero_add, Int.zero_mul, Int.sub_zero]
    · have hre : a1Raw * 190464 + (a - a1Raw * 190464 - 8380417) = a + 8380417 * (-1) := by omega
      change (a1Raw * 190464 + (a - a1Raw * 190464 - 8380417)) % 8380417 = a % 8380417
      rw [hre, Int.add_mul_emod_self_left]
    · have hre : a1Raw * 190464 + (a - a1Raw * 190464) = a := by omega
      change (a1Raw * 190464 + (a - a1Raw * 190464)) % 8380417 = a % 8380417
      rw [hre]
  · split <;> split <;> dsimp only [t] at ha1_eq <;> omega
  · split <;> split <;> dsimp only [t] at ha1_eq <;> omega
  · split <;> split <;> dsimp only [t] at ha1_eq <;> omega
  · split <;> omega
  · split <;> omega

/-- Pure algebraic proof that `decomposeFast6587` matches FIPS 204 `decompose` for ALL
`8,380,417` canonical residues `0 ≤ a < 8380417`! -/
theorem decomposeFast6587_eq (a : Int) (ha1 : 0 ≤ a) (ha2 : a < mldsaQ) :
    decomposeFast6587 a = decompose a mldsa65.gamma2 := by
  symm
  unfold decomposeFast6587
  dsimp only [mldsa65, mldsaQ] at ha2 ⊢
  let t := (a + 127) / 128
  let a1Raw := (t * 1025 + 2 ^ 21) / 2 ^ 22
  have ht_rng : 0 ≤ t ∧ t ≤ 65472 := by
    dsimp only [t]
    omega
  have ha1_eq : a1Raw = (t + 2045) / 4092 := by
    dsimp only [a1Raw]
    omega
  have ha1_rng : 0 ≤ a1Raw ∧ a1Raw ≤ 16 := by omega
  change decompose a 261888 =
    (a1Raw % 16, if a - a1Raw % 16 * 523776 > 4190208 then a - a1Raw % 16 * 523776 - 8380417
      else a - a1Raw % 16 * 523776)
  rw [ha1_eq]
  apply decompose_unique a 261888 16 _ _ (by decide) (by decide)
  · dsimp only [mldsaQ]
    split
    · have hre : ((t + 2045) / 4092 % 16) * 523776 +
          (a - ((t + 2045) / 4092 % 16) * 523776 - 8380417) = a + 8380417 * (-1) := by omega
      change (((t + 2045) / 4092 % 16) * 523776 +
          (a - ((t + 2045) / 4092 % 16) * 523776 - 8380417)) % 8380417 = a % 8380417
      rw [hre, Int.add_mul_emod_self_left]
    · have hre : ((t + 2045) / 4092 % 16) * 523776 +
          (a - ((t + 2045) / 4092 % 16) * 523776) = a := by omega
      change (((t + 2045) / 4092 % 16) * 523776 +
          (a - ((t + 2045) / 4092 % 16) * 523776)) % 8380417 = a % 8380417
      rw [hre]
  · by_cases h16 : (t + 2045) / 4092 = 16
    · simp only [h16, Int.emod_self, Int.zero_mul, Int.sub_zero]
      split <;> dsimp only [t] at * <;> omega
    · have hm16 : (t + 2045) / 4092 % 16 = (t + 2045) / 4092 :=
        Int.emod_eq_of_lt (by omega) (by omega)
      rw [hm16]
      split <;> dsimp only [t] at * <;> omega
  · by_cases h16 : (t + 2045) / 4092 = 16
    · simp only [h16, Int.emod_self, Int.zero_mul, Int.sub_zero]
      split <;> dsimp only [t] at * <;> omega
    · have hm16 : (t + 2045) / 4092 % 16 = (t + 2045) / 4092 :=
        Int.emod_eq_of_lt (by omega) (by omega)
      rw [hm16]
      split <;> dsimp only [t] at * <;> omega
  · by_cases h16 : (t + 2045) / 4092 = 16
    · simp only [h16, Int.emod_self, Int.zero_mul, Int.sub_zero]
      intro hne
      exact absurd rfl hne
    · have hm16 : (t + 2045) / 4092 % 16 = (t + 2045) / 4092 :=
        Int.emod_eq_of_lt (by omega) (by omega)
      rw [hm16]
      split <;> dsimp only [t] at * <;> omega
  · omega
  · omega

/-! ## 3. FIPS 204 `MakeHint`, `UseHint`, & Sparse-Hint Verification -/

/-- FIPS 204 Algorithm 39 (`MakeHint`): returns `true` iff `HighBits(r) ≠ HighBits(r + z)`. -/
def makeHint (z r : Int) (gamma2 : Nat) : Bool :=
  highBits r gamma2 != highBits (r + z) gamma2

/-- FIPS 204 Algorithm 40 (`UseHint`): recovers `HighBits(r + z)` from `(h, r)`. -/
def useHint (h : Bool) (r : Int) (gamma2 : Nat) : Int :=
  let m : Int := ((mldsaQ - 1) / (2 * gamma2) : Nat)
  let (r1, r0) := decompose r gamma2
  if h then
    if r0 > 0 then (r1 + 1) % m else (r1 - 1) % m
  else r1

/-- Master 3-case perturbation lemma for `Decompose`: given `(r1, r0) = decompose r γ₂` and
any `δ` with `-(2 * γ₂) < r0 + δ` and `r0 + δ ≤ 2 * γ₂`, determines `decompose (r + δ) γ₂`
in all three bucket cases (overflow `+1`, underflow `-1`, or same bucket). -/
private theorem decompose_add_delta (r δ : Int) (gamma2 m : Nat) (hg : 0 < gamma2)
    (hm : 2 * gamma2 * m = mldsaQ - 1) (hm2 : 2 ≤ m)
    (hlo_δ : -((2 * gamma2 : Nat) : Int) < (decompose r gamma2).2 + δ)
    (hhi_δ : (decompose r gamma2).2 + δ ≤ ((2 * gamma2 : Nat) : Int)) :
    let (r1, r0) := decompose r gamma2
    let s := r0 + δ
    decompose (r + δ) gamma2 =
      if s > (gamma2 : Int) then
        ((r1 + 1) % (m : Int), s - ((2 * gamma2 : Nat) : Int) -
          if r1 + 1 = (m : Int) then 1 else 0)
      else if s < -(gamma2 : Int) ∨ (s = -(gamma2 : Int) ∧ r1 ≠ 0) then
        ((r1 - 1) % (m : Int), s + ((2 * gamma2 : Nat) : Int) +
          if r1 = 0 then 1 else 0)
      else (r1, s) := by
  have hm_i : ((2 * gamma2 : Nat) : Int) * (m : Int) = (mldsaQ : Int) - 1 := by
    have h1 : ((2 * gamma2 * m : Nat) : Int) = ((mldsaQ - 1 : Nat) : Int) := congrArg Int.ofNat hm
    rw [Int.natCast_mul, Int.ofNat_sub (by decide : 1 ≤ mldsaQ)] at h1
    exact h1
  have hs := decompose_spec r gamma2 m hg hm
  rcases hdec : decompose r gamma2 with ⟨r1, r0⟩
  rw [hdec] at hs hlo_δ hhi_δ
  dsimp only at hs hlo_δ hhi_δ ⊢
  have hrz_mod : (r1 * ((2 * gamma2 : Nat) : Int) + (r0 + δ)) % (mldsaQ : Int) =
      (r + δ) % (mldsaQ : Int) := by
    rw [← Int.add_assoc, Int.add_emod, hs.1, ← Int.add_emod]
  by_cases hhi : r0 + δ > (gamma2 : Int)
  · simp only [hhi, ↓reduceIte]
    apply decompose_unique (r + δ) gamma2 m _ _ hg hm
    · by_cases htop : r1 + 1 = (m : Int)
      · simp only [htop, Int.emod_self, ↓reduceIte, Int.zero_mul, Int.zero_add]
        have h1 : r1 * ((2 * gamma2 : Nat) : Int) =
            ((m : Int) - 1) * ((2 * gamma2 : Nat) : Int) := by
          rw [show r1 = (m : Int) - 1 by omega]
        rw [Int.sub_mul, Int.one_mul, Int.mul_comm (m : Int), hm_i] at h1
        rw [show r0 + δ - ((2 * gamma2 : Nat) : Int) - 1 =
          (r1 * ((2 * gamma2 : Nat) : Int) + (r0 + δ)) + (mldsaQ : Int) * (-1) by omega,
          Int.add_mul_emod_self_left, hrz_mod]
      · simp only [htop, ↓reduceIte,
          Int.emod_eq_of_lt (by omega : 0 ≤ r1 + 1) (by omega : r1 + 1 < (m : Int))]
        have hre : (r1 + 1) * ((2 * gamma2 : Nat) : Int) +
            (r0 + δ - ((2 * gamma2 : Nat) : Int) - 0) =
            r1 * ((2 * gamma2 : Nat) : Int) + (r0 + δ) := by
          rw [Int.add_mul, Int.one_mul]
          omega
        rw [hre, hrz_mod]
    · split <;> omega
    · split <;> omega
    · intro hne
      split
      · rename_i htop
        rw [htop, Int.emod_self] at hne
        exact absurd rfl hne
      · omega
    · exact Int.emod_nonneg _ (by omega)
    · exact Int.emod_lt_of_pos _ (by omega)
  · simp only [hhi, ↓reduceIte]
    by_cases hlo : r0 + δ < -(gamma2 : Int) ∨ (r0 + δ = -(gamma2 : Int) ∧ r1 ≠ 0)
    · simp only [hlo, ↓reduceIte]
      apply decompose_unique (r + δ) gamma2 m _ _ hg hm
      · by_cases hbot : r1 = 0
        · simp only [hbot, Int.zero_sub, ↓reduceIte]
          have hmod1 : (-1 : Int) % (m : Int) = (m : Int) - 1 := by
            conv =>
              lhs
              rw [show (-1 : Int) = ((m : Int) - 1) + (m : Int) * (-1) by omega]
            rw [Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]
          rw [hmod1]
          have hre : ((m : Int) - 1) * ((2 * gamma2 : Nat) : Int) +
              (r0 + δ + ((2 * gamma2 : Nat) : Int) + 1) =
              (0 * ((2 * gamma2 : Nat) : Int) + (r0 + δ)) + (mldsaQ : Int) * 1 := by
            rw [Int.sub_mul, Int.one_mul, Int.mul_comm (m : Int), hm_i]
            omega
          rw [hre, Int.add_mul_emod_self_left, ← hbot, hrz_mod]
        · simp only [hbot, ↓reduceIte,
            Int.emod_eq_of_lt (by omega : 0 ≤ r1 - 1) (by omega : r1 - 1 < (m : Int))]
          have hre : (r1 - 1) * ((2 * gamma2 : Nat) : Int) +
              (r0 + δ + ((2 * gamma2 : Nat) : Int) + 0) =
              r1 * ((2 * gamma2 : Nat) : Int) + (r0 + δ) := by
            rw [Int.sub_mul, Int.one_mul]
            omega
          rw [hre, hrz_mod]
      · split <;> omega
      · split <;> omega
      · intro _
        split <;> omega
      · exact Int.emod_nonneg _ (by omega)
      · exact Int.emod_lt_of_pos _ (by omega)
    · simp only [hlo, ↓reduceIte]
      exact decompose_unique (r + δ) gamma2 m r1 (r0 + δ) hg hm hrz_mod (by omega) (by omega)
        (fun _ => by omega) hs.2.2.2.2.1 hs.2.2.2.2.2

/-- Exact FIPS 204 `UseHint(MakeHint(z, r), r) = HighBits(r + z)` theorem whenever `|z| ≤ γ₂`
(valid for both ML-DSA-44 `γ₂ = 95232` and ML-DSA-65/87 `γ₂ = 261888`). -/
theorem useHint_makeHint_eq (z r : Int) (gamma2 m : Nat) (hg : 0 < gamma2)
    (hm : 2 * gamma2 * m = mldsaQ - 1) (hm2 : 2 ≤ m)
    (hz1 : -(gamma2 : Int) ≤ z) (hz2 : z ≤ (gamma2 : Int)) :
    useHint (makeHint z r gamma2) r gamma2 = highBits (r + z) gamma2 := by
  have hm_div : (mldsaQ - 1) / (2 * gamma2) = m := by
    rw [← hm, Nat.mul_div_cancel_left m (by omega)]
  have hs := decompose_spec r gamma2 m hg hm
  rcases hdec : decompose r gamma2 with ⟨r1, r0⟩
  rw [hdec] at hs
  dsimp only at hs
  by_cases hcorner : r1 = 0 ∧ r0 + z = -((2 * gamma2 : Nat) : Int)
  · rcases hcorner with ⟨hr10, hsum⟩
    have hq_pos : (0 : Int) < (mldsaQ : Int) := by decide
    have hmod1 : (-1 : Int) % (m : Int) = (m : Int) - 1 := by
      conv =>
        lhs
        rw [show (-1 : Int) = ((m : Int) - 1) + (m : Int) * (-1) by omega]
      rw [Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]
    have hm_int : ((2 * gamma2 : Nat) : Int) * (m : Int) = (mldsaQ : Int) - 1 := by
      rw [← Int.natCast_mul, hm]
      have hq1 : 1 ≤ mldsaQ := by decide
      omega
    have hrz_mod : (((m : Int) - 1) * ((2 * gamma2 : Nat) : Int) + 1) % (mldsaQ : Int) =
        (r + z) % (mldsaQ : Int) := by
      have hr0_mod : r % (mldsaQ : Int) = r0 % (mldsaQ : Int) := by
        have h1 := hs.1
        rw [hr10, Int.zero_mul, Int.zero_add] at h1
        exact h1.symm
      rw [Int.add_emod r z, hr0_mod, ← Int.add_emod, hsum]
      have hdiff : ((m : Int) - 1) * ((2 * gamma2 : Nat) : Int) + 1 =
          -((2 * gamma2 : Nat) : Int) + (mldsaQ : Int) * 1 := by
        rw [Int.sub_mul, Int.one_mul, Int.mul_comm (m : Int), hm_int]
        omega
      rw [hdiff, Int.add_mul_emod_self_left]
    have hdec_rz : decompose (r + z) gamma2 = ((m : Int) - 1, 1) :=
      decompose_unique (r + z) gamma2 m ((m : Int) - 1) 1 hg hm hrz_mod
        (by omega) (by omega) (fun _ => by omega) (by omega) (by omega)
    unfold useHint makeHint highBits
    rw [hm_div, hdec, hdec_rz, hr10]
    dsimp only
    rw [Int.zero_sub, hmod1]
    have hr0_neg : ¬ (r0 > 0) := by omega
    have hne : (0 : Int) ≠ (m : Int) - 1 := by omega
    simp [hr0_neg, hne]
  · have hdd := decompose_add_delta r z gamma2 m hg hm hm2
      (by
        rw [hdec]
        dsimp only
        by_cases h0 : r1 = 0
        · omega
        · have := hs.2.2.2.1 h0
          omega)
      (by
        rw [hdec]
        dsimp only
        omega)
    unfold useHint makeHint highBits
    rw [hm_div]
    rw [hdec] at hdd ⊢
    dsimp only at hdd ⊢
    rw [hdd]
    by_cases hhi : r0 + z > (gamma2 : Int)
    · have hr0_pos : r0 > 0 := by omega
      have hne : r1 ≠ (r1 + 1) % (m : Int) := by
        by_cases htop : r1 + 1 = (m : Int)
        · rw [htop, Int.emod_self]
          omega
        · rw [Int.emod_eq_of_lt (by omega) (by omega)]
          omega
      simp [hhi, hne, hr0_pos]
    · by_cases hlo : r0 + z < -(gamma2 : Int) ∨ (r0 + z = -(gamma2 : Int) ∧ r1 ≠ 0)
      · have hr0_nonpos : ¬ (r0 > 0) := by omega
        have hne : r1 ≠ (r1 - 1) % (m : Int) := by
          by_cases hbot : r1 = 0
          · rw [hbot, Int.zero_sub]
            have hmod1 : (-1 : Int) % (m : Int) = (m : Int) - 1 := by
              conv =>
                lhs
                rw [show (-1 : Int) = ((m : Int) - 1) + (m : Int) * (-1) by omega]
              rw [Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]
            rw [hmod1]
            omega
          · rw [Int.emod_eq_of_lt (by omega) (by omega)]
            omega
        simp [hhi, hlo, hne, hr0_nonpos]
      · simp [hhi, hlo]
/-- Sparse-hint application (touching ONLY the `≤ ω` hint indices in `idxs`) over a 256-coeff
polynomial `r`. -/
def applySparseHints (idxs : List Nat) (r : List Int) (gamma2 : Nat) : List Int :=
  let base := (List.range mldsaN).map fun i => highBits (r.getD i 0) gamma2
  idxs.foldl (fun acc pos => acc.set pos (useHint true (r.getD pos 0) gamma2)) base

/-- Sparse-hint verification equivalence: applying `useHint true` only at positions `pos ∈ idxs`
is 100% identical to evaluating `useHint (i ∈ idxs)` at every coefficient `i < 256`! -/
theorem applySparseHints_eq_useHint_map (idxs : List Nat) (r : List Int) (gamma2 : Nat) :
    applySparseHints idxs r gamma2 =
      (List.range mldsaN).map fun i => useHint (idxs.contains i) (r.getD i 0) gamma2 := by
  unfold applySparseHints
  have hlen_fold : ∀ (ys : List Nat) (b : List Int),
      (ys.foldl (fun a pos => a.set pos (useHint true (r.getD pos 0) gamma2)) b).length =
        b.length := by
    intro ys
    induction ys with
    | nil =>
      intro b
      rfl
    | cons y rest ih =>
      intro b
      rw [List.foldl_cons, ih, List.length_set]
  have hgo : ∀ (xs : List Nat) (acc : List Int) (hlen : acc.length = mldsaN)
      (i : Nat) (hi : i < mldsaN),
      (xs.foldl (fun a pos => a.set pos (useHint true (r.getD pos 0) gamma2)) acc)[i]'(by
        rw [hlen_fold, hlen]
        exact hi) =
        if xs.contains i then useHint true (r.getD i 0) gamma2 else acc[i]'(by omega) := by
    intro xs
    induction xs with
    | nil =>
      intro acc hlen i hi
      simp
    | cons x rest ih =>
      intro acc hlen i hi
      simp only [List.foldl_cons, List.contains_cons]
      have hlen' : (acc.set x (useHint true (r.getD x 0) gamma2)).length = mldsaN := by
        simp [hlen]
      rw [ih (acc.set x (useHint true (r.getD x 0) gamma2)) hlen' i hi]
      by_cases hxi : x = i
      · subst hxi
        simp [List.getElem_set_self]
      · have hbeq : (i == x) = false := beq_false_of_ne (Ne.symm hxi)
        simp only [hbeq, Bool.false_or]
        rw [List.getElem_set_ne hxi]
  have hbase_len :
      ((List.range mldsaN).map fun i => highBits (r.getD i 0) gamma2).length = mldsaN := by
    simp
  have huse_false : ∀ x, useHint false x gamma2 = highBits x gamma2 := by
    intro x
    unfold useHint highBits
    rfl
  apply List.ext_getElem
  · rw [hlen_fold, hbase_len, List.length_map, List.length_range]
  · intro i hi1 hi2
    have hi : i < mldsaN := by
      simp only [List.length_map, List.length_range] at hi2
      exact hi2
    rw [hgo idxs _ hbase_len i hi]
    simp only [List.getElem_map, List.getElem_range]
    cases idxs.contains i <;> simp [huse_false]

/-! ## 4. `d_hat = NTT(t₀ - s₂)` Folding & Exact BIO `MakeHint` Equivalence -/

/-- Exact `r₀` boundary theorem (`verify_math.py`):
when `2 * β < γ₂` and `|cs₂| ≤ β`, for ANY `w : Int` with `(w1, w0) := decompose w γ₂`:
1. `|LowBits(w - cs₂)| < γ₂ - β ↔ |w0 - cs₂| < γ₂ - β` (exact integer check without `mod q`!)
2. Whenever `|w0 - cs₂| < γ₂ - β`, `HighBits(w - cs₂) = w1` and `LowBits(w - cs₂) = w0 - cs₂`! -/
theorem r0_check_integer_iff (w cs2 : Int) (gamma2 m beta : Nat)
    (hg : 0 < gamma2) (hm : 2 * gamma2 * m = mldsaQ - 1) (hm2 : 2 ≤ m)
    (hbg : 2 * beta < gamma2)
    (hcs1 : -(beta : Int) ≤ cs2) (hcs2 : cs2 ≤ (beta : Int)) :
    let (_w1, w0) := decompose w gamma2
    (-((gamma2 - beta : Nat) : Int) < lowBits (w - cs2) gamma2 ∧
      lowBits (w - cs2) gamma2 < ((gamma2 - beta : Nat) : Int)) ↔
    (-((gamma2 - beta : Nat) : Int) < w0 - cs2 ∧
      w0 - cs2 < ((gamma2 - beta : Nat) : Int)) := by
  have hs := decompose_spec w gamma2 m hg hm
  have hdd := decompose_add_delta w (-cs2) gamma2 m hg hm hm2
    (by
      rcases h : decompose w gamma2 with ⟨w1, w0⟩
      rw [h] at hs
      dsimp only at hs ⊢
      omega)
    (by
      rcases h : decompose w gamma2 with ⟨w1, w0⟩
      rw [h] at hs
      dsimp only at hs ⊢
      omega)
  rcases hdec : decompose w gamma2 with ⟨w1, w0⟩
  rw [hdec] at hs hdd
  dsimp only [lowBits] at hs hdd ⊢
  rw [show w - cs2 = w + -cs2 by omega, hdd]
  by_cases hhi : w0 + -cs2 > (gamma2 : Int)
  · simp only [hhi, ↓reduceIte]
    split <;> omega
  · by_cases hlo : w0 + -cs2 < -(gamma2 : Int) ∨ (w0 + -cs2 = -(gamma2 : Int) ∧ w1 ≠ 0)
    · simp only [hhi, hlo, ↓reduceIte]
      split <;> omega
    · simp only [hhi, hlo, ↓reduceIte]
      omega
/-- Under passing `r₀`-norm check (`|w0 - cs₂| < γ₂ - β`), `decompose (w - cs₂)` splits cleanly. -/
theorem decompose_sub_cs2_eq (w cs2 : Int) (gamma2 m beta : Nat)
    (hg : 0 < gamma2) (hm : 2 * gamma2 * m = mldsaQ - 1) (hbg : beta < gamma2)
    (hpass1 : -((gamma2 - beta : Nat) : Int) < (decompose w gamma2).2 - cs2)
    (hpass2 : (decompose w gamma2).2 - cs2 < ((gamma2 - beta : Nat) : Int)) :
    decompose (w - cs2) gamma2 = ((decompose w gamma2).1, (decompose w gamma2).2 - cs2) := by
  have hs := decompose_spec w gamma2 m hg hm
  rcases hdec : decompose w gamma2 with ⟨w1, w0⟩
  rw [hdec] at hs hpass1 hpass2
  dsimp only at hs hpass1 hpass2 ⊢
  apply decompose_unique (w - cs2) gamma2 m w1 (w0 - cs2) hg hm
  · rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, ← Int.add_assoc, Int.add_emod, hs.1, ← Int.add_emod]
  · omega
  · omega
  · intro _
    omega
  · exact hs.2.2.2.2.1
  · exact hs.2.2.2.2.2

/-- Exact `d_hat = NTT(t₀ - s₂)` polynomial-level folding identity in `ℤ_q[X] / (X^256 + 1)`:
multiplying `ĉ` by `d̂ = NTT(t₀ - s₂)` and applying INTT computes `(c · t₀ - c · s₂) mod q`
in a SINGLE NTT/INTT! -/
theorem mldsa_dhat_ntt_identity (c t0 s2 : List Int) (k : Nat) (hk : k < mldsaN) :
    let d := (List.range mldsaN).map fun i => t0.getD i 0 - s2.getD i 0
    let cd := mldsaInvNtt (mldsaPointwiseMul (mldsaNtt (polyIntModQ mldsaQ c))
      (mldsaNtt (polyIntModQ mldsaQ d)))
    (cd.getD k 0 : Int) =
      ((negacyclicMulZ c t0).getD k 0 - (negacyclicMulZ c s2).getD k 0) % (mldsaQ : Int) := by
  dsimp only
  rw [mldsa_invNtt_pointwiseMul_ntt,
    negacyclicMulZ_mod_eq_negacyclicMulQ mldsaQ _ _ (by decide) k hk]
  congr 1
  unfold negacyclicMulZ
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk,
    List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk,
    List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk]
  dsimp only [Option.map_some, Option.getD_some]
  have hget_d : ∀ i < mldsaN,
      ((List.range mldsaN).map fun j => t0.getD j 0 - s2.getD j 0).getD i 0 =
        t0.getD i 0 - s2.getD i 0 := by
    intro i hi
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi]
    rfl
  have hsum_sub : ∀ n (f g : Nat → Int),
      sumRange n (fun i => f i - g i) = sumRange n f - sumRange n g := by
    intro n f g
    induction n with
    | zero => simp [sumRange]
    | succ n ih =>
      simp only [sumRange, ih]
      omega
  have hp : sumRange (k + 1) (fun i => c.getD i 0 *
      ((List.range mldsaN).map fun j => t0.getD j 0 - s2.getD j 0).getD (k - i) 0) =
      sumRange (k + 1) (fun i => c.getD i 0 * t0.getD (k - i) 0) -
      sumRange (k + 1) (fun i => c.getD i 0 * s2.getD (k - i) 0) := by
    rw [← hsum_sub]
    apply sumRange_congr
    intro i hi
    rw [hget_d (k - i) (by
      dsimp only [mldsaN] at hk ⊢
      omega), Int.mul_sub]
  have hn : sumRange (mldsaN - 1 - k) (fun j => c.getD (k + 1 + j) 0 *
      ((List.range mldsaN).map fun r => t0.getD r 0 - s2.getD r 0).getD
        (mldsaN + k - (k + 1 + j)) 0) =
      sumRange (mldsaN - 1 - k) (fun j => c.getD (k + 1 + j) 0 *
        t0.getD (mldsaN + k - (k + 1 + j)) 0) -
      sumRange (mldsaN - 1 - k) (fun j => c.getD (k + 1 + j) 0 *
        s2.getD (mldsaN + k - (k + 1 + j)) 0) := by
    rw [← hsum_sub]
    apply sumRange_congr
    intro j hj
    rw [hget_d (mldsaN + k - (k + 1 + j)) (by
      dsimp only [mldsaN] at hk hj ⊢
      omega), Int.mul_sub]
  rw [hp, hn]
  omega

/-- Exact BIO `d_hat` `MakeHint` equivalence theorem (covers `w1 = 0`, `a0 = ±γ₂` corner cases!):
under `|w0 - cs₂| < γ₂ - β` and `|ct₀| < γ₂`, letting `a0 := w0 + (ct₀ - cs₂)` and
`w1_nz := if w1 = 0 then 0 else 1`:
`makeHint (-ct₀) (w - cs₂ + ct₀) γ₂ = decide (a0 > γ₂ ∨ a0 + γ₂ - w1_nz < 0)`. -/
theorem makeHint_dhat_fast_eq (w cs2 ct0 : Int) (gamma2 m beta : Nat)
    (hg : 0 < gamma2) (hm : 2 * gamma2 * m = mldsaQ - 1) (hm2 : 2 ≤ m) (hbg : beta < gamma2)
    (hpass1 : -((gamma2 - beta : Nat) : Int) < (decompose w gamma2).2 - cs2)
    (hpass2 : (decompose w gamma2).2 - cs2 < ((gamma2 - beta : Nat) : Int))
    (hct1 : -(gamma2 : Int) < ct0) (hct2 : ct0 < (gamma2 : Int)) :
    let (w1, w0) := decompose w gamma2
    let a0 := w0 + (ct0 - cs2)
    let w1Nz : Int := if w1 = 0 then 0 else 1
    makeHint (-ct0) (w - cs2 + ct0) gamma2 =
      decide (a0 > (gamma2 : Int) ∨ a0 + (gamma2 : Int) - w1Nz < 0) := by
  have hs := decompose_spec w gamma2 m hg hm
  have hsub := decompose_sub_cs2_eq w cs2 gamma2 m beta hg hm hbg hpass1 hpass2
  have hdd := decompose_add_delta (w - cs2) ct0 gamma2 m hg hm hm2
    (by
      rw [hsub]
      omega)
    (by
      rw [hsub]
      omega)
  rcases hdec : decompose w gamma2 with ⟨w1, w0⟩
  rw [hdec] at hs hsub hpass1 hpass2
  dsimp only [makeHint, highBits] at hs hsub hdd hpass1 hpass2 ⊢
  rw [show w - cs2 + ct0 + -ct0 = w - cs2 by omega]
  rw [hsub] at hdd ⊢
  dsimp only at hdd ⊢
  rw [hdd, show w0 - cs2 + ct0 = w0 + (ct0 - cs2) by omega]
  by_cases hhi : w0 + (ct0 - cs2) > (gamma2 : Int)
  · have hne : (w1 + 1) % (m : Int) ≠ w1 := by
      by_cases htop : w1 + 1 = (m : Int)
      · rw [htop, Int.emod_self]
        omega
      · rw [Int.emod_eq_of_lt (by omega) (by omega)]
        omega
    simp [hhi, hne]
  · by_cases hlo : w0 + (ct0 - cs2) < -(gamma2 : Int) ∨
        (w0 + (ct0 - cs2) = -(gamma2 : Int) ∧ w1 ≠ 0)
    · have hne : (w1 - 1) % (m : Int) ≠ w1 := by
        by_cases hbot : w1 = 0
        · rw [hbot, Int.zero_sub]
          have hmod1 : (-1 : Int) % (m : Int) = (m : Int) - 1 := by
            conv =>
              lhs
              rw [show (-1 : Int) = ((m : Int) - 1) + (m : Int) * (-1) by omega]
            rw [Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]
          rw [hmod1]
          omega
        · rw [Int.emod_eq_of_lt (by omega) (by omega)]
          omega
      have hcond : w0 + (ct0 - cs2) + (gamma2 : Int) - (if w1 = 0 then 0 else 1) < 0 := by
        split <;> omega
      simp [hhi, hlo, hne, hcond]
    · have hnocond : ¬ (w0 + (ct0 - cs2) > (gamma2 : Int) ∨
          w0 + (ct0 - cs2) + (gamma2 : Int) - (if w1 = 0 then 0 else 1) < 0) := by
        have hlo1 : ¬ (w0 + (ct0 - cs2) < -(gamma2 : Int)) := fun h => hlo (.inl h)
        have hlo2 : ¬ (w0 + (ct0 - cs2) = -(gamma2 : Int) ∧ w1 ≠ 0) := fun h => hlo (.inr h)
        by_cases hw1 : w1 = 0
        · simp only [hw1, ↓reduceIte]
          omega
        · simp only [hw1, ↓reduceIte]
          have : w0 + (ct0 - cs2) ≠ -(gamma2 : Int) := fun h => hlo2 ⟨h, hw1⟩
          omega
      rw [decide_eq_false hnocond]
      simp [hhi, hlo]
/-! ## 5. Oblivious Fixed-`M` Danger-Zone & Suspect-Check Soundness -/

/-- Danger-zone sufficiency for `r₀`: any `w0` strictly inside `(-(γ₂ - 2β), γ₂ - 2β)`
passes `|w0 - cs₂| < γ₂ - β` automatically for ALL `|cs₂| ≤ β`! -/
theorem dz_r0_safe (w0 cs2 : Int) (gamma2 beta : Nat)
    (hcs1 : -(beta : Int) ≤ cs2) (hcs2 : cs2 ≤ (beta : Int))
    (hsafe1 : -((gamma2 - 2 * beta : Nat) : Int) < w0)
    (hsafe2 : w0 < ((gamma2 - 2 * beta : Nat) : Int)) (hbg : 2 * beta < gamma2) :
    -((gamma2 - beta : Nat) : Int) < w0 - cs2 ∧ w0 - cs2 < ((gamma2 - beta : Nat) : Int) := by
  omega

/-- Danger-zone sufficiency for `z`: any `y` strictly inside `(-(γ₁ - 2β), γ₁ - 2β)`
passes `|y + cs₁| < γ₁ - β` automatically for ALL `|cs₁| ≤ β`! -/
theorem dz_z_safe (y cs1 : Int) (gamma1 beta : Nat)
    (hcs1 : -(beta : Int) ≤ cs1) (hcs2 : cs1 ≤ (beta : Int))
    (hsafe1 : -((gamma1 - 2 * beta : Nat) : Int) < y)
    (hsafe2 : y < ((gamma1 - 2 * beta : Nat) : Int)) (hbg : 2 * beta < gamma1) :
    -((gamma1 - beta : Nat) : Int) < y + cs1 ∧ y + cs1 < ((gamma1 - beta : Nat) : Int) := by
  omega

/-- Oblivious fixed-`M` danger-zone pass: collects `inDZ` elements, pads to fixed length `M`
with a non-failing `dummy` slot (so the loop always executes exactly `M` constant-time
iterations), and returns `(overflow, anyFail)`. -/
def obliviousFixedMCheck {α : Type} (M : Nat) (dummy : α) (inDZ fails : α → Bool)
    (xs : List α) : Bool × Bool :=
  let dz := xs.filter inDZ
  let overflow := dz.length > M
  let padded := dz.take M ++ List.replicate (M - dz.length) dummy
  (overflow, padded.any fails)

/-- Exact soundness of oblivious fixed-`M` danger-zone filtering:
whenever `∀ x, fails x → inDZ x`, `fails dummy = false`, and `dz.length ≤ M` (no overflow),
the fixed-`M` constant-time pass returns the EXACT same rejection verdict as scanning all `xs`! -/
theorem obliviousFixedMCheck_sound {α : Type} (M : Nat) (dummy : α) (inDZ fails : α → Bool)
    (xs : List α)
    (hsub : ∀ x ∈ xs, fails x = true → inDZ x = true)
    (hdummy : fails dummy = false)
    (hno_ovf : (xs.filter inDZ).length ≤ M) :
    (obliviousFixedMCheck M dummy inDZ fails xs).1 = false ∧
    (obliviousFixedMCheck M dummy inDZ fails xs).2 = xs.any fails := by
  unfold obliviousFixedMCheck
  dsimp only
  refine ⟨by simp [show ¬ ((xs.filter inDZ).length > M) by omega], ?_⟩
  rw [List.take_of_length_le hno_ovf, List.any_append]
  have hrep : (List.replicate (M - (xs.filter inDZ).length) dummy).any fails = false := by
    rw [List.any_eq_false]
    intro x hx
    rw [List.mem_replicate] at hx
    rw [hx.2, hdummy]
    simp
  rw [hrep, Bool.or_false]
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, List.mem_filter]
  constructor
  · rintro ⟨x, ⟨hx, _⟩, hf⟩
    exact ⟨x, hx, hf⟩
  · rintro ⟨x, hx, hf⟩
    exact ⟨x, ⟨hx, hsub x hx hf⟩, hf⟩

/-- ML-DSA-44 `|c·t₀| ≥ γ₂` suspect-check soundness:
given `cd = ct₀ - cs₂` and `|cs₂| ≤ β`, if `|cd| < γ₂ - β` then `|ct₀| < γ₂` automatically!
Hence checking `|cd + cs₂| ≥ γ₂` ONLY on suspect positions `|cd| ≥ γ₂ - β` is 100% equivalent
to checking `|ct₀| ≥ γ₂` everywhere! -/
theorem ct0_suspect_check_sound (ct0 cs2 : Int) (gamma2 beta : Nat)
    (hbg : beta < gamma2)
    (hcs1 : -(beta : Int) ≤ cs2) (hcs2 : cs2 ≤ (beta : Int)) :
    let cd := ct0 - cs2
    let isSuspect := (cd.natAbs ≥ gamma2 - beta)
    (ct0.natAbs ≥ gamma2) ↔ (isSuspect ∧ (cd + cs2).natAbs ≥ gamma2) := by
  dsimp only
  omega

/-- ML-DSA-65 and ML-DSA-87 unconditional `|c·t₀| < γ₂` theorem:
since `max |c·t₀| ≤ τ · 2^12`, ML-DSA-65 (`200,704 < 261,888`) and ML-DSA-87
(`245,760 < 261,888`) NEVER violate `||c·t₀||_∞ < γ₂`! -/
theorem mldsa65_87_ct0_always_lt_gamma2 :
    mldsa65.tau * 4096 < mldsa65.gamma2 ∧
    mldsa87.tau * 4096 < mldsa87.gamma2 := by
  decide

/-- Exact analytical danger-zone cardinality formulas (`audit_math_crypto.py`):
- `r₀` danger zone in `[0, q - 1]`: `m * (4β + 1) + 1` residues (`m = (q - 1) / (2γ₂)`)
- `z` danger zone in `[-(γ₁ - 1), γ₁]`: `4β + 1` residues out of `2γ₁`. -/
def r0DzExactCount (p : MlDsaParams) : Nat := p.w1Div * (4 * p.beta + 1) + 1
def zDzExactCount (p : MlDsaParams) : Nat := 4 * p.beta + 1

theorem mldsa_dz_counts_spec :
    r0DzExactCount mldsa44 = 13773 ∧ zDzExactCount mldsa44 = 313 ∧
    r0DzExactCount mldsa65 = 12561 ∧ zDzExactCount mldsa65 = 785 ∧
    r0DzExactCount mldsa87 = 7697 ∧ zDzExactCount mldsa87 = 481 := by
  decide

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.Math
