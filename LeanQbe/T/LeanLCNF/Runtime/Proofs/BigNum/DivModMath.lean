/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Logic.Arith
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.BigNumMath
import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.L2bHelpers

/-!
# Pure Arithmetic Lemmas for Möller-Granlund 2-by-1 `bn_divmod` (`DivModMath`)

Pure `Nat` / `BitVec 64` / `limbsVal` lemmas backing `bn_divmod_wp`:
1. `clz64` normalization properties (`clz64_lt_of_ne_zero`, `clz64_bounds_of_ne_zero`, etc.).
2. Exact Möller-Granlund reciprocal `inv21Spec` and exactness-guard loop step & termination.
3. Exact Möller-Granlund Algorithm 4 (`div21_spec`) including modular wraparound at `q0 = 2^64 - 1`.
4. Trial-quotient bounds (`trial_q_bounds_u1_ge`, `trial_q_bounds_div21_d0`) proving
   `U / D ≤ qh ≤ U / D + 1`.
5. Split-chain 4-limb and 1-limb `submul_1` identities (`submul1_step4_nat`, `submul1_step1_nat`)
   and post-step exactness with optional add-back (`divmod_qstep_exact`).
6. Normalization / un-normalization shift identities (`limbsVal_shl_step`, `limbsVal_shr_exact`,
   `divmod_unnorm_exact`, `divmod_na_eq_nb_s0`).
-/

set_option autoImplicit false

namespace LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum

open LeanQbe.T
open LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib

/-! ## 1. Basic `BitVec 64` & `clz64` Normalization Lemmas -/

public theorem bv64_umulw_nat (a b : BitVec 64) :
    (a * b).toNat + 2 ^ 64 * (BitVec.ofNat 64 (a.toNat * b.toNat / 2 ^ 64)).toNat =
      a.toNat * b.toNat := by
  have h := umul128_nat a b
  dsimp only at h
  rw [Nat.shiftRight_eq_div_pow] at h
  have hlo : (a * b).toNat = (BitVec.ofNat 64 (a.toNat * b.toNat)).toNat := by
    simp [BitVec.toNat_mul]
  rw [hlo]
  exact h

public theorem bv64_umulw_hi_toNat (a b : BitVec 64) :
    (BitVec.ofNat 64 (a.toNat * b.toNat / 2 ^ 64)).toNat = a.toNat * b.toNat / 2 ^ 64 := by
  have ha := a.isLt; have hb := b.isLt
  have hprod : a.toNat * b.toNat < 2 ^ 64 * 2 ^ 64 := Nat.mul_lt_mul'' ha hb
  have hdiv : a.toNat * b.toNat / 2 ^ 64 < 2 ^ 64 := Nat.div_lt_of_lt_mul hprod
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hdiv]

public theorem clz64_lt_of_ne_zero {x : BitVec 64} (hne : x ≠ 0#64) : x.clz.toNat < 64 := by
  rw [BitVec.toNat_clz]
  have hne' : x ≠ 0 := hne
  simp only [hne', ↓reduceIte]
  have hxpos : x.toNat ≠ 0 := fun h0 => hne (BitVec.eq_of_toNat_eq h0)
  have hlt : x.toNat.log2 < 64 := (Nat.log2_lt hxpos).mpr x.isLt
  omega

public theorem clz64_bounds_of_ne_zero {x : BitVec 64} (hne : x ≠ 0#64) :
    let s := x.clz.toNat
    s < 64 ∧ 2 ^ 63 ≤ x.toNat * 2 ^ s ∧ x.toNat * 2 ^ s < 2 ^ 64 := by
  dsimp only
  have hlt := clz64_lt_of_ne_zero hne
  have hxpos : x.toNat ≠ 0 := fun h0 => hne (BitVec.eq_of_toNat_eq h0)
  have hclz : x.clz.toNat = 64 - (x.toNat.log2 + 1) := by
    rw [BitVec.toNat_clz]
    have hne' : x ≠ 0 := hne
    simp only [hne', ↓reduceIte]
  have hlg : x.toNat.log2 < 64 := (Nat.log2_lt hxpos).mpr x.isLt
  have hlb : 2 ^ x.toNat.log2 ≤ x.toNat := (Nat.le_log2 hxpos).mp (Nat.le_refl _)
  have hub : x.toNat < 2 ^ (x.toNat.log2 + 1) := (Nat.log2_lt hxpos).mp (Nat.lt_succ_self _)
  have hexp1 : x.toNat.log2 + x.clz.toNat = 63 := by omega
  have hexp2 : (x.toNat.log2 + 1) + x.clz.toNat = 64 := by omega
  refine ⟨hlt, ?_, ?_⟩
  · calc 2 ^ 63 = 2 ^ x.toNat.log2 * 2 ^ x.clz.toNat := by rw [← Nat.pow_add, hexp1]
      _ ≤ x.toNat * 2 ^ x.clz.toNat := Nat.mul_le_mul_right _ hlb
  · calc x.toNat * 2 ^ x.clz.toNat < 2 ^ (x.toNat.log2 + 1) * 2 ^ x.clz.toNat :=
        Nat.mul_lt_mul_of_pos_right hub (Nat.two_pow_pos _)
      _ = 2 ^ 64 := by rw [← Nat.pow_add, hexp2]

public theorem clz64_eq_zero_iff_ge_pow63 {x : BitVec 64} (hne : x ≠ 0#64) :
    x.clz = 0#64 ↔ 2 ^ 63 ≤ x.toNat := by
  have hb := clz64_bounds_of_ne_zero hne
  dsimp only at hb
  constructor
  · intro h0
    have h0n : x.clz.toNat = 0 := by rw [h0]; rfl
    rw [h0n, Nat.pow_zero, Nat.mul_one] at hb
    exact hb.2.1
  · intro hge
    apply BitVec.eq_of_toNat_eq
    change x.clz.toNat = 0
    rcases Nat.eq_zero_or_pos x.clz.toNat with h0 | hpos
    · exact h0
    · have hpow : 2 ≤ 2 ^ x.clz.toNat := by
        calc 2 = 2 ^ 1 := rfl
          _ ≤ 2 ^ x.clz.toNat := Nat.pow_le_pow_right (by decide) hpos
      have hmul : 2 ^ 64 ≤ x.toNat * 2 ^ x.clz.toNat := by
        calc 2 ^ 64 = 2 ^ 63 * 2 := by decide
          _ ≤ x.toNat * 2 ^ x.clz.toNat := Nat.mul_le_mul hge hpow
      omega

public theorem clz64_shl_eq_mul {x : BitVec 64} (hne : x ≠ 0#64) :
    (x <<< x.clz.toNat).toNat = x.toNat * 2 ^ x.clz.toNat := by
  have hb := clz64_bounds_of_ne_zero hne
  dsimp only at hb
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt hb.2.2]

public theorem clz64_shl_or_ge_pow63 {x y : BitVec 64} (hne : x ≠ 0#64) (hs : 0 < x.clz.toNat) :
    let s := x.clz.toNat
    let d1 := (x <<< s) ||| (y >>> (64 - s))
    2 ^ 63 ≤ d1.toNat ∧ d1.toNat = x.toNat * 2 ^ s + y.toNat / 2 ^ (64 - s) := by
  have hb := clz64_bounds_of_ne_zero hne
  dsimp only at hb ⊢
  have hsLt : x.clz.toNat < 64 := hb.1
  have hyLt : (y >>> (64 - x.clz.toNat)).toNat < 2 ^ x.clz.toNat := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    apply Nat.div_lt_of_lt_mul
    rw [← Nat.pow_add, show (64 - x.clz.toNat) + x.clz.toNat = 64 by omega]
    exact y.isLt
  have hshl : (x <<< x.clz.toNat).toNat = 2 ^ x.clz.toNat * x.toNat := by
    rw [clz64_shl_eq_mul hne, Nat.mul_comm]
  have hor : ((x <<< x.clz.toNat) ||| (y >>> (64 - x.clz.toNat))).toNat =
      (x <<< x.clz.toNat).toNat + (y >>> (64 - x.clz.toNat)).toNat := by
    rw [BitVec.toNat_or, hshl]
    exact nat_or_eq_add_of_pow_dvd hyLt
  rw [hor, clz64_shl_eq_mul hne, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  exact ⟨Nat.le_trans hb.2.1 (Nat.le_add_right _ _), rfl⟩

/-! ## 2. Exact Möller-Granlund Reciprocal `inv21Spec` & Exactness Guard -/

/-- Exact specification of Möller-Granlund 2-by-1 reciprocal
`v = floor((2^128 - 1) / d1) - 2^64`. -/
@[expose] public def inv21Spec (d1 v : BitVec 64) : Prop :=
  (2 ^ 64 + v.toNat) * d1.toNat < 2 ^ 128 ∧
  2 ^ 128 ≤ (2 ^ 64 + v.toNat + 1) * d1.toNat

public theorem inv21_true_bounds {d1 : BitVec 64} (hd : 2 ^ 63 ≤ d1.toNat) :
    let vTrue := (2 ^ 128 - 1) / d1.toNat - 2 ^ 64
    1 ≤ vTrue ∧ vTrue < 2 ^ 64 ∧
    (2 ^ 64 + vTrue) * d1.toNat < 2 ^ 128 ∧
    2 ^ 128 ≤ (2 ^ 64 + vTrue + 1) * d1.toNat := by
  dsimp only
  have hdLt := d1.isLt
  have hdPos : 0 < d1.toNat := by omega
  have hlo : (2 ^ 64 + 1) * d1.toNat ≤ 2 ^ 128 - 1 := by
    have h1 : (2 ^ 64 + 1) * d1.toNat ≤ (2 ^ 64 + 1) * (2 ^ 64 - 1) :=
      Nat.mul_le_mul_left _ (by omega)
    have h2 : (2 ^ 64 + 1) * (2 ^ 64 - 1) = 2 ^ 128 - 1 := by decide
    omega
  have hhi : 2 ^ 128 - 1 < (2 ^ 64 + 2 ^ 64) * d1.toNat := by
    have h1 : (2 ^ 64 + 2 ^ 64) * 2 ^ 63 ≤ (2 ^ 64 + 2 ^ 64) * d1.toNat :=
      Nat.mul_le_mul_left _ hd
    have h2 : (2 ^ 64 + 2 ^ 64) * 2 ^ 63 = 2 ^ 128 := by decide
    omega
  have hqLo : 2 ^ 64 + 1 ≤ (2 ^ 128 - 1) / d1.toNat :=
    (Nat.le_div_iff_mul_le hdPos).mpr hlo
  have hqHi : (2 ^ 128 - 1) / d1.toNat < 2 ^ 64 + 2 ^ 64 :=
    (Nat.div_lt_iff_lt_mul hdPos).mpr hhi
  have hmulLe : ((2 ^ 128 - 1) / d1.toNat) * d1.toNat ≤ 2 ^ 128 - 1 :=
    Nat.div_mul_le_self _ _
  have hmulGt : 2 ^ 128 - 1 < ((2 ^ 128 - 1) / d1.toNat + 1) * d1.toNat := by
    have hdm := Nat.div_add_mod (2 ^ 128 - 1) d1.toNat
    have hmod := Nat.mod_lt (2 ^ 128 - 1) hdPos
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm ((2 ^ 128 - 1) / d1.toNat) d1.toNat]
    omega
  have hadd : 2 ^ 64 + ((2 ^ 128 - 1) / d1.toNat - 2 ^ 64) = (2 ^ 128 - 1) / d1.toNat := by omega
  refine ⟨by omega, by omega, ?_, ?_⟩
  · rw [hadd]; omega
  · rw [hadd]; omega

/-- Single iteration of the exactness-guard `while (true)` loop in `bn_divmod`:
distinguishes overshoot (`hi < d1`), undershoot (`r_hi > 0 ∨ r_lo ≥ d1`), and exact match. -/
public theorem inv21_guard_cases {d1 v : BitVec 64} (hd : 2 ^ 63 ≤ d1.toNat) :
    let vTrue := (2 ^ 128 - 1) / d1.toNat - 2 ^ 64
    let pLo := v * d1
    let pHi := BitVec.ofNat 64 (v.toNat * d1.toNat / 2 ^ 64)
    let hi := pHi + d1
    let rHi := 0xffffffffffffffff#64 - hi
    let rLo := 0xffffffffffffffff#64 - pLo
    (hi.ult d1 = true →
      vTrue < v.toNat ∧ (v - 1#64).toNat = v.toNat - 1) ∧
    (hi.ult d1 = false → (rHi ≠ 0#64 ∨ d1.ule rLo = true) →
      v.toNat < vTrue ∧ (v + 1#64).toNat = v.toNat + 1) ∧
    (hi.ult d1 = false → rHi = 0#64 → d1.ule rLo = false →
      inv21Spec d1 v) := by
  dsimp only
  have hvB := inv21_true_bounds hd; dsimp only at hvB
  have hmul := bv64_umulw_nat v d1
  have hpHi := bv64_umulw_hi_toNat v d1
  have hvLt := v.isLt; have hdLt := d1.isLt
  have hpHiLt : (BitVec.ofNat 64 (v.toNat * d1.toNat / 2 ^ 64)).toNat < d1.toNat := by
    rw [hpHi]
    exact Nat.div_lt_of_lt_mul
      (Nat.mul_lt_mul_of_pos_right hvLt (show 0 < d1.toNat by omega))
  have hP : (2 ^ 64 + v.toNat) * d1.toNat =
      2 ^ 64 * ((BitVec.ofNat 64 (v.toNat * d1.toNat / 2 ^ 64)).toNat + d1.toNat) +
        (v * d1).toNat := by
    let pHi := (BitVec.ofNat 64 (v.toNat * d1.toNat / 2 ^ 64)).toNat
    let pLo := (v * d1).toNat
    have hm : pLo + 2 ^ 64 * pHi = v.toNat * d1.toNat := hmul
    calc (2 ^ 64 + v.toNat) * d1.toNat
      _ = 2 ^ 64 * d1.toNat + v.toNat * d1.toNat := Nat.add_mul _ _ _
      _ = 2 ^ 64 * d1.toNat + (pLo + 2 ^ 64 * pHi) := by rw [← hm]
      _ = (2 ^ 64 * pHi + 2 ^ 64 * d1.toNat) + pLo := by omega
      _ = 2 ^ 64 * (pHi + d1.toNat) + pLo := by rw [← Nat.mul_add]
  have hhiWrap : (BitVec.ofNat 64 (v.toNat * d1.toNat / 2 ^ 64) + d1).ult d1 = true ↔
      2 ^ 64 ≤ (BitVec.ofNat 64 (v.toNat * d1.toNat / 2 ^ 64)).toNat + d1.toNat := by
    rw [BitVec.ult, decide_eq_true_eq, BitVec.toNat_add]
    have hp := (BitVec.ofNat 64 (v.toNat * d1.toNat / 2 ^ 64)).isLt
    by_cases hge : 2 ^ 64 ≤ (BitVec.ofNat 64 (v.toNat * d1.toNat / 2 ^ 64)).toNat + d1.toNat
    · have hmod : ((BitVec.ofNat 64 (v.toNat * d1.toNat / 2 ^ 64)).toNat + d1.toNat) % 2 ^ 64 =
          (BitVec.ofNat 64 (v.toNat * d1.toNat / 2 ^ 64)).toNat + d1.toNat - 2 ^ 64 := by
        rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)]
      rw [hmod]; constructor <;> intro <;> omega
    · rw [Nat.mod_eq_of_lt (by omega)]; constructor <;> intro <;> omega
  refine ⟨fun hlt => ?_, fun hge hor => ?_, fun hge hrHi hrLo => ?_⟩
  · have hsumGe := hhiWrap.mp hlt
    have hPge : 2 ^ 128 ≤ (2 ^ 64 + v.toNat) * d1.toNat := by
      rw [hP]
      have h1 : 2 ^ 64 * 2 ^ 64 ≤
          2 ^ 64 * ((BitVec.ofNat 64 (v.toNat * d1.toNat / 2 ^ 64)).toNat + d1.toNat) :=
        Nat.mul_le_mul_left _ hsumGe
      have h2 : 2 ^ 64 * 2 ^ 64 = 2 ^ 128 := by decide
      omega
    have hvGt : (2 ^ 128 - 1) / d1.toNat - 2 ^ 64 < v.toNat := by
      refine Classical.byContradiction fun hle => ?_
      have hle' : v.toNat ≤ (2 ^ 128 - 1) / d1.toNat - 2 ^ 64 := by omega
      have hm := Nat.mul_le_mul_right d1.toNat (Nat.add_le_add_left hle' (2 ^ 64))
      omega
    refine ⟨hvGt, ?_⟩
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by change 1 ≤ v.toNat; omega))]
    rfl
  · have hsumLt : (BitVec.ofNat 64 (v.toNat * d1.toNat / 2 ^ 64)).toNat + d1.toNat < 2 ^ 64 := by
      refine Classical.byContradiction fun hnot => ?_
      have h := hhiWrap.mpr (by omega)
      rw [hge] at h; cases h
    have hhiEq : (BitVec.ofNat 64 (v.toNat * d1.toNat / 2 ^ 64) + d1).toNat =
        (BitVec.ofNat 64 (v.toNat * d1.toNat / 2 ^ 64)).toNat + d1.toNat := by
      rw [BitVec.toNat_add, Nat.mod_eq_of_lt hsumLt]
    have hrHiEq :
        (0xffffffffffffffff#64 - (BitVec.ofNat 64 (v.toNat * d1.toNat / 2 ^ 64) + d1)).toNat =
        2 ^ 64 - 1 - ((BitVec.ofNat 64 (v.toNat * d1.toNat / 2 ^ 64)).toNat + d1.toNat) := by
      rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by
        rw [hhiEq]; change _ ≤ 2 ^ 64 - 1; omega)), hhiEq]; rfl
    have hrLoEq : (0xffffffffffffffff#64 - v * d1).toNat = 2 ^ 64 - 1 - (v * d1).toNat := by
      have hloLt := (v * d1).isLt
      rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by change _ ≤ 2 ^ 64 - 1; omega))]; rfl
    have hrem : 2 ^ 128 - 1 - (2 ^ 64 + v.toNat) * d1.toNat =
        2 ^ 64 * (0xffffffffffffffff#64 -
          (BitVec.ofNat 64 (v.toNat * d1.toNat / 2 ^ 64) + d1)).toNat +
          (0xffffffffffffffff#64 - v * d1).toNat := by
      rw [hP, hrHiEq, hrLoEq]
      have hloLt := (v * d1).isLt
      have h128 : 2 ^ 128 - 1 = 2 ^ 64 * (2 ^ 64 - 1) + (2 ^ 64 - 1) := by decide
      have hsub1 : 2 ^ 64 * (2 ^ 64 - 1 -
          ((BitVec.ofNat 64 (v.toNat * d1.toNat / 2 ^ 64)).toNat + d1.toNat)) +
          2 ^ 64 * ((BitVec.ofNat 64 (v.toNat * d1.toNat / 2 ^ 64)).toNat + d1.toNat) =
          2 ^ 64 * (2 ^ 64 - 1) := by
        rw [← Nat.mul_add]
        exact congrArg (2 ^ 64 * ·) (Nat.sub_add_cancel (by omega))
      omega
    have hremGe : d1.toNat ≤ 2 ^ 128 - 1 - (2 ^ 64 + v.toNat) * d1.toNat := by
      rw [hrem]
      rcases hor with hne | hle
      · have hpos : 1 ≤ (0xffffffffffffffff#64 -
            (BitVec.ofNat 64 (v.toNat * d1.toNat / 2 ^ 64) + d1)).toNat :=
          bv64_toNat_pos_of_ne hne
        have hm : 2 ^ 64 * 1 ≤ 2 ^ 64 * (0xffffffffffffffff#64 -
            (BitVec.ofNat 64 (v.toNat * d1.toNat / 2 ^ 64) + d1)).toNat :=
          Nat.mul_le_mul_left _ hpos
        omega
      · rw [BitVec.ule, decide_eq_true_eq] at hle
        omega
    have hPlt : (2 ^ 64 + v.toNat) * d1.toNat < 2 ^ 128 := by
      rw [hP]
      have hloLt := (v * d1).isLt
      have hm : 2 ^ 64 * ((BitVec.ofNat 64 (v.toNat * d1.toNat / 2 ^ 64)).toNat + d1.toNat) ≤
          2 ^ 64 * (2 ^ 64 - 1) := Nat.mul_le_mul_left _ (by omega)
      have h128 : 2 ^ 64 * (2 ^ 64 - 1) + 2 ^ 64 = 2 ^ 128 := by decide
      omega
    have hnextLe : (2 ^ 64 + v.toNat + 1) * d1.toNat ≤ 2 ^ 128 - 1 := by
      rw [Nat.add_mul, Nat.one_mul]; omega
    have hvLtTrue : v.toNat < (2 ^ 128 - 1) / d1.toNat - 2 ^ 64 := by
      refine Classical.byContradiction fun hnot => ?_
      have hm := Nat.mul_le_mul_right d1.toNat
        (show 2 ^ 64 + ((2 ^ 128 - 1) / d1.toNat - 2 ^ 64) + 1 ≤ 2 ^ 64 + v.toNat + 1 by omega)
      omega
    refine ⟨hvLtTrue, ?_⟩
    rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
      Nat.mod_eq_of_lt (by omega)]
  · have hsumLt : (BitVec.ofNat 64 (v.toNat * d1.toNat / 2 ^ 64)).toNat + d1.toNat < 2 ^ 64 := by
      refine Classical.byContradiction fun hnot => ?_
      have h := hhiWrap.mpr (by omega)
      rw [hge] at h; cases h
    have hhiEq : (BitVec.ofNat 64 (v.toNat * d1.toNat / 2 ^ 64) + d1).toNat =
        (BitVec.ofNat 64 (v.toNat * d1.toNat / 2 ^ 64)).toNat + d1.toNat := by
      rw [BitVec.toNat_add, Nat.mod_eq_of_lt hsumLt]
    have hrHi0 :
        (0xffffffffffffffff#64 -
          (BitVec.ofNat 64 (v.toNat * d1.toNat / 2 ^ 64) + d1)).toNat = 0 := by
      rw [hrHi]; rfl
    have hrHiEq :
        (0xffffffffffffffff#64 - (BitVec.ofNat 64 (v.toNat * d1.toNat / 2 ^ 64) + d1)).toNat =
        2 ^ 64 - 1 - ((BitVec.ofNat 64 (v.toNat * d1.toNat / 2 ^ 64)).toNat + d1.toNat) := by
      rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by
        rw [hhiEq]; change _ ≤ 2 ^ 64 - 1; omega)), hhiEq]; rfl
    have hrLoEq : (0xffffffffffffffff#64 - v * d1).toNat = 2 ^ 64 - 1 - (v * d1).toNat := by
      have hloLt := (v * d1).isLt
      rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by change _ ≤ 2 ^ 64 - 1; omega))]; rfl
    have hrLoLt : (0xffffffffffffffff#64 - v * d1).toNat < d1.toNat := by
      rw [BitVec.ule, decide_eq_false_iff_not] at hrLo; omega
    have hsumEq :
        (BitVec.ofNat 64 (v.toNat * d1.toNat / 2 ^ 64)).toNat + d1.toNat = 2 ^ 64 - 1 := by
      omega
    have hloLt := (v * d1).isLt
    have h128 : 2 ^ 64 * (2 ^ 64 - 1) + 2 ^ 64 = 2 ^ 128 := by decide
    refine ⟨?_, ?_⟩
    · rw [hP, hsumEq]; omega
    · rw [Nat.add_mul, Nat.one_mul, hP, hsumEq]; omega

/-! ## 3. Exact Möller-Granlund Algorithm 4 (`div21_spec`) -/

private theorem bv64_sub_mul_mod_eq (u0 qh2 d1 : BitVec 64) :
    ((u0 - qh2 * d1).toNat + qh2.toNat * d1.toNat) % 2 ^ 64 = u0.toNat := by
  have hu0 := u0.isLt
  have h1 : (u0 - qh2 * d1) + qh2 * d1 = u0 := BitVec.sub_add_cancel u0 (qh2 * d1)
  have h2 := congrArg BitVec.toNat h1
  rw [BitVec.toNat_add, BitVec.toNat_mul, Nat.add_mod_mod] at h2
  exact h2

private theorem nat_eq_of_add_mod_eq {a b k B : Nat}
    (ha : a < B) (hb : b < B) (hk : k < B) (h : (a + k) % B = (b + k) % B) : a = b := by
  by_cases h1 : a + k < B <;> by_cases h2 : b + k < B
  · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at h; omega
  · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h; omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt h2] at h; omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h; omega

/-- Exactness of Möller-Granlund Algorithm 4 (`div21`) for all `d1 ≥ 2^63`, `u1 < d1`,
and `inv21Spec d1 v`, including modular wraparound when `qh1 = 2^64 - 1`. -/
public theorem div21_spec {u1 u0 d1 v : BitVec 64}
    (hd : 2 ^ 63 ≤ d1.toNat) (hu1 : u1.toNat < d1.toNat) (hinv : inv21Spec d1 v) :
    let ql0 := v * u1
    let qh0 := BitVec.ofNat 64 (v.toNat * u1.toNat / 2 ^ 64)
    let ql := ql0 + u0 + BitVec.ofNat 64 false.toNat
    let c0 := decide (2 ^ 64 ≤ ql0.toNat + u0.toNat + false.toNat)
    let qh1 := qh0 + u1 + BitVec.ofNat 64 c0.toNat
    let qh2 := qh1 + 1#64
    let r0 := u0 - qh2 * d1
    let (qh3, r1) := if ql.ult r0 then (qh2 - 1#64, r0 + d1) else (qh2, r0)
    let (qh4, r2) := if d1.ule r1 then (qh3 + 1#64, r1 - d1) else (qh3, r1)
    qh4.toNat * d1.toNat + r2.toNat = u1.toNat * 2 ^ 64 + u0.toNat ∧ r2.toNat < d1.toNat := by
  dsimp only
  let B : Nat := 2 ^ 64
  have hB2 : B * B = 2 ^ 128 := by decide
  have hu0Lt : u0.toNat < B := u0.isLt
  have hdLt : d1.toNat < B := d1.isLt
  have hvLt : v.toNat < B := v.isLt
  have hmul := bv64_umulw_nat v u1
  let ql0 := v * u1
  let qh0 := BitVec.ofNat 64 (v.toNat * u1.toNat / 2 ^ 64)
  let c0 := decide (2 ^ 64 ≤ ql0.toNat + u0.toNat + false.toNat)
  let ql := ql0 + u0 + BitVec.ofNat 64 false.toNat
  let qh1 := qh0 + u1 + BitVec.ofNat 64 c0.toNat
  let c1 := decide (2 ^ 64 ≤ qh0.toNat + u1.toNat + c0.toNat)
  have hc0 := bv64_addc_eq ql0 u0 false
  have hc1 := bv64_addc_eq qh0 u1 c0
  have hqlLt : ql.toNat < B := ql.isLt
  have hqh1Lt : qh1.toNat < B := qh1.isLt
  -- T = (B + v) * u1 + u0 = B * qh1 + ql + B^2 * c1
  let T := (B + v.toNat) * u1.toNat + u0.toNat
  have hT_eq : T = ql.toNat + B * qh1.toNat + B * B * c1.toNat := by
    have hc0' : c0.toNat * B + ql.toNat = ql0.toNat + u0.toNat := by
      change c0.toNat * 2 ^ 64 + ql.toNat = ql0.toNat + u0.toNat + false.toNat
      exact hc0
    have hstep1 : B * (c1.toNat * B + qh1.toNat) = B * (qh0.toNat + u1.toNat + c0.toNat) :=
      congrArg (B * ·) hc1
    simp only [Nat.mul_add] at hstep1
    rw [show B * (c1.toNat * B) = B * B * c1.toNat by ac_rfl,
      show B * c0.toNat = c0.toNat * B from Nat.mul_comm _ _] at hstep1
    have hT0 : T = B * u1.toNat + (ql0.toNat + B * qh0.toNat) + u0.toNat := by
      dsimp only [T, ql0, qh0, B]; rw [Nat.add_mul, hmul]
    omega
  -- Show T < B^2, hence c1 = false and T = B * qh1 + ql
  have hT_lt : T < B * B := by
    have h1 : (B + v.toNat) * (u1.toNat + 1) ≤ (B + v.toNat) * d1.toNat :=
      Nat.mul_le_mul_left _ hu1
    rw [Nat.mul_add, Nat.mul_one] at h1
    have h2 : (B + v.toNat) * d1.toNat < B * B := by rw [hB2]; exact hinv.1
    dsimp only [T]; omega
  have hc1_zero : c1.toNat = 0 := by
    refine Classical.byContradiction fun hne => ?_
    have hge : B * B ≤ B * B * c1.toNat := Nat.le_mul_of_pos_right _ (by omega)
    omega
  have hT_decomp : T = B * qh1.toNat + ql.toNat := by
    rw [hT_eq, hc1_zero, Nat.mul_zero, Nat.add_zero, Nat.add_comm]
  let U := u1.toNat * B + u0.toNat
  have hU_lt : U < d1.toNat * B := by
    have h1 : (u1.toNat + 1) * B ≤ d1.toNat * B := Nat.mul_le_mul_right B hu1
    rw [Nat.add_mul, Nat.one_mul] at h1
    dsimp only [U]; omega
  -- Key Möller-Granlund inequalities on Delta = B * U - T * d1
  have hInvLo : (B + v.toNat) * d1.toNat ≤ B * B - 1 := by
    have h : (B + v.toNat) * d1.toNat < B * B := by rw [hB2]; exact hinv.1
    omega
  have hInvHi : B * B ≤ (B + v.toNat) * d1.toNat + d1.toNat := by
    have h : B * B ≤ (B + v.toNat + 1) * d1.toNat := by rw [hB2]; exact hinv.2
    rw [Nat.add_mul, Nat.one_mul] at h; exact h
  have hTd_le_BU : T * d1.toNat ≤ B * U := by
    have h1 : T * d1.toNat = ((B + v.toNat) * d1.toNat) * u1.toNat + u0.toNat * d1.toNat := by
      dsimp only [T]; rw [Nat.add_mul, Nat.mul_right_comm]
    have h2 : ((B + v.toNat) * d1.toNat) * u1.toNat ≤ (B * B) * u1.toNat :=
      Nat.mul_le_mul_right _ (by omega)
    have h3 : u0.toNat * d1.toNat ≤ u0.toNat * B := Nat.mul_le_mul_left _ (by omega)
    have h4 : B * U = (B * B) * u1.toNat + u0.toNat * B := by
      dsimp only [U]; rw [Nat.mul_add]; ac_rfl
    omega
  -- Upper bound: B * U - T * d1 ≤ B^2 - B - d1 * (B - d1)
  have hDelta_ub : B * U + d1.toNat * (B - d1.toNat) ≤ T * d1.toNat + (B * B - B) := by
    have hBU : B * U = B * B * u1.toNat + B * u0.toNat := by
      dsimp only [U]; rw [Nat.mul_add]; ac_rfl
    have hTd : T * d1.toNat = ((B + v.toNat) * d1.toNat) * u1.toNat + d1.toNat * u0.toNat := by
      dsimp only [T]; rw [Nat.add_mul, Nat.mul_right_comm, Nat.mul_comm u0.toNat d1.toNat]
    have h1 : (B * B - (B + v.toNat) * d1.toNat) * u1.toNat ≤ d1.toNat * (d1.toNat - 1) :=
      Nat.mul_le_mul (by omega) (by omega)
    have h2 : (B - d1.toNat) * u0.toNat ≤ (B - d1.toNat) * (B - 1) :=
      Nat.mul_le_mul_left _ (by omega)
    have h1' : B * B * u1.toNat =
        ((B + v.toNat) * d1.toNat) * u1.toNat + (B * B - (B + v.toNat) * d1.toNat) * u1.toNat := by
      rw [← Nat.add_mul, Nat.add_sub_of_le (by omega)]
    have h2' : B * u0.toNat = d1.toNat * u0.toNat + (B - d1.toNat) * u0.toNat := by
      rw [← Nat.add_mul, Nat.add_sub_of_le (by omega)]
    have h3 : d1.toNat * (d1.toNat - 1) + d1.toNat * (B - d1.toNat) = d1.toNat * (B - 1) := by
      rw [← Nat.mul_add]; congr 1; omega
    have h4 : d1.toNat * (B - 1) + (B - d1.toNat) * (B - 1) = B * (B - 1) := by
      rw [← Nat.add_mul, Nat.add_sub_of_le (by omega)]
    have h5 : B * (B - 1) = B * B - B := by rw [Nat.mul_sub_left_distrib, Nat.mul_one]
    rw [hBU, hTd, h1', h2']; omega
  -- Hence qh1 * d1 ≤ U < (qh1 + 3) * d1
  have hqh1_le : qh1.toNat * d1.toNat ≤ U := by
    have h1 : B * (qh1.toNat * d1.toNat) ≤ T * d1.toNat := by
      rw [hT_decomp, Nat.add_mul, Nat.mul_assoc]; omega
    have h2 : B * (qh1.toNat * d1.toNat) ≤ B * U := Nat.le_trans h1 hTd_le_BU
    exact Nat.le_of_mul_le_mul_left h2 (by decide)
  -- Express B * (U - qh1 * d1) = (B * U - T * d1) + ql * d1
  have hBU_sub : B * (U - qh1.toNat * d1.toNat) = (B * U - T * d1.toNat) + ql.toNat * d1.toNat := by
    have h1 : T * d1.toNat = B * (qh1.toNat * d1.toNat) + ql.toNat * d1.toNat := by
      rw [hT_decomp, Nat.add_mul, Nat.mul_assoc]
    rw [Nat.mul_sub_left_distrib]
    omega
  -- Show U - qh1 * d1 < B + d1 (even tighter: < 3 * d1, and U - (qh1 + 1) * d1 < B!)
  have hRem1_lt_B : U < (qh1.toNat + 1) * d1.toNat + B := by
    refine Classical.byContradiction fun hge => ?_
    have hge' : d1.toNat + B ≤ U - qh1.toNat * d1.toNat := by
      rw [Nat.add_mul, Nat.one_mul] at hge; omega
    have hm1 : B * d1.toNat + B * B ≤ B * (U - qh1.toNat * d1.toNat) := by
      rw [← Nat.mul_add]; exact Nat.mul_le_mul_left B hge'
    have hql_d : ql.toNat * d1.toNat < B * d1.toNat :=
      Nat.mul_lt_mul_of_pos_right hqlLt (by omega)
    omega
  -- Now relate r0 = u0 - (qh1 + 1) * d1 to U - (qh1 + 1) * d1 modulo B!
  let qh2 := qh1 + 1#64
  let r0 := u0 - qh2 * d1
  have hr0Lt : r0.toNat < B := r0.isLt
  have hr0_mod : (r0.toNat + (qh1.toNat + 1) * d1.toNat) % B = U % B := by
    have h1 := bv64_sub_mul_mod_eq u0 qh2 d1
    have hqh2_mod : qh2.toNat % B = (qh1.toNat + 1) % B := by
      dsimp only [qh2]; rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
        Nat.mod_mod]
    have hU_mod : U % B = u0.toNat := by
      dsimp only [U]; rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hu0Lt]
    rw [hU_mod, ← h1]
    have hmul_mod : ((qh1.toNat + 1) * d1.toNat) % B = (qh2.toNat * d1.toNat) % B := by
      rw [Nat.mul_mod, ← hqh2_mod, ← Nat.mul_mod]
    rw [Nat.add_mod, hmul_mod, ← Nat.add_mod]
  -- Normalize goal in terms of local lets `ql, qh2, r0, U`
  change (let (qh3, r1) := if ql.ult r0 = true then (qh2 - 1#64, r0 + d1) else (qh2, r0)
    let (qh4, r2) := if d1.ule r1 = true then (qh3 + 1#64, r1 - d1) else (qh3, r1)
    qh4.toNat * d1.toNat + r2.toNat = U ∧ r2.toNat < d1.toNat)
  -- Case split on U < (qh1 + 1) * d1 vs (qh1 + 1) * d1 ≤ U
  by_cases hcaseA : U < (qh1.toNat + 1) * d1.toNat
  · -- Case A: q_true = qh1, r_true = U - qh1 * d1 < d1
    have hrTrueLt : U - qh1.toNat * d1.toNat < d1.toNat := by
      rw [Nat.add_mul, Nat.one_mul] at hcaseA; omega
    -- r0 = B + U - (qh1 + 1) * d1
    have hr0_eq : r0.toNat = B + (U - qh1.toNat * d1.toNat) - d1.toNat := by
      have hvalLt : B + (U - qh1.toNat * d1.toNat) - d1.toNat < B := by omega
      have hsum : (B + (U - qh1.toNat * d1.toNat) - d1.toNat) + (qh1.toNat + 1) * d1.toNat =
          B + U := by rw [Nat.add_mul, Nat.one_mul]; omega
      have hmod1 : ((B + (U - qh1.toNat * d1.toNat) - d1.toNat) + (qh1.toNat + 1) * d1.toNat) % B =
          U % B := by rw [hsum, Nat.add_mod_left]
      have heq_mod : r0.toNat % B = (B + (U - qh1.toNat * d1.toNat) - d1.toNat) % B := by
        have hmEq : (r0.toNat + (qh1.toNat + 1) * d1.toNat) % B =
            ((B + (U - qh1.toNat * d1.toNat) - d1.toNat) + (qh1.toNat + 1) * d1.toNat) % B :=
          hr0_mod.trans hmod1.symm
        let k := (qh1.toNat + 1) * d1.toNat % B
        have ha1 : (r0.toNat + k) % B = ((B + (U - qh1.toNat * d1.toNat) - d1.toNat) + k) % B := by
          dsimp only [k]
          rw [Nat.add_mod r0.toNat, Nat.mod_mod, ← Nat.add_mod,
            Nat.add_mod (B + (U - qh1.toNat * d1.toNat) - d1.toNat), Nat.mod_mod, ← Nat.add_mod]
          exact hmEq
        have hkLt : k < B := Nat.mod_lt _ (by decide)
        rw [Nat.mod_eq_of_lt hr0Lt, Nat.mod_eq_of_lt hvalLt]
        exact nat_eq_of_add_mod_eq hr0Lt hvalLt hkLt ha1
      rwa [Nat.mod_eq_of_lt hr0Lt, Nat.mod_eq_of_lt hvalLt] at heq_mod
    -- Show ql < r0: B * (r0 - ql) = (B - d1) * (B - ql) + (B * U - T * d1) > 0!
    have hql_lt_r0 : ql.toNat < r0.toNat := by
      have hpos : 0 < (B - d1.toNat) * (B - ql.toNat) := Nat.mul_pos (by omega) (by omega)
      have hmulB : B * r0.toNat + B * d1.toNat =
          B * B + (B * U - T * d1.toNat) + ql.toNat * d1.toNat := by
        have h0 : r0.toNat + d1.toNat = B + (U - qh1.toNat * d1.toNat) := by omega
        have h1 := congrArg (B * ·) h0
        rw [Nat.mul_add, Nat.mul_add, hBU_sub, ← Nat.add_assoc] at h1
        exact h1
      have hexp : (B - d1.toNat) * (B - ql.toNat) + B * ql.toNat + d1.toNat * B =
          B * B + d1.toNat * ql.toNat := by
        have h1 : (B - d1.toNat) * (B - ql.toNat) + (B - d1.toNat) * ql.toNat =
            (B - d1.toNat) * B := by
          rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
        have h2 : (B - d1.toNat) * B + d1.toNat * B = B * B := by
          rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
        have h3 : (B - d1.toNat) * ql.toNat + d1.toNat * ql.toNat = B * ql.toNat := by
          rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
        omega
      have hltB : B * ql.toNat < B * r0.toNat := by
        have hcomm1 : d1.toNat * B = B * d1.toNat := Nat.mul_comm _ _
        have hcomm2 : d1.toNat * ql.toNat = ql.toNat * d1.toNat := Nat.mul_comm _ _
        omega
      exact Nat.lt_of_mul_lt_mul_left hltB
    have hultT : ql.ult r0 = true := by rw [BitVec.ult, decide_eq_true_eq]; exact hql_lt_r0
    have hqh3 : qh2 - 1#64 = qh1 := BitVec.add_sub_cancel qh1 1#64
    have hr1 : (r0 + d1).toNat = U - qh1.toNat * d1.toNat := by
      rw [BitVec.toNat_add, hr0_eq,
        show B + (U - qh1.toNat * d1.toNat) - d1.toNat + d1.toNat =
          B + (U - qh1.toNat * d1.toNat) by omega,
        Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    have huleF : d1.ule (r0 + d1) = false := by
      rw [BitVec.ule, decide_eq_false_iff_not, hr1]; omega
    simp only [hultT, ↓reduceIte, hqh3, huleF, Bool.false_eq_true]
    rw [hr1]
    exact ⟨Nat.add_sub_of_le hqh1_le, hrTrueLt⟩
  · -- Case B: (qh1 + 1) * d1 ≤ U, so qh1 + 1 ≤ U / d1 < B, hence qh1 + 1 < B (no wrap!)
    have hge1 : (qh1.toNat + 1) * d1.toNat ≤ U := by omega
    have hqh1_plus1_lt : qh1.toNat + 1 < B := by
      refine Classical.byContradiction fun hgeB => ?_
      have hm : B * d1.toNat ≤ (qh1.toNat + 1) * d1.toNat := Nat.mul_le_mul_right _ (by omega)
      rw [Nat.mul_comm B d1.toNat] at hm
      omega
    have hqh2_nat : qh2.toNat = qh1.toNat + 1 := by
      dsimp only [qh2]; rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
        Nat.mod_eq_of_lt hqh1_plus1_lt]
    -- Show r0 = U - (qh1 + 1) * d1 < B
    have hr0_eq : r0.toNat = U - (qh1.toNat + 1) * d1.toNat := by
      have hvalLt : U - (qh1.toNat + 1) * d1.toNat < B := by omega
      have hsum : (U - (qh1.toNat + 1) * d1.toNat) + (qh1.toNat + 1) * d1.toNat = U :=
        Nat.sub_add_cancel hge1
      have hmEq : (r0.toNat + (qh1.toNat + 1) * d1.toNat) % B =
          ((U - (qh1.toNat + 1) * d1.toNat) + (qh1.toNat + 1) * d1.toNat) % B := by
        rw [hsum]; exact hr0_mod
      let k := (qh1.toNat + 1) * d1.toNat % B
      have ha1 : (r0.toNat + k) % B = ((U - (qh1.toNat + 1) * d1.toNat) + k) % B := by
        dsimp only [k]
        rw [Nat.add_mod r0.toNat, Nat.mod_mod, ← Nat.add_mod,
          Nat.add_mod (U - (qh1.toNat + 1) * d1.toNat), Nat.mod_mod, ← Nat.add_mod]
        exact hmEq
      have hkLt : k < B := Nat.mod_lt _ (by decide)
      exact nat_eq_of_add_mod_eq hr0Lt hvalLt hkLt ha1
    -- Key Möller-Granlund lemma: if r0 + d1 ≥ B then r0 < ql!
    have hr0_add_d1_lt_of_gt : ql.toNat < r0.toNat → r0.toNat + d1.toNat < B := by
      intro hgt
      refine Classical.byContradiction fun hgeB => ?_
      have hgeB' : B ≤ r0.toNat + d1.toNat := by omega
      -- First: B * (r0 + d1) = (B * U - T * d1) + ql * d1
      have hB_rd : B * (r0.toNat + d1.toNat) = (B * U - T * d1.toNat) + ql.toNat * d1.toNat := by
        have h0 : r0.toNat + d1.toNat = U - qh1.toNat * d1.toNat := by
          have hge1' : qh1.toNat * d1.toNat + d1.toNat ≤ U := by
            rwa [Nat.add_mul, Nat.one_mul] at hge1
          rw [hr0_eq, Nat.add_mul, Nat.one_mul]; omega
        rw [h0]; exact hBU_sub
      -- From B * B ≤ B * (r0 + d1) ≤ (B^2 - B - d1*(B - d1)) + ql * d1, deduce B - d1 < ql!
      have hql_gt : B - d1.toNat < ql.toNat := by
        have hBB : B * B ≤ B * (r0.toNat + d1.toNat) := Nat.mul_le_mul_left B hgeB'
        have hd_mul : d1.toNat * (B - d1.toNat) < ql.toNat * d1.toNat := by omega
        rw [Nat.mul_comm ql.toNat d1.toNat] at hd_mul
        exact Nat.lt_of_mul_lt_mul_left hd_mul
      -- Now plug B - d1 < ql into B * r0 = (B * U - T * d1) + ql * d1 - B * d1 to get r0 < ql!
      have h1 : (B - d1.toNat) * (B - d1.toNat) ≤ ql.toNat * (B - d1.toNat) :=
        Nat.mul_le_mul_right _ (by omega)
      have h2 :
          d1.toNat * (B - d1.toNat) + (B - d1.toNat) * (B - d1.toNat) = B * (B - d1.toNat) := by
        rw [← Nat.add_mul, Nat.add_sub_of_le (by omega)]
      have h3 : B * (B - d1.toNat) + B * d1.toNat = B * B := by
        rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
      have h4 : ql.toNat * (B - d1.toNat) + ql.toNat * d1.toNat = ql.toNat * B := by
        rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
      have h5 : B * r0.toNat + B * d1.toNat = B * (r0.toNat + d1.toNat) :=
        (Nat.mul_add B r0.toNat d1.toNat).symm
      have h6 : ql.toNat * B = B * ql.toNat := Nat.mul_comm _ _
      have hltB : B * r0.toNat < B * ql.toNat := by omega
      have hlt : r0.toNat < ql.toNat := Nat.lt_of_mul_lt_mul_left hltB
      omega
    -- Now split on d1 ≤ r0 (q_true = qh1 + 2) vs r0 < d1 (q_true = qh1 + 1)
    by_cases hcaseB2 : d1.toNat ≤ r0.toNat
    · -- Subcase B2: r0 ≥ d1 ⇒ r0 + d1 ≥ 2*d1 ≥ B ⇒ ¬(ql < r0)!
      have hnot_gt : ¬ (ql.toNat < r0.toNat) := fun hgt => by
        have := hr0_add_d1_lt_of_gt hgt; omega
      have hultF : ql.ult r0 = false := by rw [BitVec.ult, decide_eq_false_iff_not]; exact hnot_gt
      have huleT : d1.ule r0 = true := by rw [BitVec.ule, decide_eq_true_eq]; exact hcaseB2
      -- Also r0 < 2 * d1 (since r0 < B ≤ 2 * d1)
      have hr0_lt_2d1 : r0.toNat < 2 * d1.toNat := by omega
      -- And qh2 + 1 < B (since (qh2 + 1) * d1 ≤ U < d1 * B)
      have hqh2_p1_lt : qh2.toNat + 1 < B := by
        refine Classical.byContradiction fun hgeB => ?_
        have hm : B * d1.toNat ≤ (qh2.toNat + 1) * d1.toNat := Nat.mul_le_mul_right _ (by omega)
        rw [hqh2_nat, Nat.add_mul, Nat.one_mul] at hm
        rw [Nat.mul_comm B d1.toNat] at hm
        omega
      have hqh4_nat : (qh2 + 1#64).toNat = qh1.toNat + 2 := by
        rw [BitVec.toNat_add, hqh2_nat, show (1#64 : BitVec 64).toNat = 1 from rfl,
          Nat.mod_eq_of_lt (by omega)]
      have hr2_nat : (r0 - d1).toNat = r0.toNat - d1.toNat :=
        BitVec.toNat_sub_of_le (BitVec.le_def.mpr hcaseB2)
      simp only [hultF, Bool.false_eq_true, ↓reduceIte, huleT]
      rw [hqh4_nat, hr2_nat, hr0_eq]
      refine ⟨?_, by omega⟩
      rw [show qh1.toNat + 2 = (qh1.toNat + 1) + 1 by omega, Nat.add_mul, Nat.one_mul]
      omega
    · -- Subcase B1: r0 < d1 (q_true = qh1 + 1)
      by_cases hgt : ql.toNat < r0.toNat
      · -- First if fires (decrements to qh1, adds d1 with NO overflow!),
        -- then second if restores qh1 + 1!
        have hsumLt : r0.toNat + d1.toNat < B := hr0_add_d1_lt_of_gt hgt
        have hultT : ql.ult r0 = true := by rw [BitVec.ult, decide_eq_true_eq]; exact hgt
        have hr1_nat : (r0 + d1).toNat = r0.toNat + d1.toNat := by
          rw [BitVec.toNat_add, Nat.mod_eq_of_lt hsumLt]
        have huleT : d1.ule (r0 + d1) = true := by
          rw [BitVec.ule, decide_eq_true_eq, hr1_nat]; omega
        have hqh_back : qh2 - 1#64 + 1#64 = qh2 := BitVec.sub_add_cancel qh2 1#64
        have hr_back : r0 + d1 - d1 = r0 := BitVec.add_sub_cancel r0 d1
        simp only [hultT, ↓reduceIte, huleT, hqh_back, hr_back]
        rw [hqh2_nat, hr0_eq]
        exact ⟨Nat.add_sub_of_le hge1, by omega⟩
      · -- Neither if fires -> returns (qh2, r0)
        have hultF : ql.ult r0 = false := by rw [BitVec.ult, decide_eq_false_iff_not]; exact hgt
        have huleF : d1.ule r0 = false := by rw [BitVec.ule, decide_eq_false_iff_not]; omega
        simp only [hultF, Bool.false_eq_true, ↓reduceIte, huleF]
        rw [hqh2_nat, hr0_eq]
        exact ⟨Nat.add_sub_of_le hge1, by omega⟩

/-! ## 4. Trial Quotient Bounds (`u1 ≥ d1` and `div21` + `d0` Refinement) -/

/-- When `u1 ≥ d1` (in fact `u1 = d1` since `U < B * D`), `qh = 2^64 - 1` satisfies
`U / D ≤ qh ≤ U / D + 1`. -/
public theorem trial_q_bounds_u1_ge {u1 d1 : BitVec 64} {U D nb : Nat}
    (hnb : 2 ≤ nb) (hd1 : 2 ^ 63 ≤ d1.toNat)
    (hD_lo : d1.toNat * 2 ^ (64 * (nb - 1)) ≤ D)
    (hD_hi : D < (d1.toNat + 1) * 2 ^ (64 * (nb - 1)))
    (hU_lo : u1.toNat * 2 ^ (64 * nb) ≤ U)
    (hU_hi : U < 2 ^ 64 * D)
    (hge : d1.toNat ≤ u1.toNat) :
    U / D ≤ 2 ^ 64 - 1 ∧ 2 ^ 64 - 1 ≤ U / D + 1 := by
  have hDpos : 0 < D := Nat.lt_of_lt_of_le (Nat.mul_pos (by omega) (Nat.two_pow_pos _)) hD_lo
  have hqLe : U / D ≤ 2 ^ 64 - 1 := by
    have hlt : U / D < 2 ^ 64 := (Nat.div_lt_iff_lt_mul hDpos).mpr hU_hi
    omega
  have hpow : 2 ^ (64 * nb) = 2 ^ 64 * 2 ^ (64 * (nb - 1)) := by
    rw [← Nat.pow_add]; congr 1; omega
  -- Show (2^64 - 2) * D < d1 * 2^(64*nb) ≤ u1 * 2^(64*nb) ≤ U
  have h1 : (2 ^ 64 - 2) * D < (2 ^ 64 - 2) * ((d1.toNat + 1) * 2 ^ (64 * (nb - 1))) :=
    Nat.mul_lt_mul_of_pos_left hD_hi (by decide)
  have h2 : (2 ^ 64 - 2) * (d1.toNat + 1) < d1.toNat * 2 ^ 64 := by
    rw [Nat.mul_add, Nat.mul_one, Nat.sub_mul]
    have hle : 2 * d1.toNat ≤ 2 ^ 64 * d1.toNat := Nat.mul_le_mul_right _ (by decide)
    have hcomm : 2 ^ 64 * d1.toNat = d1.toNat * 2 ^ 64 := Nat.mul_comm _ _
    omega
  have h3 : (2 ^ 64 - 2) * ((d1.toNat + 1) * 2 ^ (64 * (nb - 1))) <
      (d1.toNat * 2 ^ 64) * 2 ^ (64 * (nb - 1)) := by
    rw [← Nat.mul_assoc]
    exact Nat.mul_lt_mul_of_pos_right h2 (Nat.two_pow_pos _)
  have h4 : (d1.toNat * 2 ^ 64) * 2 ^ (64 * (nb - 1)) ≤ U := by
    rw [Nat.mul_assoc, ← hpow]
    exact Nat.le_trans (Nat.mul_le_mul_right _ hge) hU_lo
  have h5 : (2 ^ 64 - 2) * D ≤ U := Nat.le_of_lt (Nat.lt_of_lt_of_le (Nat.lt_trans h1 h3) h4)
  have hqGe : 2 ^ 64 - 2 ≤ U / D := (Nat.le_div_iff_mul_le hDpos).mpr h5
  exact ⟨hqLe, by omega⟩

private theorem d0_check_iff (qh d0 rh uNext : BitVec 64) :
    let pLo := qh * d0
    let pHi := BitVec.ofNat 64 (qh.toNat * d0.toNat / 2 ^ 64)
    (rh.ult pHi = true ∨ (pHi == rh) = true ∧ uNext.ult pLo = true) ↔
      rh.toNat * 2 ^ 64 + uNext.toNat < qh.toNat * d0.toNat := by
  dsimp only
  have hmul := bv64_umulw_nat qh d0
  have hloLt := (qh * d0).isLt; have huLt := uNext.isLt
  rw [BitVec.ult, BitVec.ult, decide_eq_true_eq, decide_eq_true_eq, beq_iff_eq, ← BitVec.toNat_inj]
  constructor
  · rintro (hgt | ⟨heq, hgt⟩)
    · have hm : (rh.toNat + 1) * 2 ^ 64 ≤
          (BitVec.ofNat 64 (qh.toNat * d0.toNat / 2 ^ 64)).toNat * 2 ^ 64 :=
        Nat.mul_le_mul_right _ hgt
      rw [Nat.add_mul, Nat.one_mul] at hm
      rw [Nat.mul_comm (2 ^ 64)] at hmul
      omega
    · rw [← hmul, heq, Nat.mul_comm (2 ^ 64)]; omega
  · intro hlt
    rw [← hmul, Nat.mul_comm (2 ^ 64)] at hlt
    by_cases h1 : rh.toNat < (BitVec.ofNat 64 (qh.toNat * d0.toNat / 2 ^ 64)).toNat
    · exact Or.inl h1
    · by_cases h2 : (BitVec.ofNat 64 (qh.toNat * d0.toNat / 2 ^ 64)).toNat = rh.toNat
      · exact Or.inr ⟨h2, by rw [h2] at hlt; omega⟩
      · have h3 : (BitVec.ofNat 64 (qh.toNat * d0.toNat / 2 ^ 64)).toNat + 1 ≤ rh.toNat := by omega
        have hm := Nat.mul_le_mul_right (2 ^ 64) h3
        rw [Nat.add_mul, Nat.one_mul] at hm
        omega

/-- Given `(qh0, rh0)` from `div21(u1, u0, d1, inv)` followed by the 2-step `d0` refinement,
the resulting trial quotient `qhFinal` satisfies `U / D ≤ qhFinal.toNat ≤ U / D + 1`. -/
public theorem trial_q_bounds_div21_d0 {u1 u0 uNext d1 d0 qh0 rh0 : BitVec 64}
    {U D nb : Nat}
    (hd1 : 2 ^ 63 ≤ d1.toNat)
    (hdiv21 :
      qh0.toNat * d1.toNat + rh0.toNat = u1.toNat * 2 ^ 64 + u0.toNat ∧ rh0.toNat < d1.toNat)
    (hD_lo : (d1.toNat * 2 ^ 64 + d0.toNat) * 2 ^ (64 * (nb - 2)) ≤ D)
    (hD_hi : D < (d1.toNat * 2 ^ 64 + d0.toNat + 1) * 2 ^ (64 * (nb - 2)))
    (hU_lo : ((u1.toNat * 2 ^ 64 + u0.toNat) * 2 ^ 64 + uNext.toNat) * 2 ^ (64 * (nb - 2)) ≤ U)
    (hU_hi :
      U < ((u1.toNat * 2 ^ 64 + u0.toNat) * 2 ^ 64 + uNext.toNat + 1) * 2 ^ (64 * (nb - 2))) :
    let cond1 := rh0.ult (BitVec.ofNat 64 (qh0.toNat * d0.toNat / 2 ^ 64)) ||
      ((BitVec.ofNat 64 (qh0.toNat * d0.toNat / 2 ^ 64) == rh0) && uNext.ult (qh0 * d0))
    let qh1 := qh0 - 1#64
    let rh2 := rh0 + d1
    let cond2 := rh2.ult (BitVec.ofNat 64 (qh1.toNat * d0.toNat / 2 ^ 64)) ||
      ((BitVec.ofNat 64 (qh1.toNat * d0.toNat / 2 ^ 64) == rh2) && uNext.ult (qh1 * d0))
    let qhFinal :=
      if cond1 then
        if d1.ule rh2 then (if cond2 then qh1 - 1#64 else qh1) else qh1
      else qh0
    U / D ≤ qhFinal.toNat ∧ qhFinal.toNat ≤ U / D + 1 := by
  dsimp only
  let B : Nat := 2 ^ 64
  let P : Nat := 2 ^ (64 * (nb - 2))
  have hPpos : 0 < P := Nat.two_pow_pos _
  have hDpos : 0 < D := Nat.lt_of_lt_of_le (Nat.mul_pos (by omega) hPpos) hD_lo
  -- Helper 1: whenever `q * d1 + r = u1*B + u0` and `q * d0 > r * B + uNext`,
  -- then `q * D > U` (so `q ≥ 1` and `q - 1 ≥ U / D`)
  have hdec_ok : ∀ q r : Nat, q * d1.toNat + r = u1.toNat * B + u0.toNat →
      r * B + uNext.toNat < q * d0.toNat → 0 < q ∧ U / D ≤ q - 1 := by
    intro q r hqr hgt
    have hqPos : 0 < q := by
      rcases Nat.eq_zero_or_pos q with rfl | hqPos
      · rw [Nat.zero_mul] at hgt; omega
      · exact hqPos
    have hqD : U < q * D := by
      have h1 : q * ((d1.toNat * B + d0.toNat) * P) ≤ q * D := Nat.mul_le_mul_left q hD_lo
      have h2 : ((u1.toNat * B + u0.toNat) * B + uNext.toNat + 1) * P ≤
          q * ((d1.toNat * B + d0.toNat) * P) := by
        rw [← Nat.mul_assoc]
        apply Nat.mul_le_mul_right P
        rw [Nat.mul_add, ← Nat.mul_assoc, ← hqr, Nat.add_mul]
        omega
      exact Nat.lt_of_lt_of_le hU_hi (Nat.le_trans h2 h1)
    have hdivLt : U / D < q := (Nat.div_lt_iff_lt_mul hDpos).mpr hqD
    exact ⟨hqPos, by omega⟩
  -- Helper 2: whenever `q * d1 + r = u1*B + u0`, `q * d0 ≤ r * B + uNext`, and `q < B`,
  -- then `q ≤ U / D + 1`
  have hub_ok : ∀ q r : Nat, q < B → q * d1.toNat + r = u1.toNat * B + u0.toNat →
      q * d0.toNat ≤ r * B + uNext.toNat → q ≤ U / D + 1 := by
    intro q r hqLt hqr hle
    have hqD_lt : q * D < U + D := by
      by_cases hq0 : q = 0
      · rw [hq0, Nat.zero_mul]; omega
      · have h1 : q * D < q * ((d1.toNat * B + d0.toNat + 1) * P) :=
          Nat.mul_lt_mul_of_pos_left hD_hi (by omega)
        have h2 : q * (d1.toNat * B + d0.toNat + 1) ≤
            (u1.toNat * B + u0.toNat) * B + uNext.toNat + q := by
          rw [Nat.mul_add, Nat.mul_one, Nat.mul_add, ← Nat.mul_assoc, ← hqr, Nat.add_mul]
          omega
        have h3 : q * ((d1.toNat * B + d0.toNat + 1) * P) ≤
            ((u1.toNat * B + u0.toNat) * B + uNext.toNat) * P + q * P := by
          rw [← Nat.mul_assoc, ← Nat.add_mul]
          exact Nat.mul_le_mul_right P h2
        have hqP_le_D : q * P ≤ D := by
          have hqLe : q ≤ d1.toNat * B + d0.toNat := by
            have h1' : 2 ^ 63 * B ≤ d1.toNat * B := Nat.mul_le_mul_right B hd1
            have h2' : B ≤ 2 ^ 63 * B := by decide
            omega
          exact Nat.le_trans (Nat.mul_le_mul_right P hqLe) hD_lo
        have hU_lo' : ((u1.toNat * B + u0.toNat) * B + uNext.toNat) * P ≤ U := hU_lo
        omega
    have hdivGe : q - 1 ≤ U / D := by
      by_cases hq0 : q = 0
      · rw [hq0]; exact Nat.zero_le _
      · refine (Nat.le_div_iff_mul_le hDpos).mpr ?_
        have hgeD : D ≤ q * D := Nat.le_mul_of_pos_left D (by omega)
        rw [Nat.sub_mul, Nat.one_mul]; omega
    omega
  -- Initial lower bound: U / D ≤ qh0.toNat
  have hlb0 : U / D ≤ qh0.toNat := by
    have h1 : (u1.toNat * B + u0.toNat + 1) ≤ (qh0.toNat + 1) * d1.toNat := by
      rw [← hdiv21.1, Nat.add_mul, Nat.one_mul]; omega
    have h2 : ((u1.toNat * B + u0.toNat) * B + uNext.toNat + 1) ≤
        (qh0.toNat + 1) * (d1.toNat * B + d0.toNat) := by
      have huLt : uNext.toNat < B := uNext.isLt
      have h3 : (u1.toNat * B + u0.toNat + 1) * B ≤ (qh0.toNat + 1) * d1.toNat * B :=
        Nat.mul_le_mul_right B h1
      have hstep : (u1.toNat * B + u0.toNat) * B + uNext.toNat + 1 ≤
          (u1.toNat * B + u0.toNat) * B + B := by
        rw [Nat.add_assoc]; exact Nat.add_le_add_left huLt _
      rw [Nat.add_mul, Nat.one_mul] at h3
      rw [Nat.mul_add, ← Nat.mul_assoc]
      exact Nat.le_trans (Nat.le_trans hstep h3) (Nat.le_add_right _ _)
    have h3 : U < (qh0.toNat + 1) * D := by
      have h4 := Nat.mul_le_mul_right P h2
      rw [Nat.mul_assoc] at h4
      have h5 := Nat.mul_le_mul_left (qh0.toNat + 1) hD_lo
      exact Nat.lt_of_lt_of_le hU_hi (Nat.le_trans h4 h5)
    have h4 : U / D < qh0.toNat + 1 :=
      (Nat.div_lt_iff_lt_mul hDpos).mpr h3
    omega
  have hcond1_iff :
      (rh0.ult (BitVec.ofNat 64 (qh0.toNat * d0.toNat / 2 ^ 64)) ||
        ((BitVec.ofNat 64 (qh0.toNat * d0.toNat / 2 ^ 64) == rh0) && uNext.ult (qh0 * d0))) = true ↔
        rh0.toNat * B + uNext.toNat < qh0.toNat * d0.toNat := by
    rw [Bool.or_eq_true, Bool.and_eq_true]
    exact d0_check_iff qh0 d0 rh0 uNext
  by_cases hc1 :
      (rh0.ult (BitVec.ofNat 64 (qh0.toNat * d0.toNat / 2 ^ 64)) ||
        ((BitVec.ofNat 64 (qh0.toNat * d0.toNat / 2 ^ 64) == rh0) && uNext.ult (qh0 * d0))) = true
  · simp only [hc1, ↓reduceIte]
    have hgt1 := hcond1_iff.mp hc1
    have ⟨hq0Pos, hlb1⟩ := hdec_ok qh0.toNat rh0.toNat hdiv21.1 hgt1
    have hqh1_nat : (qh0 - 1#64).toNat = qh0.toNat - 1 :=
      BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by change 1 ≤ qh0.toNat; omega))
    have hqr1 : (qh0 - 1#64).toNat * d1.toNat + (rh0.toNat + d1.toNat) =
        u1.toNat * B + u0.toNat := by
      rw [hqh1_nat, Nat.sub_mul, Nat.one_mul]
      have hgeD : d1.toNat ≤ qh0.toNat * d1.toNat := Nat.le_mul_of_pos_left _ hq0Pos
      omega
    by_cases hwrap : d1.ule (rh0 + d1) = true
    · simp only [hwrap, ↓reduceIte]
      have hrh2_noWrap : rh0.toNat + d1.toNat < B := by
        rw [BitVec.ule, decide_eq_true_eq, BitVec.toNat_add] at hwrap
        refine Classical.byContradiction fun hgeB => ?_
        have hmod : (rh0.toNat + d1.toNat) % B = rh0.toNat + d1.toNat - B := by
          rw [Nat.mod_eq_sub_mod (by omega),
            Nat.mod_eq_of_lt (by have := rh0.isLt; have := d1.isLt; omega)]
        rw [hmod] at hwrap; have := rh0.isLt; omega
      have hrh2_nat : (rh0 + d1).toNat = rh0.toNat + d1.toNat := by
        rw [BitVec.toNat_add, Nat.mod_eq_of_lt hrh2_noWrap]
      have hcond2_iff :
          ((rh0 + d1).ult (BitVec.ofNat 64 ((qh0 - 1#64).toNat * d0.toNat / 2 ^ 64)) ||
            ((BitVec.ofNat 64 ((qh0 - 1#64).toNat * d0.toNat / 2 ^ 64) == rh0 + d1) &&
              uNext.ult ((qh0 - 1#64) * d0))) = true ↔
            (rh0 + d1).toNat * B + uNext.toNat < (qh0 - 1#64).toNat * d0.toNat := by
        rw [Bool.or_eq_true, Bool.and_eq_true]
        exact d0_check_iff (qh0 - 1#64) d0 (rh0 + d1) uNext
      by_cases hc2 :
          ((rh0 + d1).ult (BitVec.ofNat 64 ((qh0 - 1#64).toNat * d0.toNat / 2 ^ 64)) ||
            ((BitVec.ofNat 64 ((qh0 - 1#64).toNat * d0.toNat / 2 ^ 64) == rh0 + d1) &&
              uNext.ult ((qh0 - 1#64) * d0))) = true
      · simp only [hc2, ↓reduceIte]
        have hgt2 := hcond2_iff.mp hc2
        rw [hrh2_nat] at hgt2
        have ⟨hq1Pos, hlb2⟩ := hdec_ok (qh0 - 1#64).toNat (rh0.toNat + d1.toNat) hqr1 hgt2
        have hqh2_nat : (qh0 - 1#64 - 1#64).toNat = (qh0 - 1#64).toNat - 1 :=
          BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by change 1 ≤ (qh0 - 1#64).toNat; omega))
        have hqr2 : (qh0 - 1#64 - 1#64).toNat * d1.toNat + (rh0.toNat + 2 * d1.toNat) =
            u1.toNat * B + u0.toNat := by
          rw [hqh2_nat, Nat.sub_mul, Nat.one_mul]
          have hgeD : d1.toNat ≤ (qh0 - 1#64).toNat * d1.toNat := Nat.le_mul_of_pos_left _ hq1Pos
          omega
        -- 2 * d1 ≥ B ⇒ (rh0 + 2*d1) * B ≥ B^2 > (qh0 - 2) * d0!
        have hle2 :
            (qh0 - 1#64 - 1#64).toNat * d0.toNat ≤
              (rh0.toNat + 2 * d1.toNat) * B + uNext.toNat := by
          have hprod : (qh0 - 1#64 - 1#64).toNat * d0.toNat < B * B :=
            Nat.mul_lt_mul'' (qh0 - 1#64 - 1#64).isLt d0.isLt
          have hgeBB : B * B ≤ (rh0.toNat + 2 * d1.toNat) * B :=
            Nat.mul_le_mul_right B (by omega)
          omega
        exact ⟨by rw [hqh2_nat]; exact hlb2,
          hub_ok (qh0 - 1#64 - 1#64).toNat (rh0.toNat + 2 * d1.toNat)
            (qh0 - 1#64 - 1#64).isLt hqr2 hle2⟩
      · simp only [hc2, Bool.false_eq_true, ↓reduceIte]
        have hle1 : (qh0 - 1#64).toNat * d0.toNat ≤ (rh0.toNat + d1.toNat) * B + uNext.toNat := by
          rw [← hrh2_nat]
          exact Classical.byContradiction fun hgt => hc2 (hcond2_iff.mpr (Nat.lt_of_not_le hgt))
        exact ⟨by rw [hqh1_nat]; exact hlb1,
          hub_ok (qh0 - 1#64).toNat (rh0.toNat + d1.toNat) (qh0 - 1#64).isLt hqr1 hle1⟩
    · -- rh0 + d1 wrapped (≥ B), so (rh0 + d1) * B ≥ B^2 > qh1 * d0 automatically!
      simp only [hwrap, Bool.false_eq_true, ↓reduceIte]
      have hrh2_geB : B ≤ rh0.toNat + d1.toNat := by
        rw [BitVec.ule, decide_eq_true_eq, BitVec.toNat_add] at hwrap
        refine Classical.byContradiction fun hltB => ?_
        rw [Nat.mod_eq_of_lt (by omega)] at hwrap; omega
      have hle1 : (qh0 - 1#64).toNat * d0.toNat ≤ (rh0.toNat + d1.toNat) * B + uNext.toNat := by
        have hprod : (qh0 - 1#64).toNat * d0.toNat < B * B :=
          Nat.mul_lt_mul'' (qh0 - 1#64).isLt d0.isLt
        have hgeBB : B * B ≤ (rh0.toNat + d1.toNat) * B := Nat.mul_le_mul_right B hrh2_geB
        omega
      exact ⟨by rw [hqh1_nat]; exact hlb1,
        hub_ok (qh0 - 1#64).toNat (rh0.toNat + d1.toNat) (qh0 - 1#64).isLt hqr1 hle1⟩
  · simp only [hc1, Bool.false_eq_true, ↓reduceIte]
    have hle0 : qh0.toNat * d0.toNat ≤ rh0.toNat * B + uNext.toNat := by
      exact Classical.byContradiction fun hgt => hc1 (hcond1_iff.mpr (Nat.lt_of_not_le hgt))
    exact ⟨hlb0, hub_ok qh0.toNat rh0.toNat qh0.isLt hdiv21.1 hle0⟩

/-! ## 5. Split-Chain 4-Limb & 1-Limb `submul_1` Identities & Post-Step Exactness -/

/-- Exact 1-limb `submul_1` step matching the tail loop of `bn_divmod`. -/
public theorem submul1_step1_nat (ri qh borrow oi : BitVec 64) :
    let lo := ri * qh
    let hi := BitVec.ofNat 64 (ri.toNat * qh.toNat / 2 ^ 64)
    let t0 := lo + borrow + BitVec.ofNat 64 false.toNat
    let c := decide (2 ^ 64 ≤ lo.toNat + borrow.toNat + false.toNat)
    let o0 := oi - t0 - BitVec.ofNat 64 false.toNat
    let br := decide (oi.toNat < t0.toNat + false.toNat)
    let b1 := hi + 0#64 + BitVec.ofNat 64 c.toNat
    let b2 := b1 + 0#64 + BitVec.ofNat 64 br.toNat
    o0.toNat + ri.toNat * qh.toNat + borrow.toNat = oi.toNat + 2 ^ 64 * b2.toNat := by
  dsimp only
  have hmul := bv64_umulw_nat ri qh
  have hc := bv64_addc_eq (ri * qh) borrow false
  have hbr := bv64_subb_eq oi (ri * qh + borrow + BitVec.ofNat 64 false.toNat) false
  have hri := ri.isLt; have hqh := qh.isLt; have hbw := borrow.isLt; have hoi := oi.isLt
  let c := decide (2 ^ 64 ≤ (ri * qh).toNat + borrow.toNat + false.toNat)
  let t0 := ri * qh + borrow + BitVec.ofNat 64 false.toNat
  let br := decide (oi.toNat < t0.toNat + false.toNat)
  let hi := BitVec.ofNat 64 (ri.toNat * qh.toNat / 2 ^ 64)
  let o0 := oi - t0 - BitVec.ofNat 64 false.toNat
  have hc' : c.toNat * 2 ^ 64 + t0.toNat = (ri * qh).toNat + borrow.toNat := by
    change c.toNat * 2 ^ 64 + t0.toNat = (ri * qh).toNat + borrow.toNat + false.toNat
    exact hc
  have hbr' : o0.toNat + t0.toNat = oi.toNat + br.toNat * 2 ^ 64 := by
    change o0.toNat + t0.toNat + false.toNat = oi.toNat + br.toNat * 2 ^ 64
    exact hbr
  have hsum : o0.toNat + ri.toNat * qh.toNat + borrow.toNat =
      oi.toNat + 2 ^ 64 * (hi.toNat + c.toNat + br.toNat) := by
    change (ri * qh).toNat + 2 ^ 64 * hi.toNat = ri.toNat * qh.toNat at hmul
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_comm (2 ^ 64) c.toNat, Nat.mul_comm (2 ^ 64) br.toNat]
    omega
  -- Prove hi + c + br < 2^64 (no overflow in b1 or b2!)
  have hprod_le : ri.toNat * qh.toNat ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1) :=
    Nat.mul_le_mul (by omega) (by omega)
  have hmax : (2 ^ 64 - 1) * (2 ^ 64 - 1) = 2 ^ 128 - 2 * 2 ^ 64 + 1 := by decide
  have hbound : hi.toNat + c.toNat + br.toNat < 2 ^ 64 := by
    refine Classical.byContradiction fun hge => ?_
    have h1 : 2 ^ 64 * 2 ^ 64 ≤ 2 ^ 64 * (hi.toNat + c.toNat + br.toNat) :=
      Nat.mul_le_mul_left _ (by omega)
    have h2 : 2 ^ 64 * 2 ^ 64 = 2 ^ 128 := by decide
    have ho0Lt := o0.isLt
    omega
  have hb1 : (hi + 0#64 + BitVec.ofNat 64 c.toNat).toNat = hi.toNat + c.toNat := by
    rw [BitVec.add_zero, BitVec.toNat_add, bv64_bool_toNat, Nat.mod_eq_of_lt (by omega)]
  have hb2 : (hi + 0#64 + BitVec.ofNat 64 c.toNat + 0#64 + BitVec.ofNat 64 br.toNat).toNat =
      hi.toNat + c.toNat + br.toNat := by
    rw [BitVec.add_zero, BitVec.toNat_add, hb1, bv64_bool_toNat, Nat.mod_eq_of_lt hbound]
  rw [hb2]; exact hsum

/-- Exact 4-limb split-chain `submul_1` step matching the 4×-unrolled loop of `bn_divmod`. -/
public theorem submul1_step4_nat (r0 r1 r2 r3 qh borrow q0 q1 q2 q3 : BitVec 64) :
    let l0 := r0 * qh; let h0 := BitVec.ofNat 64 (r0.toNat * qh.toNat / 2 ^ 64)
    let t0 := l0 + borrow + BitVec.ofNat 64 false.toNat
    let c0 := decide (2 ^ 64 ≤ l0.toNat + borrow.toNat + false.toNat)
    let l1 := r1 * qh; let h1 := BitVec.ofNat 64 (r1.toNat * qh.toNat / 2 ^ 64)
    let t1 := l1 + h0 + BitVec.ofNat 64 c0.toNat
    let c1 := decide (2 ^ 64 ≤ l1.toNat + h0.toNat + c0.toNat)
    let l2 := r2 * qh; let h2 := BitVec.ofNat 64 (r2.toNat * qh.toNat / 2 ^ 64)
    let t2 := l2 + h1 + BitVec.ofNat 64 c1.toNat
    let c2 := decide (2 ^ 64 ≤ l2.toNat + h1.toNat + c1.toNat)
    let l3 := r3 * qh; let h3 := BitVec.ofNat 64 (r3.toNat * qh.toNat / 2 ^ 64)
    let t3 := l3 + h2 + BitVec.ofNat 64 c2.toNat
    let c3 := decide (2 ^ 64 ≤ l3.toNat + h2.toNat + c2.toNat)
    let b1 := h3 + 0#64 + BitVec.ofNat 64 c3.toNat
    let o0 := q0 - t0 - BitVec.ofNat 64 false.toNat
    let br0 := decide (q0.toNat < t0.toNat + false.toNat)
    let o1 := q1 - t1 - BitVec.ofNat 64 br0.toNat
    let br1 := decide (q1.toNat < t1.toNat + br0.toNat)
    let o2 := q2 - t2 - BitVec.ofNat 64 br1.toNat
    let br2 := decide (q2.toNat < t2.toNat + br1.toNat)
    let o3 := q3 - t3 - BitVec.ofNat 64 br2.toNat
    let br3 := decide (q3.toNat < t3.toNat + br2.toNat)
    let b2 := b1 + 0#64 + BitVec.ofNat 64 br3.toNat
    limbsVal [o0, o1, o2, o3] + qh.toNat * limbsVal [r0, r1, r2, r3] + borrow.toNat =
      limbsVal [q0, q1, q2, q3] + 2 ^ (64 * 4) * b2.toNat := by
  dsimp only
  let B : Nat := 2 ^ 64
  have hB4 : 2 ^ (64 * 4) = B * B * B * B := by decide
  have hm0 := bv64_umulw_nat r0 qh; have hm1 := bv64_umulw_nat r1 qh
  have hm2 := bv64_umulw_nat r2 qh; have hm3 := bv64_umulw_nat r3 qh
  let l0 := r0 * qh; let h0 := BitVec.ofNat 64 (r0.toNat * qh.toNat / 2 ^ 64)
  let t0 := l0 + borrow + BitVec.ofNat 64 false.toNat
  let c0 := decide (2 ^ 64 ≤ l0.toNat + borrow.toNat + false.toNat)
  let l1 := r1 * qh; let h1 := BitVec.ofNat 64 (r1.toNat * qh.toNat / 2 ^ 64)
  let t1 := l1 + h0 + BitVec.ofNat 64 c0.toNat
  let c1 := decide (2 ^ 64 ≤ l1.toNat + h0.toNat + c0.toNat)
  let l2 := r2 * qh; let h2 := BitVec.ofNat 64 (r2.toNat * qh.toNat / 2 ^ 64)
  let t2 := l2 + h1 + BitVec.ofNat 64 c1.toNat
  let c2 := decide (2 ^ 64 ≤ l2.toNat + h1.toNat + c1.toNat)
  let l3 := r3 * qh; let h3 := BitVec.ofNat 64 (r3.toNat * qh.toNat / 2 ^ 64)
  let t3 := l3 + h2 + BitVec.ofNat 64 c2.toNat
  let c3 := decide (2 ^ 64 ≤ l3.toNat + h2.toNat + c2.toNat)
  let o0 := q0 - t0 - BitVec.ofNat 64 false.toNat
  let br0 := decide (q0.toNat < t0.toNat + false.toNat)
  let o1 := q1 - t1 - BitVec.ofNat 64 br0.toNat
  let br1 := decide (q1.toNat < t1.toNat + br0.toNat)
  let o2 := q2 - t2 - BitVec.ofNat 64 br1.toNat
  let br2 := decide (q2.toNat < t2.toNat + br1.toNat)
  let o3 := q3 - t3 - BitVec.ofNat 64 br2.toNat
  let br3 := decide (q3.toNat < t3.toNat + br2.toNat)
  have ha0 := bv64_addc_eq l0 borrow false
  have ha1 := bv64_addc_eq l1 h0 c0
  have ha2 := bv64_addc_eq l2 h1 c1
  have ha3 := bv64_addc_eq l3 h2 c2
  have hs0 := bv64_subb_eq q0 t0 false
  have hs1 := bv64_subb_eq q1 t1 br0
  have hs2 := bv64_subb_eq q2 t2 br1
  have hs3 := bv64_subb_eq q3 t3 br2
  have ha0' : c0.toNat * 2 ^ 64 + t0.toNat = l0.toNat + borrow.toNat := by
    change c0.toNat * 2 ^ 64 + t0.toNat = l0.toNat + borrow.toNat + false.toNat
    exact ha0
  have hs0' : o0.toNat + t0.toNat = q0.toNat + br0.toNat * 2 ^ 64 := by
    change o0.toNat + t0.toNat + false.toNat = q0.toNat + br0.toNat * 2 ^ 64
    exact hs0
  -- Chain 1: `limbsVal [t0, t1, t2, t3] + B^4 * (h3 + c3) = qh * limbsVal [r0..r3] + borrow`
  have hch1 : limbsVal [t0, t1, t2, t3] + 2 ^ (64 * 4) * (h3.toNat + c3.toNat) =
      qh.toNat * limbsVal [r0, r1, r2, r3] + borrow.toNat := by
    simp only [limbsVal_cons, limbsVal_nil, Nat.mul_zero, Nat.add_zero]
    have hpow4 : (2 ^ (64 * 4) : Nat) = 2 ^ 64 * (2 ^ 64 * (2 ^ 64 * 2 ^ 64)) := by decide
    rw [hpow4]
    have ha1' := congrArg (2 ^ 64 * ·) ha1
    have ha2' := congrArg (2 ^ 64 * 2 ^ 64 * ·) ha2
    have ha3' := congrArg (2 ^ 64 * 2 ^ 64 * 2 ^ 64 * ·) ha3
    have hm1' := congrArg (2 ^ 64 * ·) hm1
    have hm2' := congrArg (2 ^ 64 * 2 ^ 64 * ·) hm2
    have hm3' := congrArg (2 ^ 64 * 2 ^ 64 * 2 ^ 64 * ·) hm3
    simp only [Nat.mul_add, ← Nat.mul_assoc] at ha1' ha2' ha3' hm1' hm2' hm3' ⊢
    change 2 ^ 64 * c1.toNat * 2 ^ 64 + 2 ^ 64 * t1.toNat =
      2 ^ 64 * l1.toNat + 2 ^ 64 * h0.toNat + 2 ^ 64 * c0.toNat at ha1'
    change 2 ^ 64 * 2 ^ 64 * c2.toNat * 2 ^ 64 + 2 ^ 64 * 2 ^ 64 * t2.toNat =
      2 ^ 64 * 2 ^ 64 * l2.toNat + 2 ^ 64 * 2 ^ 64 * h1.toNat + 2 ^ 64 * 2 ^ 64 * c1.toNat at ha2'
    change 2 ^ 64 * 2 ^ 64 * 2 ^ 64 * c3.toNat * 2 ^ 64 + 2 ^ 64 * 2 ^ 64 * 2 ^ 64 * t3.toNat =
      2 ^ 64 * 2 ^ 64 * 2 ^ 64 * l3.toNat + 2 ^ 64 * 2 ^ 64 * 2 ^ 64 * h2.toNat +
        2 ^ 64 * 2 ^ 64 * 2 ^ 64 * c2.toNat at ha3'
    change l0.toNat + 2 ^ 64 * h0.toNat = r0.toNat * qh.toNat at hm0
    change 2 ^ 64 * l1.toNat + 2 ^ 64 * 2 ^ 64 * h1.toNat = 2 ^ 64 * r1.toNat * qh.toNat at hm1'
    change 2 ^ 64 * 2 ^ 64 * l2.toNat + 2 ^ 64 * 2 ^ 64 * 2 ^ 64 * h2.toNat =
      2 ^ 64 * 2 ^ 64 * r2.toNat * qh.toNat at hm2'
    change 2 ^ 64 * 2 ^ 64 * 2 ^ 64 * l3.toNat + 2 ^ 64 * 2 ^ 64 * 2 ^ 64 * 2 ^ 64 * h3.toNat =
      2 ^ 64 * 2 ^ 64 * 2 ^ 64 * r3.toNat * qh.toNat at hm3'
    have hq0m : qh.toNat * r0.toNat = r0.toNat * qh.toNat := Nat.mul_comm _ _
    have hq1m : qh.toNat * 2 ^ 64 * r1.toNat = 2 ^ 64 * r1.toNat * qh.toNat := by ac_rfl
    have hq2m :
        qh.toNat * 2 ^ 64 * 2 ^ 64 * r2.toNat = 2 ^ 64 * 2 ^ 64 * r2.toNat * qh.toNat := by ac_rfl
    have hq3m : qh.toNat * 2 ^ 64 * 2 ^ 64 * 2 ^ 64 * r3.toNat =
        2 ^ 64 * 2 ^ 64 * 2 ^ 64 * r3.toNat * qh.toNat := by ac_rfl
    have hc0m : 2 ^ 64 * c0.toNat = c0.toNat * 2 ^ 64 := Nat.mul_comm _ _
    have hc1m : 2 ^ 64 * c1.toNat * 2 ^ 64 = 2 ^ 64 * 2 ^ 64 * c1.toNat := by ac_rfl
    have hc2m :
        2 ^ 64 * 2 ^ 64 * c2.toNat * 2 ^ 64 = 2 ^ 64 * 2 ^ 64 * 2 ^ 64 * c2.toNat := by ac_rfl
    have hc3m : 2 ^ 64 * 2 ^ 64 * 2 ^ 64 * c3.toNat * 2 ^ 64 =
        2 ^ 64 * 2 ^ 64 * 2 ^ 64 * 2 ^ 64 * c3.toNat := by ac_rfl
    omega
  -- Chain 2: `limbsVal [o0..o3] + limbsVal [t0..t3] = limbsVal [q0..q3] + B^4 * br3`
  have hch2 : limbsVal [o0, o1, o2, o3] + limbsVal [t0, t1, t2, t3] =
      limbsVal [q0, q1, q2, q3] + 2 ^ (64 * 4) * br3.toNat := by
    simp only [limbsVal_cons, limbsVal_nil, Nat.mul_zero, Nat.add_zero]
    have hpow4 : (2 ^ (64 * 4) : Nat) = 2 ^ 64 * (2 ^ 64 * (2 ^ 64 * 2 ^ 64)) := by decide
    rw [hpow4]
    have hs1' := congrArg (2 ^ 64 * ·) hs1
    have hs2' := congrArg (2 ^ 64 * 2 ^ 64 * ·) hs2
    have hs3' := congrArg (2 ^ 64 * 2 ^ 64 * 2 ^ 64 * ·) hs3
    simp only [Nat.mul_add, ← Nat.mul_assoc] at hs1' hs2' hs3' ⊢
    change 2 ^ 64 * o1.toNat + 2 ^ 64 * t1.toNat + 2 ^ 64 * br0.toNat =
      2 ^ 64 * q1.toNat + 2 ^ 64 * br1.toNat * 2 ^ 64 at hs1'
    change 2 ^ 64 * 2 ^ 64 * o2.toNat + 2 ^ 64 * 2 ^ 64 * t2.toNat + 2 ^ 64 * 2 ^ 64 * br1.toNat =
      2 ^ 64 * 2 ^ 64 * q2.toNat + 2 ^ 64 * 2 ^ 64 * br2.toNat * 2 ^ 64 at hs2'
    change 2 ^ 64 * 2 ^ 64 * 2 ^ 64 * o3.toNat + 2 ^ 64 * 2 ^ 64 * 2 ^ 64 * t3.toNat +
      2 ^ 64 * 2 ^ 64 * 2 ^ 64 * br2.toNat =
      2 ^ 64 * 2 ^ 64 * 2 ^ 64 * q3.toNat + 2 ^ 64 * 2 ^ 64 * 2 ^ 64 * br3.toNat * 2 ^ 64 at hs3'
    have hb0 : 2 ^ 64 * br0.toNat = br0.toNat * 2 ^ 64 := Nat.mul_comm _ _
    have hb1 : 2 ^ 64 * br1.toNat * 2 ^ 64 = 2 ^ 64 * 2 ^ 64 * br1.toNat := by ac_rfl
    have hb2 :
        2 ^ 64 * 2 ^ 64 * br2.toNat * 2 ^ 64 = 2 ^ 64 * 2 ^ 64 * 2 ^ 64 * br2.toNat := by ac_rfl
    have hb3 : 2 ^ 64 * 2 ^ 64 * 2 ^ 64 * br3.toNat * 2 ^ 64 =
        2 ^ 64 * 2 ^ 64 * 2 ^ 64 * 2 ^ 64 * br3.toNat := by ac_rfl
    omega
  have hcomb : limbsVal [o0, o1, o2, o3] + qh.toNat * limbsVal [r0, r1, r2, r3] + borrow.toNat =
      limbsVal [q0, q1, q2, q3] + 2 ^ (64 * 4) * (h3.toNat + c3.toNat + br3.toNat) := by
    rw [Nat.mul_add]; omega
  -- Bound h3 + c3 + br3 < 2^64 (zero overflow in b1 or b2!)
  have hbound : h3.toNat + c3.toNat + br3.toNat < 2 ^ 64 := by
    have hrLt : limbsVal [r0, r1, r2, r3] < 2 ^ (64 * 4) := by
      simpa using limbsVal_lt_pow [r0, r1, r2, r3]
    have hoLt : limbsVal [o0, o1, o2, o3] < 2 ^ (64 * 4) := by
      simpa using limbsVal_lt_pow [o0, o1, o2, o3]
    have hqhLt := qh.isLt; have hbwLt := borrow.isLt
    have hmulLe : qh.toNat * limbsVal [r0, r1, r2, r3] ≤ (2 ^ 64 - 1) * (2 ^ (64 * 4) - 1) :=
      Nat.mul_le_mul (by omega) (by omega)
    have hmax : (2 ^ 64 - 1) * (2 ^ (64 * 4) - 1) + (2 ^ 64 - 1) + (2 ^ (64 * 4) - 1) <
        2 ^ (64 * 4) * 2 ^ 64 := by decide
    refine Classical.byContradiction fun hge => ?_
    have hbig : 2 ^ (64 * 4) * 2 ^ 64 ≤ 2 ^ (64 * 4) * (h3.toNat + c3.toNat + br3.toNat) :=
      Nat.mul_le_mul_left _ (by omega)
    omega
  have hb1 : (h3 + 0#64 + BitVec.ofNat 64 c3.toNat).toNat = h3.toNat + c3.toNat := by
    rw [BitVec.add_zero, BitVec.toNat_add, bv64_bool_toNat, Nat.mod_eq_of_lt (by omega)]
  have hb2 : (h3 + 0#64 + BitVec.ofNat 64 c3.toNat + 0#64 + BitVec.ofNat 64 br3.toNat).toNat =
      h3.toNat + c3.toNat + br3.toNat := by
    rw [BitVec.add_zero, BitVec.toNat_add, hb1, bv64_bool_toNat, Nat.mod_eq_of_lt hbound]
  rw [hb2]; exact hcomb

/-- Exact post-step correctness of `submul_1` + conditional `add_in_place`
when `U / D ≤ qh ≤ U / D + 1`. -/
public theorem divmod_qstep_exact {u1 qh borrow : BitVec 64}
    {U_lo U_new U_add D nb : Nat} {cy : Bool}
    (hDpos : 0 < D) (hDlt : D < 2 ^ (64 * nb))
    (hUnew_lt : U_new < 2 ^ (64 * nb))
    (hUadd_lt : U_add < 2 ^ (64 * nb))
    (hqBounds : (u1.toNat * 2 ^ (64 * nb) + U_lo) / D ≤ qh.toNat ∧
                qh.toNat ≤ (u1.toNat * 2 ^ (64 * nb) + U_lo) / D + 1)
    (hsub : U_new + qh.toNat * D = U_lo + 2 ^ (64 * nb) * borrow.toNat)
    (hadd : U_add + (if cy then 1 else 0) * 2 ^ (64 * nb) = U_new + D) :
    let U := u1.toNat * 2 ^ (64 * nb) + U_lo
    (u1.ult borrow = true →
      (qh - 1#64).toNat = U / D ∧ U_add = U % D ∧ U_add < D) ∧
    (u1.ult borrow = false →
      qh.toNat = U / D ∧ U_new = U % D ∧ U_new < D) := by
  dsimp only
  generalize hUdef : u1.toNat * 2 ^ (64 * nb) + U_lo = U at hqBounds ⊢
  have hdm : D * (U / D) + U % D = U := Nat.div_add_mod U D
  have hmodLt : U % D < D := Nat.mod_lt U hDpos
  rw [Nat.mul_comm D (U / D)] at hdm
  refine ⟨fun hgt => ?_, fun hle => ?_⟩
  · rw [BitVec.ult, decide_eq_true_eq] at hgt
    -- borrow > u1 ⇒ qh * D > U ⇒ qh = U / D + 1
    have hqD_gt : U < qh.toNat * D := by
      have hm : (u1.toNat + 1) * 2 ^ (64 * nb) ≤ borrow.toNat * 2 ^ (64 * nb) :=
        Nat.mul_le_mul_right _ hgt
      rw [Nat.add_mul, Nat.one_mul] at hm
      rw [Nat.mul_comm (2 ^ (64 * nb)) borrow.toNat] at hsub
      omega
    have hq_gt : U / D < qh.toNat :=
      (Nat.div_lt_iff_lt_mul hDpos).mpr hqD_gt
    have hq_eq : qh.toNat = U / D + 1 := by omega
    have hq1_nat : (qh - 1#64).toNat = U / D := by
      have hle1 : (1#64 : BitVec 64) ≤ qh :=
        BitVec.le_def.mpr (show 1 ≤ qh.toNat by rw [hq_eq]; exact Nat.succ_pos _)
      rw [BitVec.toNat_sub_of_le hle1, show (1#64 : BitVec 64).toNat = 1 from rfl, hq_eq]
      exact Nat.add_sub_cancel (U / D) 1
    -- Show borrow = u1 + 1 and U_new + D = U % D + 2^(64*nb)
    have hbr_eq : borrow.toNat = u1.toNat + 1 := by
      have hqD_eq : qh.toNat * D = U + (D - U % D) := by
        rw [hq_eq, Nat.add_mul, Nat.one_mul]; omega
      have h1 : U_new + (D - U % D) + u1.toNat * 2 ^ (64 * nb) =
          borrow.toNat * 2 ^ (64 * nb) := by
        rw [Nat.mul_comm (2 ^ (64 * nb)) borrow.toNat, hqD_eq] at hsub
        omega
      refine Classical.byContradiction fun hne => ?_
      have hge2 : u1.toNat + 2 ≤ borrow.toNat := by omega
      have hm := Nat.mul_le_mul_right (2 ^ (64 * nb)) hge2
      rw [Nat.add_mul] at hm
      omega
    have hUnD : U_new + D = U % D + 2 ^ (64 * nb) := by
      rw [hq_eq, Nat.add_mul, Nat.one_mul, hbr_eq, Nat.mul_add, Nat.mul_one] at hsub
      rw [Nat.mul_comm (2 ^ (64 * nb)) u1.toNat] at hsub
      omega
    have hcyT : cy = true := by
      cases cy
      · simp at hadd; omega
      · rfl
    simp only [hcyT, ↓reduceIte, Nat.one_mul] at hadd
    exact ⟨hq1_nat, by omega, by omega⟩
  · rw [BitVec.ult, decide_eq_false_iff_not] at hle
    have hbrLe : borrow.toNat ≤ u1.toNat := by omega
    -- borrow ≤ u1 ⇒ qh * D ≤ U ⇒ qh = U / D
    have hqD_le : qh.toNat * D ≤ U := by
      have hm : borrow.toNat * 2 ^ (64 * nb) ≤ u1.toNat * 2 ^ (64 * nb) :=
        Nat.mul_le_mul_right _ hbrLe
      rw [Nat.mul_comm (2 ^ (64 * nb)) borrow.toNat] at hsub
      omega
    have hq_le : qh.toNat ≤ U / D := (Nat.le_div_iff_mul_le hDpos).mpr hqD_le
    have hq_eq : qh.toNat = U / D := by omega
    have hbr_eq : borrow.toNat = u1.toNat := by
      refine Classical.byContradiction fun hne => ?_
      have hlt : borrow.toNat + 1 ≤ u1.toNat := by omega
      have hm := Nat.mul_le_mul_right (2 ^ (64 * nb)) hlt
      rw [Nat.add_mul, Nat.one_mul] at hm
      rw [Nat.mul_comm (2 ^ (64 * nb)) borrow.toNat] at hsub
      rw [hq_eq] at hsub; omega
    rw [hq_eq, hbr_eq, Nat.mul_comm (2 ^ (64 * nb)) u1.toNat] at hsub
    exact ⟨hq_eq, by omega, by omega⟩

/-! ## 6. Normalization, Un-Normalization, `na == nb && s == 0`, and `nb == 1` Helpers -/

public theorem divmod_unnorm_exact {aVal bVal qVal rNorm s : Nat}
    (hbPos : 0 < bVal)
    (heq : aVal * 2 ^ s = qVal * (bVal * 2 ^ s) + rNorm)
    (hrLt : rNorm < bVal * 2 ^ s) :
    qVal = aVal / bVal ∧ rNorm / 2 ^ s = aVal % bVal := by
  have h2pos : 0 < 2 ^ s := Nat.two_pow_pos s
  have hdvd : 2 ^ s ∣ rNorm := by
    have h1 : 2 ^ s ∣ aVal * 2 ^ s := Nat.dvd_mul_left _ _
    have h2 : 2 ^ s ∣ qVal * (bVal * 2 ^ s) := by
      rw [← Nat.mul_assoc]; exact Nat.dvd_mul_left _ _
    exact (Nat.dvd_add_right h2).mp (heq ▸ h1)
  obtain ⟨rVal, hrEq⟩ := hdvd
  have hdiv : rNorm / 2 ^ s = rVal := by
    rw [hrEq, Nat.mul_div_right _ h2pos]
  have hmain : aVal = qVal * bVal + rVal := by
    have h1 : aVal * 2 ^ s = (qVal * bVal + rVal) * 2 ^ s := by
      rw [Nat.add_mul, Nat.mul_assoc, Nat.mul_comm rVal (2 ^ s), ← hrEq]; exact heq
    exact Nat.eq_of_mul_eq_mul_right h2pos h1
  have hrValLt : rVal < bVal := by
    rw [hrEq, Nat.mul_comm (2 ^ s) rVal] at hrLt
    exact Nat.lt_of_mul_lt_mul_right hrLt
  rw [hdiv]
  constructor
  · rw [hmain, Nat.add_comm (qVal * bVal), Nat.add_mul_div_right _ _ hbPos,
      Nat.div_eq_of_lt hrValLt, Nat.zero_add]
  · rw [hmain, Nat.add_comm (qVal * bVal), Nat.add_mul_mod_self_right,
      Nat.mod_eq_of_lt hrValLt]

public theorem divmod_na_eq_nb_s0 {aVal bVal rVal nb : Nat} {br : Bool}
    (haLt : aVal < 2 ^ (64 * nb))
    (hbGe : 2 ^ (64 * nb - 1) ≤ bVal)
    (hrLt : rVal < 2 ^ (64 * nb))
    (hsub : rVal + bVal = aVal + (if br then 1 else 0) * 2 ^ (64 * nb)) :
    (br = true → aVal / bVal = 0 ∧ aVal % bVal = aVal) ∧
    (br = false → aVal / bVal = 1 ∧ aVal % bVal = rVal) := by
  have hbPos : 0 < bVal := Nat.lt_of_lt_of_le (Nat.two_pow_pos _) hbGe
  have h2b : 2 ^ (64 * nb) ≤ 2 * bVal := by
    rcases Nat.eq_zero_or_pos nb with rfl | hpos
    · simp at hbGe ⊢; omega
    · have hpow : 2 ^ (64 * nb) = 2 * 2 ^ (64 * nb - 1) := by
        rw [← Nat.pow_succ']; exact congrArg (2 ^ ·) (by omega)
      omega
  refine ⟨fun hT => ?_, fun hF => ?_⟩
  · simp only [hT, ↓reduceIte, Nat.one_mul] at hsub
    have hlt : aVal < bVal := by omega
    exact ⟨Nat.div_eq_of_lt hlt, Nat.mod_eq_of_lt hlt⟩
  · simp only [hF, Bool.false_eq_true, ↓reduceIte, Nat.zero_mul, Nat.add_zero] at hsub
    have hrLtB : rVal < bVal := by omega
    have haEq : aVal = 1 * bVal + rVal := by omega
    exact ⟨by rw [haEq, Nat.add_comm (1 * bVal), Nat.add_mul_div_right _ _ hbPos,
              Nat.div_eq_of_lt hrLtB, Nat.zero_add],
           by rw [haEq, Nat.add_comm (1 * bVal), Nat.add_mul_mod_self_right,
              Nat.mod_eq_of_lt hrLtB]⟩

public theorem limbsVal_shl_step {qPrev aPrev : Nat} {v carry : BitVec 64} {s i : Nat}
    (hsLt : s < 64) (hcLt : carry.toNat < 2 ^ s)
    (hinv : qPrev + 2 ^ (64 * i) * carry.toNat = aPrev * 2 ^ s) :
    let sBv := BitVec.ofNat 64 s
    let rsBv := 64#64 - sBv
    let qNext := qPrev + 2 ^ (64 * i) * ((v <<< s) ||| carry).toNat
    let cNext := v >>> rsBv.toNat
    cNext.toNat < 2 ^ s ∧
    qNext + 2 ^ (64 * (i + 1)) * cNext.toNat = (aPrev + 2 ^ (64 * i) * v.toNat) * 2 ^ s := by
  dsimp only
  have hsTo : (BitVec.ofNat 64 s).toNat = s := Nat.mod_eq_of_lt (by omega)
  have hsh := shl_step_nat v (BitVec.ofNat 64 s) carry (by rw [hsTo]; exact hsLt)
    (by rw [hsTo]; exact hcLt)
  rw [hsTo] at hsh
  have hrsTo : (64#64 - BitVec.ofNat 64 s).toNat = 64 - s := by
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [hsTo]; change s ≤ 64; omega)), hsTo]; rfl
  have hshlEq : v <<< BitVec.ofNat 64 s = v <<< s := by
    rw [BitVec.shiftLeft_eq', hsTo]
  have hshrEq : v >>> (64#64 - BitVec.ofNat 64 s) = v >>> (64#64 - BitVec.ofNat 64 s).toNat := by
    rw [BitVec.ushiftRight_eq']
  rw [hshlEq, hshrEq] at hsh
  refine ⟨hsh.2, ?_⟩
  have hpow : 2 ^ (64 * (i + 1)) = 2 ^ (64 * i) * 2 ^ 64 := by
    rw [Nat.mul_add, Nat.mul_one, Nat.pow_add]
  have h1 := congrArg (2 ^ (64 * i) * ·) hsh.1
  rw [Nat.mul_add, Nat.mul_add, ← Nat.mul_assoc, ← hpow,
    show 2 ^ (64 * i) * (v.toNat * 2 ^ s) = 2 ^ (64 * i) * v.toNat * 2 ^ s by ac_rfl] at h1
  rw [Nat.add_mul]
  omega

/-- Exact value of right-shifted limbs (`r[0..nb-1] = q[0..nb-1] >> s`) for `0 < s < 64`. -/
public theorem limbsVal_shr_exact (qXs rXs : List (BitVec 64)) (nb s : Nat)
    (hnbPos : 0 < nb) (hsLt : s < 64)
    (hq : nb ≤ qXs.length) (hr : nb ≤ rXs.length)
    (hlast : rXs[nb - 1]'(by omega) = (qXs[nb - 1]'(by omega)) >>> s)
    (hinit : ∀ j (hj : j + 1 < nb),
      rXs[j]'(by omega) = ((qXs[j]'(by omega)) >>> s) ||| ((qXs[j + 1]'(by omega)) <<< (64 - s))) :
    limbsVal (rXs.take nb) = limbsVal (qXs.take nb) / 2 ^ s := by
  rw [← Nat.shiftRight_eq_div_pow]
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_shiftRight, limbsVal_take_testBit _ hr, limbsVal_take_testBit _ hq]
  let j := k / 64; let r := k % 64
  have hrLt : r < 64 := Nat.mod_lt _ (by omega)
  by_cases hj : j < nb
  · have hj' : k / 64 < nb := hj
    simp only [hj', ↓reduceDIte]
    have bitR_lshr : ∀ (v : BitVec 64), (v >>> s).toNat.testBit r =
        if r + s < 64 then v.toNat.testBit (s + r) else false := by
      intro v
      rw [BitVec.toNat_ushiftRight, Nat.testBit_shiftRight]
      by_cases hlt : r + s < 64
      · simp only [hlt, ↓reduceIte]
      · simp only [hlt, ↓reduceIte]
        exact nat_testBit_false_of_lt
          (Nat.lt_of_lt_of_le v.isLt (Nat.pow_le_pow_right (by omega) (by omega)))
    have bitR_shl : ∀ (v : BitVec 64), (v <<< (64 - s)).toNat.testBit r =
        if r + s < 64 then false else v.toNat.testBit (r + s - 64) := by
      intro v
      rw [BitVec.toNat_shiftLeft, Nat.testBit_mod_two_pow,
        show decide (r < 64) = true by exact decide_eq_true hrLt, Bool.true_and,
        Nat.testBit_shiftLeft]
      by_cases hlt : r + s < 64
      · have hnot : ¬ (64 - s ≤ r) := by omega
        simp only [hlt, ↓reduceIte, decide_eq_false hnot, Bool.false_and]
      · have hge : 64 - s ≤ r := by omega
        have hsub : r - (64 - s) = r + s - 64 := by omega
        simp only [hlt, ↓reduceIte, decide_eq_true hge, Bool.true_and, hsub]
    by_cases hj1 : j + 1 < nb
    · rw [hinit j hj1, BitVec.toNat_or, Nat.testBit_or, bitR_lshr, bitR_shl]
      by_cases hrs : r + s < 64
      · simp only [hrs, ↓reduceIte, Bool.or_false]
        have hdiv : (s + k) / 64 = j := by omega
        have hmod : (s + k) % 64 = s + r := by omega
        simp only [hdiv, hmod, hj, ↓reduceDIte]
      · simp only [hrs, ↓reduceIte, Bool.false_or]
        have hdiv : (s + k) / 64 = j + 1 := by omega
        have hmod : (s + k) % 64 = r + s - 64 := by omega
        simp only [hdiv, hmod, hj1, ↓reduceDIte]
    · have hjEq : k / 64 = nb - 1 := by omega
      simp only [hjEq]
      rw [hlast, bitR_lshr]
      by_cases hrs : r + s < 64
      · simp only [hrs, ↓reduceIte]
        have hdiv : (s + k) / 64 = nb - 1 := by omega
        have hmod : (s + k) % 64 = s + r := by omega
        have hltNb : nb - 1 < nb := by omega
        simp only [hdiv, hmod, hltNb, ↓reduceDIte]
      · simp only [hrs, ↓reduceIte]
        have hgeNb : ¬ (s + k) / 64 < nb := by omega
        simp only [hgeNb, ↓reduceDIte]
  · have hj' : ¬ k / 64 < nb := hj
    simp only [hj', ↓reduceDIte]
    have hgeNb : ¬ (s + k) / 64 < nb := by omega
    simp only [hgeNb, ↓reduceDIte]

/-- Single normalized limb extraction for `nb == 1, s > 0`:
`(aVal * 2^s) / 2^(64 * i) % 2^64 = (a[i] << s) | (if i > 0 then a[i-1] >> (64 - s) else 0)`. -/
public theorem nb1_norm_limb_eq (aXs : List (BitVec 64)) (na s i : Nat)
    (hsPos : 0 < s) (hsLt : s < 64) (hi : i < na) (hna : na ≤ aXs.length) :
    let u0 := (aXs[i]'(by omega) <<< s) |||
      (if h : 0 < i then (aXs[i - 1]'(by omega)) >>> (64 - s) else 0#64)
    (limbsVal (aXs.take na) * 2 ^ s) / 2 ^ (64 * i) =
      ((limbsVal (aXs.take na) * 2 ^ s) / 2 ^ (64 * (i + 1))) * 2 ^ 64 + u0.toNat := by
  dsimp only
  have hmod : ((limbsVal (aXs.take na) * 2 ^ s) / 2 ^ (64 * i)) % 2 ^ 64 =
      (((aXs[i]'(by omega) <<< s) |||
        (if h : 0 < i then (aXs[i - 1]'(by omega)) >>> (64 - s) else 0#64))).toNat := by
    apply Nat.eq_of_testBit_eq
    intro k
    rw [Nat.testBit_mod_two_pow]
    by_cases hk : k < 64
    · simp only [decide_eq_true hk, Bool.true_and]
      rw [← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight,
        ← Nat.shiftLeft_eq, Nat.testBit_shiftLeft]
      have hbitOr :
          (((aXs[i]'(by omega) <<< s) |||
            (if h : 0 < i then (aXs[i - 1]'(by omega)) >>> (64 - s) else 0#64))).toNat.testBit k =
          (if k < s then
            (if h : 0 < i then (aXs[i - 1]'(by omega)).toNat.testBit (64 - s + k) else false)
           else
            (aXs[i]'(by omega)).toNat.testBit (k - s)) := by
        rw [BitVec.toNat_or, Nat.testBit_or, BitVec.toNat_shiftLeft, Nat.testBit_mod_two_pow,
          decide_eq_true hk, Bool.true_and, Nat.testBit_shiftLeft]
        by_cases hks : k < s
        · have hnot : ¬ (s ≤ k) := by omega
          simp only [hks, ↓reduceIte, decide_eq_false hnot, Bool.false_and, Bool.false_or]
          by_cases hi0 : 0 < i
          · simp only [hi0, ↓reduceDIte, BitVec.toNat_ushiftRight, Nat.testBit_shiftRight]
          · simp only [hi0, ↓reduceDIte, BitVec.toNat_ofNat, Nat.zero_mod, Nat.zero_testBit]
        · have hge : s ≤ k := by omega
          simp only [hks, ↓reduceIte, decide_eq_true hge, Bool.true_and]
          have hright :
              (if h : 0 < i then (aXs[i - 1]'(by omega)) >>> (64 - s)
               else 0#64).toNat.testBit k = false := by
            by_cases hi0 : 0 < i
            · simp only [hi0, ↓reduceDIte, BitVec.toNat_ushiftRight, Nat.testBit_shiftRight]
              exact nat_testBit_false_of_lt
                (Nat.lt_of_lt_of_le (aXs[i - 1]'(by omega)).isLt
                  (Nat.pow_le_pow_right (by omega) (by omega)))
            · simp only [hi0, ↓reduceDIte, BitVec.toNat_ofNat, Nat.zero_mod, Nat.zero_testBit]
          rw [hright, Bool.or_false]
      rw [hbitOr]
      by_cases hks : k < s
      · simp only [hks, ↓reduceIte]
        by_cases hi0 : 0 < i
        · have hgeS : s ≤ 64 * i + k := by omega
          simp only [hi0, ↓reduceDIte, decide_eq_true hgeS, Bool.true_and]
          rw [limbsVal_take_testBit _ hna]
          have hdiv : (64 * i + k - s) / 64 = i - 1 := by omega
          have hmod' : (64 * i + k - s) % 64 = 64 - s + k := by omega
          have hlt : i - 1 < na := by omega
          simp only [hdiv, hmod', hlt, ↓reduceDIte]
        · have hiEq : i = 0 := by omega
          have hnotS : ¬ (s ≤ 64 * i + k) := by omega
          simp only [hi0, ↓reduceDIte, decide_eq_false hnotS, Bool.false_and]
      · have hgeS : s ≤ 64 * i + k := by omega
        simp only [hks, ↓reduceIte, decide_eq_true hgeS, Bool.true_and]
        rw [limbsVal_take_testBit _ hna]
        have hdiv : (64 * i + k - s) / 64 = i := by omega
        have hmod' : (64 * i + k - s) % 64 = k - s := by omega
        simp only [hdiv, hmod', hi, ↓reduceDIte]
    · simp only [decide_eq_false hk, Bool.false_and]
      symm
      exact nat_testBit_false_of_lt
        (Nat.lt_of_lt_of_le (BitVec.isLt _) (Nat.pow_le_pow_right (by decide) (by omega)))
  have hdiv : ((limbsVal (aXs.take na) * 2 ^ s) / 2 ^ (64 * i)) / 2 ^ 64 =
      (limbsVal (aXs.take na) * 2 ^ s) / 2 ^ (64 * (i + 1)) := by
    rw [Nat.div_div_eq_div_mul, ← Nat.pow_add, show 64 * i + 64 = 64 * (i + 1) by omega]
  rw [← hdiv, ← hmod, Nat.mul_comm _ (2 ^ 64)]
  exact (Nat.div_add_mod _ _).symm

/-- Initial remainder for `nb == 1, s > 0`:
`(aVal * 2^s) / 2^(64 * na) = a[na - 1] >> (64 - s)`. -/
public theorem nb1_norm_top_eq (aXs : List (BitVec 64)) (na s : Nat)
    (hnaPos : 0 < na) (hsPos : 0 < s) (hsLt : s < 64) (hna : na ≤ aXs.length) :
    (limbsVal (aXs.take na) * 2 ^ s) / 2 ^ (64 * na) =
      ((aXs[na - 1]'(by omega)) >>> (64 - s)).toNat := by
  have hsplit := limbsVal_take_succ (xs := aXs) (i := na - 1) (by omega)
  rw [Nat.sub_add_cancel hnaPos] at hsplit
  have hloLt : limbsVal (aXs.take (na - 1)) < 2 ^ (64 * (na - 1)) :=
    limbsVal_take_lt_pow aXs (na - 1)
  have hpow : 2 ^ (64 * na) = 2 ^ (64 * (na - 1) + s) * 2 ^ (64 - s) := by
    rw [← Nat.pow_add]; congr 1; omega
  have hpow2 : 2 ^ (64 * (na - 1) + s) = 2 ^ (64 * (na - 1)) * 2 ^ s := Nat.pow_add _ _ _
  have hloMulLt : limbsVal (aXs.take (na - 1)) * 2 ^ s < 2 ^ (64 * (na - 1) + s) := by
    rw [hpow2]; exact Nat.mul_lt_mul_of_pos_right hloLt (Nat.two_pow_pos s)
  rw [hsplit, Nat.add_mul, hpow, ← Nat.div_div_eq_div_mul,
    show 2 ^ (64 * (na - 1)) * (aXs[na - 1]'(by omega)).toNat * 2 ^ s =
      (aXs[na - 1]'(by omega)).toNat * 2 ^ (64 * (na - 1) + s) by rw [hpow2]; ac_rfl,
    Nat.add_mul_div_right _ _ (Nat.two_pow_pos _),
    Nat.div_eq_of_lt hloMulLt,
    Nat.zero_add, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

/-- Decompose a slice `xs[j .. j + n)` via `limbsVal`. -/
public theorem limbsVal_slice_split (xs : List (BitVec 64)) (j k n : Nat)
    (hk : k ≤ n) (hjn : j + n ≤ xs.length) :
    limbsVal ((xs.drop j).take n) =
      limbsVal ((xs.drop j).take k) + 2 ^ (64 * k) * limbsVal ((xs.drop (j + k)).take (n - k)) := by
  have h1 : (xs.drop j).take n = (xs.drop j).take k ++ ((xs.drop j).drop k).take (n - k) := by
    have h := List.take_add (l := xs.drop j) (i := k) (j := n - k)
    rwa [show k + (n - k) = n by omega] at h
  rw [h1, limbsVal_append, List.length_take_of_le (by rw [List.length_drop]; omega), List.drop_drop]

end LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum
