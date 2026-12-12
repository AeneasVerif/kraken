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

/-! ## 0. Small Private `Nat` / `BitVec 64` Bound & Congruence Helpers -/

private theorem pow64_pos : 0 < 2 ^ 64 := Nat.two_pow_pos 64

private theorem pow64_ge_1 : 1 ≤ 2 ^ 64 := pow64_pos

private theorem pow128_eq_mul : (2 : Nat) ^ 128 = 2 ^ 64 * 2 ^ 64 := by
  rw [← Nat.pow_add]

private theorem pow64_eq_2_mul_pow63 : (2 : Nat) ^ 64 = 2 * 2 ^ 63 := by
  rw [← Nat.pow_succ']

private theorem pow64_sub1_add_pow64 : 2 ^ 64 * (2 ^ 64 - 1) + 2 ^ 64 = 2 ^ 128 := by
  calc 2 ^ 64 * (2 ^ 64 - 1) + 2 ^ 64
      = 2 ^ 64 * (2 ^ 64 - 1) + 2 ^ 64 * 1 := by rw [Nat.mul_one]
    _ = 2 ^ 64 * (2 ^ 64 - 1 + 1) := (Nat.mul_add _ _ _).symm
    _ = 2 ^ 64 * 2 ^ 64 := by rw [Nat.sub_add_cancel pow64_ge_1]
    _ = 2 ^ 128 := pow128_eq_mul.symm

private theorem nat_mul_sub1_add_sub1 {B : Nat} (hB : 1 ≤ B) :
    B * (B - 1) + (B - 1) = B * B - 1 := by
  have h1 : B * (B - 1) + B * 1 = B * (B - 1 + 1) := (Nat.mul_add B (B - 1) 1).symm
  rw [Nat.mul_one, Nat.sub_add_cancel hB] at h1
  omega

private theorem pow128_sub1_decomp :
    2 ^ 128 - 1 = 2 ^ 64 * (2 ^ 64 - 1) + (2 ^ 64 - 1) := by
  rw [pow128_eq_mul, nat_mul_sub1_add_sub1 pow64_ge_1]

private theorem pow64_add1_mul_sub1 :
    (2 ^ 64 + 1) * (2 ^ 64 - 1) = 2 ^ 128 - 1 := by
  rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (2 ^ 64) (2 ^ 64 - 1),
    nat_mul_sub1_add_sub1 pow64_ge_1, pow128_eq_mul]

private theorem pow64_double_mul_pow63 :
    (2 ^ 64 + 2 ^ 64) * 2 ^ 63 = 2 ^ 128 := by
  rw [← Nat.two_mul, Nat.mul_comm 2 (2 ^ 64), Nat.mul_assoc, ← pow64_eq_2_mul_pow63,
    pow128_eq_mul]

private theorem pow64_gt_64 : 64 < 2 ^ 64 :=
  Nat.lt_of_lt_of_le (Nat.pow_lt_pow_right (by decide : 1 < 2) (by decide : 6 < 64)) (Nat.le_refl _)

private theorem pow64_mul4_eq :
    (2 : Nat) ^ (64 * 4) = 2 ^ 64 * (2 ^ 64 * (2 ^ 64 * 2 ^ 64)) := by
  rw [show 64 * 4 = 64 + (64 + (64 + 64)) from rfl, Nat.pow_add, Nat.pow_add, Nat.pow_add]

private theorem bv64_ult_iff (x y : BitVec 64) : x.ult y = true ↔ x.toNat < y.toNat := by
  rw [BitVec.ult, decide_eq_true_eq]

private theorem bv64_ult_false_iff (x y : BitVec 64) : x.ult y = false ↔ y.toNat ≤ x.toNat := by
  rw [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt]

private theorem bv64_ule_iff (x y : BitVec 64) : x.ule y = true ↔ x.toNat ≤ y.toNat := by
  rw [BitVec.ule, decide_eq_true_eq]

private theorem bv64_ule_false_iff (x y : BitVec 64) : x.ule y = false ↔ y.toNat < x.toNat := by
  rw [BitVec.ule, decide_eq_false_iff_not, Nat.not_le]

private theorem bv64_sub1_toNat {x : BitVec 64} (hx : 1 ≤ x.toNat) :
    (x - 1#64).toNat = x.toNat - 1 :=
  BitVec.toNat_sub_of_le (BitVec.le_def.mpr hx)

private theorem bv64_add1_toNat {x : BitVec 64} (hx : x.toNat + 1 < 2 ^ 64) :
    (x + 1#64).toNat = x.toNat + 1 := by
  rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.mod_eq_of_lt hx]

private theorem bv64_max_sub_toNat (x : BitVec 64) :
    (0xffffffffffffffff#64 - x).toNat = 2 ^ 64 - 1 - x.toNat := by
  have hx := x.isLt
  rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by change x.toNat ≤ 2 ^ 64 - 1; omega))]
  rfl

private theorem bv64_add_ult_iff (a b : BitVec 64) :
    (a + b).ult b = true ↔ 2 ^ 64 ≤ a.toNat + b.toNat := by
  rw [bv64_ult_iff, BitVec.toNat_add]
  have ha := a.isLt; have hb := b.isLt
  by_cases hge : 2 ^ 64 ≤ a.toNat + b.toNat
  · rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)]; omega
  · rw [Nat.mod_eq_of_lt (by omega)]; omega

private theorem bv64_add_noWrap_of_ult_false {a b : BitVec 64} (h : (a + b).ult b = false) :
    a.toNat + b.toNat < 2 ^ 64 ∧ (a + b).toNat = a.toNat + b.toNat := by
  have hlt : a.toNat + b.toNat < 2 ^ 64 := by
    refine Classical.byContradiction fun hnot => ?_
    exact Bool.false_ne_true (h.symm.trans ((bv64_add_ult_iff a b).mpr (Nat.le_of_not_lt hnot)))
  exact ⟨hlt, by rw [BitVec.toNat_add, Nat.mod_eq_of_lt hlt]⟩

private theorem bv64_max_sub_add_toNat {a b : BitVec 64} (h : (a + b).ult b = false) :
    a.toNat + b.toNat < 2 ^ 64 ∧
    (0xffffffffffffffff#64 - (a + b)).toNat = 2 ^ 64 - 1 - (a.toNat + b.toNat) := by
  obtain ⟨hlt, heq⟩ := bv64_add_noWrap_of_ult_false h
  exact ⟨hlt, by rw [bv64_max_sub_toNat, heq]⟩

private theorem bv64_addc_nat (x y : BitVec 64) (cin : Bool) :
    (x + y + BitVec.ofNat 64 cin.toNat).toNat +
      2 ^ 64 * (decide (2 ^ 64 ≤ x.toNat + y.toNat + cin.toNat)).toNat =
      x.toNat + y.toNat + cin.toNat := by
  rw [Nat.mul_comm (2 ^ 64), Nat.add_comm]
  exact bv64_addc_eq x y cin

private theorem nat_mul_sub1_bound {a b c d B M : Nat}
    (hB : 1 ≤ B) (hM : 1 ≤ M) (ha : a < B) (hb : b < M) (hc : c < B) (hd : d < M) :
    d + a * b + c < M * B := by
  have h1 : a * b ≤ (B - 1) * (M - 1) := Nat.mul_le_mul (by omega) (by omega)
  have h2 : (B - 1) * (M - 1) + (B - 1) * 1 = (B - 1) * (M - 1 + 1) :=
    (Nat.mul_add (B - 1) (M - 1) 1).symm
  rw [Nat.mul_one, Nat.sub_add_cancel hM] at h2
  have h3 : (B - 1) * M + 1 * M = (B - 1 + 1) * M := (Nat.add_mul (B - 1) 1 M).symm
  rw [Nat.one_mul, Nat.sub_add_cancel hB] at h3
  rw [Nat.mul_comm M B]
  omega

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

private theorem bv64_umulw_hi_toNat (a b : BitVec 64) :
    (BitVec.ofNat 64 (a.toNat * b.toNat / 2 ^ 64)).toNat = a.toNat * b.toNat / 2 ^ 64 := by
  have ha := a.isLt; have hb := b.isLt
  have hprod : a.toNat * b.toNat < 2 ^ 64 * 2 ^ 64 := Nat.mul_lt_mul'' ha hb
  have hdiv : a.toNat * b.toNat / 2 ^ 64 < 2 ^ 64 := Nat.div_lt_of_lt_mul hprod
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hdiv]

private theorem clz64_lt_of_ne_zero {x : BitVec 64} (hne : x ≠ 0#64) : x.clz.toNat < 64 := by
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

private theorem inv21_true_bounds {d1 : BitVec 64} (hd : 2 ^ 63 ≤ d1.toNat) :
    let vTrue := (2 ^ 128 - 1) / d1.toNat - 2 ^ 64
    1 ≤ vTrue ∧ vTrue < 2 ^ 64 ∧
    (2 ^ 64 + vTrue) * d1.toNat < 2 ^ 128 ∧
    2 ^ 128 ≤ (2 ^ 64 + vTrue + 1) * d1.toNat := by
  dsimp only
  have hdLt := d1.isLt
  have hdPos : 0 < d1.toNat := Nat.lt_of_lt_of_le (Nat.two_pow_pos 63) hd
  have hlo : (2 ^ 64 + 1) * d1.toNat ≤ 2 ^ 128 - 1 := by
    have h1 : (2 ^ 64 + 1) * d1.toNat ≤ (2 ^ 64 + 1) * (2 ^ 64 - 1) :=
      Nat.mul_le_mul_left _ (Nat.le_pred_of_lt hdLt)
    exact pow64_add1_mul_sub1 ▸ h1
  have hhi : 2 ^ 128 - 1 < (2 ^ 64 + 2 ^ 64) * d1.toNat := by
    have h1 : 2 ^ 128 ≤ (2 ^ 64 + 2 ^ 64) * d1.toNat :=
      pow64_double_mul_pow63 ▸ Nat.mul_le_mul_left _ hd
    exact Nat.lt_of_lt_of_le (Nat.sub_lt (Nat.two_pow_pos 128) Nat.one_pos) h1
  have hqLo : 2 ^ 64 + 1 ≤ (2 ^ 128 - 1) / d1.toNat :=
    (Nat.le_div_iff_mul_le hdPos).mpr hlo
  have hqHi : (2 ^ 128 - 1) / d1.toNat < 2 ^ 64 + 2 ^ 64 :=
    (Nat.div_lt_iff_lt_mul hdPos).mpr hhi
  have hmulLe : ((2 ^ 128 - 1) / d1.toNat) * d1.toNat ≤ 2 ^ 128 - 1 :=
    Nat.div_mul_le_self _ _
  have hmulGt : 2 ^ 128 ≤ ((2 ^ 128 - 1) / d1.toNat + 1) * d1.toNat := by
    have hdm := Nat.div_add_mod (2 ^ 128 - 1) d1.toNat
    have hmod := Nat.mod_lt (2 ^ 128 - 1) hdPos
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm ((2 ^ 128 - 1) / d1.toNat) d1.toNat]
    have h128 : 2 ^ 128 - 1 + 1 = 2 ^ 128 := Nat.sub_add_cancel (Nat.two_pow_pos 128)
    omega
  have hadd : 2 ^ 64 + ((2 ^ 128 - 1) / d1.toNat - 2 ^ 64) = (2 ^ 128 - 1) / d1.toNat :=
    Nat.add_sub_cancel' (Nat.le_trans (Nat.le_add_right _ _) hqLo)
  refine ⟨Nat.le_sub_of_add_le' hqLo,
    Nat.sub_lt_left_of_lt_add (Nat.le_trans (Nat.le_add_right _ _) hqLo) (by omega), ?_, ?_⟩
  · rw [hadd]; exact Nat.lt_of_le_of_lt hmulLe (Nat.sub_lt (Nat.two_pow_pos 128) Nat.one_pos)
  · rw [hadd]; exact hmulGt

private theorem inv21_guard_overshoot {B BB v d1 pHi pLo vTrue : Nat}
    (hB : B * B = BB)
    (hP : (B + v) * d1 = B * (pHi + d1) + pLo)
    (hsumGe : B ≤ pHi + d1)
    (hvB : (B + vTrue) * d1 < BB) :
    vTrue < v := by
  have hPge : B * B ≤ (B + v) * d1 :=
    Nat.le_trans (Nat.mul_le_mul_left B hsumGe) (hP ▸ Nat.le_add_right _ _)
  refine Classical.byContradiction fun hle => ?_
  have := Nat.mul_le_mul_right d1 (Nat.add_le_add_left (Nat.not_lt.mp hle) B)
  omega

private theorem inv21_guard_undershoot {B BB v d1 pHi pLo rHi rLo vTrue : Nat}
    (hloLt : pLo < B) (hsumLt : pHi + d1 < B)
    (hrHiEq : rHi = B - 1 - (pHi + d1)) (hrLoEq : rLo = B - 1 - pLo)
    (hP : (B + v) * d1 = B * (pHi + d1) + pLo)
    (hor : 0 < rHi ∨ d1 ≤ rLo)
    (hInvHi : BB ≤ (B + vTrue + 1) * d1)
    (hB2 : B * (B - 1) + (B - 1) = BB - 1)
    (hBB : B * (B - 1) + B = B * B)
    (hB128 : B * B = BB) :
    v < vTrue := by
  have hsub1 : B * rHi + B * (pHi + d1) = B * (B - 1) := by
    rw [← Nat.mul_add, hrHiEq, Nat.sub_add_cancel (by omega)]
  have hrem : BB - 1 - (B + v) * d1 = B * rHi + rLo := by
    rw [hP, ← hB2]; omega
  have hremGe : d1 ≤ BB - 1 - (B + v) * d1 := by
    rw [hrem]
    rcases hor with hpos | hle
    · have := Nat.mul_le_mul_left B hpos; omega
    · omega
  have hPlt : (B + v) * d1 < BB := by
    have h1 := Nat.mul_le_mul_left B (Nat.le_pred_of_lt hsumLt)
    rw [hP, ← hB128]; omega
  refine Classical.byContradiction fun hnot => ?_
  have hnextLe : (B + v + 1) * d1 ≤ BB - 1 := by
    rw [Nat.add_mul, Nat.one_mul]; omega
  have := Nat.mul_le_mul_right d1 (show B + vTrue + 1 ≤ B + v + 1 by omega)
  omega

private theorem inv21_guard_exact {B BB v d1 pHi pLo : Nat}
    (hloLt : pLo < B) (hsumEq : pHi + d1 = B - 1)
    (hP : (B + v) * d1 = B * (pHi + d1) + pLo)
    (hdLt : B - 1 - pLo < d1)
    (h128 : B * (B - 1) + B = BB) :
    (B + v) * d1 < BB ∧ BB ≤ (B + v + 1) * d1 := by
  rw [hP, hsumEq]
  refine ⟨?_, ?_⟩
  · rw [← h128]; omega
  · rw [Nat.add_mul, Nat.one_mul, hP, hsumEq, ← h128]; omega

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
  have hP : (2 ^ 64 + v.toNat) * d1.toNat =
      2 ^ 64 * ((BitVec.ofNat 64 (v.toNat * d1.toNat / 2 ^ 64)).toNat + d1.toNat) +
        (v * d1).toNat := by
    calc (2 ^ 64 + v.toNat) * d1.toNat
        = 2 ^ 64 * d1.toNat + v.toNat * d1.toNat := Nat.add_mul _ _ _
      _ = 2 ^ 64 * d1.toNat + ((v * d1).toNat +
            2 ^ 64 * (BitVec.ofNat 64 (v.toNat * d1.toNat / 2 ^ 64)).toNat) :=
          congrArg (2 ^ 64 * d1.toNat + ·) hmul.symm
      _ = 2 ^ 64 * (BitVec.ofNat 64 (v.toNat * d1.toNat / 2 ^ 64)).toNat +
            2 ^ 64 * d1.toNat + (v * d1).toNat := by
          rw [Nat.add_comm (v * d1).toNat, ← Nat.add_assoc, Nat.add_comm (2 ^ 64 * d1.toNat)]
      _ = 2 ^ 64 * ((BitVec.ofNat 64 (v.toNat * d1.toNat / 2 ^ 64)).toNat + d1.toNat) +
            (v * d1).toNat := by rw [← Nat.mul_add]
  have hrLoEq := bv64_max_sub_toNat (v * d1)
  have hloLt := (v * d1).isLt
  refine ⟨fun hlt => ?_, fun hge hor => ?_, fun hge hrHi hrLo => ?_⟩
  · have hsumGe := (bv64_add_ult_iff _ _).mp hlt
    have hvGt := inv21_guard_overshoot pow128_eq_mul.symm hP hsumGe hvB.2.2.1
    exact ⟨hvGt, bv64_sub1_toNat (Nat.le_trans hvB.1 (Nat.le_of_lt hvGt))⟩
  · obtain ⟨hsumLt, hrHiEq⟩ := bv64_max_sub_add_toNat hge
    have hor' : 0 < (0xffffffffffffffff#64 -
        (BitVec.ofNat 64 (v.toNat * d1.toNat / 2 ^ 64) + d1)).toNat ∨
        d1.toNat ≤ (0xffffffffffffffff#64 - v * d1).toNat := by
      rcases hor with hne | hle
      · exact Or.inl (bv64_toNat_pos_of_ne hne)
      · exact Or.inr ((bv64_ule_iff _ _).mp hle)
    have hvLtTrue := inv21_guard_undershoot hloLt hsumLt hrHiEq hrLoEq hP hor' hvB.2.2.2
      pow128_sub1_decomp.symm (pow64_sub1_add_pow64.trans pow128_eq_mul) pow128_eq_mul.symm
    exact ⟨hvLtTrue, bv64_add1_toNat (Nat.lt_of_lt_of_le (Nat.succ_lt_succ hvLtTrue) hvB.2.1)⟩
  · obtain ⟨hsumLt, hrHiEq⟩ := bv64_max_sub_add_toNat hge
    have hrHi0 : (0xffffffffffffffff#64 -
        (BitVec.ofNat 64 (v.toNat * d1.toNat / 2 ^ 64) + d1)).toNat = 0 := by rw [hrHi]; rfl
    rw [bv64_ule_false_iff, hrLoEq] at hrLo
    have hsumEq : (BitVec.ofNat 64 (v.toNat * d1.toNat / 2 ^ 64)).toNat + d1.toNat =
        2 ^ 64 - 1 := by omega
    exact inv21_guard_exact hloLt hsumEq hP hrLo pow64_sub1_add_pow64

/-! ## 3. Exact Möller-Granlund Algorithm 4 (`div21_spec`) -/

private theorem bv64_sub_mul_mod_eq (u0 qh2 d1 : BitVec 64) :
    ((u0 - qh2 * d1).toNat + qh2.toNat * d1.toNat) % 2 ^ 64 = u0.toNat := by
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

private theorem nat_eq_of_add_mul_mod_eq {a b m B : Nat}
    (hB : 0 < B) (ha : a < B) (hb : b < B) (h : (a + m) % B = (b + m) % B) : a = b := by
  let k := m % B
  have hk : k < B := Nat.mod_lt _ hB
  have ha1 : (a + k) % B = (b + k) % B := by
    dsimp only [k]
    rwa [Nat.add_mod a, Nat.mod_mod, ← Nat.add_mod,
      Nat.add_mod b, Nat.mod_mod, ← Nat.add_mod]
  exact nat_eq_of_add_mod_eq ha hb hk ha1

private theorem div21_T_nat {B v u1 u0 ql0 qh0 ql c0 qh1 c1 : Nat}
    (hmul : ql0 + B * qh0 = v * u1)
    (hc0 : ql + B * c0 = ql0 + u0)
    (hc1 : qh1 + B * c1 = qh0 + u1 + c0) :
    (B + v) * u1 + u0 = ql + B * qh1 + B * B * c1 := by
  have h1 := congrArg (B * ·) hc1
  rw [Nat.mul_add, Nat.mul_add, Nat.mul_add, ← Nat.mul_assoc] at h1
  rw [Nat.add_mul, ← hmul, Nat.add_assoc ql (B * qh1), h1]
  generalize B * qh0 = A, B * u1 = C, B * c0 = D at hc0 ⊢
  omega

private theorem div21_T_eq (u1 u0 v : BitVec 64) :
    let ql0 := v * u1
    let qh0 := BitVec.ofNat 64 (v.toNat * u1.toNat / 2 ^ 64)
    let c0 := decide (2 ^ 64 ≤ ql0.toNat + u0.toNat + false.toNat)
    let ql := ql0 + u0 + BitVec.ofNat 64 false.toNat
    let qh1 := qh0 + u1 + BitVec.ofNat 64 c0.toNat
    let c1 := decide (2 ^ 64 ≤ qh0.toNat + u1.toNat + c0.toNat)
    (2 ^ 64 + v.toNat) * u1.toNat + u0.toNat =
      ql.toNat + 2 ^ 64 * qh1.toNat + 2 ^ 64 * 2 ^ 64 * c1.toNat := by
  dsimp only
  have hc0 := bv64_addc_nat (v * u1) u0 false
  rw [show false.toNat = 0 from rfl, Nat.add_zero] at hc0
  exact div21_T_nat (bv64_umulw_nat v u1) hc0
    (bv64_addc_nat (BitVec.ofNat 64 (v.toNat * u1.toNat / 2 ^ 64)) u1 _)

private theorem div21_delta_bounds {B u1 u0 d1 v T U : Nat}
    (hd1 : d1 < B) (hu1 : u1 < d1) (hu0 : u0 < B)
    (hInv1 : (B + v) * d1 < B * B) (hInv2 : B * B ≤ (B + v + 1) * d1)
    (hT : T = (B + v) * u1 + u0) (hU : U = u1 * B + u0) :
    T < B * B ∧ T * d1 ≤ B * U ∧ B * U + d1 * (B - d1) ≤ T * d1 + (B * B - B) := by
  have hInvLo : (B + v) * d1 ≤ B * B - 1 := Nat.le_pred_of_lt hInv1
  have hInvHi : B * B ≤ (B + v) * d1 + d1 := by
    rw [Nat.add_mul, Nat.one_mul] at hInv2; exact hInv2
  have hT_lt : T < B * B := by
    have h1 : (B + v) * (u1 + 1) ≤ (B + v) * d1 := Nat.mul_le_mul_left _ hu1
    rw [Nat.mul_add, Nat.mul_one] at h1
    rw [hT]; omega
  have hTd_le_BU : T * d1 ≤ B * U := by
    have h1 : T * d1 = ((B + v) * d1) * u1 + u0 * d1 := by
      rw [hT, Nat.add_mul, Nat.mul_right_comm]
    have h2 : ((B + v) * d1) * u1 ≤ (B * B) * u1 := Nat.mul_le_mul_right _ (by omega)
    have h3 : u0 * d1 ≤ u0 * B := Nat.mul_le_mul_left _ (by omega)
    have h4 : B * U = (B * B) * u1 + u0 * B := by
      rw [hU, Nat.mul_add]; ac_rfl
    omega
  have hDelta_ub : B * U + d1 * (B - d1) ≤ T * d1 + (B * B - B) := by
    have hBU : B * U = B * B * u1 + B * u0 := by
      rw [hU, Nat.mul_add]; ac_rfl
    have hTd : T * d1 = ((B + v) * d1) * u1 + d1 * u0 := by
      rw [hT, Nat.add_mul, Nat.mul_right_comm, Nat.mul_comm u0 d1]
    have h1 : (B * B - (B + v) * d1) * u1 ≤ d1 * (d1 - 1) :=
      Nat.mul_le_mul (by omega) (by omega)
    have h2 : (B - d1) * u0 ≤ (B - d1) * (B - 1) :=
      Nat.mul_le_mul_left _ (by omega)
    have h1' : B * B * u1 = ((B + v) * d1) * u1 + (B * B - (B + v) * d1) * u1 := by
      rw [← Nat.add_mul, Nat.add_sub_of_le (by omega)]
    have h2' : B * u0 = d1 * u0 + (B - d1) * u0 := by
      rw [← Nat.add_mul, Nat.add_sub_of_le (by omega)]
    have h3 : d1 * (d1 - 1) + d1 * (B - d1) = d1 * (B - 1) := by
      rw [← Nat.mul_add]; congr 1; omega
    have h4 : d1 * (B - 1) + (B - d1) * (B - 1) = B * (B - 1) := by
      rw [← Nat.add_mul, Nat.add_sub_of_le (by omega)]
    have h5 : B * (B - 1) = B * B - B := by rw [Nat.mul_sub_left_distrib, Nat.mul_one]
    rw [hBU, hTd, h1', h2']; omega
  exact ⟨hT_lt, hTd_le_BU, hDelta_ub⟩

private theorem div21_rem1_bounds {B d1 T U qh1 ql : Nat}
    (hB : 0 < B) (hdPos : 0 < d1) (hql : ql < B)
    (hTd : T * d1 ≤ B * U) (hDelta : B * U + d1 * (B - d1) ≤ T * d1 + (B * B - B))
    (hT : T = B * qh1 + ql) :
    qh1 * d1 ≤ U ∧ U < (qh1 + 1) * d1 + B ∧ B * (U - qh1 * d1) = (B * U - T * d1) + ql * d1 := by
  have hT_mul : T * d1 = B * (qh1 * d1) + ql * d1 := by
    rw [hT, Nat.add_mul, Nat.mul_assoc]
  have hqh1_le : qh1 * d1 ≤ U := by
    have h1 : B * (qh1 * d1) ≤ T * d1 := by rw [hT_mul]; exact Nat.le_add_right _ _
    exact Nat.le_of_mul_le_mul_left (Nat.le_trans h1 hTd) hB
  have hBU_sub : B * (U - qh1 * d1) = (B * U - T * d1) + ql * d1 := by
    rw [Nat.mul_sub_left_distrib]
    rw [hT_mul] at hTd ⊢
    omega
  have hRem1_lt_B : U < (qh1 + 1) * d1 + B := by
    refine Classical.byContradiction fun hge => ?_
    have hge' : d1 + B ≤ U - qh1 * d1 := by rw [Nat.add_mul, Nat.one_mul] at hge; omega
    have hm1 : B * d1 + B * B ≤ B * (U - qh1 * d1) := by
      rw [← Nat.mul_add]; exact Nat.mul_le_mul_left B hge'
    have hql_d : ql * d1 < B * d1 := Nat.mul_lt_mul_of_pos_right hql hdPos
    omega
  exact ⟨hqh1_le, hRem1_lt_B, hBU_sub⟩

private theorem div21_caseA_ql_lt_r0 {B d1 T U qh1 ql r0 : Nat}
    (hd : d1 < B) (hql : ql < B)
    (hBU_sub : B * (U - qh1 * d1) = (B * U - T * d1) + ql * d1)
    (hr0_sum : r0 + d1 = B + (U - qh1 * d1)) : ql < r0 := by
  have hpos : 0 < (B - d1) * (B - ql) := Nat.mul_pos (by omega) (by omega)
  have hmulB : B * r0 + B * d1 = B * B + (B * U - T * d1) + ql * d1 := by
    have h1 := congrArg (B * ·) hr0_sum
    rw [Nat.mul_add, Nat.mul_add, hBU_sub, ← Nat.add_assoc] at h1
    exact h1
  have hexp : (B - d1) * (B - ql) + B * ql + d1 * B = B * B + d1 * ql := by
    have h1 : (B - d1) * (B - ql) + (B - d1) * ql = (B - d1) * B := by
      rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
    have h2 : (B - d1) * B + d1 * B = B * B := by
      rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
    have h3 : (B - d1) * ql + d1 * ql = B * ql := by
      rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
    omega
  have hltB : B * ql < B * r0 := by
    have hcomm1 : d1 * B = B * d1 := Nat.mul_comm _ _
    have hcomm2 : d1 * ql = ql * d1 := Nat.mul_comm _ _
    omega
  exact Nat.lt_of_mul_lt_mul_left hltB

private theorem div21_caseB_r0_add_d1_lt {B d1 T U qh1 ql r0 : Nat}
    (hd : d1 < B) (hql_lt : ql < B) (hTd : T * d1 ≤ B * U)
    (hDelta : B * U + d1 * (B - d1) ≤ T * d1 + (B * B - B))
    (hBU_sub : B * (U - qh1 * d1) = (B * U - T * d1) + ql * d1)
    (hge1 : qh1 * d1 + d1 ≤ U) (hr0_eq : r0 = U - (qh1 * d1 + d1))
    (hgt : ql < r0) : r0 + d1 < B := by
  refine Classical.byContradiction fun hgeB => ?_
  have hgeB' : B ≤ r0 + d1 := Nat.le_of_not_lt hgeB
  have hB_le : B ≤ B * B := Nat.le_mul_self B
  have hB_rd : B * (r0 + d1) = (B * U - T * d1) + ql * d1 := by
    have h0 : r0 + d1 = U - qh1 * d1 := by rw [hr0_eq]; omega
    rw [h0]; exact hBU_sub
  have hql_gt : B - d1 < ql := by
    have hBB : B * B ≤ B * (r0 + d1) := Nat.mul_le_mul_left B hgeB'
    have h1 : B * B + T * d1 ≤ B * U + ql * d1 := by omega
    have h2 : d1 * (B - d1) < ql * d1 := by omega
    rw [Nat.mul_comm ql d1] at h2
    exact Nat.lt_of_mul_lt_mul_left h2
  have h1 : (B - d1) * (B - d1) ≤ ql * (B - d1) := Nat.mul_le_mul_right _ (by omega)
  have h2 : d1 * (B - d1) + (B - d1) * (B - d1) = B * (B - d1) := by
    rw [← Nat.add_mul, Nat.add_sub_of_le (by omega)]
  have h3 : B * (B - d1) + B * d1 = B * B := by
    rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
  have h4 : ql * (B - d1) + ql * d1 = ql * B := by
    rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
  have h5 : B * r0 + B * d1 = B * (r0 + d1) := (Nat.mul_add B r0 d1).symm
  have h6 : ql * B = B * ql := Nat.mul_comm _ _
  have hBU_sub_lt : (B * U - T * d1) + d1 * (B - d1) < B * B := by omega
  have hltB : B * r0 < B * ql := by omega
  have hlt : r0 < ql := Nat.lt_of_mul_lt_mul_left hltB
  omega

private theorem div21_caseA {d1 qh1 ql r0 : BitVec 64} {T U : Nat}
    (hdLt : d1.toNat < 2 ^ 64)
    (hqh1_le : qh1.toNat * d1.toNat ≤ U)
    (hBU_sub :
      2 ^ 64 * (U - qh1.toNat * d1.toNat) = (2 ^ 64 * U - T * d1.toNat) + ql.toNat * d1.toNat)
    (hr0_mod : (r0.toNat + (qh1.toNat + 1) * d1.toNat) % 2 ^ 64 = U % 2 ^ 64)
    (hcaseA : U < (qh1.toNat + 1) * d1.toNat) :
    let qh2 := qh1 + 1#64
    let p1 := if ql.ult r0 then (qh2 - 1#64, r0 + d1) else (qh2, r0)
    let p2 := if d1.ule p1.2 then (p1.1 + 1#64, p1.2 - d1) else p1
    p2.1.toNat * d1.toNat + p2.2.toNat = U ∧ p2.2.toNat < d1.toNat := by
  dsimp only
  have hrTrueLt : U - qh1.toNat * d1.toNat < d1.toNat := by
    rw [Nat.add_mul, Nat.one_mul] at hcaseA; omega
  have hvalLt : 2 ^ 64 + (U - qh1.toNat * d1.toNat) - d1.toNat < 2 ^ 64 := by omega
  have hr0_eq : r0.toNat = 2 ^ 64 + (U - qh1.toNat * d1.toNat) - d1.toNat := by
    have hsum : (2 ^ 64 + (U - qh1.toNat * d1.toNat) - d1.toNat) + (qh1.toNat + 1) * d1.toNat =
        2 ^ 64 + U := by rw [Nat.add_mul, Nat.one_mul]; omega
    have hmEq : (r0.toNat + (qh1.toNat + 1) * d1.toNat) % 2 ^ 64 =
        ((2 ^ 64 + (U - qh1.toNat * d1.toNat) - d1.toNat) + (qh1.toNat + 1) * d1.toNat) % 2 ^ 64 :=
      hr0_mod.trans (by rw [hsum, Nat.add_mod_left])
    exact nat_eq_of_add_mul_mod_eq pow64_pos r0.isLt hvalLt hmEq
  have hr0_sum : r0.toNat + d1.toNat = 2 ^ 64 + (U - qh1.toNat * d1.toNat) := by omega
  have hql_lt_r0 := div21_caseA_ql_lt_r0 hdLt ql.isLt hBU_sub hr0_sum
  have hultT : ql.ult r0 = true := (bv64_ult_iff _ _).mpr hql_lt_r0
  have hqh3 : (qh1 + 1#64) - 1#64 = qh1 := BitVec.add_sub_cancel qh1 1#64
  have hr1 : (r0 + d1).toNat = U - qh1.toNat * d1.toNat := by
    rw [BitVec.toNat_add, hr0_sum, Nat.add_mod_left, Nat.mod_eq_of_lt (Nat.lt_trans hrTrueLt hdLt)]
  have huleF : d1.ule (r0 + d1) = false := (bv64_ule_false_iff _ _).mpr (hr1 ▸ hrTrueLt)
  simp only [hultT, ↓reduceIte, hqh3, huleF, Bool.false_eq_true]
  rw [hr1]
  exact ⟨Nat.add_sub_of_le hqh1_le, hrTrueLt⟩

private theorem div21_caseB_sub_eq {qh1 d1 r0 U : Nat}
    (hge1 : (qh1 + 1) * d1 ≤ U) (hr0_eq : r0 = U - (qh1 + 1) * d1) (hd_le : d1 ≤ r0) :
    (qh1 + 2) * d1 + (r0 - d1) = U := by
  have hr2 : (qh1 + 2) * d1 = (qh1 + 1) * d1 + d1 := by
    rw [show qh1 + 2 = (qh1 + 1) + 1 from rfl, Nat.add_mul, Nat.one_mul]
  omega

private theorem div21_caseB {d1 qh1 ql r0 : BitVec 64} {T U : Nat}
    (hd : 2 ^ 63 ≤ d1.toNat)
    (hTd : T * d1.toNat ≤ 2 ^ 64 * U)
    (hDelta :
      2 ^ 64 * U + d1.toNat * (2 ^ 64 - d1.toNat) ≤ T * d1.toNat + (2 ^ 64 * 2 ^ 64 - 2 ^ 64))
    (hRem1_lt : U < (qh1.toNat + 1) * d1.toNat + 2 ^ 64)
    (hBU_sub :
      2 ^ 64 * (U - qh1.toNat * d1.toNat) = (2 ^ 64 * U - T * d1.toNat) + ql.toNat * d1.toNat)
    (hr0_mod : (r0.toNat + (qh1.toNat + 1) * d1.toNat) % 2 ^ 64 = U % 2 ^ 64)
    (hU_lt : U < d1.toNat * 2 ^ 64)
    (hge1 : (qh1.toNat + 1) * d1.toNat ≤ U) :
    let qh2 := qh1 + 1#64
    let p1 := if ql.ult r0 then (qh2 - 1#64, r0 + d1) else (qh2, r0)
    let p2 := if d1.ule p1.2 then (p1.1 + 1#64, p1.2 - d1) else p1
    p2.1.toNat * d1.toNat + p2.2.toNat = U ∧ p2.2.toNat < d1.toNat := by
  dsimp only
  let qh2 := qh1 + 1#64
  have hdLt := d1.isLt
  have hqh1_plus1_lt : qh1.toNat + 1 < 2 ^ 64 := by
    refine Classical.byContradiction fun hgeB => ?_
    have hm : 2 ^ 64 * d1.toNat ≤ (qh1.toNat + 1) * d1.toNat :=
      Nat.mul_le_mul_right _ (Nat.le_of_not_lt hgeB)
    rw [Nat.mul_comm (2 ^ 64) d1.toNat] at hm
    exact absurd hU_lt (Nat.not_lt.mpr (Nat.le_trans hm hge1))
  have hqh2_nat : qh2.toNat = qh1.toNat + 1 := bv64_add1_toNat hqh1_plus1_lt
  have hr0_eq : r0.toNat = U - (qh1.toNat + 1) * d1.toNat := by
    have hvalLt : U - (qh1.toNat + 1) * d1.toNat < 2 ^ 64 := Nat.sub_lt_left_of_lt_add hge1 hRem1_lt
    have hmEq : (r0.toNat + (qh1.toNat + 1) * d1.toNat) % 2 ^ 64 =
        ((U - (qh1.toNat + 1) * d1.toNat) + (qh1.toNat + 1) * d1.toNat) % 2 ^ 64 := by
      rw [Nat.sub_add_cancel hge1]; exact hr0_mod
    exact nat_eq_of_add_mul_mod_eq pow64_pos r0.isLt hvalLt hmEq
  have hr0_lt_of_gt : ql.toNat < r0.toNat → r0.toNat + d1.toNat < 2 ^ 64 := fun hgt =>
    div21_caseB_r0_add_d1_lt hdLt ql.isLt hTd hDelta hBU_sub
      (by rwa [Nat.add_mul, Nat.one_mul] at hge1)
      (by rw [hr0_eq, Nat.add_mul, Nat.one_mul]) hgt
  by_cases hcaseB2 : d1.toNat ≤ r0.toNat
  · have h2d : 2 ^ 64 ≤ 2 * d1.toNat := pow64_eq_2_mul_pow63 ▸ Nat.mul_le_mul_left 2 hd
    have hnot_gt : ¬ (ql.toNat < r0.toNat) := fun hgt =>
      Nat.not_le.mpr (hr0_lt_of_gt hgt)
        (Nat.le_trans h2d (Nat.two_mul d1.toNat ▸ Nat.add_le_add_right hcaseB2 d1.toNat))
    have hultF : ql.ult r0 = false := (bv64_ult_false_iff _ _).mpr (Nat.le_of_not_lt hnot_gt)
    have huleT : d1.ule r0 = true := (bv64_ule_iff _ _).mpr hcaseB2
    have hqh2_p1_lt : qh2.toNat + 1 < 2 ^ 64 := by
      refine Classical.byContradiction fun hgeB => ?_
      have hm : 2 ^ 64 * d1.toNat ≤ (qh2.toNat + 1) * d1.toNat :=
        Nat.mul_le_mul_right _ (Nat.le_of_not_lt hgeB)
      rw [hqh2_nat, show qh1.toNat + 1 + 1 = qh1.toNat + 2 from rfl] at hm
      have h1 : (qh1.toNat + 2) * d1.toNat ≤ r0.toNat + (qh1.toNat + 1) * d1.toNat := by
        rw [show qh1.toNat + 2 = (qh1.toNat + 1) + 1 from rfl, Nat.add_mul, Nat.one_mul,
          Nat.add_comm]
        exact Nat.add_le_add_right hcaseB2 _
      have h2 : r0.toNat + (qh1.toNat + 1) * d1.toNat = U := by rw [hr0_eq, Nat.sub_add_cancel hge1]
      rw [Nat.mul_comm (2 ^ 64) d1.toNat] at hm
      exact absurd hU_lt (Nat.not_lt.mpr (Nat.le_trans hm (h2 ▸ h1)))
    have hqh4_nat : (qh2 + 1#64).toNat = qh1.toNat + 2 := by
      rw [bv64_add1_toNat hqh2_p1_lt, hqh2_nat]
    have hr2_nat : (r0 - d1).toNat = r0.toNat - d1.toNat :=
      BitVec.toNat_sub_of_le (BitVec.le_def.mpr hcaseB2)
    simp only [hultF, Bool.false_eq_true, ↓reduceIte, huleT]
    rw [hqh4_nat, hr2_nat]
    have hr0_lt_2d1 : r0.toNat < 2 * d1.toNat := Nat.lt_of_lt_of_le r0.isLt h2d
    exact ⟨div21_caseB_sub_eq hge1 hr0_eq hcaseB2,
      Nat.sub_lt_left_of_lt_add hcaseB2 (Nat.two_mul d1.toNat ▸ hr0_lt_2d1)⟩
  · have hr0_lt_d1 : r0.toNat < d1.toNat := Nat.lt_of_not_le hcaseB2
    by_cases hgt : ql.toNat < r0.toNat
    · have hsumLt := hr0_lt_of_gt hgt
      have hultT : ql.ult r0 = true := (bv64_ult_iff _ _).mpr hgt
      have hr1_nat : (r0 + d1).toNat = r0.toNat + d1.toNat := by
        rw [BitVec.toNat_add, Nat.mod_eq_of_lt hsumLt]
      have huleT : d1.ule (r0 + d1) = true := (bv64_ule_iff _ _).mpr (hr1_nat ▸ Nat.le_add_left _ _)
      have hqh_back : (qh1 + 1#64) - 1#64 + 1#64 = qh1 + 1#64 := BitVec.sub_add_cancel _ 1#64
      have hr_back : r0 + d1 - d1 = r0 := BitVec.add_sub_cancel r0 d1
      simp only [hultT, ↓reduceIte, huleT, hqh_back, hr_back]
      rw [show (qh1 + 1#64).toNat = qh1.toNat + 1 from hqh2_nat, hr0_eq]
      exact ⟨Nat.add_sub_of_le hge1, hr0_eq ▸ hr0_lt_d1⟩
    · have hultF : ql.ult r0 = false := (bv64_ult_false_iff _ _).mpr (Nat.le_of_not_lt hgt)
      have huleF : d1.ule r0 = false := (bv64_ule_false_iff _ _).mpr hr0_lt_d1
      simp only [hultF, Bool.false_eq_true, ↓reduceIte, huleF]
      rw [show (qh1 + 1#64).toNat = qh1.toNat + 1 from hqh2_nat, hr0_eq]
      exact ⟨Nat.add_sub_of_le hge1, hr0_eq ▸ hr0_lt_d1⟩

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
  let ql0 := v * u1
  let qh0 := BitVec.ofNat 64 (v.toNat * u1.toNat / 2 ^ 64)
  let c0 := decide (2 ^ 64 ≤ ql0.toNat + u0.toNat + false.toNat)
  let ql := ql0 + u0 + BitVec.ofNat 64 false.toNat
  let qh1 := qh0 + u1 + BitVec.ofNat 64 c0.toNat
  let c1 := decide (2 ^ 64 ≤ qh0.toNat + u1.toNat + c0.toNat)
  let T := (2 ^ 64 + v.toNat) * u1.toNat + u0.toNat
  let U := u1.toNat * 2 ^ 64 + u0.toNat
  have hT_eq : T = ql.toNat + 2 ^ 64 * qh1.toNat + 2 ^ 64 * 2 ^ 64 * c1.toNat := div21_T_eq u1 u0 v
  have hDelta := div21_delta_bounds d1.isLt hu1 u0.isLt (pow128_eq_mul ▸ hinv.1)
    (pow128_eq_mul ▸ hinv.2) rfl rfl
  have hc1_zero : c1.toNat = 0 := by
    refine Classical.byContradiction fun hne => ?_
    have hge : 2 ^ 64 * 2 ^ 64 ≤ 2 ^ 64 * 2 ^ 64 * c1.toNat :=
      Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hne)
    have hT_lt : T < 2 ^ 64 * 2 ^ 64 := hDelta.1
    dsimp only [T] at hT_eq hT_lt
    rw [hT_eq] at hT_lt
    exact Nat.not_lt.mpr (Nat.le_trans hge (Nat.le_add_left _ _)) hT_lt
  have hT_decomp : T = 2 ^ 64 * qh1.toNat + ql.toNat := by
    rw [hT_eq, hc1_zero, Nat.mul_zero, Nat.add_zero, Nat.add_comm]
  have hdPos : 0 < d1.toNat := Nat.lt_of_lt_of_le (Nat.two_pow_pos 63) hd
  have hRem := div21_rem1_bounds pow64_pos hdPos ql.isLt hDelta.2.1 hDelta.2.2 hT_decomp
  let qh2 := qh1 + 1#64
  let r0 := u0 - qh2 * d1
  have hr0_mod : (r0.toNat + (qh1.toNat + 1) * d1.toNat) % 2 ^ 64 = U % 2 ^ 64 := by
    have h1 := bv64_sub_mul_mod_eq u0 qh2 d1
    have hqh2_mod : qh2.toNat % 2 ^ 64 = (qh1.toNat + 1) % 2 ^ 64 := by
      dsimp only [qh2]
      rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.mod_mod]
    have hU_mod : U % 2 ^ 64 = u0.toNat := by
      dsimp only [U]; rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt u0.isLt]
    rw [hU_mod, ← h1]
    have hmul_mod : ((qh1.toNat + 1) * d1.toNat) % 2 ^ 64 = (qh2.toNat * d1.toNat) % 2 ^ 64 := by
      rw [Nat.mul_mod, ← hqh2_mod, ← Nat.mul_mod]
    rw [Nat.add_mod, hmul_mod, ← Nat.add_mod]
  by_cases hcaseA : U < (qh1.toNat + 1) * d1.toNat
  · exact div21_caseA d1.isLt hRem.1 hRem.2.2 hr0_mod hcaseA
  · have hU_lt : U < d1.toNat * 2 ^ 64 := by
      have h1 : (u1.toNat + 1) * 2 ^ 64 ≤ d1.toNat * 2 ^ 64 := Nat.mul_le_mul_right _ hu1
      rw [Nat.add_mul, Nat.one_mul] at h1
      exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left u0.isLt _) h1
    exact div21_caseB hd hDelta.2.1 hDelta.2.2 hRem.2.1 hRem.2.2 hr0_mod hU_lt
      (Nat.le_of_not_lt hcaseA)

/-! ## 4. Trial Quotient Bounds (`u1 ≥ d1` and `div21` + `d0` Refinement) -/

private theorem pow64_gt_two : 2 < 2 ^ 64 := by
  rw [pow64_eq_2_mul_pow63]
  exact Nat.mul_lt_mul_of_pos_left (Nat.one_lt_two_pow (by decide : 63 ≠ 0)) Nat.two_pos

private theorem pred_le_add1_of_sub2_le {q B : Nat} (hB : 2 ≤ B) (h : B - 2 ≤ q) :
    B - 1 ≤ q + 1 := by
  omega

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
  have hDpos : 0 < D :=
    Nat.lt_of_lt_of_le (Nat.mul_pos (Nat.lt_of_lt_of_le (Nat.two_pow_pos 63) hd1)
      (Nat.two_pow_pos _)) hD_lo
  have hqLe : U / D ≤ 2 ^ 64 - 1 := Nat.le_pred_of_lt ((Nat.div_lt_iff_lt_mul hDpos).mpr hU_hi)
  have hpow : 2 ^ (64 * nb) = 2 ^ 64 * 2 ^ (64 * (nb - 1)) := by
    rw [← Nat.pow_add]; congr 1; omega
  have h1 : (2 ^ 64 - 2) * D < (2 ^ 64 - 2) * ((d1.toNat + 1) * 2 ^ (64 * (nb - 1))) :=
    Nat.mul_lt_mul_of_pos_left hD_hi (Nat.sub_pos_of_lt pow64_gt_two)
  have h2 : (2 ^ 64 - 2) * (d1.toNat + 1) < d1.toNat * 2 ^ 64 := by
    rw [Nat.mul_add, Nat.mul_one, Nat.sub_mul]
    have hle : 2 * d1.toNat ≤ 2 ^ 64 * d1.toNat :=
      Nat.mul_le_mul_right _ (Nat.le_of_lt pow64_gt_two)
    have hcomm : 2 ^ 64 * d1.toNat = d1.toNat * 2 ^ 64 := Nat.mul_comm _ _
    have h_gt2 : 2 ≤ 2 ^ 64 - 2 := by
      have := pow64_gt_two
      have h4 : 4 ≤ 2 ^ 64 := by
        rw [pow64_eq_2_mul_pow63]
        exact Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right Nat.two_pos (by decide : 1 ≤ 63))
      omega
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
  exact ⟨hqLe, pred_le_add1_of_sub2_le (Nat.le_of_lt pow64_gt_two) hqGe⟩

private theorem d0_check_iff (qh d0 rh uNext : BitVec 64) :
    let pLo := qh * d0
    let pHi := BitVec.ofNat 64 (qh.toNat * d0.toNat / 2 ^ 64)
    (rh.ult pHi || ((pHi == rh) && uNext.ult pLo)) = true ↔
      rh.toNat * 2 ^ 64 + uNext.toNat < qh.toNat * d0.toNat := by
  dsimp only
  have hmul := bv64_umulw_nat qh d0
  have hloLt := (qh * d0).isLt; have huLt := uNext.isLt
  rw [Bool.or_eq_true, Bool.and_eq_true, BitVec.ult, BitVec.ult,
    decide_eq_true_eq, decide_eq_true_eq, beq_iff_eq, ← BitVec.toNat_inj]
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

private theorem trial_q_dec_ok {B P q r d1 d0 u1 u0 uNext U D : Nat}
    (hDpos : 0 < D)
    (hD_lo : (d1 * B + d0) * P ≤ D)
    (hU_hi : U < ((u1 * B + u0) * B + uNext + 1) * P)
    (hqr : q * d1 + r = u1 * B + u0)
    (hgt : r * B + uNext < q * d0) :
    0 < q ∧ U / D ≤ q - 1 := by
  have hqPos : 0 < q := by
    rcases Nat.eq_zero_or_pos q with rfl | hqPos
    · rw [Nat.zero_mul] at hgt; omega
    · exact hqPos
  have hqD : U < q * D := by
    have h1 : q * ((d1 * B + d0) * P) ≤ q * D := Nat.mul_le_mul_left q hD_lo
    have h2 : ((u1 * B + u0) * B + uNext + 1) * P ≤ q * ((d1 * B + d0) * P) := by
      rw [← Nat.mul_assoc]
      apply Nat.mul_le_mul_right P
      rw [Nat.mul_add, ← Nat.mul_assoc, ← hqr, Nat.add_mul]
      omega
    exact Nat.lt_of_lt_of_le hU_hi (Nat.le_trans h2 h1)
  have hdivLt : U / D < q := (Nat.div_lt_iff_lt_mul hDpos).mpr hqD
  exact ⟨hqPos, by omega⟩

private theorem trial_q_ub_ok {B P q r d1 d0 u1 u0 uNext U D : Nat}
    (hDpos : 0 < D) (hB_le : B ≤ d1 * B + d0)
    (hD_lo : (d1 * B + d0) * P ≤ D)
    (hD_hi : D < (d1 * B + d0 + 1) * P)
    (hU_lo : ((u1 * B + u0) * B + uNext) * P ≤ U)
    (hqLt : q < B) (hqr : q * d1 + r = u1 * B + u0) (hle : q * d0 ≤ r * B + uNext) :
    q ≤ U / D + 1 := by
  have hqD_lt : q * D < U + D := by
    by_cases hq0 : q = 0
    · rw [hq0, Nat.zero_mul]; omega
    · have h1 : q * D < q * ((d1 * B + d0 + 1) * P) :=
        Nat.mul_lt_mul_of_pos_left hD_hi (by omega)
      have h2 : q * (d1 * B + d0 + 1) ≤ (u1 * B + u0) * B + uNext + q := by
        rw [Nat.mul_add, Nat.mul_one, Nat.mul_add, ← Nat.mul_assoc, ← hqr, Nat.add_mul]
        omega
      have h3 : q * ((d1 * B + d0 + 1) * P) ≤ ((u1 * B + u0) * B + uNext) * P + q * P := by
        rw [← Nat.mul_assoc, ← Nat.add_mul]
        exact Nat.mul_le_mul_right P h2
      have hqP_le_D : q * P ≤ D :=
        Nat.le_trans (Nat.mul_le_mul_right P (by omega : q ≤ d1 * B + d0)) hD_lo
      omega
  have hdivGe : q - 1 ≤ U / D := by
    by_cases hq0 : q = 0
    · rw [hq0]; exact Nat.zero_le _
    · refine (Nat.le_div_iff_mul_le hDpos).mpr ?_
      have hgeD : D ≤ q * D := Nat.le_mul_of_pos_left D (by omega)
      rw [Nat.sub_mul, Nat.one_mul]; omega
  omega

private theorem trial_q_lb0 {B P qh0 rh0 d1 d0 u1 u0 uNext U D : Nat}
    (hDpos : 0 < D) (huLt : uNext < B) (hrh0 : rh0 < d1)
    (hdiv21 : qh0 * d1 + rh0 = u1 * B + u0)
    (hD_lo : (d1 * B + d0) * P ≤ D)
    (hU_hi : U < ((u1 * B + u0) * B + uNext + 1) * P) :
    U / D ≤ qh0 := by
  have h1 : (u1 * B + u0 + 1) ≤ (qh0 + 1) * d1 := by
    rw [← hdiv21, Nat.add_mul, Nat.one_mul]; omega
  have h2 : ((u1 * B + u0) * B + uNext + 1) ≤ (qh0 + 1) * (d1 * B + d0) := by
    have h3 : (u1 * B + u0 + 1) * B ≤ (qh0 + 1) * d1 * B := Nat.mul_le_mul_right B h1
    have hstep : (u1 * B + u0) * B + uNext + 1 ≤ (u1 * B + u0) * B + B := by
      rw [Nat.add_assoc]; exact Nat.add_le_add_left huLt _
    rw [Nat.add_mul, Nat.one_mul] at h3
    rw [Nat.mul_add, ← Nat.mul_assoc]
    exact Nat.le_trans (Nat.le_trans hstep h3) (Nat.le_add_right _ _)
  have h3 : U < (qh0 + 1) * D := by
    have h4 := Nat.mul_le_mul_right P h2
    rw [Nat.mul_assoc] at h4
    exact Nat.lt_of_lt_of_le hU_hi (Nat.le_trans h4 (Nat.mul_le_mul_left (qh0 + 1) hD_lo))
  have h4 : U / D < qh0 + 1 := (Nat.div_lt_iff_lt_mul hDpos).mpr h3
  omega

private theorem qr_sub1_eq {q d1 r U : Nat} (hq : 0 < q) (hqr : q * d1 + r = U) :
    (q - 1) * d1 + (r + d1) = U := by
  rw [Nat.sub_mul, Nat.one_mul]
  have hgeD : d1 ≤ q * d1 := Nat.le_mul_of_pos_left _ hq
  omega

private theorem bv64_add_noWrap_of_ule {rh0 d1 : BitVec 64}
    (h : d1.ule (rh0 + d1) = true) : rh0.toNat + d1.toNat < 2 ^ 64 := by
  rw [BitVec.ule, decide_eq_true_eq, BitVec.toNat_add] at h
  refine Classical.byContradiction fun hgeB => ?_
  have hmod : (rh0.toNat + d1.toNat) % 2 ^ 64 = rh0.toNat + d1.toNat - 2 ^ 64 := by
    rw [Nat.mod_eq_sub_mod (by omega),
      Nat.mod_eq_of_lt (by have := rh0.isLt; have := d1.isLt; omega)]
  rw [hmod] at h; have := rh0.isLt; omega

private theorem bv64_add_wrap_of_ule_false {rh0 d1 : BitVec 64}
    (h : d1.ule (rh0 + d1) = false) : 2 ^ 64 ≤ rh0.toNat + d1.toNat := by
  rw [bv64_ule_false_iff, BitVec.toNat_add] at h
  refine Classical.byContradiction fun hltB => ?_
  rw [Nat.mod_eq_of_lt (Nat.lt_of_not_le hltB)] at h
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
  have hPpos : 0 < 2 ^ (64 * (nb - 2)) := Nat.two_pow_pos _
  have hdPos : 0 < d1.toNat := Nat.lt_of_lt_of_le (Nat.two_pow_pos 63) hd1
  have hB_le : 2 ^ 64 ≤ d1.toNat * 2 ^ 64 + d0.toNat :=
    Nat.le_trans (Nat.le_mul_of_pos_left _ hdPos) (Nat.le_add_right _ _)
  have hDpos : 0 < D :=
    Nat.lt_of_lt_of_le (Nat.mul_pos (Nat.lt_of_lt_of_le pow64_pos hB_le) hPpos) hD_lo
  have hdec := fun {q r} hqr hgt => trial_q_dec_ok (q := q) (r := r) hDpos hD_lo hU_hi hqr hgt
  have hub := fun {q r} hqLt hqr hle =>
    trial_q_ub_ok (q := q) (r := r) hDpos hB_le hD_lo hD_hi hU_lo hqLt hqr hle
  have hcond1_iff := d0_check_iff qh0 d0 rh0 uNext
  by_cases hc1 :
      (rh0.ult (BitVec.ofNat 64 (qh0.toNat * d0.toNat / 2 ^ 64)) ||
        ((BitVec.ofNat 64 (qh0.toNat * d0.toNat / 2 ^ 64) == rh0) && uNext.ult (qh0 * d0))) = true
  · simp only [hc1, ↓reduceIte]
    have ⟨hq0Pos, hlb1⟩ := hdec hdiv21.1 (hcond1_iff.mp hc1)
    have hqh1_nat : (qh0 - 1#64).toNat = qh0.toNat - 1 := bv64_sub1_toNat hq0Pos
    have hqr1 :
        (qh0 - 1#64).toNat * d1.toNat + (rh0.toNat + d1.toNat) = u1.toNat * 2 ^ 64 + u0.toNat := by
      rw [hqh1_nat]; exact qr_sub1_eq hq0Pos hdiv21.1
    by_cases hwrap : d1.ule (rh0 + d1) = true
    · simp only [hwrap, ↓reduceIte]
      have hrh2_noWrap : rh0.toNat + d1.toNat < 2 ^ 64 := bv64_add_noWrap_of_ule hwrap
      have hrh2_nat : (rh0 + d1).toNat = rh0.toNat + d1.toNat := by
        rw [BitVec.toNat_add, Nat.mod_eq_of_lt hrh2_noWrap]
      have hcond2_iff := d0_check_iff (qh0 - 1#64) d0 (rh0 + d1) uNext
      by_cases hc2 :
          ((rh0 + d1).ult (BitVec.ofNat 64 ((qh0 - 1#64).toNat * d0.toNat / 2 ^ 64)) ||
            ((BitVec.ofNat 64 ((qh0 - 1#64).toNat * d0.toNat / 2 ^ 64) == rh0 + d1) &&
              uNext.ult ((qh0 - 1#64) * d0))) = true
      · simp only [hc2, ↓reduceIte]
        have hgt2 := hcond2_iff.mp hc2
        rw [hrh2_nat] at hgt2
        have ⟨hq1Pos, hlb2⟩ := hdec hqr1 hgt2
        have hqh2_nat : (qh0 - 1#64 - 1#64).toNat = (qh0 - 1#64).toNat - 1 := bv64_sub1_toNat hq1Pos
        have hqr2 : (qh0 - 1#64 - 1#64).toNat * d1.toNat + (rh0.toNat + 2 * d1.toNat) =
            u1.toNat * 2 ^ 64 + u0.toNat := by
          rw [hqh2_nat, show rh0.toNat + 2 * d1.toNat = (rh0.toNat + d1.toNat) + d1.toNat by omega]
          exact qr_sub1_eq hq1Pos hqr1
        have hle2 : (qh0 - 1#64 - 1#64).toNat * d0.toNat ≤
            (rh0.toNat + 2 * d1.toNat) * 2 ^ 64 + uNext.toNat := by
          have hprod := Nat.mul_lt_mul'' (qh0 - 1#64 - 1#64).isLt d0.isLt
          have h2d : 2 ^ 64 ≤ 2 * d1.toNat := pow64_eq_2_mul_pow63 ▸ Nat.mul_le_mul_left 2 hd1
          have hgeBB := Nat.mul_le_mul_right (2 ^ 64)
            (Nat.le_trans h2d (Nat.le_add_left (2 * d1.toNat) rh0.toNat))
          omega
        exact ⟨hqh2_nat ▸ hlb2, hub (qh0 - 1#64 - 1#64).isLt hqr2 hle2⟩
      · simp only [hc2, Bool.false_eq_true, ↓reduceIte]
        have hle1 :
            (qh0 - 1#64).toNat * d0.toNat ≤
              (rh0.toNat + d1.toNat) * 2 ^ 64 + uNext.toNat := by
          rw [← hrh2_nat]
          exact Classical.byContradiction fun hgt => hc2 (hcond2_iff.mpr (Nat.lt_of_not_le hgt))
        exact ⟨hqh1_nat ▸ hlb1, hub (qh0 - 1#64).isLt hqr1 hle1⟩
    · simp only [hwrap, Bool.false_eq_true, ↓reduceIte]
      have hrh2_geB : 2 ^ 64 ≤ rh0.toNat + d1.toNat :=
        bv64_add_wrap_of_ule_false (Bool.eq_false_iff.mpr hwrap)
      have hle1 :
          (qh0 - 1#64).toNat * d0.toNat ≤
            (rh0.toNat + d1.toNat) * 2 ^ 64 + uNext.toNat := by
        have hprod := Nat.mul_lt_mul'' (qh0 - 1#64).isLt d0.isLt
        have hgeBB := Nat.mul_le_mul_right (2 ^ 64) hrh2_geB
        omega
      exact ⟨hqh1_nat ▸ hlb1, hub (qh0 - 1#64).isLt hqr1 hle1⟩
  · simp only [hc1, Bool.false_eq_true, ↓reduceIte]
    have hle0 : qh0.toNat * d0.toNat ≤ rh0.toNat * 2 ^ 64 + uNext.toNat :=
      Classical.byContradiction fun hgt => hc1 (hcond1_iff.mpr (Nat.lt_of_not_le hgt))
    exact ⟨trial_q_lb0 hDpos uNext.isLt hdiv21.2 hdiv21.1 hD_lo hU_hi,
      hub qh0.isLt hdiv21.1 hle0⟩

/-! ## 5. Split-Chain 4-Limb & 1-Limb `submul_1` Identities & Post-Step Exactness -/

private theorem submul1_limb_eq (r qh h_in oi : BitVec 64) (c_in br_in : Bool) :
    let l := r * qh
    let h := BitVec.ofNat 64 (r.toNat * qh.toNat / 2 ^ 64)
    let t := l + h_in + BitVec.ofNat 64 c_in.toNat
    let c := decide (2 ^ 64 ≤ l.toNat + h_in.toNat + c_in.toNat)
    let o := oi - t - BitVec.ofNat 64 br_in.toNat
    let br := decide (oi.toNat < t.toNat + br_in.toNat)
    o.toNat + r.toNat * qh.toNat + (h_in.toNat + c_in.toNat + br_in.toNat) =
      oi.toNat + 2 ^ 64 * (h.toNat + c.toNat + br.toNat) := by
  dsimp only
  have hmul := bv64_umulw_nat r qh
  have hc := bv64_addc_nat (r * qh) h_in c_in
  have hbr := bv64_subb_eq oi (r * qh + h_in + BitVec.ofNat 64 c_in.toNat) br_in
  rw [Nat.mul_comm _ (2 ^ 64)] at hbr
  rw [Nat.mul_add, Nat.mul_add]
  generalize (2 : Nat) ^ 64 = B at hmul hc hbr ⊢
  omega

private theorem submul1_limb0_eq (r qh borrow oi : BitVec 64) :
    let l := r * qh
    let h := BitVec.ofNat 64 (r.toNat * qh.toNat / 2 ^ 64)
    let t := l + borrow + BitVec.ofNat 64 false.toNat
    let c := decide (2 ^ 64 ≤ l.toNat + borrow.toNat + false.toNat)
    let o := oi - t - BitVec.ofNat 64 false.toNat
    let br := decide (oi.toNat < t.toNat + false.toNat)
    o.toNat + r.toNat * qh.toNat + borrow.toNat =
      oi.toNat + 2 ^ 64 * (h.toNat + c.toNat + br.toNat) :=
  submul1_limb_eq r qh borrow oi false false

private theorem submul1_carry_sum_toNat {O Q' r' borrow Q M : Nat} {h : BitVec 64} {c br : Bool}
    (hM : 1 ≤ M) (hO : O < M) (hQ' : Q' < 2 ^ 64) (hr' : r' < M) (hbw : borrow < 2 ^ 64)
    (heq : O + Q' * r' + borrow = Q + M * (h.toNat + c.toNat + br.toNat)) :
    (h + 0#64 + BitVec.ofNat 64 c.toNat + 0#64 + BitVec.ofNat 64 br.toNat).toNat =
      h.toNat + c.toNat + br.toNat := by
  have hlt_tot : O + Q' * r' + borrow < M * 2 ^ 64 :=
    nat_mul_sub1_bound pow64_ge_1 hM hQ' hr' hbw hO
  have hX_lt : h.toNat + c.toNat + br.toNat < 2 ^ 64 := by
    apply Nat.lt_of_mul_lt_mul_left (a := M)
    exact Nat.lt_of_le_of_lt (heq ▸ Nat.le_add_left _ _) hlt_tot
  simp only [BitVec.add_zero, BitVec.toNat_add, bv64_bool_toNat, Nat.mod_add_mod]
  exact Nat.mod_eq_of_lt hX_lt

private theorem submul1_carry_sum_toNat_swap
    {O r' Q' borrow Q M : Nat} {h : BitVec 64} {c br : Bool}
    (hM : 1 ≤ M) (hO : O < M) (hr' : r' < M) (hQ' : Q' < 2 ^ 64) (hbw : borrow < 2 ^ 64)
    (heq : O + r' * Q' + borrow = Q + M * (h.toNat + c.toNat + br.toNat)) :
    (h + 0#64 + BitVec.ofNat 64 c.toNat + 0#64 + BitVec.ofNat 64 br.toNat).toNat =
      h.toNat + c.toNat + br.toNat :=
  submul1_carry_sum_toNat hM hO hQ' hr' hbw (by rw [Nat.mul_comm Q' r']; exact heq)

private theorem submul1_chain_step {M B S R Q bw x o' r' q q' x' : Nat}
    (h1 : S + R + bw = Q + M * x) (h2 : o' + r' * q + x = q' + B * x') :
    (S + M * o') + (R + M * (q * r')) + bw = (Q + M * q') + (M * B) * x' := by
  have h2m : M * o' + M * (q * r') + M * x = M * q' + (M * B) * x' := by
    have h := congrArg (M * ·) h2
    rwa [Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_comm r' q, ← Nat.mul_assoc M B x'] at h
  generalize M * o' = A₁, M * (q * r') = A₂, M * x = A₃, M * q' = A₄, (M * B) * x' = A₅ at h1 h2m ⊢
  omega

private theorem submul1_chain4_nat {B o0 o1 o2 o3 r0 r1 r2 r3 q q0 q1 q2 q3 bw x0 x1 x2 x3 : Nat}
    (e0 : o0 + r0 * q + bw = q0 + B * x0)
    (e1 : o1 + r1 * q + x0 = q1 + B * x1)
    (e2 : o2 + r2 * q + x1 = q2 + B * x2)
    (e3 : o3 + r3 * q + x2 = q3 + B * x3) :
    (o0 + B * (o1 + B * (o2 + B * o3))) + q * (r0 + B * (r1 + B * (r2 + B * r3))) + bw =
      (q0 + B * (q1 + B * (q2 + B * q3))) + (B * (B * (B * B))) * x3 := by
  have h0 : o0 + q * r0 + bw = q0 + B * x0 := by rwa [Nat.mul_comm q r0]
  have s1 := submul1_chain_step h0 e1
  have s2 := submul1_chain_step s1 e2
  have s3 := submul1_chain_step s2 e3
  have assoc4 : ∀ a b c d : Nat,
      a + B * (b + B * (c + B * d)) = ((a + B * b) + B * B * c) + B * B * B * d := by
    intro a b c d
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_add, ← Nat.mul_assoc B B c,
      ← Nat.mul_assoc B B (B * d), ← Nat.mul_assoc (B * B) B d, ← Nat.add_assoc, ← Nat.add_assoc]
  have q_dist : ∀ a b c d : Nat,
      q * (a + B * (b + B * (c + B * d))) =
        ((q * a + B * (q * b)) + (B * B) * (q * c)) + ((B * B) * B) * (q * d) := by
    intro a b c d
    rw [assoc4, Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_left_comm q B b,
      Nat.mul_left_comm q (B * B) c, Nat.mul_left_comm q (B * B * B) d]
  have hB4 : B * (B * (B * B)) = ((B * B) * B) * B := by
    rw [← Nat.mul_assoc B B (B * B), ← Nat.mul_assoc (B * B) B B]
  rw [assoc4 o0 o1 o2 o3, q_dist r0 r1 r2 r3, assoc4 q0 q1 q2 q3, hB4]
  exact s3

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
  have hsum := submul1_limb0_eq ri qh borrow oi
  dsimp only at hsum
  rw [submul1_carry_sum_toNat_swap pow64_ge_1 (BitVec.isLt _) ri.isLt qh.isLt borrow.isLt hsum]
  exact hsum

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
  let h0 := BitVec.ofNat 64 (r0.toNat * qh.toNat / 2 ^ 64)
  let t0 := r0 * qh + borrow + BitVec.ofNat 64 false.toNat
  let c0 := decide (2 ^ 64 ≤ (r0 * qh).toNat + borrow.toNat + false.toNat)
  let o0 := q0 - t0 - BitVec.ofNat 64 false.toNat
  let br0 := decide (q0.toNat < t0.toNat + false.toNat)
  let h1 := BitVec.ofNat 64 (r1.toNat * qh.toNat / 2 ^ 64)
  let t1 := r1 * qh + h0 + BitVec.ofNat 64 c0.toNat
  let c1 := decide (2 ^ 64 ≤ (r1 * qh).toNat + h0.toNat + c0.toNat)
  let o1 := q1 - t1 - BitVec.ofNat 64 br0.toNat
  let br1 := decide (q1.toNat < t1.toNat + br0.toNat)
  let h2 := BitVec.ofNat 64 (r2.toNat * qh.toNat / 2 ^ 64)
  let t2 := r2 * qh + h1 + BitVec.ofNat 64 c1.toNat
  let c2 := decide (2 ^ 64 ≤ (r2 * qh).toNat + h1.toNat + c1.toNat)
  let o2 := q2 - t2 - BitVec.ofNat 64 br1.toNat
  let br2 := decide (q2.toNat < t2.toNat + br1.toNat)
  let h3 := BitVec.ofNat 64 (r3.toNat * qh.toNat / 2 ^ 64)
  let t3 := r3 * qh + h2 + BitVec.ofNat 64 c2.toNat
  let c3 := decide (2 ^ 64 ≤ (r3 * qh).toNat + h2.toNat + c2.toNat)
  let o3 := q3 - t3 - BitVec.ofNat 64 br2.toNat
  let br3 := decide (q3.toNat < t3.toNat + br2.toNat)
  have e0 := submul1_limb0_eq r0 qh borrow q0
  have e1 := submul1_limb_eq r1 qh h0 q1 c0 br0
  have e2 := submul1_limb_eq r2 qh h1 q2 c1 br1
  have e3 := submul1_limb_eq r3 qh h2 q3 c2 br2
  dsimp only [h0, t0, c0, o0, br0, h1, t1, c1, o1, br1, h2, t2, c2, o2, br2,
    h3, t3, c3, o3, br3] at e0 e1 e2 e3
  have hcomb : limbsVal [o0, o1, o2, o3] + qh.toNat * limbsVal [r0, r1, r2, r3] + borrow.toNat =
      limbsVal [q0, q1, q2, q3] + 2 ^ (64 * 4) * (h3.toNat + c3.toNat + br3.toNat) := by
    simp only [limbsVal_cons, limbsVal_nil, Nat.mul_zero, Nat.add_zero, pow64_mul4_eq]
    exact submul1_chain4_nat e0 e1 e2 e3
  have hrLt : limbsVal [r0, r1, r2, r3] < 2 ^ (64 * 4) := by
    simpa using limbsVal_lt_pow [r0, r1, r2, r3]
  have hoLt : limbsVal [o0, o1, o2, o3] < 2 ^ (64 * 4) := by
    simpa using limbsVal_lt_pow [o0, o1, o2, o3]
  have hb2 := submul1_carry_sum_toNat (Nat.two_pow_pos _) hoLt qh.isLt hrLt borrow.isLt hcomb
  rw [hb2]
  exact hcomb

private theorem divmod_qstep_true {u1 qh borrow : BitVec 64}
    {U_lo U_new U_add D P : Nat} {cy : Bool}
    (hDpos : 0 < D) (hDlt : D < P) (hUnew_lt : U_new < P) (hUadd_lt : U_add < P)
    (hgt : u1.ult borrow = true)
    (hqBounds : (u1.toNat * P + U_lo) / D ≤ qh.toNat ∧ qh.toNat ≤ (u1.toNat * P + U_lo) / D + 1)
    (hsub : U_new + qh.toNat * D = U_lo + P * borrow.toNat)
    (hadd : U_add + (if cy then 1 else 0) * P = U_new + D) :
    let U := u1.toNat * P + U_lo
    (qh - 1#64).toNat = U / D ∧ U_add = U % D ∧ U_add < D := by
  dsimp only
  generalize hUdef : u1.toNat * P + U_lo = U at hqBounds ⊢
  have hdm : D * (U / D) + U % D = U := Nat.div_add_mod U D
  have hmodLt : U % D < D := Nat.mod_lt U hDpos
  rw [Nat.mul_comm D (U / D)] at hdm
  rw [BitVec.ult, decide_eq_true_eq] at hgt
  have hqD_gt : U < qh.toNat * D := by
    have hm : (u1.toNat + 1) * P ≤ borrow.toNat * P := Nat.mul_le_mul_right _ hgt
    rw [Nat.add_mul, Nat.one_mul] at hm
    rw [Nat.mul_comm P borrow.toNat] at hsub
    omega
  have hq_gt : U / D < qh.toNat := (Nat.div_lt_iff_lt_mul hDpos).mpr hqD_gt
  have hq_eq : qh.toNat = U / D + 1 := by omega
  have hq1_nat : (qh - 1#64).toNat = U / D := by
    have hle1 : 1 ≤ qh.toNat := by rw [hq_eq]; exact Nat.succ_pos _
    rw [bv64_sub1_toNat hle1, hq_eq, Nat.add_sub_cancel]
  have hbr_eq : borrow.toNat = u1.toNat + 1 := by
    have hqD_eq : qh.toNat * D = U + (D - U % D) := by rw [hq_eq, Nat.add_mul, Nat.one_mul]; omega
    have h1 : U_new + (D - U % D) + u1.toNat * P = borrow.toNat * P := by
      rw [Nat.mul_comm P borrow.toNat, hqD_eq] at hsub; omega
    refine Classical.byContradiction fun hne => ?_
    have hm := Nat.mul_le_mul_right P (show u1.toNat + 2 ≤ borrow.toNat by omega)
    rw [Nat.add_mul] at hm; omega
  have hUnD : U_new + D = U % D + P := by
    rw [hq_eq, Nat.add_mul, Nat.one_mul, hbr_eq, Nat.mul_add, Nat.mul_one,
      Nat.mul_comm P u1.toNat] at hsub
    omega
  have hcyT : cy = true := by
    cases cy
    · simp at hadd; omega
    · rfl
  simp only [hcyT, ↓reduceIte, Nat.one_mul] at hadd
  exact ⟨hq1_nat, by omega, by omega⟩

private theorem divmod_qstep_false {u1 qh borrow : BitVec 64}
    {U_lo U_new D P : Nat}
    (hDpos : 0 < D) (hDlt : D < P)
    (hle : u1.ult borrow = false)
    (hqBounds : (u1.toNat * P + U_lo) / D ≤ qh.toNat ∧ qh.toNat ≤ (u1.toNat * P + U_lo) / D + 1)
    (hsub : U_new + qh.toNat * D = U_lo + P * borrow.toNat) :
    let U := u1.toNat * P + U_lo
    qh.toNat = U / D ∧ U_new = U % D ∧ U_new < D := by
  dsimp only
  generalize hUdef : u1.toNat * P + U_lo = U at hqBounds ⊢
  have hdm : D * (U / D) + U % D = U := Nat.div_add_mod U D
  have hmodLt : U % D < D := Nat.mod_lt U hDpos
  rw [Nat.mul_comm D (U / D)] at hdm
  rw [BitVec.ult, decide_eq_false_iff_not] at hle
  have hbrLe : borrow.toNat ≤ u1.toNat := Nat.le_of_not_lt hle
  have hqD_le : qh.toNat * D ≤ U := by
    have hm := Nat.mul_le_mul_right P hbrLe
    rw [Nat.mul_comm P borrow.toNat] at hsub
    omega
  have hq_le : qh.toNat ≤ U / D := (Nat.le_div_iff_mul_le hDpos).mpr hqD_le
  have hq_eq : qh.toNat = U / D := by omega
  have hbr_eq : borrow.toNat = u1.toNat := by
    refine Classical.byContradiction fun hne => ?_
    have hm := Nat.mul_le_mul_right P (show borrow.toNat + 1 ≤ u1.toNat by omega)
    rw [Nat.add_mul, Nat.one_mul] at hm
    rw [Nat.mul_comm P borrow.toNat, hq_eq] at hsub
    omega
  rw [hq_eq, hbr_eq, Nat.mul_comm P u1.toNat] at hsub
  exact ⟨hq_eq, by omega, by omega⟩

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
      qh.toNat = U / D ∧ U_new = U % D ∧ U_new < D) :=
  ⟨fun hgt => divmod_qstep_true hDpos hDlt hUnew_lt hUadd_lt hgt hqBounds hsub hadd,
   fun hle => divmod_qstep_false hDpos hDlt hle hqBounds hsub⟩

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
  have hsTo : (BitVec.ofNat 64 s).toNat = s := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hsLt pow64_gt_64)]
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
    show 2 ^ (64 * i) * (v.toNat * 2 ^ s) = 2 ^ (64 * i) * v.toNat * 2 ^ s by
      rw [Nat.mul_assoc]] at h1
  calc qPrev + 2 ^ (64 * i) * ((v <<< s) ||| carry).toNat +
        2 ^ (64 * (i + 1)) * (v >>> (64#64 - BitVec.ofNat 64 s).toNat).toNat
      = qPrev + (2 ^ (64 * i) * ((v <<< s) ||| carry).toNat +
          2 ^ (64 * (i + 1)) * (v >>> (64#64 - BitVec.ofNat 64 s).toNat).toNat) :=
        Nat.add_assoc _ _ _
    _ = qPrev + (2 ^ (64 * i) * v.toNat * 2 ^ s + 2 ^ (64 * i) * carry.toNat) := by rw [h1]
    _ = (qPrev + 2 ^ (64 * i) * carry.toNat) + 2 ^ (64 * i) * v.toNat * 2 ^ s := by
        rw [Nat.add_comm (2 ^ (64 * i) * v.toNat * 2 ^ s), ← Nat.add_assoc]
    _ = (aPrev + 2 ^ (64 * i) * v.toNat) * 2 ^ s := by rw [hinv, Nat.add_mul]

private theorem bv64_ushiftRight_testBit (v : BitVec 64) {s r : Nat} :
    (v >>> s).toNat.testBit r = if r + s < 64 then v.toNat.testBit (s + r) else false := by
  rw [BitVec.toNat_ushiftRight, Nat.testBit_shiftRight]
  by_cases hlt : r + s < 64
  · simp only [hlt, ↓reduceIte]
  · simp only [hlt, ↓reduceIte]
    exact nat_testBit_false_of_lt
      (Nat.lt_of_lt_of_le v.isLt (Nat.pow_le_pow_right Nat.two_pos (by omega)))

private theorem bv64_shiftLeft_testBit (v : BitVec 64) {s r : Nat} (hr : r < 64) :
    (v <<< s).toNat.testBit r = if r < s then false else v.toNat.testBit (r - s) := by
  rw [BitVec.toNat_shiftLeft, Nat.testBit_mod_two_pow, decide_eq_true hr, Bool.true_and,
    Nat.testBit_shiftLeft]
  by_cases hlt : r < s
  · simp only [hlt, ↓reduceIte, decide_eq_false (by omega : ¬ (s ≤ r)), Bool.false_and]
  · simp only [hlt, ↓reduceIte, decide_eq_true (by omega : s ≤ r), Bool.true_and]

private theorem nat_add_div_mod_lt {k s : Nat} (h : k % 64 + s < 64) :
    (s + k) / 64 = k / 64 ∧ (s + k) % 64 = s + k % 64 := by
  have hk : s + k = 64 * (k / 64) + (s + k % 64) := by have hdm := Nat.div_add_mod k 64; omega
  rw [hk, Nat.mul_add_div (by decide : 0 < 64),
    Nat.div_eq_of_lt (by omega : s + k % 64 < 64), Nat.add_zero,
    Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : s + k % 64 < 64)]
  exact ⟨rfl, rfl⟩

private theorem nat_add_div_mod_ge {k s : Nat} (hs : s < 64) (h : 64 ≤ k % 64 + s) :
    (s + k) / 64 = k / 64 + 1 ∧ (s + k) % 64 = k % 64 + s - 64 := by
  have hk := Nat.mod_lt k (by decide : 0 < 64)
  have heq : s + k = 64 * (k / 64 + 1) + (k % 64 + s - 64) := by
    have hdm := Nat.div_add_mod k 64; omega
  rw [heq, Nat.mul_add_div (by decide : 0 < 64),
    Nat.div_eq_of_lt (by omega : k % 64 + s - 64 < 64), Nat.add_zero,
    Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : k % 64 + s - 64 < 64)]
  exact ⟨rfl, rfl⟩

private theorem nat_sub_div_mod_lo {i k s : Nat} (hi0 : 0 < i) (hk : k < s) (hs : s < 64) :
    (64 * i + k - s) / 64 = i - 1 ∧ (64 * i + k - s) % 64 = 64 - s + k := by
  have heq : 64 * i + k - s = 64 * (i - 1) + (64 - s + k) := by omega
  rw [heq, Nat.mul_add_div (by decide : 0 < 64),
    Nat.div_eq_of_lt (by omega : 64 - s + k < 64), Nat.add_zero,
    Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : 64 - s + k < 64)]
  exact ⟨rfl, rfl⟩

private theorem nat_sub_div_mod_hi {i k s : Nat} (hk : s ≤ k) (hk64 : k < 64) :
    (64 * i + k - s) / 64 = i ∧ (64 * i + k - s) % 64 = k - s := by
  have heq : 64 * i + k - s = 64 * i + (k - s) := by omega
  rw [heq, Nat.mul_add_div (by decide : 0 < 64),
    Nat.div_eq_of_lt (by omega : k - s < 64), Nat.add_zero,
    Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : k - s < 64)]
  exact ⟨rfl, rfl⟩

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
  have hrLt : k % 64 < 64 := Nat.mod_lt _ (by omega)
  by_cases hj : k / 64 < nb
  · simp only [hj, ↓reduceDIte]
    by_cases hj1 : k / 64 + 1 < nb
    · rw [hinit (k / 64) hj1, BitVec.toNat_or, Nat.testBit_or,
        bv64_ushiftRight_testBit _, bv64_shiftLeft_testBit _ hrLt]
      by_cases hrs : k % 64 + s < 64
      · obtain ⟨hdiv, hmod⟩ := nat_add_div_mod_lt hrs
        have hltL : k % 64 < 64 - s := by omega
        simp only [hrs, ↓reduceIte, hltL, Bool.or_false, hdiv, hmod, hj, ↓reduceDIte]
      · obtain ⟨hdiv, hmod⟩ := nat_add_div_mod_ge hsLt (Nat.le_of_not_lt hrs)
        have hnotL : ¬ (k % 64 < 64 - s) := by omega
        have hsub : k % 64 - (64 - s) = k % 64 + s - 64 := by omega
        simp only [hrs, ↓reduceIte, hnotL, Bool.false_or, hsub, hdiv, hmod, hj1, ↓reduceDIte]
    · have hjEq : k / 64 = nb - 1 := by omega
      simp only [hjEq]
      rw [hlast, bv64_ushiftRight_testBit _]
      by_cases hrs : k % 64 + s < 64
      · obtain ⟨hdiv, hmod⟩ := nat_add_div_mod_lt hrs
        have hltNb : nb - 1 < nb := by omega
        simp only [hrs, ↓reduceIte, hdiv, hjEq, hmod, hltNb, ↓reduceDIte]
      · have hgeNb : ¬ (s + k) / 64 < nb := by
          obtain ⟨hdiv, _⟩ := nat_add_div_mod_ge hsLt (Nat.le_of_not_lt hrs); omega
        simp only [hrs, ↓reduceIte, hgeNb, ↓reduceDIte]
  · have hgeNb : ¬ (s + k) / 64 < nb := by
      have hk := Nat.div_add_mod k 64; omega
    simp only [hj, ↓reduceDIte, hgeNb, ↓reduceDIte]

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
    · simp only [decide_eq_true hk, Bool.true_and, ← Nat.shiftRight_eq_div_pow,
        Nat.testBit_shiftRight,
        ← Nat.shiftLeft_eq, Nat.testBit_shiftLeft, BitVec.toNat_or, Nat.testBit_or,
        bv64_shiftLeft_testBit _ hk]
      by_cases hks : k < s
      · simp only [hks, ↓reduceIte, Bool.false_or]
        by_cases hi0 : 0 < i
        · have hgeS : s ≤ 64 * i + k := by omega
          obtain ⟨hdiv, hmod'⟩ := nat_sub_div_mod_lo hi0 hks hsLt
          have hltNb : i - 1 < na := by omega
          simp only [hi0, ↓reduceDIte, bv64_ushiftRight_testBit _,
            show k + (64 - s) < 64 by omega, ↓reduceIte, decide_eq_true hgeS, Bool.true_and,
            limbsVal_take_testBit _ hna, hdiv, hmod', hltNb]
        · have hiEq : i = 0 := Nat.eq_zero_of_not_pos hi0
          have hnotS : ¬ (s ≤ 64 * i + k) := by omega
          simp only [hi0, ↓reduceDIte, BitVec.toNat_ofNat, Nat.zero_mod, Nat.zero_testBit,
            decide_eq_false hnotS, Bool.false_and]
      · have hgeS : s ≤ 64 * i + k := by omega
        obtain ⟨hdiv, hmod'⟩ := nat_sub_div_mod_hi (i := i) (Nat.le_of_not_lt hks) hk
        have hright :
            (if h : 0 < i then (aXs[i - 1]'(by omega)) >>> (64 - s) else 0#64).toNat.testBit k =
              false := by
          by_cases hi0 : 0 < i
          · simp only [hi0, ↓reduceDIte, bv64_ushiftRight_testBit _]
            split
            · omega
            · rfl
          · simp only [hi0, ↓reduceDIte, BitVec.toNat_ofNat, Nat.zero_mod, Nat.zero_testBit]
        simp only [hks, ↓reduceIte, hright, Bool.or_false, decide_eq_true hgeS, Bool.true_and,
          limbsVal_take_testBit _ hna, hdiv, hmod', hi, ↓reduceDIte]
    · simp only [decide_eq_false hk, Bool.false_and]
      symm
      exact nat_testBit_false_of_lt
        (Nat.lt_of_lt_of_le (BitVec.isLt _) (Nat.pow_le_pow_right Nat.two_pos (by omega)))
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
