/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache License 2.0; see LICENSE.
-/
module

public import Kraken.Float.ArchFloatCore
public import Kraken.Float.NondetFloatCore
public import Kraken.Float.SpecEval.Core

@[expose] public section

/-!
# RoundToOdd: Boldo & Melquiond (2008) Double-Rounding-Free Theorem for `.rto`

Formalizes Boldo & Melquiond (2008) in `ArchFloatCore`:
1. `WiderFormat fw fn` (`mant_ge`, `minExp_le` with `- 2` so subnormal midpoints are even,
   `emax_ge`), instantiated for `F64→F32`, `F128→F64`, `F32→F16`, `F64→BF16`.
2. `rto_no_double_rounding` and `realizeMode` WP corollaries (`add`, `mul`, `div`), plus
   concrete `F64→F32` and `F128→F64` instantiations.
3. Concrete `F64→F32` counterexample (`q = 1 + 3 * 2^-24 - 2^-54`) showing `.rne` suffers
   double rounding while `.rto` avoids it.
-/

namespace RoundToOdd

open Float.Model
open NondetFloatCore (Bits Val Representable emin emax maxFinite binary16 bfloat16 binary128
  F32 F64 F128)
open ArchFloatCore (Mode halfMaxUlp zeroSign OverflowsToInf RoundsMode RoundsWithFlush
  realizeMode)
open SpecEval (infMag maxFinMag magBits magVal magBits_fields magBits_toRat? magBits_of_fin
  magVal_zero magVal_maxFin magVal_mono magVal_strictMono minNormalMag_le_maxFinMag
  bits_toRat?_eq_some_iff bits_toRat?_eq_zero_iff bits_toRat?_inj_nonzero bits_val_inj_nonNaN
  bits_zero_fields representable_abs_le_maxFinite bracketRat bracketRat_nonzero_spec exactSign
  overflowsToInfBool overflowsToInfBool_iff roundsModeEval roundsMode_iff_eq rat_zpow_pos
  rat_zpow_mono rat_pow2_mul minExponent_eq two_pow_expBits two_pow_mantBits
  one_lt_maxFinite halfMaxUlp_pos bias_pos)

/-! ## 1. Format Widening Predicate (`WiderFormat`) -/

/-- Sufficient widening relation ensuring every narrow representable value, adjacent midpoint,
and overflow threshold `±(maxFinite fn + halfMaxUlp fn)` has an even significand in `fw`. -/
structure WiderFormat (fw fn : Format) : Prop where
  mant_ge : fn.mantissaBits + 2 ≤ fw.mantissaBits
  minExp_le : fw.minExponent ≤ fn.minExponent - 2
  emax_ge : emax fn + 1 ≤ emax fw

theorem widerFormat_f64_f32 : WiderFormat .binary64 .binary32 := ⟨by decide, by decide, by decide⟩
theorem widerFormat_f128_f64 : WiderFormat binary128 .binary64 := ⟨by decide, by decide, by decide⟩
theorem widerFormat_f32_f16 : WiderFormat .binary32 binary16 := ⟨by decide, by decide, by decide⟩
theorem widerFormat_f64_bf16 : WiderFormat .binary64 bfloat16 := ⟨by decide, by decide, by decide⟩

/-! ## 2. Even-Significand Representability in Wider Formats -/

/-- `t : Rat` is representable in format `f` by a finite bit pattern with even mantissa. -/
def EvenRep (f : Format) (t : Rat) : Prop :=
  ∃ b : Bits f, b.toRat? = some t ∧ b.mant.toNat % 2 = 0

theorem evenRep_zero (f : Format) : EvenRep f 0 :=
  ⟨magBits f false 0, by rw [magBits_toRat? false (Nat.zero_le _), magVal_zero]; rfl,
    by obtain ⟨_, _, hm⟩ := magBits_fields (f := f) false (Nat.zero_le (maxFinMag f)); simp [hm]⟩

theorem evenRep_neg {f : Format} {t : Rat} (h : EvenRep f t) : EvenRep f (-t) := by
  rcases h with ⟨b, hb, heven⟩
  obtain ⟨k, hk, hbk, hval⟩ := magBits_of_fin (bits_toRat?_eq_some_iff.mp hb)
  obtain ⟨_, _, hm1⟩ := magBits_fields (f := f) b.sign hk
  obtain ⟨_, _, hm2⟩ := magBits_fields (f := f) (!b.sign) hk
  rw [hbk] at heven
  refine ⟨magBits f (!b.sign) k, ?_, by omega⟩
  rw [magBits_toRat? (!b.sign) hk]; cases hs : b.sign <;> simp [hs] at hval ⊢ <;> grind

private theorem evenRep_signed {f : Format} {t : Rat} (s : Bool) (h : EvenRep f t) :
    EvenRep f (if s then -t else t) := by
  cases s; exact h; exact evenRep_neg h

private theorem two_zpow_succ (e : Int) : (2 : Rat) ^ e = (2 : Rat) * (2 : Rat) ^ (e - 1) := by
  have h := Rat.zpow_add (q := (2 : Rat)) (by decide) (m := (1 : Int)) (n := e - 1)
  rw [show (1 : Int) + (e - 1) = e by omega, show (2 : Rat) ^ (1 : Int) = 2 by decide] at h
  exact h

private theorem maxFinite_lt_two_pow (f : Format) : maxFinite f < (2 : Rat) ^ (emax f + 1) := by
  unfold maxFinite
  have h := Rat.mul_lt_mul_of_pos_right
    (Rat.natCast_lt_natCast.mpr (Nat.sub_lt (Nat.two_pow_pos f.mantissaBits) (by decide : 0 < 1)))
    (rat_zpow_pos (emax f - f.mantissaBitsWithoutImplicit))
  rw [rat_pow2_mul, show (f.mantissaBits : Int) + (emax f - f.mantissaBitsWithoutImplicit) =
    emax f + 1 by unfold Format.mantissaBits; omega] at h
  exact h

private theorem maxFinite_add_halfMaxUlp_eq (f : Format) :
    maxFinite f + halfMaxUlp f =
      ((2 * (2 ^ f.mantissaBits - 1) + 1 : Nat) : Rat) *
      (2 : Rat) ^ (emax f - f.mantissaBitsWithoutImplicit - 1) := by
  unfold maxFinite halfMaxUlp
  rw [two_zpow_succ (emax f - f.mantissaBitsWithoutImplicit), Rat.natCast_add, Rat.natCast_mul]
  grind

private theorem two_pow_even {k : Nat} (hk : 1 ≤ k) : (2 ^ k) % 2 = 0 := by
  rw [show 2 ^ k = 2 * 2 ^ (k - 1) by rw [← Nat.pow_succ']; congr 1; omega]; omega

/-- Any positive dyadic `M * 2^e` with `M < 2^(fn.mantissaBits + 1)`, `fn.minExponent - 1 ≤ e`,
and `M * 2^e < 2^(emax fn + 1)` is representable in `fw` with an even mantissa. -/
private theorem dyadic_evenRep_wider {fw fn : Format} (hW : WiderFormat fw fn)
    {M : Nat} {e : Int} (hM0 : 0 < M) (hMlt : M < 2 ^ (fn.mantissaBits + 1))
    (heLo : fn.minExponent - 1 ≤ e)
    (hUpper : (M : Rat) * (2 : Rat) ^ e < (2 : Rat) ^ (emax fn + 1)) :
    EvenRep fw ((M : Rat) * (2 : Rat) ^ e) := by
  let mw := fw.mantissaBitsWithoutImplicit
  let P := 2 ^ mw
  let p := Nat.log2 M
  have hPpos : 0 < P := Nat.two_pow_pos mw
  have hpLe : 2 ^ p ≤ M := Nat.log2_self_le (Nat.ne_of_gt hM0)
  have hpLt : M < 2 ^ (p + 1) := Nat.lt_log2_self
  have hpBound : p ≤ mw - 1 := by
    have : p < fn.mantissaBits + 1 := Classical.byContradiction fun h => by
      have := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : fn.mantissaBits + 1 ≤ p); omega
    have := hW.mant_ge; have : fw.mantissaBits = 1 + mw := rfl; omega
  have hELeMax : e + p ≤ emax fw := by
    have h1 : (2 : Rat) ^ (e + p) ≤ (M : Rat) * (2 : Rat) ^ e := by
      rw [show (2 : Rat) ^ (e + p) = ((2 ^ p : Nat) : Rat) * (2 : Rat) ^ e by
        rw [rat_pow2_mul]; congr 1; omega]
      exact Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr hpLe)
        (Rat.le_of_lt (rat_zpow_pos e))
    have := hW.emax_ge
    exact Classical.byContradiction fun h => by
      have := rat_zpow_mono (by omega : emax fn + 1 ≤ e + p); grind
  by_cases hNorm : emin fw ≤ e + p
  · let ef := (e + p + fw.exponentBias).toNat
    let sh := mw - p
    let mf := M * 2 ^ sh - P
    have hExpLe : ef ≤ 2 ^ fw.exponentBits - 2 := by
      have := two_pow_expBits fw; unfold emax at hELeMax; omega
    have hScaledLo : P ≤ M * 2 ^ sh := by
      have h := Nat.mul_le_mul_right (2 ^ sh) hpLe
      rwa [← Nat.pow_add, show p + sh = mw by omega] at h
    have hScaledHi : M * 2 ^ sh < 2 * P := by
      have h := Nat.mul_lt_mul_of_pos_right hpLt (Nat.two_pow_pos sh)
      rwa [← Nat.pow_add, show p + 1 + sh = mw + 1 by omega, Nat.pow_succ'] at h
    have hkLe : ef * P + mf ≤ maxFinMag fw := by
      unfold maxFinMag infMag
      have : 4 ≤ 2 ^ fw.exponentBits := by
        simpa using Nat.pow_le_pow_right (by decide : 0 < 2) fw.he
      have := Nat.mul_le_mul_right P hExpLe
      have : (2 ^ fw.exponentBits - 2) * P + P = (2 ^ fw.exponentBits - 1) * P := by
        rw [← Nat.succ_mul]; congr 1; omega
      change ef * P + mf ≤ (2 ^ fw.exponentBits - 1) * P - 1; omega
    have hkDiv : (ef * P + mf) / P = ef := by
      rw [Nat.mul_comm, Nat.mul_add_div hPpos, Nat.div_eq_of_lt (by omega : mf < P), Nat.add_zero]
    have hkMod : (ef * P + mf) % P = mf := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : mf < P)]
    refine ⟨magBits fw false (ef * P + mf), ?_, ?_⟩
    · rw [magBits_toRat? false hkLe]
      simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq]
      unfold magVal
      dsimp only
      rw [hkDiv, hkMod]
      simp only [beq_eq_false_iff_ne.mpr (by unfold emin at hNorm; omega : ef ≠ 0),
        Bool.false_eq_true, ↓reduceIte]
      rw [show P + mf = M * 2 ^ sh by omega, Rat.natCast_mul, Rat.mul_assoc, rat_pow2_mul]
      congr 2
      unfold emin at hNorm
      omega
    · obtain ⟨_, _, hm⟩ := magBits_fields (f := fw) false hkLe
      have hmw : 1 ≤ mw := fw.hm
      have h2 : P % 2 = 0 := two_pow_even hmw
      have h3 : (M * 2 ^ sh) % 2 = 0 := by rw [Nat.mul_mod, two_pow_even (by omega : 1 ≤ sh)]; simp
      rw [hm.trans hkMod]
      omega
  · let sh := (e - fw.minExponent).toNat
    have hShPos : 1 ≤ sh := by have := hW.minExp_le; omega
    have hEqVal : ((M * 2 ^ sh : Nat) : Rat) * (2 : Rat) ^ fw.minExponent =
        (M : Rat) * (2 : Rat) ^ e := by
      rw [Rat.natCast_mul, Rat.mul_assoc, rat_pow2_mul]; congr 2; omega
    have hkLtP : M * 2 ^ sh < P := by
      have hMlt2 := Rat.mul_lt_mul_of_pos_right (Rat.natCast_lt_natCast.mpr hpLt) (rat_zpow_pos e)
      rw [rat_pow2_mul] at hMlt2
      have : (2 : Rat) ^ ((p + 1 : Nat) + e) ≤ (2 : Rat) ^ emin fw := rat_zpow_mono (by omega)
      have : (P : Rat) * (2 : Rat) ^ fw.minExponent = (2 : Rat) ^ emin fw := by
        show ((2 ^ mw : Nat) : Rat) * (2 : Rat) ^ fw.minExponent = (2 : Rat) ^ emin fw
        rw [rat_pow2_mul, minExponent_eq fw]; congr 1; omega
      exact Rat.natCast_lt_natCast.mp (Classical.byContradiction fun hge => by
        have := Rat.mul_le_mul_of_nonneg_right (show (P : Rat) ≤ (M * 2 ^ sh : Nat) by grind)
          (Rat.le_of_lt (rat_zpow_pos fw.minExponent)); grind)
    have hkLe : M * 2 ^ sh ≤ maxFinMag fw :=
      Nat.le_trans (Nat.le_of_lt hkLtP) (minNormalMag_le_maxFinMag fw)
    refine ⟨magBits fw false (M * 2 ^ sh), ?_, ?_⟩
    · rw [magBits_toRat? false hkLe]
      simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq]
      unfold magVal
      dsimp only
      rw [Nat.div_eq_of_lt hkLtP, Nat.mod_eq_of_lt hkLtP]
      simpa using hEqVal
    · obtain ⟨_, _, hm⟩ := magBits_fields (f := fw) false hkLe
      rw [hm, Nat.mod_eq_of_lt hkLtP, Nat.mul_mod, two_pow_even hShPos]
      simp

/-- Shared dyadic representation for both `magVal fn k` and `magVal fn (k + 1)` with a common
exponent `e`, unifying `evenRep_of_representable` and `evenRep_midpoint`. -/
private theorem magVal_pair_dyadic (fn : Format) (k : Nat) :
    ∃ M : Nat, ∃ e : Int,
      (k = 0 ∨ 0 < M) ∧ M < 2 ^ fn.mantissaBits ∧ fn.minExponent ≤ e ∧
      magVal fn k = (M : Rat) * (2 : Rat) ^ e ∧
      magVal fn (k + 1) = ((M + 1 : Nat) : Rat) * (2 : Rat) ^ e := by
  let P := 2 ^ fn.mantissaBitsWithoutImplicit
  have hPpos : 0 < P := Nat.two_pow_pos _
  have hmkLt : k % P < P := Nat.mod_lt k hPpos
  have h2m := two_pow_mantBits fn
  have hkEq : k = (k / P) * P + k % P := by
    have := Nat.div_add_mod k P; rw [Nat.mul_comm] at this; exact this.symm
  have hNext : if k % P + 1 < P then (k + 1) / P = k / P ∧ (k + 1) % P = k % P + 1
      else (k + 1) / P = k / P + 1 ∧ (k + 1) % P = 0 := by
    split
    · rename_i hlt
      have hk1 : k + 1 = P * (k / P) + (k % P + 1) := by rw [Nat.mul_comm]; omega
      exact ⟨by rw [hk1, Nat.mul_add_div hPpos, Nat.div_eq_of_lt hlt, Nat.add_zero],
        by rw [hk1, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]⟩
    · have hk1 : k + 1 = (k / P + 1) * P := by rw [Nat.succ_mul]; omega
      exact ⟨by rw [hk1, Nat.mul_div_cancel _ hPpos], by rw [hk1, Nat.mul_mod_left]⟩
  have hP : 2 ^ fn.mantissaBitsWithoutImplicit = P := rfl
  by_cases hek : k / P = 0
  · refine ⟨k % P, fn.minExponent, by rw [hek] at hkEq; omega, by omega, Int.le_refl _, ?_, ?_⟩
    · unfold magVal; dsimp only; rw [hP, hek]; simp
    · by_cases hlt : k % P + 1 < P
      · simp only [hlt, ↓reduceIte] at hNext
        unfold magVal; dsimp only; rw [hP, hNext.1, hNext.2, hek]; simp
      · simp only [hlt, ↓reduceIte] at hNext
        unfold magVal; dsimp only; rw [hP, hNext.1, hNext.2, hek]
        simp only [Nat.zero_add, beq_iff_eq, show (1 : Nat) ≠ 0 by decide, ↓reduceIte,
          Nat.add_zero]
        rw [show k % P + 1 = P by omega, minExponent_eq fn]; unfold emin; rfl
  · have hge1 : 1 ≤ k / P := Nat.pos_of_ne_zero hek
    refine ⟨P + k % P, ((k / P : Nat) : Int) - fn.exponentBias - fn.mantissaBitsWithoutImplicit,
      Or.inr (by omega), by omega, by rw [minExponent_eq fn]; unfold emin; omega, ?_, ?_⟩
    · unfold magVal; dsimp only; rw [hP]
      simp only [beq_eq_false_iff_ne.mpr hek, Bool.false_eq_true, ↓reduceIte]
    · by_cases hlt : k % P + 1 < P
      · simp only [hlt, ↓reduceIte] at hNext
        unfold magVal; dsimp only; rw [hP, hNext.1, hNext.2]
        simp only [beq_eq_false_iff_ne.mpr hek, Bool.false_eq_true, ↓reduceIte]; congr 2
      · simp only [hlt, ↓reduceIte] at hNext
        unfold magVal; dsimp only; rw [hP, hNext.1, hNext.2]
        simp only [beq_eq_false_iff_ne.mpr (Nat.succ_ne_zero _), Nat.add_zero]
        rw [show P + k % P + 1 = 2 * P by omega, Rat.natCast_mul, Rat.mul_comm ((2 : Nat) : Rat),
          Rat.mul_assoc]
        congr 1
        rw [two_zpow_succ (((k / P + 1 : Nat) : Int) - fn.exponentBias -
          fn.mantissaBitsWithoutImplicit),
          show (((k / P + 1 : Nat) : Int) - fn.exponentBias -
            fn.mantissaBitsWithoutImplicit) - 1 =
            ((k / P : Nat) : Int) - fn.exponentBias - fn.mantissaBitsWithoutImplicit by omega]; rfl

/-- Every narrow representable value is representable in `fw` with an even mantissa. -/
theorem evenRep_of_representable {fw fn : Format} (hW : WiderFormat fw fn) {y : Rat}
    (hy : Representable fn y) : EvenRep fw y := by
  rcases hy with ⟨a, ha⟩
  obtain ⟨k, hk, _, hval⟩ := magBits_of_fin (bits_toRat?_eq_some_iff.mp ha)
  by_cases hk0 : k = 0
  · subst hk0; rw [magVal_zero] at hval
    rw [show y = 0 by cases h : a.sign <;> simp [h] at hval <;> grind]; exact evenRep_zero fw
  · obtain ⟨M, e, hM0, hMlt, heLo, hmv, _⟩ := magVal_pair_dyadic fn k
    have hUpper : (M : Rat) * (2 : Rat) ^ e < (2 : Rat) ^ (emax fn + 1) := by
      have : magVal fn k ≤ maxFinite fn := by rw [← magVal_maxFin fn]; exact magVal_mono hk
      have := maxFinite_lt_two_pow fn; grind
    rw [hval, hmv]
    exact evenRep_signed a.sign (dyadic_evenRep_wider hW (hM0.resolve_left hk0)
      (by rw [Nat.pow_succ]; omega) (by omega) hUpper)

/-- Every midpoint between two adjacent narrow representable values is representable in `fw` with
an even mantissa. -/
theorem evenRep_midpoint {fw fn : Format} (hW : WiderFormat fw fn) (s : Bool)
    {k : Nat} (hk : k + 1 ≤ maxFinMag fn) :
    EvenRep fw (if s then -((magVal fn k + magVal fn (k + 1)) / 2)
      else (magVal fn k + magVal fn (k + 1)) / 2) := by
  obtain ⟨M, e, _, hMlt, heLo, hmv1, hmv2⟩ := magVal_pair_dyadic fn k
  have hMidEq : (magVal fn k + magVal fn (k + 1)) / 2 =
      ((2 * M + 1 : Nat) : Rat) * (2 : Rat) ^ (e - 1) := by
    rw [hmv1, hmv2, two_zpow_succ e, Rat.natCast_add, Rat.natCast_add, Rat.natCast_mul]; grind
  have hUpper : ((2 * M + 1 : Nat) : Rat) * (2 : Rat) ^ (e - 1) < (2 : Rat) ^ (emax fn + 1) := by
    have := magVal_strictMono (f := fn) (Nat.lt_succ_self k)
    have : magVal fn (k + 1) ≤ maxFinite fn := by rw [← magVal_maxFin fn]; exact magVal_mono hk
    have := maxFinite_lt_two_pow fn; grind
  rw [hMidEq]
  exact evenRep_signed s (dyadic_evenRep_wider hW (by omega)
    (by rw [Nat.pow_succ]; omega) (by omega) hUpper)

/-- The narrow nearest overflow threshold `±(maxFinite fn + halfMaxUlp fn)` is representable in
`fw` with an even mantissa. -/
theorem evenRep_overflow_threshold {fw fn : Format} (hW : WiderFormat fw fn) (s : Bool) :
    EvenRep fw (if s then -(maxFinite fn + halfMaxUlp fn) else maxFinite fn + halfMaxUlp fn) := by
  rw [maxFinite_add_halfMaxUlp_eq fn]
  have hpos := Nat.two_pow_pos fn.mantissaBits
  have hMlt : 2 * (2 ^ fn.mantissaBits - 1) + 1 < 2 ^ (fn.mantissaBits + 1) := by
    rw [Nat.pow_succ]; omega
  have hUpper : ((2 * (2 ^ fn.mantissaBits - 1) + 1 : Nat) : Rat) *
      (2 : Rat) ^ (emax fn - fn.mantissaBitsWithoutImplicit - 1) < (2 : Rat) ^ (emax fn + 1) := by
    have h := Rat.mul_lt_mul_of_pos_right (Rat.natCast_lt_natCast.mpr hMlt)
      (rat_zpow_pos (emax fn - fn.mantissaBitsWithoutImplicit - 1))
    rwa [rat_pow2_mul, show ((fn.mantissaBits + 1 : Nat) : Int) +
      (emax fn - fn.mantissaBitsWithoutImplicit - 1) = emax fn + 1 by
      unfold Format.mantissaBits; omega] at h
  have heLo : fn.minExponent - 1 ≤ emax fn - fn.mantissaBitsWithoutImplicit - 1 := by
    rw [minExponent_eq fn]; unfold emin emax; have := bias_pos fn; omega
  exact evenRep_signed s (dyadic_evenRep_wider hW (by omega) hMlt heLo hUpper)

/-! ## 3. Order-Preservation of Round-to-Odd on Even Thresholds -/

/-- Round-to-odd never overflows to `±∞` or produces `NaN`; every valid result is finite. -/
theorem rto_val_fin {fw : Format} {q : Rat} {zs : Option Bool} {w : Bits fw}
    (hw : RoundsMode fw .rto q zs w) : ∃ sw wv, w.val = .fin sw wv := by
  unfold RoundsMode at hw; cases h : w.val <;> simp [h, OverflowsToInf] at hw; exact ⟨_, _, rfl⟩

/-- Core order-preservation property of `.rto`: if `t` is representable in `fw` with an even
mantissa, rounding `q` to `w` in `.rto` preserves the exact trichotomy against `t`. -/
theorem rto_order_equiv_of_even {fw : Format} {q : Rat} {zs : Option Bool}
    {w : Bits fw} {sw : Bool} {wv : Rat}
    (hw : RoundsMode fw .rto q zs w) (hwv : w.val = .fin sw wv)
    {t : Rat} (ht : EvenRep fw t) :
    (wv < t ↔ q < t) ∧ (wv = t ↔ q = t) ∧ (t < wv ↔ t < q) := by
  unfold RoundsMode at hw
  rw [hwv] at hw
  obtain ⟨_, _, hBrack, hOdd⟩ := hw
  rcases ht with ⟨b, hb, hbeven⟩
  have hNeq : q ≠ t → wv ≠ t := fun hneq heq => by
    have hwOdd := hOdd fun hRepQ => by have := hBrack q hRepQ; grind
    have hwRat : w.toRat? = some t := by simp [Bits.toRat?, hwv, heq]
    by_cases ht0 : t = 0
    · subst ht0
      rcases bits_toRat?_eq_zero_iff.mp hwRat with rfl | rfl <;>
        (obtain ⟨_, _, hm0⟩ := bits_zero_fields fw _; rw [hm0] at hwOdd; simp at hwOdd)
    · rw [bits_toRat?_inj_nonzero ht0 hwRat hb] at hwOdd; omega
  have hlt : q < t → wv < t := fun h => by
    have := (hBrack t ⟨b, hb⟩).2 (Rat.le_of_lt h); have := hNeq (by grind); grind
  have hgt : t < q → t < wv := fun h => by
    have := (hBrack t ⟨b, hb⟩).1 (Rat.le_of_lt h); have := hNeq (by grind); grind
  have heq : q = t → wv = t := fun h => by subst h; have := hBrack q ⟨b, hb⟩; grind
  exact ⟨⟨by grind, hlt⟩, ⟨by grind, heq⟩, ⟨by grind, hgt⟩⟩

/-! ## 4. Boldo & Melquiond (2008) Double-Rounding-Free Theorem -/

private theorem bracketRat_eq_of_between (f : Format) {q1 q2 : Rat}
    (hq1 : q1 ≠ 0) (hq2 : q2 ≠ 0) (hsign : (q1 < 0) ↔ (q2 < 0))
    (hne : (bracketRat f false q1).1 ≠ (bracketRat f false q1).2)
    (hlo : (bracketRat f false q1).1.toRat?.getD 0 < q2)
    (hhi : q2 < (bracketRat f false q1).2.toRat?.getD 0) :
    bracketRat f false q2 = bracketRat f false q1 := by
  obtain ⟨lo1V, hi1V, hlo1Val, hhi1Val, hlo1Rat, hhi1Rat, _, _, hOvfLo1, hOvfHi1, hIn1⟩ :=
    bracketRat_nonzero_spec f hq1
  obtain ⟨lo2V, hi2V, hlo2Val, hhi2Val, hlo2Rat, hhi2Rat, _, _, _, _, hIn2⟩ :=
    bracketRat_nonzero_spec f hq2
  rw [hlo1Rat] at hlo; rw [hhi1Rat] at hhi; dsimp only [Option.getD] at hlo hhi
  obtain ⟨_, _, hCases1⟩ := hIn1
    (Classical.byContradiction fun h => hne (hOvfLo1 (by grind)).1)
    (Classical.byContradiction fun h => hne (hOvfHi1 (by grind)).1)
  rcases hCases1 with ⟨hEq, _, _⟩ | ⟨_, _, _, _, hNoBet1⟩; · exact False.elim (hne hEq)
  have := representable_abs_le_maxFinite ⟨_, hlo1Rat⟩
  have := representable_abs_le_maxFinite ⟨_, hhi1Rat⟩
  obtain ⟨hlo2Le, hLeHi2, hCases2⟩ := hIn2 (by grind [Rat.abs]) (by grind [Rat.abs])
  rcases hCases2 with ⟨_, hEq2, _⟩ | ⟨_, hlo2Lt, hLtHi2, _, hNoBet2⟩
  · rcases hNoBet1 q2 ⟨_, hEq2 ▸ hlo2Rat⟩ with _ | _ <;> grind
  have hloEq : lo2V = lo1V := by
    have := hNoBet1 lo2V ⟨_, hlo2Rat⟩; have := hNoBet2 lo1V ⟨_, hlo1Rat⟩; grind
  have hhiEq : hi2V = hi1V := by
    have := hNoBet1 hi2V ⟨_, hhi2Rat⟩; have := hNoBet2 hi1V ⟨_, hhi1Rat⟩; grind
  have hsEq : decide (q2 < 0) = decide (q1 < 0) := Bool.eq_iff_iff.mpr (by simp [hsign])
  exact Prod.ext
    (bits_val_inj_nonNaN (by rw [hlo2Val, hlo1Val, hsEq, hloEq]) (by rw [hlo2Val]; simp))
    (bits_val_inj_nonNaN (by rw [hhi2Val, hhi1Val, hsEq, hhiEq]) (by rw [hhi2Val]; simp))

private theorem bracketRat_midpoint_evenRep {fw fn : Format} (hW : WiderFormat fw fn)
    {q : Rat} (hq : q ≠ 0) (hne : (bracketRat fn false q).1 ≠ (bracketRat fn false q).2) :
    EvenRep fw (((bracketRat fn false q).1.toRat?.getD 0 +
      (bracketRat fn false q).2.toRat?.getD 0) / 2) := by
  obtain ⟨loV, hiV, hloVal, hhiVal, hloRat, hhiRat, _, _, hOvfLo, hOvfHi, hIn⟩ :=
    bracketRat_nonzero_spec fn hq
  rw [hloRat, hhiRat]; dsimp only [Option.getD]
  obtain ⟨_, _, hCases⟩ := hIn
    (Classical.byContradiction fun h => hne (hOvfLo (by grind)).1)
    (Classical.byContradiction fun h => hne (hOvfHi (by grind)).1)
  rcases hCases with ⟨hEq, _, _⟩ | ⟨_, hloLt, hLtHi, _, hNoBet⟩; · exact False.elim (hne hEq)
  obtain ⟨kLo, hkLo, _, hloEq⟩ := magBits_of_fin hloVal
  obtain ⟨kHi, hkHi, _, hhiEq⟩ := magBits_of_fin hhiVal
  have hSucc : ∀ (s : Bool) (k1 k2 : Nat), k2 ≤ maxFinMag fn →
      (if s then -magVal fn k2 else magVal fn k1) < (if s then -magVal fn k1 else magVal fn k2) →
      (∀ y, Representable fn y →
        y ≤ (if s then -magVal fn k2 else magVal fn k1) ∨
        (if s then -magVal fn k1 else magVal fn k2) ≤ y) → k2 = k1 + 1 := by
    intro s k1 k2 hk2 hlt hGap
    have hltK : k1 < k2 := Classical.byContradiction fun h => by
      have := magVal_mono (f := fn) (by omega : k2 ≤ k1); cases s <;> simp at hlt <;> grind
    exact Classical.byContradiction fun hneK => by
      have h1 := magVal_strictMono (f := fn) (by omega : k1 < k1 + 1)
      have h2 := magVal_strictMono (f := fn) (by omega : k1 + 1 < k2)
      have hRep : Representable fn (if s then -magVal fn (k1 + 1) else magVal fn (k1 + 1)) :=
        ⟨magBits fn s (k1 + 1), by rw [magBits_toRat? s (by omega)]⟩
      rcases hGap _ hRep with h | h <;> cases s <;> simp at h <;> grind
  by_cases hqNeg : q < 0
  · simp only [hqNeg, decide_true, ↓reduceIte] at hloEq hhiEq
    have hk := hSucc true kHi kLo hkLo (by simp; grind) (by simpa [← hloEq, ← hhiEq] using hNoBet)
    rw [show (loV + hiV) / 2 = -((magVal fn kHi + magVal fn (kHi + 1)) / 2) by
      rw [hloEq, hhiEq, hk]; grind]
    simpa using evenRep_midpoint hW true (by omega : kHi + 1 ≤ maxFinMag fn)
  · simp only [hqNeg, decide_false, Bool.false_eq_true, ↓reduceIte] at hloEq hhiEq
    have hk := hSucc false kLo kHi hkHi (by simp; grind) (by simpa [← hloEq, ← hhiEq] using hNoBet)
    rw [show (loV + hiV) / 2 = (magVal fn kLo + magVal fn (kLo + 1)) / 2 by rw [hloEq, hhiEq, hk]]
    simpa using evenRep_midpoint hW false (by omega : kLo + 1 ≤ maxFinMag fn)

/-- Evaluator form of the Boldo–Melquiond (2008) double-rounding-free theorem. -/
theorem rto_no_double_rounding_eval {fw fn : Format} (hW : WiderFormat fw fn)
    {rm : Mode} (hrm : rm ≠ .rto)
    {q : Rat} {zs : Option Bool} {w : Bits fw} {sw : Bool} {wv : Rat}
    (hw : RoundsMode fw .rto q zs w) (hwv : w.val = .fin sw wv)
    (hzs : q = 0 → zs = none → rm ≠ .rdn) :
    roundsModeEval fn rm wv (some sw) = roundsModeEval fn rm q zs := by
  have hOrd := fun t (ht : EvenRep fw t) => rto_order_equiv_of_even hw hwv ht
  have hZero := hOrd 0 (evenRep_zero fw)
  have hMaxPos : EvenRep fw (maxFinite fn) := evenRep_of_representable hW
    ⟨magBits fn false (maxFinMag fn), by
      rw [magBits_toRat? false (Nat.le_refl _), magVal_maxFin]; rfl⟩
  have hMaxOrd := hOrd (maxFinite fn) hMaxPos
  have hNegMaxOrd := hOrd (-maxFinite fn) (evenRep_neg hMaxPos)
  have hThrPosOrd := hOrd (maxFinite fn + halfMaxUlp fn)
    (by simpa using evenRep_overflow_threshold hW false)
  have hThrNegOrd := hOrd (-(maxFinite fn + halfMaxUlp fn))
    (by simpa using evenRep_overflow_threshold hW true)
  have hOvfEq : overflowsToInfBool fn rm wv = overflowsToInfBool fn rm q := by
    apply Bool.eq_iff_iff.mpr
    rw [overflowsToInfBool_iff, overflowsToInfBool_iff]
    cases rm with
    | rne | rna =>
      have := one_lt_maxFinite fn
      have := halfMaxUlp_pos fn
      simp only [OverflowsToInf]
      grind [Rat.abs]
    | rup => exact hMaxOrd.2.2
    | rdn => exact hNegMaxOrd.1
    | rtz => rfl
    | rto => exact False.elim (hrm rfl)
  have hSignW : sw = if q < 0 then true else if 0 < q then false else zeroSign .rto zs := by
    unfold RoundsMode at hw
    rw [hwv] at hw
    exact hw.1
  have hZeroSignEq : q = 0 → zeroSign rm (some sw) = zeroSign rm zs := fun hq0 => by
    rw [show sw = zeroSign .rto zs by rw [hSignW, hq0]; simp]
    cases zs with
    | some z => rfl
    | none => simp [zeroSign, beq_eq_false_iff_ne.mpr (hzs hq0 rfl)]
  have hExactSignEq : exactSign rm wv (some sw) = exactSign rm q zs := by
    unfold exactSign
    simp only [hZero.1, hZero.2.2]
    split
    · rfl
    split
    · rfl
    exact hZeroSignEq (by grind)
  unfold roundsModeEval
  rw [hOvfEq]
  by_cases hOvf : overflowsToInfBool fn rm q = true
  · simp [hOvf, hExactSignEq]
  · simp only [hOvf, Bool.false_eq_true, ↓reduceIte]
    by_cases hq0 : q = 0
    · simp [hq0, hZero.2.1.mpr hq0, hZeroSignEq hq0]
    · have hw0 : wv ≠ 0 := fun h => hq0 (hZero.2.1.mp h)
      simp only [beq_eq_false_iff_ne.mpr hq0, beq_eq_false_iff_ne.mpr hw0,
        Bool.false_eq_true, ↓reduceIte]
      have hBrEq : bracketRat fn false wv = bracketRat fn false q := by
        obtain ⟨loV, hiV, hloVal, _, hloRat, hhiRat, _, _, hOvfLo, hOvfHi, hIn⟩ :=
          bracketRat_nonzero_spec fn hq0
        have hsEq : decide (wv < 0) = decide (q < 0) := Bool.eq_iff_iff.mpr (by simp [hZero.1])
        have hOvfEqBr : ∀ v, (bracketRat fn false q).1 = (bracketRat fn false q).2 → loV = v →
            (bracketRat fn false wv).1 = (bracketRat fn false wv).2 →
            (bracketRat fn false wv).1.val = .fin (decide (wv < 0)) v →
            bracketRat fn false wv = bracketRat fn false q := fun v h1 h2 h3 h4 => by
          have hb1 : (bracketRat fn false wv).1 = (bracketRat fn false q).1 :=
            bits_val_inj_nonNaN (by rw [h4, hloVal, hsEq, h2]) (by rw [h4]; simp)
          exact Prod.ext hb1 (by rw [← h3, ← h1, hb1])
        by_cases hLow : q < -maxFinite fn
        · obtain ⟨_, _, hlo2Val, _, _, _, _, _, hOvfLo2, _, _⟩ := bracketRat_nonzero_spec fn hw0
          obtain ⟨h1, h2, _⟩ := hOvfLo hLow; obtain ⟨h3, h4, _⟩ := hOvfLo2 (hNegMaxOrd.1.mpr hLow)
          exact hOvfEqBr _ h1 h2 h3 (h4 ▸ hlo2Val)
        · by_cases hHigh : maxFinite fn < q
          · obtain ⟨_, _, hlo2Val, _, _, _, _, _, _, hOvfHi2, _⟩ := bracketRat_nonzero_spec fn hw0
            obtain ⟨h1, h2, _⟩ := hOvfHi hHigh
            obtain ⟨h3, h4, _⟩ := hOvfHi2 (hMaxOrd.2.2.mpr hHigh)
            exact hOvfEqBr _ h1 h2 h3 (h4 ▸ hlo2Val)
          · obtain ⟨_, _, hCases⟩ := hIn (by grind) (by grind)
            rcases hCases with ⟨_, hloEq, _⟩ | ⟨hne, hloLt, hLtHi, _, _⟩
            · rw [(hOrd q (evenRep_of_representable hW ⟨_, hloEq ▸ hloRat⟩)).2.1.mpr rfl]
            · exact bracketRat_eq_of_between fn hq0 hw0 hZero.1.symm hne
                (by rw [hloRat]
                    exact (hOrd loV (evenRep_of_representable hW ⟨_, hloRat⟩)).2.2.mpr hloLt)
                (by rw [hhiRat]
                    exact (hOrd hiV (evenRep_of_representable hW ⟨_, hhiRat⟩)).1.mpr hLtHi)
      rw [hBrEq]
      by_cases hEqB : (bracketRat fn false q).1 = (bracketRat fn false q).2
      · simp [hEqB]
      · simp only [beq_eq_false_iff_ne.mpr hEqB, Bool.false_eq_true, ↓reduceIte]
        have hMidOrd := hOrd _ (bracketRat_midpoint_evenRep hW hq0 hEqB)
        let loV := (bracketRat fn false q).1.toRat?.getD 0
        let hiV := (bracketRat fn false q).2.toRat?.getD 0
        have hLtIff : (wv - loV < hiV - wv) ↔ (q - loV < hiV - q) := by
          have : ∀ x : Rat, (x - loV < hiV - x) ↔ x < (loV + hiV) / 2 := fun _ => by grind
          rw [this wv, this q]; exact hMidOrd.1
        have hGtIff : (hiV - wv < wv - loV) ↔ (hiV - q < q - loV) := by
          have : ∀ x : Rat, (hiV - x < x - loV) ↔ (loV + hiV) / 2 < x := fun _ => by grind
          rw [this wv, this q]; exact hMidOrd.2.2
        cases rm with
        | rto => exact False.elim (hrm rfl)
        | rup | rdn => rfl
        | rtz => simp only [hZero.1]
        | rne | rna =>
          simp only [loV, hiV] at hLtIff hGtIff
          simp only [hLtIff, hGtIff, hZero.1]

/-- **Boldo & Melquiond (2008) Double-Rounding-Free Theorem**: for any `WiderFormat fw fn`, any
IEEE rounding mode `rm ≠ .rto`, any rational `q`, `zs`, and wide float `w` satisfying
`RoundsMode fw .rto q zs w` with `w.val = .fin sw wv`, narrowing `wv` to `fn` in mode `rm` is
equivalent to rounding `q` directly to `fn` in mode `rm`. -/
theorem rto_no_double_rounding {fw fn : Format} (hW : WiderFormat fw fn)
    {rm : Mode} (hrm : rm ≠ .rto)
    {q : Rat} {zs : Option Bool} {w : Bits fw} {sw : Bool} {wv : Rat}
    (hw : RoundsMode fw .rto q zs w) (hwv : w.val = .fin sw wv)
    (hzs : q = 0 → zs = none → rm ≠ .rdn) (r : Bits fn) :
    RoundsMode fn rm wv (some sw) r ↔ RoundsMode fn rm q zs r := by
  rw [roundsMode_iff_eq, roundsMode_iff_eq, rto_no_double_rounding_eval hW hrm hw hwv hzs]

/-- Unconditional form of `rto_no_double_rounding` when the zero sign is known (`zs = some z`). -/
theorem rto_no_double_rounding_some {fw fn : Format} (hW : WiderFormat fw fn)
    {rm : Mode} (hrm : rm ≠ .rto)
    {q : Rat} {z : Bool} {w : Bits fw} {sw : Bool} {wv : Rat}
    (hw : RoundsMode fw .rto q (some z) w) (hwv : w.val = .fin sw wv) (r : Bits fn) :
    RoundsMode fn rm wv (some sw) r ↔ RoundsMode fn rm q (some z) r :=
  rto_no_double_rounding hW hrm hw hwv (fun _ h => by cases h) r

/-- Unconditional form of `rto_no_double_rounding` for all non-`.rdn` IEEE modes. -/
theorem rto_no_double_rounding_ne_rdn {fw fn : Format} (hW : WiderFormat fw fn)
    {rm : Mode} (hrm : rm ≠ .rto) (hrdn : rm ≠ .rdn)
    {q : Rat} {zs : Option Bool} {w : Bits fw} {sw : Bool} {wv : Rat}
    (hw : RoundsMode fw .rto q zs w) (hwv : w.val = .fin sw wv) (r : Bits fn) :
    RoundsMode fn rm wv (some sw) r ↔ RoundsMode fn rm q zs r :=
  rto_no_double_rounding hW hrm hw hwv (fun _ _ => hrdn) r

/-- Concrete `binary64 → binary32` instantiation of the Boldo–Melquiond theorem. -/
theorem rto_no_double_rounding_f64_f32 {rm : Mode} (hrm : rm ≠ .rto)
    {q : Rat} {zs : Option Bool} {w : F64} {sw : Bool} {wv : Rat}
    (hw : RoundsMode .binary64 .rto q zs w) (hwv : w.val = .fin sw wv)
    (hzs : q = 0 → zs = none → rm ≠ .rdn) (r : F32) :
    RoundsMode .binary32 rm wv (some sw) r ↔ RoundsMode .binary32 rm q zs r :=
  rto_no_double_rounding widerFormat_f64_f32 hrm hw hwv hzs r

/-- Concrete `binary128 → binary64` instantiation of the Boldo–Melquiond theorem. -/
theorem rto_no_double_rounding_f128_f64 {rm : Mode} (hrm : rm ≠ .rto)
    {q : Rat} {zs : Option Bool} {w : F128} {sw : Bool} {wv : Rat}
    (hw : RoundsMode binary128 .rto q zs w) (hwv : w.val = .fin sw wv)
    (hzs : q = 0 → zs = none → rm ≠ .rdn) (r : F64) :
    RoundsMode .binary64 rm wv (some sw) r ↔ RoundsMode .binary64 rm q zs r :=
  rto_no_double_rounding widerFormat_f128_f64 hrm hw hwv hzs r

/-! ## 5. WP / `realizeMode` Corollaries (`add`, `mul`, `div`) -/

/-- General `realizeMode` WP composition: realizing `.fin q zs` in `fw` under `.rto` then
narrowing to `fn` under `rm ≠ .rto` equals direct realization in `fn` under `rm`. -/
theorem realizeMode_rto_narrow {fw fn : Format} (hW : WiderFormat fw fn)
    {rm : Mode} (hrm : rm ≠ .rto) (tbw tbn : Bool)
    (defNaNw : Bits fw) (defNaNn : Bits fn)
    {q : Rat} {zs : Option Bool} (hzs : q = 0 → zs = none → rm ≠ .rdn)
    (Q : Bits fn → Prop) :
    (realizeMode fw .rto false tbw defNaNw (.fin q zs) fun w =>
      realizeMode fn rm false tbn defNaNn w.val Q) ↔
    realizeMode fn rm false tbn defNaNn (.fin q zs) Q := by
  simp only [realizeMode, RoundsWithFlush, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  refine ⟨fun h r hr => ?_, fun h w hw => ?_⟩
  · have hw0 : RoundsMode fw .rto q zs (roundsModeEval fw .rto q zs) :=
      (roundsMode_iff_eq fw .rto q zs _).mpr rfl
    obtain ⟨sw, wv, hwv⟩ := rto_val_fin hw0
    have h1 := h _ hw0; rw [hwv] at h1
    exact h1 r ((rto_no_double_rounding hW hrm hw0 hwv hzs r).mpr hr)
  · obtain ⟨sw, wv, hwv⟩ := rto_val_fin hw; rw [hwv]
    exact fun r hr => h r ((rto_no_double_rounding hW hrm hw hwv hzs r).mp hr)

/-- WP corollary for addition (`Val.add`). -/
theorem realizeMode_rto_narrow_add {fw fn : Format} (hW : WiderFormat fw fn)
    {rm : Mode} (hrm : rm ≠ .rto) (tbw tbn : Bool)
    (defNaNw : Bits fw) (defNaNn : Bits fn)
    {aw bw : Bits fw} {a b : Bits fn} {sa sb : Bool} {qa qb : Rat}
    (ha : a.val = .fin sa qa) (hb : b.val = .fin sb qb)
    (haw : aw.val = a.val) (hbw : bw.val = b.val)
    (hcancel : qa + qb = 0 → sa ≠ sb → rm ≠ .rdn)
    (Q : Bits fn → Prop) :
    (realizeMode fw .rto false tbw defNaNw (aw.val.add bw.val) fun w =>
      realizeMode fn rm false tbn defNaNn w.val Q) ↔
    realizeMode fn rm false tbn defNaNn (a.val.add b.val) Q := by
  rw [haw, hbw, ha, hb]; simp only [Val.add]
  exact realizeMode_rto_narrow hW hrm tbw tbn defNaNw defNaNn
    (fun h0 hnone => by by_cases hs : sa = sb; simp [hs] at hnone; exact hcancel h0 hs) Q

/-- WP corollary for multiplication (`Val.mul`). -/
theorem realizeMode_rto_narrow_mul {fw fn : Format} (hW : WiderFormat fw fn)
    {rm : Mode} (hrm : rm ≠ .rto) (tbw tbn : Bool)
    (defNaNw : Bits fw) (defNaNn : Bits fn)
    {aw bw : Bits fw} {a b : Bits fn} {sa sb : Bool} {qa qb : Rat}
    (ha : a.val = .fin sa qa) (hb : b.val = .fin sb qb)
    (haw : aw.val = a.val) (hbw : bw.val = b.val)
    (Q : Bits fn → Prop) :
    (realizeMode fw .rto false tbw defNaNw (aw.val.mul bw.val) fun w =>
      realizeMode fn rm false tbn defNaNn w.val Q) ↔
    realizeMode fn rm false tbn defNaNn (a.val.mul b.val) Q := by
  rw [haw, hbw, ha, hb]; simp only [Val.mul, Val.exact]
  exact realizeMode_rto_narrow hW hrm tbw tbn defNaNw defNaNn (fun _ h => by cases h) Q

/-- WP corollary for division (`Val.div`, non-zero divisor). -/
theorem realizeMode_rto_narrow_div {fw fn : Format} (hW : WiderFormat fw fn)
    {rm : Mode} (hrm : rm ≠ .rto) (tbw tbn : Bool)
    (defNaNw : Bits fw) (defNaNn : Bits fn)
    {aw bw : Bits fw} {a b : Bits fn} {sa sb : Bool} {qa qb : Rat}
    (ha : a.val = .fin sa qa) (hb : b.val = .fin sb qb) (hqb : qb ≠ 0)
    (haw : aw.val = a.val) (hbw : bw.val = b.val)
    (Q : Bits fn → Prop) :
    (realizeMode fw .rto false tbw defNaNw (aw.val.div bw.val) fun w =>
      realizeMode fn rm false tbn defNaNn w.val Q) ↔
    realizeMode fn rm false tbn defNaNn (a.val.div b.val) Q := by
  rw [haw, hbw, ha, hb]; simp only [Val.div, hqb, ↓reduceIte, Val.exact]
  exact realizeMode_rto_narrow hW hrm tbw tbn defNaNw defNaNn (fun _ h => by cases h) Q

/-- Concrete `F64 → F32` `realizeMode` WP instantiation. -/
theorem realizeMode_rto_narrow_f64_f32 {rm : Mode} (hrm : rm ≠ .rto) (tbw tbn : Bool)
    (defNaNw : F64) (defNaNn : F32)
    {q : Rat} {zs : Option Bool} (hzs : q = 0 → zs = none → rm ≠ .rdn)
    (Q : F32 → Prop) :
    (realizeMode .binary64 .rto false tbw defNaNw (.fin q zs) fun w =>
      realizeMode .binary32 rm false tbn defNaNn w.val Q) ↔
    realizeMode .binary32 rm false tbn defNaNn (.fin q zs) Q :=
  realizeMode_rto_narrow widerFormat_f64_f32 hrm tbw tbn defNaNw defNaNn hzs Q

/-! ## 6. Necessity of `.rto`: Concrete `F64 → F32` Double-Rounding Counterexample under `.rne` -/

/-- Double-rounding witness `q = 1 + 3 * 2^-24 - 2^-54`. -/
def doubleRoundQ : Rat := 1 + 3 * (2 : Rat) ^ (-24 : Int) - (2 : Rat) ^ (-54 : Int)

/-- `F64` bit pattern for `1 + 3 * 2^-24` (`exp = 1023`, `mant = 3 * 2^28`, even). -/
def f64RneMid : F64 := magBits .binary64 false (1023 * 2 ^ 52 + 3 * 2 ^ 28)

/-- `F64` bit pattern for `1 + 3 * 2^-24 - 2^-52` (`exp = 1023`, `mant = 3 * 2^28 - 1`, odd). -/
def f64RtoOdd : F64 := magBits .binary64 false (1023 * 2 ^ 52 + (3 * 2 ^ 28 - 1))

/-- `F32` bit pattern for `1 + 2^-23` (`exp = 127`, `mant = 1`, odd): direct `RNE_32`. -/
def f32DirectRes : F32 := magBits .binary32 false (127 * 2 ^ 23 + 1)

/-- `F32` bit pattern for `1 + 2 * 2^-23` (`exp = 127`, `mant = 2`, even): double-rounded `RNE`. -/
def f32DoubleRes : F32 := magBits .binary32 false (127 * 2 ^ 23 + 2)

/-- Double rounding fails under `.rne` (`F64 → F32`) on `doubleRoundQ = 1 + 3 * 2^-24 - 2^-54`. -/
theorem rne_double_rounding_f64_f32_counterexample :
    RoundsMode .binary64 .rne doubleRoundQ (some false) f64RneMid ∧
    f64RneMid.val = .fin false (1 + 3 * (2 : Rat) ^ (-24 : Int)) ∧
    RoundsMode .binary32 .rne (1 + 3 * (2 : Rat) ^ (-24 : Int)) (some false) f32DoubleRes ∧
    RoundsMode .binary32 .rne doubleRoundQ (some false) f32DirectRes ∧
    f32DoubleRes ≠ f32DirectRes := by
  simp only [roundsMode_iff_eq]; refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- On `doubleRoundQ`, `RTO_64` followed by `RNE_32` recovers `f32DirectRes` exactly. -/
theorem rto_avoids_double_rounding_on_counterexample :
    RoundsMode .binary64 .rto doubleRoundQ (some false) f64RtoOdd ∧
    f64RtoOdd.val = .fin false (1 + 3 * (2 : Rat) ^ (-24 : Int) - (2 : Rat) ^ (-52 : Int)) ∧
    RoundsMode .binary32 .rne
      (1 + 3 * (2 : Rat) ^ (-24 : Int) - (2 : Rat) ^ (-52 : Int)) (some false) f32DirectRes := by
  simp only [roundsMode_iff_eq]; refine ⟨?_, ?_, ?_⟩ <;> decide +kernel

end RoundToOdd

end
