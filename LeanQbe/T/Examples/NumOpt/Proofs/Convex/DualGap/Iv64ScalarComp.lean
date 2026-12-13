/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualGap.Specs
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Proofs.DualGap.Iv64ScalarComp`: Scalar & Norm-Err Completeness for `iv64.h` (`<= std3`)

Verifies completeness contracts (`*CompSpec`) for the 9 scalar outward-rounding functions
(`f64_{add,sub,mul,div}_{lo,hi}`, `f64_sqrt_hi`) and the 2 norm-enclosure helpers
(`iv_norm_dot_err_hi`, `iv_norm_enclose_pair`).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Iv64ScalarComp

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext FC.Head LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Src.Checker
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Specs
open LeanQbe.T.Examples.GrindCheckers.Common
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.C0Grind
open Float.Model

/-! ## 1. Shared Arithmetic Helpers -/

public theorem rat_mul_le_mul {a b c d : Rat}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hac : a ≤ c) (hbd : b ≤ d) : a * b ≤ c * d := by
  have h1 := Rat.mul_le_mul_of_nonneg_right hac hb
  have h2 := Rat.mul_le_mul_of_nonneg_left hbd (Rat.le_trans ha hac)
  exact Rat.le_trans h1 h2

public theorem pow2Z_le_lt_maxFinP_1000 {x : Rat} {e : Int}
    (hx : x ≤ pow2Z e) (he : e ≤ 1000) : x < f64ValRat ivMaxFinP := by
  rw [f64ValRat_maxFinP]
  have h52 : pow2Z ((52 : Nat) : Int) < ((2 ^ 53 - 1 : Nat) : Rat) := by
    rw [pow2Z_ofNat_eq 52]; exact Rat.natCast_lt_natCast.mpr (by decide)
  have hm := rat_mul_pos (by grind : 0 < ((2 ^ 53 - 1 : Nat) : Rat) - pow2Z ((52 : Nat) : Int))
    (pow2Z_pos 971)
  have h1023 : pow2Z ((52 : Nat) : Int) * pow2Z 971 = pow2Z 1023 := by rw [← pow2Z_add]; rfl
  have hle := pow2Z_le_of_le (show e ≤ 1023 by omega)
  grind

public theorem not_iv_is_finite_false {a : BitVec 64} (ha : f64IsFinite a = true)
    (hbad : (a &&& 9218868437227405312#64) = 9218868437227405312#64) : False :=
  (f64IsFinite_iff_expMask a).mp ha hbad

public theorem f64ValRat_zero' : f64ValRat (0 : BitVec 64) = 0 := f64ValRat_zero

public theorem zero_err_nonneg (x : Rat) : 0 ≤ 4 * u64 * x.abs + 4 * eta64 := by
  have h1 := Rat.mul_nonneg (Rat.mul_nonneg (by decide : (0 : Rat) ≤ 4) (Rat.le_of_lt u64_pos))
    (rat_abs_nonneg x)
  have h2 := eta64_pos
  grind

/-! ## 2. Scalar Outward-Rounding Completeness WP Proofs (`9` Functions) -/

public theorem f64_add_lo_comp_wp (Γ : Env)
    (hDn : Γ.Has "f64_next_dn" f64NextDnSpec) :
    ∀ xs m Q X, f64AddLoCompSpec xs m Q X → Func.wp Γ f64_add_lo_body xs m Q X := by
  rintro ⟨a, b, ⟨⟩⟩ mem Q X ⟨ha, hb, habs, hQ⟩
  have hQp : ∀ r : BitVec 64,
      (f64IsFinite r = true ∧
        f64ValRat a + f64ValRat b - 4 * u64 * (f64ValRat a + f64ValRat b).abs - 4 * eta64 ≤
          f64ValRat r ∧
        f64ValRat r ≤ f64ValRat a + f64ValRat b) → Q (r, ()) mem :=
    fun r ⟨h1, h2, h3⟩ => hQ r h1 h2 h3
  clear hQ
  unfold Func.wp f64_add_lo_body
  sym =>
    fsteps
    · tactic =>
        have hb0 : f64ValRat b = 0 := (fcmpLeaf_eq_zero_iff hb).mp (by assumption)
        have hnn := zero_err_nonneg (f64ValRat a + f64ValRat b)
        exact ⟨ha, by rw [hb0]; grind, by rw [hb0]; grind⟩
    · tactic =>
        have ha0 : f64ValRat a = 0 := (fcmpLeaf_eq_zero_iff ha).mp (by assumption)
        have hnn := zero_err_nonneg (f64ValRat a + f64ValRat b)
        exact ⟨hb, by rw [ha0]; grind, by rw [ha0]; grind⟩
    · fcall hDn
      fsteps
      tactic =>
        obtain ⟨hnan, hno⟩ := fadd_nearestOrOverflow ha hb
        have hseq : r = f64Add a b := floatResultRel_eq_pack_of_res_not_nan (by assumption) hnan
        have hsFin : f64IsFinite (f64Add a b) = true :=
          f64IsFinite_of_nearestOrOverflow_lt hno (pow2Z_le_lt_maxFinP_1000 habs (by omega))
        rw [hseq]
        exact ivNextDn_of_nearest_bound (fadd_isNearestF64 ha hb hsFin)
          (fadd_mixedRnErr ha hb hsFin) habs
    · tactic => exact False.elim (not_iv_is_finite_false hb (by assumption))
    · tactic => exact False.elim (not_iv_is_finite_false ha (by assumption))

public theorem f64_add_hi_comp_wp (Γ : Env)
    (hUp : Γ.Has "f64_next_up" f64NextUpSpec) :
    ∀ xs m Q X, f64AddHiCompSpec xs m Q X → Func.wp Γ f64_add_hi_body xs m Q X := by
  rintro ⟨a, b, ⟨⟩⟩ mem Q X ⟨ha, hb, habs, hQ⟩
  have hQp : ∀ r : BitVec 64,
      (f64IsFinite r = true ∧ f64ValRat a + f64ValRat b ≤ f64ValRat r ∧
        f64ValRat r ≤ f64ValRat a + f64ValRat b + 4 * u64 * (f64ValRat a + f64ValRat b).abs +
          4 * eta64) → Q (r, ()) mem :=
    fun r ⟨h1, h2, h3⟩ => hQ r h1 h2 h3
  clear hQ
  unfold Func.wp f64_add_hi_body
  sym =>
    fsteps
    · tactic =>
        have hb0 : f64ValRat b = 0 := (fcmpLeaf_eq_zero_iff hb).mp (by assumption)
        have hnn := zero_err_nonneg (f64ValRat a + f64ValRat b)
        exact ⟨ha, by rw [hb0]; grind, by rw [hb0]; grind⟩
    · tactic =>
        have ha0 : f64ValRat a = 0 := (fcmpLeaf_eq_zero_iff ha).mp (by assumption)
        have hnn := zero_err_nonneg (f64ValRat a + f64ValRat b)
        exact ⟨hb, by rw [ha0]; grind, by rw [ha0]; grind⟩
    · fcall hUp
      fsteps
      tactic =>
        obtain ⟨hnan, hno⟩ := fadd_nearestOrOverflow ha hb
        have hseq : r = f64Add a b := floatResultRel_eq_pack_of_res_not_nan (by assumption) hnan
        have hsFin : f64IsFinite (f64Add a b) = true :=
          f64IsFinite_of_nearestOrOverflow_lt hno (pow2Z_le_lt_maxFinP_1000 habs (by omega))
        rw [hseq]
        exact ivNextUp_of_nearest_bound (fadd_isNearestF64 ha hb hsFin)
          (fadd_mixedRnErr ha hb hsFin) habs
    · tactic => exact False.elim (not_iv_is_finite_false hb (by assumption))
    · tactic => exact False.elim (not_iv_is_finite_false ha (by assumption))

public theorem f64_sub_lo_comp_wp (Γ : Env)
    (hDn : Γ.Has "f64_next_dn" f64NextDnSpec) :
    ∀ xs m Q X, f64SubLoCompSpec xs m Q X → Func.wp Γ f64_sub_lo_body xs m Q X := by
  rintro ⟨a, b, ⟨⟩⟩ mem Q X ⟨ha, hb, habs, hQ⟩
  have hQp : ∀ r : BitVec 64,
      (f64IsFinite r = true ∧
        f64ValRat a - f64ValRat b - 4 * u64 * (f64ValRat a - f64ValRat b).abs - 4 * eta64 ≤
          f64ValRat r ∧
        f64ValRat r ≤ f64ValRat a - f64ValRat b) → Q (r, ()) mem :=
    fun r ⟨h1, h2, h3⟩ => hQ r h1 h2 h3
  clear hQ
  unfold Func.wp f64_sub_lo_body
  sym =>
    fsteps
    · tactic =>
        have hb0 : f64ValRat b = 0 := (fcmpLeaf_eq_zero_iff hb).mp (by assumption)
        have hnn := zero_err_nonneg (f64ValRat a - f64ValRat b)
        exact ⟨ha, by rw [hb0]; grind, by rw [hb0]; grind⟩
    · tactic =>
        have ha0 : f64ValRat a = 0 := (fcmpLeaf_eq_zero_iff ha).mp (by assumption)
        have hnn := zero_err_nonneg (f64ValRat a - f64ValRat b)
        rw [ha0] at hnn
        exact ⟨by rw [f64IsFinite_fneg]; exact hb,
          by rw [f64ValRat_neg, ha0]; grind, by rw [f64ValRat_neg, ha0]; grind⟩
    · fcall hDn
      fsteps
      tactic =>
        obtain ⟨hnan, hno⟩ := fsub_nearestOrOverflow ha hb
        have hseq : r = f64Sub a b := floatResultRel_eq_pack_of_res_not_nan (by assumption) hnan
        have hsFin : f64IsFinite (f64Sub a b) = true :=
          f64IsFinite_of_nearestOrOverflow_lt hno (pow2Z_le_lt_maxFinP_1000 habs (by omega))
        rw [hseq]
        exact ivNextDn_of_nearest_bound (fsub_isNearestF64 ha hb hsFin)
          (fsub_mixedRnErr ha hb hsFin) habs
    · tactic => exact False.elim (not_iv_is_finite_false hb (by assumption))
    · tactic => exact False.elim (not_iv_is_finite_false ha (by assumption))

public theorem f64_sub_hi_comp_wp (Γ : Env)
    (hUp : Γ.Has "f64_next_up" f64NextUpSpec) :
    ∀ xs m Q X, f64SubHiCompSpec xs m Q X → Func.wp Γ f64_sub_hi_body xs m Q X := by
  rintro ⟨a, b, ⟨⟩⟩ mem Q X ⟨ha, hb, habs, hQ⟩
  have hQp : ∀ r : BitVec 64,
      (f64IsFinite r = true ∧ f64ValRat a - f64ValRat b ≤ f64ValRat r ∧
        f64ValRat r ≤ f64ValRat a - f64ValRat b + 4 * u64 * (f64ValRat a - f64ValRat b).abs +
          4 * eta64) → Q (r, ()) mem :=
    fun r ⟨h1, h2, h3⟩ => hQ r h1 h2 h3
  clear hQ
  unfold Func.wp f64_sub_hi_body
  sym =>
    fsteps
    · tactic =>
        have hb0 : f64ValRat b = 0 := (fcmpLeaf_eq_zero_iff hb).mp (by assumption)
        have hnn := zero_err_nonneg (f64ValRat a - f64ValRat b)
        exact ⟨ha, by rw [hb0]; grind, by rw [hb0]; grind⟩
    · tactic =>
        have ha0 : f64ValRat a = 0 := (fcmpLeaf_eq_zero_iff ha).mp (by assumption)
        have hnn := zero_err_nonneg (f64ValRat a - f64ValRat b)
        rw [ha0] at hnn
        exact ⟨by rw [f64IsFinite_fneg]; exact hb,
          by rw [f64ValRat_neg, ha0]; grind, by rw [f64ValRat_neg, ha0]; grind⟩
    · fcall hUp
      fsteps
      tactic =>
        obtain ⟨hnan, hno⟩ := fsub_nearestOrOverflow ha hb
        have hseq : r = f64Sub a b := floatResultRel_eq_pack_of_res_not_nan (by assumption) hnan
        have hsFin : f64IsFinite (f64Sub a b) = true :=
          f64IsFinite_of_nearestOrOverflow_lt hno (pow2Z_le_lt_maxFinP_1000 habs (by omega))
        rw [hseq]
        exact ivNextUp_of_nearest_bound (fsub_isNearestF64 ha hb hsFin)
          (fsub_mixedRnErr ha hb hsFin) habs
    · tactic => exact False.elim (not_iv_is_finite_false hb (by assumption))
    · tactic => exact False.elim (not_iv_is_finite_false ha (by assumption))

public theorem f64_mul_lo_comp_wp (Γ : Env)
    (hDn : Γ.Has "f64_next_dn" f64NextDnSpec) :
    ∀ xs m Q X, f64MulLoCompSpec xs m Q X → Func.wp Γ f64_mul_lo_body xs m Q X := by
  rintro ⟨a, b, ⟨⟩⟩ mem Q X ⟨ha, hb, habs, hQ⟩
  have hQp : ∀ r : BitVec 64,
      (f64IsFinite r = true ∧
        f64ValRat a * f64ValRat b - 4 * u64 * (f64ValRat a * f64ValRat b).abs - 4 * eta64 ≤
          f64ValRat r ∧
        f64ValRat r ≤ f64ValRat a * f64ValRat b) → Q (r, ()) mem :=
    fun r ⟨h1, h2, h3⟩ => hQ r h1 h2 h3
  clear hQ
  unfold Func.wp f64_mul_lo_body
  sym =>
    fsteps
    · tactic =>
        have ha0 : f64ValRat a = 0 := (fcmpLeaf_eq_zero_iff ha).mp (by assumption)
        have hnn := zero_err_nonneg (f64ValRat a * f64ValRat b)
        rw [ha0] at hnn
        exact ⟨f64IsFinite_zero, by rw [f64ValRat_zero', ha0]; grind,
          by rw [f64ValRat_zero', ha0]; grind⟩
    · tactic =>
        have hb0 : f64ValRat b = 0 := (fcmpLeaf_eq_zero_iff hb).mp (by assumption)
        have hnn := zero_err_nonneg (f64ValRat a * f64ValRat b)
        rw [hb0] at hnn
        exact ⟨f64IsFinite_zero, by rw [f64ValRat_zero', hb0]; grind,
          by rw [f64ValRat_zero', hb0]; grind⟩
    · fcall hDn
      fsteps
      tactic =>
        obtain ⟨hnan, hno⟩ := fmul_nearestOrOverflow ha hb
        have hpeq : r = f64Mul a b := floatResultRel_eq_pack_of_res_not_nan (by assumption) hnan
        have hpFin : f64IsFinite (f64Mul a b) = true :=
          f64IsFinite_of_nearestOrOverflow_lt hno (pow2Z_le_lt_maxFinP_1000 habs (by omega))
        rw [hpeq]
        exact ivNextDn_of_nearest_bound (fmul_isNearestF64 ha hb hpFin)
          (fmul_mixedRnErr ha hb hpFin) habs
    · tactic => exact False.elim (not_iv_is_finite_false hb (by assumption))
    · tactic => exact False.elim (not_iv_is_finite_false ha (by assumption))

public theorem f64_mul_hi_comp_wp (Γ : Env)
    (hUp : Γ.Has "f64_next_up" f64NextUpSpec) :
    ∀ xs m Q X, f64MulHiCompSpec xs m Q X → Func.wp Γ f64_mul_hi_body xs m Q X := by
  rintro ⟨a, b, ⟨⟩⟩ mem Q X ⟨ha, hb, habs, hQ⟩
  have hQp : ∀ r : BitVec 64,
      (f64IsFinite r = true ∧ f64ValRat a * f64ValRat b ≤ f64ValRat r ∧
        f64ValRat r ≤ f64ValRat a * f64ValRat b + 4 * u64 * (f64ValRat a * f64ValRat b).abs +
          4 * eta64) → Q (r, ()) mem :=
    fun r ⟨h1, h2, h3⟩ => hQ r h1 h2 h3
  clear hQ
  unfold Func.wp f64_mul_hi_body
  sym =>
    fsteps
    · tactic =>
        have ha0 : f64ValRat a = 0 := (fcmpLeaf_eq_zero_iff ha).mp (by assumption)
        have hnn := zero_err_nonneg (f64ValRat a * f64ValRat b)
        rw [ha0] at hnn
        exact ⟨f64IsFinite_zero, by rw [f64ValRat_zero', ha0]; grind,
          by rw [f64ValRat_zero', ha0]; grind⟩
    · tactic =>
        have hb0 : f64ValRat b = 0 := (fcmpLeaf_eq_zero_iff hb).mp (by assumption)
        have hnn := zero_err_nonneg (f64ValRat a * f64ValRat b)
        rw [hb0] at hnn
        exact ⟨f64IsFinite_zero, by rw [f64ValRat_zero', hb0]; grind,
          by rw [f64ValRat_zero', hb0]; grind⟩
    · fcall hUp
      fsteps
      tactic =>
        obtain ⟨hnan, hno⟩ := fmul_nearestOrOverflow ha hb
        have hpeq : r = f64Mul a b := floatResultRel_eq_pack_of_res_not_nan (by assumption) hnan
        have hpFin : f64IsFinite (f64Mul a b) = true :=
          f64IsFinite_of_nearestOrOverflow_lt hno (pow2Z_le_lt_maxFinP_1000 habs (by omega))
        rw [hpeq]
        exact ivNextUp_of_nearest_bound (fmul_isNearestF64 ha hb hpFin)
          (fmul_mixedRnErr ha hb hpFin) habs
    · tactic => exact False.elim (not_iv_is_finite_false hb (by assumption))
    · tactic => exact False.elim (not_iv_is_finite_false ha (by assumption))

public theorem f64_div_lo_comp_wp (Γ : Env)
    (hDn : Γ.Has "f64_next_dn" f64NextDnSpec) :
    ∀ xs m Q X, f64DivLoCompSpec xs m Q X → Func.wp Γ f64_div_lo_body xs m Q X := by
  rintro ⟨a, b, ⟨⟩⟩ mem Q X ⟨ha, hb, hbNe0, habs, hQ⟩
  have hQp : ∀ r : BitVec 64,
      (f64IsFinite r = true ∧
        f64ValRat a / f64ValRat b - 4 * u64 * (f64ValRat a / f64ValRat b).abs - 4 * eta64 ≤
          f64ValRat r ∧
        f64ValRat r ≤ f64ValRat a / f64ValRat b) → Q (r, ()) mem :=
    fun r ⟨h1, h2, h3⟩ => hQ r h1 h2 h3
  clear hQ
  unfold Func.wp f64_div_lo_body
  sym =>
    fsteps
    · tactic => exact absurd ((fcmpLeaf_eq_zero_iff hb).mp (by assumption)) hbNe0
    · tactic =>
        have ha0 : f64ValRat a = 0 := (fcmpLeaf_eq_zero_iff ha).mp (by assumption)
        have hnn := zero_err_nonneg (f64ValRat a / f64ValRat b)
        rw [ha0] at hnn
        exact ⟨f64IsFinite_zero, by rw [f64ValRat_zero', ha0]; grind,
          by rw [f64ValRat_zero', ha0]; grind⟩
    · fcall hDn
      fsteps
      tactic =>
        obtain ⟨hnan, hno⟩ := fdiv_nearestOrOverflow ha hb hbNe0
        have hqeq : r = f64Div a b := floatResultRel_eq_pack_of_res_not_nan (by assumption) hnan
        have hqFin : f64IsFinite (f64Div a b) = true :=
          f64IsFinite_of_nearestOrOverflow_lt hno (pow2Z_le_lt_maxFinP_1000 habs (by omega))
        rw [hqeq]
        exact ivNextDn_of_nearest_bound (fdiv_isNearestF64 ha hb hbNe0 hqFin)
          (fdiv_mixedRnErr ha hb hbNe0 hqFin) habs
    · tactic => exact False.elim (not_iv_is_finite_false hb (by assumption))
    · tactic => exact False.elim (not_iv_is_finite_false ha (by assumption))

public theorem f64_div_hi_comp_wp (Γ : Env)
    (hUp : Γ.Has "f64_next_up" f64NextUpSpec) :
    ∀ xs m Q X, f64DivHiCompSpec xs m Q X → Func.wp Γ f64_div_hi_body xs m Q X := by
  rintro ⟨a, b, ⟨⟩⟩ mem Q X ⟨ha, hb, hbNe0, habs, hQ⟩
  have hQp : ∀ r : BitVec 64,
      (f64IsFinite r = true ∧ f64ValRat a / f64ValRat b ≤ f64ValRat r ∧
        f64ValRat r ≤ f64ValRat a / f64ValRat b + 4 * u64 * (f64ValRat a / f64ValRat b).abs +
          4 * eta64) → Q (r, ()) mem :=
    fun r ⟨h1, h2, h3⟩ => hQ r h1 h2 h3
  clear hQ
  unfold Func.wp f64_div_hi_body
  sym =>
    fsteps
    · tactic => exact absurd ((fcmpLeaf_eq_zero_iff hb).mp (by assumption)) hbNe0
    · tactic =>
        have ha0 : f64ValRat a = 0 := (fcmpLeaf_eq_zero_iff ha).mp (by assumption)
        have hnn := zero_err_nonneg (f64ValRat a / f64ValRat b)
        rw [ha0] at hnn
        exact ⟨f64IsFinite_zero, by rw [f64ValRat_zero', ha0]; grind,
          by rw [f64ValRat_zero', ha0]; grind⟩
    · fcall hUp
      fsteps
      tactic =>
        obtain ⟨hnan, hno⟩ := fdiv_nearestOrOverflow ha hb hbNe0
        have hqeq : r = f64Div a b := floatResultRel_eq_pack_of_res_not_nan (by assumption) hnan
        have hqFin : f64IsFinite (f64Div a b) = true :=
          f64IsFinite_of_nearestOrOverflow_lt hno (pow2Z_le_lt_maxFinP_1000 habs (by omega))
        rw [hqeq]
        exact ivNextUp_of_nearest_bound (fdiv_isNearestF64 ha hb hbNe0 hqFin)
          (fdiv_mixedRnErr ha hb hbNe0 hqFin) habs
    · tactic => exact False.elim (not_iv_is_finite_false hb (by assumption))
    · tactic => exact False.elim (not_iv_is_finite_false ha (by assumption))

public theorem f64_sqrt_hi_comp_wp (Γ : Env)
    (hUp : Γ.Has "f64_next_up" f64NextUpSpec) :
    ∀ xs m Q X, f64SqrtHiCompSpec xs m Q X → Func.wp Γ f64_sqrt_hi_body xs m Q X := by
  rintro ⟨x, ⟨⟩⟩ mem Q X ⟨hx, hxNN, hxBd, hQ⟩
  have hQp : ∀ r : BitVec 64,
      (f64IsFinite r = true ∧ 0 ≤ f64ValRat r ∧ f64ValRat x ≤ ratSq (f64ValRat r) ∧
        (∀ B : Rat, 0 ≤ B → f64ValRat x ≤ ratSq B →
          f64ValRat r ≤ (1 + 8 * u64) * B + 8 * eta64)) → Q (r, ()) mem :=
    fun r ⟨h1, h2, h3, h4⟩ => hQ r h1 h2 h3 h4
  clear hQ
  unfold Func.wp f64_sqrt_hi_body
  sym =>
    fsteps
    · tactic =>
        have hlt := (fcmpLeaf_lt_zero_iff hx).mp (by assumption)
        grind
    · tactic =>
        have hx0 : f64ValRat x = 0 := (fcmpLeaf_eq_zero_iff hx).mp (by assumption)
        refine ⟨f64IsFinite_zero, by rw [f64ValRat_zero']; decide,
          by rw [f64ValRat_zero', hx0]; unfold ratSq; grind, fun B hB _ => ?_⟩
        rw [f64ValRat_zero']
        have h1 := Rat.mul_nonneg (by have := u64_pos; grind : 0 ≤ 1 + 8 * u64) hB
        have h2 := eta64_pos
        grind
    · fcall hUp
      fsteps
      tactic =>
        obtain ⟨hnan, hsFin⟩ := fsqrt_finite_of_nonneg hx hxNN
        have hreq : r = f64Sqrt x := floatResultRel_eq_pack_of_res_not_nan (by assumption) hnan
        rw [hreq]; exact ivNextUp_sqrt_bound hx hxNN hxBd hsFin
    · tactic => exact False.elim (not_iv_is_finite_false hx (by assumption))

/-! ## 3. Cauchy–Schwarz Norm Enclosure Completeness (`iv_norm_dot_err_hi`,
  `iv_norm_enclose_pair`) -/

private theorem norm_dot_err_hi_ub {a2 inv1mcHi ctHi etaN sum1 a2Hi caHi ctCa errHi : BitVec 64}
    {Ca : Rat}
    (hinvNN : 0 ≤ f64ValRat inv1mcHi) (hinvLe2 : f64ValRat inv1mcHi ≤ 2)
    (hctNN : 0 ≤ f64ValRat ctHi) (hetaNN : 0 ≤ f64ValRat etaN)
    (hCaNN : 0 ≤ Ca) (hCaSq : f64ValRat inv1mcHi * (f64ValRat a2 + f64ValRat etaN) ≤ ratSq Ca)
    (hsum1Le : f64ValRat sum1 ≤ (1 + 4 * u64) * (f64ValRat a2 + f64ValRat etaN) + 4 * eta64)
    (ha2HiLe : f64ValRat a2Hi ≤ (1 + 4 * u64) * (f64ValRat inv1mcHi * f64ValRat sum1) + 4 * eta64)
    (hcaHiBd : ∀ B : Rat, 0 ≤ B → f64ValRat a2Hi ≤ ratSq B →
      f64ValRat caHi ≤ (1 + 8 * u64) * B + 8 * eta64)
    (hctCaLe : f64ValRat ctCa ≤ (1 + 4 * u64) * (f64ValRat ctHi * f64ValRat caHi) + 4 * eta64)
    (herrHiLe : f64ValRat errHi ≤ (1 + 4 * u64) * (f64ValRat ctCa + f64ValRat etaN) + 4 * eta64) :
    f64ValRat errHi ≤ 2 * f64ValRat ctHi * Ca + 2 * f64ValRat etaN +
      16 * f64ValRat ctHi * pow2Z (-537) + 16 * eta64 := by
  have huSmall : 16 * u64 ≤ (1 : Rat) / 16 := by
    have h1 : 16 * u64 = pow2Z (-49) := by
      unfold u64
      rw [show (-49 : Int) = (-50) + 1 by omega, pow2Z_add_one,
          show (-50 : Int) = (-51) + 1 by omega, pow2Z_add_one,
          show (-51 : Int) = (-52) + 1 by omega, pow2Z_add_one,
          show (-52 : Int) = (-53) + 1 by omega, pow2Z_add_one]; grind
    have h2 : (1 : Rat) / 16 = pow2Z (-4) := by
      rw [show (-4 : Int) = -(4 : Nat) by omega, pow2Z_neg, pow2Z_ofNat_eq 4]; grind
    rw [h1, h2]; exact pow2Z_le_of_le (by omega)
  have h1u2 : (1 + 4 * u64) * (1 + 4 * u64) ≤ (1 + 16 * u64) := by
    have hu2 : 16 * u64 * u64 ≤ 8 * u64 := by
      have := Rat.mul_le_mul_of_nonneg_right (by grind : 16 * u64 ≤ 8) (Rat.le_of_lt u64_pos)
      grind
    grind
  have hinvSum : f64ValRat inv1mcHi * f64ValRat sum1 ≤ (1 + 4 * u64) * ratSq Ca + 8 * eta64 := by
    have hm1 := Rat.mul_le_mul_of_nonneg_left hsum1Le hinvNN
    have hm2 := Rat.mul_le_mul_of_nonneg_left hCaSq (by have := u64_pos; grind : 0 ≤ 1 + 4 * u64)
    have hm3 := Rat.mul_le_mul_of_nonneg_right hinvLe2
      (by have := eta64_pos; grind : 0 ≤ 4 * eta64)
    grind
  have ha2Ca : f64ValRat a2Hi ≤ ratSq ((1 + 8 * u64) * Ca + 4 * pow2Z (-537)) := by
    have hm1 := Rat.mul_le_mul_of_nonneg_left hinvSum
      (by have := u64_pos; grind : 0 ≤ 1 + 4 * u64)
    have hm2 := Rat.mul_le_mul_of_nonneg_right h1u2 (ratSq_nonneg Ca)
    have he1 : (1 + 4 * u64) * (8 * eta64) + 4 * eta64 ≤ 16 * eta64 := by
      have := Rat.mul_le_mul_of_nonneg_right (by grind : 1 + 4 * u64 ≤ 3 / 2)
        (by have := eta64_pos; grind : 0 ≤ 8 * eta64)
      grind
    have h537 : 16 * eta64 ≤ ratSq (4 * pow2Z (-537)) := by
      unfold ratSq eta64
      have hpow : pow2Z (-537) * pow2Z (-537) = pow2Z (-1074) := by rw [← pow2Z_add]; rfl
      have h1074 : pow2Z (-1074) = 2 * pow2Z (-1075) := by rw [← pow2Z_add_one]; rfl
      have := pow2Z_pos (-1075); grind
    have hsqExp : (1 + 16 * u64) * ratSq Ca + ratSq (4 * pow2Z (-537)) ≤
        ratSq ((1 + 8 * u64) * Ca + 4 * pow2Z (-537)) := by
      unfold ratSq
      have hcross : 0 ≤ 2 * ((1 + 8 * u64) * Ca) * (4 * pow2Z (-537)) :=
        Rat.mul_nonneg
          (Rat.mul_nonneg (by decide : (0 : Rat) ≤ 2)
            (Rat.mul_nonneg (by have := u64_pos; grind : 0 ≤ 1 + 8 * u64) hCaNN))
          (Rat.mul_nonneg (by decide : (0 : Rat) ≤ 4) (Rat.le_of_lt (pow2Z_pos (-537))))
      have hsqU : 0 ≤ 64 * u64 * u64 * (Ca * Ca) :=
        Rat.mul_nonneg (Rat.mul_nonneg (by have := u64_pos; grind) (Rat.le_of_lt u64_pos))
          (Rat.mul_nonneg hCaNN hCaNN)
      grind
    grind
  have hcaLe := hcaHiBd ((1 + 8 * u64) * Ca + 4 * pow2Z (-537))
    (by
      have h1 := Rat.mul_nonneg (by have := u64_pos; grind : 0 ≤ 1 + 8 * u64) hCaNN
      have := pow2Z_pos (-537); grind) ha2Ca
  have hcaSimp : f64ValRat caHi ≤ (3 / 2) * Ca + 8 * pow2Z (-537) := by
    have h1 : (1 + 8 * u64) * ((1 + 8 * u64) * Ca) ≤ (3 / 2) * Ca := by
      have hm := Rat.mul_le_mul_of_nonneg_right (by
        have hu2 : 64 * u64 * u64 ≤ 4 * u64 := by
          have := Rat.mul_le_mul_of_nonneg_right (by grind : 64 * u64 ≤ 4) (Rat.le_of_lt u64_pos)
          grind
        grind : (1 + 8 * u64) * (1 + 8 * u64) ≤ 3 / 2) hCaNN
      grind
    have h2 : (1 + 8 * u64) * (4 * pow2Z (-537)) ≤ 6 * pow2Z (-537) := by
      have := Rat.mul_le_mul_of_nonneg_right (by grind : 1 + 8 * u64 ≤ 3 / 2)
        (by have := pow2Z_pos (-537); grind : 0 ≤ 4 * pow2Z (-537))
      grind
    have h3 : 8 * eta64 ≤ 2 * pow2Z (-537) := by
      have : 8 * eta64 = pow2Z (-1072) := by
        unfold eta64
        rw [show (-1072 : Int) = (-1073) + 1 by omega, pow2Z_add_one,
            show (-1073 : Int) = (-1074) + 1 by omega, pow2Z_add_one,
            show (-1074 : Int) = (-1075) + 1 by omega, pow2Z_add_one]; grind
      rw [this]
      have hle := pow2Z_le_of_le (show (-1072 : Int) ≤ -537 by omega)
      have := pow2Z_pos (-537); grind
    grind
  have hctCaBd : f64ValRat ctCa ≤
      (1 + 4 * u64) * (f64ValRat ctHi * ((3 / 2) * Ca + 8 * pow2Z (-537))) + 4 * eta64 := by
    have hm1 := Rat.mul_le_mul_of_nonneg_left hcaSimp hctNN
    have hm2 := Rat.mul_le_mul_of_nonneg_left hm1 (by have := u64_pos; grind : 0 ≤ 1 + 4 * u64)
    grind
  have hfin1 : (1 + 4 * u64) * ((1 + 4 * u64) *
      (f64ValRat ctHi * ((3 / 2) * Ca + 8 * pow2Z (-537)))) ≤
      2 * f64ValRat ctHi * Ca + 16 * f64ValRat ctHi * pow2Z (-537) := by
    have h1 : (1 + 4 * u64) * (1 + 4 * u64) ≤ (4 : Rat) / 3 := by grind
    have hm := Rat.mul_le_mul_of_nonneg_right h1
      (Rat.mul_nonneg hctNN (by
        have := pow2Z_pos (-537); grind : 0 ≤ (3 / 2) * Ca + 8 * pow2Z (-537)))
    have h12 : 0 ≤ f64ValRat ctHi * pow2Z (-537) :=
      Rat.mul_nonneg hctNN (Rat.le_of_lt (pow2Z_pos (-537)))
    have hassoc : (1 + 4 * u64) * ((1 + 4 * u64) *
        (f64ValRat ctHi * ((3 / 2) * Ca + 8 * pow2Z (-537)))) =
        ((1 + 4 * u64) * (1 + 4 * u64)) *
        (f64ValRat ctHi * ((3 / 2) * Ca + 8 * pow2Z (-537))) := by grind
    rw [hassoc]; grind
  have hfin2 : (1 + 4 * u64) * (4 * eta64 + f64ValRat etaN) + 4 * eta64 ≤
      2 * f64ValRat etaN + 16 * eta64 := by
    have he := eta64_pos
    have hm := Rat.mul_le_mul_of_nonneg_right (by grind : 1 + 4 * u64 ≤ 2)
      (by grind : 0 ≤ 4 * eta64 + f64ValRat etaN)
    grind
  have hmul := Rat.mul_le_mul_of_nonneg_left
    (show f64ValRat ctCa + f64ValRat etaN ≤
      (1 + 4 * u64) * (f64ValRat ctHi * ((3 / 2) * Ca + 8 * pow2Z (-537))) +
        (4 * eta64 + f64ValRat etaN) by grind)
    (by have := u64_pos; grind : 0 ≤ 1 + 4 * u64)
  have hdist : (1 + 4 * u64) * ((1 + 4 * u64) *
      (f64ValRat ctHi * ((3 / 2) * Ca + 8 * pow2Z (-537))) + (4 * eta64 + f64ValRat etaN)) =
      (1 + 4 * u64) * ((1 + 4 * u64) * (f64ValRat ctHi * ((3 / 2) * Ca + 8 * pow2Z (-537)))) +
      (1 + 4 * u64) * (4 * eta64 + f64ValRat etaN) := by grind
  rw [hdist] at hmul
  grind

public theorem iv_norm_dot_err_hi_comp_wp (Γ : Env)
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiCompSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiCompSpec)
    (hSqrtHi : Γ.Has "f64_sqrt_hi" f64SqrtHiCompSpec) :
    ∀ xs m Q X, ivNormDotErrHiCompSpec xs m Q X →
      Func.wp Γ iv_norm_dot_err_hi_body xs m Q X := by
  rintro ⟨a2, inv1mcHi, ctHi, etaN, ⟨⟩⟩ mem Q X
    ⟨ha2F, ha2NN, hinvF, hinvNN, hinvLe2, hctF, hctNN, hctBd, hetaF, hetaNN, hetaBd, hsumBd, hQ⟩
  unfold Func.wp iv_norm_dot_err_hi_body
  have huSmall : 16 * u64 ≤ (1 : Rat) / 16 := by
    have h1 : 16 * u64 = pow2Z (-49) := by
      unfold u64
      rw [show (-49 : Int) = (-50) + 1 by omega, pow2Z_add_one,
          show (-50 : Int) = (-51) + 1 by omega, pow2Z_add_one,
          show (-51 : Int) = (-52) + 1 by omega, pow2Z_add_one,
          show (-52 : Int) = (-53) + 1 by omega, pow2Z_add_one]; grind
    have h2 : (1 : Rat) / 16 = pow2Z (-4) := by
      rw [show (-4 : Int) = -(4 : Nat) by omega, pow2Z_neg, pow2Z_ofNat_eq 4]; grind
    rw [h1, h2]; exact pow2Z_le_of_le (by omega)
  have hsumAbs : (f64ValRat a2 + f64ValRat etaN).abs ≤ pow2Z 950 := by
    rw [rat_abs_eq, ite_eq_left (by grind)]
    exact Rat.le_trans hsumBd (pow2Z_le_of_le (by omega))
  sym =>
    fsteps_nogrp
    ftactic =>
      refine head_wp_call (vs := (a2, etaN, ())) rfl
        (hAddHi (a2, etaN, ()) mem _ X ⟨ha2F, hetaF, hsumAbs, fun sum1 hsum1F hsum1Ge hsum1Le =>
          ?_⟩)
      rw [rat_abs_eq (f64ValRat a2 + f64ValRat etaN), ite_eq_left (by grind)] at hsum1Le
      have hsum1NN : 0 ≤ f64ValRat sum1 := by grind
      have hsum1Bd : f64ValRat sum1 ≤ pow2Z 882 := by
        have hm1 :=
          Rat.mul_le_mul_of_nonneg_left hsumBd (by have := u64_pos; grind : 0 ≤ 1 + 4 * u64)
        have hm2 := Rat.mul_le_mul_of_nonneg_right (by grind : 1 + 4 * u64 ≤ 2)
          (Rat.le_of_lt (pow2Z_pos 880))
        have h2 : 4 * eta64 ≤ pow2Z 880 := by
          have : 4 * eta64 = pow2Z (-1073) := by
            unfold eta64; rw [show (-1073 : Int) = (-1074) + 1 by omega, pow2Z_add_one,
              show (-1074 : Int) = (-1075) + 1 by omega, pow2Z_add_one]; grind
          rw [this]; exact pow2Z_le_of_le (by omega)
        have h882 : pow2Z 882 = 4 * pow2Z 880 := by
          rw [show (882 : Int) = 881 + 1 by omega, pow2Z_add_one,
              show (881 : Int) = 880 + 1 by omega, pow2Z_add_one]; grind
        have := pow2Z_pos 880; grind
      have hprodNN : 0 ≤ f64ValRat inv1mcHi * f64ValRat sum1 := Rat.mul_nonneg hinvNN hsum1NN
      have hprodBd : f64ValRat inv1mcHi * f64ValRat sum1 ≤ pow2Z 883 := by
        have h1 := Rat.mul_le_mul_of_nonneg_right hinvLe2 hsum1NN
        have h2 := Rat.mul_le_mul_of_nonneg_left hsum1Bd (by decide : (0 : Rat) ≤ 2)
        have h883 : pow2Z 883 = 2 * pow2Z 882 := by rw [← pow2Z_add_one]; rfl
        grind
      have hprodAbs : (f64ValRat inv1mcHi * f64ValRat sum1).abs ≤ pow2Z 950 := by
        rw [rat_abs_eq, ite_eq_left hprodNN]
        exact Rat.le_trans hprodBd (pow2Z_le_of_le (by omega))
      sym =>
        fsteps_nogrp
        ftactic =>
          refine head_wp_call (vs := (inv1mcHi, sum1, ())) rfl
            (hMulHi (inv1mcHi, sum1, ()) mem _ X
              ⟨hinvF, hsum1F, hprodAbs, fun a2Hi ha2HiF ha2HiGe ha2HiLe => ?_⟩)
          rw [rat_abs_eq (f64ValRat inv1mcHi * f64ValRat sum1), ite_eq_left hprodNN] at ha2HiLe
          have ha2HiNN : 0 ≤ f64ValRat a2Hi := by grind
          have ha2Hi900 : f64ValRat a2Hi ≤ pow2Z 900 := by
            have hm1 := Rat.mul_le_mul_of_nonneg_left hprodBd
              (by have := u64_pos; grind : 0 ≤ 1 + 4 * u64)
            have hm2 := Rat.mul_le_mul_of_nonneg_right (by grind : 1 + 4 * u64 ≤ 2)
              (Rat.le_of_lt (pow2Z_pos 883))
            have h2 : 4 * eta64 ≤ pow2Z 883 := by
              have : 4 * eta64 = pow2Z (-1073) := by
                unfold eta64; rw [show (-1073 : Int) = (-1074) + 1 by omega, pow2Z_add_one,
                  show (-1074 : Int) = (-1075) + 1 by omega, pow2Z_add_one]; grind
              rw [this]; exact pow2Z_le_of_le (by omega)
            have h885 : pow2Z 885 = 4 * pow2Z 883 := by
              rw [show (885 : Int) = 884 + 1 by omega, pow2Z_add_one,
                  show (884 : Int) = 883 + 1 by omega, pow2Z_add_one]; grind
            have hle := pow2Z_le_of_le (show (885 : Int) ≤ 900 by omega)
            have := pow2Z_pos 883; grind
          sym =>
            fsteps_nogrp
            ftactic =>
              refine head_wp_call (vs := (a2Hi, ())) rfl
                (hSqrtHi (a2Hi, ()) mem _ X
                  ⟨ha2HiF, ha2HiNN, ha2Hi900, fun caHi hcaHiF hcaHiNN hcaHiSq hcaHiBd => ?_⟩)
              have hcaHi452 : f64ValRat caHi ≤ pow2Z 452 := by
                have hB := hcaHiBd (pow2Z 450) (Rat.le_of_lt (pow2Z_pos 450)) (by
                  unfold ratSq; rw [← pow2Z_add]; exact ha2Hi900)
                have h1 : (1 + 8 * u64) * pow2Z 450 ≤ 2 * pow2Z 450 :=
                  Rat.mul_le_mul_of_nonneg_right (by grind) (Rat.le_of_lt (pow2Z_pos 450))
                have h2 : 8 * eta64 ≤ pow2Z 450 := by
                  have : 8 * eta64 = pow2Z (-1072) := by
                    unfold eta64
                    rw [show (-1072 : Int) = (-1073) + 1 by omega, pow2Z_add_one,
                        show (-1073 : Int) = (-1074) + 1 by omega, pow2Z_add_one,
                        show (-1074 : Int) = (-1075) + 1 by omega, pow2Z_add_one]; grind
                  rw [this]; exact pow2Z_le_of_le (by omega)
                have h452 : pow2Z 452 = 4 * pow2Z 450 := by
                  rw [show (452 : Int) = 451 + 1 by omega, pow2Z_add_one,
                      show (451 : Int) = 450 + 1 by omega, pow2Z_add_one]; grind
                have := pow2Z_pos 450; grind
              have hctCaNN : 0 ≤ f64ValRat ctHi * f64ValRat caHi := Rat.mul_nonneg hctNN hcaHiNN
              have hctCaAbs : (f64ValRat ctHi * f64ValRat caHi).abs ≤ pow2Z 950 := by
                rw [rat_abs_eq, ite_eq_left hctCaNN]
                have hm := rat_mul_le_mul hctNN hcaHiNN hctBd hcaHi452
                rw [← pow2Z_add] at hm
                exact Rat.le_trans hm (pow2Z_le_of_le (by omega))
              sym =>
                fsteps_nogrp
                ftactic =>
                  refine head_wp_call (vs := (ctHi, caHi, ())) rfl
                    (hMulHi (ctHi, caHi, ()) mem _ X
                      ⟨hctF, hcaHiF, hctCaAbs, fun ctCa hctCaF hctCaGe hctCaLe => ?_⟩)
                  rw [rat_abs_eq (f64ValRat ctHi * f64ValRat caHi), ite_eq_left hctCaNN] at hctCaLe
                  have hctCaNN' : 0 ≤ f64ValRat ctCa := by grind
                  have herrArgAbs : (f64ValRat ctCa + f64ValRat etaN).abs ≤ pow2Z 950 := by
                    rw [rat_abs_eq, ite_eq_left (by grind)]
                    have h1 : f64ValRat ctHi * f64ValRat caHi ≤ pow2Z 902 := by
                      have hm := rat_mul_le_mul hctNN hcaHiNN hctBd hcaHi452
                      rwa [← pow2Z_add] at hm
                    have hm1 := Rat.mul_le_mul_of_nonneg_left h1
                      (by have := u64_pos; grind : 0 ≤ 1 + 4 * u64)
                    have hm2 := Rat.mul_le_mul_of_nonneg_right (by grind : 1 + 4 * u64 ≤ 2)
                      (Rat.le_of_lt (pow2Z_pos 902))
                    have h3 : 4 * eta64 ≤ pow2Z 902 := by
                      have : 4 * eta64 = pow2Z (-1073) := by
                        unfold eta64; rw [show (-1073 : Int) = (-1074) + 1 by omega, pow2Z_add_one,
                          show (-1074 : Int) = (-1075) + 1 by omega, pow2Z_add_one]; grind
                      rw [this]; exact pow2Z_le_of_le (by omega)
                    have h4 : f64ValRat etaN ≤ pow2Z 902 :=
                      Rat.le_trans hetaBd (pow2Z_le_of_le (by omega))
                    have h904 : pow2Z 904 = 4 * pow2Z 902 := by
                      rw [show (904 : Int) = 903 + 1 by omega, pow2Z_add_one,
                          show (903 : Int) = 902 + 1 by omega, pow2Z_add_one]; grind
                    have hle := pow2Z_le_of_le (show (904 : Int) ≤ 950 by omega)
                    have := pow2Z_pos 902; grind
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      refine head_wp_call (vs := (ctCa, etaN, ())) rfl
                        (hAddHi (ctCa, etaN, ()) mem _ X
                          ⟨hctCaF, hetaF, herrArgAbs, fun errHi herrHiF herrHiGe herrHiLe => ?_⟩)
                      rw [rat_abs_eq (f64ValRat ctCa + f64ValRat etaN),
                        ite_eq_left (by grind)] at herrHiLe
                      have hQp : ∀ r : BitVec 64,
                          (f64IsFinite r = true ∧
                            (∃ ca : BitVec 64, f64IsFinite ca = true ∧ 0 ≤ f64ValRat ca ∧
                              f64ValRat inv1mcHi * (f64ValRat a2 + f64ValRat etaN) ≤
                                ratSq (f64ValRat ca) ∧
                              f64ValRat ctHi * f64ValRat ca + f64ValRat etaN ≤ f64ValRat r) ∧
                            (∀ Ca : Rat, 0 ≤ Ca →
                              f64ValRat inv1mcHi * (f64ValRat a2 + f64ValRat etaN) ≤ ratSq Ca →
                              f64ValRat r ≤ 2 * f64ValRat ctHi * Ca + 2 * f64ValRat etaN +
                                16 * f64ValRat ctHi * pow2Z (-537) + 16 * eta64)) → Q (r, ()) mem :=
                        fun r ⟨h1, h2, h3⟩ => hQ r h1 h2 h3
                      clear hQ
                      sym =>
                        fsteps_nogrp
                        tactic =>
                          have hm := Rat.mul_le_mul_of_nonneg_left hsum1Ge hinvNN
                          have hs1 : f64ValRat sum1 ≤
                            (1 + 4 * u64) * (f64ValRat a2 + f64ValRat etaN) + 4 * eta64 := by
                            grind
                          have ha2s : f64ValRat a2Hi ≤
                            (1 + 4 * u64) * (f64ValRat inv1mcHi * f64ValRat sum1) + 4 * eta64 := by
                            grind
                          have hcts : f64ValRat ctCa ≤
                            (1 + 4 * u64) * (f64ValRat ctHi * f64ValRat caHi) + 4 * eta64 := by
                            grind
                          have herrs : f64ValRat errHi ≤
                            (1 + 4 * u64) * (f64ValRat ctCa + f64ValRat etaN) + 4 * eta64 := by
                            grind
                          exact ⟨herrHiF, ⟨caHi, hcaHiF, hcaHiNN, by grind, by grind⟩,
                            fun Ca hCaNN hCaSq => norm_dot_err_hi_ub hinvNN hinvLe2 hctNN hetaNN
                              hCaNN hCaSq hs1 ha2s hcaHiBd hcts herrs⟩

public theorem iv_norm_enclose_pair_comp_wp (Γ : Env)
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiCompSpec)
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoCompSpec)
    (hAddHiOld : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hSubLoOld : Γ.Has "f64_sub_lo" f64SubLoSpec)
    (hNormErr : Γ.Has "iv_norm_dot_err_hi" ivNormDotErrHiCompSpec) :
    ∀ xs m Q X, ivNormEnclosePairCompSpec xs m Q X →
      Func.wp Γ iv_norm_enclose_pair_body xs m Q X := by
  rintro ⟨inv1mcHi, ctHi, etaN, loPtr, hiPtr, ⟨⟩⟩ mem Q X
    ⟨s0, a20, R, hm, hs0F, hs0Bd, ha2F, ha2NN, hinvF, hinvNN, hinvLe2, hctF, hctNN, hctBd,
     hetaF, hetaNN, hetaBd, hsumBd, hQ⟩
  unfold Func.wp iv_norm_enclose_pair_body
  sym =>
    fsteps_nogrp
    ftactic =>
      refine head_wp_call (vs := (a20, inv1mcHi, ctHi, etaN, ())) rfl
        (hNormErr (a20, inv1mcHi, ctHi, etaN, ()) mem _ X
          ⟨ha2F, ha2NN, hinvF, hinvNN, hinvLe2, hctF, hctNN, hctBd, hetaF, hetaNN, hetaBd, hsumBd,
            fun errHi herrF hErrSound hErrUb => ?_⟩)
      by_cases herrBd : (f64ValRat errHi).abs ≤ pow2Z 900
      · have hsubAbs : (f64ValRat s0 - f64ValRat errHi).abs ≤ pow2Z 950 := by
          have htri := rat_abs_add_le (f64ValRat s0) (-f64ValRat errHi)
          rw [rat_abs_neg, show f64ValRat s0 + -f64ValRat errHi =
            f64ValRat s0 - f64ValRat errHi by grind] at htri
          have h1 : pow2Z 880 ≤ pow2Z 900 := pow2Z_le_of_le (by omega)
          have h2 : 2 * pow2Z 900 = pow2Z 901 := (pow2Z_add_one 900).symm
          have h3 : pow2Z 901 ≤ pow2Z 950 := pow2Z_le_of_le (by omega)
          grind
        have haddAbs : (f64ValRat s0 + f64ValRat errHi).abs ≤ pow2Z 950 := by
          have htri := rat_abs_add_le (f64ValRat s0) (f64ValRat errHi)
          have h1 : pow2Z 880 ≤ pow2Z 900 := pow2Z_le_of_le (by omega)
          have h2 : 2 * pow2Z 900 = pow2Z 901 := (pow2Z_add_one 900).symm
          have h3 : pow2Z 901 ≤ pow2Z 950 := pow2Z_le_of_le (by omega)
          grind
        sym =>
          fsteps_nogrp
          ftactic =>
            refine head_wp_call (vs := (s0, errHi, ())) rfl
              (hSubLo (s0, errHi, ()) mem _ X ⟨hs0F, herrF, hsubAbs, fun vLo hvLoF hvLoGe hvLoLe =>
                ?_⟩)
            sym =>
              fsteps_nogrp
              ftactic =>
                refine head_wp_call (vs := (s0, errHi, ())) rfl
                  (hAddHi (s0, errHi, ()) mem _ X ⟨hs0F, herrF, haddAbs,
                    fun vHi hvHiF hvHiGe hvHiLe => ?_⟩)
                sym =>
                  fsteps_nogrp
                  · tactic =>
                      obtain ⟨ca, hcaF, hcaNN, hcaSq, herrGe⟩ := hErrSound
                      have herrNN : 0 ≤ f64ValRat errHi := by
                        have := Rat.mul_nonneg hctNN hcaNN; grind
                      refine hQ true vLo vHi _ (by framecalc) fun _ =>
                        ⟨hvLoF, hvHiF, errHi, ca, herrF, hcaF, hcaNN, hcaSq, herrGe, hvLoLe, hvHiGe,
                          fun Ca hCaNN hCaSq hBd => ?_⟩
                      have hUb := hErrUb Ca hCaNN hCaSq
                      have hsubAbsLe : (f64ValRat s0 - f64ValRat errHi).abs ≤
                          (f64ValRat s0).abs + (2 * f64ValRat ctHi * Ca + 2 * f64ValRat etaN +
                            16 * f64ValRat ctHi * pow2Z (-537) + 16 * eta64) := by
                        have htri := rat_abs_add_le (f64ValRat s0) (-f64ValRat errHi)
                        rw [rat_abs_neg, rat_abs_eq (f64ValRat errHi), ite_eq_left herrNN,
                          show f64ValRat s0 + -f64ValRat errHi =
                            f64ValRat s0 - f64ValRat errHi by grind] at htri
                        grind
                      have haddAbsLe : (f64ValRat s0 + f64ValRat errHi).abs ≤
                          (f64ValRat s0).abs + (2 * f64ValRat ctHi * Ca + 2 * f64ValRat etaN +
                            16 * f64ValRat ctHi * pow2Z (-537) + 16 * eta64) := by
                        have htri := rat_abs_add_le (f64ValRat s0) (f64ValRat errHi)
                        rw [rat_abs_eq (f64ValRat errHi), ite_eq_left herrNN] at htri
                        grind
                      have hm1 := Rat.mul_le_mul_of_nonneg_left hsubAbsLe
                        (by have := u64_pos; grind : 0 ≤ 4 * u64)
                      have hm2 := Rat.mul_le_mul_of_nonneg_left haddAbsLe
                        (by have := u64_pos; grind : 0 ≤ 4 * u64)
                      exact ⟨by grind, by grind⟩
                  · tactic => exact False.elim (not_iv_is_finite_false hvHiF (by assumption))
                  · tactic => exact False.elim (not_iv_is_finite_false hvLoF (by assumption))
      · sym =>
          fsteps_nogrp
          fcall hSubLoOld; rename_i vLo hvLo
          fsteps_nogrp
          fcall hAddHiOld; rename_i vHi hvHi
          fsteps_nogrp
          · tactic =>
              have hvLoF : f64IsFinite vLo = true :=
                (f64IsFinite_iff_expMask vLo).mpr (by assumption)
              have hvHiF : f64IsFinite vHi = true :=
                (f64IsFinite_iff_expMask vHi).mpr (by assumption)
              obtain ⟨_, _, hloLe⟩ := hvLo hvLoF
              obtain ⟨_, _, hhiGe⟩ := hvHi hvHiF
              obtain ⟨ca, hcaF, hcaNN, hcaSq, herrGe⟩ := hErrSound
              have herrNN : 0 ≤ f64ValRat errHi := by
                have := Rat.mul_nonneg hctNN hcaNN; grind
              refine hQ true vLo vHi _ (by framecalc) fun _ =>
                ⟨hvLoF, hvHiF, errHi, ca, herrF, hcaF, hcaNN, hcaSq, herrGe, hloLe, hhiGe,
                  fun Ca hCaNN hCaSq _ => ?_⟩
              exfalso
              have hUb := hErrUb Ca hCaNN hCaSq
              have h1 : (f64ValRat errHi).abs ≤ pow2Z 880 := by
                rw [rat_abs_eq, ite_eq_left herrNN]; grind
              exact herrBd (Rat.le_trans h1 (pow2Z_le_of_le (by omega)))
          · tactic => exact hQ false s0 a20 mem hm (fun h => nomatch h)
          · tactic => exact hQ false s0 a20 mem hm (fun h => nomatch h)

#assert_std3 f64_add_lo_comp_wp
#assert_std3 f64_add_hi_comp_wp
#assert_std3 f64_sub_lo_comp_wp
#assert_std3 f64_sub_hi_comp_wp
#assert_std3 f64_mul_lo_comp_wp
#assert_std3 f64_mul_hi_comp_wp
#assert_std3 f64_div_lo_comp_wp
#assert_std3 f64_div_hi_comp_wp
#assert_std3 f64_sqrt_hi_comp_wp
#assert_std3 iv_norm_dot_err_hi_comp_wp
#assert_std3 iv_norm_enclose_pair_comp_wp

end LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Iv64ScalarComp
