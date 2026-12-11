/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0

/-!
# `NumOpt.Proofs.Iv64Scalar`: Scalar Outward-Rounding WP Proofs for `iv64.h` (`<= std3`)

Verifies the 12 scalar functions of `iv64.h` (`f64_next_{up,dn}`,
`f64_{add,sub,mul,div,sqrt}_{lo,hi}`) in `namespace LeanQbe.T.Examples.NumOpt.Proofs.Iv64`,
re-exported by `LeanQbe.T.Examples.NumOpt.Proofs.Iv64`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.foldPk true
set_option framecalc.normIdx true

namespace LeanQbe.T.Examples.NumOpt.Proofs.Iv64

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext FC.Head LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Src.Checker
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
open LeanQbe.T.Examples.GrindCheckers.Common
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.C0Grind
open Float.Model

private theorem f64ValRat_zero' : f64ValRat (0 : BitVec 64) = 0 := f64ValRat_zero

/-- `f64_next_up` computes `ivNextUp x` bit-for-bit. -/
public theorem f64_next_up_wp (Γ : Env) :
    ∀ xs m Q X, f64NextUpSpec xs m Q X → Func.wp Γ f64_next_up_body xs m Q X := by
  rintro ⟨x, ⟨⟩⟩ mem Q X hQ
  unfold Func.wp f64_next_up_body
  sym =>
    fsteps
    all_goals tactic =>
      unfold f64NextUpSpec ivNextUp at hQ
      have hmod : x.toNat &&& 9223372036854775807 = x.toNat % 9223372036854775808 :=
        Nat.and_two_pow_sub_one_eq_mod x.toNat 63
      simp_all [BitVec.lt_def, beq_iff_eq, bne_iff_ne]
      try (have : ¬(9218868437227405312 < x.toNat % 9223372036854775808) := by omega
           simp_all)

/-- `f64_next_dn` computes `ivNextDn x` bit-for-bit. -/
public theorem f64_next_dn_wp (Γ : Env) :
    ∀ xs m Q X, f64NextDnSpec xs m Q X → Func.wp Γ f64_next_dn_body xs m Q X := by
  rintro ⟨x, ⟨⟩⟩ mem Q X hQ
  unfold Func.wp f64_next_dn_body
  sym =>
    fsteps
    all_goals tactic =>
      unfold f64NextDnSpec ivNextDn at hQ
      have hmod : x.toNat &&& 9223372036854775807 = x.toNat % 9223372036854775808 :=
        Nat.and_two_pow_sub_one_eq_mod x.toNat 63
      simp_all [BitVec.lt_def, beq_iff_eq]
      try (have : ¬(9218868437227405312 < x.toNat % 9223372036854775808) := by omega
           simp_all)

/-- `f64_add_lo` satisfies `f64AddLoSpec`. -/
public theorem f64_add_lo_wp (Γ : Env)
    (hDn : Γ.Has "f64_next_dn" f64NextDnSpec) :
    ∀ xs m Q X, f64AddLoSpec xs m Q X → Func.wp Γ f64_add_lo_body xs m Q X := by
  rintro ⟨a, b, ⟨⟩⟩ mem Q X hQ
  unfold Func.wp f64_add_lo_body
  sym =>
    fsteps
    · tactic =>
        intro _
        have ha : f64IsFinite a = true := (f64IsFinite_iff_expMask a).mpr (by assumption)
        have hb : f64IsFinite b = true := (f64IsFinite_iff_expMask b).mpr (by assumption)
        have hb0 : f64ValRat b = 0 := (fcmpLeaf_eq_zero_iff hb).mp (by assumption)
        exact ⟨ha, hb, by rw [hb0]; grind⟩
    · tactic =>
        intro _
        have ha : f64IsFinite a = true := (f64IsFinite_iff_expMask a).mpr (by assumption)
        have hb : f64IsFinite b = true := (f64IsFinite_iff_expMask b).mpr (by assumption)
        have ha0 : f64ValRat a = 0 := (fcmpLeaf_eq_zero_iff ha).mp (by assumption)
        exact ⟨ha, hb, by rw [ha0]; grind⟩
    · fcall hDn
      fsteps
      tactic =>
        intro hrf
        have ha : f64IsFinite a = true := (f64IsFinite_iff_expMask a).mpr (by assumption)
        have hb : f64IsFinite b = true := (f64IsFinite_iff_expMask b).mpr (by assumption)
        obtain ⟨hnan, hno⟩ := fadd_nearestOrOverflow ha hb
        have hseq : r = f64Add a b := floatResultRel_eq_pack_of_res_not_nan (by assumption) hnan
        exact ⟨ha, hb, hseq ▸ ivNextDn_le_of_nearestOrOverflow hno (hseq ▸ hrf)⟩
    · tactic => intro hf; exact absurd hf (by decide)
    · tactic => intro hf; exact absurd hf (by decide)

/-- `f64_add_hi` satisfies `f64AddHiSpec`. -/
public theorem f64_add_hi_wp (Γ : Env)
    (hUp : Γ.Has "f64_next_up" f64NextUpSpec) :
    ∀ xs m Q X, f64AddHiSpec xs m Q X → Func.wp Γ f64_add_hi_body xs m Q X := by
  rintro ⟨a, b, ⟨⟩⟩ mem Q X hQ
  unfold Func.wp f64_add_hi_body
  sym =>
    fsteps
    · tactic =>
        intro _
        have ha : f64IsFinite a = true := (f64IsFinite_iff_expMask a).mpr (by assumption)
        have hb : f64IsFinite b = true := (f64IsFinite_iff_expMask b).mpr (by assumption)
        have hb0 : f64ValRat b = 0 := (fcmpLeaf_eq_zero_iff hb).mp (by assumption)
        exact ⟨ha, hb, by rw [hb0]; grind⟩
    · tactic =>
        intro _
        have ha : f64IsFinite a = true := (f64IsFinite_iff_expMask a).mpr (by assumption)
        have hb : f64IsFinite b = true := (f64IsFinite_iff_expMask b).mpr (by assumption)
        have ha0 : f64ValRat a = 0 := (fcmpLeaf_eq_zero_iff ha).mp (by assumption)
        exact ⟨ha, hb, by rw [ha0]; grind⟩
    · fcall hUp
      fsteps
      tactic =>
        intro hrf
        have ha : f64IsFinite a = true := (f64IsFinite_iff_expMask a).mpr (by assumption)
        have hb : f64IsFinite b = true := (f64IsFinite_iff_expMask b).mpr (by assumption)
        obtain ⟨hnan, hno⟩ := fadd_nearestOrOverflow ha hb
        have hseq : r = f64Add a b := floatResultRel_eq_pack_of_res_not_nan (by assumption) hnan
        exact ⟨ha, hb, hseq ▸ le_ivNextUp_of_nearestOrOverflow hno (hseq ▸ hrf)⟩
    · tactic => intro hf; exact absurd hf (by decide)
    · tactic => intro hf; exact absurd hf (by decide)

/-- `f64_sub_lo` satisfies `f64SubLoSpec`. -/
public theorem f64_sub_lo_wp (Γ : Env)
    (hDn : Γ.Has "f64_next_dn" f64NextDnSpec) :
    ∀ xs m Q X, f64SubLoSpec xs m Q X → Func.wp Γ f64_sub_lo_body xs m Q X := by
  rintro ⟨a, b, ⟨⟩⟩ mem Q X hQ
  unfold Func.wp f64_sub_lo_body
  sym =>
    fsteps
    · tactic =>
        intro _
        have ha : f64IsFinite a = true := (f64IsFinite_iff_expMask a).mpr (by assumption)
        have hb : f64IsFinite b = true := (f64IsFinite_iff_expMask b).mpr (by assumption)
        have hb0 : f64ValRat b = 0 := (fcmpLeaf_eq_zero_iff hb).mp (by assumption)
        exact ⟨ha, hb, by rw [hb0]; grind⟩
    · tactic =>
        intro _
        have ha : f64IsFinite a = true := (f64IsFinite_iff_expMask a).mpr (by assumption)
        have hb : f64IsFinite b = true := (f64IsFinite_iff_expMask b).mpr (by assumption)
        have ha0 : f64ValRat a = 0 := (fcmpLeaf_eq_zero_iff ha).mp (by assumption)
        exact ⟨ha, hb, by rw [f64ValRat_neg, ha0]; grind⟩
    · fcall hDn
      fsteps
      tactic =>
        intro hrf
        have ha : f64IsFinite a = true := (f64IsFinite_iff_expMask a).mpr (by assumption)
        have hb : f64IsFinite b = true := (f64IsFinite_iff_expMask b).mpr (by assumption)
        obtain ⟨hnan, hno⟩ := fsub_nearestOrOverflow ha hb
        have hseq : r = f64Sub a b := floatResultRel_eq_pack_of_res_not_nan (by assumption) hnan
        exact ⟨ha, hb, hseq ▸ ivNextDn_le_of_nearestOrOverflow hno (hseq ▸ hrf)⟩
    · tactic => intro hf; exact absurd hf (by decide)
    · tactic => intro hf; exact absurd hf (by decide)

/-- `f64_sub_hi` satisfies `f64SubHiSpec`. -/
public theorem f64_sub_hi_wp (Γ : Env)
    (hUp : Γ.Has "f64_next_up" f64NextUpSpec) :
    ∀ xs m Q X, f64SubHiSpec xs m Q X → Func.wp Γ f64_sub_hi_body xs m Q X := by
  rintro ⟨a, b, ⟨⟩⟩ mem Q X hQ
  unfold Func.wp f64_sub_hi_body
  sym =>
    fsteps
    · tactic =>
        intro _
        have ha : f64IsFinite a = true := (f64IsFinite_iff_expMask a).mpr (by assumption)
        have hb : f64IsFinite b = true := (f64IsFinite_iff_expMask b).mpr (by assumption)
        have hb0 : f64ValRat b = 0 := (fcmpLeaf_eq_zero_iff hb).mp (by assumption)
        exact ⟨ha, hb, by rw [hb0]; grind⟩
    · tactic =>
        intro _
        have ha : f64IsFinite a = true := (f64IsFinite_iff_expMask a).mpr (by assumption)
        have hb : f64IsFinite b = true := (f64IsFinite_iff_expMask b).mpr (by assumption)
        have ha0 : f64ValRat a = 0 := (fcmpLeaf_eq_zero_iff ha).mp (by assumption)
        exact ⟨ha, hb, by rw [f64ValRat_neg, ha0]; grind⟩
    · fcall hUp
      fsteps
      tactic =>
        intro hrf
        have ha : f64IsFinite a = true := (f64IsFinite_iff_expMask a).mpr (by assumption)
        have hb : f64IsFinite b = true := (f64IsFinite_iff_expMask b).mpr (by assumption)
        obtain ⟨hnan, hno⟩ := fsub_nearestOrOverflow ha hb
        have hseq : r = f64Sub a b := floatResultRel_eq_pack_of_res_not_nan (by assumption) hnan
        exact ⟨ha, hb, hseq ▸ le_ivNextUp_of_nearestOrOverflow hno (hseq ▸ hrf)⟩
    · tactic => intro hf; exact absurd hf (by decide)
    · tactic => intro hf; exact absurd hf (by decide)

/-- `f64_mul_lo` satisfies `f64MulLoSpec`. -/
public theorem f64_mul_lo_wp (Γ : Env)
    (hDn : Γ.Has "f64_next_dn" f64NextDnSpec) :
    ∀ xs m Q X, f64MulLoSpec xs m Q X → Func.wp Γ f64_mul_lo_body xs m Q X := by
  rintro ⟨a, b, ⟨⟩⟩ mem Q X hQ
  unfold Func.wp f64_mul_lo_body
  sym =>
    fsteps
    · tactic =>
        intro _
        have ha : f64IsFinite a = true := (f64IsFinite_iff_expMask a).mpr (by assumption)
        have hb : f64IsFinite b = true := (f64IsFinite_iff_expMask b).mpr (by assumption)
        have ha0 : f64ValRat a = 0 := (fcmpLeaf_eq_zero_iff ha).mp (by assumption)
        exact ⟨ha, hb, by rw [f64ValRat_zero', ha0]; grind⟩
    · tactic =>
        intro _
        have ha : f64IsFinite a = true := (f64IsFinite_iff_expMask a).mpr (by assumption)
        have hb : f64IsFinite b = true := (f64IsFinite_iff_expMask b).mpr (by assumption)
        have hb0 : f64ValRat b = 0 := (fcmpLeaf_eq_zero_iff hb).mp (by assumption)
        exact ⟨ha, hb, by rw [f64ValRat_zero', hb0]; grind⟩
    · fcall hDn
      fsteps
      tactic =>
        intro hrf
        have ha : f64IsFinite a = true := (f64IsFinite_iff_expMask a).mpr (by assumption)
        have hb : f64IsFinite b = true := (f64IsFinite_iff_expMask b).mpr (by assumption)
        obtain ⟨hnan, hno⟩ := fmul_nearestOrOverflow ha hb
        have hpeq : r = f64Mul a b := floatResultRel_eq_pack_of_res_not_nan (by assumption) hnan
        exact ⟨ha, hb, hpeq ▸ ivNextDn_le_of_nearestOrOverflow hno (hpeq ▸ hrf)⟩
    · tactic => intro hf; exact absurd hf (by decide)
    · tactic => intro hf; exact absurd hf (by decide)

/-- `f64_mul_hi` satisfies `f64MulHiSpec`. -/
public theorem f64_mul_hi_wp (Γ : Env)
    (hUp : Γ.Has "f64_next_up" f64NextUpSpec) :
    ∀ xs m Q X, f64MulHiSpec xs m Q X → Func.wp Γ f64_mul_hi_body xs m Q X := by
  rintro ⟨a, b, ⟨⟩⟩ mem Q X hQ
  unfold Func.wp f64_mul_hi_body
  sym =>
    fsteps
    · tactic =>
        intro _
        have ha : f64IsFinite a = true := (f64IsFinite_iff_expMask a).mpr (by assumption)
        have hb : f64IsFinite b = true := (f64IsFinite_iff_expMask b).mpr (by assumption)
        have ha0 : f64ValRat a = 0 := (fcmpLeaf_eq_zero_iff ha).mp (by assumption)
        exact ⟨ha, hb, by rw [f64ValRat_zero', ha0]; grind⟩
    · tactic =>
        intro _
        have ha : f64IsFinite a = true := (f64IsFinite_iff_expMask a).mpr (by assumption)
        have hb : f64IsFinite b = true := (f64IsFinite_iff_expMask b).mpr (by assumption)
        have hb0 : f64ValRat b = 0 := (fcmpLeaf_eq_zero_iff hb).mp (by assumption)
        exact ⟨ha, hb, by rw [f64ValRat_zero', hb0]; grind⟩
    · fcall hUp
      fsteps
      tactic =>
        intro hrf
        have ha : f64IsFinite a = true := (f64IsFinite_iff_expMask a).mpr (by assumption)
        have hb : f64IsFinite b = true := (f64IsFinite_iff_expMask b).mpr (by assumption)
        obtain ⟨hnan, hno⟩ := fmul_nearestOrOverflow ha hb
        have hpeq : r = f64Mul a b := floatResultRel_eq_pack_of_res_not_nan (by assumption) hnan
        exact ⟨ha, hb, hpeq ▸ le_ivNextUp_of_nearestOrOverflow hno (hpeq ▸ hrf)⟩
    · tactic => intro hf; exact absurd hf (by decide)
    · tactic => intro hf; exact absurd hf (by decide)

/-- `f64_div_lo` satisfies `f64DivLoSpec`. -/
public theorem f64_div_lo_wp (Γ : Env)
    (hDn : Γ.Has "f64_next_dn" f64NextDnSpec) :
    ∀ xs m Q X, f64DivLoSpec xs m Q X → Func.wp Γ f64_div_lo_body xs m Q X := by
  rintro ⟨a, b, ⟨⟩⟩ mem Q X hQ
  unfold Func.wp f64_div_lo_body
  sym =>
    fsteps
    · tactic => intro hf; exact absurd hf (by decide)
    · tactic =>
        intro _
        have ha : f64IsFinite a = true := (f64IsFinite_iff_expMask a).mpr (by assumption)
        have hb : f64IsFinite b = true := (f64IsFinite_iff_expMask b).mpr (by assumption)
        have hb0 : f64ValRat b ≠ 0 := fun h0 => by
          have := (fcmpLeaf_eq_zero_iff hb).mpr h0; simp_all
        have ha0 : f64ValRat a = 0 := (fcmpLeaf_eq_zero_iff ha).mp (by assumption)
        exact ⟨ha, hb, hb0, by rw [f64ValRat_zero', ha0]; grind⟩
    · fcall hDn
      fsteps
      tactic =>
        intro hrf
        have ha : f64IsFinite a = true := (f64IsFinite_iff_expMask a).mpr (by assumption)
        have hb : f64IsFinite b = true := (f64IsFinite_iff_expMask b).mpr (by assumption)
        have hb0 : f64ValRat b ≠ 0 := fun h0 => by
          have := (fcmpLeaf_eq_zero_iff hb).mpr h0; simp_all
        obtain ⟨hnan, hno⟩ := fdiv_nearestOrOverflow ha hb hb0
        have hqeq : r = f64Div a b := floatResultRel_eq_pack_of_res_not_nan (by assumption) hnan
        exact ⟨ha, hb, hb0, hqeq ▸ ivNextDn_le_of_nearestOrOverflow hno (hqeq ▸ hrf)⟩
    · tactic => intro hf; exact absurd hf (by decide)
    · tactic => intro hf; exact absurd hf (by decide)

/-- `f64_div_hi` satisfies `f64DivHiSpec`. -/
public theorem f64_div_hi_wp (Γ : Env)
    (hUp : Γ.Has "f64_next_up" f64NextUpSpec) :
    ∀ xs m Q X, f64DivHiSpec xs m Q X → Func.wp Γ f64_div_hi_body xs m Q X := by
  rintro ⟨a, b, ⟨⟩⟩ mem Q X hQ
  unfold Func.wp f64_div_hi_body
  sym =>
    fsteps
    · tactic => intro hf; exact absurd hf (by decide)
    · tactic =>
        intro _
        have ha : f64IsFinite a = true := (f64IsFinite_iff_expMask a).mpr (by assumption)
        have hb : f64IsFinite b = true := (f64IsFinite_iff_expMask b).mpr (by assumption)
        have hb0 : f64ValRat b ≠ 0 := fun h0 => by
          have := (fcmpLeaf_eq_zero_iff hb).mpr h0; simp_all
        have ha0 : f64ValRat a = 0 := (fcmpLeaf_eq_zero_iff ha).mp (by assumption)
        exact ⟨ha, hb, hb0, by rw [f64ValRat_zero', ha0]; grind⟩
    · fcall hUp
      fsteps
      tactic =>
        intro hrf
        have ha : f64IsFinite a = true := (f64IsFinite_iff_expMask a).mpr (by assumption)
        have hb : f64IsFinite b = true := (f64IsFinite_iff_expMask b).mpr (by assumption)
        have hb0 : f64ValRat b ≠ 0 := fun h0 => by
          have := (fcmpLeaf_eq_zero_iff hb).mpr h0; simp_all
        obtain ⟨hnan, hno⟩ := fdiv_nearestOrOverflow ha hb hb0
        have hqeq : r = f64Div a b := floatResultRel_eq_pack_of_res_not_nan (by assumption) hnan
        exact ⟨ha, hb, hb0, hqeq ▸ le_ivNextUp_of_nearestOrOverflow hno (hqeq ▸ hrf)⟩
    · tactic => intro hf; exact absurd hf (by decide)
    · tactic => intro hf; exact absurd hf (by decide)

/-- `f64_sqrt_lo` satisfies `f64SqrtLoSpec` via `sqrt_bracket_rat` (zero `Real`!). -/
public theorem f64_sqrt_lo_wp (Γ : Env)
    (hDn : Γ.Has "f64_next_dn" f64NextDnSpec) :
    ∀ xs m Q X, f64SqrtLoSpec xs m Q X → Func.wp Γ f64_sqrt_lo_body xs m Q X := by
  rintro ⟨x, ⟨⟩⟩ mem Q X hQ
  unfold Func.wp f64_sqrt_lo_body
  sym =>
    fsteps
    · tactic => intro hf; exact absurd hf (by decide)
    · tactic =>
        intro _
        have hx : f64IsFinite x = true := (f64IsFinite_iff_expMask x).mpr (by assumption)
        have hx0 : f64ValRat x = 0 := (fcmpLeaf_eq_zero_iff hx).mp (by assumption)
        exact ⟨hx, by rw [hx0]; decide, by rw [f64ValRat_zero']; decide,
          by rw [f64ValRat_zero', hx0]; unfold ratSq; grind⟩
    · fcall hDn
      fsteps
      · tactic =>
          intro _
          have hx : f64IsFinite x = true := (f64IsFinite_iff_expMask x).mpr (by assumption)
          have hxNN : 0 ≤ f64ValRat x := by
            by_cases hnn : 0 ≤ f64ValRat x
            · exact hnn
            · exfalso; have := (fcmpLeaf_lt_zero_iff hx).mpr (by grind); simp_all
          exact ⟨hx, hxNN, by rw [f64ValRat_zero']; decide,
            by rw [f64ValRat_zero']; unfold ratSq; grind⟩
      · tactic =>
          intro hloFin
          have hx : f64IsFinite x = true := (f64IsFinite_iff_expMask x).mpr (by assumption)
          have hxNN : 0 ≤ f64ValRat x := by
            by_cases hnn : 0 ≤ f64ValRat x
            · exact hnn
            · exfalso; have := (fcmpLeaf_lt_zero_iff hx).mpr (by grind); simp_all
          obtain ⟨hnan, hrFin⟩ := fsqrt_finite_of_nonneg hx hxNN
          have hreq : r = f64Sqrt x := floatResultRel_eq_pack_of_res_not_nan (by assumption) hnan
          have ⟨_, hdnSq, _⟩ := sqrt_bracket_rat hx hxNN hrFin
          have hrNotNan := isFloatNaN_of_f64IsFinite_true hrFin
          rw [hreq] at hloFin ⊢
          have hdnFin : f64IsFinite (f64NextDn (f64Sqrt x)) = true := by
            rwa [← f64IsFinite_ivNextDn (f64Sqrt x) hrNotNan]
          have hloNN : 0 ≤ f64ValRat (ivNextDn (f64Sqrt x)) := by
            by_cases hnn : 0 ≤ f64ValRat (ivNextDn (f64Sqrt x))
            · exact hnn
            · exfalso; have := (fcmpLeaf_lt_zero_iff hloFin).mpr (by grind); simp_all
          rw [ivNextDn_valRat_eq_f64NextDn (f64Sqrt x) hrNotNan] at hloNN ⊢
          exact ⟨hx, hxNN, hloNN, hdnSq hdnFin hloNN⟩
    · tactic => intro hf; exact absurd hf (by decide)

/-- `f64_sqrt_hi` satisfies `f64SqrtHiSpec` via `sqrt_bracket_rat` (zero `Real`!). -/
public theorem f64_sqrt_hi_wp (Γ : Env)
    (hUp : Γ.Has "f64_next_up" f64NextUpSpec) :
    ∀ xs m Q X, f64SqrtHiSpec xs m Q X → Func.wp Γ f64_sqrt_hi_body xs m Q X := by
  rintro ⟨x, ⟨⟩⟩ mem Q X hQ
  unfold Func.wp f64_sqrt_hi_body
  sym =>
    fsteps
    · tactic => intro hf; exact absurd hf (by decide)
    · tactic =>
        intro _
        have hx : f64IsFinite x = true := (f64IsFinite_iff_expMask x).mpr (by assumption)
        have hx0 : f64ValRat x = 0 := (fcmpLeaf_eq_zero_iff hx).mp (by assumption)
        exact ⟨hx, by rw [hx0]; decide, by rw [f64ValRat_zero']; decide,
          by rw [f64ValRat_zero', hx0]; unfold ratSq; grind⟩
    · fcall hUp
      fsteps
      tactic =>
        intro hhiFin
        have hx : f64IsFinite x = true := (f64IsFinite_iff_expMask x).mpr (by assumption)
        have hxNN : 0 ≤ f64ValRat x := by
          by_cases hnn : 0 ≤ f64ValRat x
          · exact hnn
          · exfalso; have := (fcmpLeaf_lt_zero_iff hx).mpr (by grind); simp_all
        obtain ⟨hnan, hrFin⟩ := fsqrt_finite_of_nonneg hx hxNN
        have hreq : r = f64Sqrt x := floatResultRel_eq_pack_of_res_not_nan (by assumption) hnan
        have ⟨hrNN, _, hupSq⟩ := sqrt_bracket_rat hx hxNN hrFin
        have hrNotNan := isFloatNaN_of_f64IsFinite_true hrFin
        rw [hreq] at hhiFin ⊢
        have hupFin : f64IsFinite (f64NextUp (f64Sqrt x)) = true := by
          rwa [← f64IsFinite_ivNextUp (f64Sqrt x) hrNotNan]
        have hlt := f64ValRat_lt_nextUp hrFin hupFin
        rw [ivNextUp_valRat_eq_f64NextUp (f64Sqrt x) hrNotNan]
        exact ⟨hx, hxNN, by grind, hupSq hupFin⟩
    · tactic => intro hf; exact absurd hf (by decide)


end LeanQbe.T.Examples.NumOpt.Proofs.Iv64
