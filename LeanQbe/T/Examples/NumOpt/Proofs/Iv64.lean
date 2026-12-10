/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude
import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic

/-!
# `NumOpt.Proofs.Iv64`: FrameCalc WP Proofs for Zero-MXCSR `iv64.h` (`<= std3`)

Verifies all `14` elaborated C0 functions of `iv64.h` inside `Src.Checker` directly against
`Spec.Float64ModelBridge`:
1. `f64_next_up_wp`, `f64_next_dn_wp`: exact bit-level equality with `ivNextUp` / `ivNextDn`.
2. `f64_{add,sub,mul,div}_{lo,hi}_wp`: sound outward rational bracketing (covering normals,
   subnormals, zero fast-paths, and overflow-to-infinity boundaries via `NearestOrOverflow`).
3. `f64_sqrt_{lo,hi}_wp`: zero-`Real` outward rational square-root bracketing via
   `sqrt_bracket_rat`.
4. `iv_dot_f64_wp`, `iv_norm2_sq_f64_wp`: 4-way unrolled + tree-combined + tail Rump /
   Jeannerod-Rump enclosure (`iv_dot_rump_enclosure`), supporting both disjoint and aliased
   (`a = b`) read-only input vectors.
5. Exports `iv64Specs : List SpecEntry` and `iv64Cert : SegCert [] iv64Fns iv64Specs`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.NumOpt.Proofs.Iv64

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext FC.Head LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Src.Checker
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
open LeanQbe.T.Examples.GrindCheckers.Common
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.C0Grind
open Float.Model

/-! ## 1. Pure 4-Way Unrolled Rump Dot-Product Helpers -/

private theorem lane_sum_depth_le (q rem : Nat) (hq : 1 ≤ q) :
    q + 1 + rem ≤ 4 * q + rem - 1 := by omega

private theorem foldl_range_four_lanes (f : Nat → Rat) :
    ∀ q : Nat,
      (List.range (4 * q)).foldl (fun acc i => acc + f i) 0 =
      ((List.range q).foldl (fun acc k => acc + f (4 * k)) 0 +
       (List.range q).foldl (fun acc k => acc + f (4 * k + 1)) 0) +
      ((List.range q).foldl (fun acc k => acc + f (4 * k + 2)) 0 +
       (List.range q).foldl (fun acc k => acc + f (4 * k + 3)) 0)
  | 0 => by simp; grind
  | q + 1 => by
    have h4 : 4 * (q + 1) = 4 * q + 4 := by omega
    rw [h4]
    have step : ∀ m : Nat,
        (List.range (m + 1)).foldl (fun acc i => acc + f i) 0 =
          (List.range m).foldl (fun acc i => acc + f i) 0 + f m := fun m => by
      rw [List.range_succ, List.foldl_append]; simp
    have hstep4 :
        (List.range (4 * q + 4)).foldl (fun acc i => acc + f i) 0 =
          (List.range (4 * q)).foldl (fun acc i => acc + f i) 0 +
          f (4 * q) + f (4 * q + 1) + f (4 * q + 2) + f (4 * q + 3) := by
      rw [show 4 * q + 4 = (4 * q + 3) + 1 by omega, step,
          show 4 * q + 3 = (4 * q + 2) + 1 by omega, step,
          show 4 * q + 2 = (4 * q + 1) + 1 by omega, step, step]
    rw [hstep4, foldl_range_four_lanes f q,
      List.range_succ, List.foldl_append, List.foldl_append, List.foldl_append, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    grind

private theorem iv_dot_combine_tree {s0 s1 s2 s3 s01 s23 s a0 a1 a2 a3 a01 a23 abs_s : BitVec 64}
    {q : Nat} (hq : 1 ≤ q) {E0 E1 E2 E3 A0 A1 A2 A3 : Rat}
    (hA0 : 0 ≤ A0) (hA1 : 0 ≤ A1) (hA2 : 0 ≤ A2) (hA3 : 0 ≤ A3)
    (hE0 : E0.abs ≤ A0) (hE1 : E1.abs ≤ A1) (hE2 : E2.abs ≤ A2) (hE3 : E3.abs ≤ A3)
    (hs01 : s01 = f64Add s0 s1) (hs23 : s23 = f64Add s2 s3) (hs : s = f64Add s01 s23)
    (ha01 : a01 = f64Add a0 a1) (ha23 : a23 = f64Add a2 a3) (habs : abs_s = f64Add a01 a23)
    (hsf : f64IsFinite s = true) (haf : f64IsFinite abs_s = true)
    (hL0 : (f64ValRat s0 - E0).abs ≤ (ratPow (1 + u64) (q - 1) - 1) * A0)
    (hL1 : (f64ValRat s1 - E1).abs ≤ (ratPow (1 + u64) (q - 1) - 1) * A1)
    (hL2 : (f64ValRat s2 - E2).abs ≤ (ratPow (1 + u64) (q - 1) - 1) * A2)
    (hL3 : (f64ValRat s3 - E3).abs ≤ (ratPow (1 + u64) (q - 1) - 1) * A3)
    (hB0 : ratPow (1 - u64) (q - 1) * A0 ≤ f64ValRat a0)
    (hB1 : ratPow (1 - u64) (q - 1) * A1 ≤ f64ValRat a1)
    (hB2 : ratPow (1 - u64) (q - 1) * A2 ≤ f64ValRat a2)
    (hB3 : ratPow (1 - u64) (q - 1) * A3 ≤ f64ValRat a3) :
    (f64ValRat s - ((E0 + E1) + (E2 + E3))).abs ≤
      (ratPow (1 + u64) (q + 1) - 1) * ((A0 + A1) + (A2 + A3)) ∧
    ratPow (1 - u64) (q + 1) * ((A0 + A1) + (A2 + A3)) ≤ f64ValRat abs_s := by
  have hu0 : 0 ≤ u64 := Rat.le_of_lt u64_pos
  have hu1 : u64 ≤ 1 := by
    unfold u64; rw [← pow2Z_zero]; exact pow2Z_le_of_le (by omega)
  rw [hs] at hsf; obtain ⟨hs01f, hs23f⟩ := f64IsFinite_operands_of_fadd hsf
  rw [hs01] at hs01f; obtain ⟨hs0f, hs1f⟩ := f64IsFinite_operands_of_fadd hs01f
  rw [hs23] at hs23f; obtain ⟨hs2f, hs3f⟩ := f64IsFinite_operands_of_fadd hs23f
  rw [habs] at haf; obtain ⟨ha01f, ha23f⟩ := f64IsFinite_operands_of_fadd haf
  rw [ha01] at ha01f; obtain ⟨ha0f, ha1f⟩ := f64IsFinite_operands_of_fadd ha01f
  rw [ha23] at ha23f; obtain ⟨ha2f, ha3f⟩ := f64IsFinite_operands_of_fadd ha23f
  have hc01 := pureRelAdd_combine hu0 hA0 hA1 hE0 hE1 hL0 hL1
    (hs01 ▸ fadd_exact_subnormal_relErr hs0f hs1f hs01f)
  have hc23 := pureRelAdd_combine hu0 hA2 hA3 hE2 hE3 hL2 hL3
    (hs23 ▸ fadd_exact_subnormal_relErr hs2f hs3f hs23f)
  rw [Nat.max_self, show q - 1 + 1 = q by omega] at hc01 hc23
  have hcAll := pureRelAdd_combine hu0 (by grind) (by grind)
    (Rat.le_trans (rat_abs_add_le E0 E1) (by grind))
    (Rat.le_trans (rat_abs_add_le E2 E3) (by grind)) hc01 hc23
    (hs ▸ fadd_exact_subnormal_relErr (hs01 ▸ hs01f) (hs23 ▸ hs23f) hsf)
  rw [Nat.max_self] at hcAll
  have hb01 := pureRelAbsAdd_combine hu0 hu1 hA0 hA1 hB0 hB1
    (ha01 ▸ fadd_exact_subnormal_relErr ha0f ha1f ha01f)
  have hb23 := pureRelAbsAdd_combine hu0 hu1 hA2 hA3 hB2 hB3
    (ha23 ▸ fadd_exact_subnormal_relErr ha2f ha3f ha23f)
  rw [Nat.max_self, show q - 1 + 1 = q by omega] at hb01 hb23
  have hbAll := pureRelAbsAdd_combine hu0 hu1 (by grind) (by grind) hb01 hb23
    (habs ▸ fadd_exact_subnormal_relErr (ha01 ▸ ha01f) (ha23 ▸ ha23f) haf)
  rw [Nat.max_self] at hbAll
  exact ⟨hcAll, hbAll⟩

/-! ## 3. FrameCalc WP Proofs for All 14 `iv64.h` Functions -/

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
      simp_all [BitVec.lt_def, beq_iff_eq, bne_iff_ne]
      try (have : ¬(9218868437227405312 < x.toNat &&& 9223372036854775807) := by omega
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
      simp_all [BitVec.lt_def, beq_iff_eq]
      try (have : ¬(9218868437227405312 < x.toNat &&& 9223372036854775807) := by omega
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

/-- Pure 4-way Rump invariant for the unrolled main loop of `iv_dot_f64`. -/
private def dotLoop4Inv (as bs : List (BitVec 64)) (n4 : Nat)
    (s0 s1 s2 s3 a0 a1 a2 a3 i : BitVec 64) : Prop :=
  i.toNat ≤ n4 ∧ i.toNat % 4 = 0 ∧
  let q := i.toNat / 4
  let prodR (idx : Nat) : Rat := f64ValRat (f64Mul (as.getD idx 0#64) (bs.getD idx 0#64))
  let exactR (idx : Nat) : Rat := f64ValRat (as.getD idx 0#64) * f64ValRat (bs.getD idx 0#64)
  (q = 0 → s0 = 0#64 ∧ s1 = 0#64 ∧ s2 = 0#64 ∧ s3 = 0#64 ∧
           a0 = 0#64 ∧ a1 = 0#64 ∧ a2 = 0#64 ∧ a3 = 0#64) ∧
  (1 ≤ q →
    (f64IsFinite s0 = true ∧ f64IsFinite s1 = true ∧ f64IsFinite s2 = true ∧
     f64IsFinite s3 = true ∧ f64IsFinite a0 = true ∧ f64IsFinite a1 = true ∧
     f64IsFinite a2 = true ∧ f64IsFinite a3 = true →
      (∀ idx < i.toNat,
        f64IsFinite (as.getD idx 0#64) = true ∧ f64IsFinite (bs.getD idx 0#64) = true ∧
        f64IsFinite (f64Mul (as.getD idx 0#64) (bs.getD idx 0#64)) = true ∧
        MixedRnErr u64 eta64 (exactR idx) (prodR idx)) ∧
      (let E0 := (List.range q).foldl (fun acc k => acc + prodR (4 * k)) 0
       let A0 := (List.range q).foldl (fun acc k => acc + (prodR (4 * k)).abs) 0
       let E1 := (List.range q).foldl (fun acc k => acc + prodR (4 * k + 1)) 0
       let A1 := (List.range q).foldl (fun acc k => acc + (prodR (4 * k + 1)).abs) 0
       let E2 := (List.range q).foldl (fun acc k => acc + prodR (4 * k + 2)) 0
       let A2 := (List.range q).foldl (fun acc k => acc + (prodR (4 * k + 2)).abs) 0
       let E3 := (List.range q).foldl (fun acc k => acc + prodR (4 * k + 3)) 0
       let A3 := (List.range q).foldl (fun acc k => acc + (prodR (4 * k + 3)).abs) 0
       (f64ValRat s0 - E0).abs ≤ (ratPow (1 + u64) (q - 1) - 1) * A0 ∧
       (f64ValRat s1 - E1).abs ≤ (ratPow (1 + u64) (q - 1) - 1) * A1 ∧
       (f64ValRat s2 - E2).abs ≤ (ratPow (1 + u64) (q - 1) - 1) * A2 ∧
       (f64ValRat s3 - E3).abs ≤ (ratPow (1 + u64) (q - 1) - 1) * A3 ∧
       ratPow (1 - u64) (q - 1) * A0 ≤ f64ValRat a0 ∧
       ratPow (1 - u64) (q - 1) * A1 ≤ f64ValRat a1 ∧
       ratPow (1 - u64) (q - 1) * A2 ≤ f64ValRat a2 ∧
       ratPow (1 - u64) (q - 1) * A3 ≤ f64ValRat a3)))

/-- Pure tail-loop Rump invariant for `iv_dot_f64`. -/
private def dotTailInv (as bs : List (BitVec 64)) (n : Nat)
    (s abs_s i : BitVec 64) : Prop :=
  i.toNat ≤ n ∧
  let prodR (idx : Nat) : Rat := f64ValRat (f64Mul (as.getD idx 0#64) (bs.getD idx 0#64))
  let exactR (idx : Nat) : Rat := f64ValRat (as.getD idx 0#64) * f64ValRat (bs.getD idx 0#64)
  (i.toNat = 0 → s = 0#64 ∧ abs_s = 0#64) ∧
  (1 ≤ i.toNat →
    f64IsFinite s = true ∧ f64IsFinite abs_s = true →
      (∀ idx < i.toNat,
        f64IsFinite (as.getD idx 0#64) = true ∧ f64IsFinite (bs.getD idx 0#64) = true ∧
        f64IsFinite (f64Mul (as.getD idx 0#64) (bs.getD idx 0#64)) = true ∧
        MixedRnErr u64 eta64 (exactR idx) (prodR idx)) ∧
      let Sp := (List.range i.toNat).foldl (fun acc k => acc + prodR k) 0
      let P := (List.range i.toNat).foldl (fun acc k => acc + (prodR k).abs) 0
      0 ≤ f64ValRat abs_s ∧
      (f64ValRat s - Sp).abs ≤ (ratPow (1 + u64) (i.toNat - 1) - 1) * P ∧
      ratPow (1 - u64) (i.toNat - 1) * P ≤ f64ValRat abs_s)

private theorem foldl_range_sum_abs_le (f : Nat → Rat) :
    ∀ q : Nat,
      0 ≤ (List.range q).foldl (fun acc k => acc + (f k).abs) 0 ∧
      ((List.range q).foldl (fun acc k => acc + f k) 0).abs ≤
        (List.range q).foldl (fun acc k => acc + (f k).abs) 0
  | 0 => by simp
  | q + 1 => by
    obtain ⟨hnn, habs⟩ := foldl_range_sum_abs_le f q
    rw [List.range_succ, List.foldl_append, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    have h1 := rat_abs_nonneg (f q)
    have h2 := rat_abs_add_le ((List.range q).foldl (fun acc k => acc + f k) 0) (f q)
    exact ⟨by grind, by grind⟩

private theorem iv_dot_step_lane (sOld pNew sNew aOld aNew aBit bBit : BitVec 64)
    (qCur : Nat) (Eold Aold : Rat)
    (hpRel : floatResultRel .d (UnpackedFloat.mul .binary64
      (unpackFloat .d aBit) (unpackFloat .d bBit)) pNew)
    (hsRel : floatResultRel .d (UnpackedFloat.add .binary64
      (unpackFloat .d sOld) (unpackFloat .d pNew)) sNew)
    (haRel : floatResultRel .d (UnpackedFloat.add .binary64
      (unpackFloat .d aOld) (unpackFloat .d (pNew &&& ivAbsMask))) aNew)
    (hsNewF : f64IsFinite sNew = true) (haNewF : f64IsFinite aNew = true)
    (h0 : qCur = 0 → sOld = 0#64 ∧ aOld = 0#64 ∧ Eold = 0 ∧ Aold = 0)
    (h1 : 1 ≤ qCur → 0 ≤ Aold ∧ Eold.abs ≤ Aold ∧
      (f64ValRat sOld - Eold).abs ≤ (ratPow (1 + u64) (qCur - 1) - 1) * Aold ∧
      ratPow (1 - u64) (qCur - 1) * Aold ≤ f64ValRat aOld) :
    f64IsFinite sOld = true ∧ f64IsFinite aOld = true ∧
    f64IsFinite aBit = true ∧ f64IsFinite bBit = true ∧
    f64IsFinite (f64Mul aBit bBit) = true ∧
    MixedRnErr u64 eta64 (f64ValRat aBit * f64ValRat bBit) (f64ValRat (f64Mul aBit bBit)) ∧
    (f64ValRat sNew - (Eold + f64ValRat (f64Mul aBit bBit))).abs ≤
      (ratPow (1 + u64) qCur - 1) * (Aold + (f64ValRat (f64Mul aBit bBit)).abs) ∧
    ratPow (1 - u64) qCur * (Aold + (f64ValRat (f64Mul aBit bBit)).abs) ≤ f64ValRat aNew := by
  have hsEq : sNew = f64Add sOld pNew := (floatResultRel_eq_pack_of_finite hsRel hsNewF).2
  have haEq : aNew = f64Add aOld (pNew &&& ivAbsMask) :=
    (floatResultRel_eq_pack_of_finite haRel haNewF).2
  obtain ⟨hsOldF, hpF⟩ := f64IsFinite_operands_of_fadd (hsEq ▸ hsNewF)
  obtain ⟨haOldF, hpAbsF⟩ := f64IsFinite_operands_of_fadd (haEq ▸ haNewF)
  have hpEq : pNew = f64Mul aBit bBit := (floatResultRel_eq_pack_of_finite hpRel hpF).2
  obtain ⟨haBF, hbBF⟩ := f64IsFinite_operands_of_fmul (hpEq ▸ hpF)
  have hmix := fmul_mixedRnErr haBF hbBF (hpEq ▸ hpF)
  have haddS := fadd_exact_subnormal_relErr hsOldF hpF (hsEq ▸ hsNewF)
  have haddA := fadd_exact_subnormal_relErr haOldF hpAbsF (haEq ▸ haNewF)
  rw [← hsEq] at haddS; rw [← haEq] at haddA
  rw [ivAbsMask, f64ValRat_fabs] at haddA
  refine ⟨hsOldF, haOldF, haBF, hbBF, hpEq ▸ hpF, hmix, ?_, ?_⟩
  · rcases Nat.eq_zero_or_pos qCur with rfl | hqp
    · obtain ⟨rfl, rfl, rfl, rfl⟩ := h0 rfl
      have hz := (fadd_zero_left_valRat hpF).2
      rw [hsEq, hz, hpEq, ratPow_zero]
      rw [show f64ValRat (f64Mul aBit bBit) - (0 + f64ValRat (f64Mul aBit bBit)) = 0 by grind,
        rat_abs_eq]
      simp; grind
    · obtain ⟨hAnn, hEabs, hSprev, _⟩ := h1 hqp
      have hc := pureRelAdd_combine (dL := qCur - 1) (dR := 0) (Rat.le_of_lt u64_pos)
        hAnn (rat_abs_nonneg _) hEabs Rat.le_refl hSprev
        (by rw [ratPow_zero, show f64ValRat pNew - f64ValRat pNew = 0 by grind,
            rat_abs_eq]; simp; grind) haddS
      rw [Nat.max_eq_left (Nat.zero_le _), show qCur - 1 + 1 = qCur by omega, hpEq] at hc
      exact hc
  · rcases Nat.eq_zero_or_pos qCur with rfl | hqp
    · obtain ⟨rfl, rfl, rfl, rfl⟩ := h0 rfl
      have hz := (fadd_zero_left_valRat hpAbsF).2
      rw [haEq, hz, ivAbsMask, f64ValRat_fabs, hpEq, ratPow_zero]; grind
    · obtain ⟨hAnn, _, _, hAprev⟩ := h1 hqp
      have hu1 : u64 ≤ 1 := by
        unfold u64; rw [← pow2Z_zero]; exact pow2Z_le_of_le (by omega)
      have hc := pureRelAbsAdd_combine (dL := qCur - 1) (dR := 0) (A_R := (f64ValRat pNew).abs)
        (Rat.le_of_lt u64_pos) hu1 hAnn (rat_abs_nonneg _) hAprev
        (by rw [ratPow_zero]; grind) haddA
      rw [Nat.max_eq_left (Nat.zero_le _), show qCur - 1 + 1 = qCur by omega, hpEq] at hc
      exact hc

private theorem iv_dot_rump_finish {n : Nat} {as bs : List (BitVec 64)}
    {s abs_s nu_hi two_nu_hi denom_lo coeff_hi c_abs_hi n_eta_hi err_hi lo hi : BitVec 64}
    (hasL : as.length = n) (hbsL : bs.length = n)
    (hnPos : 1 ≤ n) (hnMax : n < 2 ^ 51)
    (hloF : f64IsFinite lo = true) (hhiF : f64IsFinite hi = true)
    (hdenF : f64IsFinite denom_lo = true) (hdenPos : 0 < f64ValRat denom_lo)
    (habsNN : 0 ≤ f64ValRat abs_s)
    (hprods : ∀ idx < n,
      f64IsFinite (as.getD idx 0#64) = true ∧ f64IsFinite (bs.getD idx 0#64) = true ∧
      f64IsFinite (f64Mul (as.getD idx 0#64) (bs.getD idx 0#64)) = true ∧
      MixedRnErr u64 eta64 (f64ValRat (as.getD idx 0#64) * f64ValRat (bs.getD idx 0#64))
        (f64ValRat (f64Mul (as.getD idx 0#64) (bs.getD idx 0#64))))
    (hsumBd : (f64ValRat s - (List.range n).foldl (fun acc k =>
        acc + f64ValRat (f64Mul (as.getD k 0#64) (bs.getD k 0#64))) 0).abs ≤
      (ratPow (1 + u64) (n - 1) - 1) * (List.range n).foldl (fun acc k =>
        acc + (f64ValRat (f64Mul (as.getD k 0#64) (bs.getD k 0#64))).abs) 0)
    (habsPow : ratPow (1 - u64) (n - 1) * (List.range n).foldl (fun acc k =>
        acc + (f64ValRat (f64Mul (as.getD k 0#64) (bs.getD k 0#64))).abs) 0 ≤ f64ValRat abs_s)
    (hnu : f64IsFinite nu_hi = true → f64IsFinite (f64OfInt (n : Int)) = true ∧
      f64IsFinite ivUBits = true ∧
      f64ValRat (f64OfInt (n : Int)) * f64ValRat ivUBits ≤ f64ValRat nu_hi)
    (h2nu : f64IsFinite two_nu_hi = true → f64IsFinite 0x4000000000000000#64 = true ∧
      f64IsFinite nu_hi = true ∧
      f64ValRat 0x4000000000000000#64 * f64ValRat nu_hi ≤ f64ValRat two_nu_hi)
    (hden : f64IsFinite denom_lo = true → f64IsFinite 0x3FF0000000000000#64 = true ∧
      f64IsFinite two_nu_hi = true ∧
      f64ValRat denom_lo ≤ f64ValRat 0x3FF0000000000000#64 - f64ValRat two_nu_hi)
    (hcoeff : f64IsFinite coeff_hi = true → f64IsFinite nu_hi = true ∧
      f64IsFinite denom_lo = true ∧ f64ValRat denom_lo ≠ 0 ∧
      f64ValRat nu_hi / f64ValRat denom_lo ≤ f64ValRat coeff_hi)
    (hcabs : f64IsFinite c_abs_hi = true → f64IsFinite coeff_hi = true ∧
      f64IsFinite abs_s = true ∧ f64ValRat coeff_hi * f64ValRat abs_s ≤ f64ValRat c_abs_hi)
    (hneta : f64IsFinite n_eta_hi = true → f64IsFinite (f64OfInt (n : Int)) = true ∧
      f64IsFinite ivEtaBits = true ∧
      f64ValRat (f64OfInt (n : Int)) * f64ValRat ivEtaBits ≤ f64ValRat n_eta_hi)
    (herr : f64IsFinite err_hi = true → f64IsFinite c_abs_hi = true ∧
      f64IsFinite n_eta_hi = true ∧ f64ValRat c_abs_hi + f64ValRat n_eta_hi ≤ f64ValRat err_hi)
    (hlo : f64IsFinite lo = true → f64IsFinite s = true ∧ f64IsFinite err_hi = true ∧
      f64ValRat lo ≤ f64ValRat s - f64ValRat err_hi)
    (hhi : f64IsFinite hi = true → f64IsFinite s = true ∧ f64IsFinite err_hi = true ∧
      f64ValRat s + f64ValRat err_hi ≤ f64ValRat hi) :
    let aVec : RVec n := fun i => f64ValRat (as.getD i.val 0#64)
    let bVec : RVec n := fun i => f64ValRat (bs.getD i.val 0#64)
    f64ValRat lo ≤ dot aVec bVec ∧ dot aVec bVec ≤ f64ValRat hi := by
  have hnf := uitofp64_exact_lt_2_53 n (by omega)
  have hu1 : u64 ≤ 1 := by
    unfold u64; rw [← pow2Z_zero]; exact pow2Z_le_of_le (by omega)
  have huLt1 : u64 < 1 := by
    have h1 := pow2Z_le_of_le (show (-53 : Int) ≤ -1 by omega)
    rw [pow2Z_neg_one] at h1; unfold u64; grind
  have hPnn : 0 ≤ (List.range n).foldl (fun acc k =>
      acc + (f64ValRat (f64Mul (as.getD k 0#64) (bs.getD k 0#64))).abs) 0 := by
    have aux : ∀ m : Nat, 0 ≤ (List.range m).foldl (fun acc k =>
        acc + (f64ValRat (f64Mul (as.getD k 0#64) (bs.getD k 0#64))).abs) 0 := fun m => by
      induction m with
      | zero => simp
      | succ k ih =>
        rw [List.range_succ, List.foldl_append]; simp
        have := rat_abs_nonneg (f64ValRat (f64Mul (as.getD k 0#64) (bs.getD k 0#64)))
        grind
    exact aux n
  have hBern := one_sub_mul_le_pow (Rat.le_of_lt u64_pos) hu1 (n - 1)
  have habsLin : (1 - ((n - 1 : Nat) : Rat) * u64) *
      (List.range n).foldl (fun acc k =>
        acc + (f64ValRat (f64Mul (as.getD k 0#64) (bs.getD k 0#64))).abs) 0 ≤
      f64ValRat abs_s :=
    Rat.le_trans (Rat.mul_le_mul_of_nonneg_right hBern hPnn) habsPow
  have hProdInv := sum_mixedRnErr_inv_bound (Rat.le_of_lt u64_pos) huLt1
    (fun k => f64ValRat (as.getD k 0#64) * f64ValRat (bs.getD k 0#64))
    (fun k => f64ValRat (f64Mul (as.getD k 0#64) (bs.getD k 0#64)))
    (fun k => if hk : k < n then (hprods k hk).2.2.2
      else by
        have haBit : as.getD k 0#64 = 0#64 := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none]
        have hbBit : bs.getD k 0#64 = 0#64 := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none]
        rw [haBit, hbBit, show f64Mul 0#64 0#64 = 0#64 by decide, f64ValRat_zero]
        unfold MixedRnErr
        have he := Rat.le_of_lt eta64_pos
        rw [show (0 : Rat) * 0 = 0 by grind, show (0 : Rat) - 0 = 0 by grind, rat_abs_eq]
        simp; grind) n
  have hloB := hlo hloF; have hhiB := hhi hhiF
  have herrB := herr hloB.2.1
  have hcabsB := hcabs herrB.1; have hnetaB := hneta herrB.2.1
  have hcoeffB := hcoeff hcabsB.1
  have hdenB := hden hdenF
  have h2nuB := h2nu hdenB.2.1
  have hnuB := hnu h2nuB.2.1
  have hdotEq : dot (fun i : Fin n => f64ValRat (as.getD i.val 0#64))
      (fun i : Fin n => f64ValRat (bs.getD i.val 0#64)) =
      (List.range n).foldl (fun acc k =>
        acc + f64ValRat (as.getD k 0#64) * f64ValRat (bs.getD k 0#64)) 0 :=
    finSum_eq_foldl_range _ _ (fun _ => rfl)
  have hEnc := iv_dot_rump_enclosure hnPos hnMax hPnn habsNN hsumBd habsLin hProdInv
    (by rw [hnf.2, ivUBits, f64ValRat_u64] at hnuB; exact hnuB.2.2)
    (by rw [f64ValRat_two] at h2nuB; exact h2nuB.2.2)
    (by rw [f64ValRat_one] at hdenB; exact hdenB.2.2)
    hdenPos hcoeffB.2.2.2
    (by rw [hnf.2, ivEtaBits, f64ValRat_ivEta] at hnetaB; grind)
    hloB.2.2 hhiB.2.2
  dsimp only; rwa [hdotEq]

set_option maxHeartbeats 600000 in
/-- `iv_dot_f64` satisfies `ivDotF64Spec` via `iv_dot_rump_enclosure`. -/
public theorem iv_dot_f64_wp (Γ : Env)
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiSpec)
    (hDivHi : Γ.Has "f64_div_hi" f64DivHiSpec) :
    ∀ xs m Q X, ivDotF64Spec xs m Q X → Func.wp Γ iv_dot_f64_body xs m Q X := by
  rintro ⟨aPtr, bPtr, n, loPtr, hiPtr, ⟨⟩⟩ mem Q X
    ⟨as, bs, lo0, hi0, R, hm, hAB, hasL, hbsL, hn58, hQ⟩
  unfold Func.wp iv_dot_f64_body
  have hfail : ∀ m', (cell64 loPtr ivNInfBits ⋆ cell64 hiPtr ivPInfBits ⋆ R) m' →
      Q (false, ()) m' := fun m' hm' => hQ false ivNInfBits ivPInfBits m' hm' (fun h => nomatch h)
  sym =>
    fsteps_nogrp
    · tactic =>
        have hn0 : n.toNat = 0 := by rw [show n = 0#64 from by assumption]; rfl
        exact hQ true 0#64 0#64 _ (by framecalc) fun _ => by
          refine ⟨f64IsFinite_zero, f64IsFinite_zero, fun i => absurd i.isLt (by omega), ?_⟩
          have hd0 : dot (fun i : Fin n.toNat => f64ValRat (as.getD i.val 0#64))
              (fun i : Fin n.toNat => f64ValRat (bs.getD i.val 0#64)) = 0 := by
            unfold dot
            rw [finSum_eq_foldl_range _ (fun _ => 0) (fun i => absurd i.isLt (by omega)), hn0]
            rfl
          dsimp only; rw [hd0, f64ValRat_zero]; exact ⟨Rat.le_refl, Rat.le_refl⟩
    · tactic => dsimp only [ivNInfBits, ivPInfBits] at hfail; exact hfail _ (by framecalc)
    ftactic =>
      have hnPos : 1 ≤ n.toNat := by
        have hne : n ≠ 0#64 := by assumption
        have : n.toNat ≠ 0 := fun h => hne (BitVec.eq_of_toNat_eq h)
        omega
      have hnMax : n.toNat < 2 ^ 51 := by
        have h1 : (2251799813685248 : BitVec 64).toNat = 2 ^ 51 := by decide
        omega
      let n4 := (n &&& ~~~(3 : BitVec 64)).toNat
      have hn4_eq : n4 = n.toNat - n.toNat % 4 := bv64_and_not3_toNat n
      have hAB_m : (∃ Ra, (array64 aPtr as ⋆ Ra) mem) ∧ (∃ Rb, (array64 bPtr bs ⋆ Rb) mem) := by
        rw [sep_iff] at hm
        rcases hm with ⟨m1, m2, rfl, hdisj, h1, h2⟩
        obtain ⟨⟨Ra, hRa⟩, ⟨Rb, hRb⟩⟩ := hAB m2 h2
        exact ⟨⟨(cell64 loPtr lo0 ⋆ cell64 hiPtr hi0) ⋆ Ra,
          sep_cast (sep_iff.mpr ⟨m1, m2, rfl, hdisj, h1, hRa⟩) (by ac_rfl)⟩,
          ⟨(cell64 loPtr lo0 ⋆ cell64 hiPtr hi0) ⋆ Rb,
          sep_cast (sep_iff.mpr ⟨m1, m2, rfl, hdisj, h1, hRb⟩) (by ac_rfl)⟩⟩
      obtain ⟨⟨Ra, hRa⟩, ⟨Rb, hRb⟩⟩ := hAB_m
      -- Loop 1: 4-way unrolled accumulation `while (i < n4)`
      refine wp_loop_inv_same
        (ts := [f64, f64, f64, f64, f64, f64, f64, f64, i64])
        (fun (s0, s1, s2, s3, a0, a1, a2, a3, i, ()) =>
          dotLoop4Inv as bs n4 s0 s1 s2 s3 a0 a1 a2 a3 i)
        (fun (_, _, _, _, _, _, _, _, i, ()) => n4 - i.toNat)
        (fun J hJ => ?_) (fun J (s0, s1, s2, s3, a0, a1, a2, a3, i, ()) hinv ih => ?_)
      · sym =>
          fsteps
          tactic =>
            refine ⟨Nat.zero_le _, rfl, fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
              fun h => by simp at h⟩
      · rcases hinv with ⟨hiLe, hiMod4, hq0, hq1⟩
        sym =>
          fsteps_nogrp
          · -- Goal 0: measure decrease `n4 - (i + 4) < n4 - i`
            tactic =>
              have hiLt : i.toNat < n4 := by assumption
              have hi4 : (i + (4 : BitVec 64)).toNat = i.toNat + 4 :=
                bv64_add_toNat i 4 (by change i.toNat + 4 < 2 ^ 64; omega)
              rw [hi4]; omega
          · -- Goal 1: 4-lane invariant preservation
            tactic =>
              rename_i p0 hp0 p1 hp1 p2 hp2 p3 hp3 s0' hs0' s1' hs1' s2' hs2' s3' hs3'
                a0' ha0' a1' ha1' a2' ha2' ha3'
              have hiLt : i.toNat < n4 := by assumption
              have hi4 : (i + (4 : BitVec 64)).toNat = i.toNat + 4 :=
                bv64_add_toNat i 4 (by change i.toNat + 4 < 2 ^ 64; omega)
              have hi3 : i.toNat + 3 < n.toNat := by dsimp only [n4] at hn4_eq; omega
              refine ⟨by rw [hi4]; omega, by rw [hi4]; omega,
                fun h => by rw [hi4] at h; omega, fun _ hfinAll => ?_⟩
              have hqStep : (i + (4 : BitVec 64)).toNat / 4 = i.toNat / 4 + 1 := by rw [hi4]; omega
              obtain ⟨hs0f', hs1f', hs2f', hs3f', ha0f', ha1f', ha2f', ha3f'⟩ := hfinAll
              have hga0 : as[i.toNat]'(by omega) = as.getD i.toNat 0#64 :=
                getElem_eq_getD as 0#64 (by omega) rfl
              have hgb0 : bs[i.toNat]'(by omega) = bs.getD i.toNat 0#64 :=
                getElem_eq_getD bs 0#64 (by omega) rfl
              have hga1 : as[i.toNat + 1]'(by omega) = as.getD (i.toNat + 1) 0#64 :=
                getElem_eq_getD as 0#64 (by omega) rfl
              have hgb1 : bs[i.toNat + 1]'(by omega) = bs.getD (i.toNat + 1) 0#64 :=
                getElem_eq_getD bs 0#64 (by omega) rfl
              have hga2 : as[i.toNat + 2]'(by omega) = as.getD (i.toNat + 2) 0#64 :=
                getElem_eq_getD as 0#64 (by omega) rfl
              have hgb2 : bs[i.toNat + 2]'(by omega) = bs.getD (i.toNat + 2) 0#64 :=
                getElem_eq_getD bs 0#64 (by omega) rfl
              have hga3 : as[i.toNat + 3]'(by omega) = as.getD (i.toNat + 3) 0#64 :=
                getElem_eq_getD as 0#64 (by omega) rfl
              have hgb3 : bs[i.toNat + 3]'(by omega) = bs.getD (i.toNat + 3) 0#64 :=
                getElem_eq_getD bs 0#64 (by omega) rfl
              rw [hga0, hgb0] at hp0; rw [hga1, hgb1] at hp1
              rw [hga2, hgb2] at hp2; rw [hga3, hgb3] at hp3
              have hs0OldF := (f64IsFinite_operands_of_fadd
                ((floatResultRel_eq_pack_of_finite hs0' hs0f').2 ▸ hs0f')).1
              have hs1OldF := (f64IsFinite_operands_of_fadd
                ((floatResultRel_eq_pack_of_finite hs1' hs1f').2 ▸ hs1f')).1
              have hs2OldF := (f64IsFinite_operands_of_fadd
                ((floatResultRel_eq_pack_of_finite hs2' hs2f').2 ▸ hs2f')).1
              have hs3OldF := (f64IsFinite_operands_of_fadd
                ((floatResultRel_eq_pack_of_finite hs3' hs3f').2 ▸ hs3f')).1
              have ha0OldF := (f64IsFinite_operands_of_fadd
                ((floatResultRel_eq_pack_of_finite ha0' ha0f').2 ▸ ha0f')).1
              have ha1OldF := (f64IsFinite_operands_of_fadd
                ((floatResultRel_eq_pack_of_finite ha1' ha1f').2 ▸ ha1f')).1
              have ha2OldF := (f64IsFinite_operands_of_fadd
                ((floatResultRel_eq_pack_of_finite ha2' ha2f').2 ▸ ha2f')).1
              have ha3OldF := (f64IsFinite_operands_of_fadd
                ((floatResultRel_eq_pack_of_finite ha3' ha3f').2 ▸ ha3f')).1
              let q := i.toNat / 4
              have h4q : 4 * q = i.toNat := by omega
              let prodR (idx : Nat) : Rat :=
                f64ValRat (f64Mul (as.getD idx 0#64) (bs.getD idx 0#64))
              have hL0 := iv_dot_step_lane s0 p0 s0' a0 a0'
                (as.getD i.toNat 0#64) (bs.getD i.toNat 0#64) q
                ((List.range q).foldl (fun acc k => acc + prodR (4 * k)) 0)
                ((List.range q).foldl (fun acc k => acc + (prodR (4 * k)).abs) 0)
                hp0 hs0' ha0' hs0f' ha0f'
                (fun h0 => by
                  obtain ⟨rfl, _, _, _, rfl, _, _, _⟩ := hq0 h0
                  rw [h0]; exact ⟨rfl, rfl, rfl, rfl⟩)
                (fun h1 => by
                  have hprev := (hq1 h1 ⟨hs0OldF, hs1OldF, hs2OldF, hs3OldF,
                    ha0OldF, ha1OldF, ha2OldF, ha3OldF⟩).2
                  have hba := foldl_range_sum_abs_le (fun k => prodR (4 * k)) q
                  exact ⟨hba.1, hba.2, hprev.1, hprev.2.2.2.2.1⟩)
              have hL1 := iv_dot_step_lane s1 p1 s1' a1 a1'
                (as.getD (i.toNat + 1) 0#64) (bs.getD (i.toNat + 1) 0#64) q
                ((List.range q).foldl (fun acc k => acc + prodR (4 * k + 1)) 0)
                ((List.range q).foldl (fun acc k => acc + (prodR (4 * k + 1)).abs) 0)
                hp1 hs1' ha1' hs1f' ha1f'
                (fun h0 => by
                  obtain ⟨_, rfl, _, _, _, rfl, _, _⟩ := hq0 h0
                  rw [h0]; exact ⟨rfl, rfl, rfl, rfl⟩)
                (fun h1 => by
                  have hprev := (hq1 h1 ⟨hs0OldF, hs1OldF, hs2OldF, hs3OldF,
                    ha0OldF, ha1OldF, ha2OldF, ha3OldF⟩).2
                  have hba := foldl_range_sum_abs_le (fun k => prodR (4 * k + 1)) q
                  exact ⟨hba.1, hba.2, hprev.2.1, hprev.2.2.2.2.2.1⟩)
              have hL2 := iv_dot_step_lane s2 p2 s2' a2 a2'
                (as.getD (i.toNat + 2) 0#64) (bs.getD (i.toNat + 2) 0#64) q
                ((List.range q).foldl (fun acc k => acc + prodR (4 * k + 2)) 0)
                ((List.range q).foldl (fun acc k => acc + (prodR (4 * k + 2)).abs) 0)
                hp2 hs2' ha2' hs2f' ha2f'
                (fun h0 => by
                  obtain ⟨_, _, rfl, _, _, _, rfl, _⟩ := hq0 h0
                  rw [h0]; exact ⟨rfl, rfl, rfl, rfl⟩)
                (fun h1 => by
                  have hprev := (hq1 h1 ⟨hs0OldF, hs1OldF, hs2OldF, hs3OldF,
                    ha0OldF, ha1OldF, ha2OldF, ha3OldF⟩).2
                  have hba := foldl_range_sum_abs_le (fun k => prodR (4 * k + 2)) q
                  exact ⟨hba.1, hba.2, hprev.2.2.1, hprev.2.2.2.2.2.2.1⟩)
              have hL3 := iv_dot_step_lane s3 p3 s3' a3 r
                (as.getD (i.toNat + 3) 0#64) (bs.getD (i.toNat + 3) 0#64) q
                ((List.range q).foldl (fun acc k => acc + prodR (4 * k + 3)) 0)
                ((List.range q).foldl (fun acc k => acc + (prodR (4 * k + 3)).abs) 0)
                hp3 hs3' ha3' hs3f' ha3f'
                (fun h0 => by
                  obtain ⟨_, _, _, rfl, _, _, _, rfl⟩ := hq0 h0
                  rw [h0]; exact ⟨rfl, rfl, rfl, rfl⟩)
                (fun h1 => by
                  have hprev := (hq1 h1 ⟨hs0OldF, hs1OldF, hs2OldF, hs3OldF,
                    ha0OldF, ha1OldF, ha2OldF, ha3OldF⟩).2
                  have hba := foldl_range_sum_abs_le (fun k => prodR (4 * k + 3)) q
                  exact ⟨hba.1, hba.2, hprev.2.2.2.1, hprev.2.2.2.2.2.2.2⟩)
              constructor
              · intro idx hidx
                rw [hi4] at hidx
                by_cases hlt : idx < i.toNat
                · exact (hq1 (by omega) ⟨hs0OldF, hs1OldF, hs2OldF, hs3OldF,
                    ha0OldF, ha1OldF, ha2OldF, ha3OldF⟩).1 idx hlt
                · have hcases : idx = i.toNat ∨ idx = i.toNat + 1 ∨
                      idx = i.toNat + 2 ∨ idx = i.toNat + 3 := by omega
                  rcases hcases with rfl | rfl | rfl | rfl
                  · exact ⟨hL0.2.2.1, hL0.2.2.2.1, hL0.2.2.2.2.1, hL0.2.2.2.2.2.1⟩
                  · exact ⟨hL1.2.2.1, hL1.2.2.2.1, hL1.2.2.2.2.1, hL1.2.2.2.2.2.1⟩
                  · exact ⟨hL2.2.2.1, hL2.2.2.2.1, hL2.2.2.2.2.1, hL2.2.2.2.2.2.1⟩
                  · exact ⟨hL3.2.2.1, hL3.2.2.2.1, hL3.2.2.2.2.1, hL3.2.2.2.2.2.1⟩
              · dsimp only
                have h4q' : 4 * (i.toNat / 4) = i.toNat := by omega
                rw [hqStep, show q + 1 - 1 = q by omega]
                simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
                  h4q']
                dsimp only [q, prodR] at hL0 hL1 hL2 hL3
                exact ⟨hL0.2.2.2.2.2.2.1, hL1.2.2.2.2.2.2.1, hL2.2.2.2.2.2.2.1, hL3.2.2.2.2.2.2.1,
                  hL0.2.2.2.2.2.2.2, hL1.2.2.2.2.2.2.2, hL2.2.2.2.2.2.2.2, hL3.2.2.2.2.2.2.2⟩
          · -- Goal 2: Exit Loop 1 (`i = n4`): combine `(s0 + s1) + (s2 + s3)` and enter tail loop
            ftactic =>
              have hiEq : i.toNat = n4 := by dsimp only [n4] at *; omega
              -- Loop 2: tail `while (i < n)`
              refine wp_loop_inv_same (ts := [i64, f64, f64])
                (fun (j, s, abs_s, ()) => dotTailInv as bs n.toNat s abs_s j)
                (fun (j, _, _, ()) => n.toNat - j.toNat)
                (fun Jt hJt => ?_) (fun Jt (j, s, abs_s, ()) hinvT ihT => ?_)
              · sym =>
                  fsteps
                  tactic =>
                    rename_i s01 hs01 s23 hs23 s hs a01 ha01 a23 ha23 ha
                    refine ⟨by dsimp only [n4] at hn4_eq; omega, fun h0 => ?_, fun h1 hf => ?_⟩
                    · have hq0' : i.toNat / 4 = 0 := by omega
                      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hq0 hq0'
                      have hadd0 : (UnpackedFloat.add .binary64 (unpackFloat .d 0#64)
                          (unpackFloat .d 0#64)).isNaN = false := rfl
                      have hz : f64Add 0#64 0#64 = 0#64 := by decide
                      have hs01z : s01 = 0#64 :=
                        (floatResultRel_eq_pack_of_res_not_nan hs01 hadd0).trans hz
                      have hs23z : s23 = 0#64 :=
                        (floatResultRel_eq_pack_of_res_not_nan hs23 hadd0).trans hz
                      rw [hs01z, hs23z] at hs
                      have hsz : s = 0#64 :=
                        (floatResultRel_eq_pack_of_res_not_nan hs hadd0).trans hz
                      have ha01z : a01 = 0#64 :=
                        (floatResultRel_eq_pack_of_res_not_nan ha01 hadd0).trans hz
                      have ha23z : a23 = 0#64 :=
                        (floatResultRel_eq_pack_of_res_not_nan ha23 hadd0).trans hz
                      rw [ha01z, ha23z] at ha
                      have haz : r = 0#64 :=
                        (floatResultRel_eq_pack_of_res_not_nan ha hadd0).trans hz
                      exact ⟨hsz, haz⟩
                    · have hqp : 1 ≤ i.toNat / 4 := by omega
                      obtain ⟨hsf, haf⟩ := hf
                      have hsEq : s = f64Add s01 s23 := (floatResultRel_eq_pack_of_finite hs hsf).2
                      have haEq : r = f64Add a01 a23 := (floatResultRel_eq_pack_of_finite ha haf).2
                      obtain ⟨hs01f, hs23f⟩ := f64IsFinite_operands_of_fadd (hsEq ▸ hsf)
                      obtain ⟨ha01f, ha23f⟩ := f64IsFinite_operands_of_fadd (haEq ▸ haf)
                      have hs01Eq : s01 = f64Add s0 s1 :=
                        (floatResultRel_eq_pack_of_finite hs01 hs01f).2
                      have hs23Eq : s23 = f64Add s2 s3 :=
                        (floatResultRel_eq_pack_of_finite hs23 hs23f).2
                      have ha01Eq : a01 = f64Add a0 a1 :=
                        (floatResultRel_eq_pack_of_finite ha01 ha01f).2
                      have ha23Eq : a23 = f64Add a2 a3 :=
                        (floatResultRel_eq_pack_of_finite ha23 ha23f).2
                      obtain ⟨hs0f, hs1f⟩ := f64IsFinite_operands_of_fadd (hs01Eq ▸ hs01f)
                      obtain ⟨hs2f, hs3f⟩ := f64IsFinite_operands_of_fadd (hs23Eq ▸ hs23f)
                      obtain ⟨ha0f, ha1f⟩ := f64IsFinite_operands_of_fadd (ha01Eq ▸ ha01f)
                      obtain ⟨ha2f, ha3f⟩ := f64IsFinite_operands_of_fadd (ha23Eq ▸ ha23f)
                      obtain ⟨hprods, hlanes⟩ := hq1 hqp
                        ⟨hs0f, hs1f, hs2f, hs3f, ha0f, ha1f, ha2f, ha3f⟩
                      let q := i.toNat / 4
                      have h4q : i.toNat = 4 * q := by omega
                      let prodR (idx : Nat) : Rat :=
                        f64ValRat (f64Mul (as.getD idx 0#64) (bs.getD idx 0#64))
                      have hb0 := foldl_range_sum_abs_le (fun k => prodR (4 * k)) q
                      have hb1 := foldl_range_sum_abs_le (fun k => prodR (4 * k + 1)) q
                      have hb2 := foldl_range_sum_abs_le (fun k => prodR (4 * k + 2)) q
                      have hb3 := foldl_range_sum_abs_le (fun k => prodR (4 * k + 3)) q
                      obtain ⟨hCombS, hCombA⟩ := iv_dot_combine_tree hqp
                        hb0.1 hb1.1 hb2.1 hb3.1 hb0.2 hb1.2 hb2.2 hb3.2
                        hs01Eq hs23Eq hsEq ha01Eq ha23Eq haEq hsf haf
                        hlanes.1 hlanes.2.1 hlanes.2.2.1 hlanes.2.2.2.1
                        hlanes.2.2.2.2.1 hlanes.2.2.2.2.2.1
                        hlanes.2.2.2.2.2.2.1 hlanes.2.2.2.2.2.2.2
                      have hdep : q + 1 ≤ i.toNat - 1 := by
                        have := lane_sum_depth_le q 0 hqp; omega
                      have hu0 : 0 ≤ u64 := Rat.le_of_lt u64_pos
                      have hu1 : u64 ≤ 1 := by
                        unfold u64; rw [← pow2Z_zero]; exact pow2Z_le_of_le (by omega)
                      have hMonoP := ratPow_mono_of_ge_one (q := 1 + u64) (by grind) hdep
                      have hAntiM := ratPow_antitone_le (q := 1 - u64) (by grind) (by grind) hdep
                      have hSfl := foldl_range_four_lanes prodR q
                      have hAfl := foldl_range_four_lanes (fun k => (prodR k).abs) q
                      have hAnn : 0 ≤ (List.range (4 * q)).foldl
                          (fun acc k => acc + (prodR k).abs) 0 := by rw [hAfl]; grind
                      have hPnn1 := ratPow_nonneg (q := 1 - u64) (by grind) (i.toNat - 1)
                      let Atot := (List.range (4 * q)).foldl (fun acc k => acc + (prodR k).abs) 0
                      have hAfl' : Atot = _ := hAfl
                      refine ⟨hprods, ?_⟩
                      dsimp only
                      rw [h4q, hSfl, hAfl]
                      have h1 : (ratPow (1 + u64) (q + 1) - 1) * Atot ≤
                          (ratPow (1 + u64) (4 * q - 1) - 1) * Atot :=
                        Rat.mul_le_mul_of_nonneg_right (by rw [← h4q]; grind) hAnn
                      have h2 : ratPow (1 - u64) (4 * q - 1) * Atot ≤
                          ratPow (1 - u64) (q + 1) * Atot :=
                        Rat.mul_le_mul_of_nonneg_right (by rw [← h4q]; exact hAntiM) hAnn
                      have h3 : 0 ≤ ratPow (1 - u64) (4 * q - 1) * Atot :=
                        Rat.mul_nonneg (by rw [← h4q]; exact hPnn1) hAnn
                      rw [hAfl'] at h1 h2 h3
                      exact ⟨by grind, by grind, by grind⟩
              · rcases hinvT with ⟨hjLe, hj0, hj1⟩
                sym =>
                  fsteps_nogrp
                  · -- Tail Goal 0: measure decrease `n - (j + 1) < n - j`
                    tactic =>
                      have hjLt : j.toNat < n.toNat := by assumption
                      have hj1' : (j + (1 : BitVec 64)).toNat = j.toNat + 1 :=
                        bv64_add1_toNat j (by omega)
                      rw [hj1']; omega
                  · -- Tail Goal 1: invariant preservation
                    tactic =>
                      rename_i pNew hpNew sNew hsNew haNew
                      have hjLt : j.toNat < n.toNat := by assumption
                      have hj1' : (j + (1 : BitVec 64)).toNat = j.toNat + 1 :=
                        bv64_add1_toNat j (by omega)
                      refine ⟨by rw [hj1']; omega,
                        fun h => by rw [hj1'] at h; omega, fun _ hf => ?_⟩
                      obtain ⟨hsNewF, haNewF⟩ := hf
                      have hga : as[j.toNat]'(by omega) = as.getD j.toNat 0#64 :=
                        getElem_eq_getD as 0#64 (by omega) rfl
                      have hgb : bs[j.toNat]'(by omega) = bs.getD j.toNat 0#64 :=
                        getElem_eq_getD bs 0#64 (by omega) rfl
                      rw [hga, hgb] at hpNew
                      let prodR (idx : Nat) : Rat :=
                        f64ValRat (f64Mul (as.getD idx 0#64) (bs.getD idx 0#64))
                      have hsOldF := (f64IsFinite_operands_of_fadd
                        ((floatResultRel_eq_pack_of_finite hsNew hsNewF).2 ▸ hsNewF)).1
                      have haOldF := (f64IsFinite_operands_of_fadd
                        ((floatResultRel_eq_pack_of_finite haNew haNewF).2 ▸ haNewF)).1
                      have hStep := iv_dot_step_lane s pNew sNew abs_s r
                        (as.getD j.toNat 0#64) (bs.getD j.toNat 0#64) j.toNat
                        ((List.range j.toNat).foldl (fun acc k => acc + prodR k) 0)
                        ((List.range j.toNat).foldl (fun acc k => acc + (prodR k).abs) 0)
                        hpNew hsNew haNew hsNewF haNewF
                        (fun h0 => by
                          obtain ⟨rfl, rfl⟩ := hj0 h0; rw [h0]; exact ⟨rfl, rfl, rfl, rfl⟩)
                        (fun h1 => by
                          have hprev := hj1 h1 ⟨hsOldF, haOldF⟩
                          have hba := foldl_range_sum_abs_le prodR j.toNat
                          exact ⟨hba.1, hba.2, hprev.2.2.1, hprev.2.2.2⟩)
                      constructor
                      · intro idx hidx
                        rw [hj1'] at hidx
                        by_cases hlt : idx < j.toNat
                        · exact (hj1 (by omega) ⟨hsOldF, haOldF⟩).1 idx hlt
                        · have heq : idx = j.toNat := by omega
                          subst heq
                          exact ⟨hStep.2.2.1, hStep.2.2.2.1, hStep.2.2.2.2.1, hStep.2.2.2.2.2.1⟩
                      · dsimp only
                        rw [hj1', show j.toNat + 1 - 1 = j.toNat by omega,
                          List.range_succ, List.foldl_append, List.foldl_append]
                        simp only [List.foldl_cons, List.foldl_nil]
                        have hba := foldl_range_sum_abs_le prodR j.toNat
                        have hAnn : 0 ≤ (List.range j.toNat).foldl
                            (fun acc k => acc + (prodR k).abs) 0 + (prodR j.toNat).abs :=
                          by have := rat_abs_nonneg (prodR j.toNat); grind
                        have hu1 : u64 ≤ 1 := by
                          unfold u64; rw [← pow2Z_zero]; exact pow2Z_le_of_le (by omega)
                        have hPnn := Rat.mul_nonneg
                          (ratPow_nonneg (q := 1 - u64) (by grind) j.toNat) hAnn
                        dsimp only [prodR] at hStep hPnn hAnn
                        exact ⟨by grind, hStep.2.2.2.2.2.2.1, hStep.2.2.2.2.2.2.2⟩
                  · -- Tail Goal 2: Exit Tail Loop (`j = n`)!
                    fstep
                    fsteps_nogrp
                    · -- Goal 0: `s` & `abs_s` both finite -> `if (abs_s == 0.0)` + Rump join block
                      fstep
                      ftactic =>
                        have hjEq : j.toNat = n.toNat := by omega
                        have hsf : f64IsFinite s = true :=
                          (f64IsFinite_iff_expMask s).mpr (by assumption)
                        have haf : f64IsFinite abs_s = true :=
                          (f64IsFinite_iff_expMask abs_s).mpr (by assumption)
                        have hRumpOk : J () mem := by
                          apply hJ () mem
                          sym =>
                            fsteps
                            fcall hMulHi; rename_i nu_hi hnu
                            fsteps
                            fcall hMulHi; rename_i two_nu_hi h2nu
                            fsteps
                            fcall hSubLo; rename_i denom_lo hden
                            fsteps
                            · fcall hDivHi; rename_i coeff_hi hcoeff
                              fsteps
                              fcall hMulHi; rename_i c_abs_hi hcabs
                              fsteps
                              fcall hMulHi; rename_i n_eta_hi hneta
                              fsteps
                              fcall hAddHi; rename_i err_hi herr
                              fsteps
                              fcall hSubLo; rename_i lo hlo
                              fsteps
                              fcall hAddHi; rename_i hi hhi
                              fsteps
                              · tactic =>
                                  have hloF : f64IsFinite lo = true :=
                                    (f64IsFinite_iff_expMask lo).mpr (by assumption)
                                  have hhiF : f64IsFinite hi = true :=
                                    (f64IsFinite_iff_expMask hi).mpr (by assumption)
                                  have hdenF : f64IsFinite denom_lo = true :=
                                    (f64IsFinite_iff_expMask denom_lo).mpr (by assumption)
                                  have hdenPos : 0 < f64ValRat denom_lo :=
                                    (fcmpLeaf_gt_zero_iff hdenF).mp (by assumption)
                                  obtain ⟨hprods, habsNN, hsumBd, habsPow⟩ :=
                                    hj1 (by omega) ⟨hsf, haf⟩
                                  have hEnc := iv_dot_rump_finish hasL hbsL hnPos hnMax
                                    hloF hhiF hdenF hdenPos habsNN
                                    (hjEq ▸ hprods) (hjEq ▸ hsumBd) (hjEq ▸ habsPow)
                                    hnu h2nu hden hcoeff hcabs hneta herr hlo hhi
                                  exact hQ true lo hi _ (by framecalc) fun _ =>
                                    ⟨hloF, hhiF, fun idx => ⟨(hprods idx.val (by omega)).1,
                                      (hprods idx.val (by omega)).2.1⟩, hEnc⟩
                              · tactic =>
                                  dsimp only [ivNInfBits, ivPInfBits] at hfail
                                  exact hfail _ (by framecalc)
                              · tactic =>
                                  dsimp only [ivNInfBits, ivPInfBits] at hfail
                                  exact hfail _ (by framecalc)
                            · tactic =>
                                dsimp only [ivNInfBits, ivPInfBits] at hfail
                                exact hfail _ (by framecalc)
                            · tactic =>
                                dsimp only [ivNInfBits, ivPInfBits] at hfail
                                exact hfail _ (by framecalc)
                        clear hJ
                        sym =>
                          fsteps_nogrp
                          -- `abs_s == 0.0`: exact-zero inner loop (`abs_s != 0` via `hRumpOk`)
                          fstep
                          ftactic =>
                            have hJezOk : ∀ (ez : Bool) (k : BitVec 64),
                                (ez = true → ∀ idx < n.toNat,
                                  f64ValRat (as.getD idx 0#64) = 0 ∨
                                    f64ValRat (bs.getD idx 0#64) = 0) →
                                J (ez, k, ()) mem := by
                              intro ez k hEzAll
                              apply hJ (ez, k, ()) mem
                              sym =>
                                fsteps
                                · tactic =>
                                    have hfinAll := (hj1 (by omega) ⟨hsf, haf⟩).1
                                    exact hQ true 0#64 0#64 _ (by framecalc) fun _ => by
                                      refine ⟨f64IsFinite_zero, f64IsFinite_zero,
                                        fun idx => ⟨(hfinAll idx.val (by omega)).1,
                                          (hfinAll idx.val (by omega)).2.1⟩, ?_⟩
                                      have hd0 : dot
                                          (fun i : Fin n.toNat => f64ValRat (as.getD i.val 0#64))
                                          (fun i : Fin n.toNat =>
                                            f64ValRat (bs.getD i.val 0#64)) = 0 := by
                                        unfold dot
                                        rw [finSum_congr (g := fun _ => (0 : Rat)) (fun idx => by
                                          dsimp only
                                          rcases hEzAll (by assumption) idx.val (by omega) with
                                            h0 | h0 <;> rw [h0] <;> grind), finSum_zero]
                                      dsimp only; rw [hd0, f64ValRat_zero]
                                      exact ⟨Rat.le_refl, Rat.le_refl⟩
                            clear hJ
                            refine wp_loop_inv_same (ts := [i64])
                              (fun (k, ()) => k.toNat ≤ n.toNat ∧
                                ∀ idx < k.toNat,
                                  f64ValRat (as.getD idx 0#64) = 0 ∨
                                    f64ValRat (bs.getD idx 0#64) = 0)
                              (fun (k, ()) => n.toNat - k.toNat)
                              (fun Jz hJz => ?_) (fun Jz (k, ()) hinvZ ihZ => ?_)
                            · sym =>
                                fsteps
                                tactic =>
                                  exact ⟨Nat.zero_le _, fun _ h => by simp at h⟩
                            · rcases hinvZ with ⟨hkLe, hEz⟩
                              sym =>
                                fsteps
                                · tactic => intro h; cases h
                                · tactic =>
                                    have hkLt : k.toNat < n.toNat := by assumption
                                    have hk1 : (k + (1 : BitVec 64)).toNat = k.toNat + 1 :=
                                      bv64_add1_toNat k (by omega)
                                    rw [hk1]; omega
                                · tactic =>
                                    have hkLt : k.toNat < n.toNat := by assumption
                                    have hk1 : (k + (1 : BitVec 64)).toNat = k.toNat + 1 :=
                                      bv64_add1_toNat k (by omega)
                                    refine ⟨by rw [hk1]; omega, fun idx hidx => ?_⟩
                                    rw [hk1] at hidx
                                    by_cases heq : idx = k.toNat
                                    · subst heq
                                      have hfinK := (hj1 (by omega) ⟨hsf, haf⟩).1 k.toNat (by omega)
                                      have hgb : bs[k.toNat]'(by omega) = bs.getD k.toNat 0#64 :=
                                        getElem_eq_getD bs 0#64 (by omega) rfl
                                      right
                                      by_cases hb0 : f64ValRat (bs.getD k.toNat 0#64) = 0
                                      · exact hb0
                                      · exfalso
                                        have h2 := (fcmpLeaf_ne_zero_iff hfinK.2.1).mpr hb0
                                        have hcf : fcmpLeaf .ne .d (bs[k.toNat]'(by omega)) 0 =
                                            false := by assumption
                                        rw [hgb] at hcf
                                        exact Bool.false_ne_true (hcf.symm.trans h2)
                                    · exact hEz idx (by omega)
                                · tactic =>
                                    have hkLt : k.toNat < n.toNat := by assumption
                                    have hk1 : (k + (1 : BitVec 64)).toNat = k.toNat + 1 :=
                                      bv64_add1_toNat k (by omega)
                                    rw [hk1]; omega
                                · tactic =>
                                    have hkLt : k.toNat < n.toNat := by assumption
                                    have hk1 : (k + (1 : BitVec 64)).toNat = k.toNat + 1 :=
                                      bv64_add1_toNat k (by omega)
                                    refine ⟨by rw [hk1]; omega, fun idx hidx => ?_⟩
                                    rw [hk1] at hidx
                                    by_cases heq : idx = k.toNat
                                    · subst heq
                                      have hfinK := (hj1 (by omega) ⟨hsf, haf⟩).1 k.toNat (by omega)
                                      have hga : as[k.toNat]'(by omega) = as.getD k.toNat 0#64 :=
                                        getElem_eq_getD as 0#64 (by omega) rfl
                                      left
                                      by_cases ha0 : f64ValRat (as.getD k.toNat 0#64) = 0
                                      · exact ha0
                                      · exfalso
                                        have h1 := (fcmpLeaf_ne_zero_iff hfinK.1).mpr ha0
                                        have hcf : fcmpLeaf .ne .d (as[k.toNat]'(by omega)) 0 =
                                            false := by assumption
                                        rw [hga] at hcf
                                        exact Bool.false_ne_true (hcf.symm.trans h1)
                                    · exact hEz idx (by omega)
                                · tactic => intro _ idx hidx; exact hEz idx (by omega)
                    · tactic =>
                        dsimp only [ivNInfBits, ivPInfBits] at hfail; exact hfail _ (by framecalc)
                    · tactic =>
                        dsimp only [ivNInfBits, ivPInfBits] at hfail; exact hfail _ (by framecalc)

/-- `iv_norm2_sq_f64` satisfies `ivNorm2SqF64Spec` (passing `a` aliased to `iv_dot_f64`). -/
public theorem iv_norm2_sq_f64_wp (Γ : Env)
    (hDot : Γ.Has "iv_dot_f64" ivDotF64Spec) :
    ∀ xs m Q X, ivNorm2SqF64Spec xs m Q X → Func.wp Γ iv_norm2_sq_f64_body xs m Q X := by
  rintro ⟨aPtr, n, loPtr, hiPtr, ⟨⟩⟩ mem Q X ⟨as, lo0, hi0, R, hm, hasL, hn58, hQ⟩
  unfold Func.wp iv_norm2_sq_f64_body
  have hAlias : ∀ mR, (array64 aPtr as ⋆ R) mR →
      (∃ Ra, (array64 aPtr as ⋆ Ra) mR) ∧ (∃ Rb, (array64 aPtr as ⋆ Rb) mR) :=
    fun mR hmR => ⟨⟨R, hmR⟩, ⟨R, hmR⟩⟩
  have hmDot : (cell64 loPtr lo0 ⋆ cell64 hiPtr hi0 ⋆ (array64 aPtr as ⋆ R)) mem :=
    sep_cast hm (by ac_rfl)
  sym =>
    fsteps
    ftactic =>
      refine head_wp_call (vs := (aPtr, aPtr, n, loPtr, hiPtr, ())) rfl
        (hDot (aPtr, aPtr, n, loPtr, hiPtr, ()) mem _ X
          ⟨as, as, lo0, hi0, array64 aPtr as ⋆ R, hmDot, hAlias, hasL, hasL, hn58,
            fun ok lo' hi' m1 hm1 hok => ?_⟩)
      sym =>
        fsteps
        · tactic =>
            obtain ⟨hloF, hhiF, hfinA, hloLe, hhiGe⟩ := hok (by assumption)
            have hdotSelf : dot (fun i : Fin n.toNat => f64ValRat (as.getD i.val 0#64))
                (fun i : Fin n.toNat => f64ValRat (as.getD i.val 0#64)) =
                normSq (fun i : Fin n.toNat => f64ValRat (as.getD i.val 0#64)) := dot_self _
            rw [hdotSelf] at hloLe hhiGe
            exact hQ true 0#64 hi' _ (by framecalc) fun _ =>
              ⟨f64IsFinite_zero, hhiF, by rw [f64ValRat_zero]; decide, fun i => (hfinA i).1,
                by dsimp only; rw [f64ValRat_zero]; exact ⟨normSq_nonneg _, hhiGe⟩⟩
        · tactic =>
            obtain ⟨hloF, hhiF, hfinA, hloLe, hhiGe⟩ := hok (by assumption)
            have hloNN : 0 ≤ f64ValRat lo' := by
              by_cases hnn : 0 ≤ f64ValRat lo'
              · exact hnn
              · exfalso; have := (fcmpLeaf_lt_zero_iff hloF).mpr (by grind); simp_all
            have hdotSelf : dot (fun i : Fin n.toNat => f64ValRat (as.getD i.val 0#64))
                (fun i : Fin n.toNat => f64ValRat (as.getD i.val 0#64)) =
                normSq (fun i : Fin n.toNat => f64ValRat (as.getD i.val 0#64)) := dot_self _
            rw [hdotSelf] at hloLe hhiGe
            exact hQ true lo' hi' m1 (sep_cast hm1 (by ac_rfl)) fun _ =>
              ⟨hloF, hhiF, hloNN, fun i => (hfinA i).1, by dsimp only; exact ⟨hloLe, hhiGe⟩⟩
        · tactic =>
            exact hQ false lo' hi' m1 (sep_cast hm1 (by ac_rfl)) (fun h => nomatch h)

/-! ## 2b. Zero-`abs_s` Cauchy–Schwarz FMA Dot & Fused Dot+Norm Proofs (`<= std3`) -/

private theorem fma_c_eta_step {u : Rat} (hu : 0 ≤ u) {c : Rat} {k d : Nat}
    (hc : c ≤ (k : Rat) * ratPow (1 + u) d) :
    (1 + u) * c + 1 ≤ ((k + 1 : Nat) : Rat) * ratPow (1 + u) (d + 1) := by
  have h1 : 1 ≤ ratPow (1 + u) (d + 1) := by
    have := ratPow_mono_of_ge_one (by grind : 1 ≤ 1 + u) (Nat.zero_le (d + 1))
    rwa [ratPow_zero] at this
  have h2 := Rat.mul_le_mul_of_nonneg_left hc (by grind : 0 ≤ 1 + u)
  rw [show (1 + u) * ((k : Rat) * ratPow (1 + u) d) =
      (k : Rat) * ratPow (1 + u) (d + 1) by rw [ratPow_succ]; grind] at h2
  rw [Rat.natCast_add]; grind

private theorem fma_lane_step_sound {aBit bBit sOld sNew : BitVec 64}
    {E0 A0 c0 : Rat} {d0 : Nat}
    (hA0 : 0 ≤ A0) (hE0 : E0.abs ≤ A0)
    (hsRel : floatResultRel .d (UnpackedFloat.fma .binary64
      (unpackFloat .d aBit) (unpackFloat .d bBit) (unpackFloat .d sOld)) sNew)
    (hsNewF : f64IsFinite sNew = true)
    (hPrev : f64IsFinite sOld = true →
      (f64ValRat sOld - E0).abs ≤ (ratPow (1 + u64) d0 - 1) * A0 + c0 * eta64) :
    f64IsFinite aBit = true ∧ f64IsFinite bBit = true ∧ f64IsFinite sOld = true ∧
    (f64ValRat sNew - (E0 + f64ValRat aBit * f64ValRat bBit)).abs ≤
      (ratPow (1 + u64) (d0 + 1) - 1) * (A0 + (f64ValRat aBit * f64ValRat bBit).abs) +
      ((1 + u64) * c0 + 1) * eta64 := by
  have hsEq : sNew = f64Fma aBit bBit sOld := (floatResultRel_eq_pack_of_finite hsRel hsNewF).2
  obtain ⟨haF, hbF, hsOldF⟩ := f64IsFinite_operands_of_ffma (hsEq ▸ hsNewF)
  have hstep := fmaStep_err (Rat.le_of_lt u64_pos) (Rat.le_of_lt eta64_pos) hA0 hE0 (hPrev hsOldF)
    (hsEq ▸ ffma_mixedRnErr haF hbF hsOldF (hsEq ▸ hsNewF))
  exact ⟨haF, hbF, hsOldF, hstep⟩

private theorem fma_combine_tree_sound {s0 s1 s2 s3 s01 s23 s : BitVec 64}
    {q : Nat} {E0 E1 E2 E3 A0 A1 A2 A3 c0 c1 c2 c3 : Rat}
    (hA0 : 0 ≤ A0) (hA1 : 0 ≤ A1) (hA2 : 0 ≤ A2) (hA3 : 0 ≤ A3)
    (hE0 : E0.abs ≤ A0) (hE1 : E1.abs ≤ A1) (hE2 : E2.abs ≤ A2) (hE3 : E3.abs ≤ A3)
    (hs01 : s01 = f64Add s0 s1) (hs23 : s23 = f64Add s2 s3) (hs : s = f64Add s01 s23)
    (hsf : f64IsFinite s = true)
    (hL0 : (f64ValRat s0 - E0).abs ≤ (ratPow (1 + u64) q - 1) * A0 + c0 * eta64)
    (hL1 : (f64ValRat s1 - E1).abs ≤ (ratPow (1 + u64) q - 1) * A1 + c1 * eta64)
    (hL2 : (f64ValRat s2 - E2).abs ≤ (ratPow (1 + u64) q - 1) * A2 + c2 * eta64)
    (hL3 : (f64ValRat s3 - E3).abs ≤ (ratPow (1 + u64) q - 1) * A3 + c3 * eta64) :
    (f64ValRat s - ((E0 + E1) + (E2 + E3))).abs ≤
      (ratPow (1 + u64) (q + 2) - 1) * ((A0 + A1) + (A2 + A3)) +
      ((1 + u64) * ((1 + u64) * (c0 + c1) + (1 + u64) * (c2 + c3))) * eta64 := by
  have hu0 : 0 ≤ u64 := Rat.le_of_lt u64_pos
  have heta0 : 0 ≤ eta64 := Rat.le_of_lt eta64_pos
  rw [hs] at hsf; obtain ⟨hs01f, hs23f⟩ := f64IsFinite_operands_of_fadd hsf
  rw [hs01] at hs01f; obtain ⟨hs0f, hs1f⟩ := f64IsFinite_operands_of_fadd hs01f
  rw [hs23] at hs23f; obtain ⟨hs2f, hs3f⟩ := f64IsFinite_operands_of_fadd hs23f
  have hc01 := fmaAdd_combine_err hu0 heta0 hA0 hA1 hE0 hE1 hL0 hL1
    (hs01 ▸ fadd_exact_subnormal_relErr hs0f hs1f hs01f)
  have hc23 := fmaAdd_combine_err hu0 heta0 hA2 hA3 hE2 hE3 hL2 hL3
    (hs23 ▸ fadd_exact_subnormal_relErr hs2f hs3f hs23f)
  rw [Nat.max_self] at hc01 hc23
  have hcAll := fmaAdd_combine_err hu0 heta0 (by grind) (by grind)
    (Rat.le_trans (rat_abs_add_le E0 E1) (by grind))
    (Rat.le_trans (rat_abs_add_le E2 E3) (by grind)) hc01 hc23
    (hs ▸ fadd_exact_subnormal_relErr (hs01 ▸ hs01f) (hs23 ▸ hs23f) hsf)
  rw [Nat.max_self] at hcAll
  exact hcAll

private theorem fma_combine_c_eta_le {u : Rat} (hu : 0 ≤ u) {q : Nat} {c0 c1 c2 c3 : Rat}
    (h0 : c0 ≤ (q : Rat) * ratPow (1 + u) q) (h1 : c1 ≤ (q : Rat) * ratPow (1 + u) q)
    (h2 : c2 ≤ (q : Rat) * ratPow (1 + u) q) (h3 : c3 ≤ (q : Rat) * ratPow (1 + u) q) :
    (1 + u) * ((1 + u) * (c0 + c1) + (1 + u) * (c2 + c3)) ≤
      ((4 * q : Nat) : Rat) * ratPow (1 + u) (q + 2) := by
  have hsum : c0 + c1 + (c2 + c3) ≤ ((4 * q : Nat) : Rat) * ratPow (1 + u) q := by
    rw [Rat.natCast_mul]; grind
  have hm1 := Rat.mul_le_mul_of_nonneg_left hsum (by grind : 0 ≤ 1 + u)
  have hm2 := Rat.mul_le_mul_of_nonneg_left hm1 (by grind : 0 ≤ 1 + u)
  rw [show ratPow (1 + u) (q + 2) = (1 + u) * ((1 + u) * ratPow (1 + u) q) by
    rw [ratPow_succ, ratPow_succ]]
  grind

private theorem f64Nonneg_of_finite {b : BitVec 64}
    (h : f64IsNonnegOrPosInfOrNaN b) (hf : f64IsFinite b = true) : 0 ≤ f64ValRat b := by
  rcases h with ⟨_, hnn⟩ | hinf | hnan
  · exact hnn
  · have h1 := (f64IsFinite_iff_isFinite b).symm.trans hf; rw [hinf] at h1; cases h1
  · have h1 := (f64IsFinite_iff_isFinite b).symm.trans hf; rw [hnan] at h1; cases h1

private theorem f64Fma_self_nonneg_rel {a sOld sNew : BitVec 64}
    (hsOld : f64IsNonnegOrPosInfOrNaN sOld)
    (hRel : floatResultRel .d (UnpackedFloat.fma .binary64
      (unpackFloat .d a) (unpackFloat .d a) (unpackFloat .d sOld)) sNew) :
    f64IsNonnegOrPosInfOrNaN sNew := by
  by_cases hnan : isFloatNaN .d sNew = true
  · right; right
    unfold isFloatNaN at hnan
    cases hu : unpackFloat .d sNew <;> simp [UnpackedFloat.isNaN, hu] at hnan ⊢
  · have hnot : isFloatNaN .d sNew = false := by cases hb : isFloatNaN .d sNew <;> simp_all
    have heq : sNew = f64Fma a a sOld := (floatResultRel_eq_pack_of_not_nan hRel hnot).2
    rw [heq]; exact f64Fma_self_nonneg_closed a hsOld

private theorem f64Add_nonneg_rel {a b sNew : BitVec 64}
    (ha : f64IsNonnegOrPosInfOrNaN a) (hb : f64IsNonnegOrPosInfOrNaN b)
    (hRel : floatResultRel .d (UnpackedFloat.add .binary64
      (unpackFloat .d a) (unpackFloat .d b)) sNew) :
    f64IsNonnegOrPosInfOrNaN sNew := by
  by_cases hnan : isFloatNaN .d sNew = true
  · right; right
    unfold isFloatNaN at hnan
    cases hu : unpackFloat .d sNew <;> simp [UnpackedFloat.isNaN, hu] at hnan ⊢
  · have hnot : isFloatNaN .d sNew = false := by cases hb' : isFloatNaN .d sNew <;> simp_all
    have heq : sNew = f64Add a b := (floatResultRel_eq_pack_of_not_nan hRel hnot).2
    rw [heq]; exact f64Add_nonneg_closed ha hb

private theorem finSum_eq_rangeFold_prod {n : Nat} (as bs : List (BitVec 64)) :
    (List.range n).foldl
      (fun acc k => acc + f64ValRat (as.getD k 0#64) * f64ValRat (bs.getD k 0#64)) 0 =
      dot (fun i : Fin n => f64ValRat (as.getD i.val 0#64))
          (fun i : Fin n => f64ValRat (bs.getD i.val 0#64)) := by
  unfold dot
  exact (finSum_eq_foldl_range _ _ (fun _ => rfl)).symm

private theorem finSum_eq_rangeFold_abs_prod {n : Nat} (as bs : List (BitVec 64)) :
    (List.range n).foldl
      (fun acc k => acc + (f64ValRat (as.getD k 0#64) * f64ValRat (bs.getD k 0#64)).abs) 0 =
      finSum (fun i : Fin n =>
        (f64ValRat (as.getD i.val 0#64) * f64ValRat (bs.getD i.val 0#64)).abs) := by
  exact (finSum_eq_foldl_range _ _ (fun _ => rfl)).symm

private theorem normSq_eq_abs_prod {n : Nat} (a : RVec n) :
    finSum (fun i : Fin n => (a i * a i).abs) = normSq a := by
  unfold normSq
  exact finSum_congr fun i => by rw [rat_abs_eq]; exact ite_eq_left (ratSq_nonneg (a i))

private theorem rangeFold_step_eq (f : Nat → Rat) (m : Nat) :
    (List.range (m + 1)).foldl (fun acc k => acc + f k) 0 =
      (List.range m).foldl (fun acc k => acc + f k) 0 + f m := by
  rw [List.range_succ, List.foldl_append]; simp

private theorem rangeFold_abs_le_sum (f : Nat → Rat) :
    ∀ k : Nat,
      0 ≤ (List.range k).foldl (fun acc i => acc + (f i).abs) 0 ∧
      ((List.range k).foldl (fun acc i => acc + f i) 0).abs ≤
        (List.range k).foldl (fun acc i => acc + (f i).abs) 0
  | 0 => by simp
  | k + 1 => by
    obtain ⟨hnn, habs⟩ := rangeFold_abs_le_sum f k
    rw [rangeFold_step_eq, rangeFold_step_eq]
    have h1 := rat_abs_nonneg (f k)
    have h2 := rat_abs_add_le ((List.range k).foldl (fun acc i => acc + f i) 0) (f k)
    exact ⟨by grind, by grind⟩

private def fmaLoop4Inv (as bs : List (BitVec 64)) (n4 : Nat)
    (s0 s1 s2 s3 : BitVec 64) (i : BitVec 64) : Prop :=
  i.toNat ≤ n4 ∧ i.toNat % 4 = 0 ∧
  let q := i.toNat / 4
  let fa : Nat → Rat := fun k => f64ValRat (as.getD k 0#64) * f64ValRat (bs.getD k 0#64)
  let faA : Nat → Rat := fun k => (fa k).abs
  let lanE (l : Nat) : Rat := (List.range q).foldl (fun acc k => acc + fa (4 * k + l)) 0
  let lanA (l : Nat) : Rat := (List.range q).foldl (fun acc k => acc + faA (4 * k + l)) 0
  (q = 0 → s0 = 0#64 ∧ s1 = 0#64 ∧ s2 = 0#64 ∧ s3 = 0#64) ∧
  (f64IsFinite s0 = true ∧ f64IsFinite s1 = true ∧
   f64IsFinite s2 = true ∧ f64IsFinite s3 = true →
    (∀ k, k < i.toNat →
      f64IsFinite (as.getD k 0#64) = true ∧ f64IsFinite (bs.getD k 0#64) = true) ∧
    ∃ c0 c1 c2 c3 : Rat,
      c0 ≤ (q : Rat) * ratPow (1 + u64) q ∧
      c1 ≤ (q : Rat) * ratPow (1 + u64) q ∧
      c2 ≤ (q : Rat) * ratPow (1 + u64) q ∧
      c3 ≤ (q : Rat) * ratPow (1 + u64) q ∧
      (f64ValRat s0 - lanE 0).abs ≤ (ratPow (1 + u64) q - 1) * lanA 0 + c0 * eta64 ∧
      (f64ValRat s1 - lanE 1).abs ≤ (ratPow (1 + u64) q - 1) * lanA 1 + c1 * eta64 ∧
      (f64ValRat s2 - lanE 2).abs ≤ (ratPow (1 + u64) q - 1) * lanA 2 + c2 * eta64 ∧
      (f64ValRat s3 - lanE 3).abs ≤ (ratPow (1 + u64) q - 1) * lanA 3 + c3 * eta64)

private def fmaTailInv (as bs : List (BitVec 64)) (n : Nat) (s : BitVec 64) (i : BitVec 64) : Prop :=
  i.toNat ≤ n ∧
  let fa : Nat → Rat := fun k => f64ValRat (as.getD k 0#64) * f64ValRat (bs.getD k 0#64)
  let faA : Nat → Rat := fun k => (fa k).abs
  let E := (List.range i.toNat).foldl (fun acc k => acc + fa k) 0
  let A := (List.range i.toNat).foldl (fun acc k => acc + faA k) 0
  f64IsFinite s = true →
    (∀ k, k < i.toNat →
      f64IsFinite (as.getD k 0#64) = true ∧ f64IsFinite (bs.getD k 0#64) = true) ∧
    ∃ d c_eta, d ≤ i.toNat ∧ c_eta ≤ (i.toNat : Rat) * ratPow (1 + u64) d ∧
      (f64ValRat s - E).abs ≤ (ratPow (1 + u64) d - 1) * A + c_eta * eta64

private theorem fmaLoop4Inv_step {as bs : List (BitVec 64)} {n n4 : Nat}
    {s0 s1 s2 s3 s0' s1' s2' s3' i : BitVec 64}
    (hn4 : n4 ≤ n) (hn4Mod : n4 % 4 = 0) (hiLt : i.toNat < n4) (hn58 : n < 2 ^ 58)
    (hinv : fmaLoop4Inv as bs n4 s0 s1 s2 s3 i)
    (hs0' : floatResultRel .d (UnpackedFloat.fma .binary64
      (unpackFloat .d (as.getD i.toNat 0#64)) (unpackFloat .d (bs.getD i.toNat 0#64))
      (unpackFloat .d s0)) s0')
    (hs1' : floatResultRel .d (UnpackedFloat.fma .binary64
      (unpackFloat .d (as.getD (i.toNat + 1) 0#64)) (unpackFloat .d (bs.getD (i.toNat + 1) 0#64))
      (unpackFloat .d s1)) s1')
    (hs2' : floatResultRel .d (UnpackedFloat.fma .binary64
      (unpackFloat .d (as.getD (i.toNat + 2) 0#64)) (unpackFloat .d (bs.getD (i.toNat + 2) 0#64))
      (unpackFloat .d s2)) s2')
    (hs3' : floatResultRel .d (UnpackedFloat.fma .binary64
      (unpackFloat .d (as.getD (i.toNat + 3) 0#64)) (unpackFloat .d (bs.getD (i.toNat + 3) 0#64))
      (unpackFloat .d s3)) s3') :
    fmaLoop4Inv as bs n4 s0' s1' s2' s3' (i + 4#64) := by
  rcases hinv with ⟨hiLe, hiMod, hq0, hfinPrev⟩
  have hi4 : (i + 4#64).toNat = i.toNat + 4 :=
    bv64_add_toNat i 4 (by change i.toNat + 4 < 2 ^ 64; omega)
  have hqStep : (i + 4#64).toNat / 4 = i.toNat / 4 + 1 := by rw [hi4]; omega
  refine ⟨by rw [hi4]; omega, by rw [hi4]; omega, fun h => by rw [hqStep] at h; omega, ?_⟩
  rintro ⟨hf0', hf1', hf2', hf3'⟩
  have hf0 := (f64IsFinite_operands_of_ffma ((floatResultRel_eq_pack_of_finite hs0' hf0').2 ▸ hf0')).2.2
  have hf1 := (f64IsFinite_operands_of_ffma ((floatResultRel_eq_pack_of_finite hs1' hf1').2 ▸ hf1')).2.2
  have hf2 := (f64IsFinite_operands_of_ffma ((floatResultRel_eq_pack_of_finite hs2' hf2').2 ▸ hf2')).2.2
  have hf3 := (f64IsFinite_operands_of_ffma ((floatResultRel_eq_pack_of_finite hs3' hf3').2 ▸ hf3')).2.2
  obtain ⟨hfinK, c0, c1, c2, c3, hc0, hc1, hc2, hc3, hL0, hL1, hL2, hL3⟩ :=
    hfinPrev ⟨hf0, hf1, hf2, hf3⟩
  let q := i.toNat / 4
  have h4q : 4 * q = i.toNat := by omega
  let fa : Nat → Rat := fun k => f64ValRat (as.getD k 0#64) * f64ValRat (bs.getD k 0#64)
  have hB0 := rangeFold_abs_le_sum (fun k => fa (4 * k)) q
  have hB1 := rangeFold_abs_le_sum (fun k => fa (4 * k + 1)) q
  have hB2 := rangeFold_abs_le_sum (fun k => fa (4 * k + 2)) q
  have hB3 := rangeFold_abs_le_sum (fun k => fa (4 * k + 3)) q
  have hS0 := fma_lane_step_sound hB0.1 hB0.2 hs0' hf0' (fun _ => hL0)
  have hS1 := fma_lane_step_sound hB1.1 hB1.2 hs1' hf1' (fun _ => hL1)
  have hS2 := fma_lane_step_sound hB2.1 hB2.2 hs2' hf2' (fun _ => hL2)
  have hS3 := fma_lane_step_sound hB3.1 hB3.2 hs3' hf3' (fun _ => hL3)
  refine ⟨fun k hk => ?_, (1 + u64) * c0 + 1, (1 + u64) * c1 + 1,
    (1 + u64) * c2 + 1, (1 + u64) * c3 + 1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hi4] at hk
    by_cases hlt : k < i.toNat
    · exact hfinK k hlt
    · have hcases : k = i.toNat ∨ k = i.toNat + 1 ∨ k = i.toNat + 2 ∨ k = i.toNat + 3 := by omega
      rcases hcases with rfl | rfl | rfl | rfl
      · exact ⟨hS0.1, hS0.2.1⟩
      · exact ⟨hS1.1, hS1.2.1⟩
      · exact ⟨hS2.1, hS2.2.1⟩
      · exact ⟨hS3.1, hS3.2.1⟩
  · rw [hqStep]; exact fma_c_eta_step (Rat.le_of_lt u64_pos) hc0
  · rw [hqStep]; exact fma_c_eta_step (Rat.le_of_lt u64_pos) hc1
  · rw [hqStep]; exact fma_c_eta_step (Rat.le_of_lt u64_pos) hc2
  · rw [hqStep]; exact fma_c_eta_step (Rat.le_of_lt u64_pos) hc3
  · dsimp only; rw [hqStep, rangeFold_step_eq, rangeFold_step_eq, h4q]; exact hS0.2.2.2
  · dsimp only; rw [hqStep, rangeFold_step_eq, rangeFold_step_eq, h4q]; exact hS1.2.2.2
  · dsimp only; rw [hqStep, rangeFold_step_eq, rangeFold_step_eq, h4q]; exact hS2.2.2.2
  · dsimp only; rw [hqStep, rangeFold_step_eq, rangeFold_step_eq, h4q]; exact hS3.2.2.2

private theorem fmaLoop4Inv_combine {as bs : List (BitVec 64)} {n n4 : Nat}
    {s0 s1 s2 s3 s01 s23 s i : BitVec 64}
    (hn4 : n4 ≤ n) (hiEq : i.toNat = n4)
    (hinv : fmaLoop4Inv as bs n4 s0 s1 s2 s3 i)
    (hs01 : floatResultRel .d (UnpackedFloat.add .binary64
      (unpackFloat .d s0) (unpackFloat .d s1)) s01)
    (hs23 : floatResultRel .d (UnpackedFloat.add .binary64
      (unpackFloat .d s2) (unpackFloat .d s3)) s23)
    (hs : floatResultRel .d (UnpackedFloat.add .binary64
      (unpackFloat .d s01) (unpackFloat .d s23)) s) :
    fmaTailInv as bs n s i := by
  rcases hinv with ⟨_, hiMod, hq0, hfinL⟩
  refine ⟨by omega, fun hsf => ?_⟩
  have hsEq : s = f64Add s01 s23 := (floatResultRel_eq_pack_of_finite hs hsf).2
  obtain ⟨hs01f, hs23f⟩ := f64IsFinite_operands_of_fadd (hsEq ▸ hsf)
  have hs01Eq : s01 = f64Add s0 s1 := (floatResultRel_eq_pack_of_finite hs01 hs01f).2
  have hs23Eq : s23 = f64Add s2 s3 := (floatResultRel_eq_pack_of_finite hs23 hs23f).2
  obtain ⟨hs0f, hs1f⟩ := f64IsFinite_operands_of_fadd (hs01Eq ▸ hs01f)
  obtain ⟨hs2f, hs3f⟩ := f64IsFinite_operands_of_fadd (hs23Eq ▸ hs23f)
  obtain ⟨hfinK, c0, c1, c2, c3, hc0, hc1, hc2, hc3, hL0, hL1, hL2, hL3⟩ :=
    hfinL ⟨hs0f, hs1f, hs2f, hs3f⟩
  let q := i.toNat / 4
  have h4q : 4 * q = i.toNat := by omega
  by_cases hqz : q = 0
  · obtain ⟨rfl, rfl, rfl, rfl⟩ := hq0 hqz
    have hi0 : i.toNat = 0 := by omega
    have hs01z : s01 = 0#64 := hs01Eq.trans (by decide)
    have hs23z : s23 = 0#64 := hs23Eq.trans (by decide)
    have hsz : s = 0#64 := hsEq.trans (by rw [hs01z, hs23z]; decide)
    refine ⟨hfinK, 0, 0, Nat.zero_le _, by simp [hi0], ?_⟩
    rw [hi0, hsz]; simp [f64ValRat_zero, ratPow_zero]; grind
  · have hq1 : 1 ≤ q := by omega
    let fa : Nat → Rat := fun k => f64ValRat (as.getD k 0#64) * f64ValRat (bs.getD k 0#64)
    have hB0 := rangeFold_abs_le_sum (fun k => fa (4 * k)) q
    have hB1 := rangeFold_abs_le_sum (fun k => fa (4 * k + 1)) q
    have hB2 := rangeFold_abs_le_sum (fun k => fa (4 * k + 2)) q
    have hB3 := rangeFold_abs_le_sum (fun k => fa (4 * k + 3)) q
    have hcomb := fma_combine_tree_sound hB0.1 hB1.1 hB2.1 hB3.1 hB0.2 hB1.2 hB2.2 hB3.2
      hs01Eq hs23Eq hsEq hsf hL0 hL1 hL2 hL3
    have hcLe := fma_combine_c_eta_le (Rat.le_of_lt u64_pos) hc0 hc1 hc2 hc3
    refine ⟨hfinK, q + 2, (1 + u64) * ((1 + u64) * (c0 + c1) + (1 + u64) * (c2 + c3)),
      by omega, by rw [← h4q]; exact hcLe, ?_⟩
    rw [← h4q, foldl_range_four_lanes fa q, foldl_range_four_lanes (fun k => (fa k).abs) q]
    exact hcomb

private theorem fmaTailInv_step {as bs : List (BitVec 64)} {n : Nat} {s s' i : BitVec 64}
    (hiLt : i.toNat < n) (hn58 : n < 2 ^ 58)
    (hinv : fmaTailInv as bs n s i)
    (hs' : floatResultRel .d (UnpackedFloat.fma .binary64
      (unpackFloat .d (as.getD i.toNat 0#64)) (unpackFloat .d (bs.getD i.toNat 0#64))
      (unpackFloat .d s)) s') :
    fmaTailInv as bs n s' (i + 1#64) := by
  rcases hinv with ⟨hiLe, hfinPrev⟩
  have hi1 : (i + 1#64).toNat = i.toNat + 1 := bv64_add1_toNat i (by omega)
  refine ⟨by rw [hi1]; omega, fun hsf' => ?_⟩
  have hsEq : s' = f64Fma (as.getD i.toNat 0#64) (bs.getD i.toNat 0#64) s :=
    (floatResultRel_eq_pack_of_finite hs' hsf').2
  obtain ⟨haF, hbF, hsf⟩ := f64IsFinite_operands_of_ffma (hsEq ▸ hsf')
  obtain ⟨hfinK, d, c_eta, hd, hc, hbd⟩ := hfinPrev hsf
  let fa : Nat → Rat := fun k => f64ValRat (as.getD k 0#64) * f64ValRat (bs.getD k 0#64)
  have hB := rangeFold_abs_le_sum fa i.toNat
  have hS := fma_lane_step_sound hB.1 hB.2 hs' hsf' (fun _ => hbd)
  refine ⟨fun k hk => ?_, d + 1, (1 + u64) * c_eta + 1, by rw [hi1]; omega,
    by rw [hi1]; exact fma_c_eta_step (Rat.le_of_lt u64_pos) hc, ?_⟩
  · rw [hi1] at hk
    by_cases hlt : k < i.toNat
    · exact hfinK k hlt
    · obtain rfl : k = i.toNat := by omega
      exact ⟨haF, hbF⟩
  · rw [hi1, rangeFold_step_eq, rangeFold_step_eq]; exact hS.2.2.2

set_option maxHeartbeats 1200000 in
/-- `iv_dot_norm_f64` satisfies `ivDotNormF64Spec` (zero-`abs_s`, zero-`fabs`, zero-division
Cauchy–Schwarz enclosure via `Float64ModelBridge3.iv_dot_norm_fma_enclosure`). -/
public theorem iv_dot_norm_f64_wp (Γ : Env)
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoSpec) :
    ∀ xs m Q X, ivDotNormF64Spec xs m Q X → Func.wp Γ iv_dot_norm_f64_body xs m Q X := by
  rintro ⟨aPtr, bPtr, n, errHi, loPtr, hiPtr, ⟨⟩⟩ mem Q X
    ⟨as, bs, lo0, hi0, R, hm, hAB, hasL, hbsL, hn58, hQ⟩
  unfold Func.wp iv_dot_norm_f64_body
  have hfail : ∀ m', (cell64 loPtr ivNInfBits ⋆ cell64 hiPtr ivPInfBits ⋆ R) m' →
      Q (false, ()) m' :=
    fun m' hm' => hQ false ivNInfBits ivPInfBits m' hm' (fun h => nomatch h)
  sym =>
    fsteps_nogrp
    · -- `n == 0`
      tactic =>
        have hn0 : n.toNat = 0 := by rw [show n = 0#64 from by assumption]; rfl
        exact hQ true 0#64 0#64 _ (by framecalc) fun _ =>
          ⟨f64IsFinite_zero, f64IsFinite_zero, fun i => absurd i.isLt (by omega),
            fun _ => ⟨f64ValRat_zero, f64ValRat_zero⟩, fun h1 => absurd h1 (by omega)⟩
    · fstep
      ftactic =>
        have hJfail : J () mem := by
          apply hJ () mem
          sym =>
            fsteps_nogrp
            tactic => dsimp only [ivNInfBits, ivPInfBits] at hfail; exact hfail _ (by framecalc)
        clear hJ
        sym =>
          fsteps_nogrp
          ftactic =>
            have hnPos : 1 ≤ n.toNat := by
              have hne : n ≠ 0#64 := by assumption
              have : n.toNat ≠ 0 := fun h => hne (BitVec.eq_of_toNat_eq h)
              omega
            let n4 := (n &&& ~~~(3 : BitVec 64)).toNat
            have hn4_eq : n4 = n.toNat - n.toNat % 4 := bv64_and_not3_toNat n
            have hAB_m : (∃ Ra, (array64 aPtr as ⋆ Ra) mem) ∧ (∃ Rb, (array64 bPtr bs ⋆ Rb) mem) := by
              rw [sep_iff] at hm
              rcases hm with ⟨m1, m2, rfl, hdisj, h1, h2⟩
              obtain ⟨⟨Ra, hRa⟩, ⟨Rb, hRb⟩⟩ := hAB m2 h2
              exact ⟨⟨(cell64 loPtr lo0 ⋆ cell64 hiPtr hi0) ⋆ Ra,
                sep_cast (sep_iff.mpr ⟨m1, m2, rfl, hdisj, h1, hRa⟩) (by ac_rfl)⟩,
                ⟨(cell64 loPtr lo0 ⋆ cell64 hiPtr hi0) ⋆ Rb,
                sep_cast (sep_iff.mpr ⟨m1, m2, rfl, hdisj, h1, hRb⟩) (by ac_rfl)⟩⟩
            obtain ⟨⟨Ra, hRa⟩, ⟨Rb, hRb⟩⟩ := hAB_m
            refine wp_loop_inv_same (ts := [f64, f64, f64, f64, i64])
              (fun (s0, s1, s2, s3, i, ()) => fmaLoop4Inv as bs n4 s0 s1 s2 s3 i)
              (fun (_, _, _, _, i, ()) => n4 - i.toNat)
              (fun J1 hJ1 => ?_) (fun J1 (s0, s1, s2, s3, i, ()) hinv1 ih1 => ?_)
            · sym =>
                fsteps_nogrp
                tactic =>
                  refine ⟨Nat.zero_le _, rfl, fun _ => ⟨rfl, rfl, rfl, rfl⟩,
                    fun _ => ⟨fun _ h => by simp at h, 0, 0, 0, 0,
                      by simp, by simp, by simp, by simp,
                      by simp [f64ValRat_zero, ratPow_zero]; grind,
                      by simp [f64ValRat_zero, ratPow_zero]; grind,
                      by simp [f64ValRat_zero, ratPow_zero]; grind,
                      by simp [f64ValRat_zero, ratPow_zero]; grind⟩⟩
            · have hiLe := hinv1.1
              have hiMod := hinv1.2.1
              sym =>
                fsteps_nogrp
                · tactic =>
                    have hiLt : i.toNat < n4 := by assumption
                    have hi4 : (i + (4 : BitVec 64)).toNat = i.toNat + 4 :=
                      bv64_add_toNat i 4 (by change i.toNat + 4 < 2 ^ 64; omega)
                    rw [hi4]; omega
                · tactic =>
                    rename_i s0' hs0' s1' hs1' s2' hs2' hs3'
                    have hiLt : i.toNat < n4 := by assumption
                    have hi3 : i.toNat + 3 < n.toNat := by dsimp only [n4] at hiLt; omega
                    rw [getElem_eq_getD as 0#64 (by omega) rfl,
                      getElem_eq_getD bs 0#64 (by omega) rfl] at hs0'
                    rw [getElem_eq_getD as 0#64 (by omega) rfl,
                      getElem_eq_getD bs 0#64 (by omega) rfl] at hs1'
                    rw [getElem_eq_getD as 0#64 (by omega) rfl,
                      getElem_eq_getD bs 0#64 (by omega) rfl] at hs2'
                    rw [getElem_eq_getD as 0#64 (by omega) rfl,
                      getElem_eq_getD bs 0#64 (by omega) rfl] at hs3'
                    exact fmaLoop4Inv_step (by omega) (by omega) hiLt hn58 hinv1 hs0' hs1' hs2' hs3'
                · ftactic =>
                    rename_i s01 hs01 s23 hs23 hsInit
                    have hiEq : i.toNat = n4 := by dsimp only [n4] at hiLe ⊢; omega
                    have hTail0 : fmaTailInv as bs n.toNat r i :=
                      fmaLoop4Inv_combine (by omega) hiEq hinv1 hs01 hs23 hsInit
                    refine wp_loop_inv_same (ts := [i64, f64])
                      (fun (k, s, ()) => fmaTailInv as bs n.toNat s k)
                      (fun (k, _, ()) => n.toNat - k.toNat)
                      (fun J2 hJ2 => by sym => fsteps_nogrp; tactic => exact hTail0)
                      (fun J2 (k, s, ()) hinv2 ih2 => ?_)
                    have hkLe := hinv2.1
                    sym =>
                      fsteps_nogrp
                      · tactic =>
                          have hkLt : k.toNat < n.toNat := by assumption
                          have hk1 := bv64_add1_toNat k (by omega)
                          rw [hk1]; omega
                      · tactic =>
                          rename_i hs'
                          have hkLt : k.toNat < n.toNat := by assumption
                          rw [getElem_eq_getD as 0#64 (by omega) rfl,
                            getElem_eq_getD bs 0#64 (by omega) rfl] at hs'
                          exact fmaTailInv_step hkLt hn58 hinv2 hs'
                      · fcall hSubLo; rename_i lo hLo
                        fsteps_nogrp
                        fcall hAddHi; rename_i hi hHi
                        fsteps_nogrp
                        fstep
                        ftactic =>
                          have hJfail2 : J () mem := by
                            apply hJ () mem
                            sym =>
                              fsteps_nogrp
                              tactic =>
                                dsimp only [ivNInfBits, ivPInfBits] at hfail
                                exact hfail _ (by framecalc)
                          clear hJ
                          sym =>
                            fsteps_nogrp
                            tactic =>
                              have hkEq : k.toNat = n.toNat := by omega
                              have hsF : f64IsFinite s = true :=
                                (f64IsFinite_iff_expMask s).mpr (by assumption)
                              have hloF : f64IsFinite lo = true :=
                                (f64IsFinite_iff_expMask lo).mpr (by assumption)
                              have hhiF : f64IsFinite hi = true :=
                                (f64IsFinite_iff_expMask hi).mpr (by assumption)
                              obtain ⟨_, _, hloLe⟩ := hLo hloF
                              obtain ⟨_, _, hhiGe⟩ := hHi hhiF
                              obtain ⟨hfinK, d, c_eta, hd, hc, hbd⟩ := hinv2.2 hsF
                              rw [hkEq] at hd hc hbd hfinK
                              rw [finSum_eq_rangeFold_prod, finSum_eq_rangeFold_abs_prod] at hbd
                              refine hQ true lo hi _ (by framecalc) fun _ =>
                                ⟨hloF, hhiF, fun idx => hfinK idx.val idx.isLt,
                                  fun h0 => absurd h0 (by omega),
                                  fun _ ca cb nu_hi denom_lo coeff_hi eta_n hca0 hcb0 hca hcb
                                    hnu hden hdenPos hcoeff hetaN herr =>
                                    iv_dot_norm_fma_enclosure hd hca0 hcb0 hca hcb hc hbd
                                      hnu hden hdenPos hcoeff hetaN herr hloLe hhiGe⟩
                      · tactic =>
                          dsimp only [ivNInfBits, ivPInfBits] at hfail; exact hfail _ (by framecalc)

set_option maxHeartbeats 1200000 in
/-- `iv_dot_and_norm_f64` satisfies `ivDotAndNormF64Spec` (single-pass 4-way unrolled FMA
dot + self-norm-squared with free `a`-finiteness via `f64_sq_sum_4lane_finite_implies_all_finite`). -/
public theorem iv_dot_and_norm_f64_wp (Γ : Env) :
    ∀ xs m Q X, ivDotAndNormF64Spec xs m Q X → Func.wp Γ iv_dot_and_norm_f64_body xs m Q X := by
  rintro ⟨aPtr, bPtr, n, sPtr, a2Ptr, ⟨⟩⟩ mem Q X
    ⟨as, bs, s0, a20, R, hm, hAB, hasL, hbsL, hn58, hQ⟩
  unfold Func.wp iv_dot_and_norm_f64_body
  have hfail : ∀ m', (cell64 sPtr ivQNaNBits ⋆ cell64 a2Ptr ivPInfBits ⋆ R) m' →
      Q (false, ()) m' :=
    fun m' hm' => hQ false ivQNaNBits ivPInfBits m' hm' (fun h => nomatch h)
  sym =>
    fsteps_nogrp
    · -- `n == 0`
      tactic =>
        have hn0 : n.toNat = 0 := by rw [show n = 0#64 from by assumption]; rfl
        refine hQ true 0#64 0#64 _ (by framecalc) fun _ => ?_
        have hd0 : dot (fun i : Fin n.toNat => f64ValRat (as.getD i.val 0#64))
            (fun i : Fin n.toNat => f64ValRat (bs.getD i.val 0#64)) = 0 := by
          unfold dot
          rw [finSum_eq_foldl_range _ (fun _ => 0) (fun i => absurd i.isLt (by omega)), hn0]; rfl
        have hn0' : normSq (fun i : Fin n.toNat => f64ValRat (as.getD i.val 0#64)) = 0 := by
          unfold normSq
          rw [finSum_eq_foldl_range _ (fun _ => 0) (fun i => absurd i.isLt (by omega)), hn0]; rfl
        exact ⟨f64IsFinite_zero, f64IsFinite_zero, by rw [f64ValRat_zero]; decide,
          fun i => absurd i.isLt (by omega),
          ⟨0, 0, Nat.zero_le _, by simp [hn0],
            by rw [hd0, f64ValRat_zero]; simp [ratPow_zero]; grind⟩,
          ⟨0, 0, Nat.zero_le _, by simp [hn0],
            by rw [hn0', f64ValRat_zero]; simp [ratPow_zero]; grind⟩⟩
    · tactic => dsimp only [ivQNaNBits, ivPInfBits] at hfail; exact hfail _ (by framecalc)
    · ftactic =>
        let n4 := (n &&& ~~~(3 : BitVec 64)).toNat
        have hn4_eq : n4 = n.toNat - n.toNat % 4 := bv64_and_not3_toNat n
        have hAB_m : (∃ Ra, (array64 aPtr as ⋆ Ra) mem) ∧ (∃ Rb, (array64 bPtr bs ⋆ Rb) mem) := by
          rw [sep_iff] at hm
          rcases hm with ⟨m1, m2, rfl, hdisj, h1, h2⟩
          obtain ⟨⟨Ra, hRa⟩, ⟨Rb, hRb⟩⟩ := hAB m2 h2
          exact ⟨⟨(cell64 sPtr s0 ⋆ cell64 a2Ptr a20) ⋆ Ra,
            sep_cast (sep_iff.mpr ⟨m1, m2, rfl, hdisj, h1, hRa⟩) (by ac_rfl)⟩,
            ⟨(cell64 sPtr s0 ⋆ cell64 a2Ptr a20) ⋆ Rb,
            sep_cast (sep_iff.mpr ⟨m1, m2, rfl, hdisj, h1, hRb⟩) (by ac_rfl)⟩⟩
        obtain ⟨⟨Ra, hRa⟩, ⟨Rb, hRb⟩⟩ := hAB_m
        refine wp_loop_inv_same (ts := [f64, f64, f64, f64, f64, f64, f64, f64, i64])
          (fun (s0, s1, s2, s3, x0, x1, x2, x3, i, ()) =>
            fmaLoop4Inv as bs n4 s0 s1 s2 s3 i ∧
            fmaLoop4Inv as as n4 x0 x1 x2 x3 i ∧
            f64IsNonnegOrPosInfOrNaN x0 ∧ f64IsNonnegOrPosInfOrNaN x1 ∧
            f64IsNonnegOrPosInfOrNaN x2 ∧ f64IsNonnegOrPosInfOrNaN x3)
          (fun (_, _, _, _, _, _, _, _, i, ()) => n4 - i.toNat)
          (fun J1 hJ1 => ?_) (fun J1 (s0, s1, s2, s3, x0, x1, x2, x3, i, ()) hinv1 ih1 => ?_)
        · sym =>
            fsteps_nogrp
            tactic =>
              refine ⟨⟨Nat.zero_le _, rfl, fun _ => ⟨rfl, rfl, rfl, rfl⟩,
                fun _ => ⟨fun _ h => by simp at h, 0, 0, 0, 0,
                  by simp, by simp, by simp, by simp,
                  by simp [f64ValRat_zero, ratPow_zero]; grind,
                  by simp [f64ValRat_zero, ratPow_zero]; grind,
                  by simp [f64ValRat_zero, ratPow_zero]; grind,
                  by simp [f64ValRat_zero, ratPow_zero]; grind⟩⟩,
                ⟨Nat.zero_le _, rfl, fun _ => ⟨rfl, rfl, rfl, rfl⟩,
                fun _ => ⟨fun _ h => by simp at h, 0, 0, 0, 0,
                  by simp, by simp, by simp, by simp,
                  by simp [f64ValRat_zero, ratPow_zero]; grind,
                  by simp [f64ValRat_zero, ratPow_zero]; grind,
                  by simp [f64ValRat_zero, ratPow_zero]; grind,
                  by simp [f64ValRat_zero, ratPow_zero]; grind⟩⟩,
                f64IsNonnegOrPosInfOrNaN_zero, f64IsNonnegOrPosInfOrNaN_zero,
                f64IsNonnegOrPosInfOrNaN_zero, f64IsNonnegOrPosInfOrNaN_zero⟩
        · rcases hinv1 with ⟨hSinv, hXinv, hnn0, hnn1, hnn2, hnn3⟩
          have hiLe := hSinv.1
          have hiMod := hSinv.2.1
          sym =>
            fsteps_nogrp
            · tactic =>
                have hiLt : i.toNat < n4 := by assumption
                have hi4 : (i + (4 : BitVec 64)).toNat = i.toNat + 4 :=
                  bv64_add_toNat i 4 (by change i.toNat + 4 < 2 ^ 64; omega)
                rw [hi4]; omega
            · tactic =>
                rename_i s0' hs0' s1' hs1' s2' hs2' s3' hs3'
                  x0' hx0' x1' hx1' x2' hx2' hx3'
                have hiLt : i.toNat < n4 := by assumption
                have hi3 : i.toNat + 3 < n.toNat := by dsimp only [n4] at hiLt; omega
                rw [getElem_eq_getD as 0#64 (by omega) rfl,
                  getElem_eq_getD bs 0#64 (by omega) rfl] at hs0'
                rw [getElem_eq_getD as 0#64 (by omega) rfl,
                  getElem_eq_getD bs 0#64 (by omega) rfl] at hs1'
                rw [getElem_eq_getD as 0#64 (by omega) rfl,
                  getElem_eq_getD bs 0#64 (by omega) rfl] at hs2'
                rw [getElem_eq_getD as 0#64 (by omega) rfl,
                  getElem_eq_getD bs 0#64 (by omega) rfl] at hs3'
                rw [getElem_eq_getD as 0#64 (by omega) rfl] at hx0'
                rw [getElem_eq_getD as 0#64 (by omega) rfl] at hx1'
                rw [getElem_eq_getD as 0#64 (by omega) rfl] at hx2'
                rw [getElem_eq_getD as 0#64 (by omega) rfl] at hx3'
                exact ⟨fmaLoop4Inv_step (by omega) (by omega) hiLt hn58 hSinv hs0' hs1' hs2' hs3',
                  fmaLoop4Inv_step (by omega) (by omega) hiLt hn58 hXinv hx0' hx1' hx2' hx3',
                  f64Fma_self_nonneg_rel hnn0 hx0', f64Fma_self_nonneg_rel hnn1 hx1',
                  f64Fma_self_nonneg_rel hnn2 hx2', f64Fma_self_nonneg_rel hnn3 hx3'⟩
            · ftactic =>
                rename_i s01 hs01 s23 hs23 sInit hsInit x01 hx01 x23 hx23 ha2Init
                have hiEq : i.toNat = n4 := by dsimp only [n4] at hiLe ⊢; omega
                have hTailS0 := fmaLoop4Inv_combine (n := n.toNat) (by omega) hiEq hSinv hs01 hs23 hsInit
                have hTailX0 := fmaLoop4Inv_combine (n := n.toNat) (by omega) hiEq hXinv hx01 hx23 ha2Init
                have hnnInit : f64IsNonnegOrPosInfOrNaN r :=
                  f64Add_nonneg_rel (f64Add_nonneg_rel hnn0 hnn1 hx01)
                    (f64Add_nonneg_rel hnn2 hnn3 hx23) ha2Init
                refine wp_loop_inv_same (ts := [i64, f64, f64])
                  (fun (k, s, a2, ()) =>
                    fmaTailInv as bs n.toNat s k ∧
                    fmaTailInv as as n.toNat a2 k ∧
                    f64IsNonnegOrPosInfOrNaN a2)
                  (fun (k, _, _, ()) => n.toNat - k.toNat)
                  (fun J2 hJ2 => by sym => fsteps_nogrp; tactic => exact ⟨hTailS0, hTailX0, hnnInit⟩)
                  (fun J2 (k, s, a2, ()) hinv2 ih2 => ?_)
                rcases hinv2 with ⟨hST, hXT, hnnA2⟩
                have hkLe := hST.1
                sym =>
                  fsteps_nogrp
                  · tactic =>
                      have hkLt : k.toNat < n.toNat := by assumption
                      have hk1 := bv64_add1_toNat k (by omega)
                      rw [hk1]; omega
                  · tactic =>
                      rename_i s' hs' ha2'
                      have hkLt : k.toNat < n.toNat := by assumption
                      rw [getElem_eq_getD as 0#64 (by omega) rfl,
                        getElem_eq_getD bs 0#64 (by omega) rfl] at hs'
                      rw [getElem_eq_getD as 0#64 (by omega) rfl] at ha2'
                      exact ⟨fmaTailInv_step hkLt hn58 hST hs',
                        fmaTailInv_step hkLt hn58 hXT ha2',
                        f64Fma_self_nonneg_rel hnnA2 ha2'⟩
                  · fsteps_nogrp
                    fstep
                    ftactic =>
                      have hJfail : J () mem := by
                        apply hJ () mem
                        sym =>
                          fsteps_nogrp
                          tactic =>
                            dsimp only [ivQNaNBits, ivPInfBits] at hfail
                            exact hfail _ (by framecalc)
                      clear hJ
                      sym =>
                        fsteps_nogrp
                        tactic =>
                          have hkEq : k.toNat = n.toNat := by omega
                          have hsF : f64IsFinite s = true :=
                            (f64IsFinite_iff_expMask s).mpr (by assumption)
                          have ha2F : f64IsFinite a2 = true :=
                            (f64IsFinite_iff_expMask a2).mpr (by assumption)
                          have ha2NN : 0 ≤ f64ValRat a2 := f64Nonneg_of_finite hnnA2 ha2F
                          obtain ⟨hfinK, dS, cS, hdS, hcS, hbdS⟩ := hST.2 hsF
                          obtain ⟨_, dX, cX, hdX, hcX, hbdX⟩ := hXT.2 ha2F
                          rw [hkEq] at hdS hcS hbdS hfinK hdX hcX hbdX
                          rw [finSum_eq_rangeFold_prod, finSum_eq_rangeFold_abs_prod] at hbdS hbdX
                          rw [dot_self, normSq_eq_abs_prod] at hbdX
                          exact hQ true s a2 _ (by framecalc) fun _ =>
                            ⟨hsF, ha2F, ha2NN, fun idx => hfinK idx.val idx.isLt,
                              ⟨dS, cS, hdS, hcS, hbdS⟩, ⟨dX, cX, hdX, hcX, hbdX⟩⟩

/-- `iv_norm_dot_err_hi` satisfies `ivNormDotErrHiSpec`. -/
public theorem iv_norm_dot_err_hi_wp (Γ : Env)
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiSpec)
    (hSqrtHi : Γ.Has "f64_sqrt_hi" f64SqrtHiSpec) :
    ∀ xs m Q X, ivNormDotErrHiSpec xs m Q X → Func.wp Γ iv_norm_dot_err_hi_body xs m Q X := by
  rintro ⟨a2, inv1mcHi, ctHi, etaN, ⟨⟩⟩ mem Q X hQ
  unfold Func.wp iv_norm_dot_err_hi_body
  sym =>
    fsteps_nogrp
    fcall hAddHi; rename_i sum1 hSum1
    fsteps_nogrp
    fcall hMulHi; rename_i a2Hi hA2Hi
    fsteps_nogrp
    fcall hSqrtHi; rename_i caHi hCaHi
    fsteps_nogrp
    fcall hMulHi; rename_i ctCa hCtCa
    fsteps_nogrp
    fcall hAddHi; rename_i errHi hErrHi
    fsteps_nogrp
    tactic =>
      intro hErrF hInvNN hCtNN
      obtain ⟨hCtCaF, _, hErrLe⟩ := hErrHi hErrF
      obtain ⟨_, hCaF, hCtCaLe⟩ := hCtCa hCtCaF
      obtain ⟨hA2HiF, _, hCaNN, hA2HiLe⟩ := hCaHi hCaF
      obtain ⟨_, hSum1F, hMulLe⟩ := hA2Hi hA2HiF
      obtain ⟨_, _, hSum1Le⟩ := hSum1 hSum1F
      have h1 := Rat.mul_le_mul_of_nonneg_left hSum1Le hInvNN
      exact ⟨caHi, hCaF, hCaNN, by grind, by grind⟩

/-- `iv_norm_enclose_pair` satisfies `ivNormEnclosePairSpec`. -/
public theorem iv_norm_enclose_pair_wp (Γ : Env)
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoSpec)
    (hNormErr : Γ.Has "iv_norm_dot_err_hi" ivNormDotErrHiSpec) :
    ∀ xs m Q X, ivNormEnclosePairSpec xs m Q X → Func.wp Γ iv_norm_enclose_pair_body xs m Q X := by
  rintro ⟨inv1mcHi, ctHi, etaN, loPtr, hiPtr, ⟨⟩⟩ mem Q X ⟨s0, a20, R, hm, hQ⟩
  unfold Func.wp iv_norm_enclose_pair_body
  sym =>
    fsteps_nogrp
    fcall hNormErr; rename_i errHi hErr
    fsteps_nogrp
    fcall hSubLo; rename_i vLo hvLo
    fsteps_nogrp
    fcall hAddHi; rename_i vHi hvHi
    fsteps_nogrp
    · tactic =>
        have hvLoF : f64IsFinite vLo = true :=
          (f64IsFinite_iff_expMask vLo).mpr (by assumption)
        have hvHiF : f64IsFinite vHi = true :=
          (f64IsFinite_iff_expMask vHi).mpr (by assumption)
        obtain ⟨_, hErrF, hloLe⟩ := hvLo hvLoF
        obtain ⟨_, _, hhiGe⟩ := hvHi hvHiF
        refine hQ true vLo vHi _ (by framecalc) fun _ => ⟨hvLoF, hvHiF, fun hInvNN hCtNN => ?_⟩
        obtain ⟨ca, hcaF, hcaNN, hcaSq, herrLe⟩ := hErr hErrF hInvNN hCtNN
        exact ⟨errHi, ca, hErrF, hcaF, hcaNN, hcaSq, herrLe, hloLe, hhiGe⟩
    · tactic => exact hQ false s0 a20 mem hm (fun h => nomatch h)
    · tactic => exact hQ false s0 a20 mem hm (fun h => nomatch h)

/-! ## 3. Canonical `iv64` Segment Certificate -/

public theorem iv64Cert : SegCert [] iv64Fns iv64Specs := by
  intro Γ _ hSat
  have hUp : Γ.Has "f64_next_up" f64NextUpSpec :=
    Env.Sat.has (e := ⟨"f64_next_up", [f64], [f64], f64NextUpSpec, true⟩)
      hSat (by simp [iv64Specs]) (by xfree)
  have hDn : Γ.Has "f64_next_dn" f64NextDnSpec :=
    Env.Sat.has (e := ⟨"f64_next_dn", [f64], [f64], f64NextDnSpec, true⟩)
      hSat (by simp [iv64Specs]) (by xfree)
  have hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec :=
    Env.Sat.has (e := ⟨"f64_add_hi", [f64, f64], [f64], f64AddHiSpec, true⟩)
      hSat (by simp [iv64Specs]) (by xfree)
  have hSubLo : Γ.Has "f64_sub_lo" f64SubLoSpec :=
    Env.Sat.has (e := ⟨"f64_sub_lo", [f64, f64], [f64], f64SubLoSpec, true⟩)
      hSat (by simp [iv64Specs]) (by xfree)
  have hMulHi : Γ.Has "f64_mul_hi" f64MulHiSpec :=
    Env.Sat.has (e := ⟨"f64_mul_hi", [f64, f64], [f64], f64MulHiSpec, true⟩)
      hSat (by simp [iv64Specs]) (by xfree)
  have hDivHi : Γ.Has "f64_div_hi" f64DivHiSpec :=
    Env.Sat.has (e := ⟨"f64_div_hi", [f64, f64], [f64], f64DivHiSpec, true⟩)
      hSat (by simp [iv64Specs]) (by xfree)
  have hSqrtHi : Γ.Has "f64_sqrt_hi" f64SqrtHiSpec :=
    Env.Sat.has (e := ⟨"f64_sqrt_hi", [f64], [f64], f64SqrtHiSpec, true⟩)
      hSat (by simp [iv64Specs]) (by xfree)
  have hDot : Γ.Has "iv_dot_f64" ivDotF64Spec :=
    Env.Sat.has (e := ⟨"iv_dot_f64", [i64, i64, i64, i64, i64], [.bool], ivDotF64Spec, true⟩)
      hSat (by simp [iv64Specs]) (by xfree)
  have hNormErr : Γ.Has "iv_norm_dot_err_hi" ivNormDotErrHiSpec :=
    Env.Sat.has (e := ⟨"iv_norm_dot_err_hi", [f64, f64, f64, f64], [f64],
      ivNormDotErrHiSpec, true⟩) hSat (by simp [iv64Specs]) (by xfree)
  exact ⟨SpecEntry.Impl.of (f64_next_up_wp Γ), SpecEntry.Impl.of (f64_next_dn_wp Γ),
    SpecEntry.Impl.of (f64_add_lo_wp Γ hDn), SpecEntry.Impl.of (f64_add_hi_wp Γ hUp),
    SpecEntry.Impl.of (f64_sub_lo_wp Γ hDn), SpecEntry.Impl.of (f64_sub_hi_wp Γ hUp),
    SpecEntry.Impl.of (f64_mul_lo_wp Γ hDn), SpecEntry.Impl.of (f64_mul_hi_wp Γ hUp),
    SpecEntry.Impl.of (f64_div_lo_wp Γ hDn), SpecEntry.Impl.of (f64_div_hi_wp Γ hUp),
    SpecEntry.Impl.of (f64_sqrt_lo_wp Γ hDn), SpecEntry.Impl.of (f64_sqrt_hi_wp Γ hUp),
    SpecEntry.Impl.of (iv_dot_f64_wp Γ hAddHi hSubLo hMulHi hDivHi),
    SpecEntry.Impl.of (iv_norm2_sq_f64_wp Γ hDot),
    SpecEntry.Impl.of (iv_dot_norm_f64_wp Γ hAddHi hSubLo),
    SpecEntry.Impl.of (iv_dot_and_norm_f64_wp Γ),
    SpecEntry.Impl.of (iv_norm_dot_err_hi_wp Γ hAddHi hMulHi hSqrtHi),
    SpecEntry.Impl.of (iv_norm_enclose_pair_wp Γ hAddHi hSubLo hNormErr), trivial⟩

end LeanQbe.T.Examples.NumOpt.Proofs.Iv64
