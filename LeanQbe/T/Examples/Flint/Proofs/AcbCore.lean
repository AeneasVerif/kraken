/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Src.Acb
public import LeanQbe.T.Examples.Flint.Spec.AcbFull
public import LeanQbe.T.Examples.Flint.Proofs.AcbMath
public import LeanQbe.T.Examples.Flint.Proofs.AcbKit
public import LeanQbe.T.Examples.Flint.Proofs.FrameCalcKit
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.WPLemmas
import Kraken.Separation
import Init.Omega

/-!
# FrameCalc WP Soundness Proofs for FLINT / Arb `acb` Core (`1`–`16`) (`Flint/Proofs/AcbCore.lean`)

`Γ`-parametric FrameCalc WP soundness (`set_option framecalc.check true`, `<= std3`, `0` `sorry`)
for functions `1`–`16` of `Flint/Src/Acb.lean`:
* Constructors & predicates: `acb_is_finite`, `acb_zero`, `acb_one`, `acb_onei`,
  `acb_indeterminate`, `acb_set`, `acb_set_arb`, `acb_set_si`, `acb_set_fmpq`, `acb_set_round`,
  `acb_neg`, `acb_conj`, `acb_contains_zero`, `acb_is_zero`, `acb_overlaps`, `acb_is_real`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Flint.Proofs

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.FC.Ext
open LeanQbe.T.C0Grind
open LeanQbe.T.Std.BigNum
open LeanQbe.T.Std.BigNum.Proofs
open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.Flint.Src.Acb
open LeanQbe.T.Examples.Flint.Spec
open LeanQbe.T.Examples.Flint.Spec.AcbArbDeps
open scoped LeanQbe.T.FC LeanQbe.T.FC.Ext LeanQbe.T.C0Grind

public section

/-! ## 1. `acb_is_finite_wp` (Fn 1) -/

theorem acb_is_finite_wp (Γ : Env)
    (hArbFin : Γ.Has "arb_is_finite" arbIsFiniteSpec) :
    ∀ xs m Q X, acbIsFiniteFullSpec xs m Q X → Func.wp Γ acb_is_finite.body xs m Q X := by
  rintro ⟨z, ⟨⟩⟩ m Q X ⟨st, vz, R, hwf, hm, hQ⟩
  dsimp only [Func.wp, acb_is_finite, acb_is_finite_body]
  have hmu := acbAt_unpack hm
  fjoin_vars (inv := fun rc m1 => m = m1 ∧ rc = if vz.isFinite then 1#64 else 0#64)
  · rintro ⟨rfl, rfl⟩; fsteps_straight; exact hQ
  · refine wp_call_spec hArbFin ?_; dsimp only [vals, Arg.val]
    refine ⟨st, vz.1, ArbAt st (z + 40#64) vz.2 ⋆ R, hwf, fperm% hmu, ?_⟩
    dsimp only
    fbranch h1nz h1z
    · have hf1 : vz.1.isFinite = true := by
        cases h : vz.1.isFinite
        · simp only [h, Bool.false_eq_true, ↓reduceIte] at h1nz; exact absurd rfl h1nz
        · rfl
      fsteps_straight
      refine wp_call_spec hArbFin ?_; dsimp only [vals, Arg.val]
      refine ⟨st, vz.2, ArbAt st z vz.1 ⋆ R, hwf, fperm% hmu, ?_⟩
      dsimp only
      fbranch h2nz h2z
      · have hf2 : vz.2.isFinite = true := by
          cases h : vz.2.isFinite
          · simp only [h, Bool.false_eq_true, ↓reduceIte] at h2nz; exact absurd rfl h2nz
          · rfl
        fsteps_straight; exact hJ 1#64 m ⟨rfl, by simp [AcbVal.isFinite, hf1, hf2]⟩
      · have hf2 : vz.2.isFinite = false := by
          cases h : vz.2.isFinite
          · rfl
          · simp only [h, ↓reduceIte] at h2z; exact absurd h2z (by decide)
        fsteps_straight; exact hJ 0#64 m ⟨rfl, by simp [AcbVal.isFinite, hf1, hf2]⟩
    · have hf1 : vz.1.isFinite = false := by
        cases h : vz.1.isFinite
        · rfl
        · simp only [h, ↓reduceIte] at h1z; exact absurd h1z (by decide)
      fsteps_straight; exact hJ 0#64 m ⟨rfl, by simp [AcbVal.isFinite, hf1]⟩

/-! ## 2–5. Constant & Indeterminate Setters (`acb_zero`..`acb_indeterminate`) -/

theorem acb_zero_wp (Γ : Env)
    (hArbZero : Γ.Has "arb_zero" arbZeroSpec) :
    ∀ xs m Q X, acbZeroFullSpec xs m Q X → Func.wp Γ acb_zero.body xs m Q X := by
  rintro ⟨z, ⟨⟩⟩ m Q X ⟨st, R, hwf, hm, hQ⟩
  dsimp only [Func.wp, acb_zero, acb_zero_body]
  have hmu := acbSlot_unpack hm
  refine wp_call_spec hArbZero ?_; dsimp only [vals, Arg.val]
  refine ⟨st, ArbSlot (z + 40#64) ⋆ R, hwf, fperm% hmu, fun m1 hm1 => ?_⟩
  dsimp only; fsteps_straight
  refine wp_call_spec hArbZero ?_; dsimp only [vals, Arg.val]
  refine ⟨st, ArbAt st z (.ball (RatBall.point 0)) ⋆ R, hwf, fperm% hm1, fun m2 hm2 => ?_⟩
  dsimp only; fsteps_straight
  exact hQ m2 (acbAt_pack (fperm% hm2))

theorem acb_one_wp (Γ : Env)
    (hArbOne : Γ.Has "arb_one" arbOneSpec)
    (hArbZero : Γ.Has "arb_zero" arbZeroSpec) :
    ∀ xs m Q X, acbOneFullSpec xs m Q X → Func.wp Γ acb_one.body xs m Q X := by
  rintro ⟨z, ⟨⟩⟩ m Q X ⟨st, R, hwf, hm, hQ⟩
  dsimp only [Func.wp, acb_one, acb_one_body]
  have hmu := acbSlot_unpack hm
  refine wp_call_spec hArbOne ?_; dsimp only [vals, Arg.val]
  refine ⟨st, ArbSlot (z + 40#64) ⋆ R, hwf, fperm% hmu, fun m1 hm1 => ?_⟩
  dsimp only; fsteps_straight
  refine wp_call_spec hArbZero ?_; dsimp only [vals, Arg.val]
  refine ⟨st, ArbAt st z (.ball (RatBall.point 1)) ⋆ R, hwf, fperm% hm1, fun m2 hm2 => ?_⟩
  dsimp only; fsteps_straight
  exact hQ m2 (acbAt_pack (fperm% hm2))

theorem acb_onei_wp (Γ : Env)
    (hArbZero : Γ.Has "arb_zero" arbZeroSpec)
    (hArbOne : Γ.Has "arb_one" arbOneSpec) :
    ∀ xs m Q X, acbOneiFullSpec xs m Q X → Func.wp Γ acb_onei.body xs m Q X := by
  rintro ⟨z, ⟨⟩⟩ m Q X ⟨st, R, hwf, hm, hQ⟩
  dsimp only [Func.wp, acb_onei, acb_onei_body]
  have hmu := acbSlot_unpack hm
  refine wp_call_spec hArbZero ?_; dsimp only [vals, Arg.val]
  refine ⟨st, ArbSlot (z + 40#64) ⋆ R, hwf, fperm% hmu, fun m1 hm1 => ?_⟩
  dsimp only; fsteps_straight
  refine wp_call_spec hArbOne ?_; dsimp only [vals, Arg.val]
  refine ⟨st, ArbAt st z (.ball (RatBall.point 0)) ⋆ R, hwf, fperm% hm1, fun m2 hm2 => ?_⟩
  dsimp only; fsteps_straight
  exact hQ m2 (acbAt_pack (fperm% hm2))

theorem acb_indeterminate_wp (Γ : Env)
    (hArbIndet : Γ.Has "arb_indeterminate" arbIndeterminateSpec) :
    ∀ xs m Q X, acbIndeterminateFullSpec xs m Q X →
      Func.wp Γ acb_indeterminate.body xs m Q X := by
  rintro ⟨z, ⟨⟩⟩ m Q X ⟨st, R, hwf, hm, hQ⟩
  dsimp only [Func.wp, acb_indeterminate, acb_indeterminate_body]
  have hmu := acbSlot_unpack hm
  refine wp_call_spec hArbIndet ?_; dsimp only [vals, Arg.val]
  refine ⟨st, ArbSlot (z + 40#64) ⋆ R, hwf, fperm% hmu, fun m1 hm1 => ?_⟩
  dsimp only; fsteps_straight
  refine wp_call_spec hArbIndet ?_; dsimp only [vals, Arg.val]
  refine ⟨st, ArbAt st z .indet ⋆ R, hwf, fperm% hm1, fun m2 hm2 => ?_⟩
  dsimp only; fsteps_straight
  exact hQ m2 (acbAt_pack (fperm% hm2))

/-! ## 6–12. Copy, Embeddings, Rounding, Negation, & Conjugation -/

theorem acb_set_disj_wp (Γ : Env)
    (hArbSet : Γ.Has "arb_set" arbSetDisjSpec) :
    ∀ xs m Q X, acbSetDisjSpec xs m Q X → Func.wp Γ acb_set.body xs m Q X := by
  rintro ⟨res, z, ⟨⟩⟩ m Q X ⟨st, vz, R, hwf, hm, hQ⟩
  dsimp only [Func.wp, acb_set, acb_set_body]
  fsep_apply [acbSlot_unpack, acbAt_unpack] at hm
  refine wp_call_spec hArbSet ?_; dsimp only [vals, Arg.val]
  refine ⟨st, vz.1, ArbSlot (res + 40#64) ⋆ ArbAt st (z + 40#64) vz.2 ⋆ R, hwf,
    fperm% hm, fun m1 hm1 => ?_⟩
  dsimp only; fsteps_straight
  refine wp_call_spec hArbSet ?_; dsimp only [vals, Arg.val]
  refine ⟨st, vz.2, ArbAt st res vz.1 ⋆ ArbAt st z vz.1 ⋆ R, hwf,
    fperm% hm1, fun m2 hm2 => ?_⟩
  dsimp only; fsteps_straight
  fsep_apply [acbAt_pack (p := res), acbAt_pack (p := z)] at hm2
  exact hQ m2 (fperm% hm2)

theorem acb_set_inplace_wp (Γ : Env)
    (hArbSet : Γ.Has "arb_set" arbSetInplaceSpec) :
    ∀ xs m Q X, acbSetInplaceSpec xs m Q X → Func.wp Γ acb_set.body xs m Q X := by
  rintro ⟨res, z, ⟨⟩⟩ m Q X ⟨st, vz, R, rfl, hwf, hm, hQ⟩
  dsimp only [Func.wp, acb_set, acb_set_body]
  have hmu := acbAt_unpack hm
  refine wp_call_spec hArbSet ?_; dsimp only [vals, Arg.val]
  refine ⟨st, vz.1, ArbAt st (res + 40#64) vz.2 ⋆ R, rfl, hwf,
    fperm% hmu, fun m1 hm1 => ?_⟩
  dsimp only; fsteps_straight
  refine wp_call_spec hArbSet ?_; dsimp only [vals, Arg.val]
  refine ⟨st, vz.2, ArbAt st res vz.1 ⋆ R, rfl, hwf,
    fperm% hm1, fun m2 hm2 => ?_⟩
  dsimp only; fsteps_straight
  exact hQ m2 (acbAt_pack (fperm% hm2))

theorem acb_set_wp (Γ : Env)
    (hArbSet : Γ.Has "arb_set" arbSetSpec) :
    ∀ xs m Q X, acbSetFullSpec xs m Q X → Func.wp Γ acb_set.body xs m Q X :=
  Spec.impl_or (acb_set_disj_wp Γ (hArbSet.of_le Spec.le_or_left))
    (acb_set_inplace_wp Γ (hArbSet.of_le Spec.le_or_right))

theorem acb_set_arb_wp (Γ : Env)
    (hArbSet : Γ.Has "arb_set" arbSetDisjSpec)
    (hArbZero : Γ.Has "arb_zero" arbZeroSpec) :
    ∀ xs m Q X, acbSetArbFullSpec xs m Q X → Func.wp Γ acb_set_arb.body xs m Q X := by
  rintro ⟨res, x, ⟨⟩⟩ m Q X ⟨st, vx, R, hwf, hm, hQ⟩
  dsimp only [Func.wp, acb_set_arb, acb_set_arb_body]
  fsep_apply [acbSlot_unpack] at hm
  refine wp_call_spec hArbSet ?_; dsimp only [vals, Arg.val]
  refine ⟨st, vx, ArbSlot (res + 40#64) ⋆ R, hwf, fperm% hm, fun m1 hm1 => ?_⟩
  dsimp only; fsteps_straight
  refine wp_call_spec hArbZero ?_; dsimp only [vals, Arg.val]
  refine ⟨st, ArbAt st res vx ⋆ ArbAt st x vx ⋆ R, hwf, fperm% hm1, fun m2 hm2 => ?_⟩
  dsimp only; fsteps_straight
  fsep_apply [acbAt_pack (p := res)] at hm2
  exact hQ m2 (fperm% hm2)

theorem acb_set_si_wp (Γ : Env)
    (hArbSetSi : Γ.Has "arb_set_si" arbSetSiSpec)
    (hArbZero : Γ.Has "arb_zero" arbZeroSpec) :
    ∀ xs m Q X, acbSetSiFullSpec xs m Q X → Func.wp Γ acb_set_si.body xs m Q X := by
  rintro ⟨pool, res, v, ⟨⟩⟩ m Q X ⟨st, R, hwf, hm, hQ⟩
  dsimp only [Func.wp, acb_set_si, acb_set_si_body]
  fsep_apply [acbSlot_unpack] at hm
  refine wp_call_spec hArbSetSi ?_; dsimp only [vals, Arg.val]
  refine ⟨st, ArbSlot (res + 40#64) ⋆ R, hwf, fperm% hm,
    fun rc st1 m1 hrc hwf1 hExt1 => ?_⟩
  dsimp only
  refine ⟨fun h1 hm1 => ?_, fun h0 hm1 => ?_⟩
  · subst h1; fguard; fsteps_straight
    refine wp_call_spec hArbZero ?_; dsimp only [vals, Arg.val]
    refine ⟨st1, BiPool.At pool st1 ⋆ ArbAt st1 res (.ball (RatBall.point (v.toInt : Rat))) ⋆ R,
      hwf1, fperm% hm1, fun m2 hm2 => ?_⟩
    dsimp only; fsteps_straight
    fsep_apply [acbAt_pack (p := res)] at hm2
    exact (hQ 1#64 st1 m2 (Or.inr rfl) hwf1 hExt1).1 rfl (fperm% hm2)
  · subst h0; fguard; fsteps_straight
    fsep_apply [acbSlot_pack] at hm1
    exact (hQ 0#64 st1 m1 (Or.inl rfl) hwf1 hExt1).2 rfl (fperm% hm1)

theorem acb_set_fmpq_wp (Γ : Env)
    (hArbSetFmpq : Γ.Has "arb_set_fmpq" arbSetFmpqSpec)
    (hArbZero : Γ.Has "arb_zero" arbZeroSpec) :
    ∀ xs m Q X, acbSetFmpqFullSpec xs m Q X → Func.wp Γ acb_set_fmpq.body xs m Q X := by
  rintro ⟨ctx, res, qPtr, prec, ⟨⟩⟩ m Q X
    ⟨pool, scr, cap, st, q, R, hwf, hcap, hpos, hfit, hm, hQ⟩
  dsimp only [Func.wp, acb_set_fmpq, acb_set_fmpq_body]
  fsep_apply [acbSlot_unpack] at hm
  refine wp_call_spec hArbSetFmpq ?_; dsimp only [vals, Arg.val]
  refine ⟨pool, scr, cap, st, q, ArbSlot (res + 40#64) ⋆ R, hwf, hcap, hpos, hfit,
    fperm% hm, fun rc st1 vr m1 hrc hwf1 hExt1 => ?_⟩
  dsimp only
  refine ⟨fun h1 hvr hm1 => ?_, fun h0 hm1 => ?_⟩
  · subst h1; fguard; fsteps_straight
    refine wp_call_spec hArbZero ?_; dsimp only [vals, Arg.val]
    refine ⟨st1, AcbCtxPtrs ctx pool st1 scr cap ⋆ ArbAt st1 res vr ⋆
      BigRat.AtRat st1 qPtr q ⋆ R, hwf1, fperm% hm1, fun m2 hm2 => ?_⟩
    dsimp only; fsteps_straight
    fsep_apply [acbAt_pack (p := res)] at hm2
    exact (hQ 1#64 st1 (vr, .ball (RatBall.point 0)) m2 (Or.inr rfl) hwf1 hExt1).1 rfl
      ⟨hvr, arbVal_contains_zero_point⟩
      (by simp [AcbVal.isReal, ArbVal.isExactZero, RatBall.point]) (fperm% hm2)
  · subst h0; fguard; fsteps_straight
    fsep_apply [acbSlot_pack] at hm1
    exact (hQ 0#64 st1 (.indet, .indet) m1 (Or.inl rfl) hwf1 hExt1).2 rfl (fperm% hm1)

theorem acb_set_round_disj_wp (Γ : Env)
    (hArbRnd : Γ.Has "arb_set_round" (arbUnaryDisjSpec (fun _ => True) id)) :
    ∀ xs m Q X, acbUnaryDisjFullSpec (fun _ => True) id xs m Q X →
      Func.wp Γ acb_set_round.body xs m Q X := by
  rintro ⟨ctx, res, z, prec, ⟨⟩⟩ m Q X
    ⟨pool, scr, cap, st, vz, R, hwf, hcap, hpos, hfit, hm, hQ⟩
  dsimp only [Func.wp, acb_set_round, acb_set_round_body]
  fsep_apply [acbSlot_unpack, acbAt_unpack] at hm
  refine wp_call_spec hArbRnd ?_; dsimp only [vals, Arg.val]
  refine ⟨pool, scr, cap, st, vz.1, ArbSlot (res + 40#64) ⋆ ArbAt st (z + 40#64) vz.2 ⋆ R,
    hwf, hcap, hpos, hfit, fperm% hm, fun rc1 st1 vr1 m1 hrc1 hwf1 hExt1 => ?_⟩
  dsimp only
  refine ⟨fun h1 hvr1 hm1 => ?_, fun h0 hm1 => ?_⟩
  · subst h1; fguard; fsteps_straight
    fsep_apply [ArbAt.mono hExt1] at hm1
    refine wp_call_spec hArbRnd ?_; dsimp only [vals, Arg.val]
    refine ⟨pool, scr, cap, st1, vz.2, ArbAt st1 res vr1 ⋆ ArbAt st1 z vz.1 ⋆ R,
      hwf1, hcap, hpos, hfit, fperm% hm1, fun rc2 st2 vr2 m2 hrc2 hwf2 hExt2 => ?_⟩
    dsimp only
    have hExt02 := PoolState.Extends.trans hExt1 hExt2
    refine ⟨fun h2 hvr2 hm2 => ?_, fun h0 hm2 => ?_⟩
    · subst h2; fguard; fsteps_straight
      fsep_apply! [ArbAt.mono hExt2, acbAt_pack] at hm2
      exact (hQ 1#64 st2 (vr1, vr2) m2 (Or.inr rfl) hwf2 hExt02).1 rfl
        (fun w hw _ => ⟨hvr1 w.1 hw.1 trivial, hvr2 w.2 hw.2 trivial⟩) (fperm% hm2)
    · subst h0; fguard; fsteps_straight
      have hs1 := arbAt_to_slot_sep (fperm% hm2 : (ArbAt st1 res vr1 ⋆ _) m2)
      fsep_apply [ArbAt.mono hExt2, acbSlot_pack, acbAt_pack] at hs1
      exact (hQ 0#64 st2 (.indet, .indet) m2 (Or.inl rfl) hwf2 hExt02).2 rfl (fperm% hs1)
  · subst h0; fguard; fsteps_straight
    fsep_apply [ArbAt.mono hExt1, acbSlot_pack (p := res), acbAt_pack (p := z)] at hm1
    exact (hQ 0#64 st1 (.indet, .indet) m1 (Or.inl rfl) hwf1 hExt1).2 rfl (fperm% hm1)

theorem acb_set_round_inplace_wp (Γ : Env)
    (hArbRnd : Γ.Has "arb_set_round" (arbUnaryInplaceSpec (fun _ => True) id)) :
    ∀ xs m Q X, acbUnaryInplaceFullSpec (fun _ => True) id xs m Q X →
      Func.wp Γ acb_set_round.body xs m Q X := by
  rintro ⟨ctx, res, z, prec, ⟨⟩⟩ m Q X
    ⟨pool, scr, cap, st, vz, R, rfl, hwf, hcap, hpos, hfit, hm, hQ⟩
  dsimp only [Func.wp, acb_set_round, acb_set_round_body]
  fsep_apply [acbAt_unpack] at hm
  refine wp_call_spec hArbRnd ?_; dsimp only [vals, Arg.val]
  refine ⟨pool, scr, cap, st, vz.1, ArbAt st (res + 40#64) vz.2 ⋆ R, rfl,
    hwf, hcap, hpos, hfit, fperm% hm, fun rc1 st1 vr1 m1 hrc1 hwf1 hExt1 => ?_⟩
  dsimp only
  refine ⟨fun h1 hvr1 hm1 => ?_, fun h0 hm1 => ?_⟩
  · subst h1; fguard; fsteps_straight
    fsep_apply [ArbAt.mono hExt1] at hm1
    refine wp_call_spec hArbRnd ?_; dsimp only [vals, Arg.val]
    refine ⟨pool, scr, cap, st1, vz.2, ArbAt st1 res vr1 ⋆ R, rfl,
      hwf1, hcap, hpos, hfit, fperm% hm1, fun rc2 st2 vr2 m2 hrc2 hwf2 hExt2 => ?_⟩
    dsimp only
    have hExt02 := PoolState.Extends.trans hExt1 hExt2
    refine ⟨fun h2 hvr2 hm2 => ?_, fun h0 hm2 => ?_⟩
    · subst h2; fguard; fsteps_straight
      fsep_apply [ArbAt.mono hExt2, acbAt_pack] at hm2
      exact (hQ 1#64 st2 (vr1, vr2) m2 (Or.inr rfl) hwf2 hExt02).1 rfl
        (fun w hw _ => ⟨hvr1 w.1 hw.1 trivial, hvr2 w.2 hw.2 trivial⟩) (fperm% hm2)
    · subst h0; fguard; fsteps_straight
      fsep_apply [arbAt_to_slot_sep, acbSlot_pack] at hm2
      exact (hQ 0#64 st2 (.indet, .indet) m2 (Or.inl rfl) hwf2 hExt02).2 rfl (fperm% hm2)
  · subst h0; fguard; fsteps_straight
    fsep_apply [arbAt_to_slot_sep, acbSlot_pack (p := res)] at hm1
    exact (hQ 0#64 st1 (.indet, .indet) m1 (Or.inl rfl) hwf1 hExt1).2 rfl (fperm% hm1)

theorem acb_set_round_wp (Γ : Env)
    (hArbRnd : Γ.Has "arb_set_round" arbSetRoundSpec) :
    ∀ xs m Q X, acbSetRoundFullSpec xs m Q X → Func.wp Γ acb_set_round.body xs m Q X :=
  Spec.impl_or (acb_set_round_disj_wp Γ (hArbRnd.of_le Spec.le_or_left))
    (acb_set_round_inplace_wp Γ (hArbRnd.of_le Spec.le_or_right))

theorem acb_neg_disj_wp (Γ : Env)
    (hArbNeg : Γ.Has "arb_neg" arbNegDisjSpec) :
    ∀ xs m Q X, acbNegDisjSpec xs m Q X → Func.wp Γ acb_neg.body xs m Q X := by
  rintro ⟨pool, res, z, ⟨⟩⟩ m Q X ⟨st, vz, R, hwf, hm, hQ⟩
  dsimp only [Func.wp, acb_neg, acb_neg_body]
  fsep_apply [acbSlot_unpack, acbAt_unpack] at hm
  refine wp_call_spec hArbNeg ?_; dsimp only [vals, Arg.val]
  refine ⟨st, vz.1, ArbSlot (res + 40#64) ⋆ ArbAt st (z + 40#64) vz.2 ⋆ R, hwf,
    fperm% hm, fun rc1 st1 vr1 m1 hrc1 hwf1 hExt1 => ?_⟩
  dsimp only
  refine ⟨fun h1 ⟨heq1, hvr1⟩ hm1 => ?_, fun h0 hm1 => ?_⟩
  · subst h1; fguard; fsteps_straight
    fsep_apply [ArbAt.mono hExt1] at hm1
    refine wp_call_spec hArbNeg ?_; dsimp only [vals, Arg.val]
    refine ⟨st1, vz.2, ArbAt st1 res vr1 ⋆ ArbAt st1 z vz.1 ⋆ R, hwf1,
      fperm% hm1, fun rc2 st2 vr2 m2 hrc2 hwf2 hExt2 => ?_⟩
    dsimp only
    have hExt02 := PoolState.Extends.trans hExt1 hExt2
    refine ⟨fun h2 ⟨heq2, hvr2⟩ hm2 => ?_, fun h0 hm2 => ?_⟩
    · subst h2; fguard; fsteps_straight
      fsep_apply! [ArbAt.mono hExt2, acbAt_pack] at hm2
      exact (hQ 1#64 st2 (vr1, vr2) m2 (Or.inr rfl) hwf2 hExt02).1 rfl (Prod.ext heq1 heq2)
        (fun w hw => ⟨hvr1 w.1 hw.1, hvr2 w.2 hw.2⟩) (fperm% hm2)
    · subst h0; fguard; fsteps_straight
      have hs1 := arbAt_to_slot_sep (fperm% hm2 : (ArbAt st1 res vr1 ⋆ _) m2)
      fsep_apply [ArbAt.mono hExt2, acbSlot_pack, acbAt_pack] at hs1
      exact (hQ 0#64 st2 (.indet, .indet) m2 (Or.inl rfl) hwf2 hExt02).2 rfl (fperm% hs1)
  · subst h0; fguard; fsteps_straight
    fsep_apply [ArbAt.mono hExt1, acbSlot_pack (p := res), acbAt_pack (p := z)] at hm1
    exact (hQ 0#64 st1 (.indet, .indet) m1 (Or.inl rfl) hwf1 hExt1).2 rfl (fperm% hm1)

theorem acb_neg_inplace_wp (Γ : Env)
    (hArbNeg : Γ.Has "arb_neg" arbNegInplaceSpec) :
    ∀ xs m Q X, acbNegInplaceSpec xs m Q X → Func.wp Γ acb_neg.body xs m Q X := by
  rintro ⟨pool, res, z, ⟨⟩⟩ m Q X ⟨st, vz, R, rfl, hwf, hm, hQ⟩
  dsimp only [Func.wp, acb_neg, acb_neg_body]
  fsep_apply [acbAt_unpack] at hm
  refine wp_call_spec hArbNeg ?_; dsimp only [vals, Arg.val]
  refine ⟨st, vz.1, ArbAt st (res + 40#64) vz.2 ⋆ R, rfl, hwf,
    fperm% hm, fun rc1 st1 vr1 m1 hrc1 hwf1 hExt1 => ?_⟩
  dsimp only
  refine ⟨fun h1 ⟨heq1, hvr1⟩ hm1 => ?_, fun h0 hm1 => ?_⟩
  · subst h1; fguard; fsteps_straight
    fsep_apply [ArbAt.mono hExt1] at hm1
    refine wp_call_spec hArbNeg ?_; dsimp only [vals, Arg.val]
    refine ⟨st1, vz.2, ArbAt st1 res vr1 ⋆ R, rfl, hwf1,
      fperm% hm1, fun rc2 st2 vr2 m2 hrc2 hwf2 hExt2 => ?_⟩
    dsimp only
    have hExt02 := PoolState.Extends.trans hExt1 hExt2
    refine ⟨fun h2 ⟨heq2, hvr2⟩ hm2 => ?_, fun h0 hm2 => ?_⟩
    · subst h2; fguard; fsteps_straight
      fsep_apply [ArbAt.mono hExt2, acbAt_pack] at hm2
      exact (hQ 1#64 st2 (vr1, vr2) m2 (Or.inr rfl) hwf2 hExt02).1 rfl (Prod.ext heq1 heq2)
        (fun w hw => ⟨hvr1 w.1 hw.1, hvr2 w.2 hw.2⟩) (fperm% hm2)
    · subst h0; fguard; fsteps_straight
      fsep_apply [arbAt_to_slot_sep, acbSlot_pack] at hm2
      exact (hQ 0#64 st2 (.indet, .indet) m2 (Or.inl rfl) hwf2 hExt02).2 rfl (fperm% hm2)
  · subst h0; fguard; fsteps_straight
    fsep_apply [arbAt_to_slot_sep, acbSlot_pack (p := res)] at hm1
    exact (hQ 0#64 st1 (.indet, .indet) m1 (Or.inl rfl) hwf1 hExt1).2 rfl (fperm% hm1)

theorem acb_neg_wp (Γ : Env)
    (hArbNeg : Γ.Has "arb_neg" arbNegSpec) :
    ∀ xs m Q X, acbNegFullSpec xs m Q X → Func.wp Γ acb_neg.body xs m Q X :=
  Spec.impl_or (acb_neg_disj_wp Γ (hArbNeg.of_le Spec.le_or_left))
    (acb_neg_inplace_wp Γ (hArbNeg.of_le Spec.le_or_right))

theorem acb_conj_disj_wp (Γ : Env)
    (hArbSet : Γ.Has "arb_set" arbSetDisjSpec)
    (hArbNeg : Γ.Has "arb_neg" arbNegDisjSpec) :
    ∀ xs m Q X, acbConjDisjSpec xs m Q X → Func.wp Γ acb_conj.body xs m Q X := by
  rintro ⟨pool, res, z, ⟨⟩⟩ m Q X ⟨st, vz, R, hwf, hm, hQ⟩
  dsimp only [Func.wp, acb_conj, acb_conj_body]
  fsep_apply [acbSlot_unpack, acbAt_unpack] at hm
  refine wp_call_spec hArbSet ?_; dsimp only [vals, Arg.val]
  refine ⟨st, vz.1, BiPool.At pool st ⋆ ArbSlot (res + 40#64) ⋆ ArbAt st (z + 40#64) vz.2 ⋆ R,
    hwf, fperm% hm, fun m1 hm1 => ?_⟩
  dsimp only; fsteps_straight
  refine wp_call_spec hArbNeg ?_; dsimp only [vals, Arg.val]
  refine ⟨st, vz.2, ArbAt st res vz.1 ⋆ ArbAt st z vz.1 ⋆ R, hwf,
    fperm% hm1, fun rc st1 vr2 m2 hrc hwf1 hExt1 => ?_⟩
  dsimp only
  refine ⟨fun h1 ⟨heq2, hvr2⟩ hm2 => ?_, fun h0 hm2 => ?_⟩
  · subst h1; fsteps_straight
    fsep_apply! [ArbAt.mono hExt1, acbAt_pack] at hm2
    exact (hQ 1#64 st1 (vz.1, vr2) m2 (Or.inr rfl) hwf1 hExt1).1 rfl (Prod.ext rfl heq2)
      (fun w hw => ⟨hw.1, hvr2 w.2 hw.2⟩) (fperm% hm2)
  · subst h0; fsteps_straight
    have hs1 := arbAt_to_slot_sep (fperm% hm2 : (ArbAt st res vz.1 ⋆ _) m2)
    fsep_apply [ArbAt.mono hExt1, acbSlot_pack, acbAt_pack] at hs1
    exact (hQ 0#64 st1 (.indet, .indet) m2 (Or.inl rfl) hwf1 hExt1).2 rfl (fperm% hs1)

theorem acb_conj_inplace_wp (Γ : Env)
    (hArbSet : Γ.Has "arb_set" arbSetInplaceSpec)
    (hArbNeg : Γ.Has "arb_neg" arbNegInplaceSpec) :
    ∀ xs m Q X, acbConjInplaceSpec xs m Q X → Func.wp Γ acb_conj.body xs m Q X := by
  rintro ⟨pool, res, z, ⟨⟩⟩ m Q X ⟨st, vz, R, rfl, hwf, hm, hQ⟩
  dsimp only [Func.wp, acb_conj, acb_conj_body]
  fsep_apply [acbAt_unpack] at hm
  refine wp_call_spec hArbSet ?_; dsimp only [vals, Arg.val]
  refine ⟨st, vz.1, BiPool.At pool st ⋆ ArbAt st (res + 40#64) vz.2 ⋆ R, rfl,
    hwf, fperm% hm, fun m1 hm1 => ?_⟩
  dsimp only; fsteps_straight
  refine wp_call_spec hArbNeg ?_; dsimp only [vals, Arg.val]
  refine ⟨st, vz.2, ArbAt st res vz.1 ⋆ R, rfl, hwf,
    fperm% hm1, fun rc st1 vr2 m2 hrc hwf1 hExt1 => ?_⟩
  dsimp only
  refine ⟨fun h1 ⟨heq2, hvr2⟩ hm2 => ?_, fun h0 hm2 => ?_⟩
  · subst h1; fsteps_straight
    fsep_apply [ArbAt.mono hExt1, acbAt_pack] at hm2
    exact (hQ 1#64 st1 (vz.1, vr2) m2 (Or.inr rfl) hwf1 hExt1).1 rfl (Prod.ext rfl heq2)
      (fun w hw => ⟨hw.1, hvr2 w.2 hw.2⟩) (fperm% hm2)
  · subst h0; fsteps_straight
    fsep_apply [arbAt_to_slot_sep, acbSlot_pack] at hm2
    exact (hQ 0#64 st1 (.indet, .indet) m2 (Or.inl rfl) hwf1 hExt1).2 rfl (fperm% hm2)

theorem acb_conj_wp (Γ : Env)
    (hArbSet : Γ.Has "arb_set" arbSetSpec)
    (hArbNeg : Γ.Has "arb_neg" arbNegSpec) :
    ∀ xs m Q X, acbConjFullSpec xs m Q X → Func.wp Γ acb_conj.body xs m Q X :=
  Spec.impl_or
    (acb_conj_disj_wp Γ (hArbSet.of_le Spec.le_or_left) (hArbNeg.of_le Spec.le_or_left))
    (acb_conj_inplace_wp Γ (hArbSet.of_le Spec.le_or_right) (hArbNeg.of_le Spec.le_or_right))

/-! ## 13–16. Predicates (`acb_contains_zero`, `acb_is_zero`, `acb_overlaps`, `acb_is_real`) -/

theorem acb_contains_zero_wp (Γ : Env)
    (hArbCz : Γ.Has "arb_contains_zero" arbContainsZeroSpec) :
    ∀ xs m Q X, acbContainsZeroFullSpec xs m Q X →
      Func.wp Γ acb_contains_zero.body xs m Q X := by
  rintro ⟨pool, z, ⟨⟩⟩ m Q X ⟨st, vz, R, hwf, hm, hQ⟩
  dsimp only [Func.wp, acb_contains_zero, acb_contains_zero_body]
  fsep_apply [acbAt_unpack] at hm
  fjoin_vars (inv := fun rc m1 => m = m1 ∧ (rc = 0#64 ∨ rc = 1#64) ∧
      (rc = 0#64 → ¬ vz.contains (0, 0)))
  · rintro ⟨rfl, hrc, hnz⟩; fsteps_straight; exact hQ rc hrc hnz
  · refine wp_call_spec hArbCz ?_; dsimp only [vals, Arg.val]
    refine ⟨st, vz.1, ArbAt st (z + 40#64) vz.2 ⋆ R, hwf, fperm% hm, fun r1 hr1 h1z => ?_⟩
    dsimp only
    fbranch h1nz h1eq
    · fsteps_straight
      refine wp_call_spec hArbCz ?_; dsimp only [vals, Arg.val]
      refine ⟨st, vz.2, ArbAt st z vz.1 ⋆ R, hwf, fperm% hm, fun r2 hr2 h2z => ?_⟩
      dsimp only
      fbranch h2nz h2eq
      · fsteps_straight; exact hJ 1#64 m ⟨rfl, Or.inr rfl, fun h => absurd h (by decide)⟩
      · fsteps_straight
        exact hJ 0#64 m
          ⟨rfl, Or.inl rfl, fun _ => acbVal_not_contains_zero_of_part (Or.inr (h2z h2eq))⟩
    · fsteps_straight
      exact hJ 0#64 m
        ⟨rfl, Or.inl rfl, fun _ => acbVal_not_contains_zero_of_part (Or.inl (h1z h1eq))⟩

theorem acb_is_zero_wp (Γ : Env)
    (hArbZero : Γ.Has "arb_is_zero" arbIsZeroSpec) :
    ∀ xs m Q X, acbIsZeroFullSpec xs m Q X → Func.wp Γ acb_is_zero.body xs m Q X := by
  rintro ⟨z, ⟨⟩⟩ m Q X ⟨st, vz, R, hwf, hm, hQ⟩
  dsimp only [Func.wp, acb_is_zero, acb_is_zero_body]
  have hmu := acbAt_unpack hm
  fjoin_vars (inv := fun rc m1 => m = m1 ∧ rc = if vz.isExactZero then 1#64 else 0#64)
  · rintro ⟨rfl, rfl⟩; fsteps_straight; exact hQ
  · refine wp_call_spec hArbZero ?_; dsimp only [vals, Arg.val]
    refine ⟨st, vz.1, ArbAt st (z + 40#64) vz.2 ⋆ R, hwf, fperm% hmu, ?_⟩
    dsimp only
    fbranch h1nz h1z
    · have hz1 : vz.1.isExactZero = true := by
        cases h : vz.1.isExactZero
        · simp only [h, Bool.false_eq_true, ↓reduceIte] at h1nz; exact absurd rfl h1nz
        · rfl
      fsteps_straight
      refine wp_call_spec hArbZero ?_; dsimp only [vals, Arg.val]
      refine ⟨st, vz.2, ArbAt st z vz.1 ⋆ R, hwf, fperm% hmu, ?_⟩
      dsimp only
      fbranch h2nz h2z
      · have hz2 : vz.2.isExactZero = true := by
          cases h : vz.2.isExactZero
          · simp only [h, Bool.false_eq_true, ↓reduceIte] at h2nz; exact absurd rfl h2nz
          · rfl
        fsteps_straight; exact hJ 1#64 m ⟨rfl, by simp [AcbVal.isExactZero, hz1, hz2]⟩
      · have hz2 : vz.2.isExactZero = false := by
          cases h : vz.2.isExactZero
          · rfl
          · simp only [h, ↓reduceIte] at h2z; exact absurd h2z (by decide)
        fsteps_straight; exact hJ 0#64 m ⟨rfl, by simp [AcbVal.isExactZero, hz1, hz2]⟩
    · have hz1 : vz.1.isExactZero = false := by
        cases h : vz.1.isExactZero
        · rfl
        · simp only [h, ↓reduceIte] at h1z; exact absurd h1z (by decide)
      fsteps_straight; exact hJ 0#64 m ⟨rfl, by simp [AcbVal.isExactZero, hz1]⟩

theorem acb_overlaps_disj_wp (Γ : Env)
    (hArbOv : Γ.Has "arb_overlaps" arbOverlapsDisjSpec) :
    ∀ xs m Q X, acbOverlapsDisjSpec xs m Q X → Func.wp Γ acb_overlaps.body xs m Q X := by
  rintro ⟨ctx, x, y, ⟨⟩⟩ m Q X
    ⟨pool, scr, cap, st, vx, vy, R, hwf, hcap, hpos, hfit, hm, hQ⟩
  dsimp only [Func.wp, acb_overlaps, acb_overlaps_body]
  fsep_apply! [acbAt_unpack] at hm
  fjoin_vars (inv := fun rc mF => ∃ stF : PoolState, stF.Wf ∧ st.Extends stF ∧
      (rc = 0#64 ∨ rc = 1#64) ∧
      (rc = 0#64 → ∀ w : CComplex, ¬ (vx.contains w ∧ vy.contains w)) ∧
      (AcbCtxPtrs ctx pool stF scr cap ⋆ AcbAt stF x vx ⋆ AcbAt stF y vy ⋆ R) mF)
  · rintro ⟨stF, hwfF, hExtF, hrc, hdisj, hmF⟩; fsteps_straight
    exact hQ rc stF mF hrc hwfF hExtF hdisj hmF
  · refine wp_call_spec hArbOv ?_; dsimp only [vals, Arg.val]
    refine ⟨pool, scr, cap, st, vx.1, vy.1, ArbAt st (x + 40#64) vx.2 ⋆
      ArbAt st (y + 40#64) vy.2 ⋆ R, hwf, hcap, hpos, hfit, fperm% hm,
      fun r1 st1 m1 hr1 hwf1 hExt1 hdisj1 hm1 => ?_⟩
    dsimp only
    fsep_apply! [ArbAt.mono hExt1] at hm1
    fbranch h1nz h1z
    · fsteps_straight
      refine wp_call_spec hArbOv ?_; dsimp only [vals, Arg.val]
      refine ⟨pool, scr, cap, st1, vx.2, vy.2, ArbAt st1 x vx.1 ⋆ ArbAt st1 y vy.1 ⋆ R,
        hwf1, hcap, hpos, hfit, fperm% hm1,
        fun r2 st2 m2 hr2 hwf2 hExt2 hdisj2 hm2 => ?_⟩
      dsimp only
      have hExt02 := PoolState.Extends.trans hExt1 hExt2
      fsep_apply! [ArbAt.mono hExt2, acbAt_pack] at hm2
      fbranch h2nz h2z
      · fsteps_straight
        exact hJ 1#64 m2 ⟨st2, hwf2, hExt02, Or.inr rfl,
          fun h => absurd h (by decide), fperm% hm2⟩
      · fsteps_straight
        exact hJ 0#64 m2 ⟨st2, hwf2, hExt02, Or.inl rfl,
          fun _ => acbVal_disjoint_of_part (Or.inr (hdisj2 h2z)), fperm% hm2⟩
    · fsteps_straight
      fsep_apply [acbAt_pack (p := x), acbAt_pack (p := y)] at hm1
      exact hJ 0#64 m1 ⟨st1, hwf1, hExt1, Or.inl rfl,
        fun _ => acbVal_disjoint_of_part (Or.inl (hdisj1 h1z)), fperm% hm1⟩

theorem acb_overlaps_eq_wp (Γ : Env)
    (hArbOv : Γ.Has "arb_overlaps" arbOverlapsEqSpec) :
    ∀ xs m Q X, acbOverlapsEqSpec xs m Q X → Func.wp Γ acb_overlaps.body xs m Q X := by
  rintro ⟨ctx, x, y, ⟨⟩⟩ m Q X
    ⟨pool, scr, cap, st, vx, R, rfl, hwf, hcap, hpos, hfit, hm, hQ⟩
  dsimp only [Func.wp, acb_overlaps, acb_overlaps_body]
  fsep_apply [acbAt_unpack] at hm
  fjoin_vars (inv := fun rc mF => ∃ stF : PoolState, stF.Wf ∧ st.Extends stF ∧
      (rc = 0#64 ∨ rc = 1#64) ∧
      (rc = 0#64 → ∀ w : CComplex, ¬ vx.contains w) ∧
      (AcbCtxPtrs ctx pool stF scr cap ⋆ AcbAt stF x vx ⋆ R) mF)
  · rintro ⟨stF, hwfF, hExtF, hrc, hdisj, hmF⟩; fsteps_straight
    exact hQ rc stF mF hrc hwfF hExtF hdisj hmF
  · refine wp_call_spec hArbOv ?_; dsimp only [vals, Arg.val]
    refine ⟨pool, scr, cap, st, vx.1, ArbAt st (x + 40#64) vx.2 ⋆ R, rfl,
      hwf, hcap, hpos, hfit, fperm% hm,
      fun r1 st1 m1 hr1 hwf1 hExt1 hdisj1 hm1 => ?_⟩
    dsimp only
    fsep_apply [ArbAt.mono hExt1] at hm1
    fbranch h1nz h1z
    · fsteps_straight
      refine wp_call_spec hArbOv ?_; dsimp only [vals, Arg.val]
      refine ⟨pool, scr, cap, st1, vx.2, ArbAt st1 x vx.1 ⋆ R, rfl,
        hwf1, hcap, hpos, hfit, fperm% hm1,
        fun r2 st2 m2 hr2 hwf2 hExt2 hdisj2 hm2 => ?_⟩
      dsimp only
      have hExt02 := PoolState.Extends.trans hExt1 hExt2
      fsep_apply [ArbAt.mono hExt2, acbAt_pack] at hm2
      fbranch h2nz h2z
      · fsteps_straight
        exact hJ 1#64 m2 ⟨st2, hwf2, hExt02, Or.inr rfl,
          fun h => absurd h (by decide), fperm% hm2⟩
      · fsteps_straight
        exact hJ 0#64 m2 ⟨st2, hwf2, hExt02, Or.inl rfl,
          fun _ w hw => hdisj2 h2z w.2 hw.2, fperm% hm2⟩
    · fsteps_straight
      fsep_apply [acbAt_pack (p := x)] at hm1
      exact hJ 0#64 m1 ⟨st1, hwf1, hExt1, Or.inl rfl,
        fun _ w hw => hdisj1 h1z w.1 hw.1, fperm% hm1⟩

theorem acb_overlaps_wp (Γ : Env)
    (hArbOv : Γ.Has "arb_overlaps" arbOverlapsSpec) :
    ∀ xs m Q X, acbOverlapsFullSpec xs m Q X → Func.wp Γ acb_overlaps.body xs m Q X :=
  Spec.impl_or (acb_overlaps_disj_wp Γ (hArbOv.of_le Spec.le_or_left))
    (acb_overlaps_eq_wp Γ (hArbOv.of_le Spec.le_or_right))

theorem acb_is_real_wp (Γ : Env)
    (hArbZero : Γ.Has "arb_is_zero" arbIsZeroSpec) :
    ∀ xs m Q X, acbIsRealFullSpec xs m Q X → Func.wp Γ acb_is_real.body xs m Q X := by
  rintro ⟨z, ⟨⟩⟩ m Q X ⟨st, vz, R, hwf, hm, hQ⟩
  dsimp only [Func.wp, acb_is_real, acb_is_real_body]
  have hmu := acbAt_unpack hm
  fsteps_straight
  refine wp_call_spec hArbZero ?_; dsimp only [vals, Arg.val]
  refine ⟨st, vz.2, ArbAt st z vz.1 ⋆ R, hwf, fperm% hmu, ?_⟩
  dsimp only; fsteps_straight; exact hQ

end

end LeanQbe.T.Examples.Flint.Proofs
