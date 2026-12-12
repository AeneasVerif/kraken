/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Src.Arb
public import LeanQbe.T.Examples.Flint.Spec.BigNumOom
public import LeanQbe.T.Examples.Flint.Spec.Mag
public import LeanQbe.T.Examples.Flint.Spec.ArfOom
public import LeanQbe.T.Examples.Flint.Spec.ArbFull
import LeanQbe.T.Examples.Flint.Proofs.BigNumOom
import LeanQbe.T.Examples.Flint.Proofs.Mag
import LeanQbe.T.Examples.Flint.Proofs.ArfOom
import LeanQbe.T.Examples.Flint.Proofs.ArbCore
import LeanQbe.T.Examples.Flint.Proofs.ArbArith
import LeanQbe.T.Examples.Flint.Proofs.ArbTransAtan
import LeanQbe.T.Examples.Flint.Proofs.ArbTransLog
import LeanQbe.T.Examples.Flint.Proofs.ArbTrans
import LeanQbe.T.Examples.Flint.Proofs.ArbTransTrig
import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-!
# Closed Whole-Module FrameCalc Proof for FLINT / Arb `arb` (`150` Fns) (`Proofs/ArbModule.lean`)

Assembles all `44` `arb_*` FrameCalc WP proofs (`ArbCore`, `ArbArith`, `ArbTransAtan`,
`ArbTransLog`, `ArbTrans`, `ArbTransTrig`) together with `bigNumOomSegCert` (`44` fns),
`flintMagSegCert_pub` (`30` fns), and `flintArfOomSegCert` (`32` fns) into:
* `flintArbSegCert : SegCert (bigNumOomSpecs ++ flintMagSpecs ++ flintArfOomSpecs)`
  `flintArb_fns flintArbFullSpecs`
* `flintArbMod_ok : ModuleOk flintArbFullEnv flintArbMod` (`150` fns, `0` externs, `0` exits)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Flint.Proofs

open LeanQbe.T
open LeanQbe.T.Std.BigNum
open LeanQbe.T.Std.BigNum.Src.BigRat
open LeanQbe.T.Std.BigNum.Proofs
open LeanQbe.T.Examples.Flint.Src.Mag
open LeanQbe.T.Examples.Flint.Src.Arf
open LeanQbe.T.Examples.Flint.Src.Arb
open LeanQbe.T.Examples.Flint.Spec

public section

theorem flintArb_allFns_wf : AllFns Fn.Wf flintArb_fns := by
  simp only [AllFns, flintArb_fns]
  exact ⟨arb_is_finite_wf, arb_zero_wf, arb_one_wf, arb_indeterminate_wf, arb_set_wf,
    arb_set_si_wf, arb_set_fmpz_wf, arb_set_fmpq_wf, arb_set_round_wf, arb_neg_wf, arb_abs_wf,
    arb_add_error_mag_wf, arb_contains_zero_wf, arb_is_zero_wf, arb_is_nonzero_wf,
    arb_is_positive_wf, arb_is_negative_wf, arb_mul_2exp_si_wf, arb_add_wf, arb_sub_wf,
    arb_cmp_prec_wf, arb_overlaps_wf, arb_gt_wf, arb_lt_wf, arb_get_unique_fmpz_wf, arb_mul_wf,
    arb_sqr_wf, arb_mul_si_wf, arb_div_wf, arb_div_si_wf, arb_inv_wf, arb_sqrt_wf, arb_pow_ui_wf,
    arb_hypot_wf, arb_atan_small_wf, arb_atan_wf, arb_const_pi_wf, arb_atanh_small_wf,
    arb_const_log2_wf, arb_mag_expm1_upper_wf, arb_exp_wf, arb_log_wf, arb_sin_cos_wf,
    arb_atanh_wf, trivial⟩

theorem flintArbMod_allFns_wf : AllFns Fn.Wf flintArbMod.fns :=
  AllFns.append
    (AllFns.append (AllFns.append bigNumMod_allFns_wf flintMag_allFns_wf_pub)
      flintArf_allFns_wf_pub)
    flintArb_allFns_wf

private theorem flintMagSpecs_sigs_loc :
    flintMagSpecs.map SpecEntry.sig = flintMag_fns.map Fn.sig := rfl

private theorem flintArfOomSpecs_sigs_loc :
    flintArfOomSpecs.map SpecEntry.sig = flintArf_fns.map Fn.sig := rfl

theorem flintArbFullSpecs_sigs :
    flintArbFullSpecs.map SpecEntry.sig = flintArb_fns.map Fn.sig := rfl

theorem flintArbMod_sigs :
    (bigNumOomSpecs ++ flintMagSpecs ++ flintArfOomSpecs ++ flintArbFullSpecs).map SpecEntry.sig =
      flintArbMod.fns.map Fn.sig := by
  simp only [flintArbMod, List.map_append, bigNumOomSpecs_sigs, flintMagSpecs_sigs_loc,
    flintArfOomSpecs_sigs_loc, flintArbFullSpecs_sigs]

theorem flintArbMod_checkAcyclicTrie : flintArbMod.checkAcyclicTrie = true := by
  decide +kernel

/-- Reusable `Γ`-parametric segment certificate for all `44` FLINT / Arb `arb` C0 functions over
`bigNumOomSpecs ++ flintMagSpecs ++ flintArfOomSpecs`. -/
theorem flintArbSegCert :
    SegCert (bigNumOomSpecs ++ flintMagSpecs ++ flintArfOomSpecs)
      flintArb_fns flintArbFullSpecs := by
  intro Γ hDeps hOwn
  have hBn : Γ.Sat bigNumOomSpecs :=
    fun e he => hDeps e (List.mem_append_left _ (List.mem_append_left _ he))
  have hMag : Γ.Sat flintMagSpecs :=
    fun e he => hDeps e (List.mem_append_left _ (List.mem_append_right _ he))
  have hArf : Γ.Sat flintArfOomSpecs :=
    fun e he => hDeps e (List.mem_append_right _ he)
  -- BigNum OOM dependencies
  have hBiFromI64 := has_bi_from_i64_oom hBn
  have hBiSub := has_bi_sub_oom hBn
  -- Mag dependencies
  have hMagZero : Γ.Has "mag_zero" magZeroSpec :=
    hMag.has (e := ⟨"mag_zero", [i64], [], magZeroSpec, true⟩)
      (by simp [flintMagSpecs]) (by xfree)
  have hMagOne : Γ.Has "mag_one" magOneSpec :=
    hMag.has (e := ⟨"mag_one", [i64], [], magOneSpec, true⟩)
      (by simp [flintMagSpecs]) (by xfree)
  have hMagInf : Γ.Has "mag_inf" magInfSpec :=
    hMag.has (e := ⟨"mag_inf", [i64], [], magInfSpec, true⟩)
      (by simp [flintMagSpecs]) (by xfree)
  have hMagIsZero : Γ.Has "mag_is_zero" magIsZeroSpec :=
    hMag.has (e := ⟨"mag_is_zero", [i64], [i64], magIsZeroSpec, true⟩)
      (by simp [flintMagSpecs]) (by xfree)
  have hMagFin : Γ.Has "mag_is_finite" magIsFiniteSpec :=
    hMag.has (e := ⟨"mag_is_finite", [i64], [i64], magIsFiniteSpec, true⟩)
      (by simp [flintMagSpecs]) (by xfree)
  have hMagSet : Γ.Has "mag_set" magSetSpec :=
    hMag.has (e := ⟨"mag_set", [i64, i64], [], magSetSpec, true⟩)
      (by simp [flintMagSpecs]) (by xfree)
  have hMagSetUi : Γ.Has "mag_set_ui" magSetUiSpec :=
    hMag.has (e := ⟨"mag_set_ui", [i64, i64], [], magSetUiSpec, true⟩)
      (by simp [flintMagSpecs]) (by xfree)
  have hMagUiLo : Γ.Has "mag_set_ui_lower" magSetUiLowerSpec :=
    hMag.has (e := ⟨"mag_set_ui_lower", [i64, i64], [], magSetUiLowerSpec, true⟩)
      (by simp [flintMagSpecs]) (by xfree)
  have hMagMul2 : Γ.Has "mag_mul_2exp_si" magMul2ExpSiSpec :=
    hMag.has (e := ⟨"mag_mul_2exp_si", [i64, i64, i64], [], magMul2ExpSiSpec, true⟩)
      (by simp [flintMagSpecs]) (by xfree)
  have hMagAdd : Γ.Has "mag_add" magAddSpec :=
    hMag.has (e := ⟨"mag_add", [i64, i64, i64], [], magAddSpec, true⟩)
      (by simp [flintMagSpecs]) (by xfree)
  have hMagSubLo : Γ.Has "mag_sub_lower" magSubLowerSpec :=
    hMag.has (e := ⟨"mag_sub_lower", [i64, i64, i64], [], magSubLowerSpec, true⟩)
      (by simp [flintMagSpecs]) (by xfree)
  have hMagMul : Γ.Has "mag_mul" magMulSpec :=
    hMag.has (e := ⟨"mag_mul", [i64, i64, i64], [], magMulSpec, true⟩)
      (by simp [flintMagSpecs]) (by xfree)
  have hMagDiv : Γ.Has "mag_div" magDivSpec :=
    hMag.has (e := ⟨"mag_div", [i64, i64, i64], [], magDivSpec, true⟩)
      (by simp [flintMagSpecs]) (by xfree)
  have hMagSqrt : Γ.Has "mag_sqrt" magSqrtSpec :=
    hMag.has (e := ⟨"mag_sqrt", [i64, i64], [], magSqrtSpec, true⟩)
      (by simp [flintMagSpecs]) (by xfree)
  have hMagPowUi : Γ.Has "mag_pow_ui" magPowUiSpec :=
    hMag.has (e := ⟨"mag_pow_ui", [i64, i64, i64], [], magPowUiSpec, true⟩)
      (by simp [flintMagSpecs]) (by xfree)
  have hMagGeom : Γ.Has "mag_geom_series" magGeomSeriesSpec :=
    hMag.has (e := ⟨"mag_geom_series", [i64, i64, i64], [], magGeomSeriesSpec, true⟩)
      (by simp [flintMagSpecs]) (by xfree)
  -- ArfOom dependencies
  have hAlloc := has_arb_ctx_alloc hArf
  have hBitlen := has_arf_bi_bitlen hArf
  have hTop64 := has_arf_bi_top64 hArf
  have hShl := has_arf_bi_shl_oom hArf
  have hShr := has_arf_bi_shr_rnd_oom hArf
  have hArfZero := has_arf_zero hArf
  have hArfOne := has_arf_one hArf
  have hArfNan := has_arf_nan hArf
  have hArfIsZero := has_arf_is_zero_reads hArf
  have hArfFin := has_arf_is_finite_reads hArf
  have hArfSgn := has_arf_sgn_reads hArf
  have hArfSet := has_arf_set_alias hArf
  have hArfNeg := has_arf_neg_oom hArf
  have hArfAbs := has_arf_abs_oom hArf
  have hArfSetSi := has_arf_set_si_oom hArf
  have hArfSetFmpz := has_arf_set_fmpz hArf
  have hArfRnd := has_arf_set_round_fmpz_err_oom hArf
  have hArfGetMag := has_arf_get_mag_reads hArf
  have hArfGetMagLo := has_arf_get_mag_lower_reads hArf
  have hArfCmpAbs := has_arf_cmp_abs_mag_reads hArf
  have hArfFloor := has_arf_get_si_floor_oom hArf
  have hArfAdd := has_arf_add_err_oom hArf
  have hArfSub := has_arf_sub_err_oom hArf
  have hArfMul := has_arf_mul_err_oom hArf
  have hArfDiv := has_arf_div_err_oom hArf
  have hArfFmpq := has_arf_set_fmpq_err_oom hArf
  have hArfSqrt := has_arf_sqrt_err_oom hArf
  -- Internal `arb` dependencies
  have hFin := has_arb_is_finite hOwn
  have hZero := has_arb_zero hOwn
  have hOne := has_arb_one hOwn
  have hIndet := has_arb_indeterminate hOwn
  have hSet := has_arb_set hOwn
  have hSetSi := has_arb_set_si hOwn
  have hSetRnd := has_arb_set_round hOwn
  have hNeg := has_arb_neg hOwn
  have hCz := has_arb_contains_zero hOwn
  have hIsZero := has_arb_is_zero hOwn
  have hPos := has_arb_is_positive hOwn
  have hMul2 := has_arb_mul_2exp_si hOwn
  have hAdd := has_arb_add hOwn
  have hSub := has_arb_sub hOwn
  have hCmpPrec := has_arb_cmp_prec hOwn
  have hGt := has_arb_gt hOwn
  have hMul := has_arb_mul hOwn
  have hSqr := has_arb_sqr hOwn
  have hMulSi := has_arb_mul_si hOwn
  have hDiv := has_arb_div hOwn
  have hDivSi := has_arb_div_si hOwn
  have hSqrt := has_arb_sqrt hOwn
  have hAtanSmall := has_arb_atan_small hOwn
  have hPi := has_arb_const_pi hOwn
  have hAtanhSmall := has_arb_atanh_small hOwn
  have hLog2 := has_arb_const_log2 hOwn
  have hExpm1 := has_arb_mag_expm1_upper hOwn
  have hLog := has_arb_log hOwn
  simp only [TableImpl, flintArb_fns, flintArbFullSpecs]
  exact ⟨
    ⟨⟨rfl, rfl, rfl⟩, arb_is_finite_wp Γ hArfFin hMagFin⟩,
    ⟨⟨rfl, rfl, rfl⟩, arb_zero_wp Γ hArfZero hMagZero⟩,
    ⟨⟨rfl, rfl, rfl⟩, arb_one_wp Γ hArfOne hMagZero⟩,
    ⟨⟨rfl, rfl, rfl⟩, arb_indeterminate_wp Γ hArfNan hMagInf⟩,
    ⟨⟨rfl, rfl, rfl⟩, arb_set_wp Γ hArfSet hMagSet⟩,
    ⟨⟨rfl, rfl, rfl⟩, arb_set_si_wp Γ hArfSetSi hMagZero⟩,
    ⟨⟨rfl, rfl, rfl⟩, arb_set_fmpz_wp Γ hArfSetFmpz hMagZero⟩,
    ⟨⟨rfl, rfl, rfl⟩, arb_set_fmpq_wp Γ hIndet hArfFmpq⟩,
    ⟨⟨rfl, rfl, rfl⟩, arb_set_round_wp Γ hFin hIndet hAlloc hArfRnd hMagAdd⟩,
    ⟨⟨rfl, rfl, rfl⟩, arb_neg_wp Γ hArfNeg hMagSet⟩,
    ⟨⟨rfl, rfl, rfl⟩, arb_abs_wp Γ hFin hIndet hArfAbs hMagSet⟩,
    ⟨⟨rfl, rfl, rfl⟩, arb_add_error_mag_wp Γ hMagAdd⟩,
    ⟨⟨rfl, rfl, rfl⟩, arb_contains_zero_wp Γ hFin hArfCmpAbs⟩,
    ⟨⟨rfl, rfl, rfl⟩, arb_is_zero_wp Γ hArfIsZero hMagIsZero⟩,
    ⟨⟨rfl, rfl, rfl⟩, arb_is_nonzero_wp Γ hCz⟩,
    ⟨⟨rfl, rfl, rfl⟩, arb_is_positive_wp Γ hFin hArfSgn hArfCmpAbs⟩,
    ⟨⟨rfl, rfl, rfl⟩, arb_is_negative_wp Γ hFin hArfSgn hArfCmpAbs⟩,
    ⟨⟨rfl, rfl, rfl⟩, arb_mul_2exp_si_wp Γ hFin hIndet hArfZero hMagMul2 hMagFin⟩,
    ⟨⟨rfl, rfl, rfl⟩, arb_add_wp Γ hFin hIndet hAlloc hMagAdd hArfAdd⟩,
    ⟨⟨rfl, rfl, rfl⟩, arb_sub_wp Γ hFin hIndet hAlloc hMagAdd hArfSub⟩,
    ⟨⟨rfl, rfl, rfl⟩, arb_cmp_prec_wp Γ hBitlen⟩,
    ⟨⟨rfl, rfl, rfl⟩, arb_overlaps_wp Γ hFin hAlloc hCmpPrec hSub hCz⟩,
    ⟨⟨rfl, rfl, rfl⟩, arb_gt_wp Γ hFin hAlloc hCmpPrec hSub hPos⟩,
    ⟨⟨rfl, rfl, rfl⟩, arb_lt_wp Γ hGt⟩,
    ⟨⟨rfl, rfl, rfl⟩, arb_get_unique_fmpz_wp Γ hFin hShl hBitlen hArfCmpAbs hShr hBiSub hAlloc
      hArfZero⟩,
    ⟨⟨rfl, rfl, rfl⟩, arb_mul_wp Γ hFin hIndet hIsZero hZero hAlloc hArfGetMag hMagMul hMagAdd
      hArfMul⟩,
    ⟨⟨rfl, rfl, rfl⟩, arb_sqr_wp Γ hFin hIndet hIsZero hZero hAlloc hArfGetMag hMagAdd hCz hMul
      hArfSgn hArfCmpAbs hMagMul hMagMul2 hMagFin hBiFromI64 hMagSet⟩,
    ⟨⟨rfl, rfl, rfl⟩, arb_mul_si_wp Γ hAlloc hSetSi hMul⟩,
    ⟨⟨rfl, rfl, rfl⟩, arb_div_wp Γ hFin hCz hIndet hIsZero hZero hAlloc hArfGetMagLo hMagSubLo
      hMagIsZero hArfGetMag hMagDiv hMagMul hMagAdd hArfDiv⟩,
    ⟨⟨rfl, rfl, rfl⟩, arb_div_si_wp Γ hIndet hAlloc hSetSi hDiv⟩,
    ⟨⟨rfl, rfl, rfl⟩, arb_inv_wp Γ hAlloc hOne hDiv⟩,
    ⟨⟨rfl, rfl, rfl⟩, arb_sqrt_wp Γ hFin hIndet hIsZero hZero hArfSgn hArfCmpAbs hAlloc hMagSet
      hArfGetMag hMagAdd hArfSqrt hArfGetMagLo hMagSubLo hMagIsZero hMagZero hMagDiv hMagSqrt⟩,
    ⟨⟨rfl, rfl, rfl⟩, arb_pow_ui_wp Γ hOne hFin hIndet hAlloc hSet hMul hSetRnd⟩,
    ⟨⟨rfl, rfl, rfl⟩, arb_hypot_wp Γ hFin hIndet hAlloc hSqr hAdd hSqrt⟩,
    ⟨⟨rfl, rfl, rfl⟩, arb_atan_small_wp Γ hFin hIndet hAlloc hArfGetMag hMagSet hArfIsZero hArfZero
      hArfSet hMagZero hMul hSet hMagAdd hMagUiLo hMagDiv hDivSi hSub hAdd hSetRnd⟩,
    ⟨⟨rfl, rfl, rfl⟩, arb_atan_wp Γ hFin hIndet hAlloc hMagSet hArfIsZero hArfZero hArfSet hMagZero
      hOne hArfGetMag hMagAdd hSqr hAdd hSqrt hDiv hAtanSmall hMul2 hSetRnd⟩,
    ⟨⟨rfl, rfl, rfl⟩, arb_const_pi_wp Γ hAlloc hOne hDivSi hAtanSmall hMul2 hSub⟩,
    ⟨⟨rfl, rfl, rfl⟩, arb_atanh_small_wp Γ hFin hIndet hAlloc hArfGetMag hMagAdd hMagMul hMagGeom
      hArfIsZero hArfZero hMagSet hArfSet hMagZero hMul hSet hMagUiLo hMagDiv hDivSi hAdd
      hSetRnd⟩,
    ⟨⟨rfl, rfl, rfl⟩, arb_const_log2_wp Γ hAlloc hOne hDivSi hAtanhSmall hMulSi hMul2 hSub hAdd⟩,
    ⟨⟨rfl, rfl, rfl⟩, arb_mag_expm1_upper_wp Γ hMagZero hMagInf hMagGeom hMagSetUi hMagPowUi⟩,
    ⟨⟨rfl, rfl, rfl⟩, arb_exp_wp Γ hFin hIndet hIsZero hOne hAlloc hMagSet hArfGetMag hArfSet
      hMagZero hMul2 hLog2 hDiv hAdd hArfFloor hMulSi hSub hSet hMul hDivSi hMagAdd hMagMul2
      hMagIsZero hExpm1 hMagMul hSetRnd⟩,
    ⟨⟨rfl, rfl, rfl⟩, arb_log_wp Γ hPos hIndet hAlloc hMagIsZero hMagZero hArfGetMagLo hMagDiv
      hMagGeom hBitlen hTop64 hArfSet hMul2 hOne hSub hAdd hDiv hAtanhSmall hLog2 hMulSi hMagAdd
      hSetRnd⟩,
    ⟨⟨rfl, rfl, rfl⟩, arb_sin_cos_wp Γ hFin hIndet hAlloc hMagSet hArfGetMag hArfZero hMagOne
      hArfSet hMagZero hOne hMul2 hPi hDiv hAdd hArfFloor hMulSi hSub hSet hMul hDivSi hMagAdd
      hNeg hSetRnd⟩,
    ⟨⟨rfl, rfl, rfl⟩, arb_atanh_wp Γ hFin hIndet hAlloc hArfGetMag hAtanhSmall hOne hAdd hSub hDiv
      hLog hMul2 hSetRnd⟩,
    trivial⟩

/-- Closed whole-module FrameCalc soundness for all `150` functions (`44` `BigNumOom` +
`30` `Mag` + `32` `ArfOom` + `44` `Arb`) in `flintArbMod` (`0` externs, `0` exits, acyclic). -/
theorem flintArbMod_ok : ModuleOk flintArbFullEnv flintArbMod := by
  refine ModuleOk.ofCanonicalTrie flintArbMod_checkAcyclicTrie flintArbMod_allFns_wf
    (names_eq_of_sigs_eq flintArbMod_sigs) (fun Γ hSat => ?_)
  have hBn : Γ.Sat bigNumOomSpecs :=
    fun e he => hSat e (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ he)))
  have hMag : Γ.Sat flintMagSpecs :=
    fun e he =>
      hSat e (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ he)))
  have hArf : Γ.Sat flintArfOomSpecs :=
    fun e he => hSat e (List.mem_append_left _ (List.mem_append_right _ he))
  have hArb : Γ.Sat flintArbFullSpecs :=
    fun e he => hSat e (List.mem_append_right _ he)
  have hBm : Γ.Sat (bigNumOomSpecs ++ flintMagSpecs) :=
    fun e he => hSat e (List.mem_append_left _ (List.mem_append_left _ he))
  have hBma : Γ.Sat (bigNumOomSpecs ++ flintMagSpecs ++ flintArfOomSpecs) :=
    fun e he => hSat e (List.mem_append_left _ he)
  have hBmSigs : (bigNumOomSpecs ++ flintMagSpecs).map SpecEntry.sig =
      (bigNumMod.fns ++ flintMag_fns).map Fn.sig := by
    simp only [List.map_append, bigNumOomSpecs_sigs, flintMagSpecs_sigs_loc]
  have hBmaSigs : (bigNumOomSpecs ++ flintMagSpecs ++ flintArfOomSpecs).map SpecEntry.sig =
      (bigNumMod.fns ++ flintMag_fns ++ flintArf_fns).map Fn.sig := by
    simp only [List.map_append, bigNumOomSpecs_sigs, flintMagSpecs_sigs_loc,
      flintArfOomSpecs_sigs_loc]
  exact TableImpl.append_sigs
    (TableImpl.append_sigs
      (TableImpl.append_sigs
        (bigNumOomSegCert Γ (Env.Sat.nil Γ) hBn)
        bigNumOomSpecs_sigs
        (flintMagSegCert_pub Γ (Env.Sat.nil Γ) hMag))
      hBmSigs
      (flintArfOomSegCert Γ hBm hArf))
    hBmaSigs
    (flintArbSegCert Γ hBma hArb)

#assert_std3 flintArbSegCert
#assert_std3 flintArbMod_ok

end

end LeanQbe.T.Examples.Flint.Proofs
