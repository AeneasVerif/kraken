/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Src.FmpzPoly
public import LeanQbe.T.Examples.Flint.Spec.FmpzPolyFull
public import LeanQbe.T.Examples.Flint.Proofs.BigNumOom
public import LeanQbe.T.Examples.Flint.Proofs.FmpzPolyCore
public import LeanQbe.T.Examples.Flint.Proofs.FmpzPolyRing
public import LeanQbe.T.Examples.Flint.Proofs.FmpzPolyMulInf
public import LeanQbe.T.Examples.Flint.Proofs.FmpzPolyDiv
public import LeanQbe.T.Examples.Flint.Proofs.FmpzPolyAlg
public import LeanQbe.T.Examples.Flint.Proofs.FmpzPolyGcd
public import LeanQbe.T.Examples.Flint.Proofs.FmpzPolyGcdMain
public import LeanQbe.T.Examples.Flint.Proofs.FmpzPolyCyc
public import LeanQbe.T.Examples.Flint.Proofs.FmpzPolyRes
public import LeanQbe.T.Examples.Flint.Proofs.FmpzPolyNewton
public import LeanQbe.T.Examples.Flint.Proofs.FmpzPolyComposed
public import LeanQbe.T.Examples.Flint.Proofs.FmpzPolyComposedOps
import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-!
# Closed Whole-Module FrameCalc Proof for FLINT `fmpz_poly` (`Flint/Proofs/FmpzPolyModule.lean`)

Assembles all `36` `fmpz_poly_*` WP proofs together with the `44`-function dual-mode
`bigNumOomSegCert` into:
* `flintFmpzPolySegCert : SegCert bigNumOomSpecs flintFmpzPoly_fns flintFmpzPolyFullSpecs`
* `flintFmpzPolyMod_ok : ModuleOk flintFmpzPolyFullEnv flintFmpzPolyMod`
* `#assert_std3 flintFmpzPolySegCert` & `#assert_std3 flintFmpzPolyMod_ok` (`<= std3`, `0` `sorry`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Flint.Proofs

open LeanQbe.T
open LeanQbe.T.Std.BigNum
open LeanQbe.T.Std.BigNum.Proofs
open LeanQbe.T.Examples.Flint.Src.FmpzPoly
open LeanQbe.T.Examples.Flint.Spec

public section

theorem flintFmpzPoly_allFns_wf : AllFns Fn.Wf flintFmpzPoly_fns := by
  simp only [AllFns, flintFmpzPoly_fns]
  exact ⟨fmpz_poly_arena_alloc_wf, fmpz_poly_fit_length_wf, fmpz_poly_pow_bi_wf,
    fmpz_poly_normalise_wf, fmpz_poly_zero_wf, fmpz_poly_one_wf, fmpz_poly_set_si_wf,
    fmpz_poly_set_wf, fmpz_poly_is_zero_wf, fmpz_poly_equal_wf, fmpz_poly_neg_wf,
    fmpz_poly_add_wf, fmpz_poly_sub_wf, fmpz_poly_scalar_mul_fmpz_wf,
    fmpz_poly_scalar_divexact_fmpz_wf, fmpz_poly_mul_wf, fmpz_poly_content_wf,
    fmpz_poly_primitive_part_wf, fmpz_poly_derivative_wf, fmpz_poly_pseudo_rem_wf,
    fmpz_poly_divexact_wf, fmpz_poly_nmod_pow_wf, fmpz_poly_is_prime31_wf,
    fmpz_poly_bi_mod_p_wf, fmpz_poly_nmod_gcd_wf, fmpz_poly_gcd_modular_wf,
    fmpz_poly_gcd_wf, fmpz_poly_inflate_wf, fmpz_poly_cyclotomic_wf,
    fmpz_poly_evaluate_fmpq_wf, fmpz_poly_resultant_wf, fmpz_poly_power_sums_naive_wf,
    fmpz_poly_power_sums_to_poly_wf, fmpz_poly_mulmod_monic_wf,
    fmpz_poly_composed_pow_monic_wf, fmpz_poly_composed_op_monic_wf, trivial⟩

theorem flintFmpzPolyMod_allFns_wf : AllFns Fn.Wf flintFmpzPolyMod.fns :=
  AllFns.append bigNumMod_allFns_wf flintFmpzPoly_allFns_wf

theorem flintFmpzPolyFullSpecs_sigs :
    flintFmpzPolyFullSpecs.map SpecEntry.sig = flintFmpzPoly_fns.map Fn.sig := rfl

theorem flintFmpzPolyMod_sigs :
    (bigNumOomSpecs ++ flintFmpzPolyFullSpecs).map SpecEntry.sig =
      flintFmpzPolyMod.fns.map Fn.sig := by
  simp only [flintFmpzPolyMod, List.map_append, bigNumOomSpecs_sigs, flintFmpzPolyFullSpecs_sigs]

theorem flintFmpzPolyMod_checkAcyclicTrie : flintFmpzPolyMod.checkAcyclicTrie = true := by
  decide

/-- Reusable `Γ`-parametric segment certificate for all `36` FLINT `fmpz_poly` C0 functions
over `bigNumOomSpecs`. -/
theorem flintFmpzPolySegCert :
    SegCert bigNumOomSpecs flintFmpzPoly_fns flintFmpzPolyFullSpecs := by
  intro Γ hBn hOwn
  have hBnOrig : Γ.Sat bigNumSpecs := sat_bigNumSpecs_of_oom hBn
  have hBi := sat_biSpecs_of_bigNumSpecs hBnOrig
  -- BigNum read-only + OOM dependencies
  have hIsNeg := has_bi_is_neg hBi
  have hCmp := has_bi_cmp hBi
  have hFromOom := has_bi_from_i64_oom hBn
  have hNegOom := has_bi_neg_oom hBn
  have hAddOom := has_bi_add_oom hBn
  have hSubOom := has_bi_sub_oom hBn
  have hMulOom := has_bi_mul_oom hBn
  have hDivOom := has_bi_divmod_oom hBn
  have hGcdOom := has_bi_gcd_oom hBn
  have hBrNormOom := has_br_normalize_oom hBn
  -- Internal `fmpz_poly` dependencies
  have hAlloc := has_fmpz_poly_arena_alloc hOwn
  have hFit := has_fmpz_poly_fit_length hOwn
  have hPow := has_fmpz_poly_pow_bi hOwn
  have hNorm := has_fmpz_poly_normalise_cap hOwn
  have hOne := has_fmpz_poly_one hOwn
  have hSet := has_fmpz_poly_set_cap hOwn
  have hNeg := has_fmpz_poly_neg_cap hOwn
  have hSmul := has_fmpz_poly_scalar_mul_fmpz_cap hOwn
  have hSdiv := has_fmpz_poly_scalar_divexact_fmpz_cap hOwn
  have hCont := has_fmpz_poly_content_cap hOwn
  have hPrim := has_fmpz_poly_primitive_part_cap hOwn
  have hPrem := has_fmpz_poly_pseudo_rem_cap hOwn
  have hDivex := has_fmpz_poly_divexact_cap hOwn
  have hNpow := has_fmpz_poly_nmod_pow hOwn
  have hPrime := has_fmpz_poly_is_prime31 hOwn
  have hModP := has_fmpz_poly_bi_mod_p hOwn
  have hNgcd := has_fmpz_poly_nmod_gcd hOwn
  have hGcdMod := has_fmpz_poly_gcd_modular hOwn
  have hInf := has_fmpz_poly_inflate_cap hOwn
  have hPsNaive := has_fmpz_poly_power_sums_naive hOwn
  have hPsToPoly := has_fmpz_poly_power_sums_to_poly hOwn
  have hMulModA := has_fmpz_poly_mulmod_monic_inplace_a hOwn
  have hMulModSq := has_fmpz_poly_mulmod_monic_sq hOwn
  simp only [TableImpl, flintFmpzPoly_fns, flintFmpzPolyFullSpecs]
  exact ⟨
    ⟨⟨rfl, rfl, rfl⟩, fmpz_poly_arena_alloc_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, fmpz_poly_fit_length_wp Γ hAlloc⟩,
    ⟨⟨rfl, rfl, rfl⟩, fmpz_poly_pow_bi_wp Γ hMulOom⟩,
    ⟨⟨rfl, rfl, rfl⟩, fmpz_poly_normalise_full_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, fmpz_poly_zero_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, fmpz_poly_one_wp Γ hFit⟩,
    ⟨⟨rfl, rfl, rfl⟩, fmpz_poly_set_si_wp Γ hFromOom hFit⟩,
    ⟨⟨rfl, rfl, rfl⟩, fmpz_poly_set_full_wp Γ hFit⟩,
    ⟨⟨rfl, rfl, rfl⟩, fmpz_poly_is_zero_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, fmpz_poly_equal_wp Γ hCmp⟩,
    ⟨⟨rfl, rfl, rfl⟩, fmpz_poly_neg_full_wp Γ hFit hNegOom hNorm⟩,
    ⟨⟨rfl, rfl, rfl⟩, fmpz_poly_add_wp Γ hFit hAddOom hNorm⟩,
    ⟨⟨rfl, rfl, rfl⟩, fmpz_poly_sub_wp Γ hFit hSubOom hNegOom hNorm⟩,
    ⟨⟨rfl, rfl, rfl⟩, fmpz_poly_scalar_mul_fmpz_full_wp Γ hSet hNeg hFit hMulOom hNorm⟩,
    ⟨⟨rfl, rfl, rfl⟩, fmpz_poly_scalar_divexact_fmpz_full_wp Γ hSet hNeg hFit hAlloc hDivOom hNorm⟩,
    ⟨⟨rfl, rfl, rfl⟩, fmpz_poly_mul_wp Γ hAlloc hMulOom hAddOom⟩,
    ⟨⟨rfl, rfl, rfl⟩, fmpz_poly_content_full_wp Γ hIsNeg hNegOom hGcdOom⟩,
    ⟨⟨rfl, rfl, rfl⟩, fmpz_poly_primitive_part_full_wp Γ hCont hIsNeg hNegOom hSdiv⟩,
    ⟨⟨rfl, rfl, rfl⟩, fmpz_poly_derivative_wp Γ hFit hFromOom hMulOom hNorm⟩,
    ⟨⟨rfl, rfl, rfl⟩, fmpz_poly_pseudo_rem_full_wp Γ hSet hAlloc hMulOom hSubOom hPow⟩,
    ⟨⟨rfl, rfl, rfl⟩, fmpz_poly_divexact_full_wp Γ hAlloc hDivOom hMulOom hSubOom⟩,
    ⟨⟨rfl, rfl, rfl⟩, fmpz_poly_nmod_pow_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, fmpz_poly_is_prime31_wp Γ hNpow⟩,
    ⟨⟨rfl, rfl, rfl⟩, fmpz_poly_bi_mod_p_wp Γ hDivOom⟩,
    ⟨⟨rfl, rfl, rfl⟩, fmpz_poly_nmod_gcd_wp Γ hNpow⟩,
    ⟨⟨rfl, rfl, rfl⟩, fmpz_poly_gcd_modular_wp Γ hGcdOom hAlloc hPrime hFromOom hModP hNpow hNgcd
      hNorm hPrim hDivex hMulOom hAddOom⟩,
    ⟨⟨rfl, rfl, rfl⟩, fmpz_poly_gcd_wp Γ hIsNeg hNeg hSet hCont hGcdOom hFit hAlloc hPrim hGcdMod
      hSmul hPrem⟩,
    ⟨⟨rfl, rfl, rfl⟩, fmpz_poly_inflate_full_wp Γ hSet hAlloc⟩,
    ⟨⟨rfl, rfl, rfl⟩, fmpz_poly_cyclotomic_wp Γ hOne hFit hAlloc hInf hDivex hSet⟩,
    ⟨⟨rfl, rfl, rfl⟩, fmpz_poly_evaluate_fmpq_wp Γ hMulOom hAddOom hBrNormOom⟩,
    ⟨⟨rfl, rfl, rfl⟩, fmpz_poly_resultant_wp Γ hPow hCont hMulOom hAlloc hSdiv hPrem hSet hDivOom
      hNegOom⟩,
    ⟨⟨rfl, rfl, rfl⟩, fmpz_poly_power_sums_naive_wp Γ hFromOom hMulOom hAddOom hNegOom⟩,
    ⟨⟨rfl, rfl, rfl⟩, fmpz_poly_power_sums_to_poly_wp Γ hFromOom hMulOom hAddOom hNegOom hDivOom⟩,
    ⟨⟨rfl, rfl, rfl⟩, fmpz_poly_mulmod_monic_wp Γ hAlloc hMulOom hAddOom hSubOom⟩,
    ⟨⟨rfl, rfl, rfl⟩, fmpz_poly_composed_pow_monic_wp Γ hNegOom hPow hAlloc hPsNaive hMulModA
      hMulModSq hMulOom hAddOom hPsToPoly⟩,
    ⟨⟨rfl, rfl, rfl⟩, fmpz_poly_composed_op_monic_wp Γ hAlloc hPsNaive hFromOom hAddOom hMulOom
      hPsToPoly⟩,
    trivial⟩

/-- Closed whole-module FrameCalc soundness for all `80` functions (`44` `Std.BigNum` +
`36` FLINT `fmpz_poly`) in `flintFmpzPolyMod` (`<= std3`, `0` externs, `0` exits, acyclic). -/
theorem flintFmpzPolyMod_ok : ModuleOk flintFmpzPolyFullEnv flintFmpzPolyMod := by
  refine ModuleOk.ofCanonicalTrie flintFmpzPolyMod_checkAcyclicTrie flintFmpzPolyMod_allFns_wf
    (names_eq_of_sigs_eq flintFmpzPolyMod_sigs) (fun Γ hSat => ?_)
  have hBn : Γ.Sat bigNumOomSpecs := fun e he => hSat e (List.mem_append_left _ he)
  have hPoly : Γ.Sat flintFmpzPolyFullSpecs := fun e he => hSat e (List.mem_append_right _ he)
  exact TableImpl.append_sigs
    (bigNumOomSegCert Γ (Env.Sat.nil Γ) hBn)
    bigNumOomSpecs_sigs
    (flintFmpzPolySegCert Γ hBn hPoly)

#assert_std3 flintFmpzPolySegCert
#assert_std3 flintFmpzPolyMod_ok

end

end LeanQbe.T.Examples.Flint.Proofs
