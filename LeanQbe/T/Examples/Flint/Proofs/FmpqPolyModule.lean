/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Src.FmpqPoly
public import LeanQbe.T.Examples.Flint.Spec.FmpqPolyFull
public import LeanQbe.T.Examples.Flint.Proofs.BigNumOom
public import LeanQbe.T.Examples.Flint.Proofs.FmpqPolyCore
public import LeanQbe.T.Examples.Flint.Proofs.FmpqPolyAlg
public import LeanQbe.T.Examples.Flint.Proofs.FmpqPolyMul
public import LeanQbe.T.Examples.Flint.Proofs.FmpqPolyDiv
public import LeanQbe.T.Examples.Flint.Proofs.FmpqPolyGcd
public import LeanQbe.T.Examples.Flint.Proofs.FmpqPolyXgcd
import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-!
# Closed Whole-Module FrameCalc Proof for FLINT `fmpq_poly` (`Flint/Proofs/FmpqPolyModule.lean`)

Assembles all `22` `fmpq_poly_*` WP proofs together with the `44`-function dual-mode
`bigNumOomSegCert` into:
* `flintFmpqPolySegCert : SegCert bigNumOomSpecs flintFmpqPoly_fns flintFmpqPolyFullSpecs`
* `flintFmpqPolyMod_ok : ModuleOk flintFmpqPolyFullEnv flintFmpqPolyMod` (`66` functions!)
* `#assert_std3 flintFmpqPolySegCert` & `#assert_std3 flintFmpqPolyMod_ok` (`<= std3`, `0` `sorry`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Flint.Proofs

open LeanQbe.T
open LeanQbe.T.Std.BigNum
open LeanQbe.T.Std.BigNum.Proofs
open LeanQbe.T.Examples.Flint.Src.FmpqPoly
open LeanQbe.T.Examples.Flint.Spec

public section

theorem flintFmpqPoly_allFns_wf : AllFns Fn.Wf flintFmpqPoly_fns := by
  simp only [AllFns, flintFmpqPoly_fns]
  exact ⟨fmpq_poly_arena_alloc_wf, fmpq_poly_fit_length_wf, fmpq_poly_pow_bi_wf,
    fmpq_poly_normalise_wf, fmpq_poly_canonicalise_wf, fmpq_poly_zero_wf, fmpq_poly_one_wf,
    fmpq_poly_is_zero_wf, fmpq_poly_equal_wf, fmpq_poly_set_wf, fmpq_poly_neg_wf,
    fmpq_poly_make_monic_wf, fmpq_poly_add_wf, fmpq_poly_sub_wf, fmpq_poly_mul_wf,
    fmpq_poly_divrem_wf, fmpq_poly_rem_wf, fmpq_poly_alloc_temp_wf, fmpq_poly_gcd_wf,
    fmpq_poly_scale_frac_wf, fmpq_poly_xgcd_wf, fmpq_poly_invmod_wf, trivial⟩

theorem flintFmpqPolyMod_allFns_wf : AllFns Fn.Wf flintFmpqPolyMod.fns :=
  AllFns.append bigNumMod_allFns_wf flintFmpqPoly_allFns_wf

theorem flintFmpqPolyFullSpecs_sigs :
    flintFmpqPolyFullSpecs.map SpecEntry.sig = flintFmpqPoly_fns.map Fn.sig := rfl

theorem flintFmpqPolyMod_sigs :
    (bigNumOomSpecs ++ flintFmpqPolyFullSpecs).map SpecEntry.sig =
      flintFmpqPolyMod.fns.map Fn.sig := by
  simp only [flintFmpqPolyMod, List.map_append, bigNumOomSpecs_sigs, flintFmpqPolyFullSpecs_sigs]

theorem flintFmpqPolyMod_checkAcyclicTrie : flintFmpqPolyMod.checkAcyclicTrie = true := by
  decide

/-- Reusable `Γ`-parametric segment certificate for all `22` FLINT `fmpq_poly` C0 functions
over `bigNumOomSpecs`. -/
theorem flintFmpqPolySegCert :
    SegCert bigNumOomSpecs flintFmpqPoly_fns flintFmpqPolyFullSpecs := by
  intro Γ hBn hOwn
  have hBnOrig : Γ.Sat bigNumSpecs := sat_bigNumSpecs_of_oom hBn
  have hBi := sat_biSpecs_of_bigNumSpecs hBnOrig
  have hIsNeg := has_bi_is_neg hBi
  have hCmp := has_bi_cmp hBi
  have hNegOom := has_bi_neg_oom hBn
  have hAddOom := has_bi_add_oom hBn
  have hSubOom := has_bi_sub_oom hBn
  have hMulOom := has_bi_mul_oom hBn
  have hDivOom := has_bi_divmod_oom hBn
  have hGcdOom := has_bi_gcd_oom hBn
  have hAlloc := has_fmpq_poly_arena_alloc hOwn
  have hFit := has_fmpq_poly_fit_length hOwn
  have hPow := has_fmpq_poly_pow_bi hOwn
  have hNorm := has_fmpq_poly_normalise hOwn
  have hCan := has_fmpq_poly_canonicalise_cap hOwn
  have hZero := has_fmpq_poly_zero hOwn
  have hOne := has_fmpq_poly_one hOwn
  have hSet := has_fmpq_poly_set hOwn
  have hNeg := has_fmpq_poly_neg hOwn
  have hMonic := has_fmpq_poly_make_monic hOwn
  have hSub := has_fmpq_poly_sub_cap hOwn
  have hMul := has_fmpq_poly_mul_cap hOwn
  have hDivrem := has_fmpq_poly_divrem_cap hOwn
  have hRem := has_fmpq_poly_rem_cap hOwn
  have hTemp := has_fmpq_poly_alloc_temp hOwn
  have hScale := has_fmpq_poly_scale_frac hOwn
  have hXgcd := has_fmpq_poly_xgcd_cap hOwn
  simp only [TableImpl, flintFmpqPoly_fns, flintFmpqPolyFullSpecs]
  exact ⟨
    ⟨⟨rfl, rfl, rfl⟩, fmpq_poly_arena_alloc_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, fmpq_poly_fit_length_wp Γ hAlloc⟩,
    ⟨⟨rfl, rfl, rfl⟩, fmpq_poly_pow_bi_wp Γ hMulOom⟩,
    ⟨⟨rfl, rfl, rfl⟩, fmpq_poly_normalise_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, fmpq_poly_canonicalise_full_wp Γ hNorm hIsNeg hNegOom hGcdOom hDivOom⟩,
    ⟨⟨rfl, rfl, rfl⟩, fmpq_poly_zero_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, fmpq_poly_one_wp Γ hFit⟩,
    ⟨⟨rfl, rfl, rfl⟩, fmpq_poly_is_zero_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, fmpq_poly_equal_wp Γ hCmp⟩,
    ⟨⟨rfl, rfl, rfl⟩, fmpq_poly_set_wp Γ hZero hFit⟩,
    ⟨⟨rfl, rfl, rfl⟩, fmpq_poly_neg_wp Γ hZero hFit hNegOom⟩,
    ⟨⟨rfl, rfl, rfl⟩, fmpq_poly_make_monic_wp Γ hZero hSet hCan⟩,
    ⟨⟨rfl, rfl, rfl⟩, fmpq_poly_add_full_wp Γ hSet hFit hGcdOom hDivOom hMulOom hAddOom hCan⟩,
    ⟨⟨rfl, rfl, rfl⟩, fmpq_poly_sub_full_wp Γ hSet hNeg hFit hGcdOom hDivOom hMulOom hSubOom hCan⟩,
    ⟨⟨rfl, rfl, rfl⟩, fmpq_poly_mul_full_wp Γ hZero hAlloc hMulOom hAddOom hCan⟩,
    ⟨⟨rfl, rfl, rfl⟩, fmpq_poly_divrem_cap_wp Γ hSet hZero hAlloc hMulOom hSubOom hPow hCan⟩,
    ⟨⟨rfl, rfl, rfl⟩, fmpq_poly_rem_cap_wp Γ hDivrem⟩,
    ⟨⟨rfl, rfl, rfl⟩, fmpq_poly_alloc_temp_wp Γ hAlloc⟩,
    ⟨⟨rfl, rfl, rfl⟩, fmpq_poly_gcd_wp Γ hZero hMonic hFit hTemp hRem hSet⟩,
    ⟨⟨rfl, rfl, rfl⟩, fmpq_poly_scale_frac_wp Γ hZero hMulOom hCan⟩,
    ⟨⟨rfl, rfl, rfl⟩, fmpq_poly_xgcd_cap_wp Γ hZero hOne hSet hMonic hFit hCan hTemp hDivrem
      hMul hSub hScale⟩,
    ⟨⟨rfl, rfl, rfl⟩, fmpq_poly_invmod_cap_wp Γ hZero hFit hTemp hXgcd hCmp hRem⟩,
    trivial⟩

/-- Closed whole-module FrameCalc soundness for all `66` functions (`44` `Std.BigNum` +
`22` FLINT `fmpq_poly`) in `flintFmpqPolyMod` (`<= std3`, `0` externs, `0` exits, acyclic). -/
theorem flintFmpqPolyMod_ok : ModuleOk flintFmpqPolyFullEnv flintFmpqPolyMod := by
  refine ModuleOk.ofCanonicalTrie flintFmpqPolyMod_checkAcyclicTrie flintFmpqPolyMod_allFns_wf
    (names_eq_of_sigs_eq flintFmpqPolyMod_sigs) (fun Γ hSat => ?_)
  have hBn : Γ.Sat bigNumOomSpecs := fun e he => hSat e (List.mem_append_left _ he)
  have hPoly : Γ.Sat flintFmpqPolyFullSpecs := fun e he => hSat e (List.mem_append_right _ he)
  exact TableImpl.append_sigs
    (bigNumOomSegCert Γ (Env.Sat.nil Γ) hBn)
    bigNumOomSpecs_sigs
    (flintFmpqPolySegCert Γ hBn hPoly)

#assert_std3 flintFmpqPolySegCert
#assert_std3 flintFmpqPolyMod_ok

end

end LeanQbe.T.Examples.Flint.Proofs
