/-
Copyright (c) 2026 LeanQbe Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanQbe Contributors
-/
module

public import LeanQbe.T.Examples.Flint.Src.FmpzMpoly
public import LeanQbe.T.Examples.Flint.Spec.FmpzMpolyFull
public import LeanQbe.T.Examples.Flint.Proofs.BigNumOom
public import LeanQbe.T.Examples.Flint.Proofs.FmpzMpolyCore
public import LeanQbe.T.Examples.Flint.Proofs.FmpzMpolyBasic
public import LeanQbe.T.Examples.Flint.Proofs.FmpzMpolySort
public import LeanQbe.T.Examples.Flint.Proofs.FmpzMpolyBin
public import LeanQbe.T.Examples.Flint.Proofs.FmpzMpolyRing
public import LeanQbe.T.Examples.Flint.Proofs.FmpzMpolyMul
public import LeanQbe.T.Examples.Flint.Proofs.FmpzMpolyDiv
public import LeanQbe.T.Examples.Flint.Proofs.FmpzMpolyIdeal
public import LeanQbe.T.Examples.Flint.Proofs.FmpzMpolyGcd
public import LeanQbe.T.Examples.Flint.Proofs.FmpzMpolyQCore
public import LeanQbe.T.Examples.Flint.Proofs.FmpzMpolyQCanon
public import LeanQbe.T.Examples.Flint.Proofs.FmpzMpolyQAddSub
public import LeanQbe.T.Examples.Flint.Proofs.FmpzMpolyQMulDivInv
import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-!
# Closed Whole-Module FrameCalc Proof for FLINT `fmpz_mpoly` / `fmpz_mpoly_q`

Assembles all `43` `fmpz_mpoly_*` / `fmpz_mpoly_q_*` WP proofs together with the `44`-function
dual-mode `bigNumOomSegCert` into:
* `flintFmpzMpolySegCert : SegCert bigNumOomSpecs flintFmpzMpoly_fns flintFmpzMpolyFullSpecs`
* `flintFmpzMpolyMod_ok : ModuleOk flintFmpzMpolyFullEnv flintFmpzMpolyMod` (`87` functions)
* `#assert_std3 flintFmpzMpolySegCert` & `#assert_std3 flintFmpzMpolyMod_ok` (`<= std3`, `0`
  `sorry`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Flint.Proofs

open LeanQbe.T
open LeanQbe.T.Std.BigNum
open LeanQbe.T.Std.BigNum.Proofs
open LeanQbe.T.Examples.Flint.Src.FmpzMpoly
open LeanQbe.T.Examples.Flint.Spec

public section

theorem flintFmpzMpoly_allFns_wf : AllFns Fn.Wf flintFmpzMpoly_fns := by
  simp only [AllFns, flintFmpzMpoly_fns]
  exact ⟨fmpz_mpoly_arena_alloc_wf, mpoly_exp_cmp_wf, mpoly_exp_copy_wf, mpoly_exp_zero_wf,
    mpoly_exp_is_zero_wf, mpoly_exp_divides_wf, mpoly_exp_add_wf, mpoly_exp_sub_wf,
    fmpz_mpoly_fit_length_wf, fmpz_mpoly_alloc_temp_wf, fmpz_mpoly_push_term_wf,
    fmpz_mpoly_zero_wf, fmpz_mpoly_one_wf, fmpz_mpoly_set_si_wf, fmpz_mpoly_set_wf,
    fmpz_mpoly_is_zero_wf, fmpz_mpoly_is_one_wf, fmpz_mpoly_equal_wf, fmpz_mpoly_content_wf,
    fmpz_mpoly_scalar_divexact_fmpz_wf, fmpz_mpoly_sort_combine_wf, fmpz_mpoly_neg_wf,
    fmpz_mpoly_addsub_wf, fmpz_mpoly_add_wf, fmpz_mpoly_sub_wf, fmpz_mpoly_mul_wf,
    fmpz_mpoly_mul_term_wf, fmpz_mpoly_divexact_wf, fmpz_mpoly_divrem_ideal_monic_wf,
    fmpz_mpoly_primitive_part_inplace_wf, fmpz_mpoly_gcd_univar_wf, fmpz_mpoly_q_is_zero_wf,
    fmpz_mpoly_q_zero_wf, fmpz_mpoly_q_one_wf, fmpz_mpoly_q_set_wf,
    fmpz_mpoly_q_canonicalise_wf, fmpz_mpoly_q_alloc_temp_wf, fmpz_mpoly_q_addsub_wf,
    fmpz_mpoly_q_add_wf, fmpz_mpoly_q_sub_wf, fmpz_mpoly_q_mul_wf, fmpz_mpoly_q_inv_wf,
    fmpz_mpoly_q_div_wf, trivial⟩

theorem flintFmpzMpolyMod_allFns_wf : AllFns Fn.Wf flintFmpzMpolyMod.fns :=
  AllFns.append bigNumMod_allFns_wf flintFmpzMpoly_allFns_wf

theorem flintFmpzMpolyFullSpecs_sigs :
    flintFmpzMpolyFullSpecs.map SpecEntry.sig = flintFmpzMpoly_fns.map Fn.sig := rfl

theorem flintFmpzMpolyMod_sigs :
    (bigNumOomSpecs ++ flintFmpzMpolyFullSpecs).map SpecEntry.sig =
      flintFmpzMpolyMod.fns.map Fn.sig := by
  simp only [flintFmpzMpolyMod, List.map_append, bigNumOomSpecs_sigs, flintFmpzMpolyFullSpecs_sigs]

theorem flintFmpzMpolyMod_checkAcyclicTrie : flintFmpzMpolyMod.checkAcyclicTrie = true := by
  decide +kernel

/-- Reusable `Γ`-parametric segment certificate for all `43` FLINT `fmpz_mpoly` / `fmpz_mpoly_q`
C0 functions over `bigNumOomSpecs`. -/
theorem flintFmpzMpolySegCert :
    SegCert bigNumOomSpecs flintFmpzMpoly_fns flintFmpzMpolyFullSpecs := by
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
  -- Internal `fmpz_mpoly` / `fmpz_mpoly_q` dependencies
  have hAlloc := has_fmpz_mpoly_arena_alloc hOwn
  have hExpCmpFull := has_mpoly_exp_cmp_full hOwn
  have hExpCmp := has_mpoly_exp_cmp hOwn
  have hExpCmpSelf := has_mpoly_exp_cmp_self hOwn
  have hExpCopyFull := has_mpoly_exp_copy_full hOwn
  have hExpCopyDisj := has_mpoly_exp_copy_disj hOwn
  have hExpZero := has_mpoly_exp_zero hOwn
  have hExpIsZero := has_mpoly_exp_is_zero hOwn
  have hExpDiv := has_mpoly_exp_divides hOwn
  have hExpAddFull := has_mpoly_exp_add_full hOwn
  have hExpAddDisj := has_mpoly_exp_add_disj hOwn
  have hExpSub := has_mpoly_exp_sub hOwn
  have hFit := has_fmpz_mpoly_fit_length hOwn
  have hAllocTemp := has_fmpz_mpoly_alloc_temp hOwn
  have hPush := has_fmpz_mpoly_push_term hOwn
  have hOne := has_fmpz_mpoly_one hOwn
  have hSet := has_fmpz_mpoly_set hOwn
  have hIsOne := has_fmpz_mpoly_is_one hOwn
  have hEqualFull := has_fmpz_mpoly_equal_full hOwn
  have hCont := has_fmpz_mpoly_content hOwn
  have hSdiv := has_fmpz_mpoly_scalar_divexact_fmpz hOwn
  have hSort := has_fmpz_mpoly_sort_combine hOwn
  have hNeg := has_fmpz_mpoly_neg hOwn
  have hAddsub := has_fmpz_mpoly_addsub hOwn
  have hSubCap := has_fmpz_mpoly_sub_cap hOwn
  have hMulCap := has_fmpz_mpoly_mul_cap hOwn
  have hMulTerm := has_fmpz_mpoly_mul_term hOwn
  have hDivexact := has_fmpz_mpoly_divexact hOwn
  have hPrim := has_fmpz_mpoly_primitive_part_inplace hOwn
  have hGcdUnivar := has_fmpz_mpoly_gcd_univar hOwn
  have hQZero := has_fmpz_mpoly_q_zero hOwn
  have hQSet := has_fmpz_mpoly_q_set hOwn
  have hQCanon := has_fmpz_mpoly_q_canonicalise_ptrs hOwn
  have hQAlloc := has_fmpz_mpoly_q_alloc_temp hOwn
  have hQAddsub := has_fmpz_mpoly_q_addsub hOwn
  simp only [TableImpl, flintFmpzMpoly_fns, flintFmpzMpolyFullSpecs]
  exact ⟨
    ⟨⟨rfl, rfl, rfl⟩, fmpz_mpoly_arena_alloc_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, mpoly_exp_cmp_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, mpoly_exp_copy_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, mpoly_exp_zero_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, mpoly_exp_is_zero_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, mpoly_exp_divides_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, mpoly_exp_add_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, mpoly_exp_sub_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, fmpz_mpoly_fit_length_wp Γ hAlloc hExpCopyDisj⟩,
    ⟨⟨rfl, rfl, rfl⟩, fmpz_mpoly_alloc_temp_wp Γ hAlloc hFit⟩,
    ⟨⟨rfl, rfl, rfl⟩, fmpz_mpoly_push_term_wp Γ hFit hExpCopyDisj⟩,
    ⟨⟨rfl, rfl, rfl⟩, fmpz_mpoly_zero_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, fmpz_mpoly_one_wp Γ hFit hExpZero⟩,
    ⟨⟨rfl, rfl, rfl⟩, fmpz_mpoly_set_si_wp Γ hFromOom hFit hExpZero⟩,
    ⟨⟨rfl, rfl, rfl⟩, fmpz_mpoly_set_wp Γ hFit hExpCopyDisj⟩,
    ⟨⟨rfl, rfl, rfl⟩, fmpz_mpoly_is_zero_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, fmpz_mpoly_is_one_wp Γ hCmp hExpIsZero⟩,
    ⟨⟨rfl, rfl, rfl⟩, fmpz_mpoly_equal_wp Γ hCmp hExpCmp hExpCmpSelf⟩,
    ⟨⟨rfl, rfl, rfl⟩, fmpz_mpoly_content_wp Γ hIsNeg hNegOom hGcdOom⟩,
    ⟨⟨rfl, rfl, rfl⟩, fmpz_mpoly_scalar_divexact_fmpz_wp Γ hNegOom hDivOom⟩,
    ⟨⟨rfl, rfl, rfl⟩, fmpz_mpoly_sort_combine_wp Γ hAlloc hAddOom hExpCmp hExpCopyFull⟩,
    ⟨⟨rfl, rfl, rfl⟩, fmpz_mpoly_neg_wp Γ hSet hNegOom⟩,
    ⟨⟨rfl, rfl, rfl⟩, fmpz_mpoly_addsub_wp Γ hAllocTemp hSet hNeg hNegOom hAddOom hSubOom
      hExpCmpFull hExpCopyDisj⟩,
    ⟨⟨rfl, rfl, rfl⟩, fmpz_mpoly_add_wp Γ hAddsub⟩,
    ⟨⟨rfl, rfl, rfl⟩, fmpz_mpoly_sub_wp Γ hAddsub⟩,
    ⟨⟨rfl, rfl, rfl⟩, fmpz_mpoly_mul_wp Γ hAllocTemp hMulOom hExpAddFull hSort hSet⟩,
    ⟨⟨rfl, rfl, rfl⟩, fmpz_mpoly_mul_term_wp Γ hFit hMulOom hExpAddDisj⟩,
    ⟨⟨rfl, rfl, rfl⟩, fmpz_mpoly_divexact_wp Γ hAlloc hAllocTemp hSet hExpDiv hDivOom hExpSub
      hPush hMulTerm hSubCap⟩,
    ⟨⟨rfl, rfl, rfl⟩, fmpz_mpoly_divrem_ideal_monic_wp Γ hCmp hAlloc hAllocTemp hSet hExpDiv
      hExpSub hPush hMulTerm hSubCap hExpCopyFull⟩,
    ⟨⟨rfl, rfl, rfl⟩, fmpz_mpoly_primitive_part_inplace_wp Γ hCont hIsNeg hNegOom hSdiv⟩,
    ⟨⟨rfl, rfl, rfl⟩, fmpz_mpoly_gcd_univar_wp Γ hAlloc hAllocTemp hSet hPrim hOne hMulOom
      hMulTerm hSubCap⟩,
    ⟨⟨rfl, rfl, rfl⟩, fmpz_mpoly_q_is_zero_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, fmpz_mpoly_q_zero_wp Γ hOne⟩,
    ⟨⟨rfl, rfl, rfl⟩, fmpz_mpoly_q_one_wp Γ hOne⟩,
    ⟨⟨rfl, rfl, rfl⟩, fmpz_mpoly_q_set_wp Γ hSet⟩,
    ⟨⟨rfl, rfl, rfl⟩, fmpz_mpoly_q_canonicalise_wp Γ hOne hIsNeg hNeg hCont hGcdOom hSdiv hDivOom
      hIsOne hExpIsZero hAllocTemp hSet hDivexact hMulOom hFit hExpZero hGcdUnivar⟩,
    ⟨⟨rfl, rfl, rfl⟩, fmpz_mpoly_q_alloc_temp_wp Γ hAlloc⟩,
    ⟨⟨rfl, rfl, rfl⟩, fmpz_mpoly_q_addsub_wp Γ hQSet hNeg hQAlloc hEqualFull hAddsub hSet
      hAllocTemp hDivexact hMulCap hQCanon⟩,
    ⟨⟨rfl, rfl, rfl⟩, fmpz_mpoly_q_add_wp Γ hQAddsub⟩,
    ⟨⟨rfl, rfl, rfl⟩, fmpz_mpoly_q_sub_wp Γ hQAddsub⟩,
    ⟨⟨rfl, rfl, rfl⟩, fmpz_mpoly_q_mul_wp Γ hQZero hQAlloc hMulCap hQCanon hQSet⟩,
    ⟨⟨rfl, rfl, rfl⟩, fmpz_mpoly_q_inv_wp Γ hSet hIsNeg hNeg⟩,
    ⟨⟨rfl, rfl, rfl⟩, fmpz_mpoly_q_div_wp Γ hQZero hQAlloc hMulCap hQCanon hQSet⟩,
    trivial⟩

/-- Closed whole-module FrameCalc soundness for all `87` functions (`44` `Std.BigNum` +
`43` FLINT `fmpz_mpoly` / `fmpz_mpoly_q`) in `flintFmpzMpolyMod` (`<= std3`, `0` externs,
`0` exits, acyclic). -/
theorem flintFmpzMpolyMod_ok : ModuleOk flintFmpzMpolyFullEnv flintFmpzMpolyMod := by
  refine ModuleOk.ofCanonicalTrie flintFmpzMpolyMod_checkAcyclicTrie flintFmpzMpolyMod_allFns_wf
    (names_eq_of_sigs_eq flintFmpzMpolyMod_sigs) (fun Γ hSat => ?_)
  have hBn : Γ.Sat bigNumOomSpecs := fun e he => hSat e (List.mem_append_left _ he)
  have hMpoly : Γ.Sat flintFmpzMpolyFullSpecs := fun e he => hSat e (List.mem_append_right _ he)
  exact TableImpl.append_sigs
    (bigNumOomSegCert Γ (Env.Sat.nil Γ) hBn)
    bigNumOomSpecs_sigs
    (flintFmpzMpolySegCert Γ hBn hMpoly)

#assert_std3 flintFmpzMpolySegCert
#assert_std3 flintFmpzMpolyMod_ok

end

end LeanQbe.T.Examples.Flint.Proofs
