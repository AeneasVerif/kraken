/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Src.FmpqMat
public import LeanQbe.T.Examples.Flint.Spec.FmpqMatFull
public import LeanQbe.T.Examples.Flint.Proofs.BigNumOom
public import LeanQbe.T.Examples.Flint.Proofs.FmpqMatBrOom
public import LeanQbe.T.Examples.Flint.Proofs.FmpqMatPolyKit
public import LeanQbe.T.Examples.Flint.Proofs.FmpqMatCore
public import LeanQbe.T.Examples.Flint.Proofs.FmpqMatDet
public import LeanQbe.T.Examples.Flint.Proofs.FmpqMatCharpoly
import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-!
# Closed Whole-Module FrameCalc Proof for FLINT `fmpq_mat` (`Flint/Proofs/FmpqMatModule.lean`)

Assembles all `12` `fmpq_mat_*` WP proofs together with the `44`-function dual-mode
`fmpqMatBigNumOomSegCert` into:
* `flintFmpqMatSegCert : SegCert fmpqMatBigNumOomSpecs flintFmpqMat_fns flintFmpqMatFullSpecs`
* `flintFmpqMatMod_ok : ModuleOk flintFmpqMatFullEnv flintFmpqMatMod` (`56` fns = `44` BigNum +
  `12` `fmpq_mat`, `0` externs, `0` exits, acyclic)
* `#assert_std3` guards on `fmpqMatBigNumOomSegCert`, `flintFmpqMatSegCert`, and
  `flintFmpqMatMod_ok` (`<= std3`, `0` `sorry`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Flint.Proofs

open LeanQbe.T
open LeanQbe.T.Std.BigNum
open LeanQbe.T.Std.BigNum.Proofs
open LeanQbe.T.Examples.Flint.Src.FmpqMat
open LeanQbe.T.Examples.Flint.Spec

public section

theorem flintFmpqMat_allFns_wf : AllFns Fn.Wf flintFmpqMat_fns := by
  simp only [AllFns, flintFmpqMat_fns]
  exact ⟨fmpq_mat_arena_alloc_wf, fmpq_mat_poly_fit_length_wf, fmpq_mat_poly_canonicalise_wf,
    fmpq_mat_zero_wf, fmpq_mat_one_wf, fmpq_mat_set_wf, fmpq_mat_equal_wf, fmpq_mat_hilbert_wf,
    fmpq_mat_mul_wf, fmpq_mat_trace_wf, fmpq_mat_det_wf, fmpq_mat_charpoly_wf, trivial⟩

theorem flintFmpqMatMod_allFns_wf : AllFns Fn.Wf flintFmpqMatMod.fns :=
  AllFns.append bigNumMod_allFns_wf flintFmpqMat_allFns_wf

theorem flintFmpqMatFullSpecs_sigs :
    flintFmpqMatFullSpecs.map SpecEntry.sig = flintFmpqMat_fns.map Fn.sig := rfl

theorem flintFmpqMatMod_sigs :
    (fmpqMatBigNumOomSpecs ++ flintFmpqMatFullSpecs).map SpecEntry.sig =
      flintFmpqMatMod.fns.map Fn.sig := by
  simp only [flintFmpqMatMod, List.map_append, fmpqMatBigNumOomSpecs_sigs,
    flintFmpqMatFullSpecs_sigs]

theorem flintFmpqMatMod_checkAcyclicTrie : flintFmpqMatMod.checkAcyclicTrie = true := by
  decide

/-- Reusable `Γ`-parametric segment certificate for all `12` FLINT `fmpq_mat` C0 functions
over `fmpqMatBigNumOomSpecs`. -/
theorem flintFmpqMatSegCert :
    SegCert fmpqMatBigNumOomSpecs flintFmpqMat_fns flintFmpqMatFullSpecs := by
  intro Γ hBn hOwn
  have hBnOom : Γ.Sat bigNumOomSpecs := sat_bigNumOomSpecs_of_fmpqMat hBn
  have hBnOrig : Γ.Sat bigNumSpecs := sat_bigNumSpecs_of_oom hBnOom
  have hBi := sat_biSpecs_of_bigNumSpecs hBnOrig
  -- BigNum read-only + OOM dependencies
  have hIsNeg := has_bi_is_neg hBi
  have hCmp := has_bi_cmp hBi
  have hFromOom := has_bi_from_i64_oom hBnOom
  have hNegOom := has_bi_neg_oom hBnOom
  have hMulOom := has_bi_mul_oom hBnOom
  have hDivOom := has_bi_divmod_oom hBnOom
  have hGcdOom := has_bi_gcd_oom hBnOom
  have hBrAdd := has_br_add_oom_alias hBn
  have hBrSub := has_br_sub_oom_alias hBn
  have hBrMul := has_br_mul_oom_alias hBn
  have hBrDiv := has_br_div_oom_alias hBn
  -- Internal `fmpq_mat` dependencies
  have hAlloc := has_fmpq_mat_arena_alloc hOwn
  have hFit := has_fmpq_mat_poly_fit_length hOwn
  have hCanon := has_fmpq_mat_poly_canonicalise hOwn
  have hMatSet := has_fmpq_mat_set hOwn
  have hMatMul := has_fmpq_mat_mul_ptrs hOwn
  have hMatTrace := has_fmpq_mat_trace_ptrs hOwn
  simp only [TableImpl, flintFmpqMat_fns, flintFmpqMatFullSpecs]
  exact ⟨
    ⟨⟨rfl, rfl, rfl⟩, fmpq_mat_arena_alloc_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, fmpq_mat_poly_fit_length_wp Γ hAlloc⟩,
    ⟨⟨rfl, rfl, rfl⟩, fmpq_mat_poly_canonicalise_wp Γ hIsNeg hNegOom hGcdOom hDivOom⟩,
    ⟨⟨rfl, rfl, rfl⟩, fmpq_mat_zero_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, fmpq_mat_one_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, fmpq_mat_set_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, fmpq_mat_equal_wp Γ hCmp⟩,
    ⟨⟨rfl, rfl, rfl⟩, fmpq_mat_hilbert_wp Γ hFromOom⟩,
    ⟨⟨rfl, rfl, rfl⟩, fmpq_mat_mul_full_wp Γ hAlloc hBrMul hBrAdd⟩,
    ⟨⟨rfl, rfl, rfl⟩, fmpq_mat_trace_full_wp Γ hAlloc hBrAdd⟩,
    ⟨⟨rfl, rfl, rfl⟩, fmpq_mat_det_wp Γ hAlloc hNegOom hBrSub hBrMul hBrDiv⟩,
    ⟨⟨rfl, rfl, rfl⟩, fmpq_mat_charpoly_wp Γ hAlloc hFit hCanon hMatSet hMatMul hMatTrace
      hFromOom hNegOom hMulOom hDivOom hGcdOom hBrAdd hBrMul⟩,
    trivial⟩

/-- Closed whole-module FrameCalc soundness for all `56` functions (`44` `Std.BigNum` +
`12` FLINT `fmpq_mat`) in `flintFmpqMatMod` (`<= std3`, `0` externs, `0` exits, acyclic). -/
theorem flintFmpqMatMod_ok : ModuleOk flintFmpqMatFullEnv flintFmpqMatMod := by
  refine ModuleOk.ofCanonicalTrie flintFmpqMatMod_checkAcyclicTrie flintFmpqMatMod_allFns_wf
    (names_eq_of_sigs_eq flintFmpqMatMod_sigs) (fun Γ hSat => ?_)
  have hBn : Γ.Sat fmpqMatBigNumOomSpecs := fun e he => hSat e (List.mem_append_left _ he)
  have hMat : Γ.Sat flintFmpqMatFullSpecs := fun e he => hSat e (List.mem_append_right _ he)
  exact TableImpl.append_sigs
    (fmpqMatBigNumOomSegCert Γ (Env.Sat.nil Γ) hBn)
    fmpqMatBigNumOomSpecs_sigs
    (flintFmpqMatSegCert Γ hBn hMat)

#assert_std3 fmpqMatBigNumOomSegCert
#assert_std3 flintFmpqMatSegCert
#assert_std3 flintFmpqMatMod_ok

end

end LeanQbe.T.Examples.Flint.Proofs
