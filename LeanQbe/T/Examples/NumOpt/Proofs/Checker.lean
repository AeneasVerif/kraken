/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
import LeanQbe.T.Examples.NumOpt.Proofs.Iv64
import LeanQbe.T.Examples.NumOpt.Proofs.Checker.ValidateProb
import LeanQbe.T.Examples.NumOpt.Proofs.Checker.HalfCoordConj
import LeanQbe.T.Examples.NumOpt.Proofs.Checker.PrimalUpper
import LeanQbe.T.Examples.NumOpt.Proofs.Checker.GroupConjHi
import LeanQbe.T.Examples.NumOpt.Proofs.Checker.DualLower
import LeanQbe.T.Examples.NumOpt.Proofs.Checker.SglBisectAlpha
import LeanQbe.T.Examples.NumOpt.Proofs.Checker.RescaleDual
import LeanQbe.T.Examples.NumOpt.Proofs.Checker.CertScreen
import LeanQbe.T.Examples.NumOpt.Proofs.Checker.CheckCert
import LeanQbe.T.Examples.NumOpt.Proofs.Checker.ParseAndEntry
import LeanQbe.T.FlatLemmas
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Proofs.Checker`: Closed 31-Function `ModuleOk` for `bwenCheckerMod` (`<= std3`)

Assembles all 31 verified C0 functions of `iv64.h` + `bwen_checker.h` from private leaf imports
(`Iv64` and `Checker/*`), exporting `bwenCheckerTableImpl` (reused verbatim by `Proofs.Solver`)
and `bwenCheckerModule_ok : ModuleOk bwenCheckerEnv Src.Checker.bwenCheckerMod`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Proofs.Checker

open LeanQbe.T LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.Iv64
open LeanQbe.T.Examples.NumOpt.Proofs.Checker.ValidateProb
open LeanQbe.T.Examples.NumOpt.Proofs.Checker.HalfCoordConj
open LeanQbe.T.Examples.NumOpt.Proofs.Checker.PrimalUpper
open LeanQbe.T.Examples.NumOpt.Proofs.Checker.GroupConjHi
open LeanQbe.T.Examples.NumOpt.Proofs.Checker.DualLower
open LeanQbe.T.Examples.NumOpt.Proofs.Checker.SglBisectAlpha
open LeanQbe.T.Examples.NumOpt.Proofs.Checker.RescaleDual
open LeanQbe.T.Examples.NumOpt.Proofs.Checker.CertScreen
open LeanQbe.T.Examples.NumOpt.Proofs.Checker.CheckCert
open LeanQbe.T.Examples.NumOpt.Proofs.Checker.ParseAndEntry

/-- Segment certificate for the 8 core duality & validation functions of `bwen_checker.h`. -/
public theorem checkerCoreCert : SegCert iv64Specs checkerCoreFns checkerCoreSpecs := by
  intro Γ hIv hSat
  have hDn : Γ.Has "f64_next_dn" f64NextDnSpec :=
    Env.Sat.has (e := ⟨"f64_next_dn", [f64], [f64], f64NextDnSpec, true⟩)
      hIv (by simp [iv64Specs]) (by xfree)
  have hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec :=
    Env.Sat.has (e := ⟨"f64_add_hi", [f64, f64], [f64], f64AddHiSpec, true⟩)
      hIv (by simp [iv64Specs]) (by xfree)
  have hSubLo : Γ.Has "f64_sub_lo" f64SubLoSpec :=
    Env.Sat.has (e := ⟨"f64_sub_lo", [f64, f64], [f64], f64SubLoSpec, true⟩)
      hIv (by simp [iv64Specs]) (by xfree)
  have hSubHi : Γ.Has "f64_sub_hi" f64SubHiSpec :=
    Env.Sat.has (e := ⟨"f64_sub_hi", [f64, f64], [f64], f64SubHiSpec, true⟩)
      hIv (by simp [iv64Specs]) (by xfree)
  have hMulLo : Γ.Has "f64_mul_lo" f64MulLoSpec :=
    Env.Sat.has (e := ⟨"f64_mul_lo", [f64, f64], [f64], f64MulLoSpec, true⟩)
      hIv (by simp [iv64Specs]) (by xfree)
  have hMulHi : Γ.Has "f64_mul_hi" f64MulHiSpec :=
    Env.Sat.has (e := ⟨"f64_mul_hi", [f64, f64], [f64], f64MulHiSpec, true⟩)
      hIv (by simp [iv64Specs]) (by xfree)
  have hDivLo : Γ.Has "f64_div_lo" f64DivLoSpec :=
    Env.Sat.has (e := ⟨"f64_div_lo", [f64, f64], [f64], f64DivLoSpec, true⟩)
      hIv (by simp [iv64Specs]) (by xfree)
  have hDivHi : Γ.Has "f64_div_hi" f64DivHiSpec :=
    Env.Sat.has (e := ⟨"f64_div_hi", [f64, f64], [f64], f64DivHiSpec, true⟩)
      hIv (by simp [iv64Specs]) (by xfree)
  have hSqrtHi : Γ.Has "f64_sqrt_hi" f64SqrtHiSpec :=
    Env.Sat.has (e := ⟨"f64_sqrt_hi", [f64], [f64], f64SqrtHiSpec, true⟩)
      hIv (by simp [iv64Specs]) (by xfree)
  have hDot : Γ.Has "iv_dot_f64" ivDotF64Spec :=
    Env.Sat.has (e := ⟨"iv_dot_f64", [i64, i64, i64, i64, i64], [.bool], ivDotF64Spec, true⟩)
      hIv (by simp [iv64Specs]) (by xfree)
  have hNorm : Γ.Has "iv_norm2_sq_f64" ivNorm2SqF64Spec :=
    Env.Sat.has (e := ⟨"iv_norm2_sq_f64", [i64, i64, i64, i64], [.bool], ivNorm2SqF64Spec, true⟩)
      hIv (by simp [iv64Specs]) (by xfree)
  have hDotNorm : Γ.Has "iv_dot_and_norm_f64" ivDotAndNormF64Spec :=
    Env.Sat.has (e := ⟨"iv_dot_and_norm_f64", [i64, i64, i64, i64, i64], [.bool],
      ivDotAndNormF64Spec, true⟩) hIv (by simp [iv64Specs]) (by xfree)
  have hEncPair : Γ.Has "iv_norm_enclose_pair" ivNormEnclosePairSpec :=
    Env.Sat.has (e := ⟨"iv_norm_enclose_pair", [f64, f64, f64, i64, i64], [.bool],
      ivNormEnclosePairSpec, true⟩) hIv (by simp [iv64Specs]) (by xfree)
  have hHalf : Γ.Has "bwen_half_conj_hi" bwenHalfConjHiSpec :=
    Env.Sat.has (e := ⟨"bwen_half_conj_hi", [f64, f64, f64, f64], [f64], bwenHalfConjHiSpec, true⟩)
      hSat (by simp [checkerCoreSpecs]) (by xfree)
  have hCoord : Γ.Has "bwen_coord_conj_hi_p" bwenCoordConjHiPSpec :=
    Env.Sat.has
      (e := ⟨"bwen_coord_conj_hi_p", [i64, i64, f64, f64], [f64], bwenCoordConjHiPSpec, true⟩)
      hSat (by simp [checkerCoreSpecs]) (by xfree)
  have hPure : Γ.Has "bwen_group_is_pure" bwenGroupIsPureSpec :=
    Env.Sat.has (e := ⟨"bwen_group_is_pure", [i64, i64, i64], [.bool], bwenGroupIsPureSpec, true⟩)
      hSat (by simp [checkerCoreSpecs]) (by xfree)
  have hGrpConj : Γ.Has "bwen_group_conj_hi" bwenGroupConjHiSpec :=
    Env.Sat.has
      (e := ⟨"bwen_group_conj_hi", [i64, i64, i64, i64, i64, f64], [f64],
        bwenGroupConjHiSpec, true⟩)
      hSat (by simp [checkerCoreSpecs]) (by xfree)
  exact ⟨SpecEntry.Impl.of (bwen_prob_bytes_size_wp Γ),
    SpecEntry.Impl.of (bwen_validate_prob_wp Γ),
    SpecEntry.Impl.of (bwen_half_conj_hi_wp Γ hSubHi hMulLo hMulHi hDivHi),
    SpecEntry.Impl.of (bwen_coord_conj_hi_p_wp Γ hSubHi hHalf),
    SpecEntry.Impl.of (bwen_group_is_pure_wp Γ),
    SpecEntry.Impl.of (bwen_primal_upper_wp Γ hAddHi hSubLo hMulHi hDivHi hSqrtHi),
    SpecEntry.Impl.of (bwen_group_conj_hi_wp Γ hDn hAddHi hSubLo hSubHi hMulLo hMulHi
      hDivLo hDivHi hSqrtHi hDot hDotNorm hEncPair hCoord hPure),
    SpecEntry.Impl.of (bwen_dual_lower_wp Γ hAddHi hSubLo hMulHi hSqrtHi hDot hNorm hGrpConj),
    trivial⟩

/-- Segment certificate for the 9 entry, screening, and witness-gen functions of
`bwen_checker.h`. -/
public theorem checkerEntryCert :
    SegCert (iv64Specs ++ checkerCoreSpecs) checkerEntryFns checkerEntrySpecs := by
  intro Γ hDeps hSat
  have hIv := hDeps.left
  have hCore := hDeps.right
  have hDn : Γ.Has "f64_next_dn" f64NextDnSpec :=
    Env.Sat.has (e := ⟨"f64_next_dn", [f64], [f64], f64NextDnSpec, true⟩)
      hIv (by simp [iv64Specs]) (by xfree)
  have hAddLo : Γ.Has "f64_add_lo" f64AddLoSpec :=
    Env.Sat.has (e := ⟨"f64_add_lo", [f64, f64], [f64], f64AddLoSpec, true⟩)
      hIv (by simp [iv64Specs]) (by xfree)
  have hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec :=
    Env.Sat.has (e := ⟨"f64_add_hi", [f64, f64], [f64], f64AddHiSpec, true⟩)
      hIv (by simp [iv64Specs]) (by xfree)
  have hSubLo : Γ.Has "f64_sub_lo" f64SubLoSpec :=
    Env.Sat.has (e := ⟨"f64_sub_lo", [f64, f64], [f64], f64SubLoSpec, true⟩)
      hIv (by simp [iv64Specs]) (by xfree)
  have hSubHi : Γ.Has "f64_sub_hi" f64SubHiSpec :=
    Env.Sat.has (e := ⟨"f64_sub_hi", [f64, f64], [f64], f64SubHiSpec, true⟩)
      hIv (by simp [iv64Specs]) (by xfree)
  have hMulLo : Γ.Has "f64_mul_lo" f64MulLoSpec :=
    Env.Sat.has (e := ⟨"f64_mul_lo", [f64, f64], [f64], f64MulLoSpec, true⟩)
      hIv (by simp [iv64Specs]) (by xfree)
  have hMulHi : Γ.Has "f64_mul_hi" f64MulHiSpec :=
    Env.Sat.has (e := ⟨"f64_mul_hi", [f64, f64], [f64], f64MulHiSpec, true⟩)
      hIv (by simp [iv64Specs]) (by xfree)
  have hDivLo : Γ.Has "f64_div_lo" f64DivLoSpec :=
    Env.Sat.has (e := ⟨"f64_div_lo", [f64, f64], [f64], f64DivLoSpec, true⟩)
      hIv (by simp [iv64Specs]) (by xfree)
  have hSqrtHi : Γ.Has "f64_sqrt_hi" f64SqrtHiSpec :=
    Env.Sat.has (e := ⟨"f64_sqrt_hi", [f64], [f64], f64SqrtHiSpec, true⟩)
      hIv (by simp [iv64Specs]) (by xfree)
  have hDot : Γ.Has "iv_dot_f64" ivDotF64Spec :=
    Env.Sat.has (e := ⟨"iv_dot_f64", [i64, i64, i64, i64, i64], [.bool], ivDotF64Spec, true⟩)
      hIv (by simp [iv64Specs]) (by xfree)
  have hSz : Γ.Has "bwen_prob_bytes_size" bwenProbBytesSizeSpec :=
    Env.Sat.has
      (e := ⟨"bwen_prob_bytes_size", [i64, i64, i64], [i64], bwenProbBytesSizeSpec, true⟩)
      hCore (by simp [checkerCoreSpecs]) (by xfree)
  have hValidate : Γ.Has "bwen_validate_prob" bwenValidateProbSpec :=
    Env.Sat.has (e := ⟨"bwen_validate_prob", [i64], [.bool], bwenValidateProbSpec, true⟩)
      hCore (by simp [checkerCoreSpecs]) (by xfree)
  have hPure : Γ.Has "bwen_group_is_pure" bwenGroupIsPureSpec :=
    Env.Sat.has (e := ⟨"bwen_group_is_pure", [i64, i64, i64], [.bool], bwenGroupIsPureSpec, true⟩)
      hCore (by simp [checkerCoreSpecs]) (by xfree)
  have hPrimal : Γ.Has "bwen_primal_upper" bwenPrimalUpperSpec :=
    Env.Sat.has
      (e := ⟨"bwen_primal_upper", [i64, i64, i64, i64], [.bool], bwenPrimalUpperSpec, true⟩)
      hCore (by simp [checkerCoreSpecs]) (by xfree)
  have hDual : Γ.Has "bwen_dual_lower" bwenDualLowerSpec :=
    Env.Sat.has
      (e := ⟨"bwen_dual_lower", [i64, i64, i64, i64], [.bool], bwenDualLowerSpec, true⟩)
      hCore (by simp [checkerCoreSpecs]) (by xfree)
  have hSglTerm : Γ.Has "bwen_sgl_term_sq" bwenSglTermSqSpec :=
    Env.Sat.has
      (e := ⟨"bwen_sgl_term_sq", [f64, f64, f64, f64, f64], [f64], bwenSglTermSqSpec, true⟩)
      hSat (by simp [checkerEntrySpecs]) (by xfree)
  have hBisect : Γ.Has "bwen_sgl_bisect_alpha" bwenSglBisectAlphaSpec :=
    Env.Sat.has
      (e := ⟨"bwen_sgl_bisect_alpha", [i64, i64, i64, f64, i64], [f64],
        bwenSglBisectAlphaSpec, true⟩)
      hSat (by simp [checkerEntrySpecs]) (by xfree)
  have hRescale : Γ.Has "bwen_rescale_dual_for_beta" bwenRescaleDualForBetaSpec :=
    Env.Sat.has
      (e := ⟨"bwen_rescale_dual_for_beta", [i64, i64, i64, i64, i64], [.bool],
        bwenRescaleDualForBetaSpec, true⟩)
      hSat (by simp [checkerEntrySpecs]) (by xfree)
  have hCheckVal : Γ.Has "bwen_check_cert_validated" bwenCheckCertValidatedSpec :=
    Env.Sat.has
      (e := ⟨"bwen_check_cert_validated", [i64, i64, i64, f64, i64, i64], [.bool],
        bwenCheckCertValidatedSpec, true⟩)
      hSat (by simp [checkerEntrySpecs]) (by xfree)
  have hCheckCert : Γ.Has "bwen_check_cert" bwenCheckCertSpec :=
    Env.Sat.has
      (e := ⟨"bwen_check_cert", [i64, i64, i64, f64, i64, i64], [.bool], bwenCheckCertSpec, true⟩)
      hSat (by simp [checkerEntrySpecs]) (by xfree)
  have hParse : Γ.Has "bwen_parse_prob_bytes" bwenParseProbBytesSpec :=
    Env.Sat.has
      (e := ⟨"bwen_parse_prob_bytes", [i64, i64, i64], [.bool], bwenParseProbBytesSpec, true⟩)
      hSat (by simp [checkerEntrySpecs]) (by xfree)
  have hFinalize : Γ.Has "bwen_finalize_gap" bwenFinalizeGapSpec :=
    Env.Sat.has
      (e := ⟨"bwen_finalize_gap", [f64, f64, i64], [.bool], bwenFinalizeGapSpec, true⟩)
      hSat (by simp [checkerEntrySpecs]) (by xfree)
  exact ⟨SpecEntry.Impl.of (bwen_sgl_term_sq_wp Γ hSubHi hMulLo hMulHi),
    SpecEntry.Impl.of (bwen_sgl_bisect_alpha_wp Γ hDn hAddHi hSubHi hMulHi
      hDivLo hSqrtHi hDot hSglTerm),
    SpecEntry.Impl.of (bwen_rescale_dual_for_beta_wp Γ hDn hSubLo hMulHi hDivLo hDot
      hPure hDual hBisect),
    SpecEntry.Impl.of (bwen_rescale_dual_wp Γ hRescale),
    SpecEntry.Impl.of (bwen_check_cert_validated_wp Γ hSubHi hMulHi hSqrtHi hPrimal hDual),
    SpecEntry.Impl.of (bwen_check_cert_wp Γ hValidate hCheckVal),
    SpecEntry.Impl.of (bwen_cert_screen_wp Γ hAddLo hAddHi hSubLo hSubHi hMulLo hMulHi
      hSqrtHi hDot hPure),
    SpecEntry.Impl.of (bwen_parse_prob_bytes_wp Γ hSz),
    SpecEntry.Impl.of (bwen_check_work_bytes_wp Γ),
    SpecEntry.Impl.of (bwen_finalize_gap_wp Γ hSubHi hMulHi hSqrtHi),
    SpecEntry.Impl.of (bwen_check_bytes_wp Γ hValidate hPrimal hRescale hCheckCert hParse
      hFinalize),
    trivial⟩

/-- Complete 31-function `TableImpl` for `Src.Checker.bwenCheckerMod`, reused verbatim by
`Proofs.Solver`. -/
public theorem bwenCheckerTableImpl (Γ : Env) (hSat : Γ.Sat bwenCheckerSpecs) :
    TableImpl Γ Src.Checker.bwenCheckerMod.fns bwenCheckerSpecs := by
  have h1 := iv64Cert Γ (Env.Sat.nil Γ) hSat.left.left
  have h2 := checkerCoreCert Γ hSat.left.left hSat.left.right
  have h3 := checkerEntryCert Γ hSat.left hSat.right
  rw [bwenCheckerFns_eq]
  exact TableImpl.append_sigs (TableImpl.append_sigs h1 iv64Specs_sigs h2)
    (by simp [List.map_append, iv64Specs_sigs, checkerCoreSpecs_sigs]) h3

/-- **Closed 31-Function `ModuleOk` for `Src.Checker.bwenCheckerMod` (`<= std3`, zero `sorry`):** -/
public theorem bwenCheckerModule_ok : ModuleOk bwenCheckerEnv Src.Checker.bwenCheckerMod :=
  ModuleOk.ofCanonicalTrie bwenCheckerMod_checkAcyclicTrie bwenCheckerMod_allWf
    bwenCheckerSpecs_names bwenCheckerTableImpl

#assert_std3 bwenCheckerTableImpl
#assert_std3 bwenCheckerModule_ok

end LeanQbe.T.Examples.NumOpt.Proofs.Checker
