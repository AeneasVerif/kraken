/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.Convex.CheckerSpecs
import LeanQbe.T.Examples.NumOpt.Interval.Iv64
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.Checker.ValidateProb
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.Checker.HalfCoordConj
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.Checker.PrimalUpper
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.Checker.GroupConjHi
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.Checker.DualLower
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.Checker.SglBisectAlpha
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.Checker.RescaleDual
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.Checker.CertScreen
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.Checker.CheckCert
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.Checker.ParseAndEntry
import LeanQbe.T.Examples.NumOpt.Proofs.Tactics
import LeanQbe.T.FlatLemmas
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Examples.NumOpt.Proofs.Tactics

/-!
# `NumOpt.Proofs.Checker`: Closed 39-Function `ModuleOk` for `bwenCheckerMod` (`<= std3`)

Assembles all 39 verified C0 functions of `iv64.h` + `bwen_checker.h` from private leaf imports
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
  has_spec hDn : "f64_next_dn", f64NextDnSpec from hIv in iv64Specs
  has_spec hAddHi : "f64_add_hi", f64AddHiSpec from hIv in iv64Specs
  has_spec hSubLo : "f64_sub_lo", f64SubLoSpec from hIv in iv64Specs
  has_spec hSubHi : "f64_sub_hi", f64SubHiSpec from hIv in iv64Specs
  has_spec hMulLo : "f64_mul_lo", f64MulLoSpec from hIv in iv64Specs
  has_spec hMulHi : "f64_mul_hi", f64MulHiSpec from hIv in iv64Specs
  has_spec hDivLo : "f64_div_lo", f64DivLoSpec from hIv in iv64Specs
  has_spec hDivHi : "f64_div_hi", f64DivHiSpec from hIv in iv64Specs
  has_spec hSqrtHi : "f64_sqrt_hi", f64SqrtHiSpec from hIv in iv64Specs
  has_spec hDot : "iv_dot_f64", ivDotF64Spec from hIv in iv64Specs
  has_spec hNorm : "iv_norm2_sq_f64", ivNorm2SqF64Spec from hIv in iv64Specs
  has_spec hDotNorm : "iv_dot_and_norm_f64", ivDotAndNormF64Spec from hIv in iv64Specs
  has_spec hEncPair : "iv_norm_enclose_pair", ivNormEnclosePairSpec from hIv in iv64Specs
  has_spec hHalf : "bwen_half_conj_hi", bwenHalfConjHiSpec from hSat in checkerCoreSpecs
  has_spec hCoord : "bwen_coord_conj_hi_p", bwenCoordConjHiPSpec from hSat in checkerCoreSpecs
  has_spec hPure : "bwen_group_is_pure", bwenGroupIsPureSpec from hSat in checkerCoreSpecs
  has_spec hGrpConj : "bwen_group_conj_hi", bwenGroupConjHiSpec from hSat in checkerCoreSpecs
  exact ⟨SpecEntry.Impl.of (bwen_prob_bytes_size_wp Γ),
    SpecEntry.Impl.of (bwen_validate_prob_wp Γ),
    SpecEntry.Impl.of (bwen_half_conj_hi_wp Γ hSubHi hMulLo hMulHi hDivHi),
    SpecEntry.Impl.of (bwen_coord_conj_hi_p_wp Γ hSubHi hHalf),
    SpecEntry.Impl.of (bwen_group_is_pure_wp Γ),
    SpecEntry.Impl.of (bwen_primal_upper_wp Γ hAddHi hSubLo hMulHi hDivHi hSqrtHi hDotNorm),
    SpecEntry.Impl.of (bwen_group_conj_hi_wp Γ hDn hAddHi hSubLo hSubHi hMulLo hMulHi
      hDivLo hDivHi hSqrtHi hDot hDotNorm hEncPair hCoord hPure),
    SpecEntry.Impl.of (bwen_dual_lower_wp Γ hAddHi hSubLo hMulHi hSqrtHi hDot hNorm hGrpConj),
    trivial⟩

/-- Segment certificate for the 13 entry, screening, and witness-gen functions of
`bwen_checker.h`. -/
public theorem checkerEntryCert :
    SegCert (iv64Specs ++ checkerCoreSpecs) checkerEntryFns checkerEntrySpecs := by
  intro Γ hDeps hSat
  have hIv := hDeps.left
  have hCore := hDeps.right
  has_spec hDn : "f64_next_dn", f64NextDnSpec from hIv in iv64Specs
  has_spec hAddLo : "f64_add_lo", f64AddLoSpec from hIv in iv64Specs
  has_spec hAddHi : "f64_add_hi", f64AddHiSpec from hIv in iv64Specs
  has_spec hSubLo : "f64_sub_lo", f64SubLoSpec from hIv in iv64Specs
  has_spec hSubHi : "f64_sub_hi", f64SubHiSpec from hIv in iv64Specs
  has_spec hMulLo : "f64_mul_lo", f64MulLoSpec from hIv in iv64Specs
  has_spec hMulHi : "f64_mul_hi", f64MulHiSpec from hIv in iv64Specs
  has_spec hDivLo : "f64_div_lo", f64DivLoSpec from hIv in iv64Specs
  has_spec hSqrtHi : "f64_sqrt_hi", f64SqrtHiSpec from hIv in iv64Specs
  has_spec hDot : "iv_dot_f64", ivDotF64Spec from hIv in iv64Specs
  has_spec hSz : "bwen_prob_bytes_size", bwenProbBytesSizeSpec from hCore in checkerCoreSpecs
  has_spec hValidate : "bwen_validate_prob", bwenValidateProbSpec from hCore in checkerCoreSpecs
  has_spec hPure : "bwen_group_is_pure", bwenGroupIsPureSpec from hCore in checkerCoreSpecs
  has_spec hPrimal : "bwen_primal_upper", bwenPrimalUpperSpec from hCore in checkerCoreSpecs
  has_spec hDual : "bwen_dual_lower", bwenDualLowerSpec from hCore in checkerCoreSpecs
  has_spec hSglTerm : "bwen_sgl_term_sq", bwenSglTermSqSpec from hSat in checkerEntrySpecs
  has_spec hBisect : "bwen_sgl_bisect_alpha", bwenSglBisectAlphaSpec from hSat in checkerEntrySpecs
  has_spec hKacz : "bwen_rescale_kaczmarz_project", bwenRescaleKaczmarzProjectSpec
    from hSat in checkerEntrySpecs
  has_spec hAlpha : "bwen_rescale_compute_alpha", bwenRescaleComputeAlphaSpec
    from hSat in checkerEntrySpecs
  has_spec hRescale : "bwen_rescale_dual_for_beta", bwenRescaleDualForBetaSpec
    from hSat in checkerEntrySpecs
  has_spec hCheckVal : "bwen_check_cert_validated", bwenCheckCertValidatedSpec
    from hSat in checkerEntrySpecs
  has_spec hCheckCert : "bwen_check_cert", bwenCheckCertSpec from hSat in checkerEntrySpecs
  has_spec hParse : "bwen_parse_prob_bytes", bwenParseProbBytesSpec from hSat in checkerEntrySpecs
  has_spec hFinalize : "bwen_finalize_gap", bwenFinalizeGapSpec from hSat in checkerEntrySpecs
  exact ⟨SpecEntry.Impl.of (bwen_sgl_term_sq_wp Γ hSubHi hMulLo hMulHi),
    SpecEntry.Impl.of (bwen_sgl_bisect_alpha_wp Γ hDn hAddHi hSubHi hMulHi
      hDivLo hSqrtHi hDot hSglTerm),
    SpecEntry.Impl.of (bwen_rescale_kaczmarz_project_wp Γ hDot),
    SpecEntry.Impl.of (bwen_rescale_compute_alpha_wp Γ hDn hDivLo hDot hPure hBisect),
    SpecEntry.Impl.of (bwen_rescale_dual_for_beta_wp Γ hSubLo hMulHi hDual hKacz hAlpha),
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

/-- Complete 39-function `TableImpl` for `Src.Checker.bwenCheckerMod`, reused verbatim by
`Proofs.Solver`. -/
public theorem bwenCheckerTableImpl (Γ : Env) (hSat : Γ.Sat bwenCheckerSpecs) :
    TableImpl Γ Src.Checker.bwenCheckerMod.fns bwenCheckerSpecs := by
  have h1 := iv64Cert Γ (Env.Sat.nil Γ) hSat.left.left
  have h2 := checkerCoreCert Γ hSat.left.left hSat.left.right
  have h3 := checkerEntryCert Γ hSat.left hSat.right
  rw [bwenCheckerFns_eq]
  exact TableImpl.append_sigs (TableImpl.append_sigs h1 iv64Specs_sigs h2)
    (by simp [List.map_append, iv64Specs_sigs, checkerCoreSpecs_sigs]) h3

/-- **Closed 39-Function `ModuleOk` for `Src.Checker.bwenCheckerMod` (`<= std3`, zero `sorry`):** -/
public theorem bwenCheckerModule_ok : ModuleOk bwenCheckerEnv Src.Checker.bwenCheckerMod :=
  ModuleOk.ofCanonicalTrie bwenCheckerMod_checkAcyclicTrie bwenCheckerMod_allWf
    bwenCheckerSpecs_names bwenCheckerTableImpl

#assert_std3 bwenCheckerTableImpl
#assert_std3 bwenCheckerModule_ok

end LeanQbe.T.Examples.NumOpt.Proofs.Checker
