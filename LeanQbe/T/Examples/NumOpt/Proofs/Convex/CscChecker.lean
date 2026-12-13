/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.Convex.CscSpecs
import LeanQbe.T.Examples.NumOpt.Interval.Iv64
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.Csc.Validate
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.Csc.DotCol
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.Csc.PrimalUpper
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.Csc.GroupConjHi
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.Csc.DualLower
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.Csc.Rescale
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.Csc.ParseAndEntry
import LeanQbe.T.Examples.NumOpt.Proofs.Tactics
import LeanQbe.T.FlatLemmas
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Examples.NumOpt.Proofs.Tactics

/-!
# `NumOpt.Proofs.CscChecker`: Closed 33-Function `ModuleOk` for `bwenCscCheckerMod` (`<= std3`)

Assembles all 33 verified C0 functions of `iv64.h` + `bwen_csc_checker.h` from private leaf imports
(`Iv64` and `Csc/*`), exporting `bwenCscCheckerTableImpl` and
`bwenCscCheckerModule_ok : ModuleOk bwenCscCheckerEnv Src.CscChecker.bwenCscCheckerMod`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Proofs.CscChecker

open LeanQbe.T LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.CscSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.Iv64
open LeanQbe.T.Examples.NumOpt.Proofs.Csc.Validate
open LeanQbe.T.Examples.NumOpt.Proofs.Csc.DotCol
open LeanQbe.T.Examples.NumOpt.Proofs.Csc.PrimalUpper
open LeanQbe.T.Examples.NumOpt.Proofs.Csc.GroupConjHi
open LeanQbe.T.Examples.NumOpt.Proofs.Csc.DualLower
open LeanQbe.T.Examples.NumOpt.Proofs.Csc.Rescale
open LeanQbe.T.Examples.NumOpt.Proofs.Csc.ParseAndEntry

/-- Segment certificate for all 15 `BWN2` sparse CSC checker functions of `bwen_csc_checker.h`. -/
public theorem cscCheckerCert : SegCert iv64Specs cscCheckerFns cscCheckerSpecs := by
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
  has_spec hSz : "bwen_csc_prob_bytes_size", bwenCscProbBytesSizeSpec from hSat in cscCheckerSpecs
  has_spec hValidate : "bwen_csc_validate_prob", bwenCscValidateProbSpec
    from hSat in cscCheckerSpecs
  has_spec hHalf : "bwen_csc_half_conj_hi", bwenHalfConjHiSpec from hSat in cscCheckerSpecs
  has_spec hCoord : "bwen_csc_coord_conj_hi", bwenCscCoordConjHiSpec from hSat in cscCheckerSpecs
  has_spec hPure : "bwen_csc_group_is_pure", bwenCscGroupIsPureSpec from hSat in cscCheckerSpecs
  has_spec hDotCol : "bwen_csc_dot_col", bwenCscDotColSpec from hSat in cscCheckerSpecs
  has_spec hPrimal : "bwen_csc_primal_upper", bwenCscPrimalUpperSpec from hSat in cscCheckerSpecs
  has_spec hGrpConj : "bwen_csc_group_conj_hi", bwenCscGroupConjHiSpec from hSat in cscCheckerSpecs
  has_spec hDual : "bwen_csc_dual_lower", bwenCscDualLowerSpec from hSat in cscCheckerSpecs
  has_spec hBisect : "bwen_csc_sgl_bisect_alpha", bwenCscSglBisectAlphaSpec
    from hSat in cscCheckerSpecs
  has_spec hRescale : "bwen_csc_rescale_dual", bwenCscRescaleDualSpec from hSat in cscCheckerSpecs
  has_spec hParse : "bwen_csc_parse_prob_bytes", bwenCscParseProbBytesSpec
    from hSat in cscCheckerSpecs
  has_spec hFinalize : "bwen_csc_finalize_gap", bwenFinalizeGapSpec from hSat in cscCheckerSpecs
  exact ⟨SpecEntry.Impl.of (bwen_csc_prob_bytes_size_wp Γ),
    SpecEntry.Impl.of (bwen_csc_validate_prob_wp Γ),
    SpecEntry.Impl.of (bwen_csc_half_conj_hi_wp Γ hSubHi hMulLo hMulHi hDivHi),
    SpecEntry.Impl.of (bwen_csc_coord_conj_hi_wp Γ hSubHi hHalf),
    SpecEntry.Impl.of (bwen_csc_group_is_pure_wp Γ),
    SpecEntry.Impl.of (bwen_csc_dot_col_wp Γ hAddHi hSubLo hMulHi),
    SpecEntry.Impl.of (bwen_csc_primal_upper_wp Γ hAddHi hSubLo hMulHi hDivHi hSqrtHi hDotNorm),
    SpecEntry.Impl.of (bwen_csc_group_conj_hi_wp Γ hDn hAddHi hSubLo hSubHi hMulLo hMulHi
      hDivLo hDivHi hSqrtHi hDotCol hCoord hPure),
    SpecEntry.Impl.of (bwen_csc_dual_lower_wp Γ hAddHi hSubLo hMulHi hDot hNorm hGrpConj),
    SpecEntry.Impl.of (bwen_csc_sgl_bisect_alpha_wp Γ hDn hAddHi hSubLo hSubHi hMulLo hMulHi
      hDivLo hDivHi hSqrtHi hDotCol),
    SpecEntry.Impl.of (bwen_csc_rescale_dual_wp Γ hDn hSubLo hMulHi hDivLo hDivHi hDotCol
      hPure hBisect hDual),
    SpecEntry.Impl.of (bwen_csc_parse_prob_bytes_wp Γ hSz),
    SpecEntry.Impl.of (bwen_csc_check_work_bytes_wp Γ),
    SpecEntry.Impl.of (bwen_csc_finalize_gap_wp Γ hSubHi hMulHi hSqrtHi),
    SpecEntry.Impl.of (bwen_csc_check_bytes_wp Γ hValidate hPrimal hDual hRescale hParse
      hFinalize),
    trivial⟩

/-- Complete 33-function `TableImpl` for `Src.CscChecker.bwenCscCheckerMod`. -/
public theorem bwenCscCheckerTableImpl (Γ : Env) (hSat : Γ.Sat bwenCscCheckerSpecs) :
    TableImpl Γ Src.CscChecker.bwenCscCheckerMod.fns bwenCscCheckerSpecs := by
  have h1 := iv64Cert Γ (Env.Sat.nil Γ) hSat.left
  have h2 := cscCheckerCert Γ hSat.left hSat.right
  rw [bwenCscCheckerFns_eq]
  exact TableImpl.append_sigs h1 iv64Specs_sigs h2

/-- **Closed 33-Function `ModuleOk` for `Src.CscChecker.bwenCscCheckerMod` (`<= std3`,
`0 sorry`):** -/
public theorem bwenCscCheckerModule_ok :
    ModuleOk bwenCscCheckerEnv Src.CscChecker.bwenCscCheckerMod :=
  ModuleOk.ofCanonicalTrie bwenCscCheckerMod_checkAcyclicTrie bwenCscCheckerMod_allWf
    bwenCscCheckerSpecs_names bwenCscCheckerTableImpl

#assert_std3 bwenCscCheckerTableImpl
#assert_std3 bwenCscCheckerModule_ok

end LeanQbe.T.Examples.NumOpt.Proofs.CscChecker
