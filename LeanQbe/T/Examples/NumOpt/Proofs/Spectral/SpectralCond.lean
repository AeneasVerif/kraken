/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.Spectral.Specs
import LeanQbe.T.Examples.NumOpt.Interval.Iv64
import LeanQbe.T.Examples.NumOpt.Proofs.Spectral.SizesAndWeights
import LeanQbe.T.Examples.NumOpt.Proofs.Spectral.CheckChol
import LeanQbe.T.Examples.NumOpt.Proofs.Spectral.ApplyVecAndTail
import LeanQbe.T.Examples.NumOpt.Proofs.Spectral.ApplyEntry
import LeanQbe.T.Examples.NumOpt.Proofs.Spectral.BuilderScalar
import LeanQbe.T.Examples.NumOpt.Proofs.Spectral.BuilderFilter
import LeanQbe.T.Examples.NumOpt.Proofs.Spectral.BuilderEntry
import LeanQbe.T.Examples.NumOpt.Proofs.Spectral.CondEntry
import LeanQbe.T.Examples.NumOpt.Proofs.Tactics
import LeanQbe.T.FlatLemmas
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Examples.NumOpt.Proofs.Tactics

/-!
# `NumOpt.Proofs.Spectral.SpectralCond`: Closed 40-Fn `ModuleOk` for `bwenSpectralCondMod`

Assembles all `40` verified C0 functions of `iv64.h` (`18` fns) + `bwen_spectral_cond.h` (`22` fns)
from private leaf imports, exporting `spectralCondCert`, `bwenSpectralCondTableImpl`, and
`bwenSpectralCondModule_ok : ModuleOk bwenSpectralCondEnv Src.Spectral.bwenSpectralCondMod`
(`<= std3`, `0` `sorry`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Proofs.Spectral.SpectralCond

open LeanQbe.T
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.Iv64
open LeanQbe.T.Examples.NumOpt.Proofs.Spectral.Specs
open LeanQbe.T.Examples.NumOpt.Proofs.Spectral.SizesAndWeights
open LeanQbe.T.Examples.NumOpt.Proofs.Spectral.CheckChol
open LeanQbe.T.Examples.NumOpt.Proofs.Spectral.ApplyVecAndTail
open LeanQbe.T.Examples.NumOpt.Proofs.Spectral.ApplyEntry
open LeanQbe.T.Examples.NumOpt.Proofs.Spectral.BuilderScalar
open LeanQbe.T.Examples.NumOpt.Proofs.Spectral.BuilderFilter
open LeanQbe.T.Examples.NumOpt.Proofs.Spectral.BuilderEntry
open LeanQbe.T.Examples.NumOpt.Proofs.Spectral.CondEntry

public section

/-- Segment certificate for all `22` spectral conditioner functions of `bwen_spectral_cond.h`. -/
public theorem spectralCondCert : SegCert iv64Specs spectralCondFns spectralCondSpecs := by
  intro Γ hIv hSat
  has_spec hAddLo : "f64_add_lo", f64AddLoSpec from hIv in iv64Specs
  has_spec hAddHi : "f64_add_hi", f64AddHiSpec from hIv in iv64Specs
  has_spec hSubLo : "f64_sub_lo", f64SubLoSpec from hIv in iv64Specs
  has_spec hSubHi : "f64_sub_hi", f64SubHiSpec from hIv in iv64Specs
  has_spec hMulLo : "f64_mul_lo", f64MulLoSpec from hIv in iv64Specs
  has_spec hMulHi : "f64_mul_hi", f64MulHiSpec from hIv in iv64Specs
  has_spec hSqrtHi : "f64_sqrt_hi", f64SqrtHiSpec from hIv in iv64Specs
  has_spec hProbSz : "bwen_sc_prob_bytes_size", bwenScProbBytesSizeSpec
    from hSat in spectralCondSpecs
  has_spec hCondSz : "bwen_sc_cond_bytes_size", bwenScCondBytesSizeSpec
    from hSat in spectralCondSpecs
  has_spec hValW : "bwen_sc_validate_weights", bwenScValidateWeightsSpec
    from hSat in spectralCondSpecs
  has_spec hCheckChol : "bwen_sc_check_chol_banded", bwenScCheckCholBandedSpec
    from hSat in spectralCondSpecs
  has_spec hApplyVec : "bwen_sc_apply_vec_banded", bwenScApplyVecBandedSpec
    from hSat in spectralCondSpecs
  has_spec hValTail : "bwen_sc_validate_and_copy_tail", bwenScValidateAndCopyTailSpec
    from hSat in spectralCondSpecs
  has_spec hApply : "bwen_spectral_apply_banded_bytes", bwenSpectralApplyBandedBytesSpec
    from hSat in spectralCondSpecs
  has_spec hExp : "bwen_sc_exp", bwenScExpSpec from hSat in spectralCondSpecs
  has_spec hSinCos : "bwen_sc_sin_cos", bwenScSinCosSpec from hSat in spectralCondSpecs
  has_spec hSort : "bwen_sc_sort_f64", bwenScSortF64Spec from hSat in spectralCondSpecs
  has_spec hSmooth : "bwen_sc_ms_smooth_kernel", bwenScMsSmoothKernelSpec
    from hSat in spectralCondSpecs
  has_spec hDeriv : "bwen_sc_ms_deriv_kernels", bwenScMsDerivKernelsSpec
    from hSat in spectralCondSpecs
  has_spec hExtrap : "bwen_sc_build_edge_extrap", bwenScBuildEdgeExtrapSpec
    from hSat in spectralCondSpecs
  has_spec hComp : "bwen_sc_compose_filter", bwenScComposeFilterSpec
    from hSat in spectralCondSpecs
  has_spec hCVar : "bwen_sc_colored_var_banded", bwenScColoredVarBandedSpec
    from hSat in spectralCondSpecs
  has_spec hAR : "bwen_sc_ar_levinson_durbin", bwenScArLevinsonDurbinSpec
    from hSat in spectralCondSpecs
  has_spec hCap : "bwen_sc_cap_sigma_and_spikes", bwenScCapSigmaAndSpikesSpec
    from hSat in spectralCondSpecs
  has_spec hChol : "bwen_sc_form_normal_and_chol", bwenScFormNormalAndCholSpec
    from hSat in spectralCondSpecs
  has_spec hSharp : "bwen_sc_sharp_and_psd", bwenScSharpAndPsdSpec
    from hSat in spectralCondSpecs
  has_spec hDark : "bwen_sc_dark_cov", bwenScDarkCovSpec from hSat in spectralCondSpecs
  has_spec hBuild : "bwen_spectral_build_banded_L", bwenSpectralBuildBandedLSpec
    from hSat in spectralCondSpecs
  exact ⟨SpecEntry.Impl.of (bwen_sc_prob_bytes_size_wp Γ),
    SpecEntry.Impl.of (bwen_sc_cond_bytes_size_wp Γ),
    SpecEntry.Impl.of (bwen_sc_validate_weights_wp Γ hMulLo),
    SpecEntry.Impl.of (bwen_sc_check_chol_banded_wp Γ hAddLo hAddHi hSubLo hSubHi hMulLo hMulHi
      hSqrtHi),
    SpecEntry.Impl.of (bwen_sc_apply_vec_banded_wp Γ hAddLo hAddHi hSubHi hMulLo hMulHi),
    SpecEntry.Impl.of (bwen_sc_validate_and_copy_tail_wp Γ),
    SpecEntry.Impl.of (bwen_spectral_apply_banded_bytes_wp (Γ := Γ) hSqrtHi hProbSz hCondSz hValW
      hCheckChol hApplyVec hValTail),
    SpecEntry.Impl.of (bwen_sc_exp_wp Γ),
    SpecEntry.Impl.of (bwen_sc_sin_cos_wp Γ),
    SpecEntry.Impl.of (bwen_sc_sort_f64_wp Γ),
    SpecEntry.Impl.of (bwen_sc_ms_smooth_kernel_wp Γ hExp hSinCos),
    SpecEntry.Impl.of (bwen_sc_ms_deriv_kernels_wp Γ hExp hSmooth),
    SpecEntry.Impl.of (bwen_sc_build_edge_extrap_wp Γ hSinCos),
    SpecEntry.Impl.of (bwen_sc_compose_filter_wp Γ),
    SpecEntry.Impl.of (bwen_sc_colored_var_banded_wp Γ),
    SpecEntry.Impl.of (bwen_sc_ar_levinson_durbin_wp Γ),
    SpecEntry.Impl.of (bwen_sc_cap_sigma_and_spikes_wp Γ hSort),
    SpecEntry.Impl.of (bwen_sc_form_normal_and_chol_wp Γ),
    SpecEntry.Impl.of (bwen_sc_sharp_and_psd_wp Γ hSinCos),
    SpecEntry.Impl.of (bwen_sc_dark_cov_wp Γ),
    SpecEntry.Impl.of (bwen_spectral_build_banded_L_wp Γ hCondSz hSinCos hSort hSmooth hDeriv
      hExtrap hComp hCVar hAR hCap hChol hSharp hDark),
    SpecEntry.Impl.of (bwen_spectral_cond_apply_bytes_wp Γ hProbSz hBuild hApply),
    trivial⟩

/-- Complete `40`-function `TableImpl` for `Src.Spectral.bwenSpectralCondMod`. -/
public theorem bwenSpectralCondTableImpl (Γ : Env) (hSat : Γ.Sat bwenSpectralCondSpecs) :
    TableImpl Γ Src.Spectral.bwenSpectralCondMod.fns bwenSpectralCondSpecs := by
  have h1 := iv64Cert Γ (Env.Sat.nil Γ) hSat.left
  have h2 := spectralCondCert Γ hSat.left hSat.right
  rw [bwenSpectralCondFns_eq]
  exact TableImpl.append_sigs h1 iv64Specs_sigs h2

/-- **Closed `40`-Function `ModuleOk` for `Src.Spectral.bwenSpectralCondMod` (`<= std3`,
`0` `sorry`):** -/
public theorem bwenSpectralCondModule_ok :
    ModuleOk bwenSpectralCondEnv Src.Spectral.bwenSpectralCondMod :=
  ModuleOk.ofCanonicalTrie bwenSpectralCondMod_checkAcyclicTrie bwenSpectralCondMod_allWf
    bwenSpectralCondSpecs_names bwenSpectralCondTableImpl

#assert_std3 spectralCondCert
#assert_std3 bwenSpectralCondTableImpl
#assert_std3 bwenSpectralCondModule_ok

end

end LeanQbe.T.Examples.NumOpt.Proofs.Spectral.SpectralCond
