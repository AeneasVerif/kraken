/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.MainCertSegApi
public import LeanQbe.T.Amd64.TargLemmas
public import LeanQbe.T.Examples.NumOpt.Amd64.SpectralCond.Flat
public import LeanQbe.T.Examples.NumOpt.Amd64.SpectralCond.S6Data
import LeanQbe.T.MainCertFlat
import LeanQbe.T.Examples.NumOpt.Amd64.SpectralCond.S6Early
import LeanQbe.T.Examples.NumOpt.Amd64.SpectralCond.S6Mid
import LeanQbe.T.Examples.NumOpt.Amd64.SpectralCond.S6Post

/-!
# SpectralCond Amd64 Cert Shard `S6` (`certSc_13`: `bwen_spectral_build_banded_L`)

Assembles `certSc_13` in O(1) from the three parallel staged verification shards
`S6Early`, `S6Mid`, and `S6Post`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Amd64.SpectralCond

open LeanQbe.T LeanQbe.T.Amd64

public section

private theorem s6_hMf :
    midStageFlatWith x64LegalTarget s6_h0.crossData s6_ef = s6_mf :=
  midStageFlatWith_eq_plans_clean s6_hCd s6_hM0 s6_hM1 s6_hM2a s6_hM2b s6_hM2
    s6_hM3a s6_hM3b s6_hM3 s6_hM4a s6_hM4 s6_hM5a s6_hM5b s6_hM5c s6_hG s6_hP
    s6_hM5d s6_hM5e s6_hM5

private theorem s6_hLow :
    lowerFlatFnPost x64Isa s6_h0 s6_ext s6_mf = .ok s6_code :=
  lowerFlatFnPost_eq s6_hLow0 s6_hLowP

private theorem s6_cmFlat :
    compileModuleFlat x64Isa x64LegalTarget x64Isa.frame.raBytes s6_ext0 [] 0
      [s6_f0] [s6_h0] = .ok (s6_code, s6_bounds) :=
  compileModuleFlat_single s6_hWf s6_hEf s6_hSupp s6_hMf s6_hExt s6_hLow s6_hBnd

public theorem s6_cm :
    compileModule x64Isa x64LegalTarget x64Isa.frame.raBytes s6_ext0 [] 0
      fnSlice13 [s6_h0] = .ok (s6_code, s6_bounds) :=
  compileModule_of_flat_eq (fs := fnSlice13) rfl s6_cmFlat

public theorem s6_meta :
    checkCompileLit x64Target.frame.label x64Layout.progSmall s6_code s6_bounds
      (fnSlice13.map Fn.name) [] 4096 = true :=
  s6_hMeta

@[expose] public noncomputable def certSc_13 :
    SegChunks x64Target x64LegalTarget [] 0 4096 :=
  SegChunks.ofCompiled
    (compileCheckedLit x64Target x64Layout x64LegalTarget x64LabelClean
      s6_ext0 [] 0 fnSlice13 [s6_h0] 4096 s6_code s6_bounds s6_cm s6_meta)

end

end LeanQbe.T.Examples.NumOpt.Amd64.SpectralCond
