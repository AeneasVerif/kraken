/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.Native.Realize
public import LeanQbe.T.Amd64.AsmV2.ImageCheck
public import LeanQbe.T.Examples.NumOpt.Amd64.SpectralCond.Cert
public import LeanQbe.T.Examples.NumOpt.Amd64.SpectralCond.Meta
public import LeanQbe.T.Examples.NumOpt.Amd64.SpectralCond.Lit
import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
import LeanQbe.T.Examples.NumOpt.Amd64.SpectralCond.Sk
import LeanQbe.T.Examples.NumOpt.Amd64.SpectralCond.Chk
meta import Lean
meta import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Examples.NumOpt.Amd64.SpectralCond.Cert
meta import LeanQbe.T.Examples.NumOpt.Amd64.SpectralCond.Meta
meta import LeanQbe.T.Examples.NumOpt.Amd64.SpectralCond.Lit
meta import LeanQbe.T.Examples.NumOpt.Amd64.SpectralCond.Chk

/-!
# Closed x86-64 `CodeImage` of `NumOpt.Src.Spectral` (`40` fns, `2` exports)

Exports:
- `bwen_spectral_apply_banded_bytes`
- `bwen_spectral_cond_apply_bytes`
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Amd64.SpectralCond

open LeanQbe.T LeanQbe.T.Amd64 LeanQbe.T.Amd64.AsmV2 LeanQbe.T.Amd64.AsmV2.ImageCheck
open LeanQbe.T.Amd64.Native

open LeanQbe.T.Amd64.AsmV2.ImageCheck in
x64_chain_image bwenSpectralCondImg := bwenSpectralCondCert.code
  from [dsSc_0, dsSc_1, dsSc_2, dsSc_3]
  with [scChk0, scChk1, scChk2, scChk3]
  using bwenSpectralCondMeta
  proof bwenSpectralCondCode_eq_flatten

public theorem bwenSpectralCond_abiClean : abiClean bwenSpectralCondCert.code = true := by
  rw [bwenSpectralCondCode_eq_flatten]
  simp only [List.flatten_cons, List.flatten_nil, List.append_nil, abiClean_append,
    abiClean_dsSc_0, abiClean_dsSc_1, abiClean_dsSc_2, abiClean_dsSc_3, Bool.and_self]

public theorem bwenSpectralCond_noBareRelLabel :
    ∀ base : Int64, base.toUInt64.toNat + bwenSpectralCondImg.text.size < 2 ^ 64 →
      noBareRelLabelProg (bwenSpectralCondImg.hostOf base).prog = true := by
  intro base _
  change noBareRelLabelProg bwenSpectralCondCert.code = true
  rw [bwenSpectralCondCode_eq_flatten]
  simp only [List.flatten_cons, List.flatten_nil, List.append_nil, noBareRelLabelProg_append,
    noBareRel_dsSc_0, noBareRel_dsSc_1, noBareRel_dsSc_2, noBareRel_dsSc_3, Bool.and_self]

end LeanQbe.T.Examples.NumOpt.Amd64.SpectralCond

namespace LeanQbe.T.Examples.NumOpt.Amd64.SpectralCondImg

public abbrev bwenSpectralCondImg :=
  LeanQbe.T.Examples.NumOpt.Amd64.SpectralCond.bwenSpectralCondImg

public noncomputable abbrev bwenSpectralCondCert :=
  LeanQbe.T.Examples.NumOpt.Amd64.SpectralCond.bwenSpectralCondCert

end LeanQbe.T.Examples.NumOpt.Amd64.SpectralCondImg
