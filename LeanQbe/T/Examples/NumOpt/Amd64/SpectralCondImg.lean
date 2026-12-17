/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.Native.Realize
public import LeanQbe.T.Amd64.AsmV2.ImageCheck
public import LeanQbe.T.Examples.NumOpt.Amd64.SpectralCond.Cert
import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Examples.NumOpt.Amd64.SpectralCond.Cert

/-!
# Closed x86-64 `CodeImage` of `NumOpt.Src.Spectral` (`40` fns, `2` exports)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Amd64.SpectralCond

open LeanQbe.T LeanQbe.T.Amd64 LeanQbe.T.Amd64.AsmV2 LeanQbe.T.Amd64.AsmV2.ImageCheck
open LeanQbe.T.Amd64.Native

public section

open scoped LeanQbe.T.Amd64.AsmV2.ImageCheck in
x64_auto_chain_image bwenSpectralCondImg := LeanQbe.T.LinkedCert.code bwenSpectralCondCert
  exports ["bwen_spectral_apply_banded_bytes", "bwen_spectral_cond_apply_bytes"]

public theorem bwenSpectralCond_abiClean :
    abiClean bwenSpectralCondCert.code = true :=
  bwenSpectralCondImg.shards.abiClean_prog

public theorem bwenSpectralCond_noBareRelLabel :
    ∀ base : Int64, base.toUInt64.toNat + bwenSpectralCondImg.text.size < 2 ^ 64 →
      noBareRelLabelProg (bwenSpectralCondImg.hostOf base).prog = true := by
  intro base _
  exact bwenSpectralCondImg.shards.noBareRel_prog

end

end LeanQbe.T.Examples.NumOpt.Amd64.SpectralCond

namespace LeanQbe.T.Examples.NumOpt.Amd64.SpectralCondImg

public abbrev bwenSpectralCondImg :=
  LeanQbe.T.Examples.NumOpt.Amd64.SpectralCond.bwenSpectralCondImg

public noncomputable abbrev bwenSpectralCondCert :=
  LeanQbe.T.Examples.NumOpt.Amd64.SpectralCond.bwenSpectralCondCert

end LeanQbe.T.Examples.NumOpt.Amd64.SpectralCondImg
