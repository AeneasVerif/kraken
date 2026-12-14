/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.AsmV2.ImageCheck
import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
import LeanQbe.T.Examples.NumOpt.Amd64.SpectralCond.Sk
meta import Lean
meta import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Examples.NumOpt.Amd64.SpectralCond.Sk

/-! # Global Image Metadata & Label Table for `bwenSpectralCondImg` (`4` Shards) -/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Amd64.SpectralCond

open LeanQbe.T.Amd64.AsmV2.ImageCheck

x64_img_meta bwenSpectralCondMeta := [skSc_0, skSc_1, skSc_2, skSc_3]
  exports ["bwen_spectral_apply_banded_bytes", "bwen_spectral_cond_apply_bytes"]
  (sortSlices := 4)

end LeanQbe.T.Examples.NumOpt.Amd64.SpectralCond
