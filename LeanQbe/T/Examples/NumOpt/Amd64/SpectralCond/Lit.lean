/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.AsmV2.ImageCheck
import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
public import LeanQbe.T.Examples.NumOpt.Amd64.SpectralCond.Meta
import LeanQbe.T.Examples.NumOpt.Amd64.SpectralCond.Enc
meta import Lean
meta import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Examples.NumOpt.Amd64.SpectralCond.Meta
meta import LeanQbe.T.Examples.NumOpt.Amd64.SpectralCond.Enc

/-! # Pass-2 `Nat`-Literal Image Assembly for `bwenSpectralCondImg` -/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Amd64.SpectralCond

open LeanQbe.T.Amd64.AsmV2.ImageCheck

x64_img_lit bwenSpectralCondImg := bwenSpectralCondMeta
  with [scEnc0.rawNat, scEnc1.rawNat, scEnc2.rawNat, scEnc3.rawNat]
  exports ["bwen_spectral_apply_banded_bytes", "bwen_spectral_cond_apply_bytes"]

end LeanQbe.T.Examples.NumOpt.Amd64.SpectralCond
