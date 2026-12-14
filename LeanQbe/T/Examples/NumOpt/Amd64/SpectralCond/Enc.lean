/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.AsmV2.ImageCheck
import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
import LeanQbe.T.Examples.NumOpt.Amd64.SpectralCond.Cert
import LeanQbe.T.Examples.NumOpt.Amd64.SpectralCond.Meta
meta import Lean
meta import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Examples.NumOpt.Amd64.SpectralCond.Cert
meta import LeanQbe.T.Examples.NumOpt.Amd64.SpectralCond.Meta

/-! # Pass-2 Encode Shards `0..3` for `bwenSpectralCondImg` -/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Amd64.SpectralCond

open LeanQbe.T.Amd64.AsmV2.ImageCheck

x64_encode_shard scEnc0 := dsSc_0 from bwenSpectralCondMeta at 0
x64_encode_shard scEnc1 := dsSc_1 from bwenSpectralCondMeta at 1
x64_encode_shard scEnc2 := dsSc_2 from bwenSpectralCondMeta at 2
x64_encode_shard scEnc3 := dsSc_3 from bwenSpectralCondMeta at 3

end LeanQbe.T.Examples.NumOpt.Amd64.SpectralCond
