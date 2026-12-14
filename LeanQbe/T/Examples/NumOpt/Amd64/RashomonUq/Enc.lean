/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.AsmV2.ImageCheck
import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
import LeanQbe.T.Examples.NumOpt.Amd64.RashomonUq.Cert
import LeanQbe.T.Examples.NumOpt.Amd64.RashomonUq.Meta
meta import Lean
meta import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Examples.NumOpt.Amd64.RashomonUq.Cert
meta import LeanQbe.T.Examples.NumOpt.Amd64.RashomonUq.Meta

/-! # Pass-2 Encode Shards `0..1` for `bwenRashomonUqImg` -/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Amd64.RashomonUq

open LeanQbe.T.Amd64.AsmV2.ImageCheck

x64_encode_shard ruqEnc0 := dsRuq_0 from bwenRashomonUqMeta at 0
x64_encode_shard ruqEnc1 := dsRuq_1 from bwenRashomonUqMeta at 1

end LeanQbe.T.Examples.NumOpt.Amd64.RashomonUq
