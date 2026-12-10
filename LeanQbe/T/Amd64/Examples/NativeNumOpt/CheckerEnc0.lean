/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.AsmV2.ImageCheck
import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
import LeanQbe.T.Amd64.Examples.NativeNumOpt.Cert
import LeanQbe.T.Amd64.Examples.NativeNumOpt.CheckerMeta
meta import Lean
meta import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Amd64.Examples.NativeNumOpt.Cert
meta import LeanQbe.T.Amd64.Examples.NativeNumOpt.CheckerMeta

/-! # Pass-2 Encode Shards `0..2` for `bwenCheckerImg` -/

set_option autoImplicit false

namespace LeanQbe.T.Amd64.Examples.NativeNumOpt

open LeanQbe.T.Amd64.AsmV2.ImageCheck

x64_encode_shard cEnc0 := ds0 from bwenCheckerMeta at 0
x64_encode_shard cEnc1 := ds1 from bwenCheckerMeta at 1
x64_encode_shard cEnc2 := ds2 from bwenCheckerMeta at 2

end LeanQbe.T.Amd64.Examples.NativeNumOpt
