/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.AsmV2.ImageCheck
import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
import LeanQbe.T.Amd64.Examples.NativeNumOptCsc.Cert
import LeanQbe.T.Amd64.Examples.NativeNumOptCsc.Meta
meta import Lean
meta import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Amd64.Examples.NativeNumOptCsc.Cert
meta import LeanQbe.T.Amd64.Examples.NativeNumOptCsc.Meta

/-! # Pass-2 Encode Shards `0..2` for `bwenCscCheckerImg` -/

set_option autoImplicit false

namespace LeanQbe.T.Amd64.Examples.NativeNumOptCsc

open LeanQbe.T.Amd64.AsmV2.ImageCheck

x64_encode_shard cscEnc0 := dsCsc0 from bwenCscCheckerMeta at 0
x64_encode_shard cscEnc1 := dsCsc1 from bwenCscCheckerMeta at 1
x64_encode_shard cscEnc2 := dsCsc2 from bwenCscCheckerMeta at 2

end LeanQbe.T.Amd64.Examples.NativeNumOptCsc
