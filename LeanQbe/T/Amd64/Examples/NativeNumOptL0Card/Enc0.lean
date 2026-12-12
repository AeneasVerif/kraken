/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.AsmV2.ImageCheck
import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
import LeanQbe.T.Amd64.Examples.NativeNumOpt.Cert
import LeanQbe.T.Amd64.Examples.NativeNumOptL0Card.Meta
meta import Lean
meta import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Amd64.Examples.NativeNumOpt.Cert
meta import LeanQbe.T.Amd64.Examples.NativeNumOptL0Card.Meta

/-! # Pass-2 Encode Shard 0/2 for `bwenL0CardSolverImg` -/

set_option autoImplicit false

namespace LeanQbe.T.Amd64.Examples.NativeNumOptL0Card

open LeanQbe.T.Amd64.AsmV2.ImageCheck

x64_encode_shard cardEnc0 := NativeNumOpt.ds0 from bwenL0CardSolverMeta at 0
x64_encode_shard cardEnc1 := NativeNumOpt.ds1 from bwenL0CardSolverMeta at 1
x64_encode_shard cardEnc2 := NativeNumOpt.ds2 from bwenL0CardSolverMeta at 2

end LeanQbe.T.Amd64.Examples.NativeNumOptL0Card
