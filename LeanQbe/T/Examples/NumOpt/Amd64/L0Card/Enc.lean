/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.AsmV2.ImageCheck
import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
import LeanQbe.T.Examples.NumOpt.Amd64.Convex.Cert
import LeanQbe.T.Examples.NumOpt.Amd64.L0Card.Cert
import LeanQbe.T.Examples.NumOpt.Amd64.L0Card.Meta
meta import Lean
meta import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Examples.NumOpt.Amd64.Convex.Cert
meta import LeanQbe.T.Examples.NumOpt.Amd64.L0Card.Cert
meta import LeanQbe.T.Examples.NumOpt.Amd64.L0Card.Meta

/-! # Pass-2 Encode Shards `0..5` for `bwenL0CardSolverImg` -/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Amd64.L0Card

open LeanQbe.T.Amd64.AsmV2.ImageCheck
x64_encode_shard cardEnc0 := Convex.ds0 from bwenL0CardSolverMeta at 0
x64_encode_shard cardEnc1 := Convex.ds1 from bwenL0CardSolverMeta at 1
x64_encode_shard cardEnc2 := Convex.ds2 from bwenL0CardSolverMeta at 2
x64_encode_shard cardEnc3 := dsCard0 from bwenL0CardSolverMeta at 3
x64_encode_shard cardEnc4 := dsCard1 from bwenL0CardSolverMeta at 4
x64_encode_shard cardEnc5 := dsCard2 from bwenL0CardSolverMeta at 5

end LeanQbe.T.Examples.NumOpt.Amd64.L0Card
