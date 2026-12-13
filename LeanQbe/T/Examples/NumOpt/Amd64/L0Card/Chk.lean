/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.AsmV2.ImageCheck
import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
public import LeanQbe.T.Examples.NumOpt.Amd64.Convex.Cert
public import LeanQbe.T.Examples.NumOpt.Amd64.L0Card.Cert
public import LeanQbe.T.Examples.NumOpt.Amd64.L0Card.Meta
public import LeanQbe.T.Examples.NumOpt.Amd64.L0Card.Enc
public import LeanQbe.T.Examples.NumOpt.Amd64.L0Card.Lit
meta import Lean
meta import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Examples.NumOpt.Amd64.Convex.Cert
meta import LeanQbe.T.Examples.NumOpt.Amd64.L0Card.Cert
meta import LeanQbe.T.Examples.NumOpt.Amd64.L0Card.Meta
meta import LeanQbe.T.Examples.NumOpt.Amd64.L0Card.Enc
meta import LeanQbe.T.Examples.NumOpt.Amd64.L0Card.Lit

/-! # Pass-3 Kernel Validation Shards `0..5` for `bwenL0CardSolverImg` -/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Amd64.L0Card

open LeanQbe.T.Amd64.AsmV2.ImageCheck
x64_check_shard cardChk0 :=
  Convex.ds0 with cardEnc0 on bwenL0CardSolverImg using bwenL0CardSolverMeta at 0
x64_check_shard cardChk1 :=
  Convex.ds1 with cardEnc1 on bwenL0CardSolverImg using bwenL0CardSolverMeta at 1
x64_check_shard cardChk2 :=
  Convex.ds2 with cardEnc2 on bwenL0CardSolverImg using bwenL0CardSolverMeta at 2
x64_check_shard cardChk3 :=
  dsCard0 with cardEnc3 on bwenL0CardSolverImg using bwenL0CardSolverMeta at 3
x64_check_shard cardChk4 :=
  dsCard1 with cardEnc4 on bwenL0CardSolverImg using bwenL0CardSolverMeta at 4
x64_check_shard cardChk5 :=
  dsCard2 with cardEnc5 on bwenL0CardSolverImg using bwenL0CardSolverMeta at 5

end LeanQbe.T.Examples.NumOpt.Amd64.L0Card
