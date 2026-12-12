/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.AsmV2.ImageCheck
import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
public import LeanQbe.T.Amd64.Examples.NativeNumOpt.Cert
public import LeanQbe.T.Amd64.Examples.NativeNumOptL0Card.Meta
public import LeanQbe.T.Amd64.Examples.NativeNumOptL0Card.Enc0
public import LeanQbe.T.Amd64.Examples.NativeNumOptL0Card.Lit
meta import Lean
meta import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Amd64.Examples.NativeNumOpt.Cert
meta import LeanQbe.T.Amd64.Examples.NativeNumOptL0Card.Meta
meta import LeanQbe.T.Amd64.Examples.NativeNumOptL0Card.Enc0
meta import LeanQbe.T.Amd64.Examples.NativeNumOptL0Card.Lit

/-! # Pass-3 Kernel Validation Shard 0/3 for `bwenL0CardSolverImg` -/

set_option autoImplicit false

namespace LeanQbe.T.Amd64.Examples.NativeNumOptL0Card

open LeanQbe.T.Amd64.AsmV2.ImageCheck

x64_check_shard cardChk0 :=
  NativeNumOpt.ds0 with cardEnc0 on bwenL0CardSolverImg using bwenL0CardSolverMeta at 0
x64_check_shard cardChk1 :=
  NativeNumOpt.ds1 with cardEnc1 on bwenL0CardSolverImg using bwenL0CardSolverMeta at 1

end LeanQbe.T.Amd64.Examples.NativeNumOptL0Card
