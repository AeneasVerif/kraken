/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.AsmV2.ImageCheck
import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
public import LeanQbe.T.Amd64.Examples.NativeNumOpt.Cert
public import LeanQbe.T.Amd64.Examples.NativeNumOptL0Card.Cert
public import LeanQbe.T.Amd64.Examples.NativeNumOptL0Card.Meta
public import LeanQbe.T.Amd64.Examples.NativeNumOptL0Card.Enc0
public import LeanQbe.T.Amd64.Examples.NativeNumOptL0Card.Enc1
public import LeanQbe.T.Amd64.Examples.NativeNumOptL0Card.Lit
meta import Lean
meta import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Amd64.Examples.NativeNumOpt.Cert
meta import LeanQbe.T.Amd64.Examples.NativeNumOptL0Card.Cert
meta import LeanQbe.T.Amd64.Examples.NativeNumOptL0Card.Meta
meta import LeanQbe.T.Amd64.Examples.NativeNumOptL0Card.Enc0
meta import LeanQbe.T.Amd64.Examples.NativeNumOptL0Card.Enc1
meta import LeanQbe.T.Amd64.Examples.NativeNumOptL0Card.Lit

/-! # Pass-3 Kernel Validation Shard 1/3 for `bwenL0CardSolverImg` -/

set_option autoImplicit false

namespace LeanQbe.T.Amd64.Examples.NativeNumOptL0Card

open LeanQbe.T.Amd64.AsmV2.ImageCheck

x64_check_shard cardChk2 :=
  NativeNumOpt.ds2 with cardEnc2 on bwenL0CardSolverImg using bwenL0CardSolverMeta at 2
x64_check_shard cardChk3 :=
  dsCard0 with cardEnc3 on bwenL0CardSolverImg using bwenL0CardSolverMeta at 3

end LeanQbe.T.Amd64.Examples.NativeNumOptL0Card
