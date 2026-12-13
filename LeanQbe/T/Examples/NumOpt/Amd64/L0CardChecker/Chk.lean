/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.AsmV2.ImageCheck
import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
public import LeanQbe.T.Examples.NumOpt.Amd64.L0CardChecker.Cert
public import LeanQbe.T.Examples.NumOpt.Amd64.L0CardChecker.Meta
public import LeanQbe.T.Examples.NumOpt.Amd64.L0CardChecker.Enc
public import LeanQbe.T.Examples.NumOpt.Amd64.L0CardChecker.Lit
meta import Lean
meta import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Examples.NumOpt.Amd64.L0CardChecker.Cert
meta import LeanQbe.T.Examples.NumOpt.Amd64.L0CardChecker.Meta
meta import LeanQbe.T.Examples.NumOpt.Amd64.L0CardChecker.Enc
meta import LeanQbe.T.Examples.NumOpt.Amd64.L0CardChecker.Lit

/-! # Pass-3 Kernel Validation Shards `0..2` for `bwenL0CardCheckerImg` -/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Amd64.L0CardChecker

open LeanQbe.T.Amd64.AsmV2.ImageCheck
x64_check_shard l0c1Chk0 :=
  dsL0c1_0 with l0c1Enc0 on bwenL0CardCheckerImg using bwenL0CardCheckerMeta at 0
x64_check_shard l0c1Chk1 :=
  dsL0c1_1 with l0c1Enc1 on bwenL0CardCheckerImg using bwenL0CardCheckerMeta at 1
x64_check_shard l0c1Chk2 :=
  dsL0c1_2 with l0c1Enc2 on bwenL0CardCheckerImg using bwenL0CardCheckerMeta at 2

end LeanQbe.T.Examples.NumOpt.Amd64.L0CardChecker
