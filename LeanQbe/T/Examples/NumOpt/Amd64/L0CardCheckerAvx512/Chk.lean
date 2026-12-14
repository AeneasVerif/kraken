/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.AsmV2.ImageCheck
import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
public import LeanQbe.T.Examples.NumOpt.Amd64.L0CardCheckerAvx512.Cert
public import LeanQbe.T.Examples.NumOpt.Amd64.L0CardCheckerAvx512.Meta
public import LeanQbe.T.Examples.NumOpt.Amd64.L0CardCheckerAvx512.Enc
public import LeanQbe.T.Examples.NumOpt.Amd64.L0CardCheckerAvx512.Lit
meta import Lean
meta import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Examples.NumOpt.Amd64.L0CardCheckerAvx512.Cert
meta import LeanQbe.T.Examples.NumOpt.Amd64.L0CardCheckerAvx512.Meta
meta import LeanQbe.T.Examples.NumOpt.Amd64.L0CardCheckerAvx512.Enc
meta import LeanQbe.T.Examples.NumOpt.Amd64.L0CardCheckerAvx512.Lit

/-! # Pass-3 Kernel Validation Shards `0..2` for `bwenL0CardCheckerAvx512Img` -/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Amd64.L0CardCheckerAvx512

open LeanQbe.T.Amd64.AsmV2.ImageCheck

x64_check_shard l0c1V8Chk0 :=
  dsL0c1V8_0 with l0c1V8Enc0 on bwenL0CardCheckerAvx512Img using bwenL0CardCheckerAvx512Meta at 0
x64_check_shard l0c1V8Chk1 :=
  dsL0c1V8_1 with l0c1V8Enc1 on bwenL0CardCheckerAvx512Img using bwenL0CardCheckerAvx512Meta at 1
x64_check_shard l0c1V8Chk2 :=
  dsL0c1V8_2 with l0c1V8Enc2 on bwenL0CardCheckerAvx512Img using bwenL0CardCheckerAvx512Meta at 2

end LeanQbe.T.Examples.NumOpt.Amd64.L0CardCheckerAvx512
